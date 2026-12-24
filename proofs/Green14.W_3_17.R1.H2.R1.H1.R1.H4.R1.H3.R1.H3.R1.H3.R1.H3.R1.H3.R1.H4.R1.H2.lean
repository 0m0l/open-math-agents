import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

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

private def cellTable : Nat := 0x1000c6800679f47ce000ce7c9f180014c000320003e7b9ed3def64003e8f5bd5000c03d2f44001acf3bcd000bf3caf21f078e001550005d3c2f040017e0004d000393baee4000bcedbb5000d53b2ec1de75cefbad000698002b40013ce9ba4751d13aae81e273e000c3000bb800281cc72ce6b95000a18004bc00432000110000d80000c00454e1b84711c138ae01c66fe000366f9bd800874004420001e6e9b9800081b86dcddb6c6f1b58007f1b46ce001c26c9b1800209b06bce3b5c721ad392d64002160013500064352d41aa69e0015d0008734ad21a668cd5b44739a18002f400086001d06799d8006d99c66e00071000188007640001a000130000032aca19664e002066499132ec819863cccb1c6698d8006818c62ccfb15000488006b18861e00079000358001d18460cc2b0461981312c040022e0017b0007880016c00420bdaf45f1798006c4000d0bbaec5e1752faba17e5ce000b9000602e2b8400134b7adc5c96d2feb640036a0005c5a9698001dc000a200225000072cab24003dcb1ac5001002c2b04000c60003b000112baae4003e4adab4579592beac16655cb3aac5a1558005315454e000af000f08002495053e001905394d2a2a615252e001490004e8006e4001d8a3a8c52145292a24001ce0013250941286a014a4fcb5a7c6813d80031c0038a00049000f3800151384dc9ca6c4e9352769a400346001984c931266984002bc97a5d000548007940039495a544b1298002212849e00163000de24a9212648e001564892125a904001960006d0007c80073c000520002b001168008a11845c8ca2d001018007f91444e000044491122a8811a43c8da1c4710d23a8611e42e00141000c4212844002c883a0c4290580056c0016a0008b000ce202801023fc819fc410fd23e7e4001b6000b23e8f98005f4002347b9ec3e0f58003f4003e2000583c8f11e678400334779dd000b71da76400294759d43d0e980047c00348739cd0006a800608e438c729c50009e800650e037e00139000e48006f8dc36c6e9b5000771b26c0de35c709ac3a0d51f66a13c34e0016d000c58006a0d033c6899d0009f19a6640014a001a7000728000f0c831c6498d0004718a620ca30e00187000d98000e40041a0020f0010f800098bc2ec5e9750000b1725c40042c5b96d000fd16a5a0be2cc5f9650000e8000bc000105795d000fb15a560b02ac58954300a9800190a829c6094c308a5196524002ce0016a288a180054c002e84f93c2809d1464e400222001782689980028c001c44b92c260958005cc001e6001d5000431224809223c4991c2508d8004dc001d200035001028001008821c4490d000168007a88420e00208208818007b400096000461f87d0fe3e0801ec428f5000e60f23c08a1dc458ed000c78001ec000c2000441c8710e6380741be000cd000dd0da364001a0358d41b8690ea3408c19c4d8cd000b48001f4003f200024188618001586017e0006e1785d0c62e4001182d8b4190598002c40021a00124158550ae2a4001ee00118148510a62805813e00099000eb8007784c12e001e8128498001f84811c2688d000c908a2240018a001af000f180076c00066002270010907a1e4004441d875001050721c03e0dc1f86d0002706a1a0400cc20865000e0062180420bc2185d000b080029c0012c158540b02905a1404e09e001850007d04a1240010a00170088218002a82007e000940781d8002d81c06c11835000a3800204003ba000150010a02a0a4003a4098240581180019c0038c0781c0400d02e0640032c058140600980048c001bc0380c020050320202600c3280434801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x20000000000010000300010000000000000000000000000000, 0x80210042169421c44240000000000000000000000000000) ∧
    ClosedState 279 (0x10000300010000000000000000000000000000, 0x20080210042169421c04200000000000000000000000000000) ∧
    ClosedState 279 (0x10000010000300000800000000000000000000000000, 0x42169421c04210000000000000000000000000000) :=
⟨(br 156
(br 154
(br 143
(pk 8 29 0x1ee6708e365ebf48bd3223628f8ce7f9bc8af3e48e346316ef65c126f9a47e459dd2b5fc1a1f29c134a45825d8a76206959d22dbba7c7488c690e97f94735d83c53e49764477c16baeb4f8b8eb174a968c953e92bf963387f1fff9e68b21d5c628f824ddc44ac423fc85108688892f60b5d4aaae2baa26b775e11508c5d9d15d41a2cb73fa4885daa8ad57b32a9559c8b3faabb36557e8f33611c2592c52dc3504ea2b710f)
(pk 9 31 0x1fcecb74b0bf7c7e0784a96c534a54267e5aa56c8a10ef91b654a263f83dd2559d6ba079e8fd1e777339d42937e6eed7512a0db3fa4ea147d0efbea507d35ff55dc4df8adfaa7479fdb242109aa3e1dc1030d02a1e3db5398d574cea5f905b2094b77b97f362c2f8ac42352a4df326bb04211c6bddc58c7b4a3b4d03247ab8637ab483df23ddf7b8bfe2fd08ea716cdf9ccb48c5fcb59c90c5e89fa8eebc0f459e9b077e2d8fc2fa6f7c3d3a757e96ed952899ccceaf7aa5838bf147db9ea6a3f461fffd6b37cfe9ac6f17fc4087be9adee8f76b5fd39acc77e4839067477ba671a89abc0ba4bb9f1b9923ca93f46325daa8df9b1a6ff7a3b378b4418d2beccafef8491faccd9dc8c63e60fde96ca3070a3a491a7dfb46f347d16319959aae1b04af24969d51e430d7a8220de6b36928dfc7faa9d557109d9688c0b47c0eafd90fff7119fc6d6b47c5bef0d4c4fe0fbbcdfacd571b0d37b55d65a077e8d3f30f17e4cf7f74767a1bef931fc4fb49549bbe2dd79587fdd49f1d7))
(br 118
(br 145
(br 139
(pk 7 19 0x187df1fa3e8b54884ff0283f683473242e06874f7f6a49d594835e83c98731f8e9ef838b7e30e4ab3bf57ca2d2ac4cf6df3ed3afbefe799e7d6a936fba0f1345bb1dfeb6eb2ea91d28b1748fbfcd)
(pk 9 31 0x1ed9b4d5c788cce6afacc6437a155ff56ab7b8ff5229e3ce4eb47cd3db54f7864af6fbe6d0e87b549529af41405bc977c6ed4dc720ea6815fa0623210b83992da1add2266e18ef82cb1b63d57109864d6653b3913ab3573aa5007b52840a47dd39b58a7412a573227cd2aeb3dbef9edf794e0e9a53cb0bab97fcb76286acc7737e91cab0571ca3ce602c93db62f0a5fa42a3fb49ba8bd16ba9d3190e8e01b0d3a7eb0ce5de10817beec1b3e47c06f354a2d2c79d3c791f1a091126dc8b3a7de1d3f34fb1d217e9c5c9744601d4552034f857368f7a78feacdb7b3ceaee017cd129ba7c728bf44519a9552e53cdb5ee8f9fd970cf1f55cb47b1a9554a2c9616fb7572451f682bd633cdcef7652ba2d157598c993e51fcca3f580e949273c6169d9eaa855344ddf1084c1abef8de8ef6df3b150b1073c5bd16ec4bdc8ba927e582fda4b0904fbc4902b5d3b4ba3a6ef6dee8aa3ed558a3ebe747c857a3b4efa6f52a50338c0495563d34b5ef9364ed3b4b7f0f))
(br 135
(pk 9 31 0x7a8b55c28eae99bf3b2d506ffcbc2fa7c06ef16cd2a54b18ea409e36e9c692461aed0d2e336438a80a97b6a496fab1e912e33614bdb652d72dcdad26321fce0711773dad6dd1944b156d27c166dffbf42d3dc8e32c546adaa3a7cb5ba8fbf44ae3dfb89afd4bdfd6e02b185bcd016fddbab22c2ae58957b48e60d7ab7ebfee310aa98da47a25beac1f0177b2e434f8b7a3888f75d540e6927cff344696a99234e3493bd155526ca5b8ee776635d7ce3910a24d13fa2cf2d5c7d8aaa3ccba4362c96b9e64406f55245bb36cdc2e02798c7ab59a2f2bbc514b06eac436f80937a91c92c8dff9a25bd1101a24fe1a6af6acc358b18ffebd85ddf6a1896e148846afd4b11b6bdcec2deac8fa6fe6f5674a068483c786eaa45ff2539ed1acfd9d1e7e4680c17fbcf6c0a07139679ff821971e54b752283ecd17fdde05162887b0a9ffb52a937a9343dcbcd52c05fc359f08405090177a7d25568fdf)
(br 136
(pk 8 27 0x340fc79172c86f2397aff82ba6acc7627ae751dd7855acdb56b1651131aa6aa5ba96f2757fcd8f59c1bfa03efe7f51f5c5d01758d5ee057999e7c344415d39d35ba694b347beef038057a2514be1747d9739aa41159e1c589a442f30ccf6b3be726180bdfd7257772868936d398f6ffa25b72d1b47bf56a7f4b19abc0c55efa3e05798fe1a220ea6e9bde031abadfb2f098ef978d5aef375a7cb736e0dc37fef96852074140677ff56b3ce523d8b6333286968fdfa7f4ecb3752f7fc07351e30e3de8fea91981405ef670883b1)
(br 139
(pk 9 32 0x6754ee7c1553835ebb348b6262cafa381fefbdb9f6d1d9308f147ee6156262e6a5e2e822fbe7773136186811c73e399a85d2f4e7221ce7dbecb9df951ced6619be7a7f81d574ae50e73e8b4df727fcc9a0a2186f59df1e90befa374dd34ef931f85dda13e309c49df2316eb0931f3fe891f095ad97029dfa97f0696c77fcc7ee357a48d9da3d371a9cc04723d0d47dfdd69a011cc8bac0af1f3bf352a08c49cdd64d8f9df55a48d269d828738b4aa3c0a6371bac86733e799d8d404fe369a7afd75cbc1a8b79dafc9e6026f86afea9759a4f7743db6dcf6cefdf65d16a937d4755e5eb32dc16f9efaacc3331df9d0d54bacdf51c2f342e9939492fe301534b60943574c851080b87949b6b1c9e5a461cd8f3751eefbb369dfe87647c904bfe6fceaa3bdb02bccf95469fe9b8fcfe3fcbca2499add27f2924992f3ff9b2e79eb548b78deb1)
(pk 8 28 0x259fc13d5c94abcdde392a848d57b2dd57d588c729d6d16b11dcd2dd97acc967f3f6a5e60580ca2ff89acdd9b59c97c5467f9c928625f8a2647d9c7e02b3c3188688d28412f29577bfed5accced75e6a51355c73db3e4f9dd781efe64bd4bddeaf6ba6296efe558f634863b9a4a508c6cb068f6b492c57e9e416f9f688b7f76016352f747f13356af09ed2df2431decc095c6eadd60e8fa12a6eef3b59a8e5563010eaf5fb3e962ab19316a5a189bb1a90508bb3f180637467d5acfca8e799522aff18cbcd239053db8f85cf24c1a26a547fdd9755cdbcb37434163b55d2c73524b8b25a1abc439428cf8f58dab59aae3d89aa4f3166ddf)))))
(br 158
(br 106
(br 90
(pk 9 32 0x47ffdb5eebdb6474c97c2e69a456e825fa1af26ba2fc50a166ee214eaae6fc3463b1fb52a9f8216afc621577a553edb345f812ecdf07cfcf7ef83de375f969273fbb0550b55cd177a569c56353cbbf2c3663d7e219a5eb9e2fd0e708d2dcfbdba2fd04149b3a3b117a27de7b7cd93673e7cf7bd8ec3e4195ca0fa5bafe49949fcf36678d4e222ff2f1eacaf47708a3d4165e7abf80be48f0f8e982409ea5b8d9e5ed79ee7a024c17f049d4b62da26f52f099f8ad5e6649157e4d97f1eedc233a2d3910f92bd466a384c7f5588cf486aa2b1aa75572d0b6479aef7ab2bf7880af577e77d9496bfea56dc128faae91cee3b71657ab49c405ef9a56e791472e809dc62663b7abbf2ac35df3beef4f9b365a4dc9122a22f54474731ec39dfc1722287c273bbecaf39bce98aa6a62efcd1e8efe692be78923af2e2629d32b8f245389a524f45f9d379028bae6db82469ca3d22ef6cfb8c42f9cdc43412652fcfd8a3305c45e81422ab8ce9c9d19825b71cdebf85f97498467c272b04f5131a9e9a464e3668ac6f1dc7d0a43a6df83a710dfdfe5f0e695fa367ebbddd7)
(br 36
(pk 8 24 0x22ce763696416b894f73dffe6715be72e918cd6558528afe49af7279914793302715b86fcf3c95d35de468c41477fea1bf270ee1cd572dd7e22b35c8ae86bd462d29636ffd574fbac5fedc34d1113182413a67fe6b3ffe7be1b751fac0a9705df1c9cccb2a0f8d46dfdce61296505f477fd2a74a69b3d67f4b3d0283e85afcdf05c0a334b3d793f85af595320524e4be967f6f844de51e3e51dccdbc8a2b622fcc5df7fd7b28f320a9fc1fb5088117e77de5575ae52d0280e79327f07c05a2095df1bd35575aaf6398120cc86f7f4bf51b8f)
(br 72
(pk 9 25 0xf48f8357a1b629727b90b5e05f476d9fd72fd2f24e11027aa7fbdba08cf8457e1c927ef4c80bd5bb941bf975f724ccd6f202d91fb68ba5fa9c37fb92feb9fdde674bc66dd858ec91de40532da517acf578cd6b5de5471377c1237cfa54399a49c9ff56799e37bfb725fa5edd33bbcaf03ff024147f27c9adf6eebad46fcc867de49978d79791088104a77ece1fdbe232c8f9479aca2052fd3e9a26d924eef014b6e9fdd93592f026648aae55a3cce9f5a80a59d89f7c9a8f3b4b51cf5326701cac4ca3fbd135781405a2188293222bf45499ca3b9d32848cc5a5b264ba51f156a2fdeb64628fb65fc7ebb55de466093fa6b96952d7ac177bd2a7f79455d6ab9e8b5d67bffa74f817994aa7dde970b0720949bd37496cbc8256abf4b3105cda8aef27abf4e8fb952a9f8f3ac5d0fabf6286f8f9df0517fee46fde2fd5c8bff20b989d2953adfd3e1d74eab8ff14248f85cdd233223c5d570be8aa572ebc1)
(br 60
(pk 8 23 0x621dc44c5472d1d34ca1651d7344effab3d04cad73f89baec554ce967abd539ae4c73094c8cbf13317f9e42c99d76e4c5df0453c7b5cc4e6ef55c1a1d51208cd3245e7ad7a39d267a0904460fbd59e96674d28bd08f29940abc4ed479d7054d9759cc64a7492ef973c9c8becee6fd8a74ca765ca57228a99cd1398251f645ea204bce820fb3c913cc933a2a777a8adfa1be47218fa5bb5c85b65e64f3cbe3fb5cae993d1e7c55c8267da333bf3fc215ab511f11d3144aeb27454aa253b0468f2429790b68eaa76ab9af159ac9f35eae51cd73bf9716cefdc5e4abea8acf96e3e97da19d279d91df9fd1d1c4e9a5389194b6b1f15c17d9dd2383ec8f08a6f1c9beefd76c88f5a02d97799c56873e2dfd5a9bf33f29b)
(pk 8 28 0x4cda647b0436bf012ddc54e4d69942cc55e26376a6f295ccea226497da9bc0595ae2520a6b052470946bbddc647116e4a28f72ff7c7d37f229229ae83df3250c7bed7ffb8a9d327a7f8eebda7cab8220f7f273be6c4648fb42533a49bf35cc57122f7c256ca23a5ab5cef92cdf4af5724531bdf8cf08ee52a4d73eef9bcf38867241eb0147dde44757bf192814e9245f5195ffd7265ae859eed73dc8a65de749de73caa7824c86f5fabc4c72a7014bed47bafca2d752be783bfaa94c9f5dfb570ded777cd857388de020f88aae994bd5e9f33)))))
(br 90
(br 139
(br 103
(pk 7 16 0xc52679c6f7cba4be3e13199584c4a43f2fe084f68564bc69dfaf3df51b5565d35a2b8f189572e8ad5eff83ef3fa3d1889a3ec565d77ddecf9a295e6a5e4bd8c88f28f9d362377357a6b691e666d62efa091f7126d933c66634e47d1e23eaef9f0e7df4fb8a3d2f4d3beb5b5ded91981)
(pk 9 27 0x5f98aab147e8dc938d4ed4edaf2274d65e77ebc9d3665a52a9328f97014d22fc4d4e223654df1e589da3c37c16542335ba3f011b00d7a246a1257a6a5e370b1c4088cdc020076fdeaaa500afc99373f7ba5e131fc2ccb9e7eb11deeda4b477ce9b25e6a1a97e9547a169b83edf0ed7e035ee61cd7e627fb2eaaa57b888d4df55c7efd3496a5e8f330ee684c4743ef6e3e572019bbdd8a07c2a47d29b4b7894b9e13339f1886ebbb96e20cab5fa5e20e7226e8108c7deaed34f27e17ec50cdf8c78994698b5e31a6927262a3a55b8b2bcc7809f3cd3e76fcb71300c91df8d195cfdc01765bd79552417628625f3d6248cf8df2bca535799f1f809b7a1ecd275477a88cf5d8bf31173945f9faa825b45723a493d387f1f3699866179fa760bc1449d6b2e77fb82ed977c6e46b24e3f8942cda62caca5127a69aa9681446e608afe7c05950c5a72e9e8834e9fef54fabba3e094d3b4485d6520504a7e549c1))
(br 145
(pk 8 28 0x13589cc42bd85d974f8e48f2379a3f18c86b4432211dd3987eb711bcafc8f11791ed0149a35a9c44b57e65f3f8fc639d17f54121776a692742cd165c5b3e73760e5cc9ac57b0d4f85ebb8170be9f5edda74669aaab5cf18aa3883223a9d6e917b693fc43522b64668939affdc3e73e97547ef36cb02f046582e748b90685e11235fabb966db90fbc2f886050923fdd3a3bd3a5d4d3d2185f24e238dcef4edecd165cefda82e2365c7ebd9a31277b982e0bafd35b24b233f94929a26bda59da7e3e1dd2cbceafdc57b654f90cc6944bc595)
(pk 8 26 0x3891ee677c1bfd72cb42d7e5a7ad770ddaa3e05f0f8baa742cd137ddf2a3b351946f3e5e5ed88346cb747a5a697efe0dcbc41553b15fa92ab968d9fcec5a77598fc055dd7a3c08cfcb3e10b291faa3557a599eedb2978fd25faf4072fedd0b83537d6ab57ef40aabacc9388c56ef62663b653bcfedd159df8d4df3d978e9b64972a926ecd2166f681af495ca9d491b3b4d261b4d7ea4a2434d15391f76353f9ee375e858ede8fccf9792d88144c97ed0905f9d88c1bbdd949a2a7492ebd44b2a552f27fbe174db685fad1315bbe89651b3b0219da92f8f99f5fe4313faae3f1acbcdf87f955e349b3d6ccb5fa928f1ba77eb2c330f835e8557bea9662caefa4a54b67c5ef75df6547bdcac7bb23df2ef0491)))
(pk 9 27 0x95fdb77ddeaba5a68d9fe995783e3f4e9dad40d5f8122e9346b4bd7b1bc8bcdf77cefcc724d6bf39abb9ffae37c887febd2836d4d71b3b4b77cabb9fa96b99ca79331b7053d1ec2c05330bf28e8aefffa883ef86aae3bf225f01fdbbac252e2ca7aa735ca8f359108959b75136f1f23ccc51110b82526dddf77d613aeef9f35cdf3988bfe2e50b1aad5d6f6d32337a96ee9de3d97abd3ed1005731da9fbd3665d60168e37b723322f7abadff1f57e32bb0e8ebdbb2cfb02fdf7185933121bde512f4997fe450ed956bdff6c6377c89324d04afc5af46fdd099efded15cf512e31526b4d5ec720ebbed67b653ffd94917a2aab9deff11b1468bf6dc5ff7933ea893d1e5df2ebd7cd7b015474ca5a173e332663e65914dbf5934886c79d679848f55f9d2abb6e7326910e9ef36eef990269c7b67481b8cf6e72539b7efa69e869b7a38e6467cef899ccb4ec44f251fbfd686b4d3d57e0d378eff14f9c80b333ecca1aefb5ebc1)))
(br 84
(pk 0 0 0x0)
(br 106
(br 174
(br 179
(pk 9 27 0x2a8d40a215ed358fb93ad0f3e77151c4622bdfa80a043f878834c80b45de08eac1c92015a227f31345ab5ecd20571ef8e6566ca4b898e286feb9cf29965469a4e7abfe3bbc9cdfa5596ec0d66e93d452c51f4563577dd81f2c4d644ccc5f45469c456aeb3443bffceb954faf7df3be2280bf38232cbf454b75edff7cefd37a2c629e745541f16ba69ad65bbcaf6f9dfb371dfec9faa3aabd38b28a4558148535fbe3f01af695730a39cfefcd102f7d6b6c992994974745b14b63e137717ffbe62f63ac55f677ed9558d69d506d74d3454b70d55e48fa367acc4f594a39b20679ca758a3a7a0a3d730a846996549d46b6555ea9b31f5ec23926ca3ef448fd5144520326ee653caaf66fd594e28b270a516d9a3b153eee08f48fbe78255b28ab3e868ac14f14b19280aaadb97e9f16de4375631351b67)
(pk 9 29 0x4d0d9e988ac7f4a7f05cb16af647b7d8f5371d2dc77dfe8a9179cd6b172bec6835ab0716fe8759b0d925a5fb8e2eb844bf1f95431636788486efb8bbc17ad1755792050854bf235eba4e9751f367c8625b275cf66875bd5593fa18de9b0b5e9a8799e7a0633044121e2ff15de953f868b90fecf4e9996e1b1fe44233a5fa68508786bd08a683cb0cd2704669bbf2c0efd19aab5dff3449ad763ea2fd24feeb7ea7cf5542e07eba06eaf5c62a74fad55702bacfe034b0a1efc10bf829add83f1196bbec42e394ea7d97e9acecef87e9274a3e5afca7d4f04936a36019bc032fc1cce339913488539ea547d34e0b178814f76ac56378140c6b67dd2ab505f6e051cbbdab21836fb1720d22362b5f83e1c7146bbc3cc52123719f14f41f3b111583c86becab90f563754094b672906fba55b74f83d6e1bc892ecc7cc533f6442a777a55546cec2e1501045fe3f37cba5dd26990cede456214d67362828e88d52acaeb955af4a3173cf5af8e97b6b98ddf07cbf1107a54ee05cbff74f98cce5))
(br 166
(pk 9 31 0x770386932625fad41757b435559e64a6640eca40c8d6995a629fff7e4caa8ebff37e6df29d7600c68074e858b71199758b994e21bb694a3a657b2d4e88c14bbfd1b4b5b56f4788458f29d8ec4a65233efc3ed4a85cb0376a2ab52650aeb2dc2e00c46a97e39aaa5bbc5d3277966e9f827116c7737e1a3ea74c6d58de174f84a75260f882ed577e8c6f2ffaae6d7f9b66b1462b4d10386828419d47d263b967e1df32268dc4696e3b535d66f84a0aa7c4547038de2d40cd14f8893f326f8de01d1c4f28e41f8f885805efccc14dd4e37befd2cdf4fbf867818c626ebd59d4865f8345c346d58af675cf9b6660829ff8775af404f22afe4b5fd51e0a6e3eb89fc043e934f9d4250b98dab333280c4532272f3be05363176e7a71aa15bfc2b65021a2662bad18ff4fd04d8e58c6ec8af15824570995e4e5571ff90768a701db8a2748c6b5e89bc51cde6c2b553b7b86bf4f5b4db047236033e115ce91f4460fbda76f9c566dcff2dbf42b7eb190c26a3aa9d8deb254bc86ea7ce558d1d8b78ffc04ba8acb554deaf8c994bcd177d6b35)
(br 182
(pk 8 30 0x3d8255552cb8e5ee9577bacdf538b6d5eb83ceb2f7a2a38bd87956d2629d9cc46bd90aa7018fe09542ebecba44642a74ddd8af2978d8d665571a504359af6835979afb94ca0bf8117c1171abd1764283ceaab9fd6e41960fe946ceee752ac04fe994b345e6bc39fbfa862cbbdd9f6a65c242e769acd1399b76f84409550b795a9db6a0c58e74e2a50d655b568b3476aa9b776090559e1a9d65202d74be8eab883b4bf014e9d86cb3ac85360daf05)
(br 198
(pk 8 33 0x4c8296e3d945c535a9cedab1d96cf8de031d9dddeaecc6eb553fa9cb7109bbb8aae42edd354a1a2691499d7458c76a7e09ab7bd784d7b94cebad406a79788b37cd1348296e3db88ee512d60a9cf466b4a14f87809ee512ddc47b53a7d35a09efb7cf0e99054437fbf2f9b941373ae029f731894b04ef994eabd9e41710335cd8b7f520b5d9ebf6d3bc08ef3a6e637d4e8b2fdeaf203410f26b36c139bcb57ee51392ae7f844d7733efe08980cd14c80aafc55e7dfbb1f847291b0a355a41ab70ee08ed542bb88b8762fb710789081e06fba73bbdc447059eaa365d32401ed4cbd1264259ec74341513578d829e885c420949714e89abc046d270830d6e20a751ddb9223aa57a3ba2f7e0beb47)
(pk 9 28 0x55c4d16eb2fc5f87e2e9207f5a2e0abcc9dd9aec52940d2f3b4e9a55e3483b9817c1f06592cabf13bcf0df39b6a48ed9fe6781f13b79c6d822ad5745edc8697a7434ea416d230500e28f102c14b6dc46af130149c0d83ea3bdc9609df8b6bed8eabceaf452f0d04e0a645c0fcf255a43b753b80a93889ecd70d7a3fdff1019d8ade53584f8b9be2c8aedbad4ff4d6f28b925286e5069d365cef0e8cb160da3a64063f3b91407a6b1a99159d8298a131fc16ad3a22495a52bb0df9e3bf5631cd322b3b4d6cf979e884b2eb8f6751fa48acd2af3b0165bbc9381c48e352d247b4c87b763b654c8ec0c0acb8bc11e703e79c5b97a29166b35c773b48a0f6d3289a0a95ae17e2b5494be2cd717f049f09208190665c94839e67a65270e9b4e234abf55b89f14907c56225a3b9a5e41557a5b3cda066b9b3d19ac01e5135782a8583e9d048dda9e89a237ad4c69d4fb28dabe64999794e4d778168e9f0f18e884990ec13d19ac0eeaccbcf80ae722932a3fa96c4da50553a8b4cabd6a9784405eb5789b2eb5096dc07694922fc8e735d5168881c8b97a64938d8980cd14b7a83cd7dcfedd)))))
(pk 9 28 0x6a59a4edc46f0744794df7981ccae20445121cafdb73f8cc129ba5e312cdda5e2b4dcff1b1ea5fe41b94b3e3b42332cd4aa3c567622db9a236aa9d04a6e978b92ffd00a76cbd8eacd4a274e635ed8afd29de94f2c97bcb2a2f08d68e25ac66dcb65ac525af42710fb02327016d45dfc9bf7e8d1be6cbdae2f76550dec9f68c66c3a5a23f21846b5fa711b47e33cae986881a9c990af307df7c3fc34d10740ed3947aae325edf1a2efa53bc5c09f31c4baa77aaff29fc073c3a55434eab3131feec8bd1e89794d55ddf1f3bbe0a9a7a1a5591e55be77eafb75c869dfabf128e290e5df3bed2ae4a96a4486bb5828e91bc539d2f35ad2a1d2a8954b9417f6b04bfc03b53e8460e0bab55f8cce679937a7551cbd1685b21d36424b5227f52edc1a2ad5567b4097fb3cebef3aa3c7e26ab81d3422db2ca7719cc4d4a9622eddffbf08cb58942d5731039cc0ef7845d847d14abadfa04b9436587747e3529df262e5988a95b2f26d3672da96afe393b8fc1))))))
(br 102
(br 134
(br 145
(pk 9 32 0x54815d4eef8d298f78c2e8580f1bde9a21828e3ef5a1ef56dd12fd1f598f54ec1afe967363a8de44fda26b36282f24e03bd6d276969a7a7f6acb56a8f8eb2651eacfe3afbcff8f2847f6d9cc2e0605d8e7a1e3de301d4c4bee6da4d71cf82e4f0287587ad29b8d3e73ef7981e7afe4921aa9254af46c777c7b25c79e76eac7aec88d7534b46f030f24756c70d44951ba7cf4d13f87827a700ecc7bc63d76273a639e81e21a6a3ef44deb4a147bc96818d6e9d807eb961d2fe07b76d421a3db55488f7ab01d4e2d5340c8b1c857df9b6053bef807539e8d2615089ff4d26bd26e392756066898e51bde300dc60bdfa9d07b57b43d1b3e764e93099ec220aad5b71ec5ca509d84d126f4ff7d2925b44676516e95c89ec70ba8cb57ff524bbe3d86b658a26a3553774a11fa3d8ed7477dba22d90ab72a3ad5e69f34443278b9da7302ca9374f9ff0cef873d59a58ec50885f2adaa74d13c0a68a7de62afbc7e76f523dea2407a571e5)
(br 135
(br 159
(pk 7 24 0x75997f734702f5af7e17289b644eb4be572b553a6a751b85b251e5720f9c697c5b8e175a89944db06cd53c491bbf8eb28c486a8d1e0a297d246e251255ad09d9fcd47f24a8e5b2f3bda224698d3eaa965aab953b688a3706e4f0b4d94722aa170a14ea5e267ecd46eda46eff284a3ca528541ac747705e944d1b82b8fdb2a71aa8d6aeb0dbb34cb422a4503)
(pk 9 33 0xf81702259b51e3e2300c49be8dc0663bde4ba31f9a54e68e53cc9227f4ecfe10d125580c6a6337d46b536ef3b345ff1e63e02ef345fc49439a2183a9c362af6b2cbf569a3e8f6692b592aeda2abedf381cc6512d7fcdf7e8abdd298032b47b8cb5ff59a8e791afd3601d19e67e1b7f38dd912ea18db63f3b1b4bcf3c7249a8f2d496527faa440541d96942acf3348a371f9d84404df1e79ba8ea73b7fd2f74b54a3ce5019a2da0e36e8d2554f2a74f8f6791a8f55c7eca4d1349d446f33b494a11b353ff7ca7eb0340486751b96356ad12942a39a2ef53bfe3d8224db571fe377aaa9ca6fe34bb00e6aa388b290d7ce5e4bfad1ecb8e15605a4f925c79bf3b25ea69429f1ecfee33b9e5127936ca0ba5b75c67604ef0302f2d45c6a3ba9fcd4a1beb0352f02c73ab567635779e76a48eea5758bea393))
(br 105
(pk 9 33 0x8f99489866dbd43e1b0df1a9c44ba4dfb5d4eb6ebceaef46eda04a56c56dc15319bf05d4e91d3ad58163d86bddb7941585c0b6a2bfce37825fca56159b3ce6332fa9c2eef49890163166bf515d246a18892203fab3d1891bd4fc6755100fa8db62d18d5d65be4224af8c49d550b22512982a5ab59c635b46a3a5fc364b1a395db99e61363e232c09cc1b4f1e015579a696ef518de778ba5527ca3cb54edb529daa8d5d63b73ef87f449ffd5bbe73479b652dc71e61f32b5d63affb1d251e69b56db1b64668a69d92c6d8136538546aeb2bc35df1265ef9cc98012b37e1afd3be352a8d1ec31abac1577ce79e08bb3b91f38c88153ed5ef575809e46fb1d13d54ca748158591539963ce3a505c08873a344c22ecf29bb70da16759d2b5a455786c0a9cae49391fdb86f8c2eda353d72d1bd)
(br 100
(pk 9 27 0x52bbbeb53758a6ccf5363b69d5de1b0366bbc2953f9638fc03da631a403f24fb7b7de793500e57be79b3070d26dd8363c356d71b753a8f1cc0c986a4a11dd1f0301b58024210931b7357dbd54ae31f88bbceaaa92efb1daea75b51e56011ba0b457495af94a9c6ef6d4d03809114a92865b479124ce3bec05a2bcbd6b31eac6ea3e8977a9c0390a559eaf6d1a10cfb377d7cae98fa15b1ea86df96fc219b4aa9c5b5f6a5d586df98f1ba561a3bfcb9b1dabb5a8f944273f236ba6d5a8edd0873d0b538564dfac72bdba4f236951163a2baaefd02f8c7e0171c9268399435baa603888db3d8c6eca8866cb47e1081ef95e7fbf4a6efbb23ecacfda35963be0f7c66342caf560ae3e1b45debd24c6daeff97253ce10e3f8e2bc566c6807d51efe3f94e034788604eee01917b96e34f28e700efb2693528372b7429a8eacec033f9d89a2422b3c04a5d59ab4347a7db19542e9a6fb2fabd)
(pk 9 27 0x2e62d78272cb5ff77ce6559b7f554347e94279af6381a24c300dccdb30f1d00f14df2141739ee9def528f860af98fa47d530e249d9b94d591f94b5df765381f1b021a8594795cdfab35a8d4350b1f9be939ab9d1b7de01f532ed1672a071f94db5dd2f553cb32a8e1b35e65a896915e06771ebe47e537e92d69faffb0d539e510d00c996bb4cadf32c49ab355553bd03da184aaa76c31db0f56d087b6ae75ebe4d5e3912770efde1b5a39b56aada0e61b7e2ad12f4f3fb2f087babede65afd598431e57810df7d12fe7fca7137fdde2af57e4df9d96843fbc614e4d3a79bb25fb4b56b29f8c0e954d4977f90cbe43db42f466eeb26854b489dab37ea9c9bc69ddd63a48151c25e4fcb0dfa92e32d868063c4bd0cdaff89d1887f39970ca3fd3566a62b281c6945526fbd14605e69511aaacdde8f4bcee3d189549cd95e6b355718f5d87cff9b5a54eab8682e2744da175eeb681538d41f00bad86ef8905d4edaef8bb9463527ca3cefbe3176a24355efed1)))))
(br 158
(br 174
(br 139
(pk 9 31 0x254363275f7db29b9bf4ea6ec511a7cf4642e9fa5534178234dee9a23264a85ea86e241912873daf719a69a75644bfc966a2586fd622bc1ca34517a9c873951980bad1f378a3aae323544b426fbdc1f6d947d6b1c8df3ec1beb3bf2a03e473a514ae2e0e982e6997b874f79be7907d57eb209fe37ea7ead0e9410bcf9ea6a77e527de48d1873758efd54d6adb67c468d6b448d4c6798f865ebff022c565f346145477ceefd19dd8e3e9ff27fbf15c8ae863f8def2f7d59e63e1cb19df1912eea3ea1bd572ac6dbf3be506266fa5392dadae49b8a3826f5ad359fcdf373b27586e6305da331947929eb1277cd441f57ce33175d602cae60d45d75d1c7ca39f651d281f391eaa233b70d9b66b5286da5e67f4d2d4b7a958f5652ff8d5cc274a20cff4aa9c2b020d8dcf2a6d914c5cf226ec9547c327eca3f9d8adab0be9d0d53b65a4733315606568cf9288cefb185ceff93d54b3a2b2d625231cfab06fe98b965834ff344fd2a3f12225191258d6cf21b64342e194b1306408fc0111f2b426522553303e0ccbf52944e25e98a173f90a995531829e554f6bbd94a75ff0ba64a37a7626e61748834472a24330bcfc18b)
(pk 8 31 0xd8265afe8dde6eb4a9a72d3588de41b9b53a69cb7928e09bef724e6883e3d4d33180bfab91086f14460dca31a2a245cc51f302b1b946b57fc8bde6698e46f345e7ac175058aab550a1798374e88c9bd0085e12c8a7d3a517a2e144f51626020f8f6abdd4a2ad573315695219b03edb3e9adcd473204cba6f5636bad4a367a91457016adcc32ec73ef8ff88c1104dec511ed0e6abad1f52bca6b77c6dab8901bea197a2ebae693e5606cdbea688fdde3d76e6aa2b6ac05fc1ba685c17bbeebcf28c4b63a5ad0aa8ee2306ef3367aa3333454aeb0326fd47b129aa777cd4044e6ab6bb2a02e2bbe09df4e69946f2ec95b58958335946f49596266f9abf307c6ca39a2af3c392b4480e5))
(br 180
(br 139
(pk 9 28 0x22e7c29656c898de52bbac5d448b4e90dc58dfd97fc75f25261722cac2e808af563509e505cc5eeb4d72c1c5eeb378d14cd869b34fd677c8b721560402229bd3d78fc221bb56b3f93ef426ec6a961939586fab27d376dc453dcba4fe501405736862c3d1a6f9f6342fe15e579488883016297494c8bda3f7322e592f286dea6b0a29ae2a55974852378c8ca67cba4c5e379fe3f17512399e82bbfed94d75ff389f2b2be2a37bb0081535f5935eec7c9f6454168b3936accc6dd6dcf4edae8fc72ef34b56558365c1004d805de058e42fbcdba99539fd35a77be7645968ee05c7dff75cbc9ac353785cfbb56d90e66c51a576d75a6b46e26d90bcf891c3226a2ef37dd621776ca85dc159b8fe3a608266f088c82ba9db2827f47d379f67e92d3e76efad6eb56822b455de724beae133de7c7f83b71eb6ed98b1dea39e114d6978bb949f0346132adba82bedab4b23e2902d469f06a0f581f011fa5e8f91bcb9ac9f22a3728ca499fe53348fd2f6796bccdf3432c6d3e1775956026f95)
(pk 8 25 0xce33e51353a5847bc5b320e5e811abaccb9e32250bac4c23bd657645944fe3fd3b644d9e0c814cd1a54c597889978deac015396834d8653e96bde7996afdf25ed5c9074ed398474fb56b56adde9d5291063967b653228da933ba6ae8c23b3a47ca3d33aac91cd69b467897f28fac11cb2a3d264acb8233af65601116a35a075e696b308abec0868c898cf1a0aefa5e11dab15aae89af))
(br 186
(br 141
(pk 7 26 0x2bc964faad4e7f5f29364569dee053499c7e055244de84c5c960437b402ff2cc88f7ac232d7ea4a8334ffc17836feeb295c898fb55e051922daf5704e2d5f32399e94db4ce9239ccbae081bfdb5ac76c320bc2e6e9759fef70294cdeac3fbd1fc65571bc7edb6a3385b372f)
(br 151
(pk 3 5 0x1ec5815359a4d1)
(pk 9 34 0x264279475934b3dd57344ba45e8ffb66be3994fcd7ff9fe1b0da5b651f4a9b79409aea67a82867628deca46c6aaa0f930155cff8a8ce4429f58992742c7bf054d92f874d2befc5b51a3753a542e83ae02674d1fad69668cd61b016c9bedd799a2a71155ddf45705eaaeb7fd8a8a85d14c4d32028dd8a3f0b90528a3e7fd2bb689b933a56b0b9a20be6b4d33932f311b56820223946a327b9cd8e192d37d3e2305efd4d6ea0aa8d47e7fb14a61b6c9be0a1fcca2445158b074844518fa8c4c32da4fcd66d026c369bcb09cd32983aefe19f2888fe323b69aed4459358c8d75c0a6d894d0b82f33e78fe6286a4d62bca4ca4ba2ae5bdc1db4b7f8b1cea9ab7b9bddf1bff39bd72ae4259ffc62cd7f8ddd2f3cf7a7259fdee267e0cda98aa66899ebcd205d08ea352cf8d5e67f9a45e5333bac05b49b2d24aaff9332da8d151a2db23f2acda8bd94daff75c12d47fe084762815966d06174442ea5758d54603370350f95cb288c0a22f3aac94af69d3f809ae179ad9493620cf89cd665cf35c9f7358ca56a8cd10dd063442ba6b4e8090c02ced9c70cf363a6ab19dbad9134d01c9d1526b25775c8298fff0d96aa0ce6257517580a6b37e2726b9b8cbd)))
(pk 9 28 0x1de33493fabcb5b5362df39b66708cb5355e99a328ced449f3b5335f562196c1fecdb5462da48fcd80e78578b73e0bd465a02a3bacdb491bdb4ce6c77574d691478e13a499d66634c82f1753512179acd11169ac42cf3fc46893fed319db56fd2d4d51c11ea6dff4d31651198fd5e9a029d2d28c4e435f604e46f56094d8e0233671d98d22a831b529f4764c33415f645b1a6b0122fdb92f4a31b0d9eb3866043f26b308b198f163daf190a59a8ad516b77d59e8fa940b45419afaa6dd6924d4982493f0120ed33d572996587fbd2ad9c2ae527f736cb3dd66762a5a4b6abecc6767b5eae2e9553bf2a98288c92e080b1998559ba6c663f4933cb3d20cc82f44b29dfea6bf58d4673d49aa4c8a87a6d3acf19fb8fd576ea094d252d4e107df5ce64cce1b4bef19c6f286d157f011e80769ae6aeb6524931248e2a9619b3e3d1b7e7a9ae9a534eb69eb9498fcb5469233529eacef727f3cd76932b44ac9f6d3b33b29348edbdb48e6eed5a6aae09d4d2419493389a6c5735e0f7c3309976ef9bfffa9c86f54918ffaf55ecf2ae2d373d5a22b4d6cb2f))))
(br 118
(br 186
(pk 9 34 0x115ad39c7d1094d76d66da0584a33931e825257d5f19562d2c8a812dc33aa4179a442689ef1e381ce602f157ab393ef4f5024fb98d12578dba0a38d2f55dabf2420bc580b2f280ce34fbf8b72bcf67ff40178e7d52172ddd695017782f38c988ce6073ccbc07246a3f4623bfbe67cd2bb67e9d291d6e40563abd4a96a27f3f59d4ae7eeeb6d1e2784413966c6f4bc11cb05bad3a676d357b911741aea9ab12be723ea48f4b1bfd088db575e66ef8e604a7af44a3e51e693bf8f3e97aa4caefee93eefbf99659df1ed280a549e256a9f459bbe6f93deaeb350e635ef89e9f638990a3e9a4feaa0bcbcf62c7a9a0a1aa1f47ca6e3e9fc42356d63a5e07133cf7d2d5215f5cd77a80bbe1acbd544bdbe6885c447b02bcc032c35f5dd0db96a90ae25cd77d2f9260d649f3ab1b66f86a5b2dab3604addf50d65e92a5260105c8f792f09c492faa2296e37f06fc903f2d285e4465a6a68b8cfe1746ff36d04eafa93e3cfcfae538d96a42e40de878fe55f536d3e6ef59122e2119a540eca3ba54af3ab779bbd67f2ada8de778b94b34db124dca13ccc0c8900fd615d4a3f7a8cd2d34f57f174260717d7294aa0336f687c1)
(br 174
(pk 8 21 0x3f88a8bd6bbe715651c712499fce46d83fa13ef1ecd01155ee50f54535373aacd2d8e7602ca26ce11528dfab0926db751013b7ceda660781e268201334d3cead8f240e1725eb90728a0d7562a3985d97e71af4aa75f6f9db5e4fe6b16449b5fd0594213986704f5b4ffae3df2651bd9ea4ca829cebed15c73264107014d34b567f01815241fdf1701a6a24edb58e13d77251747302f4427a198ff38bed0de94ad7ca01f228b3bac5119c129cdedb)
(pk 9 35 0x37525b4d0b745d3fd05ef1a747e536d3f98d6a410c5e86bb6ee94ef194d7b5288c2755db7feef6710c09baec920e979c7ab4b00a18d467c4f53a751b80c2eefe33ce5e11bd80e507f76c987aca86ef31a69569692394bd07d453cfb698d2cec4fd72089e1b8440301dd6acfe5bbdb7a8780be5416710a7528512f51c8da2a5387d49b43f827b0f297df7e89567907b8d34c65f72c55817a1716f240e822af571603c221eea9dbd03dfdea67fd1565b29a49440fa955c0f9aaf0f7c69607838eb3dc165136af1c36e53c9319bf4b52d5e11f5010395736ce5bb1c1bb5c1e8bb306d2f6e878d4feb57fcf24d3436b52a52f59e497ee8120a949f72f630f637ab14a151b114bc041c03735781b5785d4ae3a4ea9b3fe44f6515f3e45ff458358b2e83ceb0700ddcc73176daa51604278d5958cc7130bc109a081dee3531b2aae0f09cba525e97ba63bc89a9dff5c9780a359fe4806cfdf06ebd1571d569548e12bca6e335f6f5f9dc667fd31c3a4582e021e1384a8ae0702d2af5198f7cc54c79f4b2953f5e33d99f393c67632593295b6ffa486a92c745545bf)))
(br 166
(br 174
(br 140
(pk 9 29 0xbf576dde4dbdae5f332d51a64f26404fed10d5e5f30a933662220c11ca5598c344aeba6ab997563e89a480e29ff5aef1cc8c79f36d1f4ab4e88c4d573fbb3bc1f3b031cfd46a54f58ff00d5d6ab301cb068fc7d7fc17847ac2e3a4d300bb29a58d4f33228bfbbc4cd8eb7a2acd9a6267fc27b77f0155de699095dd99994a61a9647d52ef34c86175b6533d1d582a6ac88a94cfa3359df98d5d603119fc34dfcedff7580bd1365b15c65019d279d54ddb711a7524b423f2eb55c7e3a8fceee3e96b56230a5e4ab02d151377944d8d4ecfef59a3bf280d49f2922bd4dcf38f408188fe5f30dbf8060b1cfd4ec7b35d6a9cf00c7a7fc0c2317437cef71bdb248e91f7951a700cf395cc0331f788f88bd7f00c160188a245510fb1eb2cc8d999117789b1c6f3988dab22baacfe9b8d02ef466262377a9ea46d7bea77bb1ef5c1)
(pk 9 26 0x3fa98de9f512d0dcf00c2f3b0fb46518129cac7e7528e588a644f13638c7769605219fc7a76a3aa63d998c967a3553a2b80cf44f49fab0dcc9987fcf6884dab356c67a204440605acd2e486c72f2c7493f88d499f345a9a39e755188c2f8689888dec74b2689cc838c61e5abda862afc917b292dc7e86f3924eb5d631fe8c2e51cc95234ff7a3983bca6eabbdd0bdaa91f816c71bc4f3189a8d2a07f4534daec17955abeb04defb5ab13d1f1e527563a54719aa4b47e1d2f40e863d2224a1be7173ddd95567320163d23253a148fadcbe73b5511b186f13df3945374d299bf1a066d11499608b56c529a9c8bc2faf6864572ad8e2da742fb1a59468fb1574d15de8fce7ce279bf1a3cfd13186945949fe1720e51b9aa9a2ef28fdd121a3e7b71ef253e82e5dedb9a346229de11895ae7c79a313e2ec62e9cc4f9926485791bce60daa9f952651f27fd1367ccf46edaf695110fb157cc0753941981b3db2269a76e4adb8fd2ce6ef3d08f9bac966589759ccee7c721ca2bcc82c1))
(br 180
(br 140
(pk 9 30 0x13acd9d9a6f40242ddce8a2061bcf135bdca22fab9d6377e334ddf9a82012647c87b422030be85887c6eb011957b53b6b646f3f90cea028bbbf62a35dfef3d485bafb865174e957ad6dba50a75e39c4ae5d2dd517e852f73180816efcc9466c8137cfe3501868c2d95c6a26377c7b320a6d61bb90af1b9afd137c2ec766911a80dd60570247ed4fda726f79db3c51823d3bc2bb19ccf45b93285e357585d0b174d72114e683b205e64041b4e734126172ef1442ff502c118d97205757b283a040ba97b95227c9f5105e863f54bbc8ad4e7b703a42d453e0a9cdd63513778469c22b443d6cbd122659a511334ce6350237bfd9033669cd944749911468e7ee9ba5ad49c86fbe0a42c68f1baca39f1ea19bb32a70d81008d052060526f3c9ac29b581582218446d32cf4df9cc6a928ae90f478de9cd346a031ece9d954d87a46f605aa415df77ad)
(br 113
(pk 2 2 0x19eaf3d)
(br 100
(pk 7 21 0xdd039e9946968fceafd01ebc7acd350f18e44cef95aa71bd5ba4e392d585271b18ffdf0fea36a7aa4b8c06effb9f3cbc05b75c51b644b57b6e54e9d21f1aaeef958c52b023d21abd6a97ad692fd6e86a75df6d650380bd7d1)
(br 145
(pk 8 29 0xd74f9c0addd8a95455ff554345734a8c431bb42e6ae6aae3f2d1eda19ab2da2b98c9f5a01a2f34aae21e28fc46a99200dfa1423f7a633fcb54c1bde0d17c11017b40de69577a6aaf3a3d2152a0e125ea1814b5469545777a7664030553e17cf5c61a072677be72d763db7a5afd6ac6314a64aba17f01d33df0888ffb617c69440508f78fc257517b937749a0e39679bbb3f38ab839eb180b5254ad4527988a7c06ef5485f058853d123df16bef05c8d19e6039508bcef63d28c1643d5e5)
(br 170
(pk 3 5 0x4480abd954e03)
(br 106
(pk 1 0 0xdd)
(br 176
(pk 5 20 0x22aaf4d9f31b3c72ef3fcb4466d97bf78d32763f1303bd55203)
(pk 9 29 0x4abbd355ef450b2d039d9ba4fe0d1e890d329557b6e0abdb6535e52be167ab749cca33e26499cbacc0d6cf159cd358527503aa55e04afd59965e598193e9575b6c076acdb32fa9bc017146fcaef03af614b569d4d1b3d75889ba406978b9b47af467ff42a76af65a8957a6855e531abdfabd9ba5de5a34ab3a559975b4434668b8d80414ead7b3ab3c1101caf441468d48ee5af4346646c2fa9d15d52eb6d1d46913ab264d02934863b95e292e95edb4149a20aef328eeab37e0150c171f052040f5d4ddd7b02db53a7f53dae3edd2cf23ffa630d12243a173ab15a5f017781d65f374a16441484a95defc15d44af05b641f6cf1c8f58c14817ece7097def587cf1f050a5b737c72cf344a20531f8907c26af225ea759e631b42913544bfd66d3b844aaceafd146aabc29014be8591225fcd1d5d211f7f467c6e915e052b9f766ac10f573443db543604ec559d4ed5ecaa7260fb227e7319a1dd0ddec06eb54968b4e5ee17829319eb6b65bbe6fd37da142db905ef6c88985d7b4e8e45d3572a03759680cdc1e644fe0fa8a25e8b9282702eb07d8871f2557b631446cfbf405ee96b6c5efbc14eadb97580a25ee3f3b13548a28faf65adbfb66fe3))))))))
(br 186
(br 153
(pk 6 23 0x5ed372be709deef6d5762969ba5fa428a6fd7a659932f7dd70431e54b3df509e6c0a0172b3c0a5e35)
(br 141
(pk 6 19 0xab3aa589e3ff273eb56997fcab356ea6ff1d15c99af065ab57937796b1228c9b6d0be9921f18e36acdcf89919115abdb38c1191464d83217aa41448bff1102314dd5cd59549f2f)
(pk 9 39 0x2af632c55183e0311a5552960c9b8ae6842f37e3afb6f731934de0eab311aaf1c576887d7f77c4f1b5df3f9d2b7064831b4e9823bf6b29bf3ff3ed54569617df3bbefd22f9d004654cdaca7e5a02a18b7029a2a57ea24fe37b426fdeef6dffb531535fe3424dde02d39954ce60f8d12b014fcb737e5a0cba84eabac6a53cb7fdfa7ff538dff158c5e6ca6193fc6a0577dfbab1faff1f805fd94867b66cf7b54544f26b6fa8b5e8a2a08a68296ed589f2284ae75977011b193560c9b0e913cdc5a13cdb7ef409c47dd6d954934fb36bd191f47e0ccdcc6098c98d2aa562946abe7e37ebdb5aa24e6966fd66efcd671bcc2d192198cea719bcd9e6df9a27ac10d80d92921b654ae0bcc9cde55b567537f6a1d4dffc7a19278dfd9bbf8e38dfaf4dfb56534574ab1512b511af268db2cbc053d402fef47efd5552b8f729c64fbd1db5edee8a80e248ac118d6e3565aca231b7a0fa69bf59a95d120bed54e9665af13a32d5aaa2bbdb7e9bf3453ea6efa5f9e26537280cdb052f20c4889340b56fd638d55f57)))
(br 98
(pk 5 15 0x8b8d4c0534eab32d7ea58fa344aced8e9233)
(br 192
(pk 8 25 0xbb73e6662f2890aaba2b885757ea3e1bbec2b9204fc70b004d86ccc27ff03ef722172bf56aabbdc9e7aaa82415a07598b47b2417a5bac1de67f7ea9806963ebccff3a3780e4f457599da5e269f085072d38e4f78a26c4ea8a0999c60456c601c052d8c4d1f00a75fa57ba2d350125074fe789bc628c120c9599d55e4915a3eab81d6a3ebdd5498d62415e5215d67f578fc6a10a566d54b48ae0e82b33df5)
(pk 9 31 0x5b83f7a9d37277a35f60531be7368ee861397867570529dd58567a3be380f547ae44afab6ba5a9d0aa7d7bb55e97a192f1b579a2392b25e82057ab3d3512af0cd5cdabd932af663d2a93138d5f1808fa41262571a8d844c9deb563347229ea820e920ee99c9fbe18d57336ea68daf67513324eb46f9ddf20a4bd41c24b1f1cbc2660935a8cf6c5707b578c04ffe3344d34ea6427752d55ce6351f8d5a6808d6edbd13b02d1555e49c72f2641c4cd180aae4c5199d78c76671a48cc0e97e7877e6f3d0d44fb5ea09ee504e471b1deaae71999247bab59aae8ae13b1e0a5e4c838368951261d2cc75c709c72f738d34b51f3981c663699051a9abaf6ddd2cd573196e2676da05df604ef566ab95e67f391f19b68b713b3c6cac83df13a21d78d56aa2d75b57dbbc43ab8086aeedbd55d7dfa2058c9defce7190d8cef9b3b19db806074da277aaf013aa5e4971b3f564beae7a85e47ddaccd5809b00707be5577cde71cf9df6d262aa4f1b3cafdb))))))
(br 170
(br 145
(pk 9 31 0x850292b576835554d120cf934826a72417a50daab267f7eaaaaeb37fcd2052d6ad248424ed268f9a3ac9a3cb52a1290aa53f29c77924eeff8ab17c93666b91a957b1562e4c0acf218354fab0a7d5f74ad3dc0af6e5842a7d69a2965913f94a15550f0ef736ba9de51e05267f21a8c9206692d4d55991fbad52a3298e4dbd2ad5172441b293fc6f3ac148536c42d6aa3792ad5775a37daca6aa58ef4dc0de546632115c8a6456655a585e688a62e5aa9f142f892210bbdb02a3ed552d4bd60d5a52dca3a09298e70a11065988d347e5a689108d191adbb9d62f8442a1e0881956a37584903231e0be2bcb292140b88819fa9c2fb982981910beb51c8dea945b14d11b74f2a112354e0ba141b540da7190be36e37028b4a615eb1d252cc87e394ca2c4f46e3a4432bae0e55761bcef39cc8059521488abf302fb51345dde0629a5908074a76a744e5)
(br 139
(br 124
(pk 9 29 0x22dde1a3b84a7b759fc7f9f05c0a1b5ea328c59fd4e3fc4b14c1acfca796058c5a32ac27ca2d01ebf2258d42d326f9fc44ed1205968fd3e7485774c57c59fd0a131105dd6fd59a6cf9dd527dd60fb5536328b86bf486763f2d531164f1c26558fdb46cb512eb8f0e40527ff08bb9baa1bab008f28f10cb550b759b72c7110236aa9d6acb4862daa47737ebdff6d2bf2846262dd60e356c5132aeab24e5a21650b9d86a6abe7c0e2eb6c0726e3ba41d91593a6e02f91a431f8e4efac1b722f7490c729a0fbd5a74ab3e0be53ac4d4e9baa8e40f8be6e974862af1dab7fd347e9d65979fc3cda96365316dba759f88aa946b5fa2dff91f8eb33ad9387b2574b2d3771d663475ce38ee3d8ba0b0d927539440e17c86b30bb1d939d5b7d598eed341a1f96f91b3c82cf20eb3af19)
(br 103
(pk 6 19 0x1ff4b5994442a72ad7b3e2ca62ac79c51b15b9acc98af2e80a9fd10bb348fa922e242bdce8d8ef307d6649da17b66fa6bd177cf89e0e97345a9c4f4bc888d71ebdbfe9af47560f)
(pk 9 32 0x36b4a77fc1c327617c4cab10c36c9ceca655e3cbc0dc3980fb6f703ecff08d5758df2f037d082b8073c22324578f79c3742507bec0b3bf3ad2bfa2daf268c884695e6526377978db681c053905e3c6f28b9281613aac4592a1c810528b99ba467388f288b8e6320ed18e62ac69a9168929dd60a1be6ea31c8644ff449a6bf54aeaf3d1378e474bdca24f8de1f27e64578e94d4ccfd53de8cef4bdd7b71105dd6530f25435ff7e95755996bce69b97462936e93d18f03c0f393f2d2aabcd946ca1083facdf2188c447e97ed068e53728a8deeef32914eabd0b28dcd320e3acd96a65e66fa6bbd4eaf6780868e6a23203c893e2d67878da682bd68f4c9ba6240f4f9a835a11a9e8ca8093db7e5ab03c4de40e49c7480e3f0f834d9440a17207227927dc79470f24e222b088d02b3d3546040251c6547de13a53ae54af0d351b63f561084a355793cf28f0d13cdf46e0f14e4f0789728f2af0be0594eddd29d2982f8d23e548b05255e55e7203ad16bba69455911f8449e0c9dd31e9536684ab6acd5cca57bb56ca27a2ded947053d16f8d0f58547487ba706f999f2a22458151eecb)))
(br 165
(pk 6 26 0x113d67b60516ef15acc2f9a29a6e86a2566c5cada77d186af3a751c3c97b2885e6eb0aa7c1468d121e1c817f03c0d5e9d4c9b5cd4a3af140eca2352a7406ef9695)
(pk 9 37 0x6d031ba69da75b99e728d47b05a1529b2a4aaa509b72f2dd8b5e6d650c80814895b994f6069f22c9af2c791297eac9579979e76038b63ca2f737c7b6e8a301f21d2d20a95f16979e1ee508067ff572f0e60794dd85a7c5d3601cc80629919a29f4eb29348a373298fd4e9d36c35529acd101dad5bcd2cee976441562b3d9da6444b494289c5018365f5e6eeda5baae8f7f005c7a471ed69fc03233bc70f21544e7aaa7c7b479fd2f659a01408f6eb4bf7624459488365071db3771f94d571ec56ef32cd3a936746c18c165fe604668ad4e2e91c063f5512af6651b7285a10c8127568067fc98a23539a53a7559b3cec7e8b2d9651d95bb462accb363c0716eed284d3d8e5ed8d90cec56b3ddc7269470d2d4a11ed3bbaa53b1bff8eb5a85f1a47b2bac6e5bffab3ae48639d52566c0d6f2aa3f55c04699e03b41c2f8213a84e8f49318b6db90faded85fd594ae5d0085497b7736f99b669b674ecd5cb2948997e511f95e4f632cdcd9946cb435ab3b0ca4bfeaaeb799f9ac12fddf2eb110183808170a80d6655824a3f628bea380f2cec8f534a11ec3d9b4f9dc1ab572f7f0f))))
(br 155
(pk 6 21 0xd101cd6d29b14ed4e99639abaa97041e9acd7a5791e811335d326f89a6cab3c629bf9e9f4c809d9b)
(br 164
(pk 7 22 0x352d330de951337c7e9af5fd493898ee9ac97db7493946e13022d99264ba0bc6b89b9a9d322e45b44f5eb6ac7f031e911afab96137a838abad40e3f3bf7317b4fca18f91fa71fe2e1caab180724d11e911ccabaf163bcde1c8bccc1)
(pk 9 32 0x28e4c34ff67a4cb2d35c344cd7829f3f878a666354a13c8f2ab15b564cdf4b0de35e08f62b0135e5eacd249cd722374f98f896449498e5ff1f4294a9a75c84d7350018d83ab01ce412d85f4f8e516dca2b241a0f1ca2d3e68885358d45602b48f8d7d59e4599be7da1cd2cb60b5d20931ddea3567ce86f750167e07844ba49cd7175e41ef526754905e08878e9108fd2a5acf1981c1f49eb03c0df3bf4d87ee2bd5e5167f83e9d04a771592796531105e953aa7cd11ab3c7e2e12ad70a4d3ab46e9ad3e3b8dbd5f3ed37cd10bb3c921e2b2d7e8cea92c56aa1b033fcd35d04669ac5622690a5faf9d55d86d6a1f6acea929a337a927679fc04e6248d6fbf32ccf03f5d5c82dc521252b93a84ad335d4e233a07933c808d8b86f030dca13adab6b9ea3326150d6a836232d963f13553905d02bae219609ebe283b974e7ea7524e9a17488cd9eab16689d8e705f39ea0f4a141551d8d5688dd6413f92755033ae493e04732226248530757b5e80eda334d6d799))))))))
(br 174
(br 78
(br 134
(br 170
(pk 7 22 0x3a5b434d32c222adce559e3f41caeb0d81b1c1e4b06c1071b41e48abf532d28a503cb6390a7501aaa4b6ef521a74e6533b8f5030786a58854a02364620c902b89b602969d1b79b0d686af2e183dd887820f4e9cc1f65778d9325729b60508fa2215580c1a0e437fc46d5915c9a74856dc7e5a92f575cd)
(br 98
(pk 7 15 0x28044a837dbd1494d3140d0225412e9491dc9a8a690f3723e4c8737994093792f4412f581ff36745413d9d0c1291526c77a236727599c92b59e7641f34394467ca1bd0e44eb05cab226502214b494304ed4158c39934d0689aaa68e46f6714e080e46f395)
(br 153
(pk 7 28 0x27bbc4fcac52d3454eaada3d88cc58ed59343c4c226c9a698b96783cc4d153b65e9cc5fe5d45ea356452a2655b64e74a079ea6ee4bd613c09be197c9cc41e26d59dfbd5b70dd373784fd109e0a39)
(pk 9 32 0x77fc5375298c42c6d594ab07cb59e4d9d6cbd16d0dced4a6327c477a4dc9c4f897c4f1bd6b0dd377a29cabcd4bab1ab7ba8422db0da48346de9376d8f6d4e34a6deb00dac3cf442327b15b2056a12d3ac221b97e9dd59d98de611d2acb04497a36e664e26eefc4a45743f1c309e4e763c704d021bbd77a541b947736c27c10c97141a6f0a55725e4e0086e23b688aef464eac11d8ce636d42764c06e0203fd1eb653ae544d4bab1b39b1c5b86c9d154358aef25077e4f4937ef4979382786f958ea5327c36ddab31922ea10fb295d6aa71d20508cfb48ace19757c477389c70d8a3f96cf01bacb46c02491af5eac74312d4b3e05c8afcd5cd21c981f9709b104f0ff30997e0fef1ea68193f9e09cfe644279dfa9c689b3b6412734b2a85f2e5ec6d919f3575dc1a43949ff4424bd558764ef318f1d4e73f519c6ad9ceff2ad524932c27cd357a844c6779c1b96beaff9943c4a17e9f41311dddecf43c304a0d96734109fde1dddb6dfbcc6dede3e1144a1c06ef7a9bc0d4fe50257ea767907cc5f80fbc278fd9f3452e56786b9caa885a33dabbc0dc672a18216f5cd4a80dd579409a535787c59389e36f539))))
(br 118
(pk 9 31 0xb2b288f5d24eeeaa3985fda45c4ad789a2659aef260f7e94c39ebe39ae7302bac445d29ca8fc9a76065a6b9b29445df013cc15c6ca22ea3e3f07c45efae6f81f8e7a334233e4d0322dcc0a332af2a5aef96654a9bf75a4ad4b46db5a4514580d55f5d3a53018d8890815fab328bbd1f96432d3b34bd14df509e9a6911bbc27bac083c060e1575c5d5a8d2526f3920363b69db29ae1cfdf9d88db44d6af30f13648118ca2db0cc140831a96735f6efcdf09e1503d0c8b55ad4b433236d798163e63fabd3284e87f12ddded759658994ced8e4d639d89c5aa9c4a597b48f9b3bcc6243609efa5493d60739eac27b29265bbf4f18fae1cfacec99c5e945ee055a9b7bc1eedeb249309fa9eb8e6d85c0d3a75a2e3e4f8daf7adde6607bacf7cc9734efd3d95ab8201b6acdab1b1300ccca777e50167)
(br 106
(br 145
(br 123
(pk 7 24 0x6dbdc3f173bf24255381befd2ac3779333b1d4e075549198ed8aaa2e953d5aafc5f974db1f08ec8033d6ca9c5cafc150e3b09ca927113450b4d65347cf46f8b00c2f0c78e075a8bfda92c30fcefdcef3901c151f6c90b02c5b1485a98ba6700de82f0ec43f135bff74ae536a6a74ec6f298bae2267ac343b658a9505e77dacbf659b86f9f)
(br 158
(pk 8 23 0x298e737db16a7a753527116ba9cebdb3ca63a49b8a66f8720e717fee68847ad3ef41353bffb72727c46f7491fb2953d37be4fd5c873106cf97e051fbdf2844f7156f57fb70e539dc45fc58de9b852172774eb1d0b314fbd55717ef5d9ee767b35855c692d5753491114e95e1d0b344126562ef759957e34e74d99a1064c665adbbffab0127bd63fcde732898a3f8b22e7d94eb6dc2e51623b3be74a9d17de4585c6f435815cba62097586fdba95ceb22513fe6e1fa9c732ea50bff0e05cb6ce929f6ed9117e2f1bcdbcdcc53b1fa9e2d23a399feab22cb67abf3bc17989ab734fbfe959ac0fd47bd0e9f68b439c17a553f57d7)
(pk 9 31 0x31e56acaabf01b5cefd164fca8ef838a7ab8ae2a13a9a69d5502d9390d8e6ae83018ab7a55356ab45bbe754553a17c4af737f940972bbe7e347bfa26e1ad5bfe58531a96b4d58870f241429f0c6f43f1787774b141217ea3ae6204cb233beef6b9df5fb5668aae9d17423961e5928159396a7b0d6bbefcdb1570fdf3be6f37e235ad6a12ddae98bd4dfaaf5487c50714659af2a9f1df55e500a95ef9495419a69d37ffa028a5b23bf15c0b0a4d31ecdfb5d1dc0aff90c665a9223e26701f4eef28a1d952cc4b52a75944e6d9d71447ac52d7e2fc6796eb653105d58870519296bff37e3ff6a036db657b3572535e38d91744597f179446f8fed0cc8b7ad9338fd95d8d71d2cf00c1d553a3f3d37eeb4f9d47b7e9ab922fc3c039635ff3b9a24a553eeb47dfad7516d93d2332995df8d4ba7843a4e0d4d07923d8c6eae2438be20c8b2301692758f8ab017680f1c050fcdb4916dff34defb493b88a842f88d94f7d3e6dd2af56ac66d751f0fe48699d4f11bbd3f2c11c38b873965f9b3d671ef068be7f957174d3dd729edb3a3a98dd93)))
(br 139
(br 124
(pk 7 25 0xb97e0fc537c272af38bf0b969cd8b29b405e521a6b1cf50b3137e7c0f0fa9cc60269a7d9e2eb994cff07deea937cbf4e83c6fb13b30f1c7e45ad25bd2952b94b97793722e9446b1737bd104b68cc0e038d06878e73e399b06f5fbd2299)
(br 159
(pk 8 23 0x52cdf11997d0b7ea49946d247e55b98ba176741e5531f59d6a7bb0362c6f624930c0435c4ee2d69243534c675312661822d2bce3bf47c9fa50a444ec1e75759442af0cdeb59b7ea2d2929bea91ec4621219b614b0dea724f8887e5c8bed2515c5f50383c874fa958e809a7283658a21361c5aacf513618f6727598ad03d3e625aaa6f3d4b5d8aa4cedc4c65a071f83c8cc3ff894218e67cc50e79c4deac336cdfe388607b14b6385f7fc7b0a534c57f98e460d27ab18edf99)
(pk 9 30 0x30e2c05cccb944dcc86914e2c4b9008df2e533948e74ae31249ded6172652e71250b96d87301264601172ff04c46e6eb65d5847ff07b6e30dabe2a60f6e6938eab863948995a47e6d0165291472d5bbc2eeb1f9b2499556d586b644c1c0126761362aa23219866c345b1ffa86c4676fd038f6d90da79940cd0dfa2e69b88ab8131ae2b85f3a8f7df3138fa261c9249194ac64ae5c54e8468bcefe38c4618b8486e9423daf44e6ca44eb01348fddf77496e6af6878027375b3d2a5f8fc1ecb8bb20b955b64b7073298ec468121d22e855ed0d2e42fb998883078461f75bbc99c417c665c82faacd23677e914347f6b1cddec71dfa9cdeeb09b11560e437a21b92390987a77d4efb0c1a7d4947d969f2cef9ab9601ca072fd3227344b7fc7754c6e6a78fcc329b1d89fe0f03a6ad)))
(pk 9 32 0x264b486a789b271f816757ea498c46c762eb1b30c8a5bbd9e5380552847b98b00a5f2888b294e80cecc3378eff6bd1db4b3d8e09bd53d3a533b02d9ec66dc9e1cbf1dbacbf5509063c536c30e44a399fb1c7aec559eb4e53d499c353d5276fd4b2fc86c9d9668f7ca9f3b01e2007a56192ad2ffa4b9b1d27ced577bf125cd7ae783e025a229953c4fbe12aabca9aaa61e296a740eb50d9adab0888d7f251f7df92fa37014f83e07d882f345decf1ab925fbfe314b7a77e3f64f347b542fde827ac925c892f442ee964ec5032688bbf2b1d062232fe95eb2b273b9d8bf6af69b49b2fbe43a6b2bbdd6766d231db4bbe5a6c21d7e8580f14c41f75bbc990eef34969da69446c868ab27318e40b7ebbe1307f51eb669e1e64e09493e54fb392c5fbd311fb68da05da646d764cc51dc2eaa694d6e2757e9bea724e99951682ec67c7606cf33)))
(br 154
(br 86
(pk 8 23 0x1e8d81ddf824df5490e419927a4bf6f7ecba7c129f627988fa750576ceb897af66136dcdff59eaec673a93faf944c93dff48aeb5ab65b73b1b13650322e6b0d37fc7721b14edb25af511bd410f09eb214e8159a6c91414aa1c6c231bef06b4862f664963d418af86b590e7aef6725a83344b7598fadb9d51be51d662dfe5c967a676f8f518bac8ad9329d292db8f46f5c996fd04d7eb07cf83795066b2d5d7523202c953b85b86f2a0b0c65bf5999c1ef5378132d1753a515a80de8c8f487279b09d486fbde69906728efda44fa5aa91cea91f4db2d34bcdfaca1af669ae772566b3adea69798ee1e7b)
(pk 8 29 0x737aabb84a412265ccda25521713d3f16fbf3ce9422a4c65aab14a6f579969d91188577a3ae2a594d14a111bcde8ad43ef45fa6412959a35c67ac5fa54ec27aecb041a067a9eaf594d2073d4d86e6bbe76b37252084a64caa94f9a4ec0e7a2282e605bd1255949939c641a64b0e4125914aa247703809cac570a40b19ca0337e92f367209eec9b63d115f0d24f435e6c1ce77b9927675c833482ce35c99ec49454e6b9ecc9d6064c9eda93261bd4b398a3ae075a9dff3222091871b21b072fb8a97acaf302c19f5599d7df1336d6b0f06cf5e8a1c4ea52a7633e5397ddf9b66361a666b))
(br 135
(pk 0 0 0x0)
(br 204
(pk 0 0 0x0)
(br 153
(pk 4 7 0x5392f744b1c6cdf8d52e5)
(br 98
(pk 8 26 0xda1b2d547e750bb290bf9527953a5363968b51f8c969d8e58e6d12299180c8731f6e78d1679c76827da8d8d314936937a6504b9406fb0a4bf678e594bddd6323ba4b1cb4b523130c949eff1e96b950c2692430da8cd08fe5cf62a55344eae24affcc9d083da5a8c806ec7fe3aae17f7d90cea53c9c03964a85d0e6dc7b12871d2da0bc57192913cf2900d131f7b96619106694aa1cea5105cb04f30ccdb7e65a5)
(pk 9 31 0x7177f68d92c96eb1cc1292825d27d910e41322f7c8234d2b5b89ab4b6dcebab8d8fcab9c8ee67ae1f907adc668f582e2d5bb1d6361b8a693fd129a0fa9ced073c0bfdb8b919345ff1bd327ff10d1b7abd3bce76a6bd299e19873896a75ab7b8666cb75515636773494ddf439eeef685ea1a5a8aaabbe894f8c5029557700ead328f8ba49d9737c3bf78fdea0d9f2a9b3496b9eb8c52acb4d3116ae5aaa7d0c31973434ebbb27cb4ecab3ce8f847d426345fa18061c436b8c666da015f9a287623bf1936ee3eecf1560a155dfeb91f1937c0dc77f57b9a15f872f393e5f9dadc6202874327cbf224bcf8ae094f57b97eefdbf7a0bf390fc1769ff0e5ad96ad252c89d70baaca8369d3a7a1f976f688cb52d3bea014cfdc056552cb5b2d5a99a26acd7f5ef3ddaf5dc3d61f68454e8cdae267a1a5a68b3e3e3d658eee29d4c92f567fa252a7a44137a7fa9dea4acb5770ba747bae7317f3222655b2170d348ccf4b4c6a73e3d0ffd669dc18b12aaa21b5c8e75771f51f77a2aefb8b1c95d5a992a1f22b90f3d4e2acfc4b82349734edee17ee63f348886d2886f4e21feb94cdf8d8697e062f2a6b)))))))))
(br 90
(br 154
(br 145
(pk 7 22 0x555330f28458946bf03996585c90a22aba7ca2aa4377eb87fa36977d6628c8918fc5d24d121acc0e2329a3e9ada128a250b39cc934bf0f30dd8a3c3079dbbe3dad3be5f9690ed711cb950dfafd2ddf264d3d19)
(pk 9 28 0x18a8f8d288d8eeb50f2dc465fc97acd1352b0d3207c44f3a64d32d5f8bf7f1934417874e72aa3f122fc98bfa304f21d2fa9c695a34957e4ebf94669559ce619bcc38afa8894cfadabf58b643f98a8c4d92bf1062162968f6231ad9130f115f0caac52d32263d9bf54bf4ee27c666b1bf0696b5d628c89a94d5e9868ae69158ee230ca65359690e6d4cf514f0c6a3f137603648f55a45787c33d62a7a8949d4627e4e86659866fcee0ca4e34c99a2618fc7d1ecea263b8d97f326196ea51dd0eec46a97ebd4d6537303c3f2617d3e9d2d34b0d4a76994bef8f41e961b9ad4794ca77cd687951548fbf88cb44c2eb5955a6ef158f63f8c9b1a425b21f8d4d2a74cb641f463fb10641caa44ab2a5fb281b279493a42c51f94c598d7f37c45fa5f86fbe147be6a31d906915c9bf436db95bbe55cef862987e62d331acc325b88d8b24c3218addf1dd8b9659327e9dddf76088dbf4b5248611631fe18fa24888d4bf3b86b15c873e8bf974a10deb2515c68c4347716c97ecc915c98bf24ce754bfefd18dff6428ea89b5d13d52d99b968fc7d7fc520d91430e8da626df93a267b2d63fc7dfa2243548fa6290cb6321f98a372bdd7))
(br 158
(br 145
(br 136
(pk 7 26 0xefed5ecdb0e3d3f5565cd155d3a6d5a4fb057fc6346219e8ccd12d28f5c8c2fffeec87ca476a39917ea308e1d12ab94cd11728fdc923dde8bcd15dc77aec5b50e448936c388dee17262676ca82e4a6222e90d0e27b7bc6dcdbbfa1dde221af729c8f5cff4ea6b3e585fa1c4d461750ee61333daabb2929a5bbcff0b8f66a759e6336bb9f)
(pk 9 31 0x25b69e80dc5794ead4f4bacad5b3cd5911fe9d08f697e1ddaef9c7d2dd2cf5aee2915f286e9291d725779fcd153a450488abb81472db8de8f96c8af96b91e70d06c7c6f1147775063e9bf3d22bbbfe34618b15eaae26ef4b26e5fbf1968da49adacaef99077e37e5b316160bce63472ef8ee77f8b6ef34663558efb5c83dc573134b0839dfb2ee37b1d93918bf1296ddde9906e5392fb9b7f346bb64b63449f93e7307e4c6d1fad49c6b21b295f92dfed591ba9aa88af1ba6f94d22202b449643a64bf9f1f824462e0e697c872e76c2c9699214776dc46aa0bca61704e8d551fd7344d289114fd3ca80bc05e73094a9db91cebbfad50b4f9a249e8d32539a32a4b0a89995893dd3e89536ad9eef5a05de92b4649dae9fc7a7e3d47db9b3dab1efbaae0357f8a3e9271063f3f9316ce8f42a3fd528d5dd1f42d9e49c7498ed3f5b53af752967b5db51e8e99f05d3a44a3ef0fcab05e69b152a8aad554460508ed4f850a98b4869d5551889fca36529255afe64cc106b1f5ff239cb7f9dc499ef9dfbb))
(br 159
(br 136
(pk 8 16 0xd73fb7cfeffc389d517444431cc0a925a3446584655054c9ff5aa77b809571213519f9b73cab34559f0105ce4b58751889fd7e499d39b28ead1137c93809a2cf1c947b7fe17e87aa8a84a5345d116ba2e558b9137693b5c1f2dcbdaac630d5eceda4a0d26138a84f68fe89689ae2e3b2affc4e694b0e48a8705124dfa8e656ada68a256b53fb85d0ee6f6d28a1ca702b55fb1)
(pk 9 26 0x294436d55650baf60f9b34832b443d08b625323985c7276cf4d6502d90abb0c87bf62b42e1bc51d9741aad6f9472c4c2d3634262302ca0149c2e743ae65790c899f88751e796a64d15290e7caaa62276a4b1f9fcab46b0c9277df8b63ed0806f6261ab5cb8733b96a2e82a09c506f15fc02b4034e1b8968403320a0e9cf8a84d36ba511fb2e6f8d8ba8fbc8b911c6b9563f0d2d37d3346dbad56b345a124e11c33ee28c9fa55a6b8d684a33f049fdf7e871b5aafc37c129ce6adaca32eb812fc197f3450e44352fc2e5546dfaf234c5cecbf809cc6d2e47e6987fd95fad0f3b146bd7294c4471dc31ad1f444f3bca3e43ff8d30104dec1aa59d27c469d2fc5c2e8371dd4a10aadae8508147e096d4e931aefe7fe773ccc57714a5d623f2dd8d3236b510e8c04939df9561fda6ff974ad51f08edbe4a3d7433222ae1cd110e6866342a99e2a1c998adfc9))
(br 139
(pk 9 27 0x42f14459436342394a1a02f50c8daadac02c56dde4568fb1d1b24ef54dc23a8c992e747af797e626662bbc6a5feac5fa98938b908eaeef54e8ad4623ee5a1b769944a7e372fe8c6c3707c6a20d9e6fbdd322fe7c26ecc45fb29aaef0ee4337dee2b0dd08ab5306e50da74fcffa55a43f10f28adea353ce95629be93826e2aa9f17b3c3715fa4307d3a536ac7e69330dbfedab4b74e773ce362eb2e2b72534912517c179684c68b7dcc53331169a847a123ef5ef0ee1dc0a4e3f0b68dab9d28c2e174eed09277aa3edf96652f26960d633653ce023f1752d2acb9be23b9802123f1aa25ea5f8d8ba76c74b423a7e68669d554d26d5c25220cff34888fdb403ab29968a6538cc7e69493be4433b76ca69b79d17fab2489488655fe823bf5246cb35633094a6aa8c649a8331bc9cf89ac7fe0d1fc485d7a8881f43a4e134919a6bce19d25227dcc08939125732e479c93e5c271f01b2fd59ef2331dd3ea24eb49ea1cb983a5cd27ef04e5aa8e51f3ce42d97d4622350bc268fc48661dde779ff9ea2225277c4d54066465f19ec9b7f)
(pk 8 32 0x5604aac9e2bfa9498a76c190fbbc5ffa927774b68ff2c559dcc54acf9b34b8809edc595021fc8afe4939a5c54e339e9d2186ea82612466233f17566639956f737d4e9d4f9a6cf0d4b51a9477ca38bd57f343562988242e966fa9d4a19caa74d17ba253446238c536aaca41f7fc1794c31f906ead46a549016d7fd7e1b3b9a5c54e3f315a048d476c7763a20daea754e0f9a5c5de951182f0b98b680b291235a9cc596ca4450b4ea64a64be093fc38a51fe50dccbb))))
(br 140
(pk 0 0 0x0)
(br 118
(pk 8 27 0x31d3b556d344031223267a9886b4a572da09131a666222943c4c6627bb03c8c27e9569c8c6a49604c51fc9ad5ab3454a5a091a88dcde867de078ba540d9fc3e48244249c6245de9579013b9a13ef86a0e1ea594cece662951181fd4670447e97281f3536f25e8664de5b40be5a08661231c3f1b94b370548fa7e543627df11f73a91743da94b0231c9e13019f1702488e34a269734a524bd7257a8bb9723e220aa0bd41b2a0e32e156f92c15117a8ba55b6bbe268209f731c0f931fbf5b537389cbbe9a4b0222fe4f8f49a0bc9445d4dc157b9be4fcae5d7)
(br 155
(pk 7 27 0x171a9f6dc53b4b638adab8765dee0bd35de379cd2dab1f885561b4736b0e990510f0654990907c827b8fd541ffbf4a9cd6ad5afc874d77d37c74c74ee2fd3ed59106888798a7a150118b9e9f4dcd917361126ecbbe736d1fb1d1dcd3ae17fae3b9321c2e75c8fbd07d325fbbe220fa5)
(br 159
(pk 8 28 0xc4dca94345fbce7b2976e1bd72098b56268517e420efaed586899a81b93cd63ce1ad93131f1104c469af4b6b08a096b7e0d1aa7cec45b752a663effb4d04e68ae3b94c154e888d9c57e0f1085bfaa929041b37f41a9b54136538a213523e6fca6ab3f5b9528d41ec60d4322beac2fe946a995a1747e367f53aab7222d920afc04170a94a5ae63997e4cdbc7f5c2e5ea1382dc933fa5a229ac6be6485a6b9e6ad9e36486217a3b91a7c5fad5a3e1e3561f3a11b981506eca9588f50f5b8635b8c46ad97fc91b30ed58b90e336b8ab639c353a4e590e1dff121e3ee639a5f344df1cc25322d3514a5cdfa5b4e310239998c43c760a97444f22339af671272c82355f905ea6cb458e9ac66cf33cd4862679e234c69cc1455bcc917e73d5ed)
(pk 9 26 0x365e8a55e4734a88ca7046beacd588e092504bfc5962986baed26281369dc938d962a686a3e73820a94de56815f52bbcc9ab79333f5329d15b64fd9e028d46f52cc87ebf47c639adb433d93ae382ac501174a50b8fcfe022377dcd370cf3d350e0f79764d662b9bc9a47e6ad4a63c38853ef2fd963b5a7cfb249c77ea6d021a8bb9e0f02ad4bf4d4c9b0d94e0ab2e4ee292e284a931f3b7798eb98a1e6bafc5f90e1e99fbf0eed74d62a7d4e7644953a85a7cd7a78fa647e5d0b9439c46f29a9ac153453209316545d05068cc5faa8cc468dc0a129731ce9c973598a127f98a64d14d4e8fc2e5d8b843975ab967a84a5cc55b16485f3d48cf57f85f879f8cc55cc87e2e6d9d4d17eee082e81ee25c9a29aef8dbca6b39a6714d487011fc5dda93933be5f91fd70d349272d4d6ac85a6e92ca4d2689feef04b652a3a47f045fbd5042f1114d89ae82c56ac1790b050f0075c1e07919ac6b97f2de56af53d58a9a3f262ff3cc45c3f2d1b31796d1a61d354e68899a8abaed587e6a629a92822f89acd4a70bc19907)))))))
(br 134
(br 159
(pk 9 30 0x8fb64c6129d47e2d57e0309534ec1e872d4d91fa7a93ce1b0dca90218d9c98b4e2dace9f34a831b28fa20c47f0e05d6da6fb566af64d111289ab436796c91049a7ca9d92a5e63e33b4924fc6f367e72d568cea26af691f36ff6181bfa9d74a133fcbf4b54c380dd6118796b4eca62093b011d936308c146d8551f3f768df79c11daa75ae9a4df339d9688a5b294c4a06b6a53345b66ea26ca4898145527157fc2663752d42423f9c23a702a04a6436d2ba310967c4dc4b86338d5ea8fbac4486f9cda210780a591bf423079b36cf8da96fd65b5494d6f9270cf9cfcb561adf2638c7699c86a8e8ff92fd09463260ba6e2333abba3fc7560799c142f5aad96796845d82ada4dd7e110347c39a73ac9b2d2883d66d22119f7aa94031761b728721c09abca626fa3)
(pk 8 23 0x53dae59e612a537c44b4a73be46a554898132a9a169ecd8392e7c4bdad204b99e5da759e67618621b6f85c4e7c95d95addea900b2a8fca10dea99b89526e6048dbbcee8c26c33f25a8c574a79a71447631d9a344a94238e5666caab1899cca751967b29423907d824e7de0247d3e18911de8c51f308e47ce5667d088721f7c4daef3791f3668c5c171b2467cea27e89372d4990b52239de88ee75599e70567ca099e8aa78ed0398c5a98cbf02aa59f284569b7ad34a776638271ac0ec742c86b2543c93494cff3b4ea69443c7582f7c8ffa90b2ff68440e9cd5ce98bd52ac733952630e9a1718a37ca2d130ba6f7845e719d52115f9451f345d7b217c0f9f32bd5dd1837a8b8aa52af5f317e02d1e1c1))
(br 106
(br 111
(pk 6 16 0x1162d746e076782f0e0f0bb3e0781fbc0387da8bf07b5cd12611618475c070f1759ef38120f053bcd1315ac1e1be7d4e79c73ea0dec417b3c1efe05c8e5)
(br 105
(pk 7 20 0x113ad95b21e8dd4a3df542c0f0f935961cfe0bc7a2e4b41524ec71135328b89a1e22cac70b99c12c43dc36d7dfbbc720bc6f5285ccc3327d676a728b651f3aa370b8cce38e0df860a824a5ba3e173abd1b20fe1d287f25f369af68f7d4eb5393013860f9be532888c235aa53b26f7db58eef1fc8b11b67f47e9e1153c120e5d7)
(br 81
(pk 9 30 0x33dbeeb77aa83ea73f80aed265a225f822f61611b133fbed587bc388a95cea069ac7310bbbd4f26e8701e53152c8cca2fa54c704f59957e2d1fb1ccefe4917fb59eaa572226233e50b8c6e2ff24ba9b7f46767a95ceaf5629184c4af608fe22ca32c1a705e356d3107dab4ae18fe3dcf54bbc5d75b6586ef97e26ca6cde82eb46e217a9272b93385c465a0aa55eedacf07db2369cafcdf0b9ef17f4e31587ab6d220185e415309b108898954a6611413f96e9a2d03ed3161c126918a4641da7e750b918c07043dafc942121fd2bb1d1093368541fdeeef1593dbea17eef4d266c234a53e78fdcf36d29697e3f97e4caa86139a62eac2e41f4d552fc8c032209c98262f45ec5c96ef5040aed15bbf3a3be0ef547d0e531b4e9a4fe55274f04e6e50f)
(br 136
(pk 7 22 0x1dfeb778bf7f82f7a707a9e074d1fcbf1110a3e0fa4aabdde9a2031b5294f0e3d2fd88c6d65ad8ceb4124e9a6898b92bbc97c6a031b439c8bf0ce946a8f8d81d8e636d87a2e9fc7f8de9c2e352fcc46f7256e4dbc5f3aabf5df36cf38da6f9)
(pk 9 34 0xcdb41546e054d77a54ce119359a4ae4120cfccb55c469aaa62eadde4be77866bed33b10387f94f54ae9d22f7fc7e5b9fe2304b13ab1cce0bddeaa39653b4d1b03afcd10ac9d922d3b77ed2dc5a36721fe50f0fc0f5a226899d8c0bf973c1e75f0c2e236276753458e674aa37678da698c0eca7718e878fd959e9d638ee9533c381e6796a6b198951f6d6188b1e94d5b28f6c703969a287528fe1fdf1e82acde8d642a2bbbe926f96973ae5280dfad68ba02a957e1eef09ca8c319eac881e063d671ee781e26da8dddf34a54060bd8ed581cce530b82fae2e9dc387ab5a267e53dc5f8294dab42d2c7ace62abb86f558985cc3336c98ceaa904eb98794d11af87de0df1bb2c7c961e3c85e68dac0bcb03b3c2f90c17238715df5e54f73be1fc9513cc7c2f9db1c68bd21bbc6f654dc0c8dc8fa37eb07a1d37345b27531ad643b3bbefe7599d2d2af772b948acf3454948de8f82f657b90b7f7780ce60d383bc33d6ca16970415529b68f8d8cca54187779fc1f019a24149018158679cd136c1552b3f68d46f3149cd92098b2d3a42e1a54ce0aa68d8983cd7078da551fca43d287bae63634f)))))
(br 118
(pk 8 34 0xde7a3f551b3f9c4efda1e07b10172703f5619badd8a57af7316301ef495260654b381ff3925b50c79558ab8f96a74ec7221b38d94959398dfaef59fa801d5f17ce3790c6e684dea9def81eef8152c1cf23cd38de3e96bf9cdfa5bbd5ea552850b19acc1424d3709bbd7f5177ed36815ea1b98c3331bddde951efacea680667769f00c3cda0eefc105137bd778e41f6056ad1f77cf537867177d3504e65bbdc4d523da53b4ab0f28ce7b4f3be4f9861b827dd2c0dcbab5a5444eb7aa50deefa8845fc9f433be1f67bcd3be040f8aefa25280e530d95be52bd145749a7817fc9ea5a6b272572a958637c7c399bc26f5375ac120dcfe724dceba528a9ef31b03c0a6b2d484d52a5078d4a2f707d7)
(br 98
(pk 8 33 0x824385b8a715c7ec736d39da6805e75736aacf36df2c51920a55350a53d514e329431f36b1cacf16aa74d7a25583e87028ca55be368581c76466c97e6643bfb386c3dae11bccecc50eca5aa700569d46de4ab759a5ee231bd7e3fc2c839c97cece65a911cc5c5a774e02b1d9a3fa888bf2804461c73c51917e24e0a7f1bc5ca1653c49e62e732d58a3e3ff5a1e08d9a701cf013e6336f9945fda9fd9e3780a9c728712b3bd04ae517c46013b7a20d6649633cc66c5343331acdfc37d3c5fc1155fecb3a0c959e69534c1f0954f31accbf118fd04ff2c8fc3a259cb5360701b5c1e4c07daf7c33e51377dc41e17a5)
(pk 9 34 0x6c914d6055cd35040e1734e65ef13193447ab362b51ea37ae7a93012441f2fdea79773e13e2a74d29d3b2d4f29c33f54fa6b116a7e6bd718a9c22eb53db29acd7339f497b8637ecceb38fa816921746ed947ce4ef8cf3cd118633d7114d36eac7612f46081c7aceb5026cf1f6ac7262e2ef9565fe5f74487a46829b89a95ea06417abd17e97e92226fbbea50cc39e64d231b13654d6634dddf0f044426fd358c8db5d0e05bd115857ea3d9a0c87bf93e4f86dfcbf2d1137ceb4ab5fcde71e7114f508ab74dc26d7213a73dc7af7cc4f7736ad344c0fbd04eb9df82dcad5127f16d381675e7b2a570c6bade235dab27c8825b9778b965c31fabb86e3d65b2d2847dd5947d237952082cb48fb7f4f6d529576b3d4bf393d545e88dfb39ae666f0b5ea1d343df3671dc11f5cce71bcca7b52a1844539119650501)))))))
(br 180
(br 90
(br 158
(br 139
(br 106
(pk 8 28 0x18abb968e4748cdb720cf8e74e6f98b32915de4b0d3d5f813b21bcd43993314cc19e2cb348ab7605f2fe23b08a1afbe785b322d8ddb21f3152a8a9d852978ef945a760fb6e0a997c17bba5ff6c89b1d7785c44bf026286ffbbd20e501678948127b9ef4e8fb2e20ca63f4bdb94ddcc6f81b8bacba6e760bdcd2a9f2ff1482461645705ca495df15cc37c12be9c0fc8a62849c7563cfb2cacff75d202fc58738fdc508b39c0f98b2dfc9774b457dd15df74df17419eca375252f7734a550e5fa2a6f92f9e9fde77b95dc24048563e399fe7db2e4c8127a033ed228e91759708ce8e666d92fc370d4df172227e2f75ccfb19ee42e473dd5a049e933ba7205e172fc9ce44ff4e06e46e0aa9cbf25f2e43bbdef7e1abd1fde7652d1e7dd67edc225a4b334a8fcd2d9654cc105)
(br 176
(pk 7 20 0x27f1505ab118aeb30f7f64709c238451519b119b19786bab448d2e6cb82a1c3697de3488cf8f72eafc69456558cd58f46d3ed597e9622ab99a563ed5e1cd2f8ac7c06cb0508eaf34b68bf8a8126404444611d3e820e62b2a9d16fbe3d1b134aa7cb38ab7e62ae9)
(br 216
(pk 8 22 0x5d9f3d1f85d7f7796b3cd82e0435e247eaa370bac4bf1eb271fe54107a23e2d5bdb023f37ef700b1cb08a5a5e6c8a40a8fa2a014b17d422cf886d8df3a7d15332650b5382f6e80865ab44a372fd053f2a1157695f9cab37e91cb52cbf25feed5d780dcf4345d19f16cd474dfbdd560d873df568593eddc2ea64c739b35d2546ed156418b60699a7d322d8c7667a5d217292852d32cebc981b1572fbdb77bdcb5c45a7bb7714732f3f8470ab91cb515022adef5fdf)
(pk 8 25 0x2fc56f9d939ba6a226ad675e62d508e57864bf315a7cf5724733fe7da15bfe6397b29b6084c4a6296bd18d93f5c812c8f2c5066ff49533cd8defd16d7bbdee2d9679d8e8474bd571392f1180a7f08e038bdf1238cc988cb52f4be234e2ec36960297e2b25f16d330ffe777d945fc2cec235e719f014e35dde833b58ac692a2383179753e054c8fccc9f14b64eddf25ff73427acb8ee731729f662ca8cc23cbc19a64ba22874104bce15abc05111dc7ef9d5dccddf3bf2f09f17f24711f75e56e2858fc2e5698b6a0a5e961b1a7126392b9a0f78fe14e2b2c7caf4b3272cebd5dc2f8fd9434e5f7a3d220a577ef02737eef1ddedb6659e9bb80b5e3f6508f6b0e75e7a233e1e77377b64563992fbbf5088852bf02ab))))
(pk 9 32 0x1b2a7b805ca5395826953994ab3f3faa80af56612bbb1df78ac7a3d73599d85b5fc918a76efb2a6e97469f15b131495da633494c4568dd9dfca69acc57324b28f69e9a2bd8bfca1a0f8aca3ef3b3f989324ce9323b7f15a54bf67acca39f7792a4c69cea49b1c52f6b2907c87537fcc6dd3fbe7159a4ec6f5611c3b7a4291ce1acf319b20c9a9b2bf3179b44b562b4977d681af9d2cc66911051fcecd16d150bfe694a88f10dc55de2b07f2d152d46f9e1b67a39dab77deda4810d9ff239d15cbf76963d1a11dab598ecac1acf3f0db7777ca6abbdb49af04f6aa94c5d2d0c66dfcfe2649d320f9b7b82f2668c46731109a988308e0aaab692d68c6a3955384c0e2932262e2fc5fad137ea2a62f53b297b88c5f91010bb6a4bd088ab7bc49d1b2737f36a371388177b686f3cf9f563f934a85e7c3d1a2b18e4b1256ae316d7cecf4e88dab4b1f9b68e087a5f8094c7eab4cacd57116aebccc457cf2d44a5437ab654ca1cc55e028108e228f957932f))
(pk 9 28 0x54d735cbf0785889fa056a7f1ae69c1ab53a7bb14c66426352d019798a274f9afea7ea65bab5013fa0a7c277aaac5fe78fe7f865eaab89bfe3f29a5f5e23ee644c342705eacf9a06895339429a5eca6967bd7dcb7895f371eb8f889a553edd38dfc8fb8de86eabfe719ea5fb5fa0bb14cc095e5ee327241731073284f8ce692fdef1a4b5a3fbb09bcbc0de43c4c6fd7ce3655cf6cb8de36539eacbec23fae758a89ed5968daf1fc1af5c704170154a7dde7dfbf93f07be77dba7f0edfd6baf188cdebbcf7d5874628d2ac5d1198a7c92af3377db40e1753b56266a238979c628cd411a41ef11cfdb5268d98bc6afd579ec3aa68d2d8153592fe219047da27ebdb4228640a9affe7ecc935df57a1cf45b4ca6b2fd520e7aee5ab4318ebd49b284e5622af9dab1b66d9))
(br 134
(br 186
(pk 9 29 0x8275930bfeb9acf345664bd6a7415578ac6d4e8725e4bfac0ded4560bb38071b93c4bf94633e43a5fde4fb6c2793ddf1b8d5d62291d1131f17b10b606362370e87c130dcde0086f6a13dfc91d06f0e06e5a0946eb5cb90eab8aef606e650ee190e0fb4d4bd23acbbce0df0e7f9f26c100dc161dde034bdd67f2d25ec48de7d05571f23e05489fcb5041093eb3478cf7398449f38fbd12465a9ab5578d4075396a59e89b10dcfe63413dd9c470db0de6e08e1fe69870e4b13d4e23bd71bbe33c10889e9ac571ed133a8d15ae52bcb73ccb8381a2440c9e0dc568dd9586a743956cb90e5e13d94ab65d86c422bb3c7ccf33988f6171d36a03ad2fd4e9f3fb8d2fbd44ef3d1a89823cbcd137d3e870292cf44f4fbdc0de680f240aff9103ecf44f4bc1f7e9bef702da836f525fc2205d7ea47d0e09e0e42fbd3ea2eb1de23953742c0a5f96b9a9c8f8109e11c7e9f4383e6fa9dd75e0489e1d411442381524cea737dd7c609e1711db5c665f07411e9d0e0f9b62883a0dd97bc85e5cd137dd72f95248d809a222870d4b5c60bc2ececa652b21ebc63d60541c2bcb9d61b90498a20a8b943a252af502a05d62b3ac9815b59958815059f2d52f057dfd1)
(br 170
(pk 8 29 0x2acdb978246dcb2a731f98cfeabaa8065847ac07ca113cd996098aa711931e74bec9413f2503c4e68f397e7f31cdcf46746d55ac95373fb3d05d6699f3dc6cb65a41ff9e8956367a395ee27a7ebc0beabc322a6316c26c316d36d54e0e8d92faf0e67de89e8fb87273eb01c4f57a1c5b9509c125e55bfc912f8701a2b83aca174a9b44922c51cbdcfe6db51337797b0df3b2915e6f1500b2ff4417cbf61a0f594e2ba0882fa2045ecb66c4364a42767af682ab8239303a6e8ae5a36c600e5114157cfb3855ed3744e657f93b2ce6f447e6329d5e9d978c6979b6aaf777931b0e64c26db9f15fbbff25e02034b6d33b76167f32b6c1f5)
(br 178
(pk 8 23 0x670548bb88e7673495653fac5485c48988bdcff04854d13d1035e16a1f6f44675fc54d107c6e07dbd19b91502fc559c7eaf512d0d57b36328bef457b2d3ab19e88c64e58758a9fe6937473a2ee91dc4ab31cbd2db902c05dd32fa80be8945356a5a376b16b74c48e77aa690c1e37ff25e21b3816b32d3b7fe74af13027e882ad6db9441625e0b632d7374eeac08b3a3f4e9d312d1b2af0c8bb82a59957940b23f86ff9a53edee31f45d6f52d010ce4dea02c375a54b53b1b9fd9e0f9f)
(br 202
(pk 8 30 0x74a83390a058aa6e1f6457d4518f8098f292a6313996f64bc5c8dc97b3c918d2756961bb2f07b1b685d1f7a6ed780f076ac05caaf36ed5bd24dec7b2c94f52dba5c8b6e217b512f7a9a6cf46f1aa4847050e756ad9dfab34fa58cfb47b18d3e0fb558ab2d85baf19c08370f58c1bbf53e056e52c05b45bf50f59debd69f62ade70897e62119f5783cfe1d15e5740eb38f835dd36c9b251372df16b90d80e85792829f11b3dd69501506691bd3edfad5bd55fff)
(pk 9 28 0x1e92fd5a589eea3e0bf24b51baf4451244c94380b563dca652d8d5cbff4233ec63dda9d47d9c22dd6adee96369f7a2551a884257580a3e969246c9c5b25ffa9a7eed4e8f6efc677cef4534b4dd2354b47d25fb64a38c9a6acd3ec97c947ffe1ded454372482a19224a3fb7565b5525eed3ecf396b0585b82691ead1ead5ba4607d87497968ee5fb756750b88c6acf5503f8c23d63ddd227dd3e6d83e89e8a5f2a268107a0a49683b2d150f440c9551a8f60ebdc06cb92fef2fcddc9bcf8120fb7a268bbcbfeb0877497ca931b6d42d2dcbdf3aafa834e5e4cd2cf2d554b4159a54f448dea157e8bd5db184c92eb1184eab8c3b7bb7d1ff9ea4d7aed0789bcd978b67669cbc4aa3ddd2d609d46a928764effa7d3a3da69bb64a2d851979d595de4db5157ea5a3e2757827ef6ce92459e19e0f580a7d9e74552f0b7c41b85b8fbfe26afc3)))))
(br 118
(br 170
(pk 7 24 0x1953e03de7027dd289e7399a61b7ff52d60c543259f63ce0e25e452a7f53a6e2e808fcb4f627c9c904f3aab8e94fb1304e513c099534524278393e0497bf9af04dad35795eb4f701033d6d48a9b7e8d2bc1e731b411e791c072301d0c117ddbbff0465e26369f57bbc02ab34d3ab5c31044a220fb1b374bfeaa923534cfeaf6181d2f67)
(br 186
(pk 9 27 0x3dc6f0581dab4b12b9d524f497828c4fffa3d6bb1d2147e3553a2a0757fce1ee6e4f85e6f9b40a4f05da215623f9fd46fdac3de34d1313f887e75017f44f6707b6d2d014bdb97ae2279c64c2e0324b6b16b8c72cd7af33356897a935fdc52b044f84b569f05710249b0c057af35799a9c335ac74bbdfd1213cab1bd727c0acb85e4f89f94c3718152d89ded119c670404f184a8268a7d2cf635663c696c34dc2e26af018449e11355ad1213f5ce23db2b99a2834ae2afc67196af13156ce7dfc138fd1379ae0e18bcd2c8bbc5d3455e02bc957bbd12da68bfa6da8443ded1b4bf5510144d2d2a075aa0937d55e6acd80ee855888dcf9893ed35aa547e04cbc572379ee122236119be69b8e6af18912789247564f87c49278165c4dd719c10cfbc4af78881984910555de64abded6048126feb745102813eef4a7af65d078c37)
(pk 8 30 0x78c661539a2444472f1f99c4f7a20c4943369534ff4daa2ef09bf16d5ace6093d1ddd509e898ddf8c77db9283ec6d4bf886e37ab27cc4029e706e9547f8f57f382ad9dc6f52b0427027c94bc6c860599ff5056b07d9452b34e3b3454dd1bd3af75389eda028297a3f94673d4df51ebba67650735643af24930511107c7e9f6ab837714f98b1a2aef6d334bc2e028957b2e195e9792f9a63d7)))
(pk 8 34 0x27d045c933fdb5b25a36b58e907d2c681b0ee2b294feac07c277496561773c15d735e754e455d99cd14c84f8d448d4edf3bfe8fb0d8168fb7ceffeaf5e3e4fc38cf94efa3f5e3ad9ea7578520a90afd33816dd07d98dffd5a751f1c9e9be991a968de1bca8797817c0fbbe265a96da375d3a3d9f53a1d32623a4be95d0e9d6d4fa648b6eff92f0a90acab5b119fae47cdf78ef884fb2910696354e3957ac947e8aad69d41315faaebd915c1df149a4a3e1d64cb557538d47d2d258bd1f631468aed65d2148130e8d8a92f3d5fae2adb20a8883e3967bd0dcbcd5f1333cdd633b5))))
(br 186
(br 90
(br 154
(br 135
(pk 8 25 0x1177fea497e8dcd17fddefe4eda9a5ba177acd43b5ca66526136b9b0385fcd112abf649266e49f51ec1efdca2a39eab76c847ca51937a779df46b47e9e8c915accb58ec46e6b1fb466a1475fbefd52f446f6fa3e0bc5d4faae2fd44ef6277e39a21b1714615dd46e492b23ea638b11ec7e435485d3e9b94423acca6c715e5e31a21755db2c503b1cd31189bfe11deeb32996c1)
(br 153
(pk 6 16 0x17e4b27668c9af0e21d559bbc49d70c884b71d8a47d8ea663ca89bfa5f8fac77abdd66aaff847366b8d9321e6b1b4e97e3f96951db3fd558eb14b4a6990b75dea6baf)
(br 145
(pk 6 18 0x8ae228de8dc61dba5553fd577fd94b47a9f2d345324ce555cff311c645fc8735de34c7f2c23a5566c7)
(br 124
(pk 5 19 0x5a433a94d8a1716f2d8e73195798a952a2b0c53ef5de9d9a7fc9a250eb3)
(pk 9 29 0x6bc7d86f6c45aead4d7437bc911593ea61bfc23bfef52aef6e8d7af2b7188d66ca51ce627aa7d4b44db2217a19491a9b2feaf08fbd2af71ccdf3f97eef298d4f5431108e54b75cca4ac269511cefb3017eba5594ad4e69f1a8feaf2c3b6aa7fb481398c9fd0448905d629d21afcd111e1807c153458e18655e23324cf1832b716e329689b42174ea267e2bc7c0cbfff427523ac39aea655e8fa77fe310cbdd6a896188dff2fc2451fd49e1111c226af44eabc658635147fa995fbfe8934ad59484743bfa555777cd08c155ea2b8268f0c519ae2aa51f1915a55de31cb219ff0edbbcd330e5eb8d3aaf710d2ff44b13aa4ad1778705b7fb31aeb3964f0472c324354aaa751f59e509f77ebbdd66fd23efec545de1cfd190d6a9eb1259ca97e23920653af6698a0c89efd3fc46594cbf06a7f197a4327e54a3aa9acb5e3d11c2146595660cbff188fa5e188d3566ff84745ddba08ea65123f1a97eaaca4cd837666ba18d56aa31594cb3298ac4620d6ad74b71f888473f96a7d573fe5989afd726fd349bc6ca69c71c61961bf668471db5526ffd0e5a45e7377b5ca36ba1c45ea5aa0c76ddf2c9a69c92489a9b1d2aabf1)))))
(br 158
(br 141
(pk 8 26 0x258a70426316d0990aaf2d249646cf36e2bf4268a959fa6a7febaa8572f369b65bfe929b84ed2254a7826f9271a8ba23b4ff3e36c13f258b6646462a0c9d59aeabb1432534b67d797e6ad082a234abbc1f638ad55669b824a915ae3560a0bd970542e0fa55de5fa8b69eda5865b41785cbf9f13b3ebd97e2b8a98f323f015c51a7ae5fbbc23a55b47eb311933299797bf7360891a5862f3ddfc73a7e59a6aa51f103e196ce3bfeb5b45b04190265e78ab11d5e02e292c9a5e050c574be4bd)
(br 159
(pk 9 35 0x3509a48fcc61385d8aca54644cd26a1d7ecf1bec7ca133fcb00b0e4632abbb6aa9be0a7f497fc5d7b9bf52d6bce34a21f163e1b905873f9133d967444cd2fcfe3f29bf5b51538cb21c8c5f9162abd258e26047bcd5a3f9888e5774398f4a622e884a6fd26c947c44cf96511ab688717ca7aceabc2e939f28c36bf319a2a747db52ce6ca7fc6c0817039e0d82bf98e98eb5bf10d44227f344a6fd6390db62a37e028db8c5729bf486038a27dfc99151b4b78e7af00cdc651acb4ab6a105eaa8e217e9cd8a1d4a4c63f298b9294ab0e6c9b3a63a1a495427c5296bded8ab8af6e3e6790eaf9fd088a8dee2c71198c3a4e2254b349bfbba31964d4b261b0dd2a58fd5e6fbdd258a79c5d4bc4709a74bf09cb022d3073ce72248a6ec5708d2ddf84afa8497d721f4abe21b4d6fc79d44c7433d62a11af00cdcaf26c51917e719a8a9fea5299a47eaa8fb1c23e5d7146a5112ac8dd6afd4e73108b5fc7ecf119478e2fc994c0871d9e437eaaf6c1)
(pk 9 37 0xd5bd53ec50497e63c1538a5271511010c87fef9df6c9bbe5a0bc367f051fc65faa508e1748994b7c6fcf7705a32af4f2d3effa2a7f8cf050b9be9f1fc89a86b2f0d75602966efcb3f33c7f1221766a3778834552f53b1446a9892abf17ea54b83ae20bd5ab159362a5eddf71afae88cd3410c88309b7700ed08e9dab1fa5ec54558ecfca21d23ed150af6c71f5ab47cd337eca5ff226a8d4466be54b7b69de247c4cc476d2a1762bd5952f414b9a4a8da7595de0f8ff3432b535c0806cc44558dbddbaca2d9054692f73fd55971535c7d5fa4315968eda5f3263b88d7411b26c0d6024befd09d256b0945b117a8edb7714862b00904bf26628a8ad8afe232d4bd4cc5005ee97fd54dd3ae8aa1d8e9b4e98b66951fced9579937731668477b80a7e4d0106ef7377cf2d4bca75e69)))
(br 178
(pk 0 0 0x0)
(br 176
(pk 8 29 0x1fe5dcd444154f9cdea056d611e30480846a52aef26ed35da44daa73109575cdf09d3aab94c0fda62fe3d8223599ab014ab5c03352f1f98812824641b3135fea9dfee3117294d499669ad59af04db2f1db09d534d062cc98ed889a5ebdf1ecb0cc7fd74daf1b09bbe434157b56234bc1c26719a5b885fad5abd04da0e6bb98fd7f0104cbc69a9896fe957e89956688dab366adee388e9ba6b)
(pk 9 26 0x14826bb9fbbd539cf7964c272d64ec757b560df052f652c758aa50db1773182cf2ac0bee350714c9a4cb5ab4bc6aafff92c3f825339bd5a46213e23557eea6e03db4b5cebba730b8d476cb716a6cb0716c0f97abdeffa25e9957b3c1fee1ec4e03ead8e02dd4de6b05bf7362bff515d2d05c4b720937f389344c5b6d7a22ea7d1f34eb969ae9af56b6ebbc97bfa5413bbf5e71f501e09044b8f95ca5eb51fb6931b01cd4357a626be505c156fbefc267a7ff5208df7897bd6896a1642fefc44c5fd475990a962e85a6a9b4a295ecf92fd48f81653f52c5c35dd36c106c24ffde1f8e3d3bdfc9fe2b5b2b74fd024fc14a84e5eabc60992f0f1b7f7b94b3e3ff7c0e4fe50d775548ff780fef1aa7c46aa07298d8b93f052aaf39eac4707fd5f1a2a02d741716d4b33)))))
(br 134
(br 153
(pk 7 18 0x16cb4bc01cbc05e809956288f29d7e8822658fa88d4516881409d97a2ceaa0537eabb5d4b2fd9c675331345943735b5258e4c7ad7401e7a696ed36f782fea77ad496bfca13e544bfe8c1188d8983f4f)
(br 159
(pk 8 25 0x3a0290e05310e9a2f73a55e17ec7ac633e457f575969444181daf34c285ae924e95f62726cbd3ec46dac7ff81526ffd95eeeb3792f53cce02faa7d2db4464c19c3a7496a5a7c4d8cf451b84e0426b596917b2a5b692f09c93a40a3cffae4a1d27f67295c0a43f50452f25fd6f54b2d3a5ff67c57074cbdea534fa375786e52b8127843ca1113ad7e6d9cd9748a2e4a34742cdf3f84757a7c1f602f466e08dd408a8c38a2ff126892f3d8b4defd024fe2391fca7eb125e9bf58eb7f4398fa208e040b6a09f1f02ad5ee23275d451aa11f44877f03b2f1bc27944ab11c877a3ea2fdb4d36cad4068702e521e58ce051d67f3c3797e97ad08f59942787409b)
(pk 8 32 0x3a74cbd8628fdf6703708e235ac3ecb5f44e65acb19cad5e0284f215543dcbca43d791f7a275eb227dc019788e5f811c059dd6066c714bf9555ae98c273ac8acc02a7599272a1106ce17c6a2106e1b96afab92f25e563aa8cf86b34d7f96815d5d9d256677c4d950e4359a7c04d8372d0dcb9d03ec5ad9d2f3642c41a74eb0e21b98373119d8693c5de5aa644a689f9e4dff86f27e3e052d3be23bf8abb38deb37fc6d89e26733668bf524fe4395837313f06e5e951fe1692f4444279db345972fd3e62af3bcea9a5396cf2d5108e09860acce06360526f44453e0185e41eb1a9884d7e77a7cc6d6714b77bac084f7f2d19f3f68871b09afc6acee27f42cb4c5d6834f08af0566234bca24d67159353d5e1396cb8eaffc669)))
(br 118
(pk 8 31 0x3dc3f50147c452f497eb1dff4fb329b07f37c078feaef06e3504cde1a3e95017e9bc95d58f69eaf02afef7d58159704a58fdb4c69bb289a5eef3ff9cf914544c2eca3f77a6ef765c1b86fa7a474b36017ab13299a5944e133a417dd05e1448b44691132cbb326a5968bac4ef83c61b2acd2e29a827f5786e5fdf0083803954d49279862693d86e33d1c731bd45d014dde84f26dd09c274f5981f1b964bcf727df09e0e03b0f28aa4f691ee4e0eb9ab44a4a541f1ecbc0445df038da9eafb527c82e34b2dde80451672625e1b116f24272f1570f8472f27b7408e2ba0c908a0fb1ffd1011ef1b5d6e843faaf25e268bd5735d339c6f4d96844f7ab33)
(pk 8 29 0x7a3697bac66174449aeaeff8ac1bfadb93652b88f7c0ec3a5ecbae04adb411075e7d2f347d49f3447a6d4eb357a5e5319ad1043aef65d22b720bc12688d55e97a1ccf8f8ac0ead3ce0ded60abf50e82535a0891def58ad66224bccd8897998ebd719a7db55ed9799b4165d59d62633b503a9183352db211d735e3e41537796b9f598abeb934a8ac82076727cb3d73619dea6b15bf8f46d45fc4f551ec73920bca2f45125f9892c1c562eb644ceab525cabd534cf0e3107f742794d044dc456674dc71e653cb8f8aa6de8f5fe5102ae6557582b838b6d901da4452addaf0abad7dd1522f2989c564e9b1ed8ee2433a9455e0939b7515d2a839537a79ff4132816634909d7b36eb2d05e68b74c537e3))))
(br 154
(pk 8 30 0xcbd11f764cafb516f9423acd869a537183c231dfe182a2d824835a65b27626ef2be74bf35ef67e83d195ec38f98794fd9ac9acffc611c2b7e87accdb886c6b9bbec0ee3951e9fb5e28ff4465ac76ca6a6b71b29fb7b08e6cc7531e839461eb379c2bbbb7a2d9a3715c61a2baaeca95299dd18983e091203ee8d5476efc12619ce0aa4138cbddeb1c7a41a307598470648762bd08eb303d796b6b224ecc46a11c56b31b8f9b3c4873fcd6027ab6a352fca2d7318aca6e27682b363878c48c412d7a5365c23f195ee395920efd6ed3134a8d2ffa2b89cd30d680fb925b1fe8a888fdbaff9debaae2b5995525344c567fced2554f6bd7d8bfb32496cd86fbc921e619196a531b3496b75ff135983b296677329df1f5)
(br 124
(pk 0 0 0x0)
(br 194
(pk 6 21 0x2d6acdf9d54d35ed3ab59498ca61fe4835a52788e3e75a97ecb8c035261ed1a6a349c77a26abb2a54ea2b)
(pk 9 34 0xf694d4df53aae530541d11010b88d2a9ba584eda6522dc5557e93a6b944daae17c2ba708e626f88a7c7e158da74558155d15c4188e52175e5a2de8e58c6cb32009ffaecad20124e5988eefd34befcb554f3be714489af575aa3e3fcf57ced91cbf477013e755acd15d559e5d211cd96a76bd463f7f3d5b51f11554ea2b8ab96a32d531664c32ca1deabfe11cb716c7ffd3486901d73ffe71f9544f6a3e34c555729e3826a37f9a1590b7f9782e4d95e4aec56a12984a2d9fc29a32dc7f8ae320cb4cc71ba53445b9e138333a51cbcaac58765197e7da4f88e0c8b5cfd5519dfaedb2abcc42516cb70b94fd4f552a74c4d2af29c54b589f6343fb94a74cd751592a73b1c625b27ff5ff2e918c56498a18fd649306b9273a63efb80b2e8fbfed91f8b7f3956d6572fd455252c4c23cd7b864bf8c761a9b345ae13a9442aa2ea7cc63d9222e311bdd342eef0155ca61e1e77b662960c95a955dc1119f70abf6c558a498ff8e35c654ada45effb28085f4ea68fd5729a589d1e19db8d7d98e1e8a8f627ee9ba278385a928a89b15345589b198e26f9c3998e375a7bb167b2afc92aaa631cb27eae6defc33aaccd7953b5f60f03c1))))))))),
(br 192
(br 126
(br 145
(br 155
(br 153
(pk 6 17 0xa2ce9d6d4d47897f141504a25667bf9916ec676e89e7365ca233d1d39472a11c2827e159eb94783)
(br 156
(pk 6 22 0x61cb1dc8babb64ba9a30fcb2937a9555c62f72d57da05acc9f361a74fe60fff263498b7538b0d2624f33f35f727ed9c1fe97e8dc66719c5cdf32f82a891ed66a76279bb)
(pk 9 34 0x1e4bb1e5ec7fb4c29c0b7fbce3d8a62bcc99784362e9d8abb6f31edd63a0ea254af9cc636fb5e525157b7855623cba05b6d982fca11f3e191aaa9e6d652e2b305ff35723c07dceb6e120c30e8c51c2c7a554f3f29ca7629fe77e437137d46dca485ce6c2a1ac712e67384a51f91c89f1ece0c2d39fbc32cce8f9a2734a8fc44dadf0552863d1219e3d2d86a98a5b3f78e9d230f0a752d4c53cb30bcc4f9d34b6aae4ea9b11164f367f67b19f8c17d9ecba8d16731a48d787f66fa594dd81d8d3781527a8d851f9fb628b850b6f1ec745b1fe1adaa59d1fb8ff355dc7341743a739db6b2ec3399b68f91e339b2451f7b6a76261cb9da5a2cdaf39be5c75754735c0eedac757b31cf16abb8e1b2713de63c53752491acdc65382ed230e59a2a5490d2985f79974cee3c261d3c96ec62c5cd9f3640de1f71ecf47d1234ec93ee28ca116c6993c250fee3f0a67a585d16142e611ed91bfb111fa8d12c74a30eab81a75934723eae8284ea6fa453394c4292c74ed576167cdda50b944f99b)))
(br 143
(pk 9 32 0x253cfe9d99c96363d9dbad359291a3bf8bf4ceb345648a21aaad136589e4f3c53547b41ecd8a2cedd31a53f5b6ae1c5ae228d1cf78dbde6988e0dd851195627851efa32e90d391c4f2ddd4b4c51a7c674a3a2a5b8fa25115630582fffe480953bdf26b210b929399c7ac6eae8ef7f18dc424297fcff55d5667c3f8d65c6f13d8575cab2142a3bfe0d8b6ec4842adcd741e42baf88fa0d128de0dac8376efec0953b25595db1065d25aab8523eaf613afb6eaae885967fd981fcebf6751282f357b05e279fcecef08e129fec28ae9a753bd689fc446fc68c7505e8d13259c37b0af6d12391f4359713c1ba2d66da2102cb38f9dc98551a6ef346ee04e920f47c5d44a8da628ad1a65af384a4154a8d4f9d927acd836a277034ea85850cde22786eae3b8de9e06bf5850f6baae28ed035468ab0b8649896e4284e5a53a7147fd63aabb5d1feea51eccb33b90a5a2af666cdbd72762338c904a76dd55d67249faff5b9e4097c9479267e249b324885d93389c76acc96ec7fb38ce8549a719ce20bd664ffe33a19151ec7504528ab9e20bc1b9df6b3bbb3d9737dd6dd7e96f4a491d59e9f83)
(br 135
(pk 8 25 0x166fbf65c9a4b748b2dbca74c33e639c284db4e61fd099f85e2546a7aae9d99ca79de0e8d47b1d796e9b7f43712506d506954fd259cdb830a12ab6bfc60f09ec51ed6e90aa78fcb559a729e7c6177932d0ba9e67abbd69a1a7c524c51dcecab02c46dd1ce0d574eb4324d9b72ac86f88ece31bf6e29a4359aae9fc17c594caba3ab385f7ec153f931fea76523b68aeaba6ee5bab2756d5ec8661672147e36341af2abaf68aeabbc4e22e3e9e4e5242e9d56b160b93d67846117c52143e8ff269d11ed1f84655d266c0de344ac9d66ce652871e3fd693a0d2675b383cb)
(br 134
(pk 6 21 0xa339c7e2956626def2198b669b0eaadd53c4b44c3a4a3d4ece478b9b48bacb4edfa07)
(br 139
(br 154
(pk 3 5 0x73aa9f05566c3)
(br 158
(pk 8 20 0x8f29bcb1628fc230595446aba8f83133ae4a948fca43f299fcc4728bda7795ddfd854fb2efd8888c4c7ecbe06fc7768fdcc7fad12f9887597717685428cd6d52b0a6fbf69f0546f65c4c7ec514dcce90fe20c37f5a8ec5075239c54673f2aa2d93b5572985e9c2750d5ddfaab9bbd39e714273cf116b1886859f8c63fc2cefc2f816e24c731f9682add55d5154a23075ed98c69268e09f7a99850b9851bd44a762bc88d929316da3317f63f7f6a531b273a462fe0bb14a6fd8df948ab478d024fcefaba65dd662a3529c45d574093f142672c8f11f4e1a3165f77817869bde769b4fcc2ef5306d509ad89)
(pk 8 34 0x1a0a8996997d165159a3d3a05b5d2649ef24aac777df9be13331b60e3f55d7b2d11834e11ff58ba5aab88cdf1d2ecc94a198bff1cecce3fa2ce4b8bf557212483be1e3831fd0ab9f6806c926437e8ff69b07f844c5c3db9386a81393d6071b21441b06f28f55298e99a7ea3c6d2ef155493af157b17295314b38f317c88c5c170bc52e4a7f61f4598b9d546e38a71870d261742e4793555ce8723cff2900bf2a665ce6fe1fcd025341e5802db4eb1e45ec74d217d5704f55d8f6eb8f98dbc4cc37a88d34e8a84284ecd2c742faaef33a64bc2b2e496291aa9d6a6758384783388835589c2429ce9c753ca4a35b293ce3d4aaac188fb23b51228faf141afe1f8be129a9d89d60d3ea681cb47f263611429c69d0eaaff)))
(br 115
(pk 9 27 0x12499f986b5309c59c2779619cc1355ae7111ec7721b8bf54d669bde1bc52949463669f788321b0cfd4a27bf69f599169fc5c20fc51364c8f1aa5599dc1ff7acc454c5c39f7b0bf86c274a4342a147861fa554bc47b4fe130bf8ebfaa5233b982b833770287085f2c36c1c4874838c347b06b52eaaa8ad74d2751fbdd6606bfe59859c852dc532309c530713d4a0ab105d256589f1e0ab960ea949770c86ca4df099f87bc23fb11e4ab3bbff83314fec217983b315609f85fd8a0ab07122301b864d4c7f81b858a2426cbe5af060bd5415349d20278a34a78ebcaaec1bbe487eddcc50d074ddc422dbe77fc0b7e82f0770d2692abd9aa90c466c1fb19a1d222ef3983ed0db47e582a8dc699f8974755acc8b6d05437153a21786494c1799c233072c270d3aa75cc730728dbecf0c347b8e109c356667074a273966fa24c33e278b91e07634e449881d9290a17160d4e7fad4ea274f)
(br 153
(pk 0 0 0x0)
(br 154
(pk 2 1 0x3cc15)
(br 175
(pk 5 13 0x432fc8ccd3c4dac1d98fe347e3adfd6622559d7b648c46f52b38ff5709d71e734d)
(pk 9 30 0xdb3e816149d44f1cc7884c60eb75edaaeb0610b1e9d7ce63f210ffdfa431e5b2ca523acf68790aed92e82e7489edd389c765e515cab1b7b61c5e11524a2572a565e2c37bac2f73cb0d24be17c589066f6c72b9c6c1d9628f6f5a499710a4a2d8514245a8d2f8660cbe0ae5d855acb79975441caae855166931624a7513ceeefd614ebd93ad2fc7c6d974e5386a75d6263712fe06f5899a661cebdc2fbcc4185d571d516892fede5e63fb186f4355d2e95c8674e0e81a7f496d21bc8cd4a41d5397424726227acdd72c3713de55d0d795385f34d6617198da9e1187831b46e27f6621a333fd1f5445bdb44852217906c92647ba84e09fbc285fa4355731b48f3e956498fb63a0f72d8d8a75b6d39b586d2c289f84e67e22434150ba9c6f3a88cff52aaee10ef5385d8a7ffd98c723f08e622783b855754a539673670055b55636fd497f0754edca8e753bb88329e8ddea53ccefa76e9bc4f1fe2c53c5b2e6dbddba515ed245f0986a9854cd9893991039c190c35dfb568da0d03eed466aba3f42db4c658e3e434728f13c6feb04f22c2afeef0b88351cea441b7faa61a9e133cd))))))))))
(br 173
(br 107
(br 158
(pk 8 26 0x4786b1d1ee3161bb52a1298c272199c46a71069a18b1ea388d94bdb8b22fd53b9445e66def61552d22d884c434eb118f7984fd54275399866a6099c67435bb1621e4e658709485b8b187d139b594f918bb6ae886ca5a455d0dca418938b47550fae29a432d0d5318aa6661728b7bb94c93a8eeb04e6392dd24f91ba7d26ef106c451d1ad8b7576cf6c6ff29aef4a911feb8272a69a6a165aef32f1f59)
(br 113
(pk 6 19 0x218380e1e915e47a87dcd3ce164dc71b16a1efd933fa7c65ded93cf0279ab462874fd7e7bf972f757a24add60ccf2b5156a51797ea69681c462cdb8411c27f33)
(br 59
(pk 7 29 0x31aacd2d479c5fe2100a1ecc7e9d1b8e46b5ec42c5464303ff44ecd6751d5747fc25178c279b26b0b3dfb3eaf051d7626607bb1341c718571d846de64db5715199c726392338dabd9ee34fa8d57466e227159e60cf0edf203f681ccf83)
(br 77
(pk 8 23 0x5987a8dc486275546cd011343de6ef5a84ea62b074d59a54a620dae02b5cac523eae9368e63f180e02ef42c76dc6c5639b2680bbe7cca466be11664647e1f279af3cf0601e6b5c46cf59a1cb37199c6dc4468fc738f0abe94f277cf999c6458344b9ec538f09171e718ba5324e0394375918ad2529bbd670e67f981c8f06af7e87b3652e30e9278e48518e4815abaa315eb874b8c559fd5085e7b5cde53e2611cb899c567ec9e6bfb80fba49de61be8e28e39c78355d4f9ef0eb33e9166bfbb9b6b5b722e40e3f0135e1649c36e267dd2aea2fdb1afef8a6b9a7d6516d49c5e42cdefd8793)
(pk 9 25 0xd5a8ecb718f140dc9e4c9a0e0dfd60cc58f16ac6861f4b72981d1e7f8884ef713dfa43d1d02fd9966874a5284fc41a26560d5ab7c5321f088b14d885a8ad68c0d8b13c6ceb269d33a9c3604d5df6c5171c18781e433aa745d5a99cc5ea6fa9c44b427ae9a5ae1578cd837f28e2b03d44c4dff33bdc6c567cf13c7569b2e8726cbc516b32d6d09e561a7c70a6b5c67a6f11b330f3e78ccc3ae2b38dd9a65a55acd591b4d11f90cff4260eaf08c428ac1e4ef99360d4a079b538671acb58d564dbfa074d2109b08c677e6523477935bd9987f4ddc1a6d833db9a55da31ed9379f103cd2fd055c4dfac83488f6c9b38d2b308a278b78b6e4ba55933d2812e213f6d4eac95c90e81e09fae499a3584661991815e31b186d59e360ac398e7207a6ed068cc868fa514ebc07bf55e0eecfd1db389c566123d88ac1e71f3f21463c0f4d479a875d5931a9d9ee33b57b08d0fae2aaa62fb1590a033be4d724b147d5d24d1f299718a8a8e37cf8669535cfa765a9bc479bf3d3e1bc09268e1586ee8dbafed8cf7313da4a6735ca39f597e31b73eb26b8398a79d5d03b5d1e3783ec4f0de35fb0f26db)))))
(br 207
(br 135
(pk 9 27 0x896835e4c19b346c289e8f0d2483cecd045e668481f7fb16d3837acc77f0db7f15b64cea52985dd623c633918b46746b142bb6ac824ddde5c5fb6398fb456ec9adaeb47a9f3c420d0107dd284e2b0a546e2f76dd9290bcd23f140fb03d3aae5311bc807061193a1f6da510be355abcd8854763c69d47213a9cf64799f3f280ec18085e1d1e2b55d5427377790bb6bf68599c23cd1db539a63142c238ed9a69d6d62f188cb4ed0e533fcf8c59f53b3de65a767f759e6ae33b7710a1ca7574921067d109d40b292b64efd46c55edb49a37fe8677e8c6ead3116d91b7d8253b8c623a6825c5e24ea19eeeda874d10a3ec0b21ff54185f21e4e6393c726d28bdcd25a6364fe48b797e83bed8da69e229017d3594ec46d9128d506bec867b1b292691c8ee6745f1aba60eae42cf705cea231aad7f6c7094ea9ca39f614b486671c94948babaeb147cc1b6b22d3a757f1575b65a0953badb5856526921f932b2934c9f1f8461aba6d2b119e71ec9d4679a4e79e7a2ca38713d591a856abacec295750ec2fecafd93)
(pk 9 36 0x310bb16478b91ee3e4f226a267564a6fd84e0bc5663550246f9f529e2f175b2041536f850d88d97ded93f162b206d4225c9a65ae10b96b873d406ae983479ecacb7c264dac9a6c1a3ce927d4c03fb187594d51d1c65c0b0c7777498a6bd585163431ac9834781a73d4ac8151a4a2c7b60c1f28ceacb089bbcb5fb7606aae8adfb4d0263554a888df599584b4238fdba2b21d8868d898de63458ba859a8da4d57413d1a8a39298d96b069a3b657e9dfafb61f945d790eaf30e1aa8564c8505eeb6399cc63913ca657814d7f10b8b21ed427f9aa93a8751dd93bfb2990f949d3d88b3634ca0279bfcf87557c58cf1ec73fa163f29d393e9d3f80cd05d45bf627a740f796baf3c1b3edb11bccefd0d53aae82f08f8456312784eaa53331b3833bb96eabbbc5695679565a2dda2309c6ce19a6cd7946da5b9562b117ec274d57a77f44f30e14ca773899aaab219b394c1f433e21784eac90aaa926163118dd677919f0b2b0a2502c9820ef63d806b20596b0a4bf4d8ce8b551a38b14dc7e3))
(br 97
(pk 9 28 0x35d8664d0e8dcced92ccb31ac44f3f62ec288ccb8179a9709fb8302e0429425b47e8fa740c5e7a8a799a36fa910ce9c0125f3fa37619893533981c07eb2cd1eda7555d25fa5993a93aa8ee138d110463d0de6312782f84c3e427f1519e54f5742ef598ea647cd3b3886fc3298c5dacce63659e385ccc62f32b21c1c75086cc0b106109cddbba421f518e7360be52493b092cceedae2495af080b8de3aaed9a990f54392d708525bb29159ccd363e1954a3e6458693c03d62cc425d61106c3556d04b11ccc5fc9eb8eb269afd9fc5dac8566caaeb8c598c356611e38e3835658f4a16fc56669ab2a20b78b16731c5c238530944d8668508ea84e22f1ced595ec7e599bd55c436e2ce24fae6233e16d38e0cbda4959333c6619b3a98ee686323554ea9c869f0d3c76a69b7f58509d5915f93091f26e24fe3)
(br 227
(br 67
(pk 9 34 0x19d4f6676da95758ba23678ec9a5dd4757959ca759eef93f196884627604fe6d03abe9c684dd7574920fa31ae350c63e4e3538e3e6c77e9aa61bc1a1e138fb6f135c77346cc4a6a367b8d66e3fa04cf98ae2633390d34b45d679fca6c9f0c6d713384a3e9f03c3ec7672c31ffd7061271423a64f66fd3b2d219af5e659a57e0ca7e31978bf56621d7a8e77c8f35f611d8a22630f67b6a8e2128bf67f1b01e2dea53eb8c78cac8df953eaba21e0de429e560f0c49c745bcb5ecd560946a6cf17ea69b42fd19c64b0ae31eccec736b8e0d4a6324bf53e20c0739ba5c6f6c8655acc0f3d81f8e232b94d7a89ecada5a211a2aef986930349e19c611eb7984f5d368f84362794e79e52ae8b9fbcba94e613eb2aeb1d733e7cf7459becbbf68711988d4f3e255d1be8cc34ec507385e44f59a2c97d0ecf9f28ed61ace87837f1670446b84c3e607e39cdfb4381e4cb5ea6b8df86a22948ae34c7299c852d7a88dae17c428761cd3141e07cdac9344cc5a70703c35fe3c6d629a4ddce671762137cfec58646baf4a8124c6a9d09a8dc7fb30e9ca636319f33)
(br 57
(pk 8 27 0x24e0c66226729b1d1ec3108d89e57b0fa851cf819506ebeb2f323f3cf3aa3b0722ff604930cc79e103c78c5d89b8c8bf23bda7b9feae8ff861f9bd738c0e76acb5c4cd97161b5c4355aaf901e69949da99879e30b8461a7ca4a25bacdc5ee278999c6d359f1f94a720ecc04ddd949eee6db53ee309e51083abada3798c39c7c2611316c7b1caae919afba6128816e35db2dcc74679d64138fe211f84ab1a86613298f1d4d90adacf7f1f9e61aec618f3fb8cedb47e1fe3cd08a6a98378d2883ab31c98c861ff0b155d28a9a23b388bd4eeb1319dd838ed840446da379868c7e362aef9f1f230a044f31ad5c4b75290a36b35159e67fd3099c0e01e3830f)
(br 77
(pk 8 25 0x3d69e1d5e36aba0d8143b0d5f3eac94d9e6760c674527e5d1f6c8062c41b2928f8d8521dcd8a173ee5726bbdc6d8ee34fb59b0a5d35facd94382f63b2957ab29d08f3e758fd9e6793fcc6a2cccf4762947e347fec1bf5ccccf532630ebd535c1cc31ccac93db204df3ce3deec2bf6619fb63317890cc3c2985ba427663a4a71a00d5d20d34e6af03aaeb9832ae9337d352bc655cf3a38a703ea075651f35c6de2c78f63653809271c89e9b3a0146fc651ab2e3abaabeee79a994eaca746c12fd94dc60d9579a3d55367c8b47e7e508fc27bbe38d31d967c1aa21cb6c8f1fa4cd5648fe20d119d0250cd7dd1efe6a2b290a43112dcab4d4f8b943b0be41a9bfa13c52ae9459ceb6389ee3515e50e2e59e9d1fb15958532b39bf4e4dc18d7a7070f)
(pk 8 30 0x156d96e8e5975189ea2879be7328dfc49cd40e11313f8bace03b5e1ceb9f18b5f2823f2b3798e99d7ae07f511f9573a3e734f9881d4a670265628d5c51ac427f43b6a3eb233fecf32a08ef3c62b2cea647e78c6c26601ceac867466b8d55daf0c63cfe6b9fe1d5e8faa8834fb08c4cc7ef56784729e195e30b1e9f28a3e0f03e56e9fc28ebb98d48fcf30e54c3625371c5946e22d7d709859c3923579973ce38783))))
(br 87
(pk 9 31 0x1c46e9257151f2ac41afb21f91db5508eb23f2d3b329ff09eb3e57d99ae62c632e1e7876564f328d188382387c71c92963b0a5151a55842eabae6bfeccc8f67188ac23f194a43ed175aeaba9217317190a5b84ecacf15b1c3c8f3f9c59fe420cf386da22027f313b3c8747fc2ddd7719941e2c612df8c6a11fd86a938090a61f543a54e37f67986bccacfc303e0c798b1c7ad46170baaf8752b0a798109d544186a359dacf5cf2f3c21585c9e13e5479c33e05fca54fe3f679da4d64af533270706a3d9cd7333099f8ce345994fe8761da71a5679e75e71c308e07c188fd713d9ee319e38c1fb8f7b367307d69f32f19eee311c1bae60e2c1aed7f1e709d7460745b3c57853093c212ad84c37daaeb8cef1c270f639c8f32e1374bdcdf7ef0d0ef342c04239d52714b4f3af30cd4f779faaa90e41bac2b279eb3e7580a3d89b58a8fac8fcaf533f41c61ca343b076727dae6633ccdfc9d6561553398f19c676aa9567a1de607c19fb6175abcc266e3c723c0e214b7c1b680e1759f28a31af31a76b8c1d08a0ae34ff58ac755ccec19574473ace44f43e13289c85b5fc87e06b)
(br 77
(pk 9 28 0x15e3f027955a3e7562aaea3def0e068105e51c030e1aabaf74798bfbd7274fcd7af0dfd635269533b069a09eb86bf6b34a8d70947071fbd7aa08c09861d1f1aa540394947cf615551f94022796b0e44cb3e01f2a1d0b5557a3eb209c3be5093e12613d70d2ae6c23c7e33ac264f3acdf4f987074ab5bf6c281c3cabaa389bdc6ac2a7ca3aae8abb3f6b1582f4e812e3cf16e358e4ff9813149f09d661a612637a955ec5298f6c74e81bd8364c2786164f88e13651be3c57b65ed9ce1dee6f8d5d647cabcc7488a1613e3ac81be6a34d5507068a36cad5c585c62b7b8d26a38344c9e3daa84ff31cd4757ad441b15e40ef37be53deae947973ce54876f9e44cd91bd679aae91d703709827dcf84f77914277ab2ecf1a716b5719be29cd1a47a16861b615c6c57143ad54436cc3e634277921b167c0222d77b9be0e99dbaf3953ee2c567a6b290d0e23e5d6138699c723a68b4900d658e01dcb8eae8050e9f06e795843f3c191685a6a756a6f88311628387b1ce037ebfec986b1cea9aaa534a9fbe31133)
(pk 8 27 0x1303945238a9ac70d2ae9328f2a2c276a13dccc50489f94b0a311d0d27fb03eb80efdca9fb9f0dbfdad53f0e8f8761a2b51534df7596e20cd213b14584f6bf6737f1958d6405faeaf1988b2b1c0e1a95317acb4d845cea3e1c86bd88d34665a7ef5dd6cb9e33cdd6d9756627a16abae20e88bc84feb3cc7c9dc1a7c87f509b128e0e04189b6ce4c19f1f2aca6abc9dca36ff40e9d82fc196b4290b55d7160c6724ca8b49611a318464f1c3f8d13cdf198466a288dfb09cb445340e37ab2cf1b6535156599c7f708acc31e15a8a55825bb4a4e94b83670b9653b85d65d7217c67671c713a6a6c8dc4e3f9330a7f137bc7c02227faba070f)))))))
(br 166
(br 135
(br 143
(pk 7 29 0x2897e9d048d9be37d8e154485c9aaaa7dd094ab6286e95a2d630a1629a42f84d9b3758d30aaa6d28e4551a13bfc7fe7bdb036a94dfa139189e77aaa6e14023794aafd217c81dc8cec2551712f7b25be0cf32407477492d598a3edf7847313db022b36dba3aeae86bf9bbfb1b6efa33ac2ed116f8505f2793)
(br 155
(pk 8 24 0x7e1d314d6c84f3f1af6d6614f1d4603d5dd17e9d17c2909cdc8368dd462abc4aa86ab9c4272b2af9491e59387dc78dd1a8d6756e45b615555c6c1f46a69b614a4b6ef759c785fa781f6092f63470af3e65fa2474b648f3cd5fd985dbaae7b8bef6d449ac25584e1a7fb0a02010568c6cbf5567cf80453f72fd12dd3a8bfa37b7574229d3493a0e2367a5e896eaae9c4acc3832a8da7)
(pk 9 38 0x14c622a114cc50b04a9c1cdd9a355747253fb60a9d7852adec6a27444a62db0a0e2fed534728d69f7155d924eaaeacf64512777246c50c70d5c1aabaa789f1e2b18fcb06629b23fafeae89e4c49c261a353c35ba53158de5d005fcf758508efdaf6371c9b6af6d577ba8d662309de58315fe8f6e481cdf7bbf5bad90558553b08a66f0d7600ec7e6aba29134b41d0e37b0bf655b34900e357ec22a4acf1d7eab98f1e03bb60c86262ba51938eee35c46af6f1c46c2bf5eed921a8c56abaf226eaa31bdde514d1fbdc156c838520dc701e945d65204f5a3581fbdb077ed66bf17c29eaa7e0eca54627027ddd124d4935216dd3106b653a53a7a35bf6c77679dec1b1e2b711b2437151d563baaaef21f8a634985d2ec13bad38179d2d269f9daaeb37952b88aff49d9f24a8dba9f3fa9c453a7757455a9f8b5906abda94bfc7133609ec40767852f3345857ef754af6ca20a289652097eb14dddb2138d623f06f10696eb277974aa2f834d4dda760c9a4d5718b1dd8a2ea1a9b18a19bbe4aa629ad198f574572f)))
(br 143
(pk 8 24 0x61f231aac29d8ac054dec58a3666c2acc13e8e9d44f158fcfa59bc8ad0a13d698eaa2b2fc7f3451a7813f9610d054b5b91f4ecbf014bebc5a29ec6ae0c36f29a6f94e8505f3c153cb12fc4f617282ab129a6cbdfb42ccdd6025fa24b4ff4fb6594311a6913d9555b27fe1e23770655cb4a2aee56163b8a9ea35289f2444fed8564e4daa08fde095273f9df9ae89d849a4f599ae9856313d3a3b6af3aafb5db628c63eb3ccf0bd5778ad2163f55d085519ff22adedff5f677e3b68abcacc72bb63ebae44f0a4d8347255d1395875bdb1508745fb9b64db09e239dffbe2af762dcc5aba0978915f6cf6c3a11d354630bbc2985f227ace493)
(br 141
(pk 7 32 0x63552acea682a51b7db2beddd279dba11c5327b1594946ec6a13dfcefab95425ef2f25faeb159bad1e5a2692af0bd88d7e1bc129f55d8b4629d98e4fe8f797597bd9134962c2bdded8bf08ffb3ada276a70c5febcdd27e109ef2fd77899b)
(pk 9 29 0xca6211c389e9a4955a79d75743f93af3c8220f4f7ecfe4377f994f85194bf6c786fd1e729daae95853d5cab95e514ec6abac172ab4d79de7d3c9a9e556167f14d7e1301759fddf34a7913968ec72edfea484d2f761f568c4bf5993a17ea6b9c2fb1e50de4f2743ec29cfbba04770b0a7f35f825ed82f579a2378d5b251a78c50c1eb228c13025601532af2b08d413f592aa85847779684ddb1dfb3e01f1c9d30ca64e89c0bc90a07639d8a7ee6a9d7286f3577b092ffd759b2ae8a66394b524ef88765ec4f75bbea8d969569ec52146a6ee8759bf67faca6897a9a69d8d9fcbf267981daa511abf67f4d75acd5eef55d2fcb71d3ec317b17f54ddc462255429b2dc5983e3a5ec509413cd025890e6a026b2564d37c2534aabd456530770c63a714d55561f5de52aee114f88d0ef298755c4eafdc18a34f9d88c6a275932894efc4f7115845793aaaea9e92c31e73071b3b0d51dedb65eec2afb7aacde6eb0dffb55d710a6bf3bdd48a2b3c9ee37a8ebf1b6cb0aeb10ff6fd63927886c6a3c870734624615e712f2a755d519dcbc873b4be163b7f1dad77897d781268ee1d4e02539fcf))))
(br 103
(br 165
(br 107
(pk 8 27 0xd3ce3959bca8cdb24edd0f0871a763f4e92757c932f46a7b74258413e4916cba243d66dde30a3ef0f29a74ea3f57b08b38b4e82f5ed13c62ebadbb5746368ebcacd9724e3b82f1d2039d6b13dba31fb7ae09e31eb83cb64bfe17824eca6da2b4eb0b3dae0fb7512039c65c3c4f0af11afb4abacb87f91c6567d1d84a4971d5db338ea9662baf53c3a33c9e27dc2c3d1e9df3167de6dbaca63f6e89ed7b51073a1c252891b055e6942459dbdb0d0f61350895141f2d65c35ba4545df6f5c9d361726b162def2161ac41758e14a1759176b863745ac3ac7db33)
(br 97
(pk 8 25 0xa28e38b734398a7c30a151a3bbdb60d6b7922e7d8e2b197eae93edcd2850f1f10ee69f362898e3bd5d0d8932ee30258d180a9c81e631feb189850ab5c12891cad61298cb6c213f1a8c2ef113a69b88ac695deaea8cb3ff8c486481f71f8a89c55c80578d8bb18a24c67e46eaba68f588fe3a26a9c6b36d6150b75a25b955f21d23f4f29e8b28a8d6a8712f975574660236b58fcaadae6eb30c7cd7c71cf0a39b5f3cdb0bc3)
(br 207
(pk 8 20 0xd70c75c5f078cce3c649b30ee8586776f271c67e9e1998a2c17a1f0cf519b8c6cc6c3dc8c647dc587ad5ec35acdcd1913b357461b2f126d17d1f226bc679e53cabbc58e76af298d9b7296186cccd99f0ccd5862b7b6e2f3da093b47d5e17c665332fc79e9787771871c625e5e6766d3bb27225b6353165c3c2a25e6a6bb10ef1f0793e6619f921cba389dc5f0571fe318f5ea7b5dc66ce357624a4e99e6a979eb5ed70782b89e3015cb9173e0543ecd7891ab0d89853e4ff1bdb07c7ce323763c4d5d1c6aef58c6e268bf68faae99a5f)
(br 217
(pk 9 28 0x1a623a0e7b5562c6a509a38607da16db216c445eba9b2e71978a7b2e343a4398a88370837ac63eba48be7616c619dc7d1ab3075e7d40e98994eb9a26653c8b36c68784962f288d638378aab063bacf8cda733a98c7385916938e65d4fb7913c3ee14e32b38da23167aab1dc62ec4acc374f0fa3144e5c3b3e6bb0a5ee336874a649b30780f68f5d5d38cb59949b459a234b5d5d79717a866e3c27ae1a9e23cd988edb2ec2c1a9ef2e21f1f30c7345d5d03c3ede6c1bcc7d1b83a27a50a160906b165d84f592449cd0f86078be0160eb880e7cf8a73bb52f21c85e7d7897909980bcca5eda7dc5c7c896d956496215e5cda92c2ff8e5575c6508b3c73b81f64f2cccf8c7184f585402d565ac0f719a2214a11a346753e877ac7ce3c2713321c4f45d79121baf3b6078ad9f1e57a4f922dbac4e3d647b8d51b6b332fc5bac644aa98d0b159dbcc5d79226bc17bac0ab127d0bb5954dbd7b441ab315e5c3a10b29369584af2c18571e4181b1ee5f6e42502d833ab898abd2398c4f23d8e72f277269eb0f4f3db1ce2d855ab74048baf33da21b8f8e6a61b334d6122c73d762074d1158df5e1a5f)
(pk 7 21 0xd43cdad0f04a684713d8a1ac38b5cd85e651588cb87f1da4ebb1dc07de7a9f5e2d329f52dc9384779a9e9ac5311dd870cc3330cfad2f18a279583b0f8fbac253113d3acf1f47657c465cc4689e5b16b8fe0c47dda6e3835c4cc77e3)))))
(br 161
(pk 8 24 0x5984ff23d93aefe7fd08a5643ecb58dd19594316ed71f51f1ecacb36ba89ed94456a79205f27b0a98ef1d86a78cf278d06d5d18e27b6d9b0d46753c95b14c2b4c2c41bacbb298042a55d51fa876e9e37c6cf8c4f3b4b749298f62db1d4f7186b0d5757e4bca362fd6bb1d4f678b3cf1ad90fa67e2b0e1c382a3b4ee32b611ab6aabf49a2852492df21f0fc9593b8f6c7ab9ed93544151ed66023b8737456768fdacf6ed4d7aba3b36688ef3c51f31dd3dc7830a20dc23f3cecb163acccb9b550add9e5a236db90558565d1f08e4f55d047e333)
(br 163
(pk 8 34 0x5a55dfe226ae68a8cf2ec37694d1e06c9f52ae387dfcff1998ff6cb69a9c4ab132f7598ed9f301786618cc6add6c8f685987347e75599e4a3c63d7cb8ed36bb38e9e71b0c68e2669a9f53d468b6b9db6e38dbe6a837cd8b2959ed3298fb60c862d94d4f71793bb89e7518cd4bc1a8b62a75465379fd1db0a102a2f8a84db7b112c9ded9d568d5e668b2523b617ca6778e0edffb42ffdf8a53b7ac1ac63623dc76946d11b798a84285663b617da46249ca5a621388fdadca4773b1cacd24a60deb22769678379aa55d47a8d6b1bab83444c7714d34d25698d46bdaae55f64db830356b0aca5577911aa55796d6918facaa6f8c3c9231da1bc787)
(pk 8 33 0x1ee34e9bb8dca40f2d836b23b816aba6ee1a8d3e3925ee6eb5aff97e169be376a1f1c2759a4b14862b53d1e6382adccea69aa922d42eb9fe71b4c1537d8a6d63b8f3c420d67c7c07ebe0c858688486ac8acd3979833f073f5aa55cf59a9e21872cd2f2ebcc0f3529eec32fecf58cbe079dcbd977582a2b278739f7784e3f17476c5b1aa5e766653d7e6c0cc288741a1e73637ec128f8e64f55d45e3cbcbf6ca47564274fa1c86c553c56da928fe21dfaf86495f9d456f367ab2fd0d03f1c4f307d629c38c5d8bf363b31e338c7897b11381e1a4309c568f565866a45842b27e33b16cefc76de6279c6c50eaac74e8d108ea775aaae5375b0d8347d3e68c5ae559686c665bbdb55cbf6eb8e1acc56e33b5654e27f9))))
(br 180
(br 75
(br 161
(pk 6 21 0xa2b579b644ecc032f09f1b0887357da8cbd86902425647dd48b564d4b361128046fcbd88daf3b3d717ee33328ca3f713d16acfeaa82bd7c3)
(br 87
(pk 5 16 0x939441f1e332d528ff41538cbc6aeb2fc69a37f525ee33314669ebaaee1e115ab2cf)
(br 163
(pk 8 27 0x1894a76d5d1dd73a3e1e03eaef99a46c6dabb34dab5d5c2e81ce07d53cff475edf50985e7583f3e6b9576a8b9ae7e369346e751062269b297ec7eabbf5d8420f61afb5985f272166a7eafc16deac5868b4aa24abbccec08d5fb34aa94646b313cbfca02eb33b7e8bfaf3a3fc69918ecef12932cd5609446439a13e5e7e9df8c47a49a5fab31288db4aba7717fee2b9eb0e907e9493eecc3a31a8c4893e08fc5aedcbf586a36efece2abaa3689d65ff998ecbce24f33)
(pk 8 28 0xac9b42ed911aab19a76ffacc4df38f1fa4bf4d9e342c8b6ba756a877780a5e85af79eeb1db34c05f94d7aa638628eae95748d547efd3b4787a3f5d662b4bc42bd996b2da85b064bfdd0e733b1aa48bf0f5f6ca5d662fd718fc5f13e62e3565d6357ecd77b6d5c979998a02f77ed17c46058fd54073b8c6d2f319563b9475923dd926ccd7c336aaa5fe65f793986561df1966bf55564d11f988895fb65ea3f344ae729efe671f59c65e017e2afcd7eb6eb642e6def07f97b582e773aea9b7cd1f23fdc47afde794eb2b0faba0ee8f2e8dd1211c93acc56f306eaee3507c4f6c849e8c2537a3e1d2e2aba8dc42231aa1ced44f3aa6ca377105eebe328fd67c5f8bfda6d2fce3dfc67195986418fc6a979993))))
(br 61
(pk 9 25 0xd7025e2f338e198d938ac6c98d4d25abd8da4ea84e5e1376134489e36635e439d83c022ff3ddeeb799b4cbafdd6f6c3ceb013a83c832485f679565310668bb01f25161298c295f68fd99b5d7ea6b9581e79c9ac8bf734bc99dc04d147930121b675c46227326b14bd0e7bd983a57f866f99e0bc056b079b21dbb8c5d81fe64df6f28ecc4b3caf317f0e68ab297d7d5d1b4e259bb85b2700d647612fb628ca115931a6bc264f09e53db0bdfbe3007284c2eca599b5678dfa38e69d96c6e0df9e60d457e4d2251b2a2d8305eb9d1f1abbcc9c5e1c65cf2ff0cb3650a9175ec2bcc263788371ad64df390de7159c6938b70a6ee2e55e04b24eecc45348b2888e31aaeb2bddc6b35f6437ce7529bf4af3636dda69dc37f9eb8178b02a8dca6ac8ba35f747de6fd2fdc7d48f15bfeb371b8885d66b8becf55cd35538c9299dbf4b43e7db75c776cb7546b54a8ad862fcdeaf35e69d8d5ed9be279462b711ab0ff657b8f193fe67eda22297999575163bd704b127508eef10602e3042ee5e3bcf16e696d198de8614a3cab6295eb446aa6177e20fa7)
(br 89
(pk 8 25 0x183cf691198aaa23299dd572d30eb23309554bf518db19d47e02f747b6b2ab21dd96fb36b2f11583be78a7b443e5128cdd7574998eb2b773f403872f2cdc52417a7427614862b3774bdfadbc627aee255aaeaa3f29b69274a1564662247b5e1d2a1397a754a4dddfa2843b68f199c63766054ad2f4eab2cafd7628f0a2b0b93f950e7ce03b45bb26d5faae8252d3b2615cbc3799aa90f8642d3e979a6aa33fdaf0bf1bc9bdb2fbc1bdd8501344338f7ea2445fb09cbcabb0e278ac19e1a1c566c374a4ddd3bde0252edc6563bb328a48ef69878321b14af5a55bbc6662e2aa233298fa7)
(br 82
(pk 8 21 0xc297a8cc3264315986dbc40789f11b218ae68fcd323e978d5eeb58ed27bccb4ba5ff6787726ed26f709cbc86b3158be3151174bb36b0c2df1d64d7718b64d62bed46437a9b6b2891b28d79b5557b6b9fb84c35e317bb7108dee6dc18168b7ed85b27ec3ee6934c5123565242af6699a4a65a5f8fcede656679ede1c39d0175ce97d1e5c6d26c2bf7fcacd547cf7f338b7c27d661c192f7febc5f9af5edb662fd9775ab20dd6b799b668e19c5d6626ff1815d9aba22c57f841f09d78acec23c63697a546af31c96bf67bb89bcd11888e6f999faaf2d458d41e432af95ff364ab2db309e5662cf3f6db5938bf666c3a7)
(pk 9 35 0x71260f67b8d594bc05938b6af1b0c2e5211ab89a2873772d32e7b5c62d72daf0795f0b4bcecaf2fcb7139a614ddf8c614cbef3e978cd86f6c4e13c1e872d47b29f95ab2560f08e891bcd137c284853109c0b65279ded0b34c7e691996b694d55c692beced5f3afd0c5cb3e3149cc9c89be357597e31aa3f1b08c6e48572f2d5abfe4fd78bf710d96d2f37c453a2b85bf46609f11599f5919a5eafc3a32bd1e47996b335c657c925e2509cf3e2564b633430f9c842761a75540b7fcba42508efd496daf31b8d38693b5ac23e5df3a25e67ef65eec289ce251986f28b0a17bdcb5391dc92ed6ba332ad6c2b179fbf530c6f0dc516338fe851e2762ea5e6883de689318b60ddfa1146f5ac3a6145fdac091e2ff8bac5d1bdfa33a7579c78ce3ed89f84c20ebdc7208d8cf91ef7da1fa3cd25a63aa6ce199ec3f6c5ad103c0f9cecf7b6f31c8102b1f01edb869c267b7b5869f53a3fd623dafb4d8cbe14d345eda3e2309d0c0bf246387ff13f94d2566113f51e7ef2f3ccc3d742dd668a9cb4c52f6f9b5866fa5e663670b69bfc6017ab3c854bdc6cadb5e47c26af71b295f3f97acd5d)))))
(br 89
(br 201
(pk 8 24 0x83bb51a5e55a9e2321a7d57565575c64aa1c43855db3c0e3bef550eff65e65c197e218d760ca3f3a4c5d29b0dba95767ed0bf7659e7956c511a5efd1a85dea343676b35a5785b3edd6e50b1a88bbd2f766613f886db5126889e0220d7b21a7446ab869d4b4af13958a3330b8baaba1c779e42a9c760eb56c88c3524c2a94461acb949971405eaacc780a9b554aa4869575c2560c6613bbdfa2b2d57e189789e1bf2f28eeb0d1623598d71c12890ba9e92caf5564050e2b03b1)
(br 165
(pk 9 31 0x760e171d2ca44620cb5c5558e770de0ad2724a751ac56da42158bfc42dd7e62c74cbe877edd636922b77e1987851dd7986418bf0bb8a2e10d516a48d8acb6b3d705bafc456920dcd25106c298bb5fb0a1552ad66368f81d5ea7a998645ed7677e8fb2163c5b63aef47c2e9235dd9db5ed543bb1cef29174c71de1cd720ce2a629d9abcd7c18c35f95e79c524e30e7e28d4f3b639d4bdf157afc2eb3158da1ce3de1db5349344c47e0747c08873bd64174c34aabc5b652c7445e6f3dbaabe28fd1f13d8e0df51d69e6d02b30ef5911a4aa8aca794aa21651aa3e871b0babc572f1247d1bc3b7461bfefdb2638476996e3b751da75de5628e2827da518ad8fae3b318ea6f47cee55d51b15fb36d0b47e5fc40fb8e8b06ea315ad6b884128fb14b6249df116c666db27448de342b171b11956aa09477c18031fb3e3)
(pk 8 31 0xf6ed1f10fea9ebd9a2ef65478d5ea17072a9d87b1a432ad8a55c31a604aff52d55c46aba9798e34c6a3f2885e306987ae8f638378dd74f364bd943767832beb2e209e36c521b89dd6668a5edd2884eef332256bdb6e90a5ba9435d69f13d16cb8e5584e4359b1446a7a1c05ea2d85d5903b10d96877cf32cbca676af1160eabb77f4366631d2f63a0277622a9bc18c4ef8c27da922b)))
(br 82
(br 194
(pk 9 29 0x4bc3b7ae1a63ad1b49a3e08ece98b7b32b4c267ef9c252197e622297bf65602158ff27ae11de61a5a1281eca8fbadb7109174b8f3412ba86512a8e85cd1db1cb0c867548ed213ab81e6d2b3a90c75939aa6078fde39edafe69d52390c27866909d4f5429e18268af340b34bdb44a1691d5721a9d832d0fa798e9a110f15f181e15e5f5116d93bf55d7ec77c337779a9cfdbdc684ac718f343d57c20097ee367bdc9b18c637a9d86136191dfb08e661ed87b8c9ae326130deb554420997a3e13eb0fa0f8902843f0e3a8309db58a433089e501ac557538de4344b5c3cb5c74f29fea4f10b36e1b8d54ba499d54e12d6462d72d4e94546fd88998c65e8fbcc530f18d50138d7e11c1fafe2f1db5b291c2725e6256356556435d8e30f65cff3bf31a75ee5faf6f313d54a61e61e34335b8e0c43db4ec6cbdb2ac922e1aaec18ac27fd)
(pk 8 28 0x6203bb09ccf9bfaa78efd4a70f0d9dd9aae90caf2b0ff6d76b57988b152a3567944465a8f81d34d13aa5e17c185fbb60cff53a6aae98f183cb4eee69b1d0d66afb1fbf6174a88f1deeaba4da7acd2384ee3579d6fd71bb7a8ac692f13c0f1a97e35b42e434d60dea75c2041b2525d28ae430f6b84a759a21551fab2af55d663676c1e51166d8e0217cd16134c2557aeda16a709d4f7e86968af0c6d0e5daf6b37997babae97a542ec2fd95fc611cd133))
(pk 9 25 0xc3c181ea508ed7abf59ec3368fd23bf4eef3025498b7eb0c68349e3a9a627bf5565e67bb23eb252f18cb2389edbb252a3a7d3a2b61d3e684d7ec5b3d1f478c65ea755d10879da8c72c31dd3b8e30a966b0ce39f79bf6ca54e4eaacbc564934d8eeccc55c1b0d8ea7d5c491a870bebda2d4f6560d8c8b6ba5efd08e33138561586f0d51847d7768cc25718cb5743cd7cf45ab207f185bd29db240bf0c3a13986477edee3508e699ae874ab3e2d7d8d069bc4f3ccc3d756b2b3281787c7e29b52a8f3f11eefceeabb1c07a742563b2427e3915f8c7e01c211ccf1be3c3f55d1ab2e27a3ccce3d776459d8471bd847e1b2f0ac1e1a3fa7aa83ff5c66631535ea8fd0b22aed2f1da2b84ac72dc2f9a6ab8163ba5ea31faa86f181bc6333fc727613b5c6f2488e2784f2b1dd83da459a8bf17eed8e5197f6b2aeeca3e355c5ef31bdee09dee35fb0bff727836943e693))))))))
(br 114
(br 134
(br 180
(br 155
(pk 8 29 0x38e4737357b67abba5a1c03231dd058a633495f660dd79a5574b1dd9e820b38e5e55cb900a2bb3d05e86f0d55c436627e158dbb23ea34d118d931126c86ea09bcd12059d9b172bdc78ec0b0164fbc11dba9c4cab525381e20d66820a83e03113bef04c7c61a5fde749868de6e1a3bb7a92d7460482b3390880ee8463a4a9f772fd9ea36eb0f29099b2cde6572233e13e314e573de3a4ed3a17cbf67fb679b742e265f8d2040fa36d98e90a2e9a5344404d12fc7204edc12aaf526d9ccc6dd67abe249ce05ebbb47539c5d0563e394dd54176db8dbe111445e3d9c0b814bd5717bf9d0a26058fd5e0b88d9c01f6c77371384ddeea3a9660433c7fbcdb2cc98743d173beaf738ea9612c8e1733a08dec5426ee978fd15d3adac2a59d5f3d50066f1f5)
(pk 9 28 0x3299d620943c91888e023f44b74d26e5b52f5d23bb50acc8408f240ce6cf43b759721db477a321ea946516ebcd528fbad67ea2b2d28cd76ab39310e73266c6231aa697fcb4d15ec23a3db5850981c30361ee2ef1f93961b7a9be69457111f9ea13da8ae6fa68882eef3552acce627f11c100f5ad559a581e31637b6c7648cb87b6d8673261b828ae5588bd57e0b7924bc5552acd711588c9b3c8346768ae41f503da233b111349569d172bba090feaaa4308e5a8ae692acce629d1107cf80f0472d92cb93f1f556d02f1f362d82b315a5e4c772c869d34a2b95623c64e91f52234b61a0aab691e7708d0cda895591e82673f21cd886ddc7f979c66e4c1ae252ceeb48f761182a260f1dbfc93529788e6184733dac26daaa13979fd9e47bd608cfc649974e13f85928ae558db1d65cbf27f0c77b496fe4b876eaa47e6717e0a9125daa5e4b5a04aada49c970e019a9f2d415ab17a3fc01878925f86dd1de14bda1c986f80e79f4bcefcccf2cc089e3a4f89af6f9dea6fb75854ea8ed628e1f7208f19fc4e1643853b39108f2f0465eeba30094e073f9a7d8879c4b1b5008f597c4d693ea93b1ffcd6ac2899baf))
(br 135
(pk 9 25 0x928716d948d85b18f8f9b1d44847479c72e4b6dbbcb47725a4912558f495a559d9121d17eeb6211de84991de81636ab9568f823aaed42279a4d4b6526d8ee5a873ade88ca6d9259b390f56ee8043d92c47734b6cbc4d1cc783a3ba5e7b9420d2499b3fd8eb5d4e8e5c6536d2dcab3acacb4ecd143b29778ee7fb3368daac11e92c68e531969fe5aafc68bd0bf9ce4402970f526d8f775ed905e65ff58443f92ab2f3cc2a01312fd1f1c9b7462fde68711a711fca7b7d6574f36c88944724bea2b75ed957ad04abb30fcd9e347da3e498943acd573774eb29b217211c44e3958ded85d1f074f2d99da1d354c26ea658f41ef28d54ea138da5a08b932f180bad267c5fb8dfd9c5323e43a0930553ea777a832888874f6436d9672af96ccf44397897a88a697a0ec92f7a2602eb6338d94b30ee147519caa71ad1336927181b334b29ea5e6da68dc7)
(br 159
(pk 9 29 0xdb81bda9b721d9e5b6a979525acdd89a2439128a0539d24ff09498daa5e9d6525adb89d1873d636f521d3fb0a2510e359ed96d615d67f4bcb4e93ac442352310eb0a7f76224e412a24e901119f21cecd8c70963e089d67113b4b71a9d258e368f6d11c6df0dc486b506e22c2b688c6cb50940e8d0ff6a629f713176f86dd2d30ed73a31a700c471a6ea7106b1653ad525e722d423e196afb711c931dcec5ace4b5623a46cfe457873892f29116f4e61474bb2b26c191c759fe4d55058e29ce72488e2243cb097d8bb024239b2a98b652f1308c15a2996a36b4445a934bf12448470fa4c7508f154bcb5624bed6a324fa95d08c9297c012fd2fbdb4fa8d8e4db921b64239c80513856318a5ae3118d823d5313a84cad0402638ec6696d47ffc47c04cfda756e417b5873fcaf01656a11093a0be44ac3ea9b8ccaeaeb9a5acb1a3ba32ad73cdf344eaeb3fcb91fe87265aaa22b97e03ebfb5ad25f36eea9c53c526c548ae51e2ad61d885ac53e877600c91bec4030e2344b0d15deaa73affcc34d8227)
(pk 9 33 0xa313e0d08e0567dfcb3038e8748e3fc4e36caccf11c49d406024af28fee35f8ca96697fcbf0bd988d263cd8b4ee4168b8847d9d55ec251f80c1a6901aa8ac720d3fca4a9bb1576c0b3aa8c7e023ec7b88062500bb4b0a4affefca276cc2701e332b187ee301ad0072a9a4abd9cb31ff95883909d2d8f940e445571b292a3f1e0113b8d1506b4e55508eef42d9cfeffa4a4729abe684f811180675e69a6c6753172858476ebbcb477713fa0aa9a26212e19e65a7f978373e02b32b61b3d8eb5d172c553e525a990e069a762fb3b96c5a3389f80386770fc6f1c5980c3c92cc03957e259cc086b1dae893d18fc77e31ce24ef11cb4f36505e1ebce3eb1ccc5af6275ee83fca8979aa58559abdea5aeb688d131578fceca3caaac711a68fa5a20c6d976165e3cdea5fa6b74e79455cffbdb147d344270d22f14f3c5362a76596a4d989fb322fe333cfc57d99feecb323ea5e6d91f969d4239b23c9def1de8c623bcbce3eb328ef7ffa9275990f8a653f7b6a5732d5c65026cec03c61dd8b2f32f99e6bf6ebad2f92cbf5ab8cb35ab9bac876268abe16ce2d75ad5ff108126c34678725c78b38fed28d0f86097d6093))))
(br 154
(br 140
(pk 9 25 0x3bc97c7e7fb517f32a96f80d5e890123c475705cac2b0d85953ae47b5c46c7eb2aad08fb4cb35acb8fd5ea34dc129f54a2c6aaeebe3367523caf39cca8dbaa0f08b7cc16bfa3c8ae178ffae1a6cab9dc69ca838603e6c82bf16cd6c34489aebe655405e130fa86cacc2eb8f1b97f47eb8043f9af2931669d5ed1e6d5e11b99693213e126f989936775723f5c8bc722d4dee5bc911e3f0d8fb8d95348ffa89aea4d9c75dc1b826fe6dbd4065f827722da6e0348cd71624f984e9141d7594c341b9b79716e7f3b8ff463a84e6b1588ffe013f85d4ef54fbcd176b1fc7ec7dd7b8783f1fe498fbad5e349d1189afb6bda927ccb502b7008ea0179c7c68051f416b98daa495a85f3c570b79a77321f547ff612a43ec7caaf54f8fa2634aa8afd60a7fe7af2f9ebf38ee650404ff91c7892aa3442d4202af09dff3611f8f1183ea0d971f5bbe626bb61ae35184eaf3aad168464d5aca40fc78850e6bb4d8e8fc2147969f49ad2346ef84f72df30e634ee75d391f25f26168d4796e1dfac3716a9e1bd)
(br 174
(pk 6 19 0x2ff0ceaa97ac47e3eb271dd33340442730883ee198bd76cea4d1b1ab3820394ecca4c9384bfa3411f9d8984cfa14aa5f38bf0236059d75c7bea65673281bacdb)
(br 135
(pk 8 33 0x6936c2765a0dc915b5cb4ed048c2db33b266efb925881d3f0cb6626cedca8cc77f17fee6941aa9a7bbd0d47d3a690be927f79be79adc8379416b33b75b5c37844654ad26b63b5726b534113329589c31d4f29a5ae82c25a6214c6ecd06a8fc23139e956684dd8af2714c67927f6e546dd65dd66e55468ae6e24aa86d9c8e372fe3fc7d04f62c0bf9a93942f8edb2913118acecb5d63ba6b3fa0abb83765db931a2c6b1dd491cce26a2dd6bdb5dec93faae6302c67533b4159adc9bff035e88e3b0444e6c13e1109d5d692b5b1c56aba476e414d68b6a852f9d76d3709cdbac5567763cc8d8728a75745722ba74ce5aabc915d996e36cab3715b1df3816dca4cd3ad1f7a79aa51f11c7b6cfff2cd1f65d1b88cbf3155d3ea97fe2cd9a3e3)
(pk 9 31 0x4f87baafaa3e6721bbe68167aa9e555d66ffb1c7a8fc16ca5baa9398cef46917b23fe6443ab82753ca3d92438193a4d0b328175bfe6cbde18fe2381b86c4993d34a24455535809d5669f4919cdad113956b2b18e7e62f7374aaa499cf4b708eec7b84138b02cce43613b55d66159b09c2c0dc06c2b55b5e5789e0c13618bafeeb2bd257e55047619f5846fc38373198b157fcaa6c4661930ac833cc8bd27d0ea67fd32eb0d1196aae5313611b548471f816b376799d917a2babc2755d85a8456f702d661596f286cee83ae412bc8f9bf94ea6308d51582f3bd90dad23e02c47bd6ff88fbd23f970eb3e05527f159b69adba5aeb1d66d8f049f763fc2ff32a8371f518ad8e933ea60132aa8522b5784e929fb35498815a33b08effc585fcd1b3391fb3015794cede7326cd5c598d817245b06cfa0924fcb706d15dedc16730ba8ffaf2ccac373383e3))))
(br 158
(br 141
(br 140
(pk 8 25 0xf27a0941299e4792e60c11b79299ebdd1e0570a346f63f5a065a8dcc86de456533d51b7c233ef31e8bf36478eee282514c96e69797994d67547efe132fcf5c523cd1cde62221c251b0af71128abbaf68f8bf99ef23c120e9fe5ed6a3e9f05f2c618f1b3ff58bf019d6f52ca6a317578df1855c82f55cd15aad7ee794d05eaaaf4b0d478adb54504bfe440373185ecf806a2118fa6473ef624b09a5b1debcc0b57aae0fbbd662b27d4d3259e12ac8fc2ca57c2856efdb96b23f09ed1c3451f0bccfe3f0ae3e7481)
(br 145
(pk 8 28 0x235b3a59fe0bca6b9cae415614c8065f911eb7c12bfe9bd6612d28a8a2355d32532eb128e164b61bdb0af34f853dbde2fdb4b93bcc71c035ec992cbf47d570958a2e4129f55019ebf82ee10d16aad8a77cd63a58b93d019f8156773134a5aa816efcb4c73ac95323f6cf979b1576dc58e9ce0bc363c533f91f85344706ef8abf55612985d62c2837ac634ae174f4882e1785d26f31ecfa647a3f09099726ddfc6dc58fd7)
(br 125
(pk 8 29 0xa7859c13cbc0645e02652df08e95c97b7708f58c32e7cb58f915fdb04274bfcd217edf75b6bd7b813eb8f47a6f87dfe0347c8bcd14bc06d635deeddeae06bbdd6749bef74f9bbe0d6091c3af52f7784b6bff8b36ba6bae4ff77e91dd6bb68a9eedc55f098659ee38c5d729a7c4d5e8abfeab9fe1725cd0bc62d995722fc2d734a6a5ea33d3ff746bce7349dc319d2ffaaeb52596b6a3c0b457dbbdb3fe7ffbb778984b3ef730a6c2994bcab35b4d28f25f4aeaf8ae2d4888ca303329990175a7d9cb551c469f45e4cad60bc0697b5d54c2776d1cc276e0bf3e9a42fb2eb28bd02ff6f4669c5775ad66fee87777850d5c5fa7c2eeb28b6eef7f9ae5fbad3e23f6e6e0895c8107dee5abfc939a26fbbca60bceb62889be619f51eb985de1755ccc80c5512cbc42d79b5ef9)
(pk 8 25 0x14c7726708e7b4db4a53ab51fc6abc07d7e2fc5c8afc4a45e915579668b3c572a348a69aae2b59f592d4c346d75e1dcb94d553acf4b5d788b6b8eb8b33a468737a6c8ae2fdaeabe5b45763caf2cd7e731752cae585bb95e737f9f1867f1cc75b5949683e9d551b4bc4532d746e3f2897fe63ccd1554e936388968252ce66d034d33a646d2f0bc614b021286a68db1c96445c8cb8108e2236122fd9c977b6e47e9916b9987acc29f7f79b5d2fef))))
(br 139
(br 101
(pk 7 24 0x53cde082478be7d856e94fb7678afca3cd2315a29cd30acb811f9e53f5e97831649b63b816c2da20d8f9578fe59b77f2d43bb1578f1784bd1882e7dcc1808fd5dd121d4bd5edd61597f2177fd39cc55798329aac419fc04b4d3262b47f984c2705e8f7b8d056b404bd96aa2b9c2793f09c8a611f82d342e63c79cab0261468c86facd859e6ef5e0aa5bbc7779b69b)
(br 151
(pk 3 4 0xc5de7f1b0b987)
(br 111
(pk 7 23 0x49ca1e68dc7290a45c17947af32cf994edc055df847eb9d451723ea1649cb5b76417f6ca2a8db5df4e650b912bc45977a0377965c8bda4c7eca3e889a4b49a2b2d962e4932c856ba5345702c44dde8aca5ed86864d2af61b35f9352c45e5db2aee5aaf6dc6c0b5393dd05c49c296cb6b165abe1c7b62e0bcff98370a7f)
(pk 9 26 0x1bebf458a2a9f2a1db4847d59bbd05573176af679aa09269918a3f2fcf597cadbe65abbd855704a0b69a535e6c4419adf0b3b5795fa1ebf061887ab35f93c1ad31566abbcb252f704cb1452d4ef8fb893dc186585052dfca6066d4db0a9f1e8eda4bcb2e42824c2c46fd3877ab934ac63e60bcdd7965c2e3f3daf28e3218c93d778fd9718849fd065817b2a9834d911e795553e62831e3bc178b96b6a6a09833f15ce5cc22ecc94c0f9318d79e464f4da85abcc45d32f92f83f0e654ba70689a2db72d28a2eaf3d9f3f8ab3c9beaf4b1063e92f9a4346fb6eff8a2213dd37669bb84b48f23c2f6116bfe176dc99bb816e3cfc4a1fd506cb1e89cc1f9820bb8a5acb315b67f8b54cc5823483ef483dec462ad6cb085c5c8b5cbec1c167a4709d47289fdbb4e3fcdf2b905e2136d975794d73bbdeeca54ec515b69bafec2f23d3f7fc657e05e173be59ba3))))
(br 133
(pk 9 30 0x8f8f3a50c4b0aaf55877a3490a12fc7eef17f3a44ad71398bf1a4c748bf62bcc7e6298a7f2fc0aa92de4059dd547f1e05e77749dc1815f30ba6522b16e3e635abcc0569aed7930bf79c19dd1db79cd348e6ce2fc2ef315cda9c0ee6c5b448edacd25e55e4d0e1b8f23c25c42604d2969a6760c938185ca2f6a4b64d10d7fd1526a748e832360639e5c93b142e4be4586e06fe41baf11a592f80d130e3162cb4da331e1b53a24d17933a59cf0a3fabdbe45fb8e68925f53b062133b167c364b7ff37a579cdb977a6acd54bf6d3ff587af2c1d188d5759a682f65d7b055542e03778f5ee6fa168b4faaa582ab54e23def599e0809118db066d5fb8b1fbcf2569ac54485cc3896db163f4d59a48d99d1f79c15086e28acd15aaed8520f80c0b6153e1944bbe3c8bdd2d7cf29e68b63af72f)
(br 151
(pk 0 0 0x0)
(br 145
(br 156
(pk 8 21 0xb3094ed4dc353b84b46d79a95c0b55fbe687fed0d39bcd46eb267f3d0e99f25a8cab3bd46689a61d37d3ec50d19d9a7a4d5a7f8b3dcb4e65fda85a5505f797e3f172c53d4eb38a52b32afae90ed3799eecfde33aad3e4bc52164cfe3fbd2df26d652f7848c45b2ed25e1ca4c2da4de69eb29139907faaf358a4d96075a50b59915de56668b0bcd574588ed1574eb54ce4a4c21a7a9ace6130cb230885dc39496b13ad6a7f3bcfe5d0485d3447)
(pk 8 29 0x1691ec42eff9563c1d2b934d7f4606c79194784aa694567423bd12fb0e281600bc5d196bce3c5cafd239f88417f1e7362b0a6d1867688fb8b964d531889cc6abacc6df68c55f932b50b61441a7d7b3f82f758b419da068a88c4222f458d55c5aa6961fe2c321394c8b1a9dc3460d11c9826f842f9be7e96daaaab8520302d363f285db3f616539d18ef45b682b9b6cbb728598af746c1ad6b7989fbacc469ff22af94724a6aebdaa9beb3623f42d8ac28477fcf411fcc030b9fe05bffd65ed3a4d3e08e9f7f652555f966343163795a08f2d359c4ff95aa16c71f5c427554ddeda75472fd2cfec55183a9a51bd11b2904612c7a750b116b5a3c24b5323c8ad6b3778d36877e258f065ee34a691cc61383a9af27f3f87))
(pk 9 26 0x55816d5518b2d94aa9b6ba0091c391ed308c5f1567e6889bacc5f33dd8954052c7f946150300c492fac14b4de675b1329313987c1f7ac36457eb496a76d0432df3aad1531801c1ad6a4505bac79bdab917016298df3a475ecae5b744877eb3f0025b2d6a14ef97ce634544a4b2db317b1331a475b5457201f2ef691e4096a9851e9c09e78f23c45fcf478e28aab1d14c5d01b75478e63a8f7213806423f0c7706b3b824fe0b0fd7beb2aafc3bacc7e5357216d672392cb5bb954065f98d164cd8f9e3e77ea706e5151dba5fb2ef73145dacdaeb3ad8f9e1158b45fd18a8576dde718f47c3a6abb128c9a5b6cd1b5574b36c51df2cdf22e28908f1dba531f97bc2689de0d23260134de8dd36c3342b618f08fcf29e66d2b51b1412142172fc36f993c948fc25457349b659ae9143acd3a1a6abbad2f157b377008b9b05a45d6f305e0991d1ac1f4c9a285bddcd2628755db6690e795adb4f22e0546f35396a6e1af))))))
(br 166
(br 143
(br 135
(pk 9 33 0x1f4d9d9df5525c4ea32bcb1c346fbd8ae2752e47296614e98f9949db309c726d8b82f4dc79d53b09c342e92e296c5c2ef8fa08e50b5ce0a9e74a136c5d6a854515d713184ed905e9bfb6dd04865f265bb88686d9e75493b4dc74b60e709cae5e644d15fcca5ef092736d4505e9ba58eb8edd04819e53472534a15ce0304a24659a7696c245bac4ef79189cd38a6367f8ad352d25c5373184ef27f3bdd4cf0bc4a9e7c36f279d12bf2f617ebd87472a96e9e728a124cddc755b8bf536141b8e431b61cc7cd91f215e525a476c492461397d61b796297b63e1114d538bdfc7c6b74c6e29b84ec288e4f94e172fc07d688fac071279bad8bd11fef3f97e753bc4aa708ecd181296e1224cf5fa8acaf375937bc9ab43fbd8ae4f3d947d12c1cedb248acef5a96eb08e8fbdb05789977546606b6ba4be2b4d05e3f4b7f2611a69125bad3ec5448897b234d531d4895a9b8e09c4de566b9cd81)
(br 125
(pk 7 19 0x364a702ddd342e965ac53d1276ee384c234db9c92fd744997cc998b52f067fcffd5c9cc9e3e31d334cb15d6f365b3265de4bc2ca9d4f93225ff25e453a6545e9953115252a928af6b3ef11feff31750b0125f4f9de612219cfa69e8b91f6f80ac91ff5952b58e908eb3799560b6e5b4e47db675eef9)
(pk 9 30 0x24bfc56531dc23f2514bdedabbf783ecf51a6b15bac29be0189111d4d99e1785d42bccc7778ba68e9048d862f598bb928c71759ae705ec813cd86bcb3c190ae277c2cef11c179441f3f866e66f924238bf024409f9bbf6e513ce429a46df7e1efc5c74b06cf577579bf123f83e9af31137c89ef2e9359fd677d1cf92426530d60ecc1febe74a6c531452232688e48fdb7f2047e4f33a9a0bd2f6e94c7d02c71fa5b8868e9056d66ba7bff06a58522b1f44d7b3a9e8fcd994535ed3a0a883778d80d8a1b14a5e23f21b963fc9e3e612f7de0bd9e9a0ab74f38537c0677cc889f23351c74b88fa9b84e63f323ef3614b6ca6415019be1712e7fbc8aa52f0ee094fd1912ef8598304898cd12bfaa30679cbde6288e97b1dc4345f9327cdbb2d1e8fad928a2b9df8321a7459f7c7ceaf23fbbd3eb31cb1c7fcb265693a7d7123f6b0d27d4cf44a1c845c5e66da642e9a5bf79ed508a3e5a1787d6dc69128b761536ad1813bcaccd96eff85f6788dd62fe59324cb58ae209dd496364bf833d42c1)))
(br 135
(br 155
(pk 8 23 0x23f858911077750bbb23a4db10b94829da8d934e91f231d35267b4aae67aaef38dc1d323a288deaa7447cba15d480c137b14537752f66c27edb74aaa9cd13774946b0a53a690dc229f1f533c8f265333d0a3f1a34523cdaaf1213791b308ee9d2e8532f16be6bf1d4a291910d3c751ad576cbce6f783b9e4370b890bde9f4bdb29aa2b3c17b15bb4696094aa4aba5edc0eb6f1f01b252a2b291b06918d3119f4973e34624f577cd6e81a3ef7d19e60bc7751b29345edb747d36ca98fcbc0951aa48966bf0224cbd85e60aad5ba511dfe42eba6920aa358e63e491280b3e95769b8a7456690d3cc472c5312f2154fbc8f91883629d47e966103012fc99e9de057ce3c09c8bcd57118e66b1)
(pk 9 32 0x9c7ac679aadc51ecf2dc172bf2ac1504b0a1747dd614249d157a8470fea87f0e6231e105e4c0957e142ca53ec284e11c5fb11130b18a84eb8a31ce82769097f0b148cab57005dc286f65ba3e5d2752655aaea6617646b7915bfe17d852ae784e7502c26c53e2355c26ee69de5ad51d31b10a1152c7d6f6ca95105e7597546032f19e8717ec5853f8509321aae3fc7984c4e4309cd49bb94cbf5141551a7c0b826a41551ec9870a7f0247ad02e0fa6f84ab11c1747b14ab01aae44131386a3c0155217273937709d5c284b4d91e6111e0a6cb0147715ed9a434a7234ee177b5d02de65852633f956cf77a242f9a5e5aea74061a138a123d69e61a13e52c74ff24afca9360b9e78a7d298b526a9bb8dd237570070bb047821b42d980e4ff0bd67631d5610e58a59df9044a31548d0ba6229d9b884a8faa4f7cc395f92f9a75c7))
(br 141
(pk 8 31 0x263e8aceab9c45529a23ef2d59966098f85d8a5305f2c5c8bf9277bb42c5f89d51d8186e6439b0bb689377a0ed66ff60d73b1c8bc17b2939bad5729bff3e7a030204b855277e41bbb2902aa264bed74125f9ecfd78b3992fc45ebda3ea95acbfc20360d54ea42806bde4535b8478a1dd79a4851f4565a9a45effaaeaa030dfaf9971138c3e4178ee1429ad74ed3aaa4c45e5fcb026a6bf09d1f2dc85557ba8aaf4cda8c22745535936bde915c6b1044ddcbdf782a142ee96ba65f1ddba0a1c2c4ff08f2f)
(br 151
(pk 4 8 0xf31f52ff79a55ec282f32a9cddd25d6d1)
(br 161
(pk 5 19 0x5fb7d0ed94cacd8434ec44819348a37d6913b73088e4f81ce43dad464fc2d5731)
(br 145
(pk 8 20 0x4cc704aecb3c31e097060444a2ec71dd56305d96851558f8e14351f095c406261fe731e767e13138c24289dd44de3d8a691f3aa995731215c66462129fe1a0e9d5ebc805f9798457e1ffaacd7e79911a7321b96a704e68836a8187d4bc18ff31c77032a9fd5c13bccd27d577646ea7de3c94ea89fef12ba92d5747f122ba3d833cca2d952525f9b66959f93c84f576394361a4284a629aabb147ee29918bd3a84ef2ff8994d68c32d452d713aa684e9bbc94c6c47)
(pk 9 31 0x11e1b4ec39ebe5663c8df799f0e43bd0db3c5d3ab4cbd8d710bf7a5617d66023396140c44b5874c87fe669b07dee3571e82721fbc850a40b36b3914938a21eaf8411b3d76c0b439a67a1b1480b3efaacd2284ac571532cd8525855394c2708f3e592de6059d4f47e5f8ef1e7786a1c276168f29572ce3cfe991175b15c53a7a96877611f970f0b0e2b36172cb345e4f4cf92657679aba3e04f55a0115702ecbf019e6bd87d233ce7a5f5ec75149df5291d06d98ca62b5723f851ae8105fe7eae25fb7729ae8eb9f54128fa6985245f323cd3242acfbd9e6c0231c3b292fe10091f978a77f58057b29b093b5532c532a743456992990aaaeaeb2fdff2f66d57718933cca0475233b2d675d6aa5fa6b7a6532daaae05bfe36eb11817b2cb1479fe4bf62a64ec20f0b8c787eb4982d40c4c47de99024882f47c7554c39e60fbdd529d89ca655f96a3dd6963cf2e794c6897e0375aaa3dd823945ff7969fca2eb4b29cfa17344b1767c4706ecc93b75e676eb42ca675012d4b4dc731)))))))
(br 174
(br 155
(pk 8 25 0x7780f3637d2c2faae7ea925f1f42e5157e3b87fc535f981562d99ac7399134cf3cf14415114d131dcbf4d66d816996cc386d9e3b8fc0b0d3d712fc37e65c8448fd9b14bf8255d059e9f3fde65fbb26eb93433840912de81f844a4331669ae17aa916a4ac9c2955c9a7e4d76539364e3a1c8f62f3c5faaee63649d554d676cf4d171f51bc5a581645cdc6117cb955d7b05f046e68a5eebb898fa770356a43615b3071c0d170553707852c75ce6da4b6585288166ca7017bce9a0f01aae211192618275c9b1dd322b3bf3460ef2c8b1df5d94885b41b666bf926bc744d1adad214936ae55ce40f3f0fc0739a6ca50e221a6921a58c8128e442c766b6a1e8a0d2b09b99678e4d7a4b033b3c864284ff2fcecd81)
(br 159
(br 140
(pk 9 28 0xc29e6891be68d5228dc1b4ba1536e6114b43a7c5c55f34b43872ff6a2d0bb0a6450985022972393f9b031b649256afcc4c28ff1a8dd83582f8a82626bf99ae4c65f5a0a135f25215035d5d87fd48e44f1ce61721a060d54bf9247365de772f9e7ee36bfeb01579b0a20cdf01a088f5945ee8b6da72a4419fc15dbb14eae2c745b259709d2b827b4830fed447fe4326b9d3298ae7998b4c9d0bdec92d21fe798e918b469b44c458579b0a74472c22c28195dcc429181ae494ef33101aadb65be77102aea01b1d3f5ec29e5c91145757263a4677e40bd49b71c22bf2b93b4c9b022d6a5971742e3f2ad1f4b4fbac5f818a92604f2ec035106b12a4a95f80f680abf8082e07851975ff999826ae5d63f725551ccbf1a725a387e97cbe39b8ed224896dc2f99c69c89399d83c7244ed3f9b6e28b43985a75117e06759d7e65590d7b15de2769b973368a5162ba971ff5)
(pk 9 23 0x6da729fe75484ddffea0d2d08c92adea1e079725526e06d115624e73e1d339c0487ff89443ed34c7e99360784b8e27c9998967a95324ea1a519f926a874fdc3d39cdf4f895ff1bd701e36ca51f55c9c7d57762869d5d8710f37ce6dbd1924e4a2d97fd0ef347c046676c74cb6b117b09485629feb251f4e576d24a9ce4371112edfaafb4570d3ac11e76c87d364d03d7ea9922ae38ee7f4d63ebdc6d0e768f88a2665ae3bf6388cec84059e519eb546ca2cb8883c7321329133bf7b9bf123e947c552026193b47a8b96ad928b2ec71354879be117f47ce67acf8e639936b88c429f2d3fe79c7681ea36781fae2fc89ccdf3f976582e736dc4dee3eb6a498a1e894f9451f53aa58c587e030cc84171317fea8ae53cf915d9f2417030530f2d321b3371396d74049ff5198b92a3a7e8963a68a0f9935b1d623cc8c6693b4098a65b1426f5cf63a436ba9a4b332d172f9dffd421ce9c0fa943804525fa64cfda2a43fcca2cb8e5f0fd72499a0946c45f7266b5592414ad63adaa7aa7aaae580d64a6da090a69a6b159ed746c5cbe708ea90cb423c75ff3b8236e912b885df9))
(br 165
(br 140
(pk 9 24 0xf39906c2a73aabb81f8a688c72ea38f3cb35d87cca38d26b8f82e708192dcc62c7dffadb4177173c0f49d32126fb5acb35d7e893175969cca936f4ef2a5276d4277f845a419e45ff2f872dbd4aaca9f301bbce3ea6b2dc51f0ed1586e5ccf61106da4ba3bade75dc7f77b1d04a7cb294d6993b0245cb4bedccc5d65b8ae3e53b8817f92fca7cbb290d04819de6d1b72fcd85449de1279d4873c4a98b2fc8fbacf3612df2e8b9ac0abf8781168c5734b3fcb534469f0495cbdd97613b0bb5cbf37046bf594e5ba741236234fcb397d4e0bc6d3e99f723efe05fb900ca7965a9d73107add9d7e63bfaa3980d329f3fd4e02a3bdc4fc7fbca761892d79ed1d7471a07958fe0d3602761706ef76baa99487c5fa804feaa969f05e4f80b997ef31fdd78e0bfef7b82517a668e36b0edf0a3c812fea42a70bccbff203cb8136a1a9d1cc0651d7e997920e39dbadee3fd492c17cd66d49c969af09b33)
(br 176
(pk 8 24 0xc2fdf82a1ecf26e07819aca9d1d0fdff330cc0c02fe617335f2928ec2fa9deb3548257f4d662738b0040fcf7b89466dbc40f33c5fa4e4bd7614c8ffea7312b1e8c538efdeb172cab1268bddd645d192dcc3666a4a06c3c06aacbbd4a99662331db288e6cc5487b6a6b8b116ff94877f17c63e613af5cc261d7a34480e703c0d540f3f3981fea39e7a7532db2edb4cd7c563aab2edcd654ad614d2501b5d11b928c2811cfd5479e1a4a1eba4094b6a6b0b6a4aabc2118639e835475564235cbeea5b4692e7ddb094285aeaf6c76cc0bc0bdb4a4a2334daeaf6ab31d1578ab7108179c97dae9550817944252dcff0781623fe6129e67e05b3c12f5c88d562af1d3ae7928179b77e5510cd1453e034d66928aebbdd636e3e11db954d9299e19ed2690f12a5e635da8e8853202e8c2f714dabf9)
(br 164
(pk 7 24 0x1dee6373c66feca477eeccbe7fa9c77e0611d471f06c362c5c4177e7e0591f554e8689477c7c7f01a9615040b0f09ac1f1f51e73f59359b47d86b094efd7b4ed928feeb1988c251f9db295928ee05a6b5195d22eed8ff9983c6c851f5559eb32d3ce720fcb5da247d43b5d0de21d8954611c1edb)
(pk 9 28 0x23e7a8bb784063ea905fe4c54298b9e07afd3a2b2a46e967bd7c9b3d5d4bb67d3c90e258b01e251a0940b619b984735480c773766011b333098a7fc4c532e39083f2db59a2f5c8b6782f069b1862ca3f7876140bc3d662fb21c6811ddc54e9aea4c2ef6153aca42854e02e665d85eeb315d54bbd4fe641799df6634970afc0684879fe1b5f82534e03054238083eefeb3097f3e3be080998b90e1ff9bd6a81b46331065b8acb4ab1f4a4ac9c056610afb1c9568962a1c763314a9c352c0abf82ebaecc66394c9dfc10ff2ce6b3ea09d8fc6605e7997399de7336a73b31798b19768e82d3586d18efcbed8ef9750842959a080f097d96b178c7c00fc8773aa8f84e6c9c15c665acf00e0852b3194c16162cb05272f3558f8ac37d402fccdc213d4d7eb93b55a8c23bcc6e9109dd845b0a7c82c559dfa9291f2ba17e5db14f95f666795f73710a7e67a09b0ddd328f8b145663a7d2d550d6ded))))
(br 176
(pk 8 27 0x153d7461e31f326b5f8db2125d39458e9e67e10e1709a26f8460675fa8cc63ac407b4339936bf8466ce617b1fea79785ae9d4e712acc97c9612eb3ced30c5a8a61733cfa92dfc0d6d45bd70e3a6f8d751373e1560f10b1dc217cd11fb64152dd32da36b3214df318700acb25850af646e928858e8fc31f35ee64f3a0c237300e71196ed02402e69af1c22a24b5475fc69bacd873963f078e752db853ca5818ff5069901d3e100dbe5b868c92eaeaa6dcf)
(pk 9 24 0x9976c566332928fd46fe77e59bfc2e5588c5fb6954fdd84a08ba39976c48ba7033b32929b6c281623112ad4ea3095cc2e852cfac097ac44a0e8c0c12f136474dc42e1b7fcb822aec4098530a34819983e43717597b96a70b91f873adfe1123798dafea9cf11781155cc0662a93fd165fbadd8c9b48f9c97e0d8b0f18810f9330dda3f4382f161187806b4213607a9fd48b6d4d0ceafc4598d6d0ba36a30d0f4580cf77f53661d4e31d73aa080fd91cb6f12741ec51fe0fe2daca56674c094680d3aa320a2c8dae79f33cfac1b667a9c842f33f084d93e1a662f2c75bce1fa59142cd119aae0582e76f8536d4765c0ed00b172ab1092ccde4ea8246510f7738d7324b3980deee02332fd323f3b3625b99b4b951c0689f50cc3f2af1d52eb1d4aef2c8c33925018995f9b0080bc73abddc792bd6f63ac5c8fe078e62a521294473967536f5207bda5cbd46d22a9484a214bbb71f07fbcf2ceaca47e5fb8abb8ff9ad325a99806ec99622e1cc732e7d4bf01bac2f4e44bac96f76d28b154f98ce1)))))
(br 164
(pk 6 15 0x9f185c022de3963f0191754267a462aebc1b0f57cd4bdd6116268802bbf9bb3713d0184b04db)
(br 178
(br 161
(br 107
(pk 7 17 0xcbb5ea3a9fb594cb57594dbe01cf24fa9e8ccb3192ccd82735d44138cffcb53fbd432360cf9199e6f6a48731030fe2728a475c9435b26bfce969ad37a33dc3ff72f760e2d953eb5bcd372880f97c5aee5eedb)
(pk 9 23 0x8fa8adb9d4b4738ba35480766438080cca7543edc65fcb96dac63d647cc4eadf14c5b599ec310325f89064866c6ff9866874ca5ef36ca2fdccb852a40ca37592b28d81639d12432a61c9f0d8ae43a88a3d7d927ca951be78747c327ab3f28ddec8b990880b8fccd728e6588c53e7a3331d9979b3fdc8aa6b34a64edc6c2ba9340410bbb328b656a653571dcc9eecf0c9f8b5f9f191f599b3c8e51385265e627ffc948b93226f344f93c813110f6a5ecf6ec7cb4994bfdcf7d712d4403e65a653b4277bd98ea3ae0dae69492d9ffd92252f679ebae68e144cb75e61390dc65b1f599efaec2a2b8d0b7f25aa6678b5fa9462dba8ae688e4f9f5dee7b9135422bbe63ce178c37e1f1d36ad3ad8bda71aec48f8cbd55dd3ec504e4c62f47f6868c7f64193e9166e44ef30cc923e1faf7e406979ae933b36c8f89bcd24a8ae1ac18123e993d621304ac4a69acea111ac19f48b26b19654b48f24f5d75b802d72d7f75a7cd23335d896b19067cd986608d1bade636e4a693079754ebb3c6da3f2f4b12f81fb99404ca11f27aeba24b58d02faeec8992094fa449cace7cb70aff))
(br 159
(pk 8 24 0x92da21f683c9b27d404626654f1a475b81e45baf31b2d27cbde2c96d264f98a2d445addc139f88827691267e6a6446366d01989278a3f0e6e5b5d84333d979ffc3f1321c1e5a55cb3bf27aaa45bf9b652c7e5ad19880b74ec6f28bf3126489afd679e0cab47c3f0f25e8b6a1d91b248e5e4cc5bbccb447683392f322f5fffee0c63e2ea47399d4bf652e31296e65d9e5a0f02b3ed72fd5271a8b75eb16353736bade47af9912d13b67e5018fcd20df1bd658cc9fd727d68066d01aa62413827898f9b484e3a74b5185d95ae1f85)
(br 165
(pk 9 31 0x14e49c3e925c6b43351e28ffafff11fc597893e0cff88bc1f12d49ca49252af745bea6b96ee43439c28bf6315d23e1ac9c2d922504b857a96c03c2406eb3bf48e0de4b062ef336cdce34fbbf297d81f9585f223e0f3178ca3b4bf6bbac5f894c4b46dc94f1656e8c85af163eb5199c65bf93ce0c8fad1956fea3f849978bacf2c48fee82d9270780dfc2dc7d9df9fe3fe52f575b75831996b0afbf65d37da5fba8e3e6eb24e196d1b2acda66dd36ad0d617dc61477883da9d8fa475f7ed72fd2284add0a4b617653109ecc6ee0dff9aab9d8cd6a531b07a74377b373ae9b805cccaa279cca1c8f8cea49d7f4f8c7dc6bf1f5932b4f77fdd607d48d9b9029a1157f242918b8cefca9ba452ff88327fcebb337352cf0c80c919852558ffbac3c662df8c5b6ca1e3e1a9148b0cf1da24841927731f0b8795614a7532336ba7c34922579c285b868d8c833c68b6549759acca6502097580dee5fb72491fc0807d43c0fdd3d61c8fb11880999b4ff7b8072a741a6c640f2ad245be560dba7f718d97f167abcf5c022150e2e9d3bf69de347981e30a855777c92769c7a8bb15ba210a5857b9fdb597d705d52dd5f81eddeb24b119d9cb)
(pk 7 24 0x6c807b8e6bb33e7c28fcff09c9aced8eb94b509eae3ca032fde6460113b3c1e7f99ef5c2cb3f966d26c397aadcf5128caf37aaccc658d0ea62c1b8fc9563b63f6d3bc69e66b2fdee65e260f3c1ac1eb9a4ff34d75a315a869a6634dcea7f2fdae6de359998e394272d7ba48ce5e7955d4dff))))
(pk 7 19 0x2580705c60bcd149c194c9787b881e27309b4d1a27787a2a497f1dcf4fbf9ba0931af6b5e51c6cf5379f1ec57045fc6ec4caeea95ce1751c1bad61288bd521739bae45b2ccddefd0d7244bef6201cb9c704efe21073d775984b25d251749cf22911d435f1983049ea0b168eb2e13026f8f3d4c7c9ae27a3f930f8b))))))))
(br 156
(br 154
(pk 9 25 0xff214b751b65570a5f398a3d8b0dfd3f8b73cda6af03c6b640d08ed70bef62c3fc51fe6cafb31a48c3fab8460f245b8aaf56a730dfd16c867f599bc34dda8c23b15570a49843bfd9fa87af30d1322c344fdf5caf3f4d69d31a3e45fa88cac4913d7099a69d2b399a23783c461a074d63663415a7ef1499d82bd9690d8af5326915b74777164e05bfeab88c0ef522c9ba9463d4d6620fb35bfd4708dcdee07cfc97a9afba3d36997113c2490508fd6e216cbfe262302d93cd338c21e213ab891f725471fec431879fa3ba918d459d464647dfaf40d289fe7a16d475aa90df0f62ffaccc6ce7ef1109bc6c947fa168d0a97eef34b50e11ddc5ff418b1b2c68555cb301705baa308ebdbfe31b38de2d968f6493f23ffa6c0459ea97e09399beeb05e6c22bb391bb10b0467751fafdd51067f1bc27fc6dfa8ba31848eaee33e0d3b2b11f76f9d668b5ec0b71159d5b292b7168d34ffecb3f33febc82fd2d3386cc4777aaf99e3)
(br 158
(br 118
(pk 8 20 0x16b188b97a19cbcef0365caadbfb145b745a2a7abd52931b039937f6d8b3089bf6cbc11102adf0beb851827abfa3edacb8880d2f37e9c96062c4c2562af67a0291cdb2f1088ccefd1a28b2ef6fcdd6156cbe107cb722f5cfd811cbcc6d2f3d117586e4145406d7f70e52f628fdb41f111b3d37daedd45827e5b74b7ce978b7690c3535246dfceff7017587d8c463821d137510e60bfb7eaef28994c153c58b606e5748b0d6b8a2441b9afee28f787d9c9409ee1d9f)
(br 106
(br 60
(pk 8 28 0xd1b6dd971ca7c4cb74550b4387faae8af12d41bdedb96ef9d24ab2555cef8aa8a4542d15c73041bb9790138a2327c6fedd15c7e0d8d73451128ba56b508b7af26fedfa454ac5bc928e2922b571b317ceb85b47023f403b58a3a65b8d571798a3bcb0d21a4704524782354b55e68efd2ce4d75a2e9ca978adebc62dc43545fb4b5db7ced42210a55e922b7e83a3f6992ddae86dcac94deab84a3606a8fa8e9a49472f32ee4b2d1d37780cd797765094ce1a92af4bc6cd722bb9e0d1c94ef23845377117ed4e1b477eb099cff49283acbb97f88ac74d64a3955de4791ae57714e6a279dfa02e2ab15330e996c39045416790ddf99cb45657279d57790d0fb)
(pk 8 23 0x22b8e648f4e1cb09dcf62d24a457e9293fcbe6eeabbf4618b964d2d877fb52cffd1c7f9a55cee05e6dc555dfa6bad7a8fcc94bce53d5e8775722d6ee9787728ec517e63afb4b70c588a3087b06471d37ac58d1af165621b3f11b76e41a0fb129bcba54e454e4a3c57159e6450747a7357eb89a584a77e7735ffe4f9b497ea5e368d6c83acf48a930e2b06827876b3d7b20ad55dfa32c1963d2be2611cc6f1768e9f64e8a8b4acf7928af1dc2567ab924e225a0bc0be0b657bf53f929db7f58bf70b5ae6f1c86974be7218098a7383a1488609edcddd2dfa2b91de479dbcfb0de22ba9165dcdaaba4bc898da4952c43e2915f38acf9cce2b4b7121a45334e96817835e21283a4d2f33a48dffc35ea3951))
(br 90
(br 139
(pk 9 30 0x15e3d5aab2446ab93bb4efd95ba3bb88fe3dcada92cbbdd9eab9272d34c7a633e4f85e3f32fedde3f848093aaa699fe1c2e8ab1ac94988f7d41a45fb4f9c69417c19a0aebe9c7f43a7c74d3a5d2f71decc2b0ade85f31f91358a49a49afe71f2aeea54a80b2efda9c02a5794acfaae7b62913e2fee175443fb1f524bca9db5eab555c2fa7dfb4ac1c24f8eeda3f3dbaaef51dee55c520bcd92442578a234d1456b28375ed576eaa8de36da653eda8e2d3f8ffb49d2be21bfc9ed8b7511fd4fc67ce22eb7417bca1c12b5f729d54832c96cce3fb05de2715a8abfe6996e5588301ce12bdb59aae36f2772d6159f566da2fdc5fe31d53c894418245f17e929f8248ed423b822f106e9f6e8f7dc20ff621599c58c39ed82558d0e7c564a039d574fa746d5524fe20c56f5389fc6a0f793)
(pk 9 25 0x23e5687eb94678d4ac993adf0ad8895ca4443ab92f0acc2ffd5c54a7acd31455675448f3a11c3b4cff77e98426b5bd5a7b7e46587714ab3c1f1d2fd448db0969a583582f796537b0965fe513f51db0530e53b0bf4c65a2227c53e617f79ef492f6431a8fd3aaaf5598adfa925ada39e10eff3f8985fde54a23fb274ab96e0de255b1658872ac97b5572eaacd3dcfd8d26c55576525bc931d5161665292da6d96dbbf8ef87267106a4e113bc57bda2fea8e2abe1fd0fded2e86cda38c5c2abbf4f9f69bba5474bbc17bd88cf9e52554149e56b268d05e95599a57e2268e11ff0b4f8be7e90cda35f3835b485679a557e24574abf6a869cef91fd885be2aae63269cb492146496bddc57ef2631693118aac70a54c3fa229f6d1eebf7e96b6b0898d06a4ad7957b7b043bf73022bdbcb2d123b6dd3db7a71315f845fc615ac629cf5c4acc66dabadca74bca4db6627de86af68959e792ce9811edb08ffe7538e9bf4b74b4917e56312609b111511ef92cc0bdc36bc7ae53fa1c9a34f52b7e968d54e92f32f))
(pk 8 23 0x412d03534ce978d8e90e2f114f3b68eb49a5e2dcf7eabc5b2d3425288d86e6f1c7be1d2289146d99a204d9536d61bae97bad1205f4742cd1dd35cace2965f8de068254ae9945706fdef6e7482b46dff16ee906164ec39e5ff4386a6a2a5afd49578d81257ae1d22fe95d443a6bb2bbc255ad15d662b026453bc6f68b73b722a28f78cc772d34585ea82eb51c30baf8b18ac6dead74bcf4123cc1872b92085e1bbfe721594731a68f2179105666e6f575ebbfeef0d9f))))
(br 161
(pk 6 26 0x6ea2dda6ea96e9ddc7eaafd6d2d1ff2c9f0ae4589aac636a7ec1c69bb34c5e5d214bddff075e5ea39)
(br 118
(pk 9 34 0xeff92bdb6e9ba68e85bcbaeef9db544e4beda7d92284b97392908a376c52d775ab2e5b9e751ff469c9797d73b0fea246db949298bd7d8c67e8d175cbfed8ab166d1bf38c6ef3e8ec527eadc1f584f68ab6b75447b6b4d18c989f1ed452d10bf658966e1452384a35f382a63399a882da5b8d059c95fa7eedf70681b9455dc6db777f1f1dfb2eb5be707a7d98bcba4c6dbc908c22e4be702e09c754b469166c77b33ddf3845319ba9ffd07da3f0d632e3b24cb26ed5510a4962c92c61c6fde103917349a1f2ce35a97b693712d453ee2d0477114f6456cc07b8d44c5b95980bda2155b592fdd1a14ce71375296e174975a5837114e49ba5814fcfb5717a2af325a4b1f925917ee1d1f3916b9e6e91cf64b129b67d937fd22f54286b29cae8973739258bb2e3197736dac5b5982b9b76ef747c3d8743b318d78e71b4d47c1631a5e2db179375d214bca4d4834a95db38c6de4f545150d6355cc5e757e807ee3547d669ace3b3dbfdff82a8a4c5e5b9d58c72289ee5a48dbcbfe2143)
(br 84
(pk 0 0 0x0)
(br 190
(pk 3 5 0x7fadaaf755c360b)
(br 106
(pk 9 33 0x14a88ad3e8a8fa289888bb62808d81a2e7518c3ec1078688f787ec404c5e0fb9ec50fa62b1c1079e9e6f60225ca13313b629572cd60687a7ff41341308753e2d7a97f18b797c8aeea4bddf84c09152b7baae15cd42f885afc976cb6a3b8e58f8d42dcfde23baa90cba4299b8b6f71a8ddd7390af71a81cb705fab8b71280714ef13e214788d004ffe315d21b72877b81c5b87ecb18635bb8c86c54d55d545a293179b74deed8343cc4ea0baed8696e7d1858c4ca585f1820c45265a53b9b8675762bdc2504a4c6a915494230115d074938fc4c431a1f5d9d46a9aefd1f9606cb08a54edda3a20e11355cea63a2e1f74fa3edfaabb97db2c5439890c72a518c3e59f7f0b09ad7ff88aeb720ea378989c67a614bd0be2ca6dc3d5703fdf98bcf78a8a2e32ba28ffea995c6a4a38e6e5bbf5b2177b868740eb8f271f7ec62dbfe1a390b9d31470d4df887d9376e4abb11d316fb73734a978fd9f46d4eab85d52024be3941287d8e6e705bedf8c7c552d963b1286a5ec9dfa0138869eb2716d157fcb726978d9db2f1cd6039df9a937f26f)
(pk 8 27 0xe5f28a6b039d8fa252ae4e7186b188d3e3c6b40e97a1d946c5676abb3cfdcd6c628fb9b717144290acb73cab11acf70fbe223529561e8ae9ace27d2928b5546c5ae3e27671e294f57631d5954e7626fc44a9aefc04d6f115a8a6b0a41d4d3bfb8bed64b1d45cb626e5ed54576bcbe4a57988c86dbb88d9b7896516d7b3a9c605eeb57a13797c6c940f38f084acf038d9d9e90a97bcfe8a7cae3ea16f14b55c12fe9d4ecccf718c4d71b59bcec37f8dfb03a1dc66b6512b7417b2521b7234aa1b9607dd989688afc5de0f8c5deca9783f558a1a1365c9c2e393be31c78da224f0e137525febd68e04a1ee304bc446430df2f3df6429528ac731f))))))))
(br 102
(br 134
(br 145
(pk 9 30 0x849974bf67a28894a636268d9d5ec5b88a5ec8c0b629fcab2d796a17fc6a103c330f749bf3b28d92ac3a7ba8f8525b8f7663dc328fff0e4b66b58d0ae7fc9e9a042343cfeaba5b69db2be7efc709a7a215ee480e7ac707add8a55968ee34b3ca3dc3790dc758d2e95aa55de0583763be77a95692967ac8bfa00726cc25639ea68453bb95637c780725a4c79fee3779fd54ab2d03acf2896e55bd0fff46b76fb0f394d8a2495596e9a3bbd26f5a9403c91ab30c692ab24ad4d5aa54a4a8f8371a69a52c94a93c07b31b6b308a0dc2ba3c77c71eb773c9a31cb63bbd4a635e7bc894780f0d0c8f30fc997d24ec8f36688f6110bbd4f84d243c03ef00f940fef9a492aed61bbc9fca65234e61a5a9db61608bd7f7191e1b07fd06fca9f3bf8cf45750b111bc7a3)
(br 135
(pk 8 17 0x4bc715bf5242f81cff8e5ad758ea5ec5119dbf477158d15628a0e861bfd7fc56658f32c49bb2841aff3447d2ff34d25bb2d34512dd2625b1c0a8c6aaaeb3b1fcdcf8fe10b6f58cbe446c37f8c2a1b99645d6066d31c4e2427c7b152845a6cd49a8902a4d545093512a975a5edd131708892cbf1275818445cd742a1a88cd070df8fcaf4263d76ca486aa1a6f63dc6964bf1c76d2ca75f99fe9c7f13ef)
(br 105
(pk 8 24 0xf386ff77b288f81a70546a6fb647b622a5020b9b6d1ab6c36a65671a885781f2862edc7e24caaf1367b99944d4eaa9a43778d01b2dea6996e63528162dbfeeb4a934d44ba823629da6e506c0bd7cbac6a2e524a2afa28cff27716baf4b4d1446d47e46acf553abbdfc2bfd0d9cc02ff8e57ad0979409e4defd495533f0dd635449fce6511dd8e771e3f91bbace70b0a12bc157b6222b75810d80a5f1fe6a2d1a889ff8e83499578cf3121101ca32a744f8f90cae477055f389a3728a251e09e737bbe7f21b8046aa9fe2e05db9c1502ca67c4aa9a43474d3bd)
(br 100
(pk 9 25 0x21b80445ebe70741c4c0cc7b305e0581b547b25660592c9d78d51219e3512ef0dd1507dccfe03ffc9be437c679ca1b8f1c636c9c5b3a955139403cd7a3da7f255a5328d01e4bbd1e86124377a2300e3668ee2df1d12ef02c5b24937fda85e5965e3b114a816f526c95a8075e65fd8b7f9c03356ebcc038584624fde381af58efe7926bde3294f207de2bc0c9834f65ea20cf7abd762300bf8ed68f4ee351206f1e2dbbc47cb26e31ee511eed2f449d5955771bbd6636d205bfe16b4d0efb3f4fd1a86835451226f47b8a37326cd15c260b1fd0de53ec51f5633c92cd82fa457923f6a9a4ccbea01978db4ec480136958f8ebe41b1226978036b36e4835be449a807d5e92f1e8147ace943b7a8f7abf91f130d5a7952bd52476ca67347f795e89692b)
(pk 8 31 0x146f4da7a6d318da5acd474ea6a3e063bbeca38aabcde7ee483700d44367a033b491a31c0d2c966cb512d7403fb4d0bc1baf4840958f3344d4a3d83ea284e9d1e1a6e93b4651528f6a38c39634c321d384e24de1b3190d86f351c7b3a869572b3b2e48f220ac090c26430736d2c7d551ed470daf2cf1c173b171f4c626699d4d2dab9d6ac7619feaad101a5b3cdf0d47afb009162a25e8f28f020dd22aa5551f172511cdbb3a3d947dc9e40c034e1bf1c79eeb6c9634f52b1a5d4f31217e500649690c0e36c305e0fcad544cc676074942cf47a37ffcb46fc8eefd978f2924df3869e66e3d361bd0c7fdeb6a49d95bf4d3c67f)))))
(br 158
(br 145
(br 106
(pk 8 26 0xf74b4def0300c682f2b90a4458ef9c860e769998ef47309b6cb25a9bf4b53426f47e457ceb82e0bb8ee7163df6cc886d777e529ceea3aae9a17759fe4585d96e4b858a525551fe7388a5512939cfc9cf945b36c96d71fb5428a9a28f94f95d66da739f3b2a73895ae49b9ae516431bc7705e726bb14ab1dcb7c9d6ca7f7a45874dae48855e534d3554b437b6e2cc8a739639564304ad721721786818fdeb888e6fe9901a9c392dbf17b474fdcdd57b258f)
(pk 9 28 0x474489885eec77ea4a5bd40344e123f15478de7a854327e70238189bd555b90e8dd494d43da3fc07de4b6d3fca6034d1bdbbfb066a28f778e53e1b9de7adba95ca66d9add00c9cc84dfd5563cdb856b7b852fd63a6bf66324cb29898df16199376e91f16c71ca6a189866c637eb84d7b27294e47aacd34933872238c61dd0f5c2d6d47aacd34b115980f1c6eb1ec811c0c9ca84d32b3339fe1749614d55d2c66c52990dde3981bddfba51688623873afd623d8bea4c9f8848f7f0fc8a3e9267528c5e8ff71fb4ca2f52e3897fb3335d851aea9ea6d45b9a554a2367a699c2f15017fd99d8a698fdaf85328fbfc37b5fac4d6126a63fdb5e8ff2aa588c7a6bbf29124d11db97796b1e3fdde1d5281df7031a12ace396bb19df83a0dd3ed76d15db2eb6e8de8f47db59e55f9))
(br 140
(pk 9 26 0x59802af06c5736b36e4253b9eb6b28e69c94da77330ef39c2965149b3b9df8851567abc46c54d0dfe8fca31bdacab36906a98363ddf8e55855ebbbf1379ad60d8b4d037cf1f94d8ac211caaf1dc29962d68b1a05b2a2bbadea8ab191ecf4d6b8518f9ceeb51b294d5e3ba18c7f9c7f639a4680305a685255a7d64a1affbe7bb602d4c3f8ff1d0c511b8f5ac1ac6db00bd744bf6995ac7e07db52c7e0302cd94d34668ff731d1e5b22c652abf385291405b9134d6d0fd0c1dd6a88b746f31df8d08d1f48a128990c67155ac3bf0dc0286f9def1e6521ac6052a2f75adff45535d628d1fa934297bd7bd06cb4a27f6516c7e558369142292ba2a8bf9e8cc5e96f30131ad68f59f93e7099dc66018d448778f8b6052c736d2f2430e9b5c7f8b7ba373dd16e6174cc14d782992544887eadbbcbd3d5af6bdd)
(br 155
(pk 8 29 0x636f362ad52f6c95816a555318574e45b9b17d5ba926301ad48b6933984e46a05804ba67c57db2e922d6b33fb897171e1cb6ca701f93c99c05a2479bc671e657ea8b6ebcc48670dbdb1486da8b5322d3289512d404995ec0474cba5ef168f1bde5e9f398d3405cb218ac2652811ab3297748b2200b156b28cb3d7b74e97834f566c52e937d3e5395a2a9ac2fd8d512ab9a7d496ddc97e7aec7)
(br 105
(pk 8 25 0x11e89d728fac44955179b69af5e3506bae8957bcd3a922e51d394e35b58e6da66f6a8ba1bc529a58358437eb8ba24e666d8e41b1aef47d448fa30da25178efe3d6d6563bd4512c77ba6456ce1599c6c09ae7b9e0a439c5bbc7f2cfd4af68562e3f9ed5199b4c9dfd32dbd187b5e36c56792fb68bbee22dcd8c7f679a9aeaa8979a3eb34a9a69a0bc5d1ae38f7ac47e13d75a555e013329bdd8f2c7a6b9ebfaae8b4ca88a25795a8deece4ceb2bc6cdb9ddb46f79ad6f6c7311018b4498ca335d74b49338ba8ff9)
(pk 9 33 0x2587702ab840d96b323c14d56c67b9929731bded8e78e531b2ca7aa598d29ad58a529dc6e59eb46858ba6c592a3792d94f785d444585d865eeeb835ef5e6d15e6fa355cd331c540a40a167f9af4e561586a2a06f547eda9a8f9fef497e63d398094fbbd6351eb17121efaec52da34d779ef85e60e84744a9d6b7b6636d87730868736d1baf169a2b47d46f3198d66401d751b1d2c2928a6b64ef147de669429f6b505497c19cb2d4ca2db404ba7a6f3d76e0de36bc3bdce8c23b6c77eb874560a58f1f3d402352856af353bbdbac747e25fc9930a8dbaf748af6c7731c585e2885ab3c728bdb7bbac0bd76105e3ba4bd445d599479aef737694ac1bdfcf5eb153d624379a9af5e720dd1bdb7ba25e65aaf0ef17e4730bbad5e9a8aa8c059c7a809edc7cf52a891fa9d1e3791f4b16a30dfb9126b9e3d1f8f7683f1af74c82f55cc6671e9feabcf0a9d5e39958cfd64c9a8f73de5a203)))))
(br 140
(pk 0 0 0x0)
(br 118
(br 186
(pk 8 25 0x3f58e2a46b172cc7f6c15cd71be9b172d2f0f198984a2d9bc5aea4a22e25f1fc8e6309c07e3b8ecc5a225993548cdc691cc613b98eafd02c2509d5e079bd6739c2ae3dd82759c923db6491270b6b2903b5cf545c955e08a8822d5494a80e39c94b628c5867f39352c3f0ffd2798e06e63a88b9b62dd23c90371ef4a5b36c66ebfd823f66a0a2a3d9d552e34bcc9dfaf44cc6b33b827cbc9faf133b03e4a088f5154fa82317fa0a26f8f455edb8dfa6613d3736c0bf96601e38518d6af299dbdb9682dcbddeae309dfa636701eb333f25411bd6b1dd2a739455e02c99457b63d83728a454e7173db6d86dfe8dfee3dbfdf5dd)
(pk 8 28 0x211e9a9b6eb0b9b5ccfd94a1e91dd695aa1391e4fbd965f7ff06a96030942707442170f7531c9e07aab1c99557dbe7433f7ca494a93f92f744f058b49626430f78fae9257903817661cf0c570a2a5f9e08279e76eb30f36e49847b5472929a91c27095b90740b7fd6697aa7d454c7999bac663814b1cc735019d4f4a6f543492ad2f10fca8924fa54a5e6603de4ed5486b5bdb2571a6292ad2f3d6331f74518abf59c9f45d785ed8fcc4cf52f1984e7631b772a66d50a1146ed9522e21e2bf59c7d4fb3ce128844392f9cb71ecf9c42a184a278e0dc413d98dedafb8be3))
(br 100
(br 26
(pk 9 23 0x1de218a11986b72768629514e8af510a41ce3b5bdc51c70eeea3331d94755b8cd8eabc6d52098f9466af719f431a8b1c1639bd55ee3fd0ab8e85087887329780c666a0740807adc0e9d71c6abdeae34d16eba4298f94af57b6fda5477e551145ba6351d2a6f05e2614a1d0f4bcc6266aaf07d63e318bdba6621b1c161456eaf4bd35ea26e38fbfc3183c91a149dbf52d2f319ebba37985cdde1d43cfa031ce080eb5614bc6ac73d48adcbf41d0d7bb6c5bd784a192a3c6074cc04ef51d2283b1fbb60d0a3c6c768887ea656ed5c63fd38c98c724ab81226bcef338a807cb751072d0132f785be50e8ccefe34bc4305994fafd099aabd26fb157ca4b0f03cdfc71300b12b8521eef135a0a5d41b2f4a8352fd524517799abc1491fc74bde44cdf48a0ead6f6f8cdd5db02deda4810fb)
(br 164
(pk 7 21 0xa5435db4b1fdccec06479a91eef334d03a341ac5e1e9bce63377a3d2c35b98f847c3a511a7d57885e30e7550cea355ad44c5e1bc6abc8f03ed0d2f42d4777d2a540eb76e71445b91d0d416e3011f65dc43926d89ae3511994dfa8fa7c6a0fb283598bdfadd36eaaccdca9576c06352dd2f7ea3e021e21d7dd3)
(br 202
(pk 8 27 0x28a7788e5197f6ef08cc8f40d3a0e49c23db51e91396508b7af1cdb6377e33cccc6e40e548942d474c8acb51e926b971a7d855f4a30ce74d3528afc5e6f5144ccf783ed1d5a8e94787178880c14abc1c96773f83d450d62b6e4f38de9153ed4f1f155d4680e912a3950b2d26f2406351ccea0e28e137304ca34662dc3404b4729a2baf1bfdb0d34107a69b642f8c6677ad49106af1e71906650a65a89150a4accaef42d4a8f398cd2dc6399773db1a1f638c6a755102cca2fa1607c90532c9def38dde56a704e355e57999d3)
(pk 8 29 0x5b8fad427f6126bbca2f7a8907db7bad66da3d6add28a6a95018d60147c7ca2818519aa7017a83aefa5145051ee601803b901eeaa2831ad5c9a840f138f0fbca0eb95d85bbb46b44bbc3c3e133363a4d5eff44d77f2f376bc094a4a16223f55c29214179cc93c69671d79b6a2b5a746dad1d9a8ecd1578daae660242dde48a1b3e9da2ba4b726df18a3baf509a51ef5aa5e53d36c6c2907d88a942e356e87a24b63e23e9223c6f50b7ca9539947725ecfcef96af38d695e6a779983371c7c08a3bbed81fee144caef8f87a6e89328b8e417a9cdb3b3990a338f1c6f7f4ac0b0cc14a5e4b07dc8de0580b8a974866a515f18570d6039749a8b72e99d14adc83a5bc6f75156a1b120ac2955081764a71fe92856aa2a5e07dd068163))))
(br 166
(br 135
(br 82
(pk 7 22 0x4337839e75ad6a8fa9489db81f60522e3acc270a4029d94214d35fa48a9b571ced2d46b59b613808522b3a61725d214d38ba62b80e31e3852e33b1efe808b62b10c6c5431f275983b08298f98f28403e385354c7fd13112a5c747de84e28f95a28d4af3519b80e35f6ca54bf7)
(br 106
(pk 7 22 0xfd889a26fa9576c6f3d8f4d551dc6d76cd4fe9f12637ef127bcba779f9e4ac3405f58eb2c92b44ec94b4fbbc346f27c16c64b2dfd04587bf8c53b0a6bef0d4b1abdc4e09c35c6631c87d3781)
(pk 9 24 0x1deeab30148a6d96e3bf48a7d2af1c433a61bfdcb9e6e9ac3de3616281c4e0d54537a6e0304e2e610ea5e4b3926a3c7223017663ea7d2fca11ef0fc1b95544c2701c481b545a27e336ccac74b0d47c7d4407429433b3a8349a1d758d852ab9d8a354de639f4062a77c90346d2c1af4b5ee449a89d150a4267af73b0d2d71baa5e8f2b0acab80c55e25de56058dee36795794291fa4f90e3c7dc87ecaaa9796e6f4d67785d897a9686b4a033b1e6478cf74f88a9e58f40e1b2f511542965679145e80b9d2278c5b4fbae481a56058c838e5a914442738c6f6da2af51a02071abcacd376dc2b9ac72f6c297ba5fe897c21f98046bad74c56139be231f4ddfb3f6a26c937eb7e9befd8e66b31d7f1270303537619602618f4a163afd448378dc71fd1f03bd3a9f41a3f78c74b6e4284f1f288e4fd9b9ffbcc201ff72dde8909f1806f4ff4e4492f29be47e754a4efa9d62f8a3fb0d83be66e48897f6e75cdceb7a318e5375f6a7fd23efe44bbcf31fe3aa3ae455c78b7e42e5d2c754749424496bd045a72762b935a8bd4058c9ae94bedd4a701dead69602260fb479d325e6f94944551d9b8b53a560e9a88890ae6e4f7653737e6b0113c9a9)))
(br 145
(br 212
(pk 7 21 0x1874de1b8e3342cfe2299a32e91ca4976d8eb50d68959b7463b6d55122653629eb8c7781d6b656db72aa9bb3c0b3d5d21a2df7496326f228c69a533b03922e5490d8a8b7becf78ae0d0df1f5db8f)
(pk 9 28 0x12465f255d8d358e0b093550d94065423f9bdccfec53b7ba2a033c84e4969b6b253bf05b1c059f8c6f75d32d0a11ce4e3722e7a7f379b962fa30de31c90e8a231838da835a3c6f64e77e5182f2924bdfac511450c938f2c0771c070c606860e816394fa8817d45749fbeb31e5a2ba3d6776cf2073b4d4b7b6f7199ea550b3fbacb4072d4b75b080c0b2e9317bdb592a74074392270e5547aaa174fc066daae860e8de9f8914e17ca79931780e1d793d44895da852b94fe5a289e9da3d667f01e38a4dc88df1eafe8f3793d1dd0c960ea519bfe952d08f69a1c9bec227df85c5d7596fdefd2d63f18cbb918bd94a8a8358c7dcfe8b7e3457478d2484eab9ae4290754ac7194de14a641788bf427495dba33f17df63bf09d1e34f3c634ece3e47cc70752a750b718356a2b98fedbdce39601d8c35effbba27f1cb3926efe8c75710e69c72c07bed15ce347d358a7a4cf71e41d3a9f0d5296529668b1b1d253471f949598a26d76d2c5bb1912291471cc71a87941b03af58d7dacd1f09c5159817c6f226f7495a0de7a558fd0d7d8171e32f8458e923f01f7b27199e801a3763ca9905e8fb141c1be2b1e5db02d322e8d89968fdfaebf34685))
(pk 9 25 0xa31b31bfe8a99805a28915a4a64c261184cc0a172cc394986f642a246a993d9f1d51e9f2d3d3b4c9a289116127e4d52bcfc613d1b3359fe81a04019f890984d45d623de0fb2ad9a3e44a181a4d66fd3b2e96ddff7ec0429218fa6f24ad185de364cb46f47c468cb5d4f18ea26bb33a8d4cd1eaa89c70af0f34290e3e573e55631bdb91faa42b5a27552dd2078dee8f1abf547e42b54952350e90c7296021afdf52a41be6354f9be36c755c2e1aa9f5218d9274f88acde628d5d8fde7aaa445e9e68faa52d570fb2685343923ebdc7634853f65bbccf6a93222a3e220fb070869f53ad6750d7df85c6d1ff50bc49dc65ac0c563e8d5e61a9f7ef3c8f8d1f33cd3fea0d7ad98d14b4eaaec628851899f1f66e63bd6bcef978d4720306a9e94f5cf1b61786888a3fea750723e1a0df56380f721cb1deb521d0c5e7547f1d79a31520659fec571e5f6f6cb31af72a63d2f2881d5481d1fe6c2c51a9bc09f8c35e6bec1f6ba692b33190cf5791bc53a31cee40b55d528f03940b836aabd44c66dacdfa963901638ca8f8a4db7e845448684eaa514e9f4117ec05578943216ecca6a2e9070099b3c347280fb63af3debee11f37f1addd)))
(br 180
(pk 7 23 0x3bd04a4c7f7324fed3202693295a16bd030b87a1ffa37a540f36bd3623fea5a22990a4250bc5984497a0649610f3b1bc290942e37047a1d49ed368785cb4fc11426365a952142e6d820207819faf4128d83f3efb20838532c5acf2b255048b27ae1dc7b2ea89724eaab344d058d885ca5b405d5cea1f9304a01a9c1e0bcf0a492c237f380f365610b3dde5)
(br 90
(pk 7 18 0x173fa8753539bd4a4aef21cb04cd46d73e78daf5fb1105e99aa7251df1c773591f9a1a8391f8212a54ab4d53882251a4363cb1f84f3d1f20fce229f4c8b8bec4a399d303e95b51f921117214296d7ee082ed79ac4c1e47e592d57b9cb9fefc77546e4e9b92b653648f5d4c2733535c0f9ace6953b77d28360fb7255563bfb09d3a0e7e5)
(pk 9 32 0x3fe7a55ee736ccad7111de17580dea3d2d63928d2852058782dbd751843deafe33d372bac067f0ffd6738943d22daf5aa1a9e81f8442aadc9dc1ccd4fe7205fca7e7577e369ae43d5534228681f7dfe8339f65c700581b28fc867214b928dbdb051f0777778e47d56410bd6ae73fd4a953d6bad4ea211d6fb1150ba3f93aacee3b698d73dda17cea213b1f8d0fe4c47f1e08fceafd3de4a372fd7ce7701cf13304ff9ded1310b3cd325702582a4a416d77e64e861b6084521e3884ea49c6abec348c75c51d8db94ae9b140b823b35c23f8083f0d6d81b5d738d49f439ce0164d8ac252535c96c23e07b4fdcc872ec866883e0275108d41c826d340bb1db4ee0aaec217c6c4c7a839f942d67bdc46ab81d45351b1d7ac0594250f378cafd8fdfab8bc466f55c6c0e9a225a0a53e0966e7f5abdcdf0d69c9be52fb223089526e2f08cd2fb070f0fcb4ac26721ca929471cfa81a250eeb4a4a07aa0ba3e2ac163b825fd2dd9ec555cb446b8bc854d03aaa4852525116d1b1cb2c1016862196e3cb)))))))))
(br 90
(br 154
(br 136
(pk 9 26 0x5255db4785a8fc307e4d1f848f8facca6a91ae56362dd7832bf7f07e560a96e2d86bbd57085adc3c20a1532fd544e09b291b948f76556157b2b4985d47f11a375db174ea532fc69af2d312de4826aac594bf0f06acd1e14925d41d3421e648f5fbfeaf55075ac139b1dd4e76189263f72139d968d08f6232aadc86a6932d413c7ea45b96b246cecc6a90d7ba88952d8f9a46d35949d4c657bb07a747e1a5647918c529cad6e3f64e191094d54ec6f28c4048fbf97e1922be53290649692bcd83b64c68884c8c2784dcb157728b2e354a47e9537dff3455e2113110a50f341a1fcd2da306c418a84696e09ffe27549aaa772d6148bfa710622231dc3bd58f1fe928f3fa8d7b1b0a4e63494ddc34c6a94c62562f6851b235385661629a4d5ce1bd022be18d6217dead5322129915d68b60bd25949d5ff6baa4fe7355c8f959df1)
(br 135
(pk 8 27 0x49220fb34a9cb53e8dd3717e87657ed3ea789311a802a27fd4d1f89dabdcea2b07522b6edd5774dd9426831e3bffd1b8d8e7e83f2acd617198c6c88371db926890ed35ac4de302a231ea7d370be68b8d5669c620d948846dae07c3fa2b2bbc7d19fa6a08c7e5154de3904699bb3062c23671e52712d9a42a891ab1d0535feacd1eb4719b11c8f8649815f71a552d5487f1affa3dee7a9f65548fd0e6d6a495faae3531135123cb392b5a689b1dc5ff7bec96616c2e6896f348549e35981c28456760b9b47b295ec4234b3ca651bb51d594989bb13f3667dff08e5f81)
(br 139
(pk 9 28 0x362b1d85c1b862129a8ae3478fd940806485615bf4b4bf64ec22102859be62e3552abdcc648431e65013f1a8d301361320de8c557779da3cb5a50406d57a531b0dd79271e8bec2c70391e4d572d24abcacc3aee1eafc6c4e09fb6928a260724e32479865f8d30ebb8b6697ec3e0b93c27848c369f7ca8d9c31a85c56098d15afcc7b53f8049effbdf746f823413b7a92ff1db61555252555a1b06a09be492d1fbfe8ae8f415fbdd91fb1a83ba0920d5ca28cbfb2fe62ef225a8ee5541349b6c83a7f84e1b9915835320be82cba9c0ed97faf6a703b2e76c85298fdaead4465a0dc3fa1a813fa6c77ff068b6561dfeaa9dde856ca63d1c982d6c8ba578bb2e61b57a82c755c820e0d23fd13b586c1afe9fa0e3f4165c4619763bc21bc7130996d97740d1b066d7f4b71363bf834dec91b8f05a4d5efefd4a888d47e5555c284ff15a1dde2306568e64c293773630d515a9c35a4873192ca65825793eca872ad7a094d25a635068d58834985f1a46ab5e93a263fc7c3a328c31d8ad55262b34a48fddeabf1)
(br 143
(pk 8 30 0x347f8d0afe841bd779a48511aa53589e2b16d6a7d5e4d6d94fb4cd8f56676c208cfeca87fa3eeabd8acfe9d7eadcd10be2a8d2d159bbb146e3f63edd4575783b8fc298fb4c5d3d23e4442c90855f46e2415996c8fabd6e3a8b7342f9a263323a9dffcef11c4a97e9aef2173277975858ed3111a60d36c7611a6bc2388a6b171cdd98e92b5b217cc5442326d1dfa1b5a0cffd6611c0899c7219fd5515c569357)
(br 140
(pk 9 25 0xca6cea2b26b5aa723e2b9d94c769599276bc7334a6b1db0be62fd2d4d2fc691e5a3f57a6b31020fd323515dfb28a3e0fe3f2a9c897f299d4c58705c477750ef3a5faf6ca3f6a11fcd88c5b77b747fc37baaa3d345537840d3fe24571b6a10d015a518fe093269bb811826c691e4613bdcfd532896ec7713b57c908873a38161549563dfa51ee947052a7fdfa825a363f5153512229565d54df77c7c1c9a0fd54eb35be37c3e0897e07429458677ea75ae3c1acd6af5a578be068efe6486b53454e9ae3ec4c316d4effa0a3caf9f6986d53844cb0d895c8d85c1abf57a6b0207f62b7af2fd1eca698b40abf8154bddd86aca5110bf4033217cd123194adc623f8f16deec33bb9e7169065315eeb358d5955534982704668fd9a9d5ed7e688849bae81c826c6f91820cdad26e530da6358469ab97fc0461cd5ace6caaf7b9d5ff06adc996ac34e2a8854eaf7134412268ae346c4595ee357fddd1bd)
(pk 8 32 0x1970c7e437fc239a21425250a47d109d53f34ae446893989ea77a30cfd541abf06e28d852e5f28aed88cb63d660d2d1f4d355dfb05e69fd0b5ebf946eca6072d68fb2a834fb0cea892fd55a6697ec4557e6928a7c4f7ed1334862fc8acc22fe343617a9c42b44a317ca7ab968ea08e75628d5305f76518b57e0e2fc44174ecc934ed90cb554d9768931d7f32f89e4cf782ab353b10891c928c3f2896e995986cfab57110afd94d108eaea73161e39321866f3f4ea1c6cecc6bda8e755f9301aaa757a360be3c51c3a253e22fd9bb97e0be487e2facc5d1e9181a6ff423a732b4492a6ab8a4a4cb5358a3378e0795))))))
(br 158
(br 139
(br 159
(br 107
(pk 9 23 0x12bc43f651a626f90f2cc647a183515af2be9cff2ad15c6968d4a6c50a5e55e965bd192c08ac5a0daf2ac051541263106935ac7d791572a3caac85ed91ed21302413f4bc24d3ddc4a20fe6cdc6aed85f538ab0a658571ac9695011fa74331e5affeaf2df51b3949af56287010c92fca35923c558a0d8231cfff6ee311351a16318aa68518abdc6994ac82b48f3a6f6ca535926e9ee8f15b8d1aaa695e934a3f468b5274b8449c534d3574984fc7147d18fa534d6f91e923ea377ea69889c112dcc1f5150b1068765578fcd24285cd3952483668d33f26d508654188d9aa622b9072c95492b2d7dbf511e7d4d4fb2bdb7fd5ef28a8831f9a40ab906cd3cbca0fe0c7a694f3e17c1a32448fb16a0c90beeb96c87e2e4995014b06932affc9315c7)
(pk 9 27 0x350c8a605dc42aa97ea449b197cfc89b9c04f5cb8c5359e02269965cba823f9137d952aa525f0542e3d44cb5ccdf0c50d2637d1452c4ad29669272970b105cd2f6ebca20df965417399a869731f463352dc42ca43c72945b5e445bb8b1ccbe059f3f1eca0213bd52495c22b10889fcca36658f63a14213a4bf46897c8f02877bcb7fcca96cf715b94e7363a858650444df4c9fc97c4ba0cb28de8a9a994327e47ee43ba9d2ee115eadd34d785b849258f6e58869b12a9a84e3f0ca0bc898c728c77265cb96eff22b82db9bde9c7e16cd48ace71ee3511119a47eb9c4db977e378ee5bbfdff0ba73f22d7a8d6bdba2538b28a4969aff8d8524d9f497921d6ecb8e70432ca0d7fb72ddc651707d2f5ce63a1967a2b6a99108fc5d013f9be6925b0aa9a84c37cb142137915a5a0b0a5ec48f4b14995fe653884c837332c559e679769c7be2d7ab90d4115a399b49aa2e8848a9316cb209f88655b088c42e2ff65c7a3))
(br 82
(pk 7 31 0x28f6aae7fc5706e6f94d12b5bf637accd29602355aca3f57888835a5e360b78a5eaf1b8ae296386d79c7ff6c7d25709338d77413131e8cd2354bc44df3fc695fee3c8fa694bc5b8788b4e9888fd5e79f77b63724a7100a8c6b1d9398cd309d506f5fcea835a1632962abc6cff267d17e2909906b325a98360b2e99111a9a4c69465fdbf5)
(br 165
(pk 9 24 0x2dc5588e3ce22ae471b29284e12e288377aa8afca4b43e316359b9a6a49554c530fac366927b73757bd42acbfca47759b694c6d5076623c71ae32c9224c7d1ad6020dec6ab712d59abfc847d19458e5afb927598d06a4ed9439c1f1caa94f092ecc1425c80d29864807c84718c0dd46355dcdb249384706e2ca81bb568345d6213e20c042516c6bf61484e92e64bbb7ea18b2c4249c23ad6b546b59fbd7d391e01af51896ab9549298d873ef5afd5c4f2b4a31a562ad3e5a8a98c851b4952bd51ad3a3bbfc7aa8bbca77abbcc653959eb54a2cf9475ee628874f589225fe1dd463fed67a96d8e96a757bc8dec40297c42d1753adbad4b757d1b0a9c1d7b68959afdfcb3147b4db1ec77b6348fe2f29a53868858e0d972429d1a9421c531bf6175ef5d1cdee5b8508a85ff454538d0caae1498c421432c833bcef9663f53fc1c974a396994f9fea77f23d6c1)
(br 87
(pk 7 27 0xd221ed4aaedc17161015acf55d1217259a55496b594f90858ce121064127f2247c38ab53650e98efe8d12b5944c665f9ca724c4653eec35e12a338ad74ff44bba566216d2fd0eca53492b0e677eb58259f955694c2519fe5b8b28671c2d5fbf6921715aae9f5298fa92c6962b6969a794a24c34ac75fa61214f98b0e496234c54caff275848d9eaa352f)
(pk 9 28 0xb755d787f47f398d952d150fe45947e5624d152e547ce9f6d257317a2a7f654a8096eb5bdb319567708c69b9892011a2bca15b4c2bf2858fc95199634de5fc238473e25aae1d54794ed1aa864e6a54aad8f0831593b250eaa5adbea3b96bdc1a2ef54f9a64ba363a1fe8cd4dbe46401966fa359a6352352acc31deefd9becf9d967f63a6ee0f9a64b3587166194c92fa1cd54aff0467e240f8df7f289929975e15b158eaf6992e93f15efea544d5c891ab1d638fd9eaba592fbc86d2398af9f51bfa747f964f9d2aba8e3fcc8fea9b1fc226c2f99f3a1b9f09cdad23f848fc2e0aa8e028730e59a08c907f2dfa92bb6ca17c17fd5f3a2a6928e693a3f22317f82e62978a61232d7571fea98a9d3fd6c7834a35a1768ec74ca7c965a7491f0b55ca34f88e10f58d71ec53477ef3276a9608b437565e31d7f064fdb4639b613ff797e6297b2a0a6a9915de4b477f348f7f3c8148e5b9ea867ab6e293694563bf7901965290646e5034fd8aa525810aeaeae4572956ee316527f3b92d4c77f8e97f1)))))
(br 151
(pk 4 10 0x3fc9158db29a7d5c58ea34d)
(br 145
(br 159
(pk 8 20 0x3688c4cb5852a17109a7242bb5ea55954d61628b4fc9b0e57247956637ebcaa8b87e9543295151bd6a237ebcb685f2956b1dbe2a8be504e49083f3b6da69285f2d11a5442c2457e3fc2e13998f86fed679ea7ed91caa8de9afe1f3c96d0bebdaa9694d8594a97d5888f5fa3d7e2ff6b7cc2212ea166885f36e78c2bf6ba6187174fec423551fe50351521c79ff8a5336aa94f8994ca85156254fcd11f8446537e85f6d42d9f4e11b8f92648f1cf1d7e22b4319ac2aa2111af65ae4a53796d49f710b3f17eb442bd93a3)
(pk 9 29 0x86ab4b0d7cea5329c548eb3714d0378a69562d84731acc135f9fad7447f7ebd82f42dfb4f8dcd1bf8e7b5b28abf97e7a8b91ae7ca317c439ce8d3ec1577d392ff66d925d1dfa3ef5aef1e3ddb5eb1f6a68827eb57368bf4b1b4a69c228f694a5672d354c49529bb94a35cc1788566693fd8ea362a686d18edbe761779fcff3484e698c8620cd37a88566bf0fed4daa6fd9908fbc2613f5382f0beabcb2213610b9a66faae6da51ee231eab94cfd8efd89176db4292ac7ee2f1a3454c7e48f0fd368ea824d192f97e142b56dc23a49165945453cb49eb4f1eb33d6ae2136d525cd1065352b1134fd8535fb8f778ff3dcfcba1fc90fc89b52fa6469ce99ed10be0d6205f3f2e43485f2163e9c2929d6e79aa022d38d7b96ebb72cf9eae794b4de223a329bd54b943f1ff2d54bf6386a9c5f83584fcd11137c04a34baf2920d3f96068bfc28588852c74d269bfc5cfda66ae25e12328c0dd468fa24d2347239c54b77ce0be8610e591889459f1ce16699a34eab1e5ad4c23ca84c133f5ab1fbc8fa33fc9f954d5ed54ffb11129624a6f20aad))
(br 133
(pk 8 31 0x37e49d1b13a02d74422e86d39ff8ac747f4ffaa24f511ed14efed26dc71fc2eb68d5eda554b3eb4876f8b73d7dbaf7a0bfb82b37fb2bcfe5adb347ae3ba31d37667bafd55de0ac011ae6af51a25eed7edefeac51f85085dde5faae0bd544bb58c5e8abdc69b23c069d8e5db25e38efc69dc0d96abb1d8eb29555ec8d34f71e95f90d8525bbdcfef56331c357b454da566d3bd98f41b1a893dbdaa702a3dd18b1e69aabbcc55f8af887a5f95acc47ed22f1aff8bfe23f31bca9c9b556930241b7b0bf4b71c57781214a4f1e1fda8770f86ecc37ba1ff912d7e49e7d3a21a75c57bf51ce3e17e629ce3e5b1c7e47b4d28f38e92f144662ceaaacdbac7a727c8f170543be3a9c7e697ba691f4a2ea74a50f9be0944b75ee5)
(br 136
(br 159
(pk 9 25 0x3165202af2fce25143203345c9f95490832664a49226c202c52b4a439a3e4d242fd720572abfca1fd8b2a3db477618a85fb6c39be464a98d293e6c3fd51f80846bf650b8ee455bec638a698935a4323e888bb69fcb45a170c9720baf6a236afe474905cb4df21e945d9517eda193fc540a9b5edaa85d94c67c7d2634095978f04bb92fd245f8baf9dc52384e92dacaff0768ce218afcb4688b6fee012d4dff88f025f8baa363ad7487699467e2121ebcd2688647304f6b163e65d376ec4ae72fdfc1730c8e63455ffe222f738e532bdc4c8c9f95a713e430d87699a5849f23549b5e2b5393a7ef721da221257690f464d1923c32fe0211a6e50865ec53940a50ea887970d21e8c149b0528f48e139cc0996358bf5390abdee111924bfcb224a34b6d5545412e649c1f17496ca4639e10baaf1f9441f448ba6a55ee4c1763cd3579a2aac29a1723d7e0754ee5fe244ffc6fa6d28dafea217f37dd8ab9)
(pk 7 27 0xd90b8fc220cddc295986eaec50a2171495cb3db6fbddfb088fafe49659909ad315a447cb5f97b3fea8aa4c44ab62a49bb868871e690c8acfcca4a8ac291948c5e771a14e1261bab9948d3aaa6569da09e12e9159fd2bba1bb869b5313a9596b7017b4d3a77fc4c29662a2b694c4e68a24b13095fcd34d1fb0877192ddeea7312fd4669af))
(pk 9 34 0x2ffa2ba3e8dde56b399459747a59fe8937d4e9f0d97b16819d0484c8455b4c73aa1bcfc5b6a31890e99a98ebf2a89b4755dc86e209dd7f005fe64a36886a46f7156a328d7e176ba3f2581628b78945ee2da736adc8835554b0a4d8fc3fe222551b1f84a5fa74ae54e6985ce32ca7f251fbbd38ca9c54c3fb5944abc544a80f900bd8ae0ff896c2d777a37edf8bdaea25eec534da85e523f13bf2b95aad61294404294546cab26045aeec6519fd158f82e405ae85268c7da2ba47454a6510ba18437177ed42f734d24b1f8456111ed19890dde8f4abf6519e936d9a131571ee22b08c4c27847ea3ca9c4c54eaaa2ac71593a32984c698e8d38ac755dee6c7b9b47b094d8e44269734953dcdee89b4602f7282af0fceff8ac4cb58121822f468d351a69baf))))))
(br 140
(pk 0 0 0x0)
(br 118
(br 174
(pk 8 29 0xfd827ea623781dfbef448e47dc21711925b52a237aa530bb113d6693e267607aaa91ab0d2b2eff8fd55ee2676310aa09be093f8de8f84d06249f7ce766f9b2cc26ab71daa90c32e9415fd987bc7f22070d5fb13c93a9d1f1341344df5a989dbbc44122e30cb13021e30cb556d13e634aa93fbd3b7ec04e6f295fd0ec13c270a087b8a4aa4e6117f1fc088d2aefc705d55c5454a8e6ed05e4a57a6f8e6ab3e0b9bc174ad48232589453d412e83507deeab98956a2d2a0bc88da81422e4c36fe4b4f926afa853a8efd4d1701c3e592f11d021aa54046c427669790a5faf9c41ae74b5503b8edd7)
(br 202
(pk 5 12 0x13fc665e48de03759e3a450f35fdb37abce6f57184acbd492588eedd4dc27)
(br 180
(pk 4 6 0x492ddebbfdb7ba7d37)
(br 136
(pk 4 8 0xec3ded8c5ebae4aee6c5b83825a38e32c37)
(br 171
(pk 7 21 0x11f824b412d0f28af3924b2f1fe3a69041cc71cdc75454b8cea4f979fe63ed4f8f58f4a0709fa555f1dedad4fe074dd2e0869e3d9fe897f250bb8d52036b1cd4bee1fbaf56bc0f3fad40ec565f1d7b3bf42d042e076298c4255a69a6af925454777bb50a89c6c706c916ffcc6b341119455776024b8ec74ea86b778deaa3db296a11ddee1393)
(pk 9 28 0x12a02979880554a234192af5531e32acff4bce38a8c4ba31fd5a9c72a351a221a6963d47da2bb8d6d52e7535484efd9be6392cd4fd92cbaa5ba0937cfec41a5d18ffd043eca83a024545c7fb36dd70a57bae5165cdf4bdee49a96393fff0bbf62eacdde7f47dc6ed5735d2f09c6f57acd523f6bcdf3190669ebfeb37649269547dde620e28a4d15412d3fdfb4dce3fd4aad4452f7518f949acb09f258eb1469368a891e9a3b694a67f6e98e61fd06cd62b742fcbcabde12d25948854e3f5aa3e37aa46e398a7dde2e1effb85de53231865c10ab4963926f620cd3249c97bc3fa535adba9afd85d82ef5aab8897f314b261fb1a6bb844f1c905eb7694feefe312496934af504e24d572aca6c60ffc60fb11969d81f72c68856a9f4dded8fd574bc0934a576699688d4ea0c2755c07fe5285dfb1a83852b8d1f63adb8e5778234467f77a2a76f9c0ec5318e44b0f89e1b30f))))))
(br 155
(pk 8 31 0x314f82a4ba543bf65f8d4d917019a0d558abcd76552e43fc7055e3c131da63ca8296520a4bff746e9a1f87e345fe2b105f7655a552c1e0a93217d2a55ed03f6e4d6833e4ba536b981f57c24d53a3e7a4c1a563cc9c22282da5bb5d3b2146bb90d1dc17fe755c96d2430a42280e26f554311b8e08fced99a1df8db858bb9bed8bc6df9cefdae49a265662a74b9c6b5d793fc6f1a88a0a69daa8fd573c98a741b94824f2f53ea70685eb9c1a6fd917ed213da1f8a78957ae1d52714ff2acefce6762b4d6f2960aa946a266c5f62500d63b8699a133f1b29c4d4945fedc50a40a45e0936e7556386cf535bcb6bb05431f2971db55605f4d1a435c5e37bc8522b1ff1cf)
(br 164
(pk 7 17 0x5a92d96d3e70fa3f7621c2619687d704a399fc7f1f63a922d1a62525266e435bec88678d5ea589eb9fe1a8f9d487c43b9e838ff3d4d6ff2ddae9542967eab8d90ceca73b1b17eb48696734d618bdb5aa551f96f11d930e625133e8865596e0d77e26236d4d724aee178fc1)
(br 159
(pk 9 26 0x73bed8b6a9c929903e94b54ed911fce10ba9567614ed9afe0f852128ee76991f808892fa9d040ab9c7c826f3e76e4e65581d4fae6285f34c1e63b34465a79b5812c962f37221751dd4e114ab0a4ed7e3bf414934c865ecee9ade44cead70ba69ea25aa3126499128eea73fcb60b27296744676211496a85ffd1b4bf64e2239894d37d88c294d2181e4162f217cb7f477539d8de318fb929746d262303a9dfa1763a13c516ce9da95ce62daa4cf91135169e5fc4f3c9ad73b293b2b3684db608833cb4c411ad26df5269085221537f4863b9d815cf158a5134192b8bc29678ee990d7ead369dba8eeaf12f6955385c4c8fc91d73c55fa954525aa180fa5110de26b82b2111a15341ac53a149563ae78298738edcdc9dc5b4e139f02a3fa1e8a9f6dc463e2f637f44a1a8984cefe487073293c9564f69ae9f6107ec8b512a92cb)
(pk 9 29 0x9262f24d05cd9116d11b13fd57265c4fb0473a50fc84074d118db6eda24ccf90a54a211db172fd9a5571258b6ea72fcfe3f0a4eaab8da961c62d3f518cf8461e369fe4a9c7e1ab424a9ddefda1da6315a5597e342e2487918129060f0ff170a4c5c95c47dd9820782b1f04bea5257906a0ed23e863bf2498ad50ec510878fa5f85e9658e68fb8bbc22b2593e01fc5dfed52c7d32365a6df50eb057e7ecbf1736838acdceb842d73e8a505e6b72501d74c8da9c0e821094f8a077fcb72d2af69063e10aae5b9568f9fdea872fe59ae1a7d12d0a212adc95570f9213a42daf534d064969563e8ac216bb6cb55ceee2f22a07c96b97e96128fd49499af5df088c777e8890a13c51f9a5570bf0f9a0941c2943e5cea95c27717a6b24b9925494ec1df936b8fc3cd2ab9688d8e97eb8bc85115140e9ace69dda03f09b4c8b72736f9159a847ddfa091f3ea6b26b8bdaec9de417128ef8ae70a5f3bf73c3ba6d5))))))))
(br 84
(br 186
(br 141
(pk 8 36 0xb5e52691dd3a214b219565a69b8cec5d3af6d64e91dfe13d8c27613be095f152d588ffd508a3661fe2a6f118ae84ff71ec476e8823784e2398fe891c6f3fc473171a59a64b6351cc38faa9df5c81c544d3a290d84ec779488cd1df7345866325376e8a3153bd1f8223926ce2b851c31bc3ec8f8d11bce90e93e5620fe93f8662f4d60e9b0de298dbbc6f2fc98a2ecbdd9a0a582623ad017e8bf0e89ecec7)
(br 134
(br 153
(pk 8 23 0xb599c04979248d9eeb25e9a4ca7fbd152f6783e7a9aeb0106fb90db6d987259644f41bb6bb19c2f0451725089aa5405d6174492f731d3b9c978459cefb583e44818f93c0b94f37fd97ecb9be02ef7b88728f47693055e13f1c672d64b6757b3c9e0bd8ef775819ea8f88bbc1f6cb9bef7ca75bf6d10068977a9c9f2f2ba2e744b2b384737deeeb0147c274f3781b811f9293ff44bdd80a9eda26b31d59cee654132a8b6c59afc27a8b10f5b66719f64a233944db01049100c0447285ed4412441f7b9b3d602272c2784e3e5104b66d61d)
(br 159
(pk 8 26 0x23e6e4513a588c44721ed5fafe26caaace91456516d679c15495385c1d71758cacee4a92e22d92fb583ee3e33e390b19d8eb524257cf53dd61716cdbf49e09e493a9b5116dc56b0542ea73ced975cdf1c0611d54ecff5384af938e611c569154faa10b62515d1d331d447736c366f00ed613c3aca1b86f2e47c8fb16f8b453cce4f4a9b715c826c75a707da74a2b5b284716b7fb118ec9cc5adfedf65e8e21d3b1201ad539a237904ea8936dfe11d4f6531f70b545ea69a545d5a84f26289d6127f95cc10d3894b37e1c51b596ac57e28e442748af742c4b0a15785cd3679b78bc518f811cdfa844a3c2cae898890e8df3ec6f969a2cf4b1346ed915bdd0b5158c250da16174a95c83ecf515ea8dc4c9e6cf58fec67c259b2790f3e225a68bacbf1365315381)
(pk 8 19 0x187fb36ad718eb2f20cd36849d935eb24a7bbe0a5e766753ce91fb91f0cc67b9a83ec6fe24dce24f1bccea798969a2ca5f87b036a53dc64192c311cfdad586211edc5b402ec472c3f08e5a683aa7e396a9633fed25152b0eb2f136c93f861d055559ca386e5a32c4c11d713ee4bdc6239953eaf3b4380959c687759680d3c269d08e5a035780e3a41209b62dc49cd37618127313ceaaa97957e20a7e1c044406e37597e2b619069eaf859b21d04059e762da794fe31467c892afc5b7f)))
(pk 8 34 0x16bf51b0debbbc8bd150d930dfd68f9af6a6bfecdcc7d0ea29cc8f9bc5d32a18576544f2897bc73bfac0b57b6586f53623ef56966047fba91f622bde9ffae1b7a98acc8bc8fa99458f6a1ed7ee8efe309c6f75845016ec54cbfb0878f97f05ae4e9e497591f33a6fb9256e6302c6f344c4a22602dd074dc827ed2d2844d4e0f9bea293ce4a6aef09e060de39eb0d9c038f9067cef23f3e27c628fc6ec82952e8c35aaf490485f71a59be4453c9811b60899d81c45a22560ee9864df6fa883860ff3e6737e3a4bd40433b8d5f152de6e7627d98f5eac447037ee9ac3a561bcf)))
(br 226
(pk 4 8 0x929bb6abdf3bfeb325e86dd)
(br 202
(pk 7 27 0xaf275349a273a846eb2344b19884747c04df3fbd276c949d0bc7a1d1e958f6bc09cc72a4abe2a1b67ed08ffe00e0391bd510be3b83a2af69b6bcaf1b8a9ff0bc33b1a2a02ff8ce0609c2f07eec2c217a96c4bdb3e2ab395696f9d64a058b6ffa4d38ceda0757bbcc4562d85b3653a3f965e6ef11baae456a705e072886f5961)
(br 86
(pk 7 24 0xa8e833dad5f152d1b00cbdd724eb773b144bdf894b7d402f50bdff2747eab216b5da8372b26ac940b57fce3b013a95b8dea833ced425b85715552d65a48d816c31bd3f24b5908e388470dcb607047fd)
(pk 9 32 0x7e8553369808e41f4bcab59884edff7e96e7506ef54b630de514a83dc6769affb77888ebb6454ac2ae742b7a92c4a1fdfb0494f7d51aa742d63c357b38cf76c9d8a995d56626ce85ff9d4407d98cad15d153ab6be7b25250ad4161330e5e238a21bbf5c4c306fee2d8ce118aacf2f133ab2acc561abb4b2d78604713d9c5a250fb631ea5764a36ef7896b31c9cf53df89db8c0eaf7eacdb42ec302e74c301c04c5eacd93a745b48ae27508fc94af31c5497b0d560afd7e7dd19c633d03eec9471bbdfb63675106e3f88ee2fd0b567637aabd35fa36f77ce0b145eb1516c7179228affe3d5adfa891e88e7102dfa2baff956c3f9de7011d8d4566213b1ca5bddd6fd34be77130d5605abc045b7fdea7aed9f0470ce725595cfbac85625fa98dc63f57aab6b92b0eb2dc852374a2678cf0d8db29d71987155780b38f50cea2ef3159a589b1a7db92b72ebac95d30cb6752b3fa4df8959ff9590dcf38abf9c3a04c4736d6b6b074f396e05f6743ea1ac8f423adcab4dc1d48eb34fa5b28db0b65e66e423e1986669ad153a8b69963118d73ee08ffa77e115f3c9)))))
(br 174
(br 78
(br 140
(pk 7 28 0xc3ef0493eb74382a7fa6b48e634cb39c7e7a988893c236afd97e2d586f7ac9f55268d9fe44c4ae417bad6a5fa9d8704c3b580e5b046f584b56b3ad48eb7a3e83ed74fbf65f8b628fbb28164c82cb2a036557e3bca633583ac7c26340e237eb0c06caf5de874d6069e53f14b6d)
(br 118
(pk 6 18 0x344f114fb6eb80dfb4909f1f292acc7a3390eccc276227ad72790549422336dd571bf2700d2c1ca5c7510a23327b928363e2ba7a1f628fa88252527d6413c9c0a9e39)
(br 194
(pk 8 28 0x43968d528cced52ff988acb4daeb508eed9ca3dc70dfee639c867e651a886786996d22be10cc61e51327ef65866cafdfe9b994c540d37b1c2c504aec1bdfe2da7de96825ff89a76efc728bd25b68d12aca2b8f49f0462bcc7719bdc3747d525537b5d4d65a0865e17fca2618299638c5d8fadac32632b2a5aaa54c39a2e466efdb7379364a3ec852584b4a4325e2825394c8ec7e978e09517863371bdae8fa9aaa76824c3f4b5a26f952d4b15c93ff6da313f5d57)
(br 190
(pk 5 16 0x538ccc40ebda4945948c70b14cf76996706e5582f56d)
(br 100
(pk 8 31 0x1d93e3d873efc4b12aed8fefb07d73894f4292d55c46260d07a92a86211caa2340b4fb137606e5c748a37b3b6b3c5f6f477130dc6721de9dbf59e9a2704367a230eea2a5114f51040e8aeb5a5b3898ddf6dadb139d9d9e2136df8bceee1f63cd1fc9f508ca05d56d431cd6524da156a6b2f414e552502182d4442ba8847d7ea4915c4acf6a11c8a4b535908b15613bf0c66594923405e4e41364cfe88d84ec4daf4f0db92b58e522969e752b3c66daf54bf7)
(br 94
(pk 6 19 0x6184bae2e991ba34d3b25bd29eab93b3d150165582c54b01b3cf72aed88346a4a0575114636bb68a9d734f77e1b6344b860ce5b39bca3926df5)
(br 154
(pk 6 19 0x194c311e29d898efe6c12aa0bd06ba9871f108fa1b61fda31ecd75a559ac047fb3aedb2ea9)
(br 158
(pk 7 24 0x2181b070aa96a6a9fae4aa15928ae9495b46cf464e92a74deb93bb869a6438a8551a4ff3d1a6feb977e2d8c9f08db1535b4d727a129dc1a7a36ca5256d1f4d3962604391c55eac9417b2974a68419dde58946dc12188ae35151b05e7ee0b296c288efc4534d345b1b629e8efe7cde01ac4c7d652929dc8a94e02b537aae362d90d37271ccdc83f8be8c13a8eddb)
(br 176
(pk 7 19 0x4d6c4b68d9e4fd5119460e153af359e92f93135d19a4cfcad908aaa723d57dbd654c937d78707d839bd466a26916d9efd48ea1ad35cdc3726f76d8e3d51a4f9e5ac53119b0956d911a7d32f53bf4559d051f)
(pk 9 31 0x26f9e3e88d4adb9d584ecc44a0c20b939661657e9f84cce6e08e595d2ac9d5a5f6eccb3496ce09bac544a1ca92a0823957d8ccd12d317e949506a935e39f8bcd3b68c0d269fb54d51ca7caa4d64a0d962daf6bb621f282caa7ece18a7c7225fbf01d121b8a5ca9adb6a19b822bd4766e558962a5257eb1c6db506b203a1a3e17e660b40a6bd734bacdb04fde52622e96a063601e09f986699c6182efd8a1d625074b5489b5de84d067c82ec7ac23f4d4b33aa5fe6d368871cea36f153a08d8e256d4b413aa6b52895b772a928e11d73040535c7c621fbc22583739b7fe1f8c60bb099b609a697547641275726b2fc0651548858402035d3613b9b01612a09da5b15c973c1283f01b15b25a2582ff98eec6d9eabfa132d9b4d982efc7ff1db49f33549b73dedf74626b0d03ae998bc9ad574167b14cf93835d49aea68c627dca1563aed069dfbb628a334aa9a0b042efd347384c7cf548db2ac4a3f593b13bf9aceb6d5494535549883939ae4efc66cf46cbc5433096ed86d827afd28f1c2565e2aa4a036a99f2d1f4d6da35cbd54d1b1d76c85430ecc52199ecf941787c9db4870d8f9d6a91cbd36eb26f))))))))))
(br 106
(br 180
(pk 9 27 0x2aefb31218adf3b1d55d9e4292c840f189d72986590a26bfe08b6cf1fef48dc474e23f2d34cb86a44193fa33d93b3085f070f48ea87a46c543b5c04df349eb571fa5435cf23efd80d9e026667e523f047a23362fb3a9aaa5fb10cb0ab230dfcef54b3a816c542aa87e92ca333b7fd578ed3e71b2e91f84ac52d0bb50a58adfafd81692e29b5908212aad346af52ac51aebdd9159b4cc7baeab866ecdb94cad23fcfcf5aa05adc10662bd8a87731c2698161dd68fcda6d2c16d06da3f6c895daeea1e22ddc729592b2af0c49236723e47d2dedae2b1f33b669c8323a039cfe02fd9067c01c1079fdfb5116e792f5c5770f1bc0739dfa08d5ae6dafc7a3d8ff251867c9752213bf3fc7e760b0fcea3a80c7f271d4429d5e8160bc073b2755cedfbdc9ea365629f3cf4dceb9b653c7f2925b4ec0b2ac429677e5ac282d717ccf6d3bf0a15ec7e68b1d10a2a76a90ae3e6608efbaa2928ad047e7fe4866efc7702f0c54bd5b46e2a492d9d8fc0b3ae7c2f96d64da035ed941e629090a6d9acefcaccd3082d5421199f806b495ab8acef893)
(br 80
(pk 9 29 0x1867f4f9e8f42a5b9ff1fd070c0564a263ce0358aa142a832dcc39254a956773ac438246134fa8937086caaa1c30ed8bdcbf1fbce3f8109a14b71192b87ac237b66b16d52130171f7ceba60987b152ad7198845f9b650c5e747f1c8fba9457394e6a07a0e1da3d056b24dff6fb0466b28b0d1f08a30ce946f4f4a6d0aa1c7ffaae17cea211a8fc1665c502b5559119944de8eb8442fe9969efb2b28ad4846abaafce62b0d92a681c7a866577ab28fd28dbc3b51eb147e7f013b612b21e2319b380f47e5b8a547eca34c1ca59a11e7b1ccb8638d3c106a9ac3375421d2b3986da71823daa4136673326b67927054f47a469a28b39fd04053776efc67a5a6bc717e9f43bcec531f5d418b63d6bf133a687f932dc2b2531ddf8473735f0c7ac3fd31cfff3986ef47d34ce8701b3e944b7a4e9361d640e0f6fb4fa757b054d2b253bf03cb2d3b4d7e9d5843c4a415ecce751083c7f4f)
(pk 9 29 0x295b4c207aa4ffed7a26b58b63466b30a950fc7395204c32b1d9a764a556706b2c5b31652670be6ba9dec926a510a5421f149ac94efcc44196ef9c567ec747b593484c2613c21ef52a8564af9c56b4497ac3341687a1e58ee694d33a2af9d8e9181ea53381e23593177bf6d76c8f486a84d3afd99ccc672a5e8f61f3c26133f6b84e59c484bef3c7bf39354a265667d5ca32fce5a672aa6a58789838f4673d71caecc2aa9af5199d81c47fa3d6bb3cfe7597e5aebbf4fe1e214d63301e4d84c66986581c8fe393a561c4d36a52d3aad4e53289bb0567f1aa3eb526a53cef5871d74e1503c467f9f1c4c4564cb592fd5776e53e5ffb81e62df3909faa6988cae5e9849ac947e2b2ae5157e79ac70ac2f09cbc3128f1ce62ed2d4bf4d6d73bf12b7261a1b2abb9c84535c9fe23117ed7da9e516cc1)))
(br 98
(pk 8 36 0x5f61b37dac945b15b1d2aed51f435dadaa17257bb94e97c121e1fc6f75cdc04ab6c88de99e6c3799856721983e739950d9c0b93a9255b3878ce7a46248788f3fc826f6b3fbcdee55a3e65159d5a85850b02fcb649a0472ceeb0f1ecc5fe388ac4b4a3d5250986fa58d8830f1bd572ad9cc242035eccb55f3a2a2bb303ff4ec6171146161f8e779e43f68b58de9a36227ac70f3b3998bcb28256fb89461c673105c79b3cddb437c7c967b53e52cdcc638e47cce6276beca20f8885de99e46922d5359ca0e251f53bbc9a1251116d0f02e53c91b5500c7c98f5461cb31c83d4e9543a69eecd6467653da792c4d4fd7249ebad4e43b08dc7ca29519)
(pk 9 33 0x18534d37596b50a3e058eeca29c7b8de02834f86137ec7e0e572762a9d67ea2a688c7dead741f330d7e09ce70111ba90f2a3247c329acd2515776ba2ba9f28db0de9e5585165f3922ddaf20efa779998d31f7f61a56085c4defe40ea7bf602d71e7e5b44c043cf393a1acec7601f2a703ae2f292b272186e0fb15d11c8f8cb1f5a8097e3dfd52d94dff37ec646181f9cab3ce486efb3be54665108e3dccd2a028ff96db598605e0211525eada01f34a88f9fed524041f16c3ecbf1929ff3bf60ddd63379dc830c7fce9ee2ce0e989f8ff96e58ec343ac8327230dc46724a767af55f68ae673a96e03e3ea27ad3cace2c7654358aeb0ccf4a79d90ace531109cc065f9fc11f09db5deaf9d44aa7d19fdcaa3263cb047da5b8ad4a2633b30ceacb69bc4c0eca567ca7db72fd61a2b9495c94f3bd52432b353e6e56595ea05b657dbe74903b1d84ce25))))
(pk 0 0 0x0))))))))
(br 126
(br 106
(br 160
(br 158
(pk 6 22 0x1070b14e88434e68b652698f4d551cdfdba1fe3cd2bf2d3380835ff979e4d4a0c7d799676af)
(pk 9 24 0x3743c56f45832981d35475541208bc383d228adb71561484edb1b679d9da7ecf6d47d05f0662039e9a845fb332fd57dcf2c2c921c1e4b739b82e03e484aaa4ba70de04ff850292183cf4ab96460c72c8dcc23625f836efb62cb797ce7a23398f6081ca735da1ff0a663d771e529094ddce6670384eaa35e5bd08f21d07ae7f9d40ec198393b236d7e479b62570a507690e139e8097e771501f2725b6879d3269e8deaa2ac98264edb16dba6728f228cde468c56a3d35cbf3165246ab9a5fb3301439fcd79a63a7f76db8e18b5c3514cfb0ce7f33db8ba076d2d6a70f9786bbfc85f77fd4197e1a13927012999cfe97b74b58f5e6136badde2f85c849dbf66f94ce6f730b6ce9e6bc7ee6eef1130ca13f9cf0a01e6e859ce0842f955c226a079787303cdfe4a60df86586f3080eed78e79390f04bdfad71ef7a72bdd6c2cf9b417551ae121da487db99d5e6d2da7cddcef649789cc28083c1701a73f92e1c179790ec4109bd252f0a80e1bd8bfc17489854e37b1c152af0a14213f592a36cde14253b74ce6a82c74b7692c04e6bf7b59))
(br 135
(pk 9 26 0x35d3d03b17b9b6670f6c23d3fc886f077b8b97ecdf30b3a9e5b271bea7351c48bbd4e6f9fdfb5ec86754ea4709d93a497fc63afca2fd1074db539e8dce2e4965d3d1eb77813ee36d1674c37fec37b8f1e11b6e2ce5f84e22cd5e41acdcde32fa9c153ae5ceb3a6f77fc21e316afc0ab17a36ca7459a9beef0715dc1c43238f3c4c235c65f99dff9bb554ef1eb8c1a7d0aa484eaa6ceb0e9bdd73b751626fe522e5c77f905f7b1d66ffd86246aa8aab26dc90dfb751c5562a65507c233afc2730b2e07fdc7f849b62d34632497ae6dc741532ed75f865d7f2d9ea787372fe4b06f963a6348bd3f66deb374d523bfebd997b593a178ac7e71671848d892e492ea97e3250940f83b524a2db52d05fb37c45ee07cbadd7936dae49a71271d58b854aeacb720f9bc75e15382f46e6f838c5359a0236ca29fdba366a1500b3927bceb0177f1e1465c6a21da0fa8ea71ff0a3e94ecef719dbe36d39755485c381d22fd86fef36b6c7a56372f)
(br 145
(br 158
(pk 8 26 0xbe39ed55cf22d84e31c596a3c399d34b5de76eb14eaee8b71628b6fdcbb84a0e84e08a3391d24d255aae3f718f239d93aed8b61aa0c2748e93e48f2adf38b61be8364e13a4a23a64e0df1e3b977f2dba8f23a2adc47d48e938304548e37b17eb92384e3bf2fe2ac7d1dd74ceeea0c86314ba71a72e777b17593764ecba2c8b2e845da759fc7e1034dec9c253f886272e948e9274c08a9a67611d3e237c5447cb31437aaf5c176585d8fc247ad0bb7b0e9bf99c539a1394ef412d51ae7333969564334cbba35b293fb14db16dff50677148171fc78878f7a7f8174b5ceeb7ee3d0b1f83b4e4784afe47a18438f2fb0dd4716d564bef23e699c75eb9beef3fa584e91d15761b4df7da2c869aa722b7)
(pk 9 31 0x4a369be9cc6f2932d6b3b38f2ed71085c094d9628d0a17bc79d91f949b6bd91e42cfe76ab84589b7b2d73146af6ff1fcfc8fda75e4e4b2155217c56b971dced3e4288c6f0bbdc17fd9fba7364ea257788fbdbae0bbaeaf93c87477b5deec5113fd4e4be215ceca53e230efdbbc5cc597966bbb08ea9fc7e0ec58e2c555d6a6629e765153c91ab2dbaab07246271dbc608c21dbae1162aba74a63f365fccf081aff3b2d494d33aab69b23d2d5933983920e25b68f633f149c186b99fb62984fd885d7779be22a5742c7d4f884663fcd94c5cc35659c724c5dacf339ccff8509c091c51fd633b9bf87fedf23791645ae0bf0e710e88fda2e888d8cdd6c29ad7429d68771b5d2f842d7c284a108b78cc4b587aa71988b81168379614d7732d09c85b10a160e4bd))
(br 125
(br 141
(pk 8 29 0x4ea5f1e334af671bd652217fc563d768f7955c7e53552d75c7fd938b1e690a39824e3555ab6eaba759dae8238edf14f5cfe7a217965e5e38bd138d7c2e348e42a742738d9cdf39b2e7bb4969798ece31e5ee6eb03ef4737f0dfe70c4dc71bcf4b5e5b4ec6fcb7f8fe6fb0b0ebc32efe9782ab5c26a06e111f8675577158f6c2daf46e91dba8e1147e1ee14dc77798ace112e4c2dbbf8c77a12b58ffd66dcb9ae7f172eb61d785cb7deebf)
(pk 9 26 0x706cb3999cf42bda4bc73338397ec181385355e47ab2977cbbadde76119f3782fe891175ef0997768f4f89fc3b5de73036ab3b06af12fac824d527c9badf035e99c9b889bd3ed3a3a62b1ec7955accb006b222ec7aa692db89c4bcdef452384eaf3d43fb92fa387f57e2b0a7cb487979bedb8882f3b1a41f64294ec8b59d66ec51a5b9559c77638cf2f1181722020f5925959b324552b212e2bdbbd3f84c2f422bdc254947b67c8935963bb60d8c979b40b2edbb066d96c737cc1c39fcf5af1fe7cf43a8b1831d6f569ffc442230baa9565e5576f77fcc33497576394f8cc38637bdd6b65c2e3fc92d4eaa94f08132c62c785e8a61ee9e5da8e47b9b8c87629a45d0540acb6e968cbefe1e46bdcab0a47b2de2d7ecbbd1e8f63e8ee96da1b5e06bd61b88df9af51596b8c7d6d1111aaf238fee32987f5ac57a2b214b7631eb895f2cd2f5113dd68522b1e9ec2fdea9b8c46055b335576d138ff2f0abc7e1957da3b5b9cc466de34bf063d2d6e9a60eabdd67f37dde229a236dc7d7))
(br 115
(pk 8 29 0x3646f2ac7f1e3da477927cff9e1ab4c0913b2e535799e22b9c7e7f2b2f41d0253bb316a868e111da1dd5edb163d016707706e29592353aa9d9276d7a8dcacb3b98f71c23c181dcbdaaf3fe15509ce636c7f53d52c1c42ed4cb9bd4737d160757b3d7e57a3c42c71a97eda3b57e78938398e8ff545854f52bc081e5e3c8eeaaab86e78451278f51db46ca622c74bc37e1c304e1eb991954e26197f1ea388517dee6189c0b30cdb6e3d98db6586dbe6955f14ab833141c97ea4baf0d9e95a5e0dfeb8e9a3cec759e5f9beec96194c7aa9beab8ff0d836c9fea703a5eafc568e97e9b97d7)
(pk 8 20 0xd9872f0f3d567bd0d998bf3f8cde658c5c3c186c7b7b9ea5bcb0ebcc3923a92fa71fcccbf3547bd1b3446a6d7f19a5eef53a4abcb7cb9ae7a354bdfb779a38e98e9385d1bc5fcb2217e7a02fd8ccf217eb9273f8fe6a68e13894c39e3aab0a69b491cf065fb2fc62b26176c199c6e58cc1f0f70cdb8edcf6a4ebbbc331712faff639bf892363355d836d1f5867a5a3a6c7d73fd79aeef307b78c23850b8890c238bae61fec73f5339d784d73d57ad1cc24dbc8a1b1d7aef5590ba5a6c79aeaf859c6feefaa08972f508e102a66171ce9c7b9e6b3e6d4907))))))
(br 82
(br 135
(br 143
(pk 7 19 0x3d7111ed114b02ac1e785cfdc11562507ced35e455e128ea6122e3855eecb97e055e922ed758847f2e70fb3e6e34c703fe4f403359f851eb061a0dc2c7c8b295e9bef6de5b908e62fdd5)
(br 134
(pk 8 25 0x3941be73776d36caa7d673f72c628393aed558c074be50a8e237d5be72d897ab5a19cb6a6ff8f6ab9ab290b8ee3d9e65e9d550d65a358fabec790a809ddd8a8aafb558d77cbb3caa8facea38c42edaa65b845ada76212ac777fd571ecd27b747c73c8b63f4b46b454d2ab94c431acde692d3486b31e39b05f10cf62d8fcd2ffa096f125e56087b41cc21f1f92741294886ff736c0fe5ceb2e8d94b2c2b922bf088540acd25ce904b5857f16b102a2ecbc5fbad8e2e118db1aad0ba0c4bd)
(br 179
(pk 8 22 0x21771229f49ed5895cf9fc8ac2bdb857371e785ab5ad9e245c761315ade468342f60cc72b3acd9d72cf32ec7d1630e850d97daec27a6f81d4e0394ef584d3eb15674ca0f560a8b47f7ad76ac3ee1621eb09ee58c77f356ecd36b8d58dc2ff309eb565d01dab33afc7f7965d85b5dce6afdb1ab1a073db7a42cf71ca7698c4f62c79d5d14ebcf1ecb259eafcb59592f7ce023faff0661431d602ec76fe2b1752c871f3acbf364218cb55d846fc4bad3a91dfb1ea8b049dcf7fc76bf6bf11fccec76ac0e718fa5834ba37343d85d379f392f6762b886a92955c960e55da74e79114689881c0e71ed14676f80eff1b15a68ed340ebf3561a8934a74d5ad3d19792f06bd85c83bfe4d03e38ac6c2a4e96815d5bca246d0b55cbfcf35)
(pk 9 27 0x6f8f40e9a3d5f8f535a46accf3e2c29d9ab6715c8a37a9d4a7a1bd6f3115ecdf0b9357efd84fc2986830ab7aff7fcfe2106d5d3a47dc54d6638bfdd8c60d7f362aad2b3d8f30fa2c05ab15ad4d34ea3e0aaae19fcd1f0737d34fe3f9b05d7b85db9ae5ab54eaed8b41c152fc5fcd0f7ad0a351b45934bbed85af32981d8816a76e4178d884db47c893509e6f0f434d70a31f6c441429d0229fec5d9786ee765310a7468add6cf538b91b339d7842b7beac13a358a4a73565d02c1a04ff851e81c7b851bfd117f83269e7565309c57fb1e8bdb0ba8eaad0b18273d8d863d5b4c7b8be79569a1ecdc8def423a14ea9d1f37d0c1bde5eb3d348611c053aab94cce21e0f88f5349a2ea73382f41bcb3c685d2532fd37d58aef61a8ff4dc3fbf317e076782fae9d55ca63d3679dec348669a08d7179a67268da35851d5ed3aabb06eb08a8bc205383d5d2cb))))
(br 145
(pk 9 30 0xeb1e80abd65d8ab347cab05e317f82517b275cd7f7ec7a97cd9699e72c2ed58d5cb4d075aa166d0909422b0c9a23b8b152c11173ab42cbbd6768b3ada23f4a89e0bcc44d1b66bd10972e718fb06db9369293b62b53db550dd58477ed16c2bf9e46c7eeb7985cf62496eb57384c564a496c9481614fad544425c269f2198a114d2fccdacbe4d7f92f293c9d7352ce6fe4d3f2d259cc1cfd9ff067edd620d150481d35e6ec7f4d0a5e92cdeb83dc3123665fed54ec61a59fc7e3d63b2897ecb42390cea2581cf44fd73aeacaae359159d5b3b43d66adccc31fa71e4edc4f75d157b8ebd7daab8f6299e85c1d594a87786d5a6f992cd9d6ab3af063ddf6ae7174e6ce6ae244fa286cce688de2ea3e4337c254d05ef3048f625ab5381c2eaa979e32fa167355c6f18b39a22234cc66e1711a54f233ecf59bef713c55e14558fab4d929cc1f9e32c9aa60d3ddeb066c28fb3b4f235857b89e530bceb6c89c711efc46a2a3e98f08f59cb4a6db9a62529d544d55bda2985b2ec896d3fdb97929aabdd854d1b4b3b37dfbcf3ad83a5e3)
(br 125
(br 141
(pk 8 24 0x25d6b3298cbf1f02a44e64be6cd3bfa8eb511a6f58ac454e7629fae5874c2a8fa2ab59d7c496e6759de3eb9866c9ac58372e15ed0b8e2964dc71a2b18f8696a64dd9c0b8b9c37fd7b5147b5ad34cfe40d8b1a99c575e5799d2e9cafcb8f4539bb57e07d0ad78a786c70b92f8fd3a675ab7c38f585516a7639bef6f8c63bb4d57b0b5668d2839c5e3b5d84d133a9c129acba3f2f1878d5eaa350b90a9d6d15aae5353a5ea5f7)
(br 139
(pk 8 34 0x57b2fa8a55f31dd8ead5ae90d8a732b91fbd44acc4beb51d67842e795fa2c7fbf8f6fac685ec5b2e8fcd309105dc5be36cdf7135e93cd91ea6a2a7379b8bb6babd8847b8a632187d5a699fc7eda2223ff984f5354c0daf4b298358c74d1536a1eac795fce95e71c348e61ed63a94217ab8f5c4fe3addd79ccdf4590f06197f654ea53b11297066f89e1729f187aecff2f0ba5f85cae5ae9fdabc72bc765f63fd796bcea82734bdb96f48b0dc4446daabacc17d587faf97885534d2b)
(pk 9 32 0xff6d11a5e352d57fe49d57242f682f216773fb646775f18c671eccbc26acddd2f79ad24705de8f4cfc6db9be8aa3590e6805c60a97e4ddad225fe4f62edcbdab6cd5cb9c2e5fd1cdae3a70c3b35953be72fd4507cd379a94463dd58bf9a8a99d551f763fa697e0952ad54ef36affe1565e13b684a2134a68059d7db67c9bea73fdab4b47d4cda4bc0fa84fc719cbf2ad1518f564bfdcc286ffa4539bdb1ecf9e69ea95b22b23537ee747d84357bb49b2c1c5594fb20f9ead64288cdf3b1ed2f6ac0e5fad5e7830f4dfb9c07172b3e41d094ac9a8ed7e8fb075e7bb64a67b163b274a7893b2590b2e8f85d351fc2516f4accd1137c2ef75a97ef538c8cc1d29c757799584d07fca956b84967d5399d15551ecdf13de6350380ebf4bd1f2985c9b8ed5abc69c52fc3)))
(br 160
(pk 9 27 0xf9fceb9a2670dbe55e5a8d7f3cbd1525e4310bb5ae5a96149aeab36830cf5e5b25e14a989b9a92faa53be7da5fd658696b594198bebc53b47dc327431bd2f239ceb5927f92a8a4f37d941a9a2b85471fcb4c2672deb01297fe5f85c68cd2952f794e88d54240996b5bcde856708160be1290abecd3e6582fded640935761ab440767052a55a9ae2fee3fcbd86c67b65475efe4291a5ea9e2cf710bb468b4c65f8d52f619f3bf96754a0ebcabff55ca68b4d0dc70d44f0fb2cb516da2d958a63fcb398d4099ad737d1647fdc351ac30ff96c752f4e9aea663a5e154ddaab8db8e674d072b3fb551d9f3d654763b6e430d29a3f5e794b1dd657f9e0d5fb55c0b47d4af3611747abf4d05f8e1af90578fd679639be0bcd2775e6dcde0d15fb86f670bf7ed4e178b3b22f0aa5961bdae978acf58f6b046fde39870cdf2fcf6de4ce7a8f8de35ee5ab0e5a5ea509331b75cf6c5383)
(pk 9 28 0xdcb3c6c35c704a9c63bf83e68a9c3a236c9befd8fc178de19ec7a71062b318db1d7b668af66a6fcbc334beaa94af029a39eb86cf57e1afb8cf796cbd7bf1364f496feaaa52fc04d1c2611b30b5ea5e31e9ae5f8d956d2d911614b4d072ab0a55156bd4a6caa427b1ed65ed8ec7a6d9755c463f4d9786c5c371233cdb5d7e4bcd23cdeb0a737643014d0701d5f661f4c68b7b83b9b6296ab26bbd5aa75fb4bd13568317e7aaf7ed4e0706bb16d6784565df101cf5aace679559f3658025fbd0faf9ebcd34dda715393aef8c1a10eb275369ec2934bd66bcd12a28ef3cf9c9a065e35e687febd52143bcbcf7f525fc6b584389acd79120978d9cac8fc35eaaacf4e9ccc3ae8934f1f2075637aaf0b94eb28916d575986f3dea564f3ca59fbe33fa5f8333cf4d7fdb061b797fc3)))))
(br 90
(br 145
(br 160
(pk 7 24 0x14e4bfefda25f7ec25db37af67f83c1b1f1f63c42f75516c1bed968359ef492d73d614a82f071ba586630d557b9d496427f9ea4f94d14e61feceaf6c17cb44af621529fe9a1a0f3d17)
(br 158
(pk 8 25 0x4f85d3f8474f85d7bc2c2bf610c378d318521755ce1528fec48f539609586a98b83029fd8476159e438b9fd1292634e6d3f2d27cfe954d317a1fba7311fc39b73ded85ddec2a496b99b29a1792dd82ad8c7b6877df2dc43f317b6abb15832d4d4ba52779dc3bca8d92dfbc96861765e9c8f871cd34ba72db2fe1bc37c8e6179e710f97d23974e147ef6d152ddc573a482f47d4a62c1824ed9711ca77a3d890ccb67c38e294cff2c73ef31ce1429a8914c84b54ac19d9fffbd7)
(pk 9 37 0x7ff11d9090a7f1dd54782e25491188f3ea686bccb1dd1e636290a3329b2949e268b722784e8de303477960f10a6d1ec7535fe33344e3ab92f154e53170378c1e42bd8b9c2fcb13dd92c5d0e8e2f2f6d0b298858aab89e68a9d0e372e2371765ea9b2e35513cd10748c8dc2154747d889d5979653ef5289e68ed36654d9295c6d73190d974d96aada8dd0b3441e178157fc20ff84469f53cb0a7966882446aba7cff878e3e0f2fbf4d1146edbde9be1e33f9f85394c1e7fef65dee688889e234905eaaa54a8ff0da8fe8dc17e3514df3459e5b120d70a8d5505e6885c1243daa24dafe7785cccda33cb85df751cdb83c26869cb70a7df4a6f88d88c41c2ae3685f185f2151b956b519a3c719746f7256d4f8ff4be8dc420f5acb299d81f08fc2354198b85ea738d2c292dd456782f8f9be0bca866fe55e25f7f8514a6d0ee2e63f8b76b0a9f0becf1199fc6199b168381afec2ad42e229f03cd365dbd)))
(br 139
(br 159
(pk 9 40 0x31d8e1a264857a3a7fb652f107546f09c151564b982fc67251297b66a8831bc42731faf60aa14921e49c49686ac78b53fd56ca747f1bd0b53e107a5e3f09d683393e4c25d1455faf649c5cc555d58ff36047a51b6ca5e2fbc2b45d7943bb27e54226acfb568f85c12979fc5d1fb64ec8954a56397367dc045a9793c2d9fc298637a8e0aa5e3f048baf713d0ecb813b12d555fcd0c771d1e9d7fcff4bc66d904d507b56f2871742e02460f390f0cff214b75edd25790bafc460f048bf7365dee953fb56d94d438be2fc1d9e1ce540b93d86760d923b2b04ea5d5afc231f2956a8702d91cc76070a3994eecba30ddad72e0b85fc7b8d1422b424393c5fe5c468fbdb25f24e1e2fd37dc5725aa762528486386d97f960ad682bd0a497d89cb7227db622db3c31abe40aa9585f70b8ecd90e0d6996159f93f8e30d274963a7f6296ced799e3fb1e3)
(pk 9 30 0x793142ee6b313d12a718a43311586cb08ec296a7d2f06fdb778631aae8925f2acd2f9c35b52ff730e2ae31ec0ee0977e5b8d233f6deeec614da953a3ea9c25495ad9a5e1bc555cb4c359b65ab2d55d8b2c36878a92cac3674ebc1cfca3a49d25ee6989e13c269f561a11c7d1b96119dc3bb125ad0947e61bb1ee3c8f036bda108fe4b51515cd024e6870d08e9f25bb15f114725f0e530be3b57cf86b8b988d4e03eaf6186b8cfbbcccbf1cd8b56e315a6e395e7957a3dd94e04a527866c5473c9b5ae13562e8fc5b449a58e9f4dd852fdff4e94c6d2f0f2bc7967956226386da7fb4b565aab88c032f7138f18ef0e0c44acc37b71ddeab8ba622b6ade51e4483f841bafe331f891f966ae69b72e106bf26f83490c6432ad1212c7aa3a1ac9da160c4ee855427710755dc23c541a614db8c8e052b4ace2b721cc71c1a8f8e66d122db0a53f6c8f61d5987c8bf1772f864b02f25f198ba6fc7c1f6a3cafbc2cf628ad2f57ecbf887cf0b941a4bdca78f31968f61a369b2c65f3f28a1e4385f4b4dd836157b653b549312259ff4be1cb55f9ff0f969be02e68925f4d693561d07))
(br 133
(pk 8 25 0x8c1aa53c8ad4e55f73b871d30bf77836149de33077b2daf3ccbc43fbeac69c77105bc6eccc97a3e536ad86c7718118ed599b073e0487866579b1594d35125fad5c5b47786c74bcda1a1e791b556cb0d3e85b8c39b56af24f16eadfcc78f04f87269aabd2a5a2f67fbb18f1d1df9314e7972bd68126327bf808ff39b294bd6ac74d124e0fa9c12f72e8362711c483bcb36e38d8fe1529cba49d8af70489e9a1e23c569a36c72783db249c1561b2ec28b94e2795c82ac74ff0ba24ddc56760d56927c77ba6eac9f38a3e2eb65fce602f71085c5a4fe37b5ec74490d5711b153ab32d1b1fbdc17aab56cb0a0e87b8fa5e952bc08068a0f4d07)
(br 141
(pk 9 31 0x61639a4b70fe6eab88d961af717788594a58fd55ee37b1c7535036f411cb7af16e3bf834fcc7ef53a693e6fc2a3dd8e2fec28f7ba7fc8cbe13982f51d4e9ae2aa65f8c6f0bfecef47cd25baaa69eb1ce68f0906918c3c6a29eed01571bd6cbf6ef599b212c705e1722718e67b2e9461dac757aaafd6a30a7f02abf7a3d1a0bcc2e38b53e17c8611cd13fb0bdd835aaec57905f7b1db9873bda59bea63d49aa6397f5e3f85ff7ab18f54d31596ee2ef119a43423b569d1165dee174d6104bcb6cbc797f3d10ca6da36d08d2ddc47e2b275fb0d32d628b96ad1b8ae7d7e097b63faa9781b8ad2fc7c3277096e185c1bde5b8ad571a7349a274b05f89c12ef9aae4f6ccbfb217efea60bcd1173bfdd8fc23efef69c44aee05f0f78acec2730cff1812c73dda30deb6b9868e13b6c918f6d4efa51c612c75d32b905e42aa8d4e67a711ae1a9cb4563fbb62cbc26e17aef24e68a9456733b4bc42d150aa3dff2e6398e8f7f6f897c6a53d2996ad554df1a9da9d3e22a2fb8c5610a9370d660bc567661d91d3639a2f753a956a6fd7b1)
(pk 9 28 0x3063db4d16d6bfe9d29985abaa8fcd25fbf94a6d3b0d7b8dea51fa68897eb4220e2d688ba237a3d31171fcd8858386a7583215c446013f88c851ae12d3576a112e80f45614a62b32eb51686ad5fc454a1acd13c2e2945cfe696d1bd4a4470e3145db921ce9a948ab20c0e760d8d62dbd96afe236d5fbd309b96e31fa52958a7431a509961a0f9ef345b1fceeff9340237c8fea579c4f0e9cf98429717df8de5f85d54271196e2b52cdc9bb994ac357295b4d87d4eb5d1fa5584ff21b14d12d55c2eb315a7d5583af0fef77b78310a747612170d29d3f847f369bb23ce177a6a94df1bc566136f70be142b53005588d9a2b4a8edb6a9c1f03c352569a217c9561113fecbde3034f2ab89efea3bdd0e3784ece6691dd79c7451a6a63fbd38cac366a076ae5e3b9f15b0a0ab5602fd97e5bb694c6c2e0777a1c3597b8cdf34d5718cd5064786af4c525c4a64bdc469b724e09344423f07c6a2dc2c7c359a2265f541abf1d5b5350bb51b56a6aae5347dabf6dfc3ce78ec3)))))
(br 66
(br 178
(pk 9 25 0xcdc6c1968238307cb369b4d2a8d7c1a2a6daabfe1763a5a674bca7ab616bc364f307c44f9b138ff981adff08f065aac81fb41722c2ead4af6c66cb96bfec2a27035b2921433531fb8d2f11aab19c463f6dff43369d5ff52b2e114864f0b44e25b15659f3a5476a9d9d4f74e31a48c62ee2257492a2a6ac2e5b2be472fb31c71e62e7b01eede644078549e11198b6dad08457982f91983aa3f36a193e7b2a90c7b91c96e3278d35ecbd3823f313d12b584f0ab2f813b8e9c851a8f671d565d5eb40a9d9bc9480f21111b33e7463ae8713db4635e118da28ee78cd5eea5f7c6799ab2e5543b68dabe24627b19e5d44abdae6ad0a3127b88d46efc78a3ce24db1134463d952b2e8fb0a21cfa456ddb539c6263d59eda47c19ed93c2dffcaa7b1b5aff3424e76e46d2eeb592743ec90c2e220783b8565dee0793c626de319fb613c279140fc1957578ebd)
(br 194
(pk 9 29 0x10401e27e1699fdeea0cd99d22f3b4d77eab1e692830eb8c5525cd2aa2f1f4ab2afb6874977e13f68864927892efe3c3c77f3a61d909eec114433d84791c91e450da2390faf6e247da1bf1d975c5ef6c3af4763db1e5e3d13c04b53a765d2bdf8cdb211522a6ece31d25e83cb6298ed7dbdd05b2c547bd4d49ff92f13eae1eb1e7aaad73fa5eefd25c7832738471edff09e9bc955c67c1ad41165e0e8dec73de3d8c31d95062e95613de77b6762ac474d3d445066c583f70d43cf562ab8fc0f4293e66239e093e41bf67ee1c4fc20a466f42307b473c134c49ae04979e3bf9a62ce86f3d7ba3ea0c4f51447da4b150b06aa149a47e330144bd56e4335cc42e996ab90d419bbed3cea8fcd260cc22f918cc1f20adcc5cf0dbaebd70cd1ebb2573ccd73d35cf609a5573ce68cd8c90f589dcbc6da71aa125721837d290a89e21cdf098addcdaec69929784f17e316e61629a37bceb3e425b6824279dcdbe6871dc11bd885ca7d735c0877e315697a2a5a86892b2da891bded9fece09e4333a750ec5c66eeffbdc6a335654ab592f55708e27)
(br 143
(pk 7 17 0xf237a9457415312966e53b3b64f32f0df8301f854bd8c1bcc742da13a5f4a46d83cb9f6a94fecb9a2c1a5ed957253a3e5bc112a0262a3b2ef442af7960d252f6ccbb8a7c295c884290542711b087f41528fb85d0b699d249e13de5831bc274bc4292670a42f)
(br 166
(pk 6 18 0x4b5bb1bc9d47eda149a1620a7060a8fa978f27a93edb3c66629f35259ab4d67f9bc988d47e36978b9b70a6d8a99f5ed9)
(br 173
(br 207
(pk 7 22 0x19d39eda3cb4c31f10bab2dd560984d4ddc33623fd783bed57fa8420436a6071042eeb1aaaf9846c54ea1cab3ab696b2ef4855562bd4471e697ec274908e058aa858275529896d38d277299341c07214d32d615f63b98af45f0f)
(pk 9 30 0x13a7988a1f5c46cf5294eb155736c4ae0f0a402e3d84d393957dbd5b4279531184e9f0de0474c73ae73f8bacbc79d5b4f6ce9827c78538509fa17b4e21e9cf649215be31cfea6ac0e982f567f3a8f66287277694e9c2752c11e69ebc31d73fbf6663d3647c2dd8837c7a3fab0bb8429a737718fb6793d9e4f6bcc26ca73572529cee1501fe734c9d8af6c7b55684665ac6539b3846787bf66f82f6ce14aa66823d9a4d3d3b94f4aaf081aebeae1dcd8ea82c52ad571b4d5284e0bc2e8731a520b752afb2175cfe138521b71e9d7ec7dda6ef4e02615b5eeaf25220bacddcfe75316baf567abc4287026969d929c184ae6da0b0635311568f12b87a1dea0e7990f84b74e8abd7298558796bd1989e3dcf3cc1f344df35e35d8ec9844f41578cca74a2742f94d938cd87db6d4e7529b618f947417d1f4f923bfbf352913ee3efe792794a671fab2831eead054760d3a3d839ae64e3eeacd5a15858cc28227904de6c917ecdf35c11756834e34d9e6cc35e33c28a1))
(pk 8 30 0x1b63fe47edba833273ebdb6c9b4842ec184ea51058879d5884ab6cc79abab8e99b3eded1e8b81f831e9ff9984d4119afa821214a63f60d2398de42ec55eceaca5ee78f212b84ef2c188b137fcc0baa1f99e3748f50acbc1dac1d2904fe1a7f2aad59884e6636a088f09ddcee1e63dea35ab9fb3334a75ff7b692aac1852179e5ae2ae09a4f66b98b06696ee095d895613aaec1ad23c9f6df2a38d59e367caa9bb8fc2733506214f6615355e69ab5536bd23585f7fd3a9a139edc90f3acf66f99e049b0e61c199735071ecbc5a177081e6a13b647b0e1a839840b6c98cfc7aea47d51ecbc35c1a940f149b0fef297eb957872d1af546bd5d09a66ee79d91acd01cde67b44f27a3db16ac1ff5fc9b6c181ca636379ea1d2f1afb66d799684e691bf5af))))))
(br 58
(br 156
(pk 5 11 0x35f678deeda6adcd8691c6c7b0e3d97abcafb3)
(br 178
(pk 7 20 0x14ceb009575def3e30f5c9bf9a4701626bb5649cdb6dce6229f5f96b278eeb24ff1bd2a9a75e4bb330dabab86eef4edb2c33df5c3da4e22c74bdeaabace1cd585b23c92aa3f8e8aa94ab0c58d2cf69bb5d1b2ac7e4344bd4bc4f6acd3090f613cdb14ab77bf68aed1bbb1f8c752305b27cd59aae530f)
(br 145
(pk 9 31 0x11b5655c7a4e190f34c3914c526aaeb8fa210736a6879afe4d73f30c775ed2de53efd9d44f48e8a96ef74976ac8f6e30f6ff6d8f4d7b917b8d24964238c83ab88c55f5e3e51c6e91787529c712719c642c4f2a0e742eb698c6b38ea8c51f4fa490af3438847b55c50ba1762b0d25ab44a3e639489b92bb8ded89e6d3d9f87b6d0f72dd9b4a73d9d4860bfb69d25c79882f9f91ec5119a31d59991e47ed4913d4e91d55c636e262a0b86f8f36ded8b6f74e842ea62a3d6443c7a4aa84ffda99d642aa988387b1155c759aef43b5689077173dddb71e538dbebda8f87e10ef9785c68fa4b157b1a642f530b8cfd0e736d366ade4acb1d21492b3554a736c969d76ad7679878c49238671b3cfc92e39a61a49af34cbe49d6a1763a7344b6b56c462c2aa5588d86d91b1fa688c3bd)
(br 159
(pk 9 30 0x12ed4b5f29d1fa24f39e36da4f21c3ac3295258ec2c307d8e1e1eb2694eb15453b108fdb415d12a52ac1f61a6e6f4bc77851a9afe6d930d9e751ed8e75d646ada44d79130e9d0df2caff39f157acc6f2c748a9d43a4711e070144d64151fa5e4f7991159aac367a5e02b476d70c73f5c9d582393756a5619352c6fd763b6abcc3351fad4d5cabdb79a5e663ccb30eca8e37a9466c76de31e669ee578dde5ec957096896f3d68d67fb8d8eab156d9730a7d62d0abdc3e4961173646fc7477375cf30bafcd991c61d7d594f591aebf278d4da13fdd4e8f83e096c9ce1cc779cbcf6c764f5ade65f9cc0b10bf51d4e4df72ae5b560bf9259727bb129e47448fc7bafcc53eebac85c9545c8662795ac17f71725ae359bd23a247ea5128425a89da0bf18448627bcc925ef3352b2dae352a253735734b486b513f0a6ad4e4be0a94a2e4fb9291cebc7718df1f0f)
(pk 9 31 0x1d44ff211cc5546ad962b0d9eed577a90cab1194cb471d7bbccc7f9d88cab7a9e4f6c51f94caf337188bbe68664ae00f9ac83c1ec91e69e556d91d35adb664e5b259dc97593dec94f2749e65dd471e5b73723ec4f7914d9a0c6dfb608cb1aaa84a5fa8e7547deeef6c9883e1c3d8472fd3a7551dde6227ce71ef350eac97eef4eb653e62f6cda6612aaa4a254e4ae71fb6da951a81f2207bbfccf7fd9ef590f65fbbc087b5649e2add827bf7eb0e216c764314e90c04ea35d94dc9be840afaa4cfb0fc8494f08f20be33565d9e78ca6aac5af31895c1ed28a853eb83d1f614872782787cd3d67c4dd6b37b64e6c2a3e5d0df59551889ec2bdc6cdb4f9fec6cf298c4ce59dc780f612d9374a3e25719bf6f5c2352ab6a3e128d61cece636c3f2c294cac87cbc97e39249ada3b57eb8853aa796aa362dc731a4761071d95ebed93b0db4239ee6de130d567be79af2f36c8fe4a63a68aa3d8e0ba4839ee921fab)))))
(br 178
(pk 8 26 0x97ae66e34bcdb553b25ea6aca6a2a1b3d9a261c38049effb1cc70f0dfb8c49a1ece33e0cc360f8848bd61e7f1f9eec466a7f6d5fe62795e68b8c441e7f7df8dc480813f73e6460df980ed05deddac799d45d718785bbab06da13eac48faec63e3fc38c5ab4fb3189e97748a6db6e15113b77598c8fe0cdb9f3ddc74cdddc6872b911a5e8963a49c2eb582b371b71d31b172e47f0c6db7202345b5b707ead39cc5d73a85d6adc6ce6bdac3bb87a2af70fac777ec75f3956319ed23abcb64dd55b735dd80cfe1403d244f3f8cdeee0924fe6b9fdb4483e07d380b6e8761b2e9f5fbd)
(br 94
(pk 9 27 0x3781d7b2dc63c60fe7de15e64b3e80389e45ac827c8b5e616330b238f36d88a9230abd591892bc8e2d8eef66bad7de559c612bb1c9cd713812ef79b0e8e8c5def36765fc87a07915e485d7988bf27b0a37ed3cb0a5b9ddc0e056bbba9e4f3b55e79c9cdb229ae2feaca0ccb89c964ae3df349283d59d5af472bd1f12b9ae272ac3157bdbd941abcab3a9bf3a5a673420e4fe5c13d1dabbdf8df3abbd9730b2299d3ed25ab9772a825f27a82f351b9e7e6586f82ac9078c12c4825ef1c676f33787bc6f3a389eac81c0ad7b109fafd7539a2d083c4512351b77e14af79da753d8f293855e93e620c0e895ed3a5a755795c8d5b5ab7ae26702505974b2d1a85cc4cc1f1b30a4f7aab275b44c3c7ed8c453173385f44bbd973a8b9492bf570e13c66d58ce33f2cbbd4af9a36aa871d5e497cb40e44849ed64627538cd67bd466cb8fdab6b888b867c72f)
(br 166
(pk 7 29 0x24ec2222ec316caba380bccfeeb6171c37fb60baa97fab30e6e31ff179a8669f2af88311755ef3fb0ae23cd05c5eac9cdeb767179f4c79148227df38fb3ef276d93701f8f85d1d31c9e38debed89c351f44f215d46e66e41f6cdb2ad862784ef5f23db97895c5d3fbacbf64e429d41579993b1c272ac4ae4dcde05cfa13bd5c58dedd1c55b6c97b8fc9ed9ad6482acb1ce991503f7209db7a1)
(br 158
(pk 5 23 0x8a47e4565d9e5b238fa13a1d052f898c6f28e256ad5e3a6c9db90df8e364fe86fb)
(pk 9 28 0x1df9079a1f6d044f47d3be67b6ea3b3d822cfab247d13853db22f49a7976d32bf2e26bd232b26f09a7f88b2789562697ebdaaabc453af78cf773aa6b147a0e3eb88f4b94aed1e86f27a0a9d9734d5eef3b3cea3a3d8fcb0ff371c4dd70bb1c04f42fde9af055e6e5fc051f5ae4a1c170f23e15d5934f409c71ddec3d76f25cb8e5e2083fa9971ebccdb65dea83ed87b4bd9e75719a6234b43a6c7c9799bbcdf2ac82daef47d124d6fa9c1c070f08f1c3fa083fed905e97ebdfa1c0fcdcf24f31e9c7a041e9ce63dacdbd598eaf9fe92adc2f7b4893db8f83e5f85c6c45de0ff30949b98dc6dd65975387b6c6c5e91c7d2ad1bb2712ba9d97c26e4f6dee39edf131e7fa4a0aa8e3f8fe3b07bd63f998c7f367b704ef1294bb84f9f66d86dde4176a79b9eb2cd5b1d5e36961284e9777a9fd5dda136c2a1fcb737c12367b7e60ac7d2d594bba6e6dbd72728331fdb2dd2d59dc8ab2df2e18b56895b83d3eb5923f1106b36d9709c6c4f055ebe445027fb682c29f07a7388a3d2df42ac8de6de147909d8bcda421efb60757cb3c9b48e4bbe3b2e16cb763d1cd59aa739978aab23db12f179efb))))))))))
(br 156
(br 118
(br 145
(pk 9 30 0x2bb83a734fb037f6db45b6dcfecb9b7d1548fa3ced05157bf6602a8ece1e75293e40f614551e35472d11ef384b66e7a21d59a9e3db55a8e5a9cfdf3cbbece7a3fd419d412ef9b037479edfa2efed0ae00ad72f9c7ddaf6cf6cc9435e8ee9fb3d07c5834dbeeacd153180d37c33febd8847e9ba552d5406f44c67a432d6a42e92083634570ca9364f8791fe339041c5a8ecba3ef37ecdf1fbd0a2ea4b77b99ce3a7d2829cf60f46b0d7efbe0371a6ea97a28bdad747d550b8b52142deda7cb4466fa9d1f1ffaea95db71cbcbdb39a7c2faae1ba7d8ff4be85a3e0fe30740a71dce5ce77c151fdb2c073bfb63cd7c31b59de91e10b5c0eb7926bb69e7c60f399af6a6e8a7b61a61f70a4b72d0159c8fc78351f548f616dcce056253838b79b9e60f45cb38d6bdf2d5b59747cc60503368b7e377c069ba7e97563b29c0eabb6e71fec1b4a1b852cb53f1a3f168916c53a3f16ef8b7b54f36b39b4061d00ed475f1b681cd807527180bdf79a3ef6cdb161e5a91e156e4ce3655ef8154f7f0fe8f8bc3ef)
(br 135
(pk 9 32 0x2a9bbb4da29f69abd1e5166bdf1685e2d585aec57fde8a9e767a3ab47a48dad02a757a79f937dfcda2f86eae613cf7c1ddf115a92fb2709566395143d83825a4073186f937d161a7befe0497277f561afa2a78bdbccbc44d355c4607924e78f369ff84a2cf81be7bc559a6f2978f6a88c0e20f29623cc6aa744b294f8e41f3b1b1891aab36acb752bbc5bc9173682ae3ceaffa6e148f6b58a217a6df20d097b6a79841c7e5f66c2e5b2aaaeef53ddf1b5281897956d5bbddff9d52430b8c6a98c74c6c0e0353d9cb347cc6339d81246ab6a73a2c7a72a2917de0147cf7f23d8747a4208e1176ac7fefa48b54f7b69f365b836afc626fe66e8f634c60aef986bd32ea98b02ba6fb48ba53ccc2d3458746ee1390e6738c3e6752ac068f2dc42da02fda7f566ad9c630691a28c2c4351afe05fdc340da53daed8448c175b953b5ed8158fa4f19e40aaa42968ba3545817e31a21529fc47df1e784dcb)
(br 141
(pk 8 30 0x25e7b9fb4f9a2dd6147dffeb47c6aa748a733d65dde9ff70296a3f566ae739b68e6aeae6ebfc7b6a349bd2acc720cb8d1c8ff1f767beac2e151aacc967ad5bdcdf59d281a0d8fb2ee5f31857c9ee3db6ee924f384252157b37cf47eaa359792fb58b22c3a52a5f5251d4ac2b34301af2dd2ac2e21e334d3e0d4bc2ff854f6e48f4d35990a353bda05479875c7b6a7587aff265e6b8d32f6f8b74fb74ab82bfedba3d6aa54b37c1dd58fe6bbdaf045fc497b2f5290d5e0606cbd9d88d12190abda5edab3478147e29e7ebc6aa9f323ded8376d02bac39c5aa85d7f06afe5a237583722f02a3ef48f8177cf8b64bdd018365e67c3)
(pk 9 32 0x25f5777fb655fdd4aebd5abcb468bd4b6847b21a9ea9074da4dd28aaa3b7e557f6cefe84ab5e0363e1596a79dfee4bea43b974a7b1647ddff3e30e6a2c59dbccc62e92fbfc6aba4a9fde51fad948b67b7ab16bd1d7c7ba25e7a92f3e3a90cbfb63b8fa50973cdc967de3448d48b92091f835e92f6bf9ba4dc7f97c59b7d48b2379a9e4ba39ed819b6a54a71f5e137cdb6a36968d2198ced94a73acc1d4b7fc72a97a20a61c347abd8876b4d82235de32362808865a7584f45fd660dd5a3c1aeca50925f7cb4df1fd2c85364b77c34ed8a1b172d21585b6bce60d0ab0e7c0e57872fe8f2dc1f514d22dcaf6988e494b66071175e072d16f4af34dc46e36d766d1ec93481d6aab8486b2f28e7ada6c24cf96b08da16f74bcf62c123b4786bcdd605623d3fbad7daccb704cdc69a5e7f1f968b4db1e180316395abccb47b2f3bb8d8147b515b77408d8be54b54fd83a8e7631afef82331c2a78ffa934a3d2f038d96f5c22a34abbbc6a91bbf7d6a7a26cf77b7855753c0a0767))))
(br 154
(br 143
(pk 9 36 0x11606bbd9062150951f118091ce82eb1a1fcde827521a49171612a9dbaa0d24eac9d8ec86f033275f9b22e08b625a7d3a8164364e14292363e01a922fdcc56eeff963fc2db1db84715155865b880c8e716886f28ff6dbb386fabbfe19ddb8bd145a4878d758958c21bf65fe1bc3c611a97248246db8adff7a55c237fd98539f4df7b6dbb64b73bb9b7617544b39ea831ed23a48ac232c42c3c2f55c0f6888fb3fcfeabe12a659e9f7e7481f4e51c084a91423f4765c3a6137b5ed6018a9472d984ecce14a495d03e739b3e8b125b0823c26f879fd12abaa9ecdc82effdbffe61a69b8d21e410bfcd24426c92696535e47caa1e3fc5846835715916f5ff1dfd79239b9f22dbaa74f86955e8ac8b82ab88b5773a80a2f0f61579a9c750137779bfc835723f9391fdd0ef62cbc5d49ba64a4f9d5842fbbc5c8fa49dec50b2d5db02cea230d6dddcb18b38cf66ff8968bdb716d521ab9d1555cff34555baff9ed785b41acc5740a9ddd3f375db1f808de67364b1ec165d1f22cdfef4a4b2a6af7c6777c422d02ff3364fa19df4917cd319c8c69af713199)
(pk 9 34 0x44cd6a56c9fe77f99190cd303884293ab154ad935ea8fd88f6ffbdcd27326b8f55d0e2b3b6e86ace0335cd926652c0a4763bd9a93bb97b9ac1534c252dd4601d2ad658fcf3ef81beec6d4fdfa399711d523c7c08c5b3a75628b9dd8b9fc872ddf1fbbdc56abf8b10b31554480e940f0e0d87b16d1ad573fefa8353a1cb73fcc4fe9947c35b3ae2aa4f9869a60351a3e1f04b543b2755c86e2693fa7de6a96b99c7e368f90a6883d665b92391fa8a39b94a2472a1611ae25bc585f4b1069569054949bf9923ccb27118def41a5dccbdc7a294ff1abade82e12077ec697305cc4d3873a9fff31eccbb1d9f8b6c2ab8f5e66c87b31fe2b7fd707f1b2c5ebfd0e734f8a717c41b7468b4f6831a4deb3d701b08ff366e9fc1f7ecbf4e8db0bdfceabbe9668a6baf))
(br 158
(br 106
(br 136
(pk 5 19 0x91dbec5b455f3bfe7770963cfe91c228e9815ba48fb7710d0747d)
(br 240
(pk 6 25 0x1df85f3d31bb669a74823554775e2dfe755c83b52f156b5ba51f08cc7d218ecab1d38f15c5856726716c3b45bf6ba68a884d319aaea3adc863608a7d1c8accedd48f37)
(br 145
(pk 9 35 0x1ee9affe5bb2ebda7c7d3f94e763ebcc79177bf0f4871724bf62a759e68a1617048853ea776bdaae2aea8ecfca3fec7d21b8edc64a6d0bc0bcc5089dedf8b3dd1e9d2de8e09760fcfef64bf69f1928efcec2fa48ab7b4eabeb8ab1e45d3c38c551c8f62ec8732116d28edc9b5478f761985e0ef58f7dba73b883a6b955c0c315ddf6bb62d9ee2aeed82bb640a43a3be736f25c46b90eaae32597738b6e2dbb6ab90e588a894e2434562d2ee1c4526f7bd1cbed3aec9d11b14ab45eab94a49ad5652b8a4d7574a5dd76c257bedf397bf7347d9d9ae527ce102b8e9a73b141d7fc7d45523bcb7248ef29772d47fb923cd6cf3bb91724698447e14569cb4d27a45c922f3b0fdbb4991c691f5705f3a4b4e1ad749add88c9ae4716c5ba2c53e66e0ba4b7f31676ff8058b55b3c4ddb7454d34b6131789569953f96786c797dd1d74c863e94a434ff2ac8bdff28eec43129b43a36eab39f912d7f9eefc9addde7d81d3080aec871625a9e2fc8b64dc687235cc5b2e1a55a73a5dd329bc7c8a0df4767)
(pk 8 30 0x48e6a1bd1f60bda84d315b747d3891a4762876780c7e2d3679da670e5e4fe9ac14c4d2777765d2bedf38fa4336e8b920e8ee6e459593a76b726bc2379e587debc57bb11a8e45e432be75ff30bd0177989270ef5d699d0e579b9f18bcd5c4ebd794f9a43573885571b7ecbf019a6ef22d6cb1e431a3b0cd62b3cc78ede7747b0e61e3af54329317aeb16cd34d6e29f3ff5e3f6d22c5b36016e9a6d7525ff1f8d8691655b9afbf231119eb4b3f5c9399d2c970eefc3baf68809761be6b22cdb75c4d155ccec32f1bae2abb69ee123c22c6f147e17fc47e4037bc8e09568fc11975491cc94fd843849396a477fd5e69bbe9ce32f1586f6733))))
(br 90
(br 145
(pk 8 29 0x4962fe3bf2e9bb4a8c7ff5af72dd8e91786c8e8fb05ff23b171f3bb59bdc721fb191a7391f971dc90c7688d259719c54423baa47e7afc3b5fcfaf608deb986f97b621aa75542d4aec37ad44a54fe9f55c63b4aa6d05dd88afcfe20d572d4fc7835a627e3ed57ae085dfec55a488e1c2dd22afcab960a46beda52ab968faaab348e1bc411410a3d7e689fc2eaacb9cd1f6d52bb06cb67af61789255bd433e712f8a2a341f46852e2f20d55c785ff9494b23052974a423ee9bf8ba2151eae0d9f3f63f52931bd83557aa0d1998ed17e5562438bedaf42e88b68edb2e393fa95ee9f7ec7e0965bb1b25a8bcb3f8fcda2d524a445b65afd1521eae1751f8dc17892545d85896e7de689dd3e1)
(pk 9 33 0x259a566abf96d4917f4a4eeecf7792dfc865a2b5798d23a2bb21485c9fbdbfe23015bb8b648efddddc45585e3fd39e4898a564b5bacd571e70ed1fe12f7b13cb2969999e4357a8f10bb44867fb194d78ee5c385627de9fcff96ff8c6bde5575ed1e8905eef7ed0e7754f2027e3d2196a7cd845572d37705e6937c56aaa7678dcbcaf551e9b15c9a784f3b45f846f417cf4d35e21778b55e367e3daa119f3e7aa86bbf6d3f628f5ebf4bc2eb9bbdb5be1759e5aa569bb2ccab2d77abded8f38d2ddfcc23d557636978e7dedaaf049fe7394e1bdeabd0c76ab8d8efc9548c77670e27eaacc669d04b6a5e779b2d2b3f60267afd4a07c89be2bdd06b855457c448f840fbfaae695d31d8e67cc3cbe493b8a9256e43399695e5631aaeab1e3b16e5d47954cc1a77f240a6aa1954ad4af4051d22b47ed1db14b4d32f1df78abbfb14179697e14aaa9cf5ff15acf8b1d7))
(pk 7 26 0x3d2470df6b82054bcd7112fff13b2def91cce77704a7d65e081d559fb7955e7cd70dfdeeb2fcd72d9f5ac2cffad7b927cd7f2a39ddd2d267d8c5ec62adffb252af1e6b828d1fe5afcc8a2d28f04e473b32d65627c5598fc8ad2c063eacd2fe212b72afdb8d79ac6f448ef6a5ee8eb6ec1799ebf6cf198e5b74bd255e8f4f8ac0ad1)))
(br 84
(pk 0 0 0x0)
(br 106
(br 174
(br 179
(pk 9 32 0xa726b790f0d2ae0f7f29c45ed34a97eef1f4a4b2f086a032fce617cdf3134aae230e0d5397b963bf7f3496bffea25f9710d51cb6a4f25a20cb721c8d3e1a7f6ca5445e82d0f63af5c58aab9a73a1aa59b03ce61a5a620e7ce232d5ec230f0cda40e3e9ff9add9ae88cd364e7773b10a83795ecd29d0d0275c5acb4e9a58e94ef4352a996caac71978a2207839cf5679ef8ab4b47f1573bf6054cbe717488a073b34af62affef5014e66e934e4e3d5b92a29f27772e73e94947347c7307da73d34ae73a51f0a7897e074c8ff3f74e733d5efccbe5f82eac2e92cd347dccec0aefc01efb55d1c7b0529bb2775388d3144de94b997e53839d869e8ee4c54df2e8fc59160a43541f12e95c5e6caddff2e73e94752526e45e7b1ee4e7fd1f4f9da6e995cfe4997537807c552932f9da9c2da1ae8fdf0bf75a3746bc2363938eade4035edccb71929d8e60aeff7c1)
(pk 9 27 0x6b812d2ad03c8ceee3e8dbbe317f24e78c57ad218de8d2dc616332ab956762fcb54ca2affaaeaa5ac46c76626985f0d16de557078fc857f8ecde08e4b986fac1af2f4b7827918b558608da833fcec233b7edae5a211b47c6a68cc96e77e941c087575c5b6ba69c907b0b8941b0ae931906740f615aabb271f4292acef563303c232d10b5d34d571a365ff948de07da9885f55c6a914687b3a9b23db1cdc6267847fe283dc149a926ea95252a4e4a70f53a55de734595602336ca1c152378e74f85ff20a17783bf62a90f1a1981a1d571083568e4a4a1e87f962d291e8cc0f1ab73641e325054e6ca54181f4a47d78e7d581e1a4a69b290f3fcea3d90ce69d292e14385d2a5faa5de0781d29e4ab11e78920faffd90542906ba87da0d7b21675c51c88e7f29f10e13d678f5856954cce3ab128341c07ef905e5de0abbe0f372cff9546b5c7b79137c36a332dc0e3f1bf5))
(br 176
(pk 0 0 0x0)
(br 170
(pk 9 27 0x1085aee824b5da5590c1375fd2f0ab214b4bd5ee369084a9dc96cdde4a1db4968b69625374378bd1c76efc410d3484aa3ce72952f0e987b5c08b4b045fa5f33bb54f67586c42978baae129af5e765a1ede6ab92835559c2570bc5fb86745fb88d5522a6eb9c62b4b1d413da5b68a40f123abdcbfbad70bbfea0d677e2d92753889ec2ae8be497b39a8128d8c62c1788cddea81ee6f2f5a5ba0817d73be645bf194e6dcc6693da64b797bb55d2c3d88d2f68cf8baf3dc557f91783c8555d2cb522a0a65b64754a7d99c6847db1bfeda45d78d825322d8467c63d5eba59a8355e996d72faac14a58da646aaff3358db8baf765dba17993b6fa1c8565ce6eb0be238dd4a5526da70ffeb2f0ddd5239f47c87bab93241da6c6efa2152a9a75616d4e43bb652f273338d968082a9783905a23165f9e0bf758d41d9737cfe626ee0965217d3bb4393af765e1530bf47caae0197e6c97bb18e6b538794e3182a3c58ca4f65bb56236d48ef71d41cce6df29ac681ecb60945aa90ceabd9bb9a5573182daae673ac145bfd9e17d3b6a1a772c6935e65574b1b79af05)
(pk 8 28 0x14b72452b21805287477b97b4eb275d23a68a8b6efdb9378611aab4d63a614a455ad4a2de6e992abd02a5e3312aae0a41c96ea38a7e8e096d632777e129d95614aaec4ea3ae2b742b0503ce701499128de87410e871d1d3adbc408f89cc360dac97358e3822e11bb1a8f406234e90c250be0a4b330d3b65e25ec505f12a59bbf18f55634bb5ad525f5703eacc2197f64d90548b05418520aa5e0f31d354d6bb69bf935600d4e7a36c2410943a5e0aa8e1a0a9b81786a742fa5e14aafc769150fac5e4ec6d576e4ea6f2a6a9f7e822e199a9c5ab9607f442b5061a14b2711ff74ddd4d93a82ad02514823e29ac290781bbcff0faed0e9f37753b6e42d2cb1a8cc3e8d4541a0a0a72738dddcb755c149b06a290718cc82ef52f796316e3b5ee5b1d1caae7a074bcab79cf))))
(pk 8 22 0x3c57a129fdc5229631cae75a84a558ac86d90dbd8720a62613330a358cd0e751b15a7436ae1d4978a43cf44d957c8f762f1a872f6ddc07ab80bb752f7c37c7c2d0f9acf42082a6b0a50a6e923e7d3decdea5cf47029827202edc560a7be9bed164b8420f696aaef440a70b19b435b20567a947e5a7b3a07d54bd67c40fa635986a2fe21487d717f9d954dbc8c95358fddad4a528ffb9dc68e799b3d3887d4e759c93596ce3b43ccfa43592f152edde49bfa22ade70f0e29ac3cc4fe0fa27cd66f70574fb04a9c72dbc7cf3df1eb14040f622e71d918b6809ff2fe3))))))
(br 102
(br 174
(br 106
(br 145
(pk 9 28 0x3adae3fe584a631ec0df4faf2a85bd11ed5724f4e7f33348ff8769561298c7b797ffd5590a7fd84a35b719bcbd47b7a2178343c7f92618c675eaf0927ca2c8807facb198681f26f67fdab5a55c34d86c9637be1bcff07a3f34c37919bb07b507aeab8d82f3fdb777c5d30fede8e39d60f356a67f1fcdd50ebefb1f5d241b857b3fd2a0e3d1a75646db963a6da4af69532f9fc5d7a32fe16b8f6d924ea3b991ae9cc62e8c95f7e6daabbe6f96a681c1b1744622e6f4ff1e5570dbda4a9dff2b96bbbeaa5a9a0711ef2487a54fc1aa70dbcabbde5948ce59df616dc2979177f6f53be6d34ff30cfc39c7d71dfd776bd9d6f53e2e993be963bc73bcef173ae48e70b3af64179510afe0bfedee1be592665dfc2617a5ab148d665f2d3f19b6769b5fb1f5fe7905c2f7b9473935c8d736a14a670c7ef56c7079ed5265d6da0d1fa453d63af7e0f9431f32742cc3df3d6d619e8a6fab7905cdf4e6d18c6a16aaa3a59e93733356b4ecf3354e618958e55ef9103)
(pk 8 26 0x19e1ded63d511ebcfbbd6a1bf2957ed571af16b53d7ef081d24c561d5ab2e645975349f1ede4149ae37d06f3ab01cd8f73c7ff5966d7a9fda29935d8e614bef82a199ea5eaf0d84eabd9a58eb14df77db45d67a6bb30f91fe0eac9271ffd4c2d116cc8d5bfab2cf03d39a8cf73552d1ecd29a92c753927110d6b2f5156667a7e1e4f4d5e3aafaf3e922ebbefd82f3446aded647e6bcb3bec36acf384505edca3ef2fdcd63441ddecf7af584ae06538abf589ff2b53ae9c7b1b6f3df3190e59168fbf92c0c5ad1c279766928e1ac9d841c7eaa03f2ceaf2d74ec0e5d351c93ad1fa6aa8d9e8eb984b5fc49eb224bc52b265fc7435cf1feb54dd842854e0601855e985abef0f))
(br 170
(pk 8 24 0x327598c86f4504827e0c82c82064d6195a0c9b327ab9ff08d554069dd576ac9d777c2230efe4ea1481b9b673023786ff44370aa55937cc304fe031fe6d56691567f8daacacb07b41c2413b8d9fcea149a46aaaec068daac0b0ff0359ba4253b068b9d63203827f068112b8d55535e38618b1b730193587aae69556ae941b9e010880c7f84ecfe697fc6a6175ad4ca554aab349908654ab017254dc05c5a0a195542c290ef374c86f04ea3516a34eb53a1617dae8b559d4a6959645a57ce4e791ba926fb703705f0d4d7b8e4ba4294cad522a57d11fb1dab6dc95c6bc5b3cd11f8db0956034cb1d5913daba507)
(pk 9 38 0x65159b9f535229ddc25490ee196e5a10968347d8e55bdcea490d55cab6429239c7e3e9b3376dc0a8f8e7270d344bc37f0ba44c26e0a2433352ae780835d8331a3220e12d3d1bdb211cecab6df1ceb160d2784f0710c239853e27a2c6a7f0b60b5d9e9b96e7f3bda7f81c82f49b9bc698629d5877059ee06e3c5a74f601cf62c3c77f597912d24d90302959aa792304053482222adea69fc23a2c721e12a3f5230dd80db58461cbd59a29a0735c3c4d3531868fd552aeb3980c04ec8bd761bd1cc9e6da6b566940ce1fa8f516d73f8f608fe5ea33008eae7090c7d55a6e4b6347e0aa9056ecf6c8221eac9a6f519b5d554567b667c45956f42ef539116f47d3a9b64331838f49e1ea7f11c669f5554886f6582a77344d8b61045ea23a7fc8eb45d4ce70d4dc4f4cc90f47f0532021bc0c6a1579394943c3527993aabf823bb6cb6e63c73271563411dd69ce8fa94052e835acdb3fbcb3c7a66d7d5867d1)))
(br 180
(br 134
(pk 9 27 0xd41e21aad541d3b319baf55e929f13e45d600d0cf4c59f7a2559d8f56e04021e079abdd540f628f4082f3456b31a74229a636f09ccb77ec143b4b0ebab3cabc60d49eaa9243978d01e068c6da8dd627f78a31d6f6c6c450c6e10350c373f7ea05015d7ba958275b746d2d35e8a5441ef26810f00829d52f57d4897b44ba402dd1b72f07d353751bbcdd730d4de02c100ae90db55a18efc9f853e6ebaf7c227ad5734c1f77b746a3fc29a96da34dd746aabde17a25328cfcd227987746a28dde1170c93add9d72c0cebf51db08101b8d16e5e3baf369d6a3c20fa24052f028d55e9def92f28a34f44f0281d923d7606f58125f0b688ab4d779ed48340d0ba8f0836aacd0a4bc160d9d2081835a6758be75c936a8eae5324bb36cd24cb1374b1a0477fac34fc3c9a09d25ea4f77cd8384ebce2d9e8d4ed4fba55c35af55079e88cc2c614a477fcd2969a219a32442ba9853b2a6298ce704951bd564b07cfd189fab)
(br 118
(pk 9 34 0x67f7efabdab2e91c89e9f03c1d6dfe74b35c8eff2555b0bb834453bec6430947bda9ab5cf774f86e045f6d6e3db0dd05b74dc72379beeb3441e559ae4ce0ecfb0372adf390d418e2f1ef3e979a23913dab03b04866b979c350baa806bd2a226df97d041d8b0d12adab1a8b13db46a97b6fe88dd4bc68d98d2a5d267c33dcf78b924106f0fddf515fdf7a277cf55fba291ee821140476436296e9bae0f1a3d559bbea045f53d353bf2f3d82eab5210a088386543a5da6ad47a857ec82d135cd8db279df71b39df54b753a767a27bd16d086541c0dde8b75535e0d5485c1d6eafb128d4e3924b6df506a0ad5fc61f527e58fddf36dc6367a1e30879b69f38deabd7d8b792f533810074d3fc6d542e6a1eefcbc5537a555e41a98b1151b87a13be4b0387a4a08e40eca8457a81f5207b449668ee9ae1b5ec320b68d98d86af779d4352f77d9c1bab05)
(br 166
(pk 9 36 0x1403015e83c6fa94fa65c61ef1a08def7214689aea7bceb01f7c7a11ed763d36694d03c43eb4ca16d747e95415aa3e7302c05f4552417a4d6724dcde3d3675cf9266d503d253409520f061eb0e87aa4e67b6dd2054af7cddd0b4d3d1f8bea4e4a73a9ccdd285a74de07b44046d32760e10a1e4ec9cf05b3d0d4e87953253285809d9cc0ae301cbcf44c3d6033f94568b657b3190d6a99493d47cec0a6a5486fa87aaac2ab94db4ed1f65d2a2a48d40a71a1cfb1daf0f71a03b52403c655efbd49e1e8f5b47e697efd155cab3414fe76cf1b12b974bbc1ee372523eefcd6017be379cdc6761b04036b3275b8c99c5f864f8e35b8af42bf623e89c61c6b797a8ac75d603039ea0876a90c6a05618d02cc6b32e90a44fd580a37566fa554a5e6bdb3e0bf676a977d34fe14ed1b553d3df8c05391a9abc33a8054ee11ca16369947cfecf4d718d96d67a09fcb971bd36d371901742af2765e3a829d59bc4f2243c550f67a54dd29794e6a76366ee9a1156b02a169947cf41caff5029e37ab0c0ee9b406496df73be6a77f3cd1daa9ac4d6ea3203c0c09043386afa3)
(br 136
(pk 0 0 0x0)
(br 98
(pk 5 6 0x1ccafcf68814050f79cc26f07345f440e6d2a894d02c1)
(br 176
(pk 4 13 0xd5950b3d466911aae354b018d80a5eaf)
(br 151
(pk 7 23 0x10b5cdf10c4a352140acf22c69e7b6b14473a6d4d0f02f051be9d1668bdb39a8a4ea57273ce67c2c4f7250721747df47c57b14feddcf7b69acddd847b21a69378c3530a6936bceef71ed3a432acd74d7183e4764ed30e79ee357ed36b0b8cd935d18d04f2ad46c75e605a3e68b0b4e649967bb3d6ad57)
(br 158
(pk 7 23 0x1b0067fa382694c9e9046bcc6a8fe16ea2ca3dacf2093a7eed57349d6372f5d664d6f6c7ef9d563b14832828b051d697aedd06a6b191a346030245865058c415559b29c3ab115826bcd6cf950ab1bea322c5ddb5d0152e473c2d363a51eaca33927fcc8b96cfd7599abdd34557af)
(pk 9 29 0x1a10f1add07cef030c9a2418594c7243eb00706543f755b50b3447e1929f5fba6441db8d9566883d4f466bcd084ab36c7e5302c1a0aef45a241a32369922fdb368fca6e6a30208ae4e435589ef380b1dfa083fdb6dc9f02aac7e4d63202d0c4f0dc0e9c886d720d4113c19282f9aded9a24107cd34c8272e5f1f8652a27bce0d0f8dea7687746298c271fa475b75ce620c179a2dc90a350381e0a350b0cf5a7532a7f704e037363537011f864d113cfe3790c7205a6b1c5e6b92a022139ae72582bbdb91a6bda8e46f0c993a1bdc6b160858bae5355d321280c1b3ada9a752641c46026dc2571a9cd4fee689f90c1bdb84eab4ad19d60ae1d6db5582a2d2a6bcd3a89e1572a7235fac3e41a30db36ba436c1409ffd1c22aa59d5baf313c77d7018ff36351faae5305c2ed9dd4e2eeb4ea594e274d55de7af8420d8e9fe3b8fdd66955cd33a80ca6b71fe050950caad127384e054a101bcd373c85af)))))))))
(br 186
(br 134
(pk 8 27 0x438421071473fcdd6a37bda2b698484c3240ee38fd3a6da73f987f63d94b129606077bc03ee7bf04ea050120905df857b1ec36cd4dc917a0be3f1beb297bec71b7a9ad0a947734a5837038d5de924ba363a18f5d47a0a1bdfc3d9fc087829c0c1c623b1386096bbcea05017303da9e7d81f372278c85bfad6f5de02efcf810c3e8e21cfafb15d3cea377c4e9ce51baad67336c9f3e904f67f63c8a105e9120fd63500c0b2aef7ecfe37ad5ea0268fb6224bdbd0f97836ec0e4327ead7806419516d4eb583cc74fbdb53a54f47a75961b92bfb1edabd44d0dc081bcbc06ef6bca5352bd07be1177dedbf8a285fdb7783efdad67be84db3f8dee64f)
(br 158
(pk 8 23 0xdf733fc5a4520c49cdedb1c06b42e64e8968847ade67b6a348b6a64e0345e4f9b16b5e834b7a2af3e833735c6cc612b7405de0be6b374f76851249d4736d35b6cf8293ed3712f5cfe0357ae9a2af73c55f6fd448a2af1db2ffa5dc5b468b7a6d638ef359470537196acaa5a02d71fcd8fef5352c7e036d00ad4feffaaefd8072d322ad3a6c643663bd6ad25ed8fd2eed8738bd09abf73569a034b0cb6aedcdcaa2775f69ef2c77ed990473feb40e088b82997ed376ac06034a4f93faeda9d61af33)
(br 118
(pk 9 24 0x4e634b1b104db68f5d9041ce6923da2bbc9e616bf7cce4bb82fdd0f4ff56a4072dc356963a09fc76f62cc74d4177c2f9fe7ca92ac582b83e4ff7ced2f05fc62ae9a1f8388cb609d72cef911ebb3435e6845f3f913ed8f4084f9787d679b9c6419ad13f65a8185f4d6d4dc5bc6b9c6bab1aed27a7f117eebddeec3ff180cf7566aeae5a3b96b56d1a17b62dc54d8f609ee45609c6ff8477e134dff36c6cef82a28859a0305e68befc6a62d53d8ee5e4559ccc3663c149f535c14c725935eb1e7d9bba109cd53e9151525c11b697fba5225fc0dd526db747e0eef135df9f6433a98c276700ccfab2094af4fe6ad9c1be69d81ea82fee559571b33c55df419c63d8ee36c296670203b694b8e2d9b67f6ad41adc2d3b7b84a369b3ec0eda13a456ea5dc1bfa8b5b435f354aae338b683610b8b68a8ee7b125bbdc5bdf979ab925066ade829153d113f8d397b8dde2955669e80d4e0aeef8236cfe043eb3b57370f)
(br 166
(br 104
(pk 5 15 0x1d5b403cf399dbd57b0a5ef57ec0e7b7ab377be36a9)
(br 82
(pk 6 15 0x36e45346a8d5f3a3e3e8ee6311f55d58de559ab351f71ce3750d47707b1c7d3a93c0f2ac7705e751bc4fef9edcdc9b811eb68fc86a572989ef51b19)
(br 84
(pk 5 13 0x66853a8758f9b0de0e19d5ce3c9c42b18fc37df27cd41393dea1d)
(br 170
(pk 5 17 0x156c709c772dc5584e9697875521e07c1014c877533fb8c33938da6b)
(pk 9 36 0x10c3a073ebf677755c32d5847f1dc62dd5879ab319d98bce916ea63d2aeb74b411903e2ad93566611f19318892d9f66f118794c5a66859ab035579b8d2a22c297abdd63547db20af8e57defd17876c665bb0be78a83207d1082efd338ebdf98ced2c1cd593d8ad0832ab09c96dbee00227917b293b239cc5e6377fa13e864279b819a38fc2731b42ab90aaaeb6ca58cd5ef79ae831dc07d170f556da0d1f4e73b317a6b1dcab09ea43722dd588b0b1537a0d47106b9775efcff3b079566afdd3e8a9ddcda20dabd356eee53114bd32c2c5106b4f9d83dee63ac2ab9f63ba4509c8fcd7467507a915a47eab88cd599af67cf5437cf869ce850a657b0716c3563c7629fe7603e7db1d560b9560741fab7acbb81ec5ed08e37a2ab31fb8b73b90c0635b8ea2b3d2c2e978887bf633519d81da115d9f6a901219f40f638b7d1529cd5e435efc77279de57b08744e4fb3fc8607079de6f13e2a1687d07bd26aacdbc700bb1d3218ee13a58c81e3eafb16c862ba9cecf0c8cdd410c0eda765a7f9f4c6139d742196ac74e6f93810cfc5ec66f1a85bf8bc8e719c742c057bf48a769ac639b9544ec52ac9bee7b93cc707a0c773a9b)))))
(pk 9 30 0x64eb56e82e040a9a750f1db55cf6531f86dfb838b6689a5153ad2a0268a473aa8d6ec717387cf92c9e10aaa963f55cdced09d7b71a67270be9b93ed6a1294d2384e8aaae17c6c51b4d162155d8a559da8a5b9ec4b42cdd708bddc75b04ff9b626f475406352ddfc51839ba5b98edd070dd181fee13c116cea22deef440bc9ca6750be363fd4e8b02bbd359293a84aab9ee58170fe306f096f3e30817f13e451a434879ec0a3b96e173981c9bf1bac76dee27cbc019d61ef74cc15ce17c6a6ebf94ceae309c0bab00c9b89e8b3617c15c1f256691604d14bc3fe34f9c6fe2545f6d5a96a67566d69f6c8b1df9d8eec555d0534253da24759eea825e34e916ea079b04bab2a5fca6459fb1cd19ac2a8d535577fe2d153ab1cff36c7fbf8fe4f050b14f61293e0a1069735eb8559bc74257a76acd13494ebc6922cb5823f4d095deed7dd13c1c6c7b3fa5a6bcf1338e02531ddc60387a5a6b19)))))
(br 166
(pk 0 0 0x0)
(br 204
(br 86
(pk 0 0 0x0)
(br 178
(pk 5 16 0xb53ab51b6ebd14af4ab0f1ee7a2c5b4d6ef26bd755d35ea33)
(pk 9 33 0x3dde3bad594ea544f11663a0a8fc3dc6f491dfc4f15955a7d0d6a6b15955821ad55a2ad94d6f4a96dc2565fb01cac130b1cda86a6cf095d74c0f7b2c4107bd77b8d669f45b18ed0448e71a188c14e7344d28b64e02ab00bf8f6584e1b6367a5e27fa2294ebbaa99251de7ec74df62a14b47fcb09d2a02ba63fc14733510ab210b2cb5de1e033f9a42175cfe21da28e1f2f20aaf19b67f7c034b07dde7f239cc6fdbfe97aa8db8ccc0b5fe0347398d32ba6138d2851aa6b556d0a4835903dfc5aab3e2ad8a7fcb2b26377aacbd9e6c660b0829af080bdef9c9686173169f71a831dc1cc134c476d4ca5e6c826757155b5deb33b31d55154c98ce704d904cfd4055053ef5ead742d16ab82af54859fb150a6135efa7541b680a642705e7603085d66ff1bd59e417a52b98ef5a83459e879b2ab0cbc674602f1d4ee69a4548ec51a855e38ab3bbfcb3da0b78e0b20bb36f34c96e321b3d0df1bac5537052a31f8cdb77c7d01aaeda354be94360de3e3aef84e0ab4a4959e1bf5198f6586535a8e6842d16fd85c444bd73f8a11fdbe6bca816eb22f3de7df1feacbb549b71bd55764a54e33af)))
(pk 9 32 0xefee990198faecf4e84e02f4417a66aa1bab832a6914c7f9c29a3105138e3b6309dea028feeb566e98dea2398e3ddec5fa201655a4d061e1355f41fce0e25dc6f4ca5e53075b4ab57d1a493f161483c0f7d808e6e8313f875703a18a33697b276d36bd71abc0b10d56531543b2027513c1e637a2f57f029823cef462c4f079e8cfb03c1d248b079564336c4fc7d091f18dab4fb1db7a5497adac334123e9f611d7dbd0cb56af038287bab208ab46f76e68ea0a9883b70bc83573f8f67d9b7e71350ca0e8d243c51bd36fab9f00abd4144b1f562bb2280f5e1ea18068cd80b27d644308e6889e0f75aae08feae302c55bd6b26304793ed8283eb39eba5f47358e68222db78214803829a689939a2aba6abdd697fbb75a1175ce3526414dd41ac89e20d1808da45028c88299a36d932821d208820bb705907d1071b73e109d42732783ab069dd07518ee2da50a7c3c147dd4c838d52f6bb8d2aaf559df8b63747779dcd3ea755ca61c5feda742aaac0b36fe6ecd7df3ad123d0f05e394f96b5a7357a65ae2daae3d4c96a745b367b7169adea332b))))))
(br 178
(pk 0 0 0x0)
(br 174
(br 72
(br 158
(br 180
(pk 8 31 0x47c3496d589379f33095e3ed9eab866ab6ba6930813b8ab12bd386655cabf1785f999894d574e9a43302cf53906551ce777d8fc77162ad8516fd8080c6d9ea72fe493e1f82ba48db29104dfae637d837a5dcee1dc95ccc9f18c16c88a1bf723945aa84623e7412318cb1b1579eaa7777e7fced262ad5d1ac9576c239462f6519bc831fa526988c23bdd6b5f6f1cef355a2a697cfc411a08c5053e214570aaeaa36696bb3cec827f46b255db39847c9c8b63)
(pk 9 26 0x528ce2a3ea8364e634d623d95011ebb8b34402a8ee78141e753e2cc6eb7edb951e6e6f1e87f8bd73458e6ba9f3ecf4b4d71f31f564917ef58524ada760319c11ab552d923e9e8f535b46e2aa8eae98c7938674193e6f798e79e861860935e80c58cc7d1ddd0c9747018da73b3db2394dc3722cc6336d019db3d93ad46f75fb937bec7ff53acd762c21dda6023f01b68d9af359e35dff53d84ee9d6ba3f7631459f437b6c313fe5f68acf8975e6b18a7f3d7794c067f80b11ca9d9f2c7697ea1dc2562bad2cefd24a473bd4ed7d8b45ac53d19bfeaba2daea54ee3e8eee3ec545d35f9f9bc2a871ce48ba78fe9abd94d577ec8b96a71faabae4825038217f843ece88d4eaaff941cb2d6d3bd5d18235f67f21a592bb1c06210ef84a69d349db5d3fe7e55f56631f789572ae04966d3ec0682951f97e75f1198b6ff8e4c643459e7638c819d1b14d7a83a77dc115d5928471c8644d763b1dfa2f83c4c9d76c23bdce6960dd9fab0d5a5d06699179b67ae34a4bf01b0bc73bd58e8636ab))
(br 154
(pk 7 15 0xa3ef86c3d2cee3d935ff096e614b119a4eaff268476bbbb8d7960e215df4d3aa8cb60832757a23e32827d309fc9a332492a51d71f0154bfea51dc23a8fe6951ba0c1fc7d048fc92fce636a391f233aa8d4aa9d9168d9fe3d920f8b)
(br 134
(pk 8 27 0x1b414db4b7796e107707790f4fd18473d68e1fd48faa0cb5c716b86543ebb1b4d492a4c792f5f31268c07953b51f56539476a0537cc352f771ae7ccf38da7d37d1141e112b47ab4fa8e693bb9d47b64ef36d1cec9ea356f223c3460a8ee615a793bba831dd52639224eafcf8877e1974a3646f029da948c9352e62a6fb52b560e7acb5221102a71d5376fb569224bfd4bb3461198c76c41b147b4d3b1dc6fc9b47b791b5db3fd41a1bd)
(br 118
(pk 8 19 0xeb36879e5e899a5437e8f4a19828871f3273a9db68eef352194caaad93bbc7d77cfe0f4d8203d07bea0c669a6c19833f47c9ddcff4dc419fcb54bb5ae4b0f7a16e079b3fddef295719677e0b1803aa48994f59b7e8f98098c6c0b398c445f23952a8f248fb69e6eee073b4dcb702d9397daac7d507ab01ee95ea839f54b2703c1cc66bf7c7afd84bc815824a80f7815d5bdcff1677cab5aa95473a8eef3f5)
(br 179
(pk 8 25 0x6d905afab04a6b5ed73aa4351ff5c7e03e6f358248fc179c24b01e0fec854fa9dee1726aa39d4353de1349df8217279e3e5bfa97382be89e7fe47d5203951df378e5ab010540f8e61411dead4ea9d93cb673ceb22cfa8f88441c2ecc26a9d01998ef9da831f4eb850e070d43d3ac9cd34a03c620e0570a1cefc1295b51ab832c3ff2aee7675010b6d41f9e67c594e660a14e667fae99ddc7d1ec774b0ee2f82fd5c7efcfab5784d7695496f100e9bc101b641e9d3619b0be73ab880e7b1dc1500f0482663603e4cf1b0f00bb32722c148541715a0796888ef3e942ae83d5bd)
(pk 9 36 0x2576318ce9a7c2da0d9eaaa7175573480ca6a91b4381e483704a6079641059d47a364c6eee4738b6ff96e4ae3d0329ae9a08e4d145a5557016ba5a0910a7d0eaa5f6f71ca7f263d4984f729a0c533d439dc9661d72d6527774547e7a0755984f50f37308f2436528b3cf1c305572d71d5482b4d7094fc90966fd58ee5a68a7d1607d88543cd49258e12981d04c6aa3f0f2598c1641cf2abcb3c85838ce69d49ac7e16fcf7cef96b35cf97a263f10ef572d318cca69aaa5b81fd445c1049567576461d5ebc986546a0f4dc03b1ed555fb459ea1c1e333f1e855ea63a74429b82ac2b4ed37271ecd7638fa752ac86231fbbd5725a9bf6223649c066983fd725c93ae1015cb596d74a61dea9a66955c463643923d8de719acea1e6b968d8fc725b95675761dc7ab53a5f9a649cef3c2d725e825698cd35cd31c5b2c1c5ac25ba1c0b239ca603679d53a76c701cd8fcabef823318496e559d46ddff527cc4d137cbf43b3f27a5))))))
(br 90
(br 158
(br 228
(pk 8 26 0x494a808832ddff298fdb46d548624cb1bc54d308ff0f3e0d1948a21aac96a53abd728d57c94e623158c77712ac8784633221ed10c64191a9a6bd5069f8ab268c9b331ab1b2d963f4dcf0177319df8836796e876af1c4b55aae149ae7d67a6eaaa525ead3e3bbc8b708b24c6d66ba742fbcaabb309565a9a3baa9da9e51b68cc7eab8d3153af2abaabfe55c936c4946491dc6bc8d72ff2d963faed8eef25aaacb974e5984de894c9dc7c2ac6a4a8c0d77f41ac938e764e73e83486f73b8abb594663b6b2e9f7799c7cf9fc88a792ac8bd3a1aba6768a8eff1cb47de230c96296b1c1)
(pk 9 31 0x8741199880a739fd46068f4f17d197ea70151d6b11539c239a10f8d8361ca3cf347597cde05037bdf9ddab0471494a7d31eed94a0a782d747d9fe8c766c3f9985f31bd1d81114454a0d01aceee5f54749d0d8a879e8d3a777cf35cba4b716c6cd7219936a9d9ae443e5f1ae7f11aa6d2ca5218e47bcbec6771f8f46e1c76319f73c19867546aa3a3f67b97dddca386a9e7772f98c454b5efd547eaeeb58b677e292b5ca256a2304528ccee024351be70d068a862a3e8c676492b87706f319de94523bbddb10f2c7d1dde4eae6e0df4e5285e11d54feb5863a5519dc379f5cbe8a8ff8811be77a99331f85be214b562ae770947f84d24f9b0ce5aed98ac677e40f39bdfc04df3b8f47e36b5bbdab37d3e960ee366fc2055efdcbe77e4379f47fc765e3e518ba7e72d53c86c9c5b094eee8ab1c6c344dc4547cfb228bb793845f76e4535c8414ad2914f1106b21aac1f437270faab21abb8b66b93bb98dc53719))
(br 154
(pk 7 19 0x6e196a93ba65532486490d833327da0d76c1b4b499bbfca0d2e451521b3b8d6107aeda8f270a5ff0d7411509df80cb36c24738b67b141c95b81a37cd968ca487ba37fc9277327950a5e92cb45a05ff2196ea909443c9d32c2923b9a14ec96b1a6aa9d570384aa28b77a9f3ba528c73a5ef8ed2cf44b93848cc9ca33f75)
(br 118
(pk 7 24 0x1e945ef81384f69b9a988f5cc7e76712dc728a093988ed1ed4d29ae961704a6956c36aef3befe1dc96070f3b1f9e8125aaca8efb58234d2d54c4cc77c7a1f93922bbf1c7bb48c07aac7d413f87ee9658866e9563aaeac95552560a9466074da0c19b5f69b5eb57e455bbcd3554bb80a596e9ad59ec9)
(br 159
(pk 7 20 0x30b18c61faac777fd4acf3b2df273aa4512c694a1e4caac45e8e74e8356e9ac516bb3d82dd8c5b2cf7b2bda0a1cdf1a884ed94a654b938ba914c9f3cff0ee1e75230ccfff21a40e8f86647053e19b98d4ec821e0573c3317c220f960453bc9d059ee2b45a73d5ed00e5a8d52bc915a3a9c8a9cad7377b956c76cc9)
(br 153
(pk 7 15 0x8a54370e353b1f87e045a1e9a16b9afc37842fd85b6d4126d0f3b7ee092db5859383e87013b1aec96a1f8bcc937538daa90665252fc8dab55f8885094d0b3451f3f820a83e730143b1)
(br 163
(pk 9 25 0xa5a59ad8a68daae490f088557b6d03c7b01e284d5ab0d715e881f170c43c8cb03c6a6885e9d2a1bd73814e7fb0c78a4814d104ae345d3ec0925df3f2f70e3bf1f6bf35c6a397a22e808151f4d2ac6c7ebda481e9bdab1dfc6e56ba0c7bd900f632d8e07c91fa1cbf3b5a848abed4aa95b2230be4e6cb68472cec6d57f23294b62d9214b58134d93bc9738d768edcc0acfa9c3bda97fb14b2d93eacc77f333561de388fbbd88d8999fe36ab80b93a454dc9ada6f29a31929f4389acd7bf327ec235cb378fdfb6c9dec57be218a5b730eef171e8edcb887623305e11b98280d17972a06cb364b6398e349695a725fecb5333b3641b2c39da8bca73b8a87f9394fe4966d7e21479c14ab01588dbf6bdf7c3f28e2ecba9d0b34cc5969f7ecd13f83e48469163e0cc2fafc1faaf8eb9c5b7129b14a0cc6ff2afdf7947cf46498f15622fe4538cdcc7a736ca924dccc1)
(pk 7 28 0x132d729b6573847d8ce5eac7e5a02cc84a2d3bb8d063da7cc9c7ea54d69f21442ab90ca4a63366ce79abaa4f9a80ac447db6c14545d1ab14d6fd9cc8f8d6950e025f91f7b252e791797dbfc5a7f9bc70d7647e45068794b2449d719a65938b7686aacdc5fcd2d4363d98bb476c608d41552bdc5b07a6a6b4b4dfbe414919f9)))))))
(br 204
(br 140
(pk 5 20 0x25b291aaa8fb4e917a7cbf7fde9fe1b9507bbec22d8169ad04d72f5)
(pk 9 31 0x1def7e148b7dfa313c6db305ae9a1298c2144a372d5dcd14f9a4c68cef829d96828fbf844f07c11b3b31348166b928d02fdff335cfa0d879086b8dc11084a36a812516ad2984610fef90cc69d16d51b778518fc297ba176c109bcb1c82f1b32fa1c822eff8b63ba95e8d1da9de0412885547e126b83c7eb5345122243f36d9b73c1be8c256c85de60f7aa746c07aa763bac9576c5ba19df6313c5bc7034c6884a6952dc23f65276529da695567917bff462798f884b1b84db35c847d0e414b5f720ecbfeaacf348c5a30d887b60808abf500b070b641dc5cc5ecc72d2a1702a74ec77712cd603d54de76820508bc6a6e9d3b07bfe25798615a9d34a550ed74b762bcd9f2ced8c13f469a6f1b67cb6cbcced07dde8017090e58d36c2100b070aadb273193c1c702cc603bd104a7c4f3ba5037e27a26313ded644383e7da6b06895e6f57a23bf27c7c4b0165b90d24a0ef466f1cc116ed54a015845ba363714d2089412cd60158debcc4f47ea496f52dce6108d4d4d67b4f06268869af6693f1731d68b4d36b9be0bd3a532fea985b4d9e8b78c11dcd1b74fa33bf2a02a5193e398fd44f4d67399))
(br 124
(pk 7 27 0xefd2d553a0bb1ae99e73b5487731079bc3d0495ca6433d1db4836a86ccd74c0b77e506c73717ed7c712c4a63b19c955860f12bdefc31cde7398a3fc478587249b98ec73ec5cf2ee06fd72fd23ae4a5a9f72ef869cea554af7e05559d4431af4aff9fe82c32d3b3d4c8b57eda1997e0a0287d07ab0730175dc5b7ff569ce367a77edc814aba0e45a303e3e190df4f)
(br 228
(pk 9 37 0xe4a993667d8020b5ad8c44c79f66fbbd88d7962927df58efd7eaada3fc668aaacec93ff1f49ce1fab1b32c0a5583c1552b6b27094ba6f46c7d2d9255dc2b803ab0167d88e519dca363f10476d9149779a3fe1b7bfc31ab25710b6968fae23677e96558eec9d3586867131a54668a9d83c6c7d356ab02d2586d9390c949e3786f02d2285f5ceaa0db50a53ab975725ad0fa1bcefb41147d10f573492d74d26c7daa84b6b35f3c6d114c7153fcc2821e41763f15524eeda9a6c0f19a0b14b47e55414d4c83c1a77920d0970de95dcb9d24b74d6290e5b929d86392f539d6b01877cbd5989db3c5d11d08e278b463969a37aaeaacf6d3b6187ac27733168a47d13f8cdc31a481be1bffab711f4da239b49e3b8dfee3d01633496189fab8f9c5244f6ac05a1d640dcbb9e8cdeb39726e7f8da681287d28faacb272acede6db52017269e23e1aff8b74f48a92d96d02d37094c6d5b1cab19)
(br 240
(pk 9 27 0x13ecac9596bb0a6cfb3bb89f72fd4293a8b7df0529dc725a1e87310948614aacb7acdc7d1371befaa852d7a347ca52dc239a26bb49d53e37a3e99c728c55d675629c6223e15547defe897bf4dea4629d4d4ca8c2947c7d3b079a69e15737cdc72d598d1fc325bdc6426e0eb575a55ea5a8fa745b1f522a5b9a7c320f6ad3559cf2ae367608f2ccc4506e1de8c7e769a364739ddc3bccaed96e9776c89f6f396e12b652c6d76d34340f3bf46851bd562d68db4cbe2d97d96b4627837bdfe3bccd5bbef311cbdfe180df8746962253613b9b4a7c3554ea14dac329a588a6bbb885363f564ab80d151b339b89168e3e0ee36f57a21a63055e69774b15d13d877bff700f9f6da37d190c2905d5665f72516d1f79d48966d7bfa794f564372e19011c66354685548fc0a957fd76db2996d0951f63bdca3a7bac1)
(pk 8 30 0x13ecde23438a4f48e7078b6ba65a7fd2978e7039ae7fa658c43ab186d69a827aa75d23f35634ecb7292bbe1feefbd55dd322ed748bcb466104dffb299e81c9682c6e4a22839f7c4534f45f141e06d115fecf199ddc6b92bbf25dd1796a6f10a17737f780ce6074383cc6bdf997de8ae99be7adb25ddc649df3955d6b3b802bd28098d57119dabb90cf41dc4ee0a4832fd119b0bd4470929aaa825feac7fc5b2da070d21d64623dac9f46bbbd8c46f355439da683db54b524547a1ef516aefd1b665a740f1a16879f4d777c5207e78114ee1b986ecb5335512c8d15618858a1a777d5894a377d24f69e19)))))))
(br 180
(br 98
(pk 5 13 0x11f97f13b4b2dc7be301492ac627f0137c6cccab5e199dc6e07)
(br 153
(pk 9 35 0x7ab99a636098c1f02382bdcc72f1b4b5783ac680fd107eb2f47a20a04eb37bbc725015db6e4c6daf45ea1bb749e3afd1496708c355e97a4eac3d0dd376adff5f9ea22906fb3d7cc06e4f0179eba1c33845ed643cf508e9789e724bcc63e0100ed1bcc5df1609fae5b22c7b6497adaa70555ec5f3afb6adae6d8359d9e0f47e5e1d00f846b20ff6d7da4949e08fde08f2f7a8f6c4701988103fcc82ceeb2fc565e68b4bf6cf4c5d627b5679cceaf0ca3fba7a99cbf79bd10e8454322cc66718dff7a27a8fa19e8f997e2da6eefdba8c00fa2731b052185f39288e6335c099783e89438a3d7678d4334e13c580504056227a2dba5fa1c8bd76786418a2e966feb97e15311aad59717e97e7a0d183c69fb4589e4738b65f8e5e8abc37d1bae6e147b59f17b718a0f99ba0b036b217ce613a548206355794c05e65f8d89e8767ef87ce0a95ac96e13802eed66d45b42db75f6f347def6b0639c5f5c15214d17797e6332d9)
(br 90
(br 169
(pk 6 20 0xaf10eb8d4a6696ad046cc554cbe5ad78d2adee1711d24ecf49257f1bbe351c447d702cbcc332cf5ac32d9)
(br 170
(pk 7 20 0x34d2d3a3f09e546d325f83eef9ad325f88bbc158208f5e047358b815de5f815380599390144e51a650a4c9a9571faa88c35e8ee7087ed6baf469928ebcb70144e4c9a86bb7dcda363d8c9af9e13b9e997b89e691fb09a75f2f0432f6de3)
(br 158
(br 106
(pk 8 23 0x35e2a2aaad068302f5d23114814aaea3a199b2ab3144e5d2221b2cc591c91d1f6ac272dc29116baec558cd84e4016bcb5563b9e0354f860a1cf4ddd9e7e4bbb3e5e5786c14f92ebf0bfe6909635075c7b5eec5fccbf62af65b724e2230aad2e3ec1a851e8ee1a62aac9f73348fd5e39a146a6639cbc19e2b0a5e7642812ef732fcd86d073fdca2a0b474d20921dccd7d920afc6b241fe13899a5477b4c476ab0fd6e4171106b3b2a845b961a3226588c60a54956fa9c046f9f9a21f8c847b4c21ad320eac92d261abb3d2f069b1babdbb612e97e2f09c5b2995633c45dc35b2e49ebc0dc6cd25b956e21aa74bdab22b5e91ccc1a0d616cb566612974abc6d247735ccb05)
(pk 9 24 0x1dd558a3334d8c4611ce9a431bde09fac942334ddb16ea6ab8c7ab922f7e67b46f2bcdf4bc0a01112334c5fb19a2c57611986cd51d2ac2955cdddb405406477781446ee3e07f4738fe94a5708142fccd1262d58d4d297aad54c3e51d377e24924b56c9d3a206bc27a66d750e76429e76d54746f04e21c5f3dd77b98e74f9a6ab57cb0678a3ba5f9e5ec2ac04f4fff9d24ba5ff1faaa5eb98bd3ac52bdd9b0f482c659d78b6ff84e6ca98666d5735e5f25b43bccd3e6ee77878b3e2a05b7ba39d51d7cfc515190083ec518bd56d58efe3e4b6d55d557b3fe16c9e9a555575edff623d8a8bf64fab36d7a64cc010de1c972a6d37d5762cbc116eeabb142573b9eeee492d2fcf1563317f8a766c36960ced7ee69a739fd267c57441b7277c7c452a053cf84c32f3161cc5cf30ee9c55767eaf50864e4262ed1dc3396efc2bdaaa1c7e7a764b3193043525ec4047e34ebcf47b2cec012ae7dfbd765d24470ee454d8c8d))
(pk 8 27 0x3124b08fec2abb1d1dc25332fb691a8fcab214df30d51ecc65e4bde8c658ffae399fe7d371c662c32faf308e3843b339157b276aaae95495154e9fe31f8d45533af375875c767a3244f7a24d7b0e840a9d8838a9be3bb144f3f90a952dda6353d5ecd2abb5697ed36aaa24046a6885d8e90a226fbf64beaebd9a52a279ec514122155669abc4f0a815d796392cbd27dc6896152acf8847b3abbc7ee31a90ada6cc2a717472dac55159711a5e0a9be950b80bdcab19bbed4d77192dfcfdb5c6f68ff377bc1))))
(br 202
(pk 8 31 0x1b7aa8331fa25ba498b8aaeef24cbcd2376e2f2372525ea0db40b9a0798bd9cda1384a671b799987b3d4b717a84a3ba4c129cc4ddccf15372f5ac855e4ef55640334774904705b723947c37376494017d11ecab20faa2a13eb2ef11dba9ac6bcb34406fdb297597e9f31798ce68272b2ab778d96e27b153535ed04730c99793ece871a7a3ff185597a215047b51ca6b3d15666985e6accdcc37da495ff59823cbc3ffa3ea6d798e56add39999ead11e7e8b3a1ebc63ef9bbab1e7318e4343a996c845)
(br 134
(pk 9 25 0x233e116165c0a0fbd52a37fa2fd97eef0897f04f478c7ad11ec389e317a9a60343bbc5df7084af55bd5340162279d46245de955ed5f846ee14d82579b06b6cdd672bd3e6a2acf44699fbe03fd12dc0b06c3a69a46cf5af33cdf6862f4d423d11f08c411f0bbe0accfdfbad641391ebdf3bf5ee25ae0ee8aa35ba02ef029bba489eaf671e89560dfbe3d9eb8bfe920587da8d33d209d52cc41e058da4da96ab703f6b43accb5f72d637083391a3c6ef6300b88c402a9b23f1dac53afa2eb4dcd2af084162baffa498f564d57b567a3df0e9ea13c47c26fbacd14398bd8a34ed6b1da1c6385eea2847f449ba6ee8772330ae906ba934d80aeb778084713d259cf44118290af519d0f0b1efbe362149bb65506b13a8f6c63a8c63d1c59aa73b1d637ddb5884f2321d9c8507bd037082e42a4a25de11c1ecf570e928d6a149c25d223079d9a4abe214f253755db4ed9391abd553a6702f572f)
(br 70
(pk 5 27 0x6d4b559cd9713cecd5c55ff77a6b0d24921b98c471b492bd5df4dc0b57a65b20e99d6b)
(br 118
(pk 9 27 0xa827a4feb89fc2c53b39f1ad52f1aa1929602b9b118d7848f24cc04812aee6754d414ff18175653b56117a850093c691ceda978eec9de67a0513dae9f1ab254551f0618262978cf889ed757a39d717877b5c9bd6e0fbe2f6dc5740b38fa904dbe72d9c63d978c53e664bdabda9b9b6d49a97b6d14f319cb01e9f494bf8cec5d1f8ec0c09c72a79b6c10c76a0fa84be8923e17a9fcc0a8b867375a80c7f689373507b356f3337fb1d3574e68ad47f8203356ce57eb85cde5a8fe6ad593ce39794502adafe4bf8d6af34b41626b8c5d797b09b66705187698fa8df441bc0a363dbdc7f416275652342909de634c832f5c97878d58de31f44d14faf8bc6afb1b09f8c3d82dea676325e0f1189e82a2b69ea83ee62b8c056a42a0a5e751dc825741e5b89e630dc97ffcf767ef8ab85b557119da58cd371dfc3341f0db1a65f6b6e174bd5823e61a6d2a07cbc4bf4588c5c6d7af0cc1e0934505df0503c113fe16ba5a9dff7bf7cce6f8d88cc32f25eec5730407d7740dcd58d411f989fc06369798cecf7674918d15d7c3)
(pk 7 27 0x337102eeba7d99e2affac7e19ed4e8f50a318903fde6bd386606990e8257217ac89865e361c5eb55782a35f14855782ab544bf691532a74bc2573cec9dd8259d1b110dc32991f0b5d576d57eac2f61d829f6725f0e344f99a58d852216bc33139da1c4ce143b2e7a531f9dc17fdb78f8357358744647778dad51f055b9247336717997a0d5e3bc9))))))))
(br 90
(br 158
(br 194
(pk 7 24 0x28d89eaa8fd228eec555dff332ac31aa691ab5deb6cd11885571fe4a52a0263155e9a6ab94e5b3d3a4d978835ec4bcf554cdff615a35e6edb0e0771f5fec52380b3cb5ff22f3bb956ec5bab)
(pk 9 30 0x15ed76d0577a7cee08efe4fe10f46a136ff9a5b5577cea0f5e7d8b611c3b08a0a43529b43b4201adb5577fd76f5d973b97bdd1e8c8fa91c1f5ec8a33dae979ddcc6b5ff55cd34dc728dff274dcc9c7a13b0885542fb6b1d573272362eb8f73e2a2ac54ab6d57a5b1d4dab1baab118fd55153b4d28ceeb5a4b43044d4bd71fcdbf6ef35e7c7a82fd9897eef7331837ae443dd776057dc6fc5496af530d816afdb0c748ebdfd06558eebd98bcc4a704f4c74d7f84e1d27bbdaa26cfb97934d3ba7ce4d3ec545a3b9cd85b2fe31af0270cb1de92ee77362ac2a3af46d6e3b1423b0855b0ed3fd8a538213c8a3d3dd55fe91c6cfe19964fb4b317a5ec79241108d52f6525bab2a8da4cdcda3f628c59b241f09c620df37086b8e731fbf8fec64dd58b535265e3155493179cdee3f2adb6bc61627736b5e58c4c5e96da9af4d5b6a5e929a11c08853fcdfb66635d8a9501730ffaf2c9f5a259bfae1239e16ea6899af6176914bf064af4d62a54a809ddc138656bdb0ef0e11e134445e372de89f9a7382555315e8fbbcd34df6e4832969a5fd066538f4f))
(br 154
(br 161
(pk 7 28 0xe876cb14b3a8f40973ee8242fb14876948a62adc6292b9c7d0150675a365ddaae3f259b10e542495dcb4aa653ed363b08106c53a871fb2e68a556a3642bdaa11f966fad42ec501e8a4b5afd8494a7c35ff8ff5cd14a82f858e0fd2f5c02ec76d5736e61b7f4d29a6b)
(pk 9 30 0x2aeb842d70a11f53e5d04a74961f1f8ffc720d5dba7f20ad21cff353293fb2efd8fc446421cb7fc5423b96a7e7f5f85d398120e2925d86ac79907ee697358760560bdd8bc5cf052c277771db9935a18773fc7c199526b51cc94a433fcf932a53f20d5c39ad03c607b2aeb78c4f5aa8ca6c5824c9f90a9213864ec046b3401d70d9550a1ed6895c367e2107b4da3963b1b455ff4497e04d19a751db348251f4ddaea247e214ea0a5a9d1b8fe028bca3ff9463decb118cc93648c907db20caa946202ffa2a2fe092eaa4bdb4a8139ddd68b4f64337c6f4e3011747e92f6c6a4288a556a0bbbcd31f9b3c66c3b9ea58494bf645e6898bb2ac5446aba64a6c743e10327a3b226c7e0dfb6433dbb5926b9cd066e51fec1e8b97f2c086a7b3210e5885125f96aae17c7e1b834a750d52e68879ac45f9a5329a5a3531c761070ca45b36b43beaad9aa9050c48fc2f8842e4d9251cdcd134d571fe1753437917ba7d268d4eef6202a6f1c0defeefe363a246d57c21b6ba1f7feee154fe38640ac90a15ec423f2fced57038138c28db962d0a16691740e153d85d8e824fb891fa7d4e929163e350f))
(br 88
(pk 0 0 0x0)
(br 164
(pk 7 28 0xa55a9147e3fcd6201698dbbe176aca6230eee77eef4d51c3dc44f1e89e07a3f2f4a9ec17a450bd5122bfee88e03c5b054f5fd93ed2fc7b5e317303ddf07254b52fd12622daa7be1fd283e08bf993f6826ef7dab4f80bbdc7db13505de955785c698f569b3ce4fc6e2388d2f4902beda678c3d8ffbb9e9ac3233)
(pk 9 26 0x27d93ef3c32b9c2fb2e62773aa4771b7436fe8296398d4b74d7ce7770bcd62d4ee7f9d98b3ca53f2d451d63a0455fc10fe1c0083864c5ccbfc51041d2d4c41d762cd0146a0ab1d6287b8c779fcbc170ee03b985f49284aca5a6c948ed9fe2fae9aab9a262961746a1e1be3c21083c9bed0bb60e775322f36d1d576e48707ce74bdc6d2108646af452f34a0a7db54efe42cbb6357fcc6a8ea494da479acf611714fbbc041fe1e54813da7cb74abbded82ec20b81d74929cb3f6a749717ba7c1f77b99b431fedda3e3f01491aad52f4f99925ae076239aa9da698a6e6beeb0d785baab5c7e35314d4bcef3d8e999b883cc3df26ed7f066fe02ac41e12946fde07cd578c66e71dd1eda3e3e8de13a96d3e3b9a44b37040af7d452dce32f29f182bfd17f5a83e589e02d716fc68a87b2aaacd81e52cb9a2b9da1ec6d365e19c103771a0a69358a631d371a7cef2427a4fbbd11c05f0824d2dadd175355e9ac0a354bca67b71cc85aa2ad5de83c46673074328fa48d4f47f6d455fb3fcb5ff55d3505dff6c3fa4a256ac28227bbddf11ea96b5e77c1cbf317ad6054d7ab)))))
(br 134
(pk 8 21 0x113126e16fdc396a455503a0a6ccf887d92fe9e5a9e88e29f6a4f778ced9f728e7b8e2fc972a3d220bce62e8466e3501907d47aa6023d71490b9a2ef0294c2f9a6ec2a09f540a417577808eaec23b6cd3dc153b3f99c87f47be5abac3a765ee11d887a06e238541d047f4487d955dfb310157f7589e05b51da1fdc11fbf5e4ab642ee289493b77a740436ebc63dc1d2f452fbfc040ebf8ff3703aaa77ff5ac42e1cd87a277dc9bc7623bd36c5527b89a6ceef8c5cddf2f1b535df21443d6053bc776d0540eb657e3643af45e87725782055ea36af4a9a6ef07dd6551de5eb52784fb58f53bbd1378c4fdc168904bf6d98505fb13cf4674fd9b372bf6725ee61155cd34d6d3ba5b92b08093d3731895c2736cd13bf04ce23955dec277bb1a83a11db2623b034f07)
(br 170
(pk 5 13 0x37fb37d4e08afe5a93cd11fe7dab312540c055ee3)
(pk 9 30 0x1bd56871dd64a82dc8ab12a580c7c5d4a8897eeb2d5069d6108fd527c906cff2d12712783a5a128f7049682ea209bc73443bc313c251ed34b58e02754b055b33e0ee93ae45e9a9607634f0ee7699506c3672095762663fc7fe1d59ab6316aab99b694f7a36d508ae89e9798f74198746db9455c4ce2a134401bfefda2729150c13121c47cd9d78704d14a9d47fd78867a8262757ee7c071b27862bfc7d052c820e75312fcd736b03fba55319a13dd6af021b672a9e81f09d6c3a3d3c83ab6d138fe5ac9e0ae9f19283a9a413df3710db384f25bafb8f7094e02873d19288a33bce418dc1a9ff5e6441d7c735f75b3e8827cb7102db492676ec125b14bfd43bb934df1f3d094272d3cdd437d6dd049a26202d9e34dc3f9bc179049e0320cf808d737bd187d66e055d93e7faf04f07156f55eefda1e956dbaeefc3208a7c137c63d97827a7fd10be6faae35619db0a5eafd58e38207dd20b8da20c66ffa2f5c952d45049cccbf9b8b753eab84e0353c45ded5b8d8905e8874ad493855e61fd9fb06f2fd593ef681bbf72c6aff6e36d3d4bc6f3758bb0d554c4a67f2bf5ce6027ac39f1e8ab96da7be199d5e97bbc0a6ccc47))))))))))),
(br 114
(br 153
(br 146
(br 145
(pk 8 29 0xef57206d27338ab92cf3f89ef50bfcd42e8b0a67f9367df685a81ed0bce8572061f1feea3e91784595835ad7cafcb1fec61ed9e343db2869d1a52be46479958a5b06176798e9c0babeef4a110697957b5f5d62107ede6a147ad0831d5359382eafb184e3d9a6ff5ce05795bcf3daeb2d10876cb56fc19b3642eb78dcc86ceace0ba749a9e3a2651bfe788fa6ee79a2f17de5630be791399e05dede6523759c5d4b53a57cf7752631d3cafb68170660fbe539b246ef8d306e34a3be34b40ff14ea9e13bcb69082ea7b8a3c284ce2a165ef026b76365506dac29d12d77c211ab9c0a677996153e7959e266dd85f499dade02c6acd2c3d913a2c28efc9a485aea74b78faafb0b34cf75a5ed478b7670f)
(br 96
(br 174
(pk 7 18 0x311718a1c4215c17f6f7a1d46c2a4565c1bbd25145828d487057af8647679195bde63da94463eabe65da1a0b3bc34477d13030dbfc7fd196f992df4e62f32d57cec3676b310a9d4740cf95bcce3d8ee74434ea3bf6e2e35f7196de65f4c427bbb26f960d6646bdacb99f886787f5)
(pk 9 29 0xd2b30a5f3a831ddc47b2d215fe71daf72dc421ba7872f3215b2a353c9923cb29e77df2decf1dceae2968a8b6f4c1610fe9bbe3bbfc64cab3109efc5dff21c9e63893b345bbeff7ba5b65eaa3b58ff3bf0ef56ca8cb7a5d99e9e78cf7f9c9dff39386d397f8f9e475bd123d816f7b35180a9ef3c181ef23ad6f05421d743c5d2653fbe29cb10b6622fcbdf2a6419650f98e8d8ea964ddf762cdda1f066524e1903de0ca8d5f77f0a650a729bfdde873abf9573a746c0b0e24e5a908de63257fc9686287711a90f5ff4de4eb341ccd05d4c6db97bae754a5a9c8331def865b37fabef7c190f4f3670a1326f7bbea36cbc9aebc9cb0aeb0f4c8cfef031b8323d868b65b84fd301659bcaf6af1b53cd292726fa5dc691cfc85724e0e1ca786e1b58c38d8aea9cec876f85d32a511f70faf2439cec83569d6f714f5d0f10e3ed990fc524321ad97a5d60fcf21631f702a4b063ed181e19c2818170367))
(pk 9 27 0x4c6aa928abeed74cd091b3d4ac28145bcdc5b9a1bda9e0f312d57a1dd81dd0abe3b6b790eafbd35af7b696fc195fa532cd15fef53b06047bd06a54d798b38ad2687cb10ecee25a8b1086537d4ef43e7be738bc8a724ea5a076b36e5bb8bac8877c4eb1e23f29d4d95f2bf0e694d5bcb56aaf0107bd468f633c0b463d2053dfa24af5679ef47f380acf07a5a4e46eb40f6dd95eb4a3a84efa43f121487bd95f11476c938d4cbb4b4a265c28a0ce68c8ba52f7eb1e7a653e3ddf60c76d5e5a23970899e1b76ef8d41e9219a300b4c0794e1fd336ad22fd52d5f3709421f9e1376352d237a7b6a5abf64cf07876f0a3626c4754ae0f92714795d9b30e0bc6168c6444961fdca35a067a716f77a66ee5b9c68c19eb53d4ad9263ac3f3c41832e2f4c0c3e9ecb4d9050da150eb9d5f4b01595df09cd22301a2deeec47d7d16a55101525e9edef7310e2cebe8718d9c46ecca6d32da0f33f8b0a43fa76b1ed1e19f3)))
(br 126
(br 140
(br 194
(pk 8 24 0x10e87c27675dbc4ce8968eda8e0ae2d6d94fb487cb8f6be47b98b6afba450e66e28d0fee5aaf9da454e7057554dc1ff304ededaf33b2d55454f7a0c72915375186ee8870e928761fd2971d336c4bc59848f753fce8acc42fd21d2d1db1d6afb90f970572ab69d13a8b625c690c3df89480d1a8e132d731372573de8375c92ecbeedf60553724e85ad54732e2b9f7094a9d47115add74643b9b740cdd1ba3945cdcdf7a461eb96dd19160ae77ee5f555acdb637fc939ea76e6dbacc630e8f1e96899bfae47d48f4ee9bfe66e897de82bb2e859be3d73f7084d3653ff239d996a90ab323f09bb8f5976925096caa1e2833bb5c98caff4a19a9723185d4752625f5cb56f106af809d8eb5539c4be396f7326f976def)
(pk 8 27 0xdac21745e9a633b2d132df94220bcff6baef348980735d405d526ee8a457a444d2bed5f970881d032de7b0e9747aa86d0e5a7451e5bb98bb747ea1b55082237461bb42130ba16b5759bea757dc941da39471607c8dfd6a443bd65578ed83768547459b6eb399be265a3bc48975543eb954dca5cd3de0f43a97f303751aa5977a40dd74e8351cb8bd6e0b1a1ed1aded42d09a4d42aa15483721d6e10ec5f466fabea93d6a106e6ed65506fe510a4aabac8ca94b8a71239d796924979aef1adba19d665a911b69db0b5d5ef300d625f92a8f66062fe92a6ee493b92b5d12f377bacdb1a39dd))
(br 135
(pk 8 25 0x9c92127c55f1a90a627196eb07448fc4e52e350cb9a24edb684969a8939e5cd743bd01a47268ca311119d5e97798e97a78f49606c9da1da6d7788b2f1e1b697f310f8eafb5de62262f02c7144e38d54605a5cdb2964b2eda4309d4faa710b6ffae9435a3de908ecd8e7572551c2772fb39def36784e9a77df4a586b214217a671ab2e62d080d554604eff64eabb491f7267b69eb5e2446a7ee8f40333a2d6686b96d0bbd57dc7a3fe68e5a1556d29a5a492d8ce614fcd9c25fa91b796f8f1cecc390e48eb873b789c22c8d550bba1acce4b8f7e550eb426d8e7468f4979e7e5)
(br 125
(pk 0 0 0x0)
(br 139
(pk 8 24 0x3fc996f4e869d15f4447b45cbef25cffaf92ea92d4c13906c29acf37434bfca755844d34228b5291dd2f9ef6b12edb3b0117d4bd7c46e732cafa2d6eb7e522d5f4b2d7a71538ee494bade02afad5d65a96ef614dda45d78cbfe625b481f5991ad552f6a2ad3ca125bb093b6f424b07d2f92d6af4af9d94cba493b33abfde32a5d2f696f59aaa26bc0fa694d544d6f3d8f87)
(pk 9 29 0x2de76c1b890f2516a7684042ae3a498e1c271edeedd6854d34d09fef41148e97874b46baa926da9c9716737fda11bfba1cfb8d23be22dbfec9e8c0da5fcc67d09efc12efff37a5a912dfb787fa59efc2a63a51f99bf1b946553907c17a376845c3ff50b1d09c76ceab7cdca43d78a7de7165774af60253685939eadeeb3be5ed2de75492980abcf46a215532bb6dc26399c851a85c1d7b9e8166db8c7824a8e05bac2e1f65d6f7f9b7a57b518ab16a606cd26fbd28b870bbefd2e557319e8caa558f76d095444f7e1dc3ca119ce908dbf281dcdc39d931dd78773b09c5bda4d3b6de22cdc4ce699dbfcb33b33a991676c270ed2e4d5e86b684ba51a3752a2c426d9cdd65a43d7d38af0fbd2636842744a8e3b3d297a9f3779b902ec588a1adfe5102da1caa7dd1d81cf)))))
(br 154
(pk 8 24 0x6dcd7b78b7e571918c090694a61ec697dbd28392750cf3db5c87be0f6721aaf9677f2e496dd55df195ce69747af28f9e82a55b92ce6d913639eabd9e92191b4b8a5217c0645e99efb5d69ecd7892bc0af6065e8d2bc97becefd28ec8c1ac40db7e397b01afa858d4b4a6766ffe31c169675557ceef80b5b9dc6796f28fdf8235310596e0c033b09dbc197aa55554823d7c196f5d34d2146a268b3d5794ce89d4c658c196d0b920e70677249b0df7168eb04767fd55bc340532033d2990f9e657af3be6a923be2309ea8781e92875bda162ce551b8f)
(br 170
(br 145
(pk 8 38 0xebf7614e8accb739bd24bbbc0b7988c2e7748873cdd2af9be622dc0ba3086aa9d851a1397b109182ef777443db7708dd5b70f67fad1a52eb3768fb0a11686df4a3428b702cd3214732d343748bc285688c0aaf864c485ffa2ee5b9d15ed55664b816f377ed0f60cffcdad2b3651d439e7321d8baf675e145bff4d1cb6eb8da320316cc66998af6377aab32e4111a31bb4d6d5ef0842beaa4ef5a1426ee69af699539fe4cc295ff71ca3ec284ddd32a76df231a9728e21421481613815db6e1d48f0969efae0f598b66ee2d029a6233183c855f497ff987c89b3820f5c69f30861d323bca031d8b9542f2ca94b07c2e1a212d9b68ccb9e48e219a5a7b97bb379715b955aecace368180b76cf4596f4a2783)
(pk 9 33 0x194e6717ff7595d9702eeba7461707512877984ce7d671b587bf4851c6ee90cddd42d21e08f3dc64aa492277fe469bb2bae983a325b8d42871b661b57b0b93d9c9d43594429a0cc4ffd549366a9067cd2e07b3c340aba65b97b69075940f6d7983e993b655d36855263938503c1c774161eb4324932ffd74d95c7b6959edc715f44c856514ef6da9bff1ec1ac6eb12e443b6dd6a1758b6b553ee168659e1427343879a42ee2aac28a7357b4cb696ecbe459c5bce0c0336e19775e31b28526983e355f57b0478ed096eba6a65edd9fecae5ed7d65031dfb8ed8abeaf4cb39d636c67aa07c92d0d37d973762d2287be39e11cae67cd32bf9873de51fb9bb5f60d5e4bd28edd614883108e4b42f2ca311acdc4049779c206f125d853cea52196e6dbdc1b3465dd3bc19df6b598ff94af3eeb06b3cf0696983f3e61cd48f7ef962d4b25d54ffaf2be1ccf2fa44766fe565743897a914e242910aebc742e809feb57bbac981f5a113b0a4275996afa879613c21ca1ebd9c5f4bdbb0d487fe11c1a698d52af67c9d7))
(br 166
(br 125
(pk 4 12 0x8e09dbdd7d342039626aa535bd2512af)
(br 155
(pk 9 28 0x9d2bf6f614929823aaff52908dec1774bc8f4836ba59e3ad72358be921177dbca7c232fa99b741be8e24504ff962997df50210eafd4b77d584a9f34b51c2d8c3fecc2725b494c7a1a4b697111b6ec637ffef2c28f02ebd26f92e8d7066eb3f32a83659cc47de7985d2e8c4bd729bcade23cae5185dde138d4d8d73b6232dc6de6caeef176164b147ce1dd8df4b07cf5b3613abcd5546870daf01f2a5861d07d476352385d9773d6d4f59b80a8c1cfabffde492d82e9718e3c27657698ef02cb793d0348e8ced4a0625d5eaf80a949845e66da244669898782e23018684e5280e9f63dba43a94633ea88851a63ecbee3d4e05a94525efefc696ee1cadc110feb86d50e4980a5d05c6987c5b0d36557501605c705ddb88d460bc5136a57614cba9421336235bc358edb047837fc344cab12b7f105cec51089a6f65bbd54628d28e963b6e03f7b1cb1d1e237f9bb9d8ecdd53063b9bbfe9de2712eb1d826396f1ca95c58e484478bc4e6e96ccbe145a5b636cba5d3e289118464c3c89553d6fbafcf)
(pk 8 31 0x79d81f0aa460a8a59680952a6035384e28bb135bcb32d21b5d5f6b79a4a7ae3510ec2fabdc06439220cb428272a851205aedbdc6a7ae2230f2bec7299660bb9ea246c4795d8c496bb437bff86ca6cae5a2696b795fd725efa2946bfec775555316c1790d3a0e8e476c293775f405d65a139d90ae22607ffc31c2d6e7518cdb5d073c2a86abfe142d757b2ac12d1a816cae6577ae299615bc1f1e20d7c7205852697129acc271a968983d7d20bae3a3fc976159a9deaa37b898086b3c55caeec075e2f7070601f9)))
(pk 9 31 0x46bebd58e0906a9de2df571215e66fa1d7dda69bc9e65ac72117d631736b14d1305c77043cc259b89ebdd8e059be8580ed528d818870d1dcb314e2c5d01365a2afac15ecaa0fda058e65363c71678fc535833b79cf18cf203ac6f27705b454c1b336e11c9e7eeaf97d9b83076f076f639ee3d92e0b18d8320bb736dd12533d0757976553bcf6d825301afa699e8d9b33aafa536145db4aa3eb481645fff3c396d80ccff2053d2a6becbaf6354b853aa745e4df3d7fc0a0331b06da750d57d7b1a68d7d1ab5d731a64d6a6c91d0f06db98179e22428d55f22d2f4a0394ca01e0d66118dd51df98d4cbc4e3d6af94c05bd3a95568aa6db5ff5994c5b715bf1c830e2152e5733cb7b1d0136bb1dd7ca923c18054c426dc25a67cd1316fa9d4f75c06edf76cc5d6212d553bfe702c866334cef0faa4360382e27ae1c76b8c5d4db30f98ef1a765bcdaf62d932af912f34b78eee0aeeaf25a6fa6b6bcde81b4b9b609e98d6b8ee5f79713aa8ec29acbc381145cdf31613d7acf59aa93a2b37950625c9aa893adf7042e79061daeaf61a67b4c6a6c8225d4db4b76ba9ac27687226f85f133d21adee2d779e519))))))
(br 159
(br 139
(br 158
(pk 8 31 0xbe8cc6fcd22bf4d795f0e75f442216693a9fc1b094c0a4ea5dd6b54b62066af62c2c2eca58fd6a7494a5a2b8234ee8becf99cbeb194d3a92c54b57910088a5a496e9a623faf97d0ba5a0a698e50435f31f32588588ea4bf8744899c9b243c9d2988c7f0e15a2dd6f329a7de9127799d14fc6b25dff3287cb4dbb12bd2d7d7a61c651e7877fcb62de7248ba392c665addcbfa6016b4ce96531f88c561fc120d29964857e997d0f3430e29d062d4b8873f8fa79e4f711af45b892eeb11809b34a5f63c09c0bd9c1bcc3a3e56e799679c211f4cff98d2d8649b28f3a213bcb0bcd4ca2c3bb08cf35e57ad348ec3f5af9d8a7a6467bf21f42c251408e9923cd19)
(br 140
(pk 8 24 0x7f1e6f888e48f0f87e2f98af61f46aa3a3c456b7493e610607c89889bcf887f346987651fdc50edbbfecbbdcc524d2f3790d5af12f6be85f876e4bebf8996bfcf3d08b5a1221d48a1e1ac3fc6e877baa841a7f117b886ed82eca393fe1f3145b2e5a54adecaf2f33f5d38f16e0fa6ade874f897f72e7ff9972e0d65e48f7ca93a105fa611a9e5a041db1074f4dde687af02dc96575edd4a66fde427011fe1)
(br 163
(pk 4 11 0x1c919249f3413cddddba7f6ca684ecae8f)
(br 155
(pk 9 29 0x76d9fd4f7f457fa1ebc450e70ff3ff34e844f98985f7fd6ca28f7eadd484de78e82fbb016bec99dab67bf0125d4a54b395bf31ff7f90a927e1eff2ba743f1a8ba782fc134a694f27d4f3df918cf5f19efa1d2b553bcced34d29d1f88afa0b9187f5f794590d620ea43a47d17ca3e994c15d7b7d2cc282fee796d82e0f28b0a392e9e9899b6ce65d53833de94d2dd2a58552b74d2295a808d23fd3e6952b1ec8c6673d301269b2449f4f1d01df4c97c1e6779a1d6aa901a781753d8fe719cd637023455a8fca2d78634357de93bdd53c228b96a3901339a90d6d96d93eaf56e485605cb2a525bbe9893e9cd00b53fdd89e9b0ac74ce76a90aebfcc25f258d1fbeffd353c2e6f953e95a9a55f87d089656894f9da49be307e7654743828237f4d347f45118c5a5fed905f41673dd2e9427a76a2e8ff2208311ade82ada7cd2357fe3a7603c4416214c5efa60dbeaf997657f336de56a38fa73443c49309810dd337753de9463358f)
(br 174
(pk 0 0 0x0)
(br 194
(pk 6 20 0x5f6f64cc5fe2b0990abe6c9a8696a5c91122f413b3aa47793d3133d3629f25f51de6826733657)
(pk 9 33 0x12e2c492be344185cdd3e99fec67be3aa3952cec29efff32718b190c35164fb13cfa08c61e093e9cdd8c27750162924911feec4b3d36325cbe4baa4df9eeb45b8325a370599cdd20f7fe9e114b60c15ff927456f1190caa102ee45e13be9c915817153484e20c26d250af50802cae484ecb27e988c3369106c626e8763339feea438a43fd6a5d3c1589cc74980b6220cea67d0b0a494f8788a0a142696874d5bc6624ce9da7cff1999c4c68145084bb1f9cb793a56c1b0aff9d4ff7ce4ecd03c4e23412129e5ab383cd4a784e023361541b1d60c6fce99df3bfe224b213aa09f876759fcd96276ce436841e7a76f4d3ff0e31c1a6f240fbfeafa1d3a3504f4d52a8eb50c5be7be80bcae68421f4d1bf9027657d91596e9d25dd63667fc985f9ca9a39e43e791f443ea8a80b79f73ca2f16f106ec7d4e884857cfff0561fe57b74b22f02de54afb24fb49515266cee856866dcd916e575adb97fa58ff6f83e7ffe775b2e4bb7439f7a79e469b70e4d9f737c0acbaa4a22bf49b3a107d370d6ebcb067b9d5347e96976e5d6c4672d6c296c67fff985f7b2cec5b50ac4ceda18b045a5f79c9bc8d095f9fa645bd333bf87fc6ae76c9494da85df39b3ee05e85e40a6787af)))))))
(br 136
(br 134
(pk 7 20 0xbf596bb2dc362cdf06bfe05e3ae23f09d524ec9208185249479cb0663a4b753aa75aa25e946e090babfe99162471aa0d837621010280c7222e1e7c0b15cb13e432d1fc592e1d5f41f23b04a1ac7617d0a0a68d3c74f4e24af8106fce34245e9abee37d15275449cfd20fa7d35b2dc8e585016ea0c6e02b7d3a4381e5)
(br 126
(pk 8 34 0xe5f60d84c2871628fa417a92a67c174b57ade921d21cd32583e3361e37b1e7c5d937059a11da7486758bff81e45e52b0cb16a94e702d8e92341ba116de94dc937b03e75b750676c1ee41719a5b27393886ad22c8b768779bdc63c9e3cca2da3025f447d28907c723fef3fbf13ffb943897f317dc7c8e91f24a2fb7562f455ba47ad095cb6927443347f251ee178b3dc8f2f8758beb9015d35d4e88fa8779968d1b91b466547abcf3da93939b70da917d8fe3d8a91d5f1f45b2dd46dd68436832deff8f3e2c29a232986a5d525a923a73a36c9751a7d9381a97a96dcb51e8608a0ddd72433d3c5ba2dabe71a95182ca302322b77b2d3aa4807b4320f3b02da17fc4e02c8b26e452392f947899624231e4487846e2bda5ab643da5aaff20104eea79ce96a3de55f67)
(pk 9 33 0x3f6df6ab912f1211f4a9d5b20e710823a320c95d628856154eda77f3832293de7e3d5e2d13873947d57c13827ca8d62570a5d72914ec42bea8301632744662db063e828279291c09d24ad5e0f2d10b97ced7d0cbdd8c3ce22f1f82d5b1921d8d4643ea1288acb41902a1b74a0ebeca923e9d148f8e0646e53744edc6cec5752e6dcb66d5f61cee90f4fabed928b1d1778f57b2a4aa4861396ba856c0a0f31bc9d83e89198f065ffc7064b6bd90c7b8c815d5cbe914b75ac276554a4749e24781db0f8b6adb062b8f1fbc9154a6b7525940831e38326c7f1e3a53eb583ced39d52f292f71a03f04ec336505438c605c73d2638b60a722fb3a899243d7c1e64ef77984e9ba4a256844b5ca04da05f23b028cd4505f2bac1f7990cfe5b5e57a480ba872e2f31ece03e1176da428e5fb79b67325f539be0f85c39c726fb97bab63a88a9a5ec8464e204eda317b822d6d77b2078255f37d3a7356d46dc9c46a9d8ebb6d93f05d7df263c3c78c61a4337ef23f109d5440f8dabe96c7b884e7507fe73dc64356b9f496557aa62c367c82d93cb)))
(br 145
(br 140
(pk 8 32 0x2d3e7d42839cec6ce8aa4b75f5e40b12fb931b2b1c1ffb96e9a2dafb725548167d8f016dc95d0cd5c8a573f16e1b2888843e7b8d3f4ba87e8619a2e4507f33f4f12d5e4c317461e78faf8dfee81f7156d4e0ab2ec75aaf6dd28a170557b63ade66759f9d58875458455aad84e623f0d9fc0b45ad497eb1092fb28035b460dd15a780dd456dc7f86f48e46d353ec2ade0a36b2f1ea7f9947459fc332ddd6e2f498adeca758f1a12f4f87)
(pk 9 25 0x19cd32f633b72398f3887e8c7e33d49b91a673aadea2ae988c0bbd80d7d0b8eff8fa403118721ced8a94dcf980b23952cae1163799587717591fc6fc35e6e2caf4642548ce1f4140c03eb6e8880bc467ac9e4cc6d4a6e8f17bb1bf8e87359017722cbbde8c0546b21db691d3745958a377738eebe3bf322cc472c2760321da3191e631c63ea706db88dff3a8c662ce339d467e2ec118f3b519b17d235f66f846c636c28ac1417af95237c885c46ffb6f1621c5eb2119fa97283515339d444a0cfa8b52d3c0b91e5a46fa050463e9fce8b0a6a9583439a50a47f5818b469819171ef3b47fd69f9e6037590916afb5098c9779bdc9a2ec4f716d1a73abe1dd198e2cdf0b91f0e0be510bccce634f188fd84df5ab68067487efe0579a2d7d33c31d7ee516574dc76c37f071669916dab4867a5d4c190abe1a7bec89916da66ac8154ac79f))
(br 140
(br 104
(pk 6 18 0x5f7e9e929ff0cefb79d0e25d0fe4beebc04f49b9ffa757dbe7a34548fe243d1ca36308a0dcf3ba63a187f36023585)
(br 154
(pk 7 25 0x28de912f1e5f42aad953e67a6832dcba6c47d0f3629f6e8dad2dc73d64316dec9a5b0dc5946421bca0fdfe24115ac647c38dfa6bccf31fe7bf5aad89d097449d4b90c993928e1cf4e86bc62849eeb524a3f07b97d528f3157d165b82b8371ddba876853eea1fe8a8ea456a0f05c901662f2272bad528b5db28dd525ba342204c36e516028dd12d0aa5976dd1f47)
(br 187
(pk 7 28 0x3bf5d3506149bf1f58eda1a36fe2d98e3dba2220d5e927b8ba8c33f9c3ad189a74dfa486f104d3be9abc2e33ff8ea274ce3c274911106c710b2b685d5f122263c341be956c469a0f8891ef720dbaa3a4b0aafeb2248f367509d25b55e05dd3eb48f615d302ee9f6eb11d9681)
(br 158
(pk 7 19 0x7b9ee0ffbad313bfff8372dcf3cba8e9add458f38e9874e836eae757c3a716507d253d395d3761a31bbe99beeb2dd8522e8de68721d8b2bc8e0e9ad61020e9bcd0feea3a2cefda841b9e9adc05363c62618b0107b0a89116eb42db9e9f3478b9460c76fe7ff57932b42302363d3d257f1e7893a4b0e970c4cde9a6a8e8b615baa357a4701f77)
(br 111
(pk 2 2 0x61112d)
(br 115
(pk 6 17 0xbeffdeeef4a7d1b88c8f31f301f1e2e139ff310bf127d8d0cdd881ff38918cd12ebed7fa67a6a29b186b724df)
(br 91
(pk 5 9 0xfdf43fbd8cc46ad9e9cd1c46d1abca37bc9)
(pk 9 33 0x25ca96e41d48a36eb57ce6d0945027cd3a73054db6de27d308f4bb4ce6d0b6ef483ef391fff23d52ec8fe5f5ac73098cd5b3bf08aeb89c29d7973ccb68c26479d54643f4c3ce42a3ff9b6db9dddf38d096effb97c685d521f08af4ad716a3a7ca2bcd5b4587e1ff71b605ee88916cdf9fe2149becbd83e0ddf397bf765dba03699ef4a47f5bae2f0ff8b2d65c07467a615cf7b5a8e9fe2710b78f3b3ff8e6956c69eeb2e5176a4abd47e69f6251aa59745916f3ad66e70ad0917babd9e615d477b9185f6b6f65f4cd7d12eeadbb42a765fa4a05aa4bde290ce3ee519d3f4c5a067495884e216523f68ead20e7377faf28f7410bfc8ead8ec8cf4ca34bb2e7fc0bc3eebf49ff91d0d6a9f3224bec7af633311b458b9061fd6be9b6eff9b6733df89bec2b2e3ce0487d2ea3b740925e8d271b47e5afe6247e2a470e9dec1ffa7eecaaf3de4b744617391d56a02bc4fed0b2709db78b06e5c1ab5e47525c1b85d953e6f8dc78a98f65c6cf4c696ddb1c941d1c5b853d245c78dbcfb8ff1225ebc9f933479bd2633af134927ac69a4c5475dc87e721cd6c8f5ec479fb484e929f313328f1c3afa61b8ea41941d1c7fc291e43da614de1))))))))
(br 109
(pk 6 20 0x3dc3acae4b9d2da470ae6e53d6bc85b4dc6df9026be4ba3fd33b024d922c292f39c16fdd5f496ce848f4923f0f2e4e727389e4523d95c2753dd4f4cdab63719817c49875ec2a9)
(br 94
(pk 6 19 0xf4c1e44ec4ce2eb2c5acea78d32d3b3a89c788f0ff243c48435f08cf8472b0af604804cbf4ccd89475e92a9)
(br 163
(pk 7 23 0x1832b647e0dd9d4766c7e3b635937e3b3bcb2dcdf90c5b7ce428fd8eb1d4702d8501a471a60c350e927624c5bcce92c163b8f0cf1c51f9c348fe998e03671e9c964e91c270181667438ecd4982716c64bcae9f)
(br 105
(pk 5 15 0x8bf4c8bacb0c0b5f51e36d924b7d520533b0626af)
(br 141
(pk 6 14 0x13c7578069b864dd34b4885c1f6dcae23a3548e5244c7eda115f7e91406be1e91a8e52d8afe4c469ac36df4d7da692e630a472eb6cb2e1f4b6d37d88afcae236f)
(pk 9 30 0x13352c22ff7586ac4061349fd3029fcc71337ef296dab4631adb244941efdff8b47bae95d0e723e8a3fd276523c45c7fa6c44c47c5a588abe2e0ef8e965bb067f1b496509b39c95bd080cca1728b2c25d88b77a845f6eea48b60c8b8f5aa47307e55f2181b2e744cdf053970697746c4f48db384e248b1bf1226173b3157ea4c9c8b7ff6e8f1270bd6c65173b2318c8e08e2c639736f74efa638dba31157c8b91efb2fa6c63124ba392c9bb11e789a928a9663e41cbd27d65c9fa618bb1dd15e9058702e263df8165f58b42090d56cd0cb76491b44b75b2c39a4d03549092cea14f47d6d0b1d5bc8824ec9669adeeb5d311fa42693afa31c454779eb6d658f4e8d0bfbba5b23fcb1fd8d7d5a3f87eb69e25ad448d32deb5bc5aec4e738440c7a5b527cb945016accb019270cd31305259464e68dab441ab69a26f2c34b6298c0b1b85c4c73164b435f40b6575066fde58e98c44c9cbb65ff25c170315976c154f08f0c1a418eb8e63c79e9ed1d4d99e1ccb893a5a4cd621eaf))))))))))
(br 141
(br 163
(br 126
(pk 8 26 0x359631177bc3bbf8ff624c74824b33f22ea441f124f99a47b146c57db5d348327e7f79b7e3638a146ad71dc0b6e7c83f63b42e832df8d9fc7ef286124a78bc8fe8536c44c6351d6743f2e4692930b8ef1e710c8193f8fc731d66a609cb25c91a7979b2f5e06714a69d34abd2d2412f305cfc9d7f65f0c112e98bad126d83bf8852da7559d1586ff8b07cdbaeaf9f1bbdea90d7a566c557a5a8e267f93e3ffbfddea3ad1825e67f67)
(pk 9 26 0xa7df07fc16712d9f2bd48efb39318edcef849df017ccf9df6d95b2993fe70c61ab60522c1b1d7b3a8990cefcfc5853c32d6584ef33abbe7fd98634b9fbdb150b25c857f9a67f60c12b5619ee4bc333b179c930c7ff7d3e6a4110ac77be228bc274fe923d9d58529f7d8c8bd8a346c7fb0cc56245eb3791ffbef718b461f35d86adb07165981027cae72f530fccd79f1baf152038e9f8f09fb5f937e7547a0b7546f3657da77d0566dd07cc5b2a361bcc4c6cfc1dcf3ef7b492bd4114a382e3c7ac78d4776e816ea3ae5732bbd2df8831e3a6f3e63cfdd853ad184e17241f49de7505b8ed56c479f9ff8e6297b8b6d23fca2a7f97b147447e38eedd02cdfa2a5ca8d23a180b1e6d7eeadbd222530162b11b78f6388cc6693fbc9d55b29a2a7fd9814242b11881478ef8f3f299fde691f0c02c31f9bfaf0e56f6571068a87feadd51bcb5d3fd5e91d6b6384e6341598ee6c21a9c919))
(br 139
(pk 9 38 0x29e283e176245e6eed7477c3710a13f891db3867f9d0d4799c5ca4accea5af7c8518d8a1a8f4933bd359d57fcff63a3956d5256c7fd499dff3a83e97056f1ff9ebd8036b1fd244617af8ffa29b6b789f7fb14477d22f25c292beb525c8bc5d629625a48aea4e884e3bb8869e76e5df22b8ea8e6dbfef78b3bfe5ba7119e496b22fbe5872db03fe457d375b8dbf4a24af9fef744f7bf82c9535fef7522d5fdd1ff34ef713fdbc9754933fe99bbe62160ffa6efade02cbb6e45ea3816c2bcdb28f33bcbfe893a9fe939e1653eefadf0498f7efa358525379314b3f25a0ed0a3d493cae1d4b7d6fbe02b39bf52b82f269753eda5533e298ab51cbdd0b2ab3bac12505e174fa94931fc9b3b2c7bf7cfc0f945aad23f9fe3a5344182f7a9bf3499c7eddf4ccae633bf16a52374934df219db2ff945f72763ec2ea5c6778bcff4fe2bcade7ba687d88b7b0d8a7fbfe786aabe6113765bad0b174d267364981af)
(br 109
(pk 6 20 0xf49b63f3fdff48ee22b0cc13d35f554566720e3a8967932d7977c894799cd20bd4c99ad8cfb49aaf9bbe9e187f5e25c4cc65357d472bc88a6cf95d83)
(br 123
(pk 8 27 0x1ef04821d56f0f9ff797d022e94cda4afab79e93f17412c77f06ee9ee0657d89ef54991eefa8eef9a32018dc39c3ed181b91c3bc6b7f7fcc5254786778ba7562ade02412e7683d3dfb4557f793aaf6826d246434c7efb1d1ca8d6f3a424bd21f12e041526c362aa94c062e0bb86260aadeaf8b96294c06b67783f826fd483b27b96f16f0531f7cb79644c2c9b0acf645a186c590d7563a68d3c37f6daf20b1d5e36f557c2eef672bd051ac2963acbbdcc61757ddf83)
(br 97
(pk 7 31 0x11e7e69869d14482ad74598c8eefe13533ff1c8f3abd30554a58eb5d449641ab45a44bd89c83b42c91afa2f6caf8e22ce33c988afada23923f95833863fc838f3e3d3af88b2ba7c164fd3a138ee22cf39acc64418a7b434ce747c80c87cb36f0464e69b0971934b8acde4ce82b794c4eb6ef9e659178331)
(br 156
(pk 6 20 0x350edf70831488d242e715bdee3f96c520c6b63a0fab6266dcae59bf8c6bc8bcdaaf4b139f67a2d5f)
(br 136
(pk 5 24 0x18d5f1faa4bd8c9febe80cd8ad5f8ef4d8a6fcd2f2b7a6832a6adb893f2ddf01)
(br 111
(pk 4 8 0x67ed96f28f33846bc236f168653e4d5f)
(br 171
(pk 9 33 0xd4dc99dd738d299d139b1d479fa1ce31d61a68d5ff69f9033e4e956c19b316a3f2b83f1939064f3b720c1b54318d106396575559e398563aac123cea5663b390566f2675cea28b27562917f6d00c75164b9c9bf87c122302a8ef482aff8eac5e0d5abe8c82c9f9c85c9d220daa57d9cab8e23f1e08c323b5b7a30aff90b84e1a751658a0322bd99ca3826d9b4a4034301ac75f4a275f4d349c9186ce795cefe929af713d90b22e415449b61421711aaacdb2173046a5b6f0b33f295c738e52be29d48f77718a336f56c41c7671d4adfc192223032fec74976cb2b90de456233406db523147a6ea32f2745547b63ab6fe9a3c8986acc64b23f82b2b9e70c875e16c698323d82e7382ffb1c9904837a67fcee433f05e07b7f599fe91ca67513c7aadd1588f7fc30484c320594d5b119690d3ac506e171a84e0bc12d96eaa9d14df21e98acb64c86aac3af490df8ad1e2ee1a0ed3c93a947552927563df40926a2d1e32036eafaaa20d04b4a6936f0069a328f1cb6524eab7b1c5d29910fa0567cf0643504ce433aa4955538e0957c06bdadeaf9f)
(pk 7 28 0x159526775e570662a630d1f8322bffbf88cefcd12e5965db233b14793269d24b3ff0c1230c8ed059a365c27155488accce37f8704534b77c5933b6891e0e1e792c32135be8d353a2248fb437c84c26130b36f7f6d191fc2566674b54fa629a7dbfea96dc26c54ae6f8252d2482f3b4093a4da4419f4c82cfee014efedc7f894d528f66fde98b26da483ef7b7d78ff9f))))))))))
(br 145
(br 156
(br 180
(pk 9 33 0x14e315f40c4cb479b0d4acd5b2dce699132d3f6b806be8068f63b4ada3cc5ae9961599689b19b4d806cb3e6bbf879906bee55996a689989fc7edb5f1be6d8f27d677d1b7b8cfe6eb134e9686bb36af69d310290d54da0b21551dcdfafa4be2309ddfca28b1e5748bc5b3f8ad23ab6263f5ecedbab7ad6dc869f3d996e6505884b73cf73dfbf2c6e72b5c9602f297b6339ab6a37610cd18c0b8f23c0bcf2a48f3696f73775f4fe214d6d4291ecfe225899ca6eafcf94e2ba398892eae447df69f02d44d9f716db93dc69b74206590b28f12b8ed6e6cf100d662e9e20591c17212d2472dc419a8764428fb552dd72b66fc272dcb48bc2955550814b5092e0625224751b65da3d0e2b05c0dc4e99eec2aa5aadb5db4b90dde4763368df7646029d994463d662156cb73cf777a1db2d71642cd3bac8bd974dd5f9fc3)
(br 171
(pk 6 18 0xba790ebe6910cfccaec430588d6f31d55b353e3c8f679bb9bf59b399e563b2653c7d21486ad98ccebdaa89c773e59909e7b48f55eb2d)
(br 207
(br 54
(pk 8 25 0x5ec1060b9653bee1f55f5f556e9bb714d0b34f3dca29bf772cef9d908ba65977ca7d6c562eb8a6aaadf32313cea45928a43b4d753d7b6d134b3f3dd7d1e7967f5ce516a5973ddd2e51594742c82966c40c1d3663103c315ff75561a835ceb41881a9e01cb131182b74c11d4e9699ed432dbd2cc376aa2b53ee9bbd3a5b9ebeed36cb68e824a211d28b3128a631f586eb92c8ee00f6f136adcbd919b5c5bf3d23401ed2b027c39a074b32ca773c33d9ddad35d263496897a97aad75c774fbecad87d6d57c5bdf5576e23f18be58b70c167dd4765db2067ba8dbaa7a5ee43b79f29c54a73c6fccfc38ba50fc5bd9e1)
(br 63
(pk 8 24 0x59d1c6fd678636ce439a0d52e25990952063b51f5b08ed1e5d0bb65c4b2b7845172d71dc5a451deeb726d8db02d86a0c2e8b9165cb8aa4a9871b673e93bde92d47d18155bfacf34bc3ee19d6a3fd401d4da817bcc760be426353ddf4b6799cb465ee9884c65b87453f947afae7226d2ccb75bdb23e86b50bdd86ecb3cf087090cb36796439656a121987b2066a161b5d1eef8b80379c39b75c22832503ca5bf727b9dd84eea48f5bced552e9e7b2abcc42f5a642f884df8edafa5521cb32b19b70867963461a3f6ad32aab691edb7d4b04eb4dadfa8cb723cf61aecb36e486138165a67618b39e0d2da7df667966c355760b81b5c37f86b4cf43258aaec174f0575efde77ae9671de1a5)
(pk 8 23 0x1f28a07b202c52ef85c3ddbc48e06d904eceefade2ccb25887656f0d6577cb7599ec0d03bec2e432d4799dae25263a465bf0846965bb474b42e226bc8ec63640e942c930f6548427b1f43d96486a52ae7996fb1bf63b30e477cbe631ff6bd63cb33b07dbaaa26d95bcc6cf51969197b9607ef3e7a94968d427b762cddc8e5d377f695b63c32f62137e1a3f54b6e18b1d82e977a5b26d8c785c7dc995290c2737e235f4b55b57d55ee766723ccfaf4f)))
(pk 8 23 0x96b36b82145fb445e2e5a1fa59be629dca61266bd3cc30448334a74c58ee51bbd559ade7b5ec59132d75ca5869bf764f9ef963ec506daee3c107943bbba92bf0e37e5f6cc35c555ae9d47d90dfc759ae4ecd55355b2d4b2dc843b109fecd1e434e88a3ed0f9e75a5a3ef081ef2c799f8623552d56c4cd732958b366961da5a2f11acf688bf08210f7865a8f0a456e28bfdcfc774f8b))))
(br 165
(br 146
(br 135
(pk 8 25 0x4390bbc0bbddc87656a730fc17a36bbc5eb7bac0adf5dfdd2f3760b61d17c765a90dce16f11d05cef572853dc2d8bd3cd796438460739cc1cefe0847d47a35bac06eca796ceabea584947ba9e53c3a43df259fc2ef77051357d119cc0c93a2c2e7f6bb5d4b8dd97085165bc0af494f461cb0a3b9f4231a791ed2e45d282fe639bf9f88524eef5a0a861cba37e8f761ec3f78bd16b39602b2e0977a2db34a73c028699e2e2ead54a4425d3767ef731b2e6cdb85b1777cef8dc475f)
(pk 9 30 0x474852d5f0cf10beaf8fac2885a845bdbcddc05ba88c27141f1b33ac0c0502ef6294f167ab65bfafc87f96f7d09ceb4f15b59f9ac9aea2d323191b3d74c0b5bc065f7ca8b1e37eb377b3d3217c27506af9d4638f1bf9603672b2f2c2acd1e031a294a9d1acdfb5d4ef15aecf2a538dad0a01f7c7b8c96e033776ca835193242ada74b9d5f01c786aa48fcf7980b1cecd8533a9e5ba35a494eee7556d9397d02c73f2234cc7815c69164beaf83e91cddc368e29281516fe057f32b2774ebb0ed17d29473d842b37f9f8a77fc38875f6371f9683ec2a3ec436a19c3dc7816b3793a83484ddca7cd1d828a377be748e3b8162e8b9b2d09fd466fcede91dd475662c426c829bbb2ea7a6b0a795992e8b074e73c6fd6f6a1109bb9d8eea380bf21a327e631527e7652934d1acc5ea79fc6bc98c6337e3dbcbfc8509474fe3ec0582885aedec53c1f438ba9a3bbcdb27f109f9dbc89c3b239f3610a16fb90afaf343bbdfe24efe71afb5d3cbae9c8d72849432cf25d16ce8af82cb37f796151e67b5d7))
(pk 8 26 0x2ebe0f28eb21bb34552d850dce81bc7759f87e1b7b079d4fa2a6b2850da3cac3eb387556d9d23b5d564274588532ffacc7e3b8f7907f11d877f8e367e21565e53e0a33c3d7b454ce42816c2f7dbbb1cefe7abe3eafb6151ee2a55641087917bb54a7c7111d18ffcf3f818a3cf428ec509c6f69d0fa773229e426c3ea8dd4affb99d694f77ca55bae1b63a641b3f3b4eadeb56e884dda78b40cfac247eb86f3c2723f88ed85ae79d2f897c2bcddf0dc557d00b53afa5b9f434dfbc8b6e2a3b0a2b61a319))
(br 174
(br 155
(br 146
(pk 8 19 0xba63bcf8b0a102cd34c85f117d7ccf0d98fbcf5f4c4df8bb78c74fe7437cfcba79f35660310a69832b307c7b25fcf1a546ec3b51e78fefa37ed419713bf7b8f6b7cd33c19514e9114d92cdd8f676de60ba6ee2c5fe5bc0b5067457d599b7018a15ab18418b7edf3cec196fa647f91782805dbc5f18816dadbec87f593cdb6be5f42e3fc31d9a4767fc402dbe745bc0cbe92b96fbb737c82fa9e0c9f8155f206b3b23ed662ebebae4dbabe9d1ed4e76284dfa8cc6f3ad876ef6a78f6bb6696c9cc20d666f86bddc5d327e6336e7d0327eea16cdbe79d4542990f8d30bc771bf5f07f5ff31a5d9b)
(pk 9 33 0xdc9571dc4fdff1c83b16f222db6d971da0587e6df0d7db5d1b68bceaf9c0ba78d30b67e756d5db46b7fc25e373bc8bc44d31f5fe0569117462a1aacb822dfbd87e97c30a976c92b82fff36451d39952db864731b9b273877ba8cb3f326ddb2a950af61f09717550c82a0f88874a06b5dba7a64d82eb49a64353d973fe542995ecdf3654cea9c0ac37f81770dfb955ba4371ac2fb8afac2b78f6adb186c1af38f3a2d06ad835a57d1e683f712e7b1a3b9e3931ab2cbbcc32e3b754b09e4358bb03e61aad3d86d453c363f6fd1ad566a91156c2f866be02cf80c7922172d97781f0be18ecd5faa4477ffbecf2ffe572be7225fdccae567cd18aa7eaf8ef6dd36b8ff1d3e9155e752a78b6ff80d74ed4afcf83987c3fc3e6f82f1dd8ebfe2d90631b4c63f4e7af66da9e37ebe9f1ffcf761dd7bf34c9b23585f627998e167))
(br 158
(pk 8 25 0x1ee7446ee902db7da45effaa8595aeb0185d4f45ad4fa745d1156c777a40efb70b31679d4f5a3fbe96e3d832e887f460ce4e031df8676819067dcc657c16b4c5fff0ef55dad41953e680fee9b508509648bd1777a457485cf369df5877162e03237aa9abede6058783b5d36dcdbad159bf1f4d33f31215540f9a2ddb466d1931b50a7f2b8df0a41e774b6e797d62f6ba9f0cbac2851f66d0a9885942859871d96ddb4c80b631debaaf91de1)
(br 180
(pk 2 2 0xcc667)
(br 197
(pk 7 26 0xfbb7676574583d3202852a90be7f9f8169f38f5874db2b43f4f96a1d3223d74d336e3e8f6d76a8b42e0f9d046736baa9778fdd8ca3ec33ffcf9fd5521902cb41e55eb2cfcd95f68317ffdddbca92db5077b7f51f4cf5a6dfac5a327acf90d5257c3cc76d517e3868b29ad7)
(br 146
(pk 5 19 0x6e4f521a74464da9c77339db5c1e2be429b5069d77e17de6eb2d56c066263)
(pk 9 32 0x1d74f22f4eaccc60f8150ed97a87e2e7536e29f06c648bcc2f87f9ea757c75fabb7fd5b338ff18c73ea6d36a35ffc11dcf36b7c7f98d6617da46f85f9d2a7ac19657ada647fc59331f6b79e66fadecf31bad179a62f7c47ffa917e15a86819117b073e79faa8dd228e8b5aac1cefed7402cfc0a6fd1c3b6bdbd4feec3e97b1a2337e756a12e8dfaf87e696babda755428e9a4a45eafed0eecd9fe61fced0e3937ca3e7d502c322245e2db0738baaf8fa3fdba58c3b73e6f1c76a7b104dced85f7987316ecc60fa676ccdc2f8e595c7eb7a75c51f754d31a677b4cf1a0dc38ea790a1de3b10c6ed4fadd181ccdd54ebae4ff0d54ad48bdff11636f66adceadb0e383a3baf83bfaaa756f1cc45c0b03e9dd4852b5b3519df98b39d73e42815c6b234846ebdad4217d7b21584575590d550327c31cdc5acccee29d6173d5b02c3595d5f564cafe66311a8c850f17dd50897b3fdba46319028b66cbdb4c238fb02d3a3e8ffda2abb51665c4ee91b45e4cb1266deb52abd43c1d9ed17b5d02c56435534d3a2d85f5bd527fad4fc7fa358187f5b0dcfa9ef77fd684b81622f5196caed8147d3157cfeadb3cc2ea9f6bbfe0f7101cd))))))
(br 177
(br 154
(pk 8 27 0x44ca77e94b54ea3b429d084852d4ea1ccbaed7483168cbada84c5fff10c419b4541b9ff32b9f9f42bef4ffd6885e61763a75ae8fa1e45b2b9b9196bafa0f318d3be369d7a4850ff5d9c7fcebdf657319bf4e8fa1ab732cb0ff3da2a36761487bb7a75f38ce7d4e71c90cdfae70c9d13aafa5b96437569dff3208e9bbaed852d425b8ee0f24733cfa19047497164296a19d0b25b506ef9a6079d90a2a37e567447b215552cffb10f65ac61655f554b77c44c6f3ca87c3)
(br 155
(pk 8 25 0x8c6caf846c60b9ec196e95bc270db4d7d2ca742cbcb5d3ac26e9fbf2bf3e62a2bd2697a91b95a9c7b6f8f7e77c59a29e718d2e46f46c2991be37cb27488df7e799b38bd566613daa9d5ff6981f4b25d6e9d5591eefa2a7cdaefbf1d279dff4f9be61d1afb5f065df3a8d045864337725ce8b1cb13e6f965595bdff63af51b691eea92cb17f9c4f5a93a90cc51ad95c35ff1ecfc9f57e94619fa7d85657319bf59bcb5d18d6417cf76dd882f7d05fcc463f2c861f163639bf6ba3a9ffa4efa5c7b528590b2445d61551feb8dbb)
(pk 9 41 0xeb927d9eaa1ebb60a56ef9c0f8a8476b5dc31a6cd59158b7677fdbf09c6ff509fe0530e1c3fcae39388467595c975511bd2c2a37fc2cd28acddce8b1aa4c36252a1bbe750c968137be96546c63f27d6ab3c49db328c6411e18a4a574554ddcea6fdd83f27448e7e5959e794bb2c75d61650ada52cf87b0859d743f762b77c91dff98aa4865a7b0ffbb1ede7867f4e8ba0c9f8adb29a396d991ffea3fd546b5c6736b7855363ebbebebfeceda214c8778fa91cc6f9d4a41ffd3eeb6ba6fc6d55d8ce77ce8840aa50f174c83529ffa3c33fe0fdc9ff16dd6a91b1c987c62ca96207ad03c6cb469df57d4a76625a0f33d647feb26fcc6ea7a9d4c5465acf564ac76c34f968c8ed5585ff07e171c0b6768c3f0799e7b15ccfbdc3f5f6592ebe6ee590494b128ffe2dd9c7748bcc8a3763207b3f69b61d870cacfaade430d1b4d6bf9)))
(br 170
(pk 7 28 0x311fdbc0a9fca6537deabebfccf1062f9dfd610cb3f80a060b2c7443ee34170285997852be1182b3976d3e03247695ab7730cc83fc985b48546b1fadea90ceb86eecf8630cb6d3fd6aeb0a3a8d6b79a6a9eaaf865d6aaa38847ec39a6d21a68f6eb0c8857bff9d54a5a5bf1ced4f)
(br 154
(pk 7 27 0xb0fd8fff3b1905dec3eb3f783f69cd10a2731c8d5f3cc84c726f79a7549f6f311a287f0ce3f59a4a07c323ff7e780583ace77ffdd6cba1835946fce8fb9d9739cbacce590760f05abe6fd54338eb46505cb211476cec56aa7eb9d9e432d54b1e2cdb5cc57d3a96ec34b)
(br 180
(br 178
(pk 6 23 0x154ed88c6c05a35bd370dc5a9c0643064694e3fd76196f5f5af67943f539a6bea75ff3d6de9a7f0186d644286cb109883cd2eb2d)
(br 171
(pk 6 17 0x5670ce7b75ff5ec2cd7ccfac83f23f3ca164851a02c86675edb56f24eff89cafab3341979d5759a65a21)
(br 169
(pk 5 17 0x3d4434dc5c1669282f595484ae32051bf5f2c96f95ff3f83dd6212d)
(br 186
(pk 5 16 0xba6ac9b3c4b267ca42a7406be9c5679e2b32d0cacd563a212deef5f5c5169f192d)
(br 101
(pk 5 17 0x865906675196ecf717642aa8642e7699f1661d648655bd917ea2d5ecfd6f)
(br 187
(pk 5 14 0xc82c0b7bb36b9d1119667b36cb77ff2abe21552d)
(br 136
(pk 7 22 0xacb7414860319c5d5f076d9d8c0576dc8eecc3bbd8c8170528a8dbabb6f31db7bf118edec333a3395fda91dba9d4b61554b9b925f6d95f368cb8aa9b6dd33a7e6e57cb36a1e25b90d3a1671d7b98c33161646f914bd71becf0be9d0e6592fdcba423161675d85542cdf17b0a3d96fb233eb3ffca5a3b21)
(pk 9 25 0x77e79becebea7d4e3fd6ac2cb30b10152f9433b1d7cc3660593f0b2ffcab551953c554235f22fda7f27459599bba8d84d304742fa5ab2e23f0336cc8475c32210785f5dece37cb37196232b27e79b77339461917c6c82b8e79645f4d917cb27fa9cb7d72b26763953aec429b51619714e90e8ffe0beaa0b93f9e76db945b5cd37982fb138aadf4862b3c6cccb6a1652e19f3d8ebccc53ebe88d660f428aa366f60582bdc46ce437134de7b467ff88432d25a6d68e877c35ed18adcdb6a4ee12ab193a5d02eecdddb53eaa87d7176c152ece2e9966b99d46b447395423b5a62d731a7e2c2d76dad421931b098b5f720e89b3b5ff94427f1b73c443c1749707f3cfc4e878b85739e5c8ff6318f5d325a6ba0584e3b85f7ce34bfcd971ef07c6d38df62937d3ec28fdb7116a19b842ef971fe12bb4b180bbb64e7d085d1720a45f22f4e845fe3f2d0beb814bbf65857bb2ee8976d9e977619edc98fbbbefc5c85e472d39a2d3ed28417b5085e725db71c5b72e9f7bb6ec292e745de8e976db4ff19350969b39e2d2e469171ec2f9a60659c3))))))))
(pk 9 33 0x10eb22a9fc6b5db48e317ffd476140b77e79ff19066f637ebe33dee8d6573e67f98276333dd8058d37e1390ac28763257fccea3eba20cc92876c642ea103427bd9a4b60d9a54d643b73e0b88c7b09cea6e93bcf2bfb43d99e860a596136d70cf0edaa90a7e234ce51bf7b0b2c633cfe3589a7e3e8522355319062176a7c3f164d9dab7af6ff98d3ed3079b539fc06213b9d0f7d6e213e5ecc6ecd30dca6db406cf2ddc5aeeb670bebe9896a58ce036a5d6ce33910a59edb8e4c6c676e7dabe6996a8c77028fd2392398d5f1dcc5f477cf540b614ef564b6761c98ffe02ed10a45362ce74f60ddc92cac57cdb0aff9d5bf0a95ec85ba148e5b7519b633c7e9ac2733aaf6daeb90bea0cd2f5aa51b7eca86afa75ffac95f07afa96cac2f4cf9d814c7160c60acf95c32e2638ec3))))))))
(br 139
(br 165
(br 103
(pk 9 21 0x53c25f3d9d5e6dea5ba2bce5df4541f95c4bb64595f6cf49c18af4b9456dea489ef0e6d5bb662bd2e0f8b43ccaf836e8ba67f794f2cee477c3d53ee25fac3ce4b8a65d7baa83b661cfa4a9eb5a8016d6a5eeddb35cf4ae6d9695fff3ff4f8b2a9b75f6d09d1496edad7cafb3c566dafa211740ed7e14755cf1e07a590e7fafb7d81f5ab3d5b6296b8c58594dc15c7256db7923255cf74c0f927f7185a11c99e4adeef3a92ef77a624f2618b6d95f33c3f7429cb1d43c4baa7acb51354a955aff4c15ad16e787fb965850d150dbcb5dd318efb38c5dd85ae99e166df5e374cd3dd4c02d693b1e536ba6146d53a229cb21aa574d6bb7d1e76ea245a72c2e23a02c974dd5f6ebd225f0aff868e8c7e29ff3ac5b57fdd555e1b24553abce3a8572bfee392d7d255dd2df5e6ee28c6d085979dbaaf1757d7a62fd319)
(br 166
(pk 8 26 0xc5db0adedd5544ad45bb8cb5544ad47208a978705e44f9964a5d2c4a27bfa44b8796691dd4efddf4c014b617605555ab0bb26de9e53d7d316aaf6c2acca7a9a5b086f7ca52765a02979e1fe02f7685d725859e49aa05614b5bd357d540bdf3e8f1fe2d64bbec575a9e13b19d82fa5c037d44ade4fe7893e851e627787a5964dd4bcae5f7c89728b522aa9fa607552b76140a5294e7c514ed87c6dd4d6bde03f3e04c76be5bca9b5964ff92164b8a7de92c2abe1e29a9c0aa94faf6f4d124fbfc1f4b1ff4a53af39f947f83e760217c0b80afa8fb797a6b56e9ba5e692ff49c0aeb25cc50ecfaf)
(br 96
(pk 8 28 0xf7e1545a1d95739ef4f2c8cb83f1fe99ef7d23ed4f7389ef94b2ebd742cd49c595b73d38f059f9c6afbe60cd53d3533de94047507d69ee3196bfe327b8babe3da950e53598086aa7be53cef06538a65ecb30f9e3be32aa7a79472cfdd06708ec8b53e3c1eb55ad12caaa653ae79970a2b5494dff61d91eeb37f90ac2058fac186afaaaefaa5359ed915bff2405868adb20fabea7bbe2c809dcb3dc8f765302c0fdad2d6ad7555ff0c5e9074b2e2f77959b74b5961641bb0ae76bb1671abe991604194b2b0640dfd34b927bf7c6c8f6b9cb2b5be7553a80bbe8f02e9e1da2fd30e7be0ca5cae24f1678c72c04977b25a981771ed4aaaff99f945b7960c2cd3d95ddf39ef0fff7438685faf)
(pk 9 35 0x6507c0f8fff4c07d6be9e56cee8ff75d39e9d7c1db1aa67677cba6ea9ef4cee94ef8659e044dfd375364a707e1ca53cfef5e376bcf7cb850058565f3de9abcdbfbd98b22bdba0402c5eb316a8336a76294fbabc42aa57e79efe6eff4cafb31646787d6ad903eb5833ae9c5d016a6053b010645bb745ad53728bcdb20276af3ceccb3cf085a85a157e14599c82916687dfd32cd17ca494aa296a4be2e964eabe997d3a0582f95e42704faebbe63de5ac3e22fd325f02fe9d4bbea7ad637173c5f58593d87bb641fa2c5d2945055308bc0b16cb72c8f7eeba706b6d95c46b2d7d3ef6854e873ce0f917bcde48531ce7bd2b66be0a3daea5978d6639d4ef276cf07c7a671f4ad606e5659d7cb31aa4a5df2cf3cf4e9fdf165ce97c0a779b2720b36c178137245bb31ce530290aa78b529b2a16caeebef0583ea76cbdd9eefee8ec0b21fd3af039b50b9da9ccff2afe84b722c09a192a5c51dea6afbbf5459e855405ecbbe2b52bccabeeaf957acb376021e32f9ef36ba2ead4ed5eaaeb657c2801eff4f0cb0f32de24beafaa9e7e98eecae76bef98f))))
(br 156
(pk 9 27 0x1e989c62abe4861ab7a3cf2b798abfdf12ef72caa4efe7a9e55630b93cf7cc59f46b5ed4f3bf6f9d0466c93cecc31f2ec62c20bd6ab7b493a6909c2eafbcbd38707ec35aa8a357588afb35b555df7f10efed91179bdcefadcddc318d5b7a65f6ab0e1a67d99b2adbcfdcf7dd22c0f90f3c5a9e1ab3f9c3f987e74202dd3fcb63cf0de94d3bbad47ef4ca2c3aa485628e4c379d96218fc9a7090eef98957ca5ebcb79df79bf8eef243710d4f9d8734f2d47b0e5730d9f7635bb554d5f4773ea53de50808ef645d1bedd59f79e996cc60b911bf5e1185aa4dd2dec38b478bb9e6ea5f1beafb538b0da42b07ddf77abcec3588dd1b7b267f18b1c844d36645dbc872d8460b23c73526f8dfb51fe894905e8737fdcab5e9719fc5e9f98441cdf7d33487e21eee792e05faa4bd49ef3e0bda98b0b3828bb6fb8aa9b69f18fd58e83eaf9eeea737c5ca2eba56cba5f4fcc54314523e6b50d5ef5e65c6dc5fa605c89bef726fb211f3657dd3cd868fc21fe468f36d0e70bb5d1f90d1f6c245e897128b3eb54e82fe99e9d6d355ec4bdaed8b22ebcc1797b223b1fc3a475bd3405af08cfe79b223578cec32207ce5)
(br 177
(pk 9 25 0x61415f91654f0f7fe9bfc6f9eecf1db3dfdbc2cbd23dfcf9df36d4f9d21ac1765749d96725c31b377d95cecf5174953ccbb0b6f2259ece0a3b3f54cae3c80ec88b382cf9621906472f52b2cdef1665737ede374673ccff4f425529d2e9f7bb645b7fcabe451f9c939be2ec3811d53a765d7a3777b88c4f77a6b7f93d5f38d7a6b5f92b0afd25bcb26dd6e316ef79de7752a48abbad30d6f53b3486a490df394585013dfbea557b6cf2e3b20be6854edb7ced957c5d5577afb0e7a8b2a3aa525e91dd4a687d3f31ff0d5e6f77f9a45d17cf4d8bbd4a7a71285844337d2dea65bea9be9716f77a5c4bb7cc69e685554f3485953d4dea15aa889543c2bd092e29ee94f6f08387f4c4922040d8abcf7851742470aaf979455cae9d2d3be7b455b5857aa495f0eef165e9abe0f7bbfefe59b89a435f3884273ab6a4864032c3cd9f1516338d316cc5c9fe7679d7b104fb27f657c2338f4cf753013fc5616c6bbde795554a674b9fdea5a0f8f0191be983f8df8a4b65f3bbd8552da25cb2658f4f9e9dbccb8e85d0794c32afb177cb4fecf10cd)
(br 163
(pk 7 22 0xeb67366a957cdc5b48b96338547e799e9cbc52bc0a3fc8626708fa69f1ca3fcaa986a601ef77ddf9fce232777064f2769def34bd5ba7a72d553ea577c8cefa3e6a4853d577d1fe55e79673bbbbd3e7f988631eefcd11a3583bbcc5f315321524d3947177c867a6150162f9214d2f34b0a3aa946b493fb64a6671a1dff36a142df3b8a4710864729f47f952a5e57)
(br 135
(pk 8 34 0x6794c6ca984e234e8fcf3bd2f4d4a2b4d21e85c5df25cce6fcc634ecb3d0e7f33a6e751ec721977d7d6571dde54c862b59b5d717ab6d53fdf3bbdff47ade1a342678d967a6535f4c5a42c9c8cf22ce29835e60557c72f796ff8657d4d5b8acabc4a732fe71b957e729def6f0b2670d15ec8f3536ebdd1262a2ad42c91bbee22b5bd7d7a80a6867bcef33a173e25c2ca9986ce034f30ad74db1dd9745c782ef3529064fc0acb8a69777bfeda0bdbdb29a799649a79d523cbb9e29d994509da4f4d35899e22f70b33e5367364082909cdb15b75eef57a72fce52d)
(br 103
(pk 5 15 0x22c17f3f3d17df05eda6ebbf3a55f32fbcae5ed9ebfcabea5754a9e75)
(br 183
(pk 7 36 0x52914bbde7867918f91dcd2432dc0a67ca5952a1dba9f23db6a97a9951eb790be98696f2b75df414decc31644ecae61d3cf4c6fa5c642c9180507bcb87e47708d9eb30d79b491ec4198d6caea953cfc19750fc842fa73e53ed74273d32b0d3cc5a9595ceca9a780b61ee885661f8c98baea9e69679cf6570c85923549e75442d7427758af6a48c3cbdf2d4d)
(br 96
(pk 8 31 0x3e1de6a35ade5a1f83b723adf9576c5df202774d7ccb95c172d843e7abe2310bcdd6635404592d1a38ade23ca3baeda35b69a539deaeb48e025aaf191e999c72caebb6da87377f221348558fca675bc073cdf7598969efcaa8f614b5e68d6c3cb88fcf1092737cf17bcd39dd69d2d0091bb1fec3ef9546eeec05e9f785d55960b7cee2196baf711aed927598ba2c8851f69d2bf6f3b2ab499769be3b62eb5f52c3fc5258177cb6f6925be9e329179eb7bbfd348e0211493accc66562756570c86a6fbb3d31aeb3d3f503ecebdbbe2153d24b55fff)
(br 154
(pk 1 0 0x17d)
(br 174
(pk 6 19 0xce6de51b6df28b52dbe982e054a2cbd5d67933e79454d2267a6ddb2af98ce06e56d8b28757d95cec42a9d91b68b8d6232d)
(pk 9 32 0x35d15b0c0ac299d5faa6faedaccc5b23fda11bf2840a8b6cdf45b80fa2eae78fdea6ef1599d97da52551aef99ef31fb6e5644e2aa55c35bc0a4377d664eed231d9a59e5d3cdb6d42bf9c29f427f919a16728b6f2c89bec81089dd6737dee06b1876d9db554418fcedbe7159beda3ba526310841d5364b22f8dff53dede6ef4508337cffbe9b73dd8d97eb13e597aa2c32aaeb77c442ce18fd3a7a95ad36429e8a627458c323f2cb756acb6b073b2c36d9b26715f9995e6d97b99e1c165969c053fcbed5671fe566de1d4af1f61c893cf810725959a2c1943e1945eb08d5158dddc8d2ab3916db22c0e786de85baf575bcc2cfb80fa75e6579bdc2187552a959167ee205e1c76dd662164e996b75e9e1805e1b0a4336dba5b95e56e21bb2cae65af83b795b97a604d0a1caff76196fdf9610bf4d9ec3629e9b3b64593d3dab537cc4abe69794bd83e6e9fb642e1a672e8096baddf8dccacf7fdee019f0cade108a2c580ade1725a2fca17cdb3de7d9fe458d4ebb75bd3ef1eab5164dfca57d5e49d6a696d37ddfe98ba212d759dedd022bf965cd)))))))))))
(br 155
(br 133
(br 174
(br 201
(pk 8 23 0xbd9fe02f931cd85dc346b2afa63512e2d8a846a174ba9caa23e9bca946b16c31ce7c73a387297d851542631c8280a8b790f29c454a0aa8e9bb0ad9a329db213b731f883697449458b7257bb9b3830d28a597a6e20283a17449be36d0b661c6fa6e97c8b9f2a84d482e0951d85449bea768472f483e6def6d96d89745ab2a3b64ec5d528e925f36d8645d183c36033b6d5bc1e0e92fb6559599640ae26de7c342383ef193acd2e599a86853c5acd2e25c6f72076a40af83564c9d9ea8acd5da63828976d81659f112f34bb6f4c6ff881667f201f1ddb2291f6a8fbf53be8b629decaa340f9d3a2c57963430ef2da9f6e118b19)
(pk 9 29 0x4b8350ab309291ca7d4ae3a51f6516358e6db0496660d8f8947285b70e6c1d99e9f11dcdf9a69d166ff34d3ae2720964ece08b3bd31c8243cc9ccfe4f21ca9e1a1cfa62ba97c16158860f62be7b31c81660f88ce4b9bf62816b79cd460fa9c1fe405bc9ec8ba5327a79f85307ecde4ea3d8ee9d14ced91b83e1229c6b0ff671ec0b7ce1a767e36cc61e088fc5d8e9a6d98b0ce0fd954bd31de7c39a79b0c9161f7df9d10f8bccbe2a15654ac18c68b22da0594a730e49fb336ce22d2e0a7fc77663b83d2f94f12e0bc9425c5c1d02fbb81a1f4b205806ce46de0783e45a153fc4363918c6e1d16db0a6c664e633bacd74c1ee25d0347d53bfecee239adee277090ffb31b5d34594cfc3fe7721412d94f9b6c1c5e18f9e8c318523b90cd8fd7db06970fede45ae98ba441e9f02dff0856dab2ce39acfd33bc1b99c86beeaaf6217898613e41b0d86ef4a5c35c466fa7951937e2f4d4a25cb2c1aceaa7865ff02c22aed976d2f98362dbc6d879542445a5c68973f9a1643fe1fd329c7e0ad14284d329f14e653bcc3f2cc6b0d3643d4a25fbc39878b26dcbe2ff27f4610a1ef20607849e5e999cd3528ee194d4f824ba1fce878bea966d34f93a2a7c9f9db43a69e714d93))
(br 156
(pk 9 25 0x3748676c3388759f25646a492c0b2b5bdfe22cfa939388605b0fe712dff4e59aa4775bd2de56b51c6cba4341f82a6e1ab7a9c43b3ac9c59c0b091e6fc5664b8699cba46d6f3774d893170ea8391facd372dc6cce92be86bbe87de1c856a543032a85625ecfbcaa1dbacacc561d36f8b0ac76ca9d9288288bac8d22c8bacf7c11bfc4359ade35f2ce15f8abe9b716b78142f1bf7a64302ccf76c793903bd98a4361a6e92890fb34c5a71a92f98e70547fbbc3e232bc987d36b780c24966fc566dc5aa49702d6b3d3670e4dd51ab0ddf0d490aecc0f98ad21211b786936067101a9c14c741fc587d4e3607f156f01f99d2f60517523a75244ca78d60faa473d91b0499ddf3e0293f864b97b09d9de975c9179bf3e71a0580bdf01714ac9b497a6ec3f598c3b325f15ec86394d2e982c5b22eb25ef2fe453d9d496634a92cfcdbcb33509736c39245b42a93b7a41f798fce7e988ddce7c693646cdf7f92e3170fc8ec6fbcc3350d6bd5237f16f4c24517c8e72c972896e9f7a5160a59)
(br 135
(pk 9 25 0x7fc6cf324bd344bfe33f93c82a359db225bf3d524dfb0e6e249dde50d649a78acf2ceff869b24bcd9b3bd36e5df02d24db1b312974b5bc39f49e9532dfeaa52252f803ffd1bce0d9a76f173a26f772cc91c69a5c4561dcdbbeef0b6b7ffc13b6ece59828cfb233e15d409d66f28b0d958683659dea6e2ef9c59c67a7ce89d2902d8d7fc5423d93748fe99e9d98450a61b7e3ce97e479d2f867f565f9d174efd14122741835e5ff0ac1609ccbece7a7663c82f2f80776c05a7147f4f99e9cb8aa18b074c71cec835e4d3de016533bd3df387b79ef9ebc50c7330b4e9f448f65172e4b39911442e34f339d1c05fa49a9732e1228ef3b0b461b2decbfde2dc6d871665fd33be65f796705cd902bbecc3232fe15466729f254cc299dc537367cb0d6639c598be6779ec5be8ae2925322f4c4e59)
(br 165
(pk 8 26 0x5da304a754e12effaf1bf146c2ffef6193a202f95bcfc3f02a2f27fd316e7306fa651bca99e986e0959a952c975e2e99fce9b75782a9e2cef1ff3a8703294a358d54f09db74b028ac0de4adeaf77c0b247672499c7ed977816ccb794d8aa5711a87f17ff2bcceff85e46b9f61432ea315d5de0da78acd90acee237eea1762a3389294d75c8ce11d31658248b8d63fcf645e53ca14e9cc7fd78df94a8546bb781764bfc7b5be95c19579b72e818df9fe7e598d1b0f9e8a0abbe2d90a1380dde77b382a8c054b93751f102c6a090c993e17c81725d530e92731afa659)
(br 180
(br 146
(pk 8 25 0x6586694a1798bb2eef5f4458ba5c393505e5824172e8ec73c4ce6ca7db748e31e5d17866c8a3ea4b88a4777a582d98976b25ee56f57816c34d2d84e0285eb2c28cb8d6cc11df4c4bb6f46051ef4b84e7211c28b6c31ce7c0379c176cc24e3590255fe602a7d9c0e716cc468b1ec0ff999c5b7ceef84ee2ac9b32d854da2997f4cc312e728ba33b65ac321715d548890e9721b97da8479f720cb883eef391fe4b9a8f388e14ef09519dea33a2e2bec8bda17d4197dcb05da4db8ffa53b26cad67365db779c6903c330d5ece0b9160929d16b33716f1902873855199d3e91dde5184bd3564190f8f77cbb6f8648fe665f8a5f)
(pk 8 26 0x3f850c91250d49b7a33cecba8ab2762e9b6bec20ea53e7365d4eef6c8ac5be18156ca9db7a330c64147a867bcbeffdb20b1b72b0c9b38697015591a7a9ead9b351976c6c59120fadfe9876d3a04a5f7a75e1119d6697175c5df0573d74233b6c59c5fa687027cc4be148bcb8328b1ad93d46dce4975f60a9177868cf3e1945b64140560d68ba310a19afbd95ef4cef88dc5c3dff11abe768554f5a0db7548662d8510b5f7b48eef24736276259db248e257c39b8717f869a4cb82d3be9a8d853893744bfeb2567bca6053e7ff885ef805534dc8567085acafb0d799be059598925c44ceefbb648e974e29e2432f9ddf4e816bc873bd9c0cddd943))
(pk 8 22 0x8c94fa2cb23148d994fa38ed3b860ee97b5b0a30a591bfc3a3275b621d648dfcc9f1cab22eb1d526d8598b21ec88bac8ba636840605b158516db4a538677ba59877c305086590167b54b1c2ca9e433ba7fbc31eb2c3694effc058d386a925de9aabfeac85ccea254f79bbc2431ab2d2aa05615357d7fdd72190b2dfba9e9935d4590c8e60b1a2b0ebff18f371a09c14056304ea794fef61b7e53c36745967))))))
(br 136
(br 156
(pk 8 26 0x16e37e1c6f82a748d72d123f3d30208fa76f2de05032587c4b43ef3d35be69662baf18e71f9fe4377df40944b1d0b92e9622af397e1fccec2f9137d46f4d12adbdc1551477160908cf93e5b2dfc4a944f982ec5bce1cf3428c6f3ef3cc03df8e94a515c207da455ef0be0677c575e0a4ff7a6618d6f33d3761db0515ab6f2af977b0723dadf7d34bd2a282f112ce6fa8a9ac20a4343824adcf98e9d8690d1789a2ea328a0244be87c9adf17c228715bbd3e5f7ca494b7319596fc58ce6c45aa45cdf44fa63fde9fb98a9b3a7a677f9519d813efe64585d1708815507c060a4ffef08a1ebef33cec87d76350edfeb57956c155f2c83)
(br 135
(pk 7 19 0xb8aa4634467a7358b2d1244172fa325908ec84b96de7ccf4de2f1e9f38dc96ce33bdfbe0b95bf363216f33625dbd7d5511a9823f23a4d2efade8933f78b396e2b7b4c9a11164a6a796ef9f)
(br 171
(pk 7 15 0xbed9b6af7e559492bfe2fb59760272377f90d07dae96c795f6cc77590e9053a9a4a14761c4e9d84fe7d33fe62d9b4c3b5f489d5ee69bbf741181ab35427698d3767521d53e6799e6461211e3a1db0b2d36904f8a9f13fde6dc0aa9798706a1574cdf95354b5f9a76fa119a7b59cf22ccd)
(pk 9 25 0x116fa5aa55e4b9f2de4b9ce1c1221d2c8cba11df58e87f3417d8ebd32df3e090277a5b4c4bb0a8708a968a8dc134e3424555d89611023fe9fd35066fca67610fd33b7b9e9ba8d617092c4b8c8b2165d82f29abfcc2ab1df4056f8ad5b458cf5e05a16fa8986b5537c6719efa0a107b92b75e4fc59c85f4095a8d5ec20f90f0a5481788efc1afdcf9dc6cc431a0e4cf0e9a0b817bea12d406055ed465ec8d64ff9deaf6fce95f18e1d5fe659ab2f36288c357b615ee8b9619c14c3c4ac8d7b8163579bb372a902d464379a6b75163214c7ec5019cc5d8eb0a7605cb7d9bddc86a957a5da1616fa37cd423e60482e894ba7d0ea3342ef07d41fba2c15cef43aa5854482a094583fb7191db6f590462ebeb39e60921423a929a7cdf2cc66be1175976d0aa5de9a42cb2fa5f59c768b6f865a84a2d78a3851dcb16d35460a590bdc3c586fa5c89172c8dced8db517741db8ba312eec170f806682b84ba292fc59cc1251ee92e91d6f22c640b2f7129d9b8a3e7e9f9))))
(br 140
(br 109
(pk 7 18 0xb6dd0b244125487fd3e98ebff0b36ad09c5b671437786df112e343d74cf4cdd85b97d9736c4190d87b7012b525d4ea3614c3cb965b76ef9266bcf73df742b095abfecba9ec361526244ba98097a497f4cf24bb6fee533ce5d8536c345b8f)
(pk 9 30 0x11ffd52a76eb88ac3f57ced4e6df90ecb2d215a98978f5ac4bbcdc25e9abc59967c83d5b1bb8fd0d6b4d0d82c77e99d48c30c8fbdb69d479a485a69ee3f348eef4eb6af38bb08c3d1e4189d4b8155f51d970d5a8d3c51ba6cc9e4d28dd4d87e4b731bfe1aa7a3d6aaf7a62b0bb34860357d4e5354b7c11d1eedf4118d3e444b211d3cefad8ac998f2fa3423e9a4abc28eb987779619a4597a611974f2ecadc79370929a9d5e73a28772fa0596eabe5ff07e28c303cb3dec54d0162db0dff3186a5c5656fd338c794d5ed31668f1737e2a129aaa4bd3578d53e8956ede03ffd39bc58145956d975f7c81ff70193b1b83cdb049a62f9e984bbbcee46993bede456f60503bf79df6f1f86b153e46593bcac7791f93ff1200b08fdcb3de1643e5bc0814f7bdbfe2ba2b0a1656f8f1d45f29933d3133b015bc2f8fc418894cc3f243599e98f39abf086934cd8593a9e9b4dff2186ecd2ec3028776d8ac34d2f1e618b62e34c4bc78df893dcfd6aef0297d2c8eb4617e213637f4d244647bfc7494c77028beaf1a1f736c6f83effa5d6a25e8c6fe5cbe82f92b6f27a6374492f6f87))
(br 134
(br 115
(pk 8 27 0x27c595078357c8716516c82ccb3ce896cdac760b14650b6e3cbb670d38d498a8519cfc28a1777e48bfe2abb60cd8976bf497d8d61dc5847c9fef4a35bfe89b7853d4b0c0a54bceaa1b22aff91b74669afb8e8a74f88abe2e8946e6f9df2c4dcd6a60dde3a931ed6f4791f9723c2fe5ff0d0d81d235231c30318a3ca9af9be896e547398c72e2ba3d2e6c27f83e224bf165bce6368f1599d4ea3bcc1f44bd279db69ce5548fa10df8f46e058ad66033fd85a144989b66748e7238b99641754b2e62af99c17d091e7bbb6e5d0b57db657dd91787e7d3)
(pk 9 31 0x1e986aaf96d3a27553e16cade9d3fe5afa0b8898308369763b965be749b8d2322dc6fb3c885236dc0c033b02d547e96a63156ff4c3cbe88c787fbba53d30b23e8fcdfaa82a14754a41275766c25e11fbfe531ba2c6b004a2b6488be045d91b657db157d4a0f2166c62853cafa170304e3a7a75b1171ee2620f4b56da63c88b692f1f4c448dd8ec8e45f5c9e6be56ede9605615b3343087c6d8ab5692a3599d6f1a4a1b8b23e8154ed9614e64cdf008c402ff04cfaaafa1072df7eeb96a12bf1ad284b7d28c669a660f09cdbaf4a8cf2441f19d5f6c8baf4aa805fe9147b514c35539a1716083c3339d404a72c55974a5148bda6ec31a91d917df4fca922f792a658d18a94d337c4c2e1bff1830915ff2cf6a310f1859c4546f49fe5bcb24dbec31df2ce463db6e3fe94eca91aff81f79de3b19fd3307c453b5a9528f4ebe09a32d5b679dd36e6db74ee54cb615971d9e76eafa59e9a3de9c3551b220ac88b2a3a3c3ddff3))
(br 163
(pk 0 0 0x0)
(br 146
(br 115
(pk 9 31 0x675337ea78fde99d4e88f61a5f4efc9e769ba459828be63b1e9ce4be1a6be9b0be1df41df5eefe4f30d78612fdf43a306b5145ede3cb9adea2f1085f161df52e7799ebe1db7f0625cf2cee2b57a6a7a3fcc02cce6fc34973633e185f7a6afade0bc788a00cceb79183a3e86a3cb7b069753c237669b135d39846756746b214a52671f5a147b50917ad43ec4951ade990af3c50a606d3015c4b747afaa37a56a751f5e9836e6078e82e8280d2f813bbe751f5c4cf455adbcf70e9120fa9ca6a94b98ea3ebe47b427e3fd5f25e9e4c4b87fc56622c35496ace13eb900f0679ed3486ddadea7c91c7060bb2728bdfe56a8fb1a1a292e27e98f4da411e0cb7f137ea9214340b4524ade97c17265167d6a49714f8142e4426c34b9a6ff27ca2f97a6a64fb384de9b99aed3e58796f81a5a247e231d29f9a5140a59cb7a66f83a05a7392f92e67af)
(br 109
(pk 7 22 0x2fe4093669bb0ba4d9752bd22b979f4d34090475fa961bd34d134b8ed538e826ff12e77a784d5f8f1fef4efa53ed47a66a3ea4b0d2ccea7b1069fa65d791f9dd6cf2049427792883e43f4f8846b557cd092fe9afa52bf78466c888f6726f97118f2eba632fa6cb25f7c678dc3c09117a6a91baf)
(pk 9 29 0x964b220596e42b0a368f25d3c3df854ce076d2ee23a44696ed6fbe9e66853be94f323a40cc763725a684876c187ed647a6b7c53e2a2b6e995bc44c4a692ec017c40aed2429bbc31e6838f16c49776f4b85d692de4c8ba487c4b83e851cbe2e0b848112ebe878ec36127486247df4bebbf2c18be9ca49b51c0c76516df52025aeb11b214b71102d1ea3afb3e3c92e43d42920f8088c7f3461a5d269eaf80402d756f57c3566c181659912346b049422a23a423a907c8b5328a6d712df0deedbacca38d29bb4d961dc794f230241705f279626fd2dc41e92afb3f7836fe40536ed255f53c1fde6cd14b33b1d22da9e095156f63ac2d6c4ca582f77d246aafbb1159fb86fccb889b52bb8f0dc6ec53bc0d3ef4d5e6fb98ad9da5c06bea691f4f12f6b399a52d5e6746e0917c119b29e5b82734b882d8601962dea43766369b6703b9b37f7d8fef0de284bd3d52ef84f355ef4da602e7bd4a6a3c7f6f29f12736ba365bfca7dc40699ef491a81f45c7b5ec1e0325d661f6593fe40bb9e3a4fb770fc1534206b9f07f149ef6148ca7e2abde993)))
(pk 7 21 0x8c0d27bd1ada84297ba947e11fa64955c51d200de9898549717285b495a3b46afb65df18916a144cd06db13a9ae84a492e4d85d18d90c069e29ec413931a8e90bef4d8ad759ca50691a6ab6268dc132cb7a4a24ce2e01656c37fddf15f698d2591a6b1d53dae8fc6dde09b12cddf1b7529bbd9c3a930d48bc4638f04bb11aa3736d5ff4db71b65c3463dfe7cc179f)))))))
(br 161
(br 136
(pk 8 24 0xe73c851db1b0a9be524ab52dc5ec7d76ce3d9e7d3553a90cf30764216415e9f907d8b9ebe82fff37e1c5633d547e7fbcc76de6cdf393aec32c2bdc7610c3af619317bdd6f492964f3ff362cd34866dff06cae1de985f75bcc0b339696c051e5fcedba329a67990b2793b1db79d990cff7a4ea5ab56145b7a72c9d1feb6aa05acd8acf4d113cf99456aba6966752a7c0687ef8b387368d95a7dee99c189ff2363d8658345e1)
(br 105
(pk 5 17 0x1e4e60f88bfea71efc6ca29ad080c0a676ca2d856f)
(br 173
(pk 7 23 0x18309ceaecff8b0b90a92052d16d8502c8611576b38b529bf02e18acce049e99160d6dfc8ffa3b14843ffa6226a2df063fd830587f8b7a497398882b0a673c817862de95d8427b187b71ed340964cfef9b40d5b65761)
(br 140
(pk 8 24 0xc4eada9d1656f39a2d4618c3985ba4b41f33ecdb57d84e592dc0a6182c3584c361737a6ec8b33f74e63987c2eb784a485a573cc8561bfcc36a7bb1f90ff2cbc9317d9670a611fe3f5bc974d43f92d0d13893e7037d3132e72cd1b0b3c62c38adb40ac3665ad3c87ff99e2c97483ec29dc31d4b669a751505b26be8d1137f377fcdf5a9ff052ccb2167cb3c9da79346df496f0c9b8b2166d4e5fc3b15b2e4ceab337cd3ee1fcb273490d6e92effacd5512c385361cc9712f9e325094b0aeb5a9b61685120445ad4346c39ebb79feda3abb24e108aa570d34bd6d35470199)
(pk 9 32 0x2a9e5de189adea90daaba816458d017e1810edd586c1bc9db2a829687f79760585c854913bd879ecd0c09f9c726190e9e1fdd4ba7b2366fde9b32e98dfa6754dd4739bdd465ceb7adc5bb3de5464ca3a5763f914d02f34adef279761d84828ef0c76df0d310e4ec57cebd93a5b60cd205db0e0a2e7bbf27551c11d628fbe63cbfcc8977a665f5abadb53445e4e604a70be263f3aa758ada02c18052ec42cd8678bddd2ecbdf90475978b4ea8ec2bd316c93813e6da3d37f4eb1499ceb6592cc4de4ac61a9546c28892e9979bdcc4a345e77eede7be1e5466cb22b0d619274d1134b68ffdf1e7d35bc3a98cd9c1967e5b5fc2ea3b0a05a8c5be196417d7d2d2245d3c8bef927760d5df98971475af3f65529bbd2b54cb6baddf4d31684b44408d35476db6ebfc2c9e9ed31684ff014cb38c33626b9ce6922b21fd37bb74ff33812fb4c4161d7d3509b4d1ee59760e8b7964e890d8c87b9de98ace61add42cb407c80a9bb6cf35427df0361657)))))
(br 163
(br 120
(pk 2 2 0x5bc99b)
(br 156
(pk 8 22 0x11645bccb0d2aaf634d99deef3bd53cbb0d04aa52cf6f2bda74ff02cfc5191b3955e9df6b31d88c944b12cc49b31fded3ab78d434998a53cb06818460508c87c9e9d992c070b123fa6ff30d6633d5762a88d6f967e2156a599f9310cdb39afb3b9254c48dc385380cee5c3fa8d9877f044ed6b0484ec349684db6cb2e7fb13d343f7a24ffe62aa8ee98ba3f3fa9d4a0276b788c063d9a7683f62035ec0b5bd363eb263)
(br 140
(pk 8 28 0x2aab6bb6f33100ab634d9887d33d391cf22e57495bbd986fe55b786dd4f286f52b7244c42ba98d6f56d41a9c06aa760be7ebecaa2d98c25fde4ce8c645ead74bdb4805fa4a3c5b14a0e4bd5ae889a475915bf6d3d4831a68656e7c3b8b5390fcfa6187e4c6465b8e49739a2408adfa767c408fbc8501aa4ec5cb7f5988c4457b5a8b6698712fe67a6686276468bc3a5cc69ade6c629f9dfb5e6737a816a7f20f2058a75538b69ad251ab0af71b5bcfc98f4e95c26eab78885f39acd4ec363b69a5fe3c2dc9726431a73a51a9ad405dd33488a4953e79236a1454abea9ac351d67df)
(pk 9 35 0x1b733f7d170ef4bdc213ccb9f3d31a3d3ab24e2ea3fd4e023b6430bf8e56d55df02dd95bc297b6d1fe2f1e4b7922e3fac38ab7ea71daecda8517bf2027eb3339e6a946676279f34912dd8fe42aa93d66ed28ff069d65931899ed43fd524d1264f9730d547fe49604aaa67913dd0b3964cd2f2ec7544ab7e604c78e316db1549a69e48cd2a3987babed4a3db6f2398ef291d9d1ef287491fbbd3ec5c89a458b07d0d6cbbac5741d798c7493a9271ac9de6099b99776b588bf3ba315109fa4cf462de3f498b09b126f4194de58eb5479c897e4cedd75827d4f483eb5791e98b96536ebcdd6fe2585e2d4729997a9172096ebade74fe99e9827e4a76a025a899d51542d52f4c39a5254a36d9c6dd385ccbf59e5cd47615ba1d25c94672d9216fef50310fe7be6d0bde280ace2e68a7fa9c2e9d295f74ec67ef847d60a9a407d8b6eefcb08c09a11a514e4bdb742e1b1610dbc2305e1fd7c806f9a2b19a79732abf91ac8277908453aa035ecaac3674792f0e63cfbac79879a753c93799b))))
(br 123
(pk 0 0 0x0)
(br 180
(pk 9 36 0x14940aa371539f92f1e37eecdddc597399d1798ee32630f603b32dc8bf4dff0fc6b7412c194c2715bbe67059cf19fdfc2815f712ebec7bff842e7d982cbffa63df88b7be34a336364b2167be1640c4e77df47a78a6dd6afa3df98896ce781097efba2670ff7d79a8cdb15b64ce628ff3ca3f4e3cb732e2be59ef6ea25b21a08e90a28402e78590377c56167d33ce678d23d9cd902dd1723c59711ec150133b14560caddb2c477abe896cdf45d25c055b2ddff0b3c4561acf2d29cd039a70fd6f0d6cb2ee6030bb50bcde9b3cddcb26d84e5333b75d878067156b885cb71b0d47b3c3d832999ea82c9e9d50f0ba9de676c28141f54a7c538bac8a281e851754a4a53c424e53a24ffa29cd93e7bdde999d6f33d0a049485df33d4c05be9f82ef4f5d2c97d8a9b6af94f54c61c25ce259b14fd6aeb684cbd647b0f07ca531647d813157cb21fe0d55de9f6ba039660c0fecdda3c7b45dc1296bec6a2db0a05864b4b2dd158ed2c2eddf4cce4284eefaaa26f64c41a7486f56d)
(br 135
(br 165
(br 146
(br 173
(pk 6 15 0x3985d3ced37f1ff43e99e9a4e3afd3f7023bb25145cf4c1785f99ee75bbb7a371ec62e847b7125ca2c6e2a106bd324e7e62b990b8d642cba09cf16ec5518131)
(br 166
(pk 5 12 0x31472afb5d53cb71dc0b019fa9e13824a73c8dfc73877ba62d94d66df8c58ddf)
(br 187
(pk 8 26 0xb988e908ecf4c7fa7edcbe8cf782e9384217871dfb70528b9e758240c1eefa5311d2924728c65e72b21bf4d857b89c49db22173c0c6e190288d125514156cbdd460bcbeb179d9fcf38a8493b3dcca780cbea9c649397205f5f0859e2e404d402172853b75dce3f8fe365c94fef2b36b3bdc6738320739dfe98087bbe80c9ceec193f8d12725f2e77fb9de2494bfb3dc43668ddd9e1753a9e761b6fd7d0d8721c6af70b91bf7d293f3bde98a71ef6efecf5a15ff4c1a33de392d5ce3529ae9897176c8f6033b53b114ff764e8b67897c28e47e7bb0a5b56567df)
(pk 8 25 0x1686c89b5a9c0b6ca8c327a634fc0aefa499f8530b347a692b75f446d428abe71c8752163506ef98abe82c5b8d0b61c8d5fde6cbbbe1a87f718c7f4703527d363aa7bbe13cd32f59069bf5a771d6977b8189be9bdd88775f42de780cf667bd35d346ed74465a0586cfd1773b599885c069b8e5978f3bc242f96a687702bff74878bdddd30664717df4de739cf4c1949d35451abcf2e6ee11c54f4cb63b1a3bc7473031bf1397dbdd0a37e46e1af7f4cb32da5c6fc038fcf00cf6449fc46c648e9ef0e1cb154e1751bdd2e78bc87d912eefcf3dfcc3cef7f4d9e5aecbf9b26ccde8e24e1951bcccf6cbcecf2e6c92eeb2d7795c81908eff4dee51cd6c80c7b0558f1))))
(pk 9 28 0x7fde98f64baa9bf3182f29b64efb3a4a9d8e76c503327ccb79470c8336f0b62e853df388180b7a79e7e366ed283fa0cf4f6eb9dee633b4b99f850d158ddd8acaecf11a954761434b7df16f7fc72dfa13b019473be72763bf1fd3e2420c98c6dae868b677c85853b639dcef9c4aced476cc93bf593dde6ef315659c53d8c563dbdc7ff7cc71ac299ece7a75949aab4c71b619ef1b4918b382a14208e824e6d9027781326fa873898516ecf9e7a677d268c6ca36777c3835590ae15ab21bb423be14c3bd3f49c569250e2e56668c6ab6f0d8ef8e29abecbf99dd2231b028fd6f1ddd803acec837dc2496c772fbe21383aafbbfd3519b9ff82bb0a6702b42d97bbbefe7fccf4f0ff8a5a2fbe9dbc7e76f37fd8529846f7ef9ffa7934d86f3c65d4e5f42fa6fea3b88c816a785bf7615970b80c153bdd8ff3493bcdb287679e99dc11a1ea8a846a368924e2d8165ad9ac98e3b8e6191a054a63b46678f0c4ffe99b6d08ba5a81abec2bdd476eb656f195dd5663ab1869475936fd21d4fd24ed5977c5d8b3d31728e9493d6053d30215bd2d9678ba58b2eeff98e47b10cb))
(pk 8 33 0x9d0dd638e9d1dbf4d9e5a2b63aa37ce05c8e0d2c9bf3f29e2b7163ac57bb0a5b8b205df4850fdc5a6ac85b4fef9dfcae139e98c846eff4f3a8fa0587f8e87fdeac832596854cbecf85667969e9959fab22c9bf21524a3f109c0c9202d4ea95bda3fa757d0b21a777fc0a53c08fe8653c7792750ef5585565b4d22b361fcf6a0ce88be9b63a22a7b8842c2e76c5dad9a51f6115473f05d0bd08ffde5f47e92d34fb16747134cfd7486e8a25c6d25ff050ad9f9d17f429c4244e85ddf04bbd419fec75ae90a9f6570c9a75b20c9d10604064ed50be34d4c4bb2b9fd54a7e61b54d27d3638630d6f3f65d3e1777480cc4db066a9a69b83395d598f186d25247d4292f76571ccb))
(pk 9 36 0x45e3d80d3a7eff9fe36f938f6dd25c0a259d5f7f0eff119da9476c11d77a98a7a9b38d08fc5b21443171ac3f33c78063f11e7eed3b6f059f4d691e1791e164a6ff454ffbb1912cba1225bb9f02447ab27fc5b1c35f4dba25c5e0c0b7fcb4ef92478cbb3390a048b3153a45e891ed8352bbd0a8f2daa02a6e3d8438e09280b6f0ba76f3f3f9c9a4a3a85e398491eb7b060fb2e1751d85318e43a02818c6db116214dcc6032c9e907c126323d0a49c2e734b8ee02a3bfe5bfbd97190b23a8ee02744ec471eb35bcd4630cacc6a031424d3a8f62722c179b747adec184e0bdfd4736ce609a78b7c786d511aeab06c284e429d4595a10959547f5927456acee82cfa6c563ab22b925640ace559f363390eb38b5d364e438d6140be3d4a5925cf835e9b0b6b1d76e4b0584e6d887f4e48f6c1803b2cedd39a50bb1d81896edfc7fa1477ff2d0b27e0fdd9680a7d1f68bb8eda9e2b0dc73fe0302cce3f638ed96bbc04b622c6a3c466fd4f6dd8a22c6a3c5b1ecdf9658302ccea524293f247eff8ec4ec2a3ec067708b1640bb7a689399fc350947d87fff9d0ce85aaef8ed16337b))))))))))))
(br 126
(br 113
(br 106
(br 140
(pk 9 32 0x8ee9bea7089d9efc12ff3fc5a372d6d137e28b0f38d509d78ab37c2116f55f399bfc55e6616f14deb611e4e37499e9231cb7e09480b47585455382c0971f0a05dc56dbff70e98451cabd0c63df6f72b022a4aa9b6ca358ef7ba6137e3ba737b9ee97ce2866dff94f6f04838051645e3a831ddff0a4df349b0d8b91c85ce8ab63a2478663b89e9f70573a88ad5b95efd5ddbac2b380ec21cef6175bc2f9a4ea138fc865ba68c6fe125316a0c0413375d316ba2f45a4dd419a5869b16670d3a81cdf36ff81af41edaff8db09bf229c4b60aedca475effa1d31880b89906b3f9b67353b7576e6e6fe2cdfe2362df704f92ed8f4985b7ee7aafad40779cf7129725577e211a29848c6cf49586b0cc3fa319141ba6edd6e4977619e97f8b3dd1723a0cc3342dfc0f7b77493a4619abc0ec71c30f15a9bff4af7e32548ac284a05bf4f3a6edc8376eba90c337b807378e49d6a5c7a1a36d165aa0ce66fc1d25cdf5500a6e8bb55382b825e903e493b7fd944c03e90937d16228ff6103ee8e789c6b603ffac239055e956d55b4cc2774c1a6c33af3ff863d14bdc5797)
(br 135
(pk 8 21 0x63aff16ff37c35e5ef354e733b21ac12beb0a8729e58b6d457cb7e679fb9cde85b363fd9c034f374cf3ac59cc983f3de6bfd9e750145bba729b448e93091b53dfa6718e1813947f9cbca74b52e61c7aa99491e16f75f4ffe0cdaf5249bfa3a26d4f30d9e04df0d37f5be3c9b0e01493a27fa3dee87109324ad0fc05546dd90e76b51d49aa8096a6b0e581d23e6e763907cbadf1626f33137d6a7553d4e73339e649d3a1ddd51e11b39cd6a4d6926a3fc8dfb7e50104e8b926d5a6d07328d9d1711ec0ed744662875f4b58c5be6fe97d26d5493125d6afd6d39a9ccefe19c9afaee37)
(br 136
(pk 7 25 0x1ee029600effdd25d544696a2e12249ccadf0bb6ac4e67f67994ff5e0394eed9e9d61a6abc63861ce24dcc6c70603eaf0701dcd6a2eb147e4dc09be7f0921cd9836563b74e66f98316c46f737e3d8fcc58f2cfec3678dd7cdd0107c727353b0a6fbdd7d5557b3c6d5ff25a319da75e5b5563cca46e04eaad8f636cf2d1398e2e55effab691cb4275533)
(pk 9 32 0x991e3fd28545214b90fc2f8b674e503a938ecba3b8715b3a72e1d6bd869d7f02f1644ca8f629fc9765d8e1a20c5b1ec727556e9c459cf2b06c353ade22091ec5d56ebe5799e78ec6ec5e5288257102d0d5b23e69c5bb833391e4defe4c77a61b1c4d8e79d5c4284274ebfe07d89be3131b3e2d8aa7214c73f56d5442c18b953d356f57916ed6846365a77fa3b069321ab6625a3f2be62f658a25b2447e553abe79bd98f355b10a4b065a7a63b42f61f05412b51fc5c944cf5e57e5deec44586daa7c20ed455bc878658251ba3c6d8bbccb4d313b175b21c4e16bbaf9852c2e12946edd04944b4ceaff93cab754090ed8eefa8f55118f68a47bd2da8739b6b62d284c25b5b28836e7472510566e45881f439848bd2751e95ac5bf96fdd048bec26beba65a8dd1eaadb34110482aad8b62e90b7f877a5ba752d2b75f33bccd92d246c93bcd1e5a516dd8e4cf484defb8db0f5d89c5e1449cfe1713114b7315b8bcf37eb22d54534de946e2e8f43ec4e636ada476144c270482a49d9e94285826b511056b35f57a9d97650207))))
(br 115
(br 90
(pk 8 25 0x283ca4e9d45946e6c515a84b1cc742c97314ea6e9f46e92caaa4c0fe9c74e54e8779ebd9bebeb426e3c53a77428f1ec1285e0d95c08ea3fdc375b10b091db9a6b1d071fcfeefd27f36b7ae74359e72c996a995a586f296c19e68a0384872db01f421bfd56dfe795795e6f69e98ecae9b87326b54b82c937f21a740dc721727068fea8ffad96f718f61827e9366181f420e52e2cd3cd24d03e0c1fc2da1132d45de8597df9a46c5df73dc8fa59f224a8dd3aad81d1ea7aab06691b3fb06b7eb6b0d8ea684f3cdfcba8a1ec217ddafd7a0d30fbcb59bc9fce60d092fb8f36bdc72a0d24fec1a743cf7a794f9ce613dd0926d4a2964c2863dc31de7a6f59)
(pk 8 26 0x3d52de72b1d831b4f99cfea50480e08b7dda747ebe825346cb2ac8ce0bcd0f13f973c36d41def970b83e8916c851753a049b528ad5b63ab2cacf42d5f2627544512dc292e956d54f397426286906744564353cca0e19310b3ee65f6d780ebd2b52613c71596a57e3724d380f1e2e55bcafd0b38628cb00e591903a26b781cecff547a4b2db947dc167299e6e9e059764c242bfe9ca2e889fe68a715e563bced268b24da7a24ecce2894f39262b56de4a790cdb0c7ffb878aaa228965e4e884e9e197bd7a5ccb99725d4e8585c4d45e7840792ea24e95b728921af6f26242e9e8f6132e32f419136103e57))
(br 109
(pk 8 24 0x4dcb6673d158781f4a13aaacd596119ee9940ec27a3353ee99d8d3f20b7ba323a223cbe46ea21062e5347eccb4e1e9146cf466c25b288a3b73f74ae0b7954f4799c66af628fc6cedbe329ecd8dc7960e9cf6bfee0dba728a8a4ba376dc076ffb8f17a453d890f52f342dcdc65a737cf54a26333bafad412a7adc25f75e5ee2e4b7174fedaf505697191981ef60b90dc6f81e2d9ea5d8427dd685b71131c6574d1395c2b3c4a2d087bd4326319a9e12f34b228add459ce07a9c4e74d0f794dcdb5ef74b77a82b0f3499de4df3fb6bd5a147af76a25deb0a242b22ac9ba6619dc995e4ec44eada26368f448cf3c0dd340fdd16d1443650cb7cdc9be5625cddd0a9d125905d0f24e8f288ad1292dbb0fb897cfc2994cafba1f)
(br 146
(pk 8 31 0xa7835e709d4a3d874ddb0d5e5bcd9452eea7388f75b5640f3b656dd37c193732f83d088bd0b065109d59f26522f427fa25fb28a9c97c2968db88ea4bd3d5b5d34e8f648f866960dfa04d1462150ae2585398e72c3d5e12ead9cc349945c29882a25cba687f55f6184e9ec1bb0349abc74c971922ed4add3bf815e5c36977f52a9d3e15e51fd4eaf31685e94fe0d27342091ec1b0dca0bd86c1afaf4a9404b4ed4f36e459b1cbf602c9cdde273529353e7ade9f0f9975bd7b0670ac38f30a03f16a574a125c998abea0d1e928dd4fee7b99e4d5b1ec465abdabe661b25d8301439cc432f73b2207)
(br 133
(pk 8 27 0x448d8ba942daf2730987848371831b4e969ff745cb6a5994dd1a0bd6d8e75130f09f903cba094d09baf1831b05ef25a7f63abedb827743e1ecdd7a4720f83d546d8361b6e5d94cbdec27c5dc59969c453e1d11ecda374499d354f31c4c6d12cb99c3c0fc3490ded0d89e503d2701e2de54323765bda7c747c84cf7e22fc914b88bdd57d554e09c5bb32e184eb66732ed32decaf5a32eea9c347bf6e4b73a2676844cea0a9687a7c93e142acfa5d85138f529309cd2bda75fb44b06fd7965d241bb0db4ce0f98eec09af53c7bf46e8f53a7c098a9f33)
(br 134
(pk 5 18 0x45b4f090c569aaab522d6a1e68588f4c69deadba940fa7acc61078afdce4129f13)
(br 116
(pk 0 0 0x0)
(br 58
(pk 6 25 0x56fccd07c328904abef49bf03e2f9a6da0f011b5f47fad4041e090b9ccd3073de3c9fc28e4f7332d57b0c5643)
(br 103
(pk 9 27 0x94b1ca3d55258636f796af4dc726126ff8e8d9aa8da3ccaead8da6e96aa9386b50dad51be384d5c95baf98e6990d5b4b5b1666227d2219cb744dfaf718ab91a77dbd4698570dd7c352e0c6b78dbcc5af6f5663f5534deefd4b20c62cb37e215f5835791e3d8b37ec63f32e2759bdcd31eabdefe554ac5f60e98c365ba25373d53abe4b82badf95ccc44a2d864333dd0ccaf0a3ba6bdd9876a69efe95bcf499afa5aff8199689edfddec59bb373774271377dd2e3752f8eb303ecec3376bc6ee150c46e9b16f4a3cc3451e73a66870c5cacdff3398f851bbc40b7fd85266ed7e5707dfe84f382f7af4c5b0d841513cb9355ebe90f6827850ae25dc4e8bf5a12bc157a5c5247f9755269eadf8e4d5bc999757b4cc2bd215c68b435668ab1ccee2a2b0c2f824973496e69aa81f3d1b2634236bdd88f8b25c618b61f107597392bcac654f22cc716c155a8249a50a9ead89a1b8dc150e4271ced2e8902b9721912a7b6f24abfa56cc70c62cbd1445e1ed12ece0ac9a2e591f830adcd4e0caafb96f514972fa5bd2f8e1b928f3981a5bc9075ba7a70f2e5f70a5f484dbafb2645fb87e565bc57b48f3a96a8b4f315365bd0f)
(pk 7 22 0xbf5892ec1eea3d665d0c81cdf2deec178ae69d831bf708bc9a75f089989bb142c6c321f329d67c1225cca93878444ee16d61accf3bc8db752e9f07809c8c1ee95994ca56c3b901ea38506568735e43))))))))))
(br 120
(br 140
(br 106
(br 248
(pk 5 15 0xf523e399d863a63915816138ee5d22d90de5e9)
(pk 9 39 0x185eee49d45055dd23f759be22ef2d2337ebed86b53f40e74e8e9f62bae4a1e8f6473a66fc13162bbdad2e123d1d4e0f883312d25715ad42737e0af2ee7a7474a0cc94a0d2ee1d3aee577e4af21d36fc5648a15c3a664a2ba7a6d62527a56b0570e8859273101ac64a3d61f482bb0d71799d5b5aee73bc73f4a5dc9715cdc2bbad66fe470f84e9b8ac0b61057dd21f106e88a460e99c3ddd03fe8c95cbe0ae31781d8497506b9d16a2d1cc31cc8c86ddf4863fa0ae7f37d73bf6f482f93b5f18a94cc3b93145f5e9bf08e6969841c8b7ec9973b990f897de19dec36f09ffc9a7a0ffe9377f06d7bcba20d057360d337dc9fa2929bda762c9385d4e31b8adaee25f2e47a3dfd45dc56c337ee2277d9ba79c566ff683ce3ed77dd68ec358889712fbb0b184f62d4e5a6724f2ee56c6fbcdcdac45ee9a4f384a45b34df8d838d1d8be5f01faee9b86e37edd32522c4b86e8dd86eb7ecd246ee63a44bbf916df1122e9c9399d6b9f63f9e9d326f8510b24edcd775bcc66961438882ab530f79df373f41cef03ad447fe7ff0c5a36af67a39ba51dbe7f7ed5f53988aca6c2857c737471dd057232dc6d3706ee49bba2113a61d3ef2183715d49856b3bd871ce2e89541ceb95a63cbbae704e8605dcf396e2b39))
(br 109
(pk 6 19 0x25ddd77c20bc2e725f775ce86b7a5b9dd0372e75060bd23a17e23a61d3d2b73c9efe897430575d3449d1685b7)
(br 82
(pk 8 26 0x2a552058ac3e1596de45b85075155d2158450d0ae54dfbf539e1ac115af5dcc4e22503e115d486745b91fd375771c9d5b75ac56f398e38a5e54e66f95c8e41c25dfd0d60eb72c27252262073a8e25bb5913e49be4e745b721c8a4a9fc3a2fee211444ce9155ddb97ec3e3ffe8ac2b9c44e16fd207c4742710f71c22ade3ff15d3515e4f3fe96a1d6a161524a7eba23a2863938958574e8b8a544a7e98e26fef25d26fc361acfd0555f06e390948bd3163b0164cb47e632180c263fc2d0accce039b790d10b130d1b38d7e2cc67448605bca6eb3338782dcd37edaf236566133ef)
(br 184
(pk 6 21 0x154234c6ffb9290dcbe4dd737e8f795bc22a8e7e9177b0c361a0dc77494869a114eaad9675e070228575f42702c86756d7b5245f10243710ce585)
(pk 9 29 0x1cb881bbbc15dc9e74f9fdfac20e4c3733736ab79d53439aeefe170e424f2722b0d1b7bbbf9d40ead81ee677de38d85fd6f1fcfa3b98ecae61f08a2b91c8370485c3fe10781cefbcf22db28ee1f08a1b7c3e4a19ee5cd5b0a97d90c2296e2b06efdd703ec31cbf4fe9757c61bfb6e0d2b79219748451844c56febdfb9286812975be3d5b79c7fe22f7fa11fe6b281cba58e1757dcbee2db91112132db8bf8246cec35ae0dc456a3fd39c52e06f2a7788a3babf1500a8d299d96a6b6ade3ce4d5f25ceaf246ec74d1089abe758f717f08a0dde866719525c45d253d2fb7f2476a3a71b2869a55e225621dd32fb3645743e98b3f4124b9ea7382b8e4f38720df1d86b333d1cb7c3ad645b1f0a1476742c89fc862b048455ac5b98d1547ad6953f8fe5642e1c871201ad6a779377f6bb2a68240e02de84e1987c9cf0e3f9587fb527b7184f53a260fb38fa072dd238ee2d869bf08a43e2687726fbc94ae51d9c86dcbc8c312dac7d0ad69aca768708a63b7ccae339cd086e3fa9de81c131b9e4773d62b2ab6a3ade11445c62c870392721e3d2a263377b5d3f84e2b45825e6be3f80ae6fd356f3aa7d39f6e1fc29e4452e3f8452e37f39c139d3088575ade7a9)))))
(br 139
(br 95
(pk 9 25 0x464f8ad60dcefa79524f79439d6f38cd237070cdd128aa94f672a99d2efd066f5de8739ec3b9607de9ba5aff3f896f3c59161a1b9535405a5caa778db781e45f2fd3caaa27ea59992c965b9a5cedb9eee2dd74f466e928aea8f5dc333251d372f973a880ae1fa0c12535d02b84774ba4fefd92e514587d5ba932ff13542267e8164599e23abe8ff1a4bef1faa95e38ce0ae439cad37793a21a4b81ebad4e395c8450940b1ec1d725dd2892ede4b27e14e297b4673d2de7b2a3baaf3778f5fc7736e67e2f26ddcdfa4353d344f7a63c54dade9c18f244232c7fca84f0d260726bd174be9f89701ce62e8b8f28e13f75e415db74582e7f1b9c5e9c184cf4974b24ea912e4f3d215e1c07c2e4f36bd2a5871179672a5be6dd4713fcf287d06e3fa5d4a49c45edc0fa8e14c285751c7ebf9be97525493cf2a7899fd66c1ee8f51e6fd669676aa4456ea945e923c89bf0e7e3)
(br 77
(pk 9 29 0x1e898154dc1b8e982b83a7551b83e5b93da116f8510e3db7ca4783b06106b7b6ece12f95853a267a28ccca633d53d666728a661c9337c93a379645934518f5a84e076dd456baaa335999c8b0627524d27ce6bc96af55158cd8347fe91722abbee94456d082b997d3722ce95aa836dd4efd917454f9be4b0573da92a5570a8f1739fabc7f95774882ba6815ea420d34cc87395a7d2f8e45917ba28ad534729706e0aedba8be91bea29276e91eae51b83e3357bf4569f6ddcc3d1356cff7960ca2e54d578bb16674fa24df28aa7a98723dc58a535bd4502c2728be5855999d4efd28b5e6ed3cafc18ae49e3c9073e5733c98d1bcb0ba0e4b65478158b32a5ccaff52b82f4fbd25a699ca92a5bc57ba73055e953cdf1cbf6a5b59ba4b9b75b89fe613c970ba130f6dc1f38cd4a8cc7e439cac8b13c37c725d48a6770cff4aa963f56c4d9de583ef)
(br 59
(pk 8 23 0x3a677ded74850dc32d7d92c850be0a83eb519cd03bcc516f9e78501d9d4f2e9931aeb48fd1ef311faeb081edbb0cb039099c960b0a64efb4d26b7c3db6ec4ad9bb52266619feb6e397b0992e6242ea39a2d6add1fa5444dfe30b5212607215c74a3fa9dba8742d85e6a525ebc2153ce6e34389f3e21859310673111cede4e7dafe130f94fe68dc7fc2579fa7d7b2983cec0f839b71ec07bd8cde4ba64dfac29b2c972a1c84e6a541f15adec1f1d5069fd66b7bf4d2428fc27553a90d4f60c0ae2b53ad426725ac38e72a9faf02ab546e53478edbbc15dbe071fcef47a5fcc3a2354f3b8aa357b529d5e95f676059a4851fa9ec1bccdf03f12b63f93e308d75baf22f0f73a4ed3d85fa4e893b17a13f8cc354ee9761ec1cb787866b7bbc0ef35313967d)
(br 185
(pk 8 26 0x2586935799d945625c67dd951ca7c4bca4413ca1f2a69c234af309f795e2d70f956f77a9e392795bdafd09b8e125a9e77f16d57839ba229142547bcde9289df178322cb5dd1cb066747a1ac2706bce5115adfe45169e10e9eb333b8a1af5d38e126bbce6d08d32d4812532f86d7b6e21ee9aeed0ce863da9edbbce0d2beb6333994de44cac4d5bd3e87a9c19bab360d5e6729bf69f53cdd0bdb92889cc94bd89ea7a95b76e8af1c336e8998e33130f90cc71aaf0a878c79f681e3313797a44e3ff996f71792b087ba3ba3ce6e2da6765797a707f7e4a98e675bf75e5168ddb92dea2a2dfc0e93cfbf391e77318bd44a96d2b32a18a3e785)
(pk 8 29 0xfe132c6e6fb6ea91749515bccb76827ef478cc969ad75e679e177a3cb44d8345dc8b36f2a870cce3c24f28b1e13d9d3e6f8dd2ef78f4c5bf82b90b6dc2b60f751e8ba913730625a948a9ce8f4fb4f9bef4dac961e43a884f39e216cb14b2c9b0686b1f9eef94e3658738f7f4767126ca0fe13089ee40e7d04deb0bce26b796b5d339869d3e3b696f4f1199d147b727f3ce0ddde6fbf4a2ea4792c9ae31061ae92a25dee5f0572df89959d7de17fd4f15aa4f3a5c1ca59df8534a2774c79693e67c45665673bdff687407bd1379e143fe842b54bfd34723ffa4a7877989e4bd782d8c9472cbbadb82ba8e9772bb93c2504954f308ae94cbe8fc73754a3373)))))
(br 135
(br 106
(pk 8 25 0x1e99d2d311ea4e7a63c8f45d3916ecdd071323dcc8b61c398644736e8191ad34c322a7969d56f03a7a6bfc63fdf625bd60cdf04afa3f1f4eaecce47931be4d970e56f69b41c239415ee9043ba4ba9ce6f49bb5f64e1ecafba21eff89fbda7391d093ee9cc45e2f0f6d6ff99c347b21848c69ee31e99b8643a9e3a63b623161d19a5bdc6f4ce312631a7bf9c657d4f7fad2daa806ca1de9e0733a3cafb990d6fea66bbeeea7cd6dc7b04a358d9559cb59d314e8afd26fecfdcb01d6b8c9a5c85b4f7f1aebf933984d55d80e970e6545a1ce6768f2d58e19866275554b259333dcf1b986ad8dbade4ce733b26d513ef)
(br 100
(pk 8 25 0x29c3a970efd7fd666fd1ee309825fddf16d740b2d09b698cdbefd5f258f78b6ee91f54a62d0d3344e5a1d66d741ce234acdfabedde9a26aa071b5bc9bae96c59bb5f38b1787bba058372bc7093e38f5d4e2bece88c49d6a244c9be968479e3c1713531a6864ed53b269b778d05cc77d2717538c5aa9cd120728e0dcc40e89226ec6b18be3c2bd42111588edf9434d6fca0743bbdb59c7a0fe74f3e28939e53ddf1d7391b9b237d0994245b556aef478996f070854caacf4f)
(pk 8 33 0x569ddd4b7e9d8db6bd2e3618b4dce1d3cc34338facce16875baf4a7839862d89a586c38867f511fd5f0eab6a988a7fa70c0e1779c6851bbd5144dad98fc6217e9e9753d2c5c4c7aa3dda2b91d1755af4e891798c27106b34ebf52eea737e361a7510aa96b1da5fce356cb42e4daa1d71cf4c42ee234441ba5cb53d108dabe34d253ba5f4b446a7aab5d1f96f361aec3fbd2d718eb5b9611eff0b3b3f5b5e8da8f8306f1c1a774b6eb8931fc4c7f6e9d9a46cb71d1ee30554c3babec3349bbc54a4e677de77abe39bbf060f1609a5bf8f569a1dd4490d5f0b9e7866703e147535d627a4ac0e5ba1ada16dd1f94216d35f442f3554b22c1c8f2615b7c8b430576861cc1ee8695f0dd852da5)))
(br 153
(pk 0 0 0x0)
(br 143
(br 121
(pk 8 29 0xea1d4ac1f37fba53556e4a256e9ea3616baaf1efe843893628f960c2142f8f7e535f52ec2aa963a9b79684663466e3b75293494562de74ea172167e4ee14d0fa8663bcef253d5f0dc52bf12771d1ced09e55e5ef06c35497c0957ca0c5c863b6e2d0aab09087557e68e99103719da8f48d25f518b3090cea36744d307cab5e1bc7b3194d363abd7b75b0c4a5884f57381bd7ea41e8d2afec5acd6b3438e2e433afb08a373e14237af9f4eab7bc9a69a22086d37e8d8f6961389ea33e92fadef266110dc42d089783aa2a876bc2163e156994ca549dd2ea79eb062d73216fea5715f1b1f4b57d56d556a899d3301b8b9ed156671c21f97dcac22b71f279eb8f)
(br 106
(pk 8 25 0x5ce32516caa1d4b054f4836124e8a8ca97f8abea394e5146660ee77dfa5f01f20da4a055be07c37037af9f7e939544c87d24791f55bb853d2612629ec1825ba1f76b7afaeb37d2c56d838f159a6ffade1afd15bb5ad223a9772fb1b71a7abc13dc96cdce3bf9738252d52db985b529edf3d3baa396af4e13086f7b3296a180efa573abc764cadcb2191eea2d9e9c257c3e939f40f8b8e644e207cfab79d81fc2edfb0490d3a12934d0e732f9843eb505e7a3f90ade06f34dfb9c06e9779cb9cb9c3e91d46e97cfd196bb84e0bf884a3a6dc9c484a796cdbdbcbea5f0843a79c7f439d96d44bf348dc4cdf5bc66adb0d506e53c427f7bf7e60c1b8fadba9cdb8486f756b5f2d40bebe44dd39e140908cfb178b)
(br 100
(pk 8 23 0xdd0ec757a9af3ba5bc51e436537437374ecfed08e4b4f3e39bb5edc8863d9d56d738f63d6b4f00f874cd5efd791f8d9c50db91175a3d73e12d5122259e845cabeb9c2e8fa94d3fb4275268f63a59e9e704f5d4eab6aadcdce1bfd3f6bca0d8c119f87dd74f3555efd1b10a5bad3708699fabdcbea55146d34b5853cedc9c833c29acaaa861b5cf4f329d785341ba9e8a91f54f3b0b6f01d0bd73b1d6aa2b29dbac884cf54f50671433982466b357a745cb504d48b9cfa433ab1dfa11e2a92b8b)
(pk 9 27 0x155e785815f89ba7d113ba44fea3d4f623a1f1d4aca7ad4a2dd39d0b75c485bce076a8e412686d4ddfbf29e035b1c42fd3cbe6dce981d89343c94b57df86abbaf7e5a9d363ee47a1ee84fae3fa1e785bd323a17bfb9eab1c724371518b14f1cb6e0f877acd0923be93ceb528b98aad09f44285abbade0edcf169b973eddfa0ae459c927758f4c5b7cbecdf057e20847d13075b77ea37718bc47446f16fd684734e1cc48c967d8b782b7384dd90cb9c836281528b42aaa769d9939d7b16ddd22b3a82a3bc722deb069b910b58331d5724b7a873c590b6dc4cdf56e6a6e3ceb7a58acecc6a7816e29be38a36b057af8b579d8eb37255bcc69ba9c9392e4322ee716a8917ba057891563ce4fd2bc2973a2cf383e552607d4e4b9470a076d464add02bd7caf9720572d63f88b7abea83e36ef516360f875856189a9))))
(br 119
(pk 6 19 0x30e8d2cf54eda3f9552e7a444f5486b7491d9cc33eb890b448baf60c68f0d7b36ad2e496364d6f2de3fceae7af)
(br 159
(pk 8 25 0x1b51ec75a4a9195f0f846c757d26278fec5451c96e15e288361095c74b82afe237a54b169f759f7ee627a9c271fadd7faf8bdcb22891375bb7892a4e89883962eb782d86cacd388972b3a7f48e26b783e89311f50a715ed73ade0fb726747a25fa17f25381522c3f46a38372f74522f423931ca51ff121ee8c772f4a258a4a91845d7d2adb8e5309d12b4e28513c1d5bd35a651a6b74895183af4f1617cc15bf5fd2ccea744bcebc8b389b745d19d36e445d1b111674f422da39468ff37a45a11c7b0adaa3a7c4654629d1111b882b8e54779b185de54a01f15b4d172aa0c4198d5ebea253a6297c3)
(pk 9 36 0x793f84badbf8fcd37e95b8f1fecc8fda5169c951069d3ffc9aeacc7f0ebf46d1e69dec2e5461f0fde647c2095fa7e1a91ce8acd3e0bcc7c46cc228446c33a97b62732e7960d71ad9c69d7d30edc70c677af84e1dea8775a2ab0cdf8b6978e2e52a1543ec62d84e438d65b8fe63b0e778b6a9d9c45e1946776e868acc64284eb33aaf69fff81b6993b4620dfdff6d13c377b79a9c575e47b1c5cc3274361a7e2275c21709d2de5ff57e681a3f09cfa05bfe2b53b6a3d3e9a67275fbc41f55b7822c4bea5a6ad4df539cd4702de646bda3fc36144f0a3c263c37fd7b3eb748fa90b91f5f09d663fd78ac343a213e199d0cc36f3a96aae2825cd8b786629d5155b5ed66dd3a8c262beb0dff1c2e13aa8ee6190da116cba5e53a625bab617674d5bd2d4caf5ecc4b51e2b57c5b88d6f3fae74facf893))))))))
(br 121
(br 100
(br 140
(pk 8 27 0x4a1b796af7e2d934cd3ea756daecb8a3914cb16d756d3e8593099dd5265a3867c49f64fb53bfe115fb78385906b49fcea13bf566c243507ba016d2263bb97dff097c4a5b54ec2ada1d45115ac66b7f11b1ce3c71ca5661137f2257db28ff07131b4fb0145d4a7dbf05b6fd150740b7184e4331f89c4cce24cc608bff1dc337f617eb42db0fe35b5664fb2cd78914db038eee2859bf1cc5d854f16b58e61b9c68f2ee397ea59cda0eef552d45b155b6bb0984fd4e7f08f8d450999af7c4ce74963cb5a2f72651351afb30cd1dcce1b8b7f15f6b35ac3456535b81ba2e7c5b9166ff55e4d65276b60183abeaf7987d26495a57dce01f88b7848bd70dfee5171f8e97)
(br 155
(br 133
(pk 7 21 0x2ea6abe4db3f22cb236dba0b2de7d2aee479177ed0b24f8516f2c6dd7c8fb5974e8c3fe2a38e64eaaa3cea7ef296095bc3a71434cfc8c73531d68a04cf930fc024e98bf9af089543445c6c28afc9b2be221747bca2ea496c771921b2981d8f4e8b2a52e2a949690f6231b34a2c451285b4292092dee2ff07)
(pk 9 24 0xaf8f4d7f8e2c8eb6030b205473392e2e4b796d95b6fc2ca9ea29b6a6165a602d3a0e8562e2b93f33bd3cd515b4d17d7d0492f1e0babe0e2fbbafd92fad64b9cccef26da1e249a8f3995b47aa78859a29a4ce34c56f50e1aa303c2ca0dbaa7bca3c98a7b50d6d74cd2aa0757898462ccb924b65c2f88ade0a893d150e273e076dea1ca72c7b1606fe4269721e1651d9dfb24e24b6d9725ede5f67c0d6d91224ae61305e6ee82eb7c4eb8f4ce6c57cb3e608d4522dcc93889e624a3e8f22537d6d9e57daa55094931548dd48b9f1456979367909b6e242234c4fefe3d521d774b242c3fe2d7d048131271c2caa8543225e73c964065f4129a7a51ee810f62e3cdd2d68b52399e912b7841a62c12d0d144622be80d3e858be2e173e67ec26230957b2199efb012839c25204026d1e51f9b2f5f05c6c17890f76affa83277c8db26339ec7bcc7addc28f6be0b9643b59))
(br 165
(pk 7 19 0x4696beb155411bd17249d0b9d490b4b66caa5b6f33fbc1fcb7919823a5b98c7567c26792c8c081759fe04f6bef62a6bc9ccf56f2d33a4eb916fdbac124bb0b3e1dcb5dea78ad59715bc3b99d4c060201e1798907f8e033d610ddce0eb2f1e14c4293aeb7a250b048d80c1c363f3f8ad4501a7cf6bc7f37788420659)
(pk 9 31 0x6737eeb5f4d29d02cd325ca6c76141263b099ea95e35465a339b7fdfa07f4333d6c06be9a65a6fead64ac8d959c669b58e2d816fd7fcd2c2b8abe5a6b99a6a7486039e57d3c63d53fbf5c669c78565becd2ca633139e8c2096dafaa961b51a6866fdfb03bd6730ce9c1256fefcc2046d7d8b7798413739c6938435e459c48bac9d635662186f79a4a64bbdadf840636139846dfa7ebe9175e01d08b95ee2db1237512db10ad1475928f88d98d7d869a6b7968aea9553afd0d2d31790cb73a39e05ebd551296cbad584fd719a6fdde77eeb6eb959095c6ce1bf38cd59f19c666695ad85519a63d4dacbcd9e5abeaa99e3c6dd7fc88b2d75cac8bbfe564680de9854d4537e61f23ddaaa4ba78f59c930b47b3c8bb31b2771d7d35d558412a7d7896f56a85a9eafb1cce9ad322cac6d611ecb46ea2b3eb236aa4ba9e6757a8ebed1c399e67bfcf41c1efd976bf946eef0d3749a4063eb8abe534781d246659))))
(br 106
(br 140
(pk 7 31 0xf2c201c2c7527957b3f8ea423fd506e293a7e0d9f62faf3ca27e425c9d149d098d3e9861cc297c0361da399d6b613672d36dbf88560bb836e981491a98c20e747f45be18e89878ad6ad94526660daf01bd6f8c13745deff9b64bafa7561968acd80e61e27156c095ba295be309bfae98fd0d9f65ed2e9b9bf549b01f0756c1a6d4f6f3749767c7)
(pk 9 29 0x45c2c9ade4586e45e14c286ef30812d5ec262730fc84c0d7d03743cb2bea6613c8bb48877bb447c3abe6c69615fb39804f4b984f75974b9b8475b1544fb932f0b36d4805df9976eb6c9bc39c426f57d0bade3d966ddbf2fb6dc467b830d3b739b075b1a4dc587b5f7ed9730657647005a4a65cc762c8c022905f8f08e741d54947ce512ee2ff1d26924eda32f5f2657cd25d6dd8a12fd7f06614fc8ba298385873af8fcd22eb156f338244bd163c51ebf239e94589c2e4126f2885e53770a49dfada2eaa59760ccec3288255fe6fb11994999de4a3ed42d2cff7e8f6ada7416dcc7494cdb6e9aa922c1d5ecb8261c43c5bf96bbc26054f9e11b8e928a50a8ee6b5afa09111d6d83adb8d259a2e0bdab74bea5ce222de86f2c45b184e7fa8edb837cf0dabf494aa497971e99d1e4b8f65e140248e8b0dcae9167367a5fe308b1b275f6d33))
(br 98
(br 140
(pk 8 25 0x32ff10fafb219a61a877584eef3f69a2b0571b0b36b07f74dbf994ee89ba7702ba8ef382ded4066e071b7ec7751c862ca3ce8a83dc96f779c60bf75341f4fa1d4e79f425062bf496a265307d3e8757ab6364dc0bf5dde2e54183fbaf4a268a0fc54312dba9c27119f644825db8ee36fda2a745bf089b5758de17a5fc63bce19fa62cb58ff370171abd941d53a1d3edbe5c0389cd0fb6f09add1534a9d84fe1323f0a98b76934ccb7a3eccb9cb707c67c6478d20e67136981bbd57d96f1a8a9b2fa47ade4c5b2b5791e57c6ede2615c6e13335796e5bf09af3436fe07c72fb0e97168a2e85372d33930bb6a9c69c3bbc45e6af81bda9375abf7ba4e74bf9)
(br 180
(pk 6 18 0x45abeef130144912ce4b94464a77dce4fe130abc5c5ad2e9f0124ef3ca25d97e253b2b68983ef33f88ad4970ae45889e815d2eef57bd61c0dda14593f452c86746e0ecdddeaa333ddd)
(br 103
(pk 5 20 0x1164cdb690d4e033d5657b2b384f50bdde5663cb5bac2ad459c5b09984cb2e3)
(br 115
(pk 7 28 0x6b8755f116e4f485e46ea296b9c93a5d5e3a406c2ac9ae224b8b7a2378b57fd40eae79f174222e7a497a2bbc0af6b08a8a098752e7a7d62446eaa973d01b0927bd1e4bacad79722f42217a165d455534c9767d384c0e59)
(br 105
(pk 6 26 0x1bdab334adedb997d73b8cf3e57a45cbd466b9c9cf8e1f56ceb8599c0fd784c0d852e2e81f49cf4a2e8a07e24138b96a725bd3972589c269ba5e84f50cebe7a72ef4a2a2597ef)
(pk 9 33 0xf6560ad348fb7e523d4cb5252caded26b6a585e7a9b03e3666037ea5c26dac9cdbdbc15d4e02ef01839970abd832fa633a2fd53b8c6c4e0bb488baca687a6be518dd1e920beac87f282e7b7991e44173df9c774e8b080c6cf569917c625fa4cdfaf4e222d2fb6d7ddeb9c0b2bee2562cbf417d77099952f970f3e549759d14b03e2eefa281b8b21644e361afd19a3ed646e4b1fe46f6f03f9e9765f29a54535ce35f8f03e6657c092fbc6c06e33bf0abccfc1d98074bab25a16fca1fd77784be5cf19bf59cdb8ce25db4a20e6dcffb7e516516af718cd457780d84d2cbc8e1ed7d35851b25ee8b292af65dd685a241782e439cf4c6f5f29297a0b81ce8905cd815ed651dba938970b3ba5ba680e71b5acf7e46f2584079425ee8cdb4f6bed3328890d7ba6bc6e336723c5696b799e4466af5252036134d9863ca7a676bf992fbc7aefa2cdc6296af4b0a33cdf296b694c6cc2c7bf63345d7dd665f334a8adca168953817b72dba8a15cdc0de1794affec471e9247b380c26c599f29b7e9376ad6dd3a25a7a65ab63315fcf0187faf8e13af1fb8bf535fcd85d69701df4e5ddf5427a1))))))
(br 102
(pk 9 26 0x3728585c3722138acd3132375519b9996d54e0b9e8d8cd1efd1d20aa9c5d6dd0b28c5a8a5148f1fef5a1038b96bad9e331dc3d0b9d7afa48ac66cf261e930bc61bd40ed767e56907f944c274936d0d662f61b72ce15f5112fc5a1794662bf952e45958f389c8b86b1dd0c3e0e7962cb225847f406aa4fe1578dbca3445ad68bba74b4e894468177d8a38612286ea2973389bb0c3e7aa2d463c8b144db37e05ae986e34fd4cb9e4b916f39590ae862be8b46e8bb80b4348a1bbd51e0ae563ce8580e5ca2b4259f23d08faf998b24dfde64bf26fdb71a63449cacbfefaf3ca34c45bff2bd5799c2c930b2164536b2bee88f51b857039fac3c73f587841afd16443a101859330cd44261e50d5b618b5bc0b1599f2bf6a92e9c0ea5f74af81286a5b75cbf955f9e4bac93eb704afe37468d8375ceaaadb81ede1467c164f8989be50daf80ccec2e3565976845163f2376b256fdb3)
(br 96
(br 180
(pk 7 20 0x1b5f458ba59d1ecbad696257e864296189ce8b07566473bd584356b79cdbe228f7864a8baee10c37037510750e47388acd8c8b2b187f5129142e9bb92b0c356b02c93abbb2fd2506d7dbf6d689048f6138b2bea3ba09eebd5d1057)
(br 140
(pk 8 32 0xb78060e463356d8e5a6fd3ad7e2b334c6559b694cd2c38dcac0fadedb89498edbde11e8ea8a03fe99700c9b084c1d8661338909bf835b9363ce3f958a40d725074adfac391774f55ba5dc3495c79b619d356f75ad65b96f2636ebdba342961b6e3724d5e8aa6b0dfa563bb086e38c0edac308c2e4efe37ca927a7081f9f08f92bf423127e83a75dd376bb9b7c40771f7837298e5ff48fd12dd06edc84afd29b8c27de65236f1faa6d2199863dfc0963c34dc59c40f83bbc06e3438adb90d339fc6953199972d941ee8eeaf4301f8b368fa2281603ae91ddc675c5566fd19917855ec31b6ce6eb48520dca63747)
(br 115
(pk 7 23 0x63125eb660ec3cf4eab667d7a6b09e99fae29f5d96217e9263d2c739c9bb6c55cf4e8b948adca73b09ebbc79e1626d791d4436d455f556ba6b0abd86fd74956b4b145e7e4a2cc680d84f5de7448663a3a9e7a4ac79c0e96aaa7ab6263fc7fae6933cd99e3b9565b5d4d4efd0de19fcc5af01c4c249d3fc4de9ebdec2931653d1eb590dc451e9eef11eb857)
(pk 9 25 0xac36479331dea5b684f09981c15d5e131a4fd3c8f1eaa967254753c1d2aa4df4b3235d7e58f61615d793538ff5ca78d9e9afe32ab1d86e3ea11e4ccea79b19f8c86c309d7b6b0bd48f7a07090a2b7868fc1d61019331de81d976d57b3c15dc609b8c067aaf9fa795feb2381bee40e8e2675f01b0ee80e17551449a6995bdd111b038bc58bb881c7bf6d6129ab6aa8de74038ba143d048b95a3c23dc55b64f0be32980cce0aec315df4695f6de0b9ea1f3d9f225c55b7a85f2981c448591cb781f03a8e442282523d7c71b8c598d6b53e58220f66264d05f8c560378f0f9e80fbfd6f59b14a6af8f7e4c36d16dd26e3a28f695cafcb61d7089aea2ddf301ceb1e9a91deac506e9f02d4f159b6af49388164c43670f8d386713a99ca6db8e27d263fe3c8bc56d02ebe36ca6da556933b0cd80de3c8b36c6ea9167bf2bf23825871ac1b8b06e71128779cfc610c6921c78ac8fe316536d24e91cfc0f80fbfc460e531b1114ea8af86f1e28b89fd9e7e5))))
(br 90
(pk 9 25 0xdd26858242c87ce6acb0bd5c6dac39156fafeef1a3983da8f1b6dcfdd6d2ee7169377c8f3bf65ad7e6e73186b651f3f0cdd30c3ea0db739c2f28f4cb0744dd65a3371abc3e909875f6d1b36f97a1cc3e04f930dea1ce65ddd0896567f65167a16a794553ca2cfa5260f42f2c3944be2ebd251552dc9b6edb099ebf9afde6efe9860d7f039ae7a6ba5f557996679fefa67befeb23f9eab24c733d04a9dde4be137f51f11d3d6be342866fc9622a374dc97c4c114adb753db64dc351eaf77a68253a0757cc3a39661c0254e9b9d10d37ea0cc6aa2360e5acc5b936d87329ae4c3e3371c91ea9ca2bbe1d550b7957c41ce876da267cef5bd0b175cbe6da3c79cdb6fcd0906b2dce2566868364ea70f3b9b97da3a85825e90f826c3377f35d85c6ca09578b60736f6e34a474f8ccb7fa4df8ae452e9f91a11e7b78ee1f77b69a47fc265e2a39b60797719)
(br 72
(pk 6 16 0x10ef43afd3490c07b347ade53bf8df90c6487b59a19b80fa45510cbbc939febe5a82586478ca6e9f36d5f632cc27319ea1de253cac0761c32ad8cdc433afa1653e7d67e9)
(br 82
(pk 8 27 0x67e0c7fa59ff7d8469b84ad728252046fd4d28586dae33f9ebbebe136bd556c57c57c5f239b86abd8496f4fdd6cd70bfc8f44d6bacc1b8c068a36164cc07154e893619692bab6ba63614ad45620d6711a41bc68e2ba7f56c938252db05322ad5bf64ed08e896bafe46416b79c641f36d5959932d60d7d6780c483204f11747ea527334a833f83384af215ce6d833865126f6a717a02adc2c3daf8094c35c636b357b081d0b48a8ab42ac9d1fd)
(pk 8 23 0x29d3e3ce1366398c8a3a10b2165bfa3826af96436fb16b192d8b73b9b60cabefe0b2fe862190bb8fe090e9e80919e26543859c9cacaae27f4ba784e7a78b208b95fad50d1c575b92bf7c5e6e742f5599fc519144e7a3c390c872bc18c1a2b4f051e3e96fc9f6327d0dea60f427a5a16190e1ca7ee5fab3158644e0b251247d08d7494fbfb31e74349289cea38d6e4fe6849f511984e4e13b0c04e858c9f8f37251cb208aa24e763399fe830b383123966be1924728a7c09a285903e0951565f7eb9e8e4907727618a384d7c4484d5068c97dbf8f3845b58572b2f52b9b8a242c511668f377a8f7424bdc8acdb1ed3c2cc8a4ddcc18f5e1db50b47d5372f56fc28a8f0ec18cc4d0b3d4f89c6855ee6327f97732b5d5ec2ba611c3a8a7a3685ab69f53f9)))))))))
(br 119
(br 115
(br 161
(pk 5 16 0x5ce926fd973d5bec1aaa9ea32a7c8689a8e075289ef7)
(br 135
(pk 7 27 0x2ad1afa9f6dcea0460f252ef4bfe3651c78cf4a496fb2eef25cd216562e49786b7897a79478325fb934b24ba2897c70b2074e4cbcb36ce2a25be9e49075e46e8c6dfb9594b1fd53d0ff1ccbc79328ea29b636f2c36394ccedb88334bd29d114f93af54e96b537dde4317)
(pk 9 36 0x1474b8970383e369a090470b1b539274dbe80f473f89722278342f1b94cfd1162a2d18f625ee6e7cbbd1e2b6dcdf0924d2e626ddc58bdd4537d34924cbe9b23cac5b067c8a286f774b9b749b78e62e49cf38e7a1392bdc64ab7bddc9388b97d4e0eb423a49e37d6a51dc885df42f9a67b935bc4f4dc93d1f28ec8462120b81e9e03e0ce3739270cfe5900e515ed1a25deb347a8e36c365159bf974b036fa673f8f65a7c123d4b4963b2e44234916cce537a52c277507c398928dcc753195847861eb107c63974fe528f0631aa39b09b0458ad669b71706f79bfea03b8d28277960c6c426faaa8e8f1303a6f520f3376a8555b7627165dff4359a676b78945741d3289c7aea479cbddc97cfe73a328c9e1e89f467f1588b6fe9048d813353ea38a763ee5aa8e85946e64c8f28d29971e8258d481d47b7c6f9723d7b89d3c4f93cbed4b06c7218ad4acba9e6fb0e24a3f78c57d34c4d6aa3aa4b359)))
(br 100
(br 140
(pk 9 29 0x12e717f6172fade9a226d6c744a5f0ea6f1779bbc95e96e5fa5ba5c51e8d97c2274da11bf74403d18494704fb9470d7783a7490b1eeea5a62ca4c749586626c3fb1e8119e7c2b8f0a8ed84453752ee8601d6e474c9b2b97da11d249d228540f849fc4bee96451d467312fba49c2a7b84bbc049b3e01c2a70dc1196a68bedb71e346fc6dc7b19662923d0c6fdd11c8976e9648ff7c285b9301f27c442dbc9f6e6693dd9cb7bfb68e29703bb12e9af4a0d27268dfbf78c6662a73d010d83b6a3f1c171b09d17289d34a9c6d2eeb5983721869e2236fd1f8426638b734050b2d34927539580fb0b6c720e9474e2b4d779d13fbdc5944b2ed0cbb82b7f31e68b2432de22bf6732df462d0f3b1477a939341c76a2e509a8f08e3bacba8a0a85d122b684cbe3a4ddfda3c1aa365c74874e6029fef91637)
(br 135
(pk 8 31 0x32e51f2868fdb5fa960be39c69e7547feca3b74afa0254e9e9270aeeb109380eee5c6ddaccbe36cb58565e7e682e072d36d2e24e7484b017a4ea8f3d0aae7139acb84a16eb30b4e24e0da7924b73448920ea37a5c9486893982e0bd14371cce49ba8ce7c44b964892b0d21b948f7ac51b3b514fa44e3897a79108c234b62968d916d218b226a79081b81d4f51d51c5346d8ef4b8e71090b1d2677ede493a6fbb90c4bc9375cc0409c066bc9ba0e6744a162e9fef)
(br 134
(pk 8 26 0x146467bc442369d3aae71fbf58e92aae3763da572fae38dc11633479046053efda167936db4e739e551c32913adf5e953bdd12ee94f98bd34c22825ba2e71f58fd81549e5347e92621176f58ec5555bccf2c311f68a591db8c7488547551ecd7ed68429265d8a754e8912736aa2d0fd3c39bdd125ab78087d2cf4982fa3c86b783e530ba6acc6c021738b6c1df25d35299c7e36924dee79895532e220b934e997c270b1ed2d8886265b94e0ad1fef091e10be4edebf89fe36383eaa38d2eef24f751e73ef)
(pk 9 38 0x1d2e0b91014fe529b68247e92712108ee5d734098387dd6b7bcbb3752702add0d131bfd81f33549e40f4e893efc4dccb2b9dfa6daa8446f1c2cd7866e2b40723edf4f08cb16b3844c5e809553365ce657eeae7109b67bf147b1cdd7a2bd2cf54190d6667856d3b24ea7bfb0838df63dda697d1b494eb0e538a3fc807fc98d3eb324e2e69a358fce69d3fbac9b9b2c88fc733aaad1d957cd7a5889af33002462e7319bac12542d6f02a12a57319a6894e973bf96a7d85e807cb272e23fb6da17a58e4a116c2f744be3a171bbd60fb733566448b3373dc8c7493ec242ccf80859a38710fa8e597625c452680e103bcddd5ec22a25668f4ea7ceff63bcb8094bbadfba33086e3fb08599bd481f165c5fb25c12e64f8c51b384b87c74a27884d4ce3663bb78ce04a322fd90d3e2b548b26171fd0229754f1c965cd209e584b937302b0fa5c45fb4f989cc2a1666869ba1640a7da11165ce6fd5533a8fc86d569eda1307ef))))
(br 116
(pk 3 6 0x172d514df6852de9)
(br 106
(br 140
(pk 9 22 0x13639b4d5abd8b44dd85ca3d140fc2c77ee5060370a2b172e2f7735afe3ce5d0c9bba8073d0942ced88e2ca1f020f40ff97b9ff2e6ff8b0cce1751f09370bcde8ecb8ae83a91d19d473a62da572161798ecb9c87307eb274ccea4bbb17b913d3fb197eb3aa8e260bc2e8596ad4090f81f732d70937c29857f037edbc7073a8cc57485bfa453123ba1146e091c91bd141f6119d380da381143fba71399b9ba15dee6fd86f27f65fbcdd2d6977099c8e6ce9a0e9ebac09dd799b8e6db3d3ff159baf38e61518fb9febb8c4467ba493054e5f7521935682e30ceafa534d0f968398415dc8c3450c30b2164f899c3e5a73114397b911de18f4fb9b00ff1071b09ae7f490b7a5fcc5846dbd0cf0b2744a7ba71c7f85c6da36f734ade9aa291b8b9375f435b486ce5a62612a128bae98e56130f7931ed587de97)
(br 97
(pk 6 25 0x38aa874ea6ee5ba3de965d357d55261e8581c51c9a9e9ac18d83ef75664937f407dab9c2ef563b0d84fe9607f9)
(pk 9 38 0x48c722698694c0a3d0b05ec213ab7bf4ff629bf29a6cb0ba475f44a0f85f63c4a7b94da121ceebac7beefd92e07dfb332b2c18f65319a16fd89c1eeb25bccdfc9ba591b1025ac8471e2a11fb5d09ccb8375bb0cc3332bd3aab3345bd8918bee577939356f0d479d84efd83e47e5aa1986622f58c3766ed1d049417b6c1f094ae7228dc939856f05f6ac49bd4bacb5fd9cdeec29b4241878ee83ec5d9977ec2ef7fd073959c26f6b847eeb5f4e6f7015bcef06a738b2e9609c31ea05e8e22394e60ab747297025fc9a67e407d2efdad5685b25c126c0fa1f333d60cb4f38692797636035e4d03f7d047072d3bc61971f6d42eeb48e13d65eea392e095bd85199d87d7f39969303863b70e52e31015615b723451b28b0c620e5a97449fd2a71ec2ce353a16ec22e61f7e3693ad5b90be4bbd2c35509c06684862ee95f2e08c058361e5d54b52dfbf225c0e757ba95c05fb398b948e0903ac5477a64742d66862156d8d9d90bdd7bbd23901dcc85ab91d2a7cba1ce0bd554af7d29e11e57a5fb61a980e9203d380b06c378bc1884ad5879725d4e731b5f50b8dc4de9fac9242930f)))
(br 102
(pk 4 6 0x1f36c344be5947b2e43)
(br 136
(pk 8 34 0x7a404650f6347a24b58467ee093d02b347480a16aeedba73a5acd37684df24e5a7646f4eb518dee13aa9fda16d611eea3e46676c760c88c608e5514df49e7720ae338a3ee72c47bb14919b1cb43e06e320544b34d7bf77ab54dd86c73f9d6976e5123d3fe142c330f8f44b8cba8f5eeb45bc3c089739dd2cd85ff61bf46ebc12f8535eeca7bbd60d5ec6a40f952c2fe114b4463cbf9eee8641e86638cd1ef265a9048d9e703dea372d579592c9754b1fbc29d89d45cb06195982a0ffba3db70686e0f05ccd5e9b90c56399f)
(br 155
(pk 0 0 0x0)
(br 98
(pk 5 21 0x65ccde9717b9444219dce85bf66fa9c938881d8479973e31ac8ffba71bb05eb5)
(pk 9 36 0x4b4e9d4d3298fd44346d7d2d4d5a82a23c625c1db4564fe3857ba25f0c0fac81e4bbc9a6c35bd3a59579e89b944c21706e5cb56f9f1444e65fad8e0bbd7ba4fd64ffde79cb7a4da8921eb52b1278c0f76b7b153a1736c42073d57b0b742a4c1478d2e1f1982f049ba158efe2747741ba13cadc39ff9bb4747856eff70ce2ab7a7d876c97cb216456757b9d147878f70f19b14354705e9f04a741f9a6e86cb20e4cb525de8f434e6da85bce0afbcf4ec5b3ce0387f1c03fb90ce67bdbc37216939de13dd3ce537bbc8cdb4dd7a3924e4367097077182f3b19bdcce25de91042cfde437d7de4336cf3ad77405fb4fa9c451f8419bfe97c3191ba2c86a5099a4b6a58e5348dc648dfad2e75cdc1a33cb8e90352f0b1ebb02fc760d86ef7f226b23b0f4f80913fb30ddef76f91b8b869333b5641efd85dba152178465c252701a2b6dccc4b965fd3edc88d1e5a676eb1c74a16c33b6156583010f81561b553866ef2209878e444d28f1d2d09270542edb945b44ba983eaca58b21b81d88b45f5970f63bb6189f03efadd2d113cfc66c0b697ef9a9602b0fe2174b84e6d99ceac74b260f9dec417824f539d5f4f)))))))))
(br 115
(br 106
(br 135
(pk 7 21 0xc196f7f8833b21b15e55b1f81969bcc772cdb08bcc1d6f7a774c787fa3deb2e9786c1a3c0ef2973737d1adff5bd5b399279d01d4c2143334ede5868f8dc4b9d629d52384ef2c9d590c94db55b61a3d9c8f23f0d5b365f48b934f216070d84813168f263061b2646f359747b0e6ea7a4755baa3893479d55953c6c32dac321)
(br 140
(pk 7 26 0x5a9ea5c6d911cade7f57dee363da38f4f9d39ccf31baa5384b2e8dc858d90bfd1597b49676180f343fe1674d556fbe8f54cb5085071fad63724e138acfec333825be37d4e73ad8d302b5ba2804bab0c2c5c071b61af7916af4468dd74d4529844745e44fdcfe8accec32de1a07af12e2b618e5e94d0daa07cf5d9e96fab6c41291d17a1af2532dd5b43)
(br 134
(pk 8 31 0x8d172c5c8ba1707d4e24efe5133e13684849da669be8637d2154521c8e05e2cc5b5ff751d4cbbfc4e04a5dbccb83585835c5b1db5839a5f4ea1ac761fa49a79238dcdf9fa5bd35eb68dbe552c70d2d5b6748c7f79a71ed163cbea68d2f29ac52d4c8b628694c85bca3594d8d514c69cea6bcafa62af8fc277bd6c3f2491aa82aad91f7d6baaf889cdd8e605e169a6916d1b987e554ea738b113626f6a27aa7ccaf817dea5c5b2e4cb79170bcf15b27bca4709d52bd8e41d36c6cf234c7a697d7aad95b79aa11a5f138b7b96a39db8b58f62094bdf091623b78c44c86ad9ecb174e3cc2c4f55236f7671db6ae99d44de58d37e532ae0c7b5b29fc987dc7a6d6f2d59dff94361bad95b45c7923e4ef2df)
(pk 9 28 0xc44dce323a5c6c636f07048074b8ad861757c0962f485bf986397332b7c635e3a8256384c27a6107492180ffac1abd8cdb9b7a7a916b07cfe61093d6203df47b4512e7a867300ebef894dff7eb722b39a8aea60e3734d4e3956c6cdfcb87b8eada9dfa0731ddaa9cc17319a555939c9be9acbb6c781f497bb9b75ecfe63ee5862dc2c5c8476f5ce0e6fae6398d37a2e03b7c37f94f493865336f8315cb18497e25361b2e368f744c707ccbe17479bf34c35f1660c7b38c58a2db13876cabdf13192e7442369ac1abdfaa9f273ca2e8fe6c731728b6e13cb86c243eaf75e65da4afa5906459123dbe45d3adefd23d4f8311e979a13a38f6158fd4716dff5791e6c34463d9d110bf524fe96094311fe95bcce96cb88a68f651049e97551f695f5b29c4b89a9e3fc81baf0956c44ff42d1e92db3a0ef94d26712e6de54f1ed475db10bf5252d5b4ea6a985d53abe22639da9b686c6fc795f3388c689711f11ce9c57ed65b5bf296f1da5f6daf07cf))))
(br 98
(br 180
(pk 7 25 0x10b197afd4b551f7ec4e5f8b4fe137c97289954e0910a75179e21689c2cb238329daf22fbc6fa9dc4aaa3ea28899640cc483e4bf99175f0c7966eaf1fa59e9444c1fd0a7d2845d28b1644fa93fde28c2c45d148874f9abe0b3a145a59271755f1105779cce32964577dcdf17)
(br 140
(pk 7 26 0xdf1341f7bb71156fcd7d17444df172af23de6c70756c6d252e7a67c6f92ed7279889e95d3dc97b589744bce36eb7ab6b59be3697af9b70ae30edc15e9c4f1be17cf4d35bcdb8ba8b4718e5cf3d08bec6efe30b104812560ae1179d3e0ba24125a38dbbd61cb8cbfe7371852ecaf3308485ca636a28eeadabdbf)
(br 139
(pk 8 26 0x7a459d1497ddf5b57c5d09cfef4c59552ecb9277985d2c4f19fdd5f1fd47ef3be5081f9f2656d2f68ceec2696138b25e9485d659a63fdf85333e57785d2cfc674b0ba97691fc79d9ebc9424d691755ea71e796092a2c1c539be5ceff45165fa65b584e3cad8b81f426551de91fbbcdf158aeb2e8b49685fa2ca696bafc1856fd53893cb1f91bc2c2f836fa45a899d0d65152cf7e13e2fbf25c9ba2e3de62be8ab9d347e9ce2eafbd)
(br 133
(pk 7 27 0x2b3ea5109d375af6ece04a73fa46747d152d34af930262c09a6eed83091fab653111bcbd52991258f22cfc9384e8abe9a40724ecbba4aec0791c07fbf7ea74594b0484c848b119a13af01f6936b61dcce6c515156bb780e839d5b96dc59159464a5c0905c1f26368f03e8409038d93c492debd2d7b1647e696d1ecdfa3763a755b29b068f5cee2942af86e16a74d7f)
(pk 9 26 0xa608c5bd0b8a35eda45e0c960759d5e17628fecc968bada3c7aa5cce8b0b9e9b08b7a67070ba9d5b77b068f51d6baf95f3700ea5d3fea8b3ce1765c79874a245ce725f1d31d59ce2c7d2097abea440ea4e59dac4bcdc7ba147e5125e92eef555ae682fa598e116ff5716d6538b388bbc34a67a83ae2aa17778ae73ab64e7c2c1a6e79c2ce8647183091fef4a6ada8edbbcd371b0b35e67139161ea24d342cdf94fd48d6645d6c9777988a3540fb3abc3df556fcc0ea2d66af6177e0d1e9bd141705d6e45e5264b15df72bd2c9e146ab065edeabeef47a6e9a26fe6dc7b5060e89ec192e8a85c58d89aa988ea5f63c6ef30ba1d2f66e13d9c939379f1647a2617048fd7d0122724d886248945f79de145ec5a3c892384eb9c42c9d419446d2c64b970f4c5c2ebe049168933cdc44a76636f0b224a2e4dda16209fd47bee5157e9c8910cf7271e942dff160bb1083a2947c246e59684a71145c78a78f56c6d1757291ea2b7c316757c64acbb7f59)))))
(br 90
(br 116
(pk 9 29 0x2bec3c9d662c83bbebd7fade4b9a3df771eb4ca6ad92e8f551cc1ddeb9c735cee2c7493d55266dcb596db0ee968647bce39d78f708c77acaaac324a192e21ae785abe8a1e826b22e8e907cc6c1ad453992c4ebeb1c4d66af94c7eaf3ce2e12f964730763ab6dfb9d45174857e94d2d555b3b054441d34b6973a5c73369220cdb4e8db1e920925e398f3a20de9be5a96b245d6ba6937c1c4ecb71c328a04d290bfb812861e01cab5b36e5b0c3dfbe8a6d92e4ca2c78a62794174b497a216973b7f8a3a162e9bf1dca6ad9f9fe07135577b892d2f7d31d94f56f3fd835ce076d5a4275fae18e094f88a241f577278d072e6c3a3a5dc3bc2d4e34ae757c4d28e90bc184f4b84cb67a554edb567c43b8ec2421e34a453139657d6c10b8a1a8a96ff06d22a8e3f1e2faf8e97a54557a9e89539c83a1716cff0e556582a220936f6e25d1e479a5fab79bf542e47f116c2739cff29ec347b061257838a2edcd2f4ae761b8a5c2c4b88d6de7cf)
(br 96
(pk 9 31 0x10b0943f62f35f4d65c593a226c22178ec261639b6c48584e5164d31fab6da9ac2a2adeff17236e594193e2aee6dfdc7a266da8b7257d2c42ddfa474b31acf88b22627bdc3a61ef23dee512115f2983e760ead95bb7a8a3f794f9e85f13b9c26e34f063ee0e1aa298c5665367be4e093a2a7c92be535ab153a3f6d6e4e8b0bc944568f1b4d5bd7daafd0b2517bd7994f555e54fc32494a45c8fc44f658b20963aad94cd303a85c494859136a4c2e82a5585bdc07091069d7f935550c7f8ba22c9deeb79e85909a7812266c0abdd0bef4f8594b638890b4298b55b5fa20cdba28370b1dc6f861e5145d3494850554f4f9cd73abeb50be514a6a52429dafacaa5724878ba4c7f8396a85a24a6921abe3f439de4c92915b8a69d81e58b9cba927307a8e13a78fd6bde79c328a964926bebd1889d7eb8f3845132241d5b329b4b3a22132f4f1e9e25923c4d3adad75381ce8a9eadd7caf9e9e38e7109c2e949555f431950db6fd328de19450908a8e7df87cf48e4ba094b5be69860ad781f57c5965ce88d3c41ed70d83abba9edc825fa4debc3786e6283a29c73a4703b0d0b7a8e39dcd4a472172861cb6d4f0bb5f51cf)
(br 100
(pk 9 29 0x18e1f735382a55531d27113b794597955b1b626969d1151dd8db53a8eada5ed10e6bf46d8384d2f885fdfa9d2de42e121643a7f1ddce03c93d31c423dbdd66da46e09e26d8fbf7fce81dd084ea88319ed20e13ef1a4f5346e3c267df9f8db6b271ecb21e2de593b4ea9d4736d5b31f3ccf9607113da78d0bd2df2c5923736c1f3a8866859914897f5994c9b5545311fe2c93778598f24b6b2777aa94d1eb34311f377eb6d063fb7e47e57904da87445c927118e391b8bb6c177faa9ced47336efa4be63a9afe4fe792c1dc1ace2922c9377eb86dbd20ea5ab63dfa8b9e109641256d8a496af4049649d7b08f384f244edb497d7d8b27317d691146b1f93773ca61a4a4a520aeba32d3abba4551c4c6fce94bb51b61d25a2abe82a2cdbc2c90ccad26cb59a4bc72d6e725c90982cd06e61e3efe1662be9cd9eb57f2d69e05424090d34a7d85c1ad08fe6e214c4d34563c97855dc7ee1a29b57d3626f93a45920549bd258462e79d74e39d6f02beeec73b53c4c1eaa0e996831ec95ce51709e44dd11e9fe687a2e6cca43cf07ea5236e60936c6527eee794363a6ae7490244f09269e61627ffbf18a49e8f694bbc38f901af08125936ebbc6f59)
(br 94
(pk 8 20 0x34cb7e4efd491b7cb55dee66f988a28b9b69d313ce3f1157ddf2c0f9a4957d541c0d2607d1c24d0f909bf8db1b0793588156df4225f9d1fad091b8dac98c56d22279c0e8f7a076bc6fb7f1bbd796ba1af4a35d147eaf8ba37f06ef32cd1b75f4db6fcf5e5a1264b3ff4f175def4a3d34924c34269659799f65152f685d0724aa9b62ebc85ebf5c039d830baa3a7df8d2f7e55b3d26ce8e1)
(pk 9 23 0x1943f049eb161bf47bae2c85d3d961767c7f3625b073b0cfd5b4fa9c5d0f237399a6071b52bbefc971256903e3636f2995a4360e7f175373ccad71f82479c1d2ee9f6f98696619452dfcdf3133eb6a709bd26f0e73433ec22ed7993b09360c1373b29ea3bb9db5e8a3c6feee368f25b0a3d9eacb2b683eb63b3dfbf08de5abc59b9ca3e91451b9be8907c1207d1ea91e49269f653d30fa46812055a1288d37312572f4a7d4791d0897a96cfc4741507ddf370a7b17156ce8abc12c3269c29eb6c18b253717a65e19ae61d7b2b0834fe7a9f261ee847b1ec18e9b0bbca3370e9aeaa4faad781fcaa7613d2f65ce596bade0f53cb2df3738b1115d729a471b7788cef26af556192772f621a8ea5753b9b098a24151463c899148f6bb7c7fdbb6e8a4eab6af4e73b5ce1a4df425104a9cade186debbc63855ff24b3cb1613cbd2fb47112076561c4755f7df9880f7a1d5f69a079eb6abe87398919b737779be09b5)))))
(br 96
(br 163
(pk 4 13 0x15b2981d1ef2c31c8da16a2e92bddc5bf5)
(br 146
(pk 8 30 0xcf2612109fb738f62d83c1c0f1bf934f0f75f09826595fca10b2b480e091903fc47455ff257e194c0ddedfa9d0a12157d4b1083cb1ddae90a3f3fa74295bd8aa796e212fa21764c3686218d850a590abe8fc42345bf290a694b3113d3b346565fda5aeb96b1c9581373997c8969b96c126979214edb43cca62321bc3298939459a83e20ecb9efe92fa329b8527badce4bb721994f659f99ee926ca3879ee075eecf07bd29ce8a8deded6744e21b934f09959944d6bdc9254449c1e2bb9c43f246bc38ddfe3b5f4a2f7791b1d8381f0e439e3b735df76e4d2f77ca5bc5c8c839269af2b9db92b0b9c981d7db7d3d871e53c1f81faef113c9843738acd7b317d0f37d26de6909cb03dd9c7cb68b3926c36324dc3ef)
(br 94
(pk 6 17 0xce264b074ff1a56e9f25b41b5e36cac599365159eef4f6324bd507ae128ee58f03f6e0a7a883f275db7392af90ca37)
(pk 9 29 0x3ce3193c72af96a47c48528aa16b3f49b93d9e96f92ee44f4f111e7a85bfe394b08a21dcd383e1e88a126bc909ba20d0acf75e5af79ae9b67a69cdf115aa5dd739d14916c1c8fc30f38d1ec6bc90c94f66223397784f2e7a720f81771ed1236bdf8721ed76830f38754946bc9638db06ebf157b3e4703259272b357aabbf079f5c1e6707ecf276193ea5b9cb3db9e90dfc9394d03f8665e261d061c9ec9234398f3d4335d25860e9b6b9c8ae78f61391db79b80ebd39479e59d8ee9a691b3d6390c360f9bb0efb3884d5e73e401c43d779d3e2fb32af907d374e757c8f3d2251929b6f291f3cf386ca3a07c86aa6bc90785ccbbae72ad78125967a496db6ec6172119a3af49e7074b9e207cdb432dec659d784363c3349e8f3f91e7395cfeaa256c3ce11432cabb665ad934f636206b7a510e8190ed78f396dd252bd2c32b516d9c5775102c5b0c99ce8d9b1c68e487472ed96a0f4b28f9e1d6a847faa97d81edb1b0c9625b95dba393c89c32aad4cf8dc4a35d631272795d03b5dc0f091b927ae7619c73dac630f7faf9728e6e49fde2aebedca25579c1fe9f5c1f3b29a6889aeff13079de6cf40f8dccf9f1ae83849c9b933ce39d739c9e71dc431f4f))))
(br 100
(pk 9 31 0x1e07fae89a392fa8a360f1128ef5dedca3da1193fbba834ebf40e934e53e5c7afe34b59c96b5e03a9f3c53ab3ee228977cfa1712ba636ef2983eafa50ab64be22cb91271cf6b83dd25a3a3ca3d39126fcf672537e574497a8f01acafbbef7e397e8fa103cf52d1e0728fae2e7b553daca3e5d5ecf9773efd454a1119f0ea63592bd47d7f7064a72bb60f88a8a7f04a5806b67875f7acabb8459f6514fbfa73f81ef5de250c8ae6392d1e7dabb94f4a23b9a78aa49c96ff7985e8ea29fce8bbd0b47b422b9b9472bcacce32f27b9cc09cbb8bca160fc246c855153a3d9a5e43c0f96da532bca73e13ef6b8882e19caaf812ca8f29a7381fa2b2f6a5bc92e619515e4459772135abf91e0f10b8b69d81df7eafa4a9ea3824fe7fd38b79b5a9fdded76529abe23343734577a6e4c3a592de26ee90be628f5ae1)
(br 94
(pk 9 28 0x2ba7478b6675f61d5ad3ed4a5aa1094b36348a71a3a83725615591c0e733fbbd1e369a09259b784f5faaf1595ec61ef42cb8d1c43a271258d1ea39c89296cb8c1a5f09ce75c921235ce41d9f632f4735ce4c4255390642c7d4fb106c63d228fa780d967f4d159bf2999d1bb6816fd71d70cfae7f7fa8329f831b4782555be1475f6e098df15a9ca7b99978b2e1a8f7eb6d142b234dd73a823d77a69a582585df3e03a074db1b2ddeac8f395a3c513960c274f0f02ec934c41afa0fa6848cb84bbc3d76c850fdcca6363e8a5091732747b4215ddba4e50270e5ff94267fd9d1496c4141848e43df7e924d7b111f83eda694d29b6e9f538d9086f9ca5eb84d4efe0480e849fc6c85b7af01ce67f7784f5d345751f5f2c9552dae0d9f35dbe6bed5f6af57c86b7bbabd5f2cf93ca3d1b88cff554d1f9b67f2983c0eafab6673d6119)
(pk 9 24 0x6f81d5eca9633c4d2da115f45a74beb537c6f87eb8892d9f9f4f266fa5815d879385a8769fa1d715d10cc73709bc9fcffb304b081e7f39827bcb34de3c08a7ab5d767bbdb9f50254e9b889ae7b3e26722835cf6b21fa5447ab7a9e36e1d632de4653d0d5f448f551394962fd38bd253de996249def61ac9b93d21a74c51e36e6925fdca7db75cd72ba60ecc0ec8a9b87359792b26a9e7ac27ae518f724df3dfaaf43580ecf7a55ea7b0b2a4533e473147874abe4f52b1a097de88d7dbd2d0a4537db77103b1618c8a7d09bf05445de2de92ec7d2183d6651c4a125cf6b2d6db8aeb73e926f2389ceb5b5d94441fa39229bff4a3f889b8a21d6dd4f096e5a14e747bce4bc330dc53fe4efaf8c3a718b72630960dfc5153d5eb5a3dc5e93d386f2e60adbe6234cc6bd86321d23f61abc9c5e36a7a2489730f4e4edfa6e69716ddae893fe8e0243c74b7ca63893f23884996584f274d3cd7cf8e273c1a9ed7a727409a729bc867424f81d860bf2c6d5f46bef28a0384c794efe7259)))))))
(br 116
(br 100
(br 96
(br 68
(pk 6 17 0x1b7b8dcadaaf1306b39afff7e973c7994ac12822a9f94ce8607c24b9d6b7b879e712c6e1077875c69bda16892d04a3c8647d57e9afb40a9581f9fc4268b6133)
(pk 9 30 0x421668e266bd9a3c2f73b0b97c9ac23db9d5eda9f0e87ae3b9d6607c5e9488dc1143748ab5dce1e06e866e8e30e894560589b0a3def5462f0781ea757f59eab971bf60928717997c2b8bb9cd7914b9c2a3385e49c0d7449396e1c5eb5bf4cf472a91294c48af9ce8f159d1431de1dc8b9c1d1f459078eee5664a0fa2caa0f433903763a9f94914251cb97d84c5e433a20cbf39e2ff52ee32508a0ebdc1f51c0eee99d6b79ca394726075ce2ba114f4f382297b1e78dd39c0ecbb992bf4ee9da49d122d83fba192a451a8f0e4ac3be3a781f03b471c9e77eb6a3ed60693479678891597c1d328cbe4c12673d63d1d9ec2b74e2f38725653c3e08a0de73d7c1c874e34f11537e64a2b39824868b7250dd39c25273defc66c748ebf58503a53c377fc1a2b6d5efcea891f4773bb90c72a39d18b37eb58cf7218e9f7c5e7115bf512750d45fbc90ae4e4590343a0584d9486593dc0ec5a268a28a1d115fa3de6f250c94e59f4703779cf7e5f2e70746691d53c3e0763d852e74584d963c5972fbcd39f7251c1bdae7d973a2c0b81f8b24e24fdeae415538150dcab6a5adf17a508669c5e6be0e7037091e78dd13ba0d4b01ea89e11ffdd551ecb5128f53c5924fd2522c4cc35772619f308af2d77))
(br 204
(pk 8 25 0xaa31dbc07ca5665afb1dbd072f58eadf11e958ecf69e6129e6d54f78c5557d4fcf298fd63e7bb4b7156cf5cc0d7a3dbeafb117941d76c277df9d1318a7fa2e75bc696fa78e40b04f5f1fbb0fa867ecf8f7886feedd9eb91636f2b5dee04e12b2e37a06bd0e8ad671e6501e5b896462f615a8fd5f4d3d3335c960ed080b170ac849605738fc255538dbdc46a74c6adb682eab2cddaee767aa29ba72b32be5622c68afd2d0e3809c739c7ab215a2f8c2b365ce590e59e166595f2b34a2caf8155ca57c12e5430f)
(br 192
(pk 8 29 0x3dd8ec52dce898bcea691f8169a8f5643bdd3b269157b36cce31f778cdd0765ee7269a6588b71930781c084d8bc966be3ab2764587bf69f3382a22f391507a9c41889a426ce1d38ce38b4f8480f1fc40fa6ace48cedc9a47e754d495640b0dcaa86da2b2879421b39598b5313774d994079246eca31d5c732d9887453ac092e7ccaab5b327552639b3c971bd6433f286e214e8fce6e212710f98ecb1e715549ef2b2ecb79b03c4d8e360727fbdc9486ce34d73a2b306b3d792c09ca6947958dd458fd6bde719a366953851f8ee8375ace4d379a8a8f04adf8413e2e353968fca692c231d575c684eda434f8ad1e6933)
(pk 9 28 0x5be26548edac73dd8fc41b9177715785e9e0d2b25708bbe3addc4ed7b36dc692538c1fff2bf94ffc55ddc777fd072a3bbbb2845611ddde9b6ce2f7fd5dd1e0b1a54761239ea90c15f102c0dcb612a8e91c8f5b8a4f483aa788b7bb906e4334ba8ecefc05933a90c1b71781dcaab2c0da3a3d5f6157394f454e5ff6e40b28ff77fc565b6b753c1b7470efa57d90c68e423b90acfb874293abd2397ebd10dee1b84f22869cb83a39219b7238170e9674728a09f493ed2fd219ccdb1c96c456451b7ee3bc2aa1498ce5f27dd5a79b936f280fac9dc53e4536bd8f1ec8e652dc595926fb84adc9edd328e3f56f162d9d86ecc9221ffabeaa3947e3e4e7b8734f0759c9ced0a8e79d6b57cfd5291bee36eb22c81643158dba79175dc6da5dac8dcdb691b7c4cb84e6ef3273301df7d08db64ecaa78455ada11f52c0b06e2ca39c7b95b88a48b1392eac8a7b993c59d121c792cf58ca3b38f72f2eedd))))
(br 133
(br 105
(pk 7 18 0xe6a7037a39943e9a8f6a856b3ce86b027283dc4b5352d5b04a5d4ea39c84be507b06e2add99d859288ac1b930f3c4ae70e5b636e9c519ce3487c0fd99d899ce2c04f7fa407e533b8c591dc518f5bd5bc28974b33)
(br 97
(pk 6 18 0xe325ce6674b733f4b87e6d542cd6425f8f192fad61b0909760db78b04cb31799c45ad72dc41f1c824ce36858149263b0731dbedac3)
(br 165
(pk 7 17 0x78593f3aabd8e0b2dff18cbc5cb6503f2733b1ab22ba8b0ba0383294f9a5dce65aaa3fafbce2e944b47e36b595f171f44245b1aaa5c0dc5b991297049476e1c697e2511fade3666d09594592f85dd)
(pk 9 31 0x967bca7534bf4ceaca9e0701f1d86b322d59618858e1a0775abe4e86ae74d3aa17286a9552d681ec3d2cd359a75ffb44daa6cc71bf566ab8f1889366d074bee86c355903e146fb2b0a9a36a798e35e965c0547d092702b9efc9a619bb54a2926de529b1d4f03d8ece4b5af48675bd3774d85971619bf15a9e53cb8a65aa7714b57c56972aed22c8b4b9efce27fa6b066d83a13a7486cb9bb940f2cb68388bca6591c0df1ccb97398a36607b38d9bba153c684b8c6343db4df8da2d593a2c3c2911a4e6966725c73363486ea2b4225d270de14ddf4a48dbe380a24dd2c94493a16a70b2974965d866e9b59887c6c28149d33494dc6ff99d8eb78da24e6512dda11472e93941ed4ea3ad7bacbfa43e3730caa2b36d256fca9644812cebe75059ca3469bd9941710b8a2c4e69a498cddaa360e9d091c75583af2692e2da8a63448899caff1bad4ecb8cf0d63df9b669b4208334f1e584eb3ad832b5f74f6ad9bb5f33ad6d096e7458c1e51038afee964afe5cadf12bd4a55f150a498bcb73a2acb2e3635d8aa11c1bfe2b3ae55ce921705eeb36d8516de69a639962d2eaf916a6e314f959c35c43e16f25c88c7393b8a2ced0e571049dbd31e33))))
(br 109
(pk 7 18 0x59a49d81c2797941f2980aef7261d095a60b3c44e03a6adc6e874ace260cb3668f0f1c43d9c67364d696157856e581e972b7794539d47d701e56a7944ecb748e3dc3cae8279a924bb094c1f7a1b33)
(br 97
(pk 8 32 0x3756e3aabad241d7645e109d8316cb360e5f1835a4e39ada4d27eb7ae38a5ccc369faf8ef0c4b21676c18fdb7b9c565cf8ec18eecbf18376e7754f4797dac9af6f0dfb07ba5912fa3a1d277f7e6eb068f5bc17978524a31616f18cca2cb8e90cf756a37f84767e4f817a4e40f946d6198916bb83724e02cbb74c7c6128912c03ae16468fca6b7a50ee826be0ee634b8b613a2aa78ad66c7364c48a9286b4b37eaa7159bf56fc2afa9f166938d87066f98bfdc4b22cb2cba5092e20c665322d9721b43248ba7b063fd775bf6fd5534cb45c8dab2dac304b995f173abedb93491c90d1e7502c2734b06942fdd71d9b616d550709728f1b0acc862d86bad836e5a109c0ef4b755967)
(pk 8 30 0xb77bd6ca65cb92eaf8722e65c31d6e1f54355f24e7b2c0f1857ac703c69bf57e59588b1c9952f7d2acb75cd069da3c56a52b521493a6b89cca6a2bac3e03a5aaad12dde122d34ed5e26b59ebefdfe1382bb2f4a464a07b6c13b17a95c79cb91fec6ca174dfb6adead81c44b41e1735d2d5bc564ebe3fd1672459c5e74b8e2ffb3069c62d8306ea78aca2fecc6cb8734e45a5e49240eadade3932ec62b0daa0e6948b97ed5417a4e84afc7916e220f0fb87778b4d3308f75bd24eb326a5c577d0b251732d619f)))))
(br 109
(br 100
(br 82
(pk 9 29 0x56c6cf7f394b4c47487f8e92c933169c15e5da7f224977a46ea632c6eda6985b53abe8dc97506f44dcbe40bbd659612dc4af29643ce52b3a2697163a8ebe969db32a9934d99c21263fc1c2c8487826166bc3e977435aa4db3d07bb3a3c48cb574cd267190a5fa04bd791b72cb5a981fb46c64f3637024f671a7b1d738ffaf54d18c70f0394fcaa0d535463878984cb2b5a9e20c1f33bca5f7851e25e9bf5063dbbc597933044f58cbf5b46fdb7c4196708d0c0fd98da6e3d86bca5df098e12ff5934b099d233615ce079fbd249c262757cef5c9a07c12594bb9d5d65ac70d8398ed26586b0d356bc7ef2a9ccb8e26c2ad6eb25f5c65e2d7a7812a77f1e6bd8ee20713506ec4b26f3de135533cf29d471de37629a6a929a594f4795558e7f3382463854ae4e9332decd207a8aec2cb087c6779366589308ce4dd4adbc9124fbc26b4361654e9d4d75a8cd2eff39f59)
(br 94
(pk 7 19 0x48efa4b21d47b5c5cf4a8f1251fac3251ebe01ac2b554d2b906e8f44d3d24c31b8f484d4abb88953d1422b928375ac91d0b7368e28e5953d52ae4f20ba5cacfda9d52a664a19aab0b281daeaf9ddeca7f4942ce14ca0cbd7933abd84acb083d881dae8f29f8959a794551ef6db)
(pk 9 30 0x2e7158f466f247b29e86467451669c2b54f7867335781c2bca7a212451953dae2cc487a56f4825de1edad4bf62cbc8e2f29de83d4fe94e753c6dfa2cb4271cee9283a1c5e29fd2a78b2a9dc8250b615ae2e03de8a97a0ed14594e75ed857788a0cc7a96f2a611419d3842e5f2af2b4e77256d81ffb165deae457f9478ee331b0389a9ec777aa73ca99a791986486cf7ec12ef548b21f224a7a6d4f432cf07bf64bdcbbc6dfac2bcd190b5385696cf6b8cc6c2e2ca6a45f4d7ca956c4c66d729de9b6a7a2459e23bd2c3c0eb6c9a74b158eb3678b4981bed172a907d4501f474e6903ddabcafbd611e9994fd7268cd5b1357ad4b23d199b07eceb534b5d4ecf89a38a96132f8561d33cdfd3d0b7948bb94dc74986d58529d5c8dbe4a9aafbf87e878644c0ed7054a2dce0bc3719825c9535de0d0fb094f610c94651e023190fb6ed663a9fc959f4663aaa49d8ac5b4fb4b651929276d53ae705e3dbf53707b3f88b2650db3f494d2142dad33d7db4a6af550b7fa7ad777b085933a388f0dc1f35e9e2ca6fd60b2afd1d46c2d74dc5c5a62a7b3c121707b5d4f5dca347bf4cb9e7aaf03e9ec2d7024ccca59dc8518783acf53e8e2cb0adca3ccfc73697)))
(br 106
(br 141
(pk 5 14 0x3d530bf0afa4d5b1eed7babe3261f2138f3d35edb8d8b955)
(br 140
(pk 8 26 0x3c0e6df1758a7fb33ee9e8f69c232207845ed14076f8df31ad89bb2f1f22d538b92683e143af755b46f3716dde0ae5b9d157c1f79115acdf995bf521bf13298ad4198fa7dc9ac207cdb7af77fde7f40931ced8a37075228b7b5809dc8b9bea719535863f2307a9d8a5bab7e903dcec42e0f6d56d57894cd24eb39272ad140f5b81fb5825fadc88a00b0fae753ad55e3f6d07ab653348b66715fa5d4230459145b4f8bc755d20bc5523a3257a5b9149487ebbee8469d2b6eaaf038a437db63d63ee5f17a19682785efde97)
(pk 9 35 0xc6477a966309776fdb0aa95aa8edd33cdc2716d7b46eef7a55b55130ff3d346cdb93add6d07cc1a9d6a0f84bdc9d3677e92984d8ab604839377ed5b1b6142733fd2f76d822db4b04952e1b42436d2efdcdd52f709f8ab6531bf5189b6c288bdc977a7a9dabbb0c76d0b7b824174bf929cdf6dc44f297313d7b8a6c71f94cf797e8f6f71b56cb44c2b7b5e779df374b09f063f56ceca2eb615fb37d86a28dbeecd8dd93bdc673b2d7b81ddfe92be5d32d514ed5ba777bdcdbb7c45e2f32d772376d80e33ab2639456adb0d4f01e4786b194a603cb0ea8eaee3bb19b4c613b48f7f49b1966e971355b0d3a23dbf4eccfbaa71b77f921ac0ef4ba6aca59d4b5473d717b930db18d2e1d3abd291ddea390e474db899d49746eca2e486073104bdd472d6dd71109b67dfa8f5f1304bcbf646e49d891ba5c27df370acc30efa47a6dd8309dfec56ba4b9d214dbad298da371b686b38edde91b3ae551c86ef632d994c6264dfcc7878a9074c8a8b542eb5776dc5d34dfb3b7a5eeec55b7bb0aef53e1)))
(br 102
(pk 8 25 0x790dc59599d892a2656d8b69bb18c334c970f67a1af628fec228596f83e639e87e7eb83e268783b928f6491e860bdb607da89a0f86e971b6925628fec0eb7c228b25d3af611a26118900b875ff039ae7a079b8a7348a3708a1e7fd3703d380e1f5ec0c967f6260ac3d8ed728a5c0fc49371385937331159b92e1170ee91e2e4972d5450b2182f03cb23ddf75266e113625c983e6ec4857269d1a912e10dbbae074782f3b7fd7b2226a93720754a8b6a8591e1f1bf13b70f178441d1e4b87a25b76149f7)
(br 96
(br 140
(pk 8 28 0x4d3746fc1c861a2e5e961b97c09f129bc886f63dd256ed4827baf2e4a1b6b19789641a7a0bb87c01d5e92229d7085c1794c5c8b2d707ad54fd66d937720f76e33e3ea5ade4668f2b27d96bf4b88acdb03fba54fa8a4bedc5661a9a3bbc87c177a2e5255ed76d4dc44df15d4b0c5916ca629ee56e309eee816536d1641e5b8acdb7afe8a61722b57720c1bab669338bdf58f57d80f94ec0de3c3e5f612515b4c54eddea070555ddfab735d32f8d257b9375853a2306e59a1599db78e18be3d248fb585c29218cd85a3a07cae5dc02e096df8853d613ad8cde5b7745c88af63f4cf843fde09fbbb08aee5b2372b29af7ba9206edbf7)
(pk 9 33 0xb24ccec315b683498241b41a9c7eff9bf6d3b55e2a28127b6dcdd36553a89b19e91663c57e6e1b8638f26e6c56dbacc2f1e93f1b61b387b1fa98275f4d9649f738820c1d440eb7eff81f3d80ea6b5bdd34a92db72634b05e2bf523cffad91b8035a88fdee8482b9b6f7f3947b8bbd23c4d4750bba739e9d99f575ddec26105d165e5aeff25f1722b1305669bff142ca9cdb28d0bb984ede53fabe61761640e1213aa8f309455f3b53b74d34d03b2a981b8ec7fd3964feafa7399d8e5bb0c6e3b55478b25a5349611332ee87c0ba3c3e92c28ddfadd15bd1ae6b932ebd2fd7b85c2522b6d1f8245cbd5341fef6203a3a33746fba63ee56b53ca21a65af7b3c9b0d94f58c97765f216e354f6dbd265092891dc75d9a46e56f8b5ca77a26a7aa95bdc04952d8ca7bacb2dbb881dba48ea9e1d1bb8f3746e9a38b73372b32b0dd7e475935e91b3abf5b4cfeee1d03fb8920ebf58c862c8e8f9619969e4475a3a079770377ba6edb2d878926cb71068dc26fe6f8ff9e13aa531edfa7ef0d5b4d6d33))
(br 98
(pk 8 32 0x3383bca5abc0aea3827d2761a3fdd6e45ca3cf58929913e55e04e846c5351e8a51d4557779f7110c184a3c6d5b05e53f486409f292df3d2f76e8645b5ac89f20ae92afa6f0b00fbaf51142ced474bdb8db9e679bf0b51d3a22572196710b0951c3f94660575f1ecec378abc0ec18cd1eef17260d9da12dca7ae19ab2a38a71223841d84e129b68cdaed2268c945f50243e572d70572be5622f47a16ef40bd9c773486a16048746415ee825def48e9628b2accdd5dc33a9d54b1ef928a8f6a36e197a3d33a739475c07432acab66fde5a12b7ed977427de09bd64e92717adcb53f6e9a65abd60f08f7dc1d38594887a13344e71ec27c2ee85bbcdf88b7583577564ddb308e5164a21af2fdb421f03e5cabe76c4295c2b96b452d66b42f7191887c455f1b3b678b97f)
(pk 8 26 0x96a2d99d40e8f5771dcc62b09de42ce8524cf955e7a49d72981d79057ae67f7759a4a8321aeb20734384cad3622dc2bb59db812684db6dd8fa8a3bb37d346fbc673307b2d86fd4a55f2d9be1d47b8aa9b61fe1d4d53d1e7f53294c8e1e2f53b5cdf36f4236c34df1e90b8824252d96a3fc9e93f6a65740b8755f14eaa9ee3de0a2f17a9e2774c5b51f6e1e09958574ee27ac21b6df5d315b4ca7977389a73eca7a0ca0c440eaf34a49fcf5866812c3de36c56a637ef3fb19))))))
(br 106
(br 140
(pk 6 23 0xe37133a2dcc5b2dd74d6f267fcda162b7ef783e696d6579618b6bca7137a38dfe5bf2989e911899cf203e46753b5bd167a4dd72693cd6cca453a6ff8a9da3a3dba61883fe8de1)
(br 135
(pk 7 28 0xdd62ad516b7bfeaca3cb4998363b8356586fd48e697fbfe942859bf56c34a68f7789cd30649ddeec32fde4dcc49264f15f399347b0d6adace25ade079a1aad9d99ce68f22619b24d3c5165ab61182f6724e2204cd3067b277f4093624937a5cf8c7622fdf242d1e0498a8e93a3739e5)
(br 133
(pk 6 22 0xfd83765d0b24e4c85f78f6fd1b53d340e57b4a4b0cce7103b1dfa9a3b975f09c795fa70d89f91ded11)
(br 134
(pk 9 32 0x493db49ac52cc196f62a99622675bc176eb165c6245e9dbd9c76a9c230f8467e7104bbf27563896f648c1bcb1c317bf275192825356f7df9451749690c7ca998ec326f98f0170a8e91ca169d6dd9761b128a17f35bc2793102f3122ada9ce69390b298ec8d7c6161597967357c8fc71f4984f7961ad7bcfd63b6a6899b19d2c8b0dd5f39f18129a7fbbe4722ced5f37e36c30b99c4ca6adb688c44ff7789c7f84df0b0d4fe4df918694d5b3d1ff7d9b71eb133c79ccf24788ca62e03a6db2dd1e75c2679b9a5284f5976248f0b3088ce7f7e610f91e2371b7985d81a4673115a9f4237965c277fcdfe1986fba2811a9c1f0948fcea9d0d47c5b2eb5aa4adedd7da1667c249e37127790916f2223af84422466cc207e161193c97151f4dbdbd1ad527353d5f27944587c456a9a214eb6ade24ec4d34b6ea4709de4ff77ad)
(pk 8 36 0x216171244a69befc726ec581d7385c1f48e63b181b25e8f70d5f3cb067a8f7edd8ecf52709d52c46fd43b398d84e968dfd5e6faaf13c3ba297b30e5d749a60908ab5aa42757d16e31a7fb39835db69ef1439c8cce2b08f0cf55b8b7639d82ee60d5b0e5fbc27a11f945b1cadf1cd035b49bad7e53bc40b37e533d30e398e566761dd301d6f796187cb7b8f474f53cb142ce67a2520d339b08d3cdbc7e530a5aa5975ce73261db0e3d681253992e2c63e2dd22f0b06f509c97c44d285bf586da9a0779ef)))))
(br 100
(br 146
(pk 7 22 0x8dc3cdd074b33c9f628b979b8492757c0796d2f741f28aa61d307ede04c495f364c0f69024e2ed5f1b26cbcb9ecbbbc2efd44ad41507c26a667bbc3da133cdb68f630ad0e557e6a9ce8f91baec099a025dd3e44d7b4b4f83eca49c5ebc094931f9d9a52db534a6c2eeba6fd3a2af53f5ca0dde324791)
(br 154
(pk 6 12 0x12c8c7b6eeba683d9eaf19f8c961771da96a7ac4225a8b9af27285bde1b763388c99884cc4ee59c79f5f)
(br 98
(pk 8 29 0x3cacd3bc7841267269f63d9c7cf7817a2bce3cf1dbc17530adae7e4b7502fe7f4ef3628a4d341237251b9df5f16f26f4129076d2cebcc4dd1e7afa4bc824d35ac6c579409c9b5d272682fd15de9d3142c88f5d8133a2c74e8459bb2841b12717a9d0b3cb1ce3e2a3b69dad7efca2b899d6f9384b47b7387a36fbfa29123c46be273a8a44ac8dcedbf2be57fcf7d64a3b5cf427739af255e1f05d8e4b4fa2c1bba890eef7e56f03e6c981f5324b4b69bbae7e83e784c6fc6fc3e2e5b9686372b964ed7339a6221a57fbc56b519)
(br 90
(pk 9 32 0x6817a9c35851caf669c3e55b1fafac7049c69af48373ab14d21e2e06906c7cad08fd31c21f2b2ecb4e379b9cdc911c49e7875e1e3b40f3f78c913e2671fecd23f173129b69d83d9e13b9cb4e3221bff2d08859777b3ca734a2bf796582e1b13cf070998ea383e77dea704a70eb8d7fd61af3c9898c7e07491c4e4b7d172873ae115d634246fa5a0554526360d5bdc6690d65646f0b8f74717f96ee4a2de37685cbeffb0ab2bef1d5e7938d64a68f318884e074e969bb8e114b7bbfd1c66958247ec3cc71396d0825bb9edb16f1bf3915bf6d0845615b69f6130f947ef190ca2de36dc7b929cbfb964e638d04837426276112d1ecd33104b08d899dadec476b205f5c3e3276226d79206b8f9578fd7d9698c4477ae319d49fd16e69b8b08344586de39319ff8f190995bd)
(pk 9 28 0x67934b7e5d757898e4157ec27126700e393f68b1e967459e0f6dbd0a8e446d85ca6b5945b7a6bf65ab157e10ad4708d7fbca3869c60d9a57f93d6533dd8efac17b50933db6135a09e787c26cfd738c0e3dafb0d34d1236a28acd70f564f4f7e71b3cca1e6da5dcce5a1ceba189d2e707f1f11ec276f7e9a426ec17072d446ac94c7b7ea6cb38fcb6f78a2d64a734d6c4c7e9dacbd27774b3a9e81dfbc56f042e8a37591369897ededb1a76a3aeb3347a261f639e5bf29ce39759eb8419a60fb181f1a136bf7843175bd344c6d8dc2e1dd12732b0d3986257d90d34a7d77784c31f58694fbd6f5d31ec13eb074483efd26ed3109bb1b10d346eb207b6cc7778ad5b690124ebc9a36d7ca7a38d95b46e6eac8f671a19bfc3ba0ba8a7ab5a3747b97c56dcb42cbe1445)))))
(br 73
(pk 6 22 0x110320de6e171b42d45268dc4587bcf6a41f3d33e67f93bf4251728443c7235c8b6cc54f)
(pk 9 30 0xecba106e0bccbe4ed472dcd0b0a3770d8353d8e1e67131976dc4a48db1753b8e78ec79ee76d57a2586873848a78f79e1b6456b1704a1ce9427aa732f9cd0b08d1ebe30b9f3e67815a2b2a253e396dfd216f85c23b30a1771639153d597a43e62614647913cf458f72ad53e19a946e22c5c34cead90abe9a5c45960e705e9f42d4567bd2cbaf6b79ccc54f8f19cf47242c1e394fcb377d23765b43971f7ec36842ef28b6df75886ee5c3f3ccf8f5acdd73043c3c4f38ace67a5bb6eb5a3da16da3703c24c34b117d451d5216bb3cbae76dc2fba5afd254c2c8de9e9f64be4c266ce67dfa4937fd3aad9cdfa8f37e5adbc411965455657da3cb407da6efea75c7832be6db90f0e65919349badad73bc735f0c071b77a47f5f495151eac931b07db59c5ab3e12bedd0dc073d8cba9e4ccbcdd841bcf8b3afb5d841f3baee2de32c2f492e7cce0dd470bad54f6ee841f7ec3738ddeadd57f2e1706eaee39e8496afa7179a148a326eda82a3d8c1e7b0b0cf4854242e726697eb0d85c7974b03abef50c837110545d07de90bb1e6e9f8b06e87e5e6edc8ba0ab420fb6b5c326ee146e54b728b1ec736a0dcd08b9a16757761f9ef)))))))))))
(br 102
(br 146
(br 155
(br 174
(pk 8 24 0x5bc6a6f97d4f8d55b76c536f9e019aa93c92e44d5085be4a6f8452fa9f3aa692e39b4b6e25fdc5c0c3500edea34be0186fdbb5cf39d43a1e7cfda39d7c694f9dd2875030cab69f54b5ca31daa6de85abe03022ddac0fcc8f28b07d7d6ca8ada3788b99a65479950528a3ff30cf19be8049a940235073ddfcc07994a8ea3f51a658af713dae775f1337dda4a8d68a05673c9e5345de6cf4ae1823345d16b7df4d35148bcb7c6b34ad55b618d81bf3c4f564d3034eed0ae40c14be8be37e1adf2fb2a3bf3019a0d2a17d5b3fe64fcf325ea499afc1)
(br 180
(pk 9 29 0x2e0b93cbeca97b26f351bdce89e732799a4830466af3dd4aa7c6f13db2057b9a4cea741256d64b9d117041f9a8d12af82b8e59725d450f7fb33211dbc4ae4e2e937f89bd7846b792fad6da22695f472027bf57c4d0422973dc6668ff255354525c5ced5f6189ef71a8ff25d45411117c19f33ce6685dcaf2567c3d8196088d56fd70146aedee82991df9917524dd52f774a19525d7cf357c995e35417bbcd325611c3d0823a10df2a994fb0d461931c2c3b27e0ccb7cc1ac4f1bd3e0d3424f6e9a888ff374cf3703f3e8589e399153a581d06be0bebe8db27c328da176517cc05a5c339e250952dd06aa45d0be3dd7e6e825ac93cfb2e05f860d27a172a3906bb1d1191346c46279e67b1a7c762f864d49bee45b7c36a73bf32be3930de7ee19998dc13ce6237d295ede533b5d337480b1925f7ec27fdf88511befcaa11371769064ed5227cf5799fdf05f3a3b45ac65be1199ed38613d9e4c8261b9ca94e4b83d3e2ead4df33c892bb20a0976e86cd29ade2e26a7f703)
(pk 8 28 0x319304fb7ca8b7957b8f7e4d7d514e62d87fbddb2032d531bb0d5e19116fde61ecd47f83cdd9552a4b0d6b4f8d5e69a19ad9d87326060f75ba0c3d8883d6ad7299dbcd2e458ff633b63a198237f3224e3fe08d41f4d67abcec06d225d04b7d28d5e696991e6ddb5c3593ae88ec440c05ade96f3f70700a8934d789e237ba35a374d52a7ca288d3eec9701d2d3f9e6b856a56ce7878b7028f7e4b8c81fe63b9909e9f5abdc5b02a540c21d6c06cf1ec7e1982347619548e45627a8d34459ea5018d43b036fcd8511379a65ef24f727deeff28d7cf33510a6c53c367)))
(br 153
(pk 8 23 0x33c45f91cc9eafbb16d4a82951db384f1f44292bea540c36f23933a8cff09c46be9320adea97ebd56a435d344adc1a19e4d6a434a8184510ae9afb7badf7b3dd6ea51b533c86cd2976850441bbef34aa2d0b1a9feafa5adf3468d4e68292fdadefd16c4649c0485109e56f53133b087cc1ac6670f0b72651bb3770dd7bcd2a2de64e8b7e1df7ea9c84df00c155fe573ade92af80a59d8d9fe5bbcd4a99da16f752607775266c2796a65e6afb39d7fa95416d8f)
(br 161
(pk 8 27 0xc88bcf3fb644417bcc6c4f330d9fb37761ef3a699a47ea910f7e586a99528d931fc7f0c96bdd3df9441b99332b786f30cc4c084299cb4ab7e99c5cf799fc996f3f8e484b79586a271fd68837e9d10fe4c26351f6967e6fc13990175d37264df8fce51f67bf1e64c2f0cd2cdfce8fe1ff5c9d6c997f87395e36d349ec76d724e994d4a86c6cf84c4f0ca5c27818b793673dc01279b1fe64448b1aec8dd30d6c9c686e73fdec6e93d9e2e13378cf02ff2dfdf00a14220a109a17bad44f351fe1ac0a378ac4f5cd7c30fe744366a7bf1900b9e4b9441f2d7b9fcef8ca2a5cf80a33c3a43266e75185cd3549ec8bdbbf4278424ee9916e88350a71cfb0e54d74f92e278646e68329913d3fb4745c613cdb5d3a0cbb267dc0aa9f301f9)
(br 166
(pk 7 29 0x1dbb37e377b7b83dc67f24e139939bf29b6eb74fbbea937723f14c6bea49303fcd3205d242fb7446af84efd9bbbccec9af66919ab6efbf46e0a58764c6d2384e6ee9627b1427f1bbefd4f96f4a2205b8f31a584e924c9637bb57d3eefb42f22788815ea0491f691f2a1ffee052dc66f34a8d4198f6dd7)
(br 169
(pk 8 32 0x686192e1e7b77c350483c6193fe79071d7933ede0b878acb5fb05fc87fdbdc6fda143fb9cd905493f9302fdf63ec5d6ba06a5de5aeb1417ade6c9bba87f3a1b690320913ca0cf806a413d2e1a7f77c8bd169d57d3e3ff188a09a4cc0ffd07d274681bf4d28f52adea60167a975ccf415f4d34e99e6c05ae45e8b56c0312e6dfb7e88d29a4325f446d75ae53f2a0c6a421ec4fccaf9fde654ada0ed4b)
(br 111
(pk 7 27 0x14e4b9d8acc68fcf3b47a9c2fab614267e4e7e428ba99f25b82a23d2eea13ccd7d16b4b97dddd73cb98f2854cca8ec062b174b71980a97479d532377b16f2499b27313d7d1ec560a80c9396e92a3e36d2be37eed6f2dc7b51457f425b99e7b36484db82eb9ba4f1dcfb0db4133d8edbf4f86bbe1ef50de3dabe278e90a442745b41f77e8dfb2cd76911)
(br 171
(pk 7 30 0xcf099dc42e3795141e4fc9aa4373c93bdd594fafa06ad968cf26ddc09fc61fbdbd5e671cc8ede552cf13c2737779c117d2474682aa284e0bc5663269f4cbddeafd799ec44d319377439d4557d7b092325171999db1a96fbe82f1ecdf1d2fd115494ae751a9bb8f622f5cf2d56c27163c934957d6f56ddbcc9383d05597f3a2da69)
(br 145
(pk 8 30 0x17d1c77d51432bd8beebaec5bcf6f2733fa3c45bb9909f24a38c9f9317d273e0b9be9cc8571af6fd86ad5ae9a4e8f5aa428ab7884460faa5b73fc99fd1249cfcd2bebaf3c8ffd6b8dd031190d2768f2ed3f5b3f6df428fc275657b22f47d8efc9bb9d15bdaee307885247b13d52433186ab6b44ced47af6af8067e1a7f56d529f3189ed73316afa99042067eadade7f02a7c8554a4abe1913dafdf295c2e92441171d6d6f1dc343f0ac274fa65c6efab21b5b5bc5c3dad33ef676136ee1377d3f5f2dce89ae664319f5bdafda527d32927f110185dc657edf2a375ea334abdc865b9d1a53b116d03eb6efaa40ad77ea4bccb098ff76a9f3)
(pk 8 39 0x9f4aec97ee67f18f652cfb6498977f5a947e5faa912e3252f7c259eda11586afa1cfb9377d1e0770c8685c0a7e0aa5b422e935a99fdf5f545354fbf43c1ec358e98cb56afd86552d95bc4f3f9333110235d7d73e794c6f26515fe133347afa8738afeed4af63f71eb89e17117e9fe5401e85449a6639c15c0b453ff21428596e0beed4a2eafa7f3a9b732f8152e8aa48b7bce78eea75295ce055f4ed25fe67d4bac0f1fa4b986f0b83fdc8f71bc83c2a3f897c66d499b700a4c4fdd09ec82e6f19fec93888c9fccaa7c0c6e8ca374789e891ed0e777c279efd111bc66e354f9832f3323b696d)))))))))
(br 134
(br 159
(pk 9 26 0xfd39b6c442ffed1bb0a4835f4d8b05cff86a3dd93c27c48ac14b4c76270681a934610afb2796bb3cb4cbef5090c5604f5519e6be459d3a3a5bc8dc08de554b64fe6396853f5c585ff4444f3aa750b4b3d72ca8ed4692f537dd6d9375ea921aeb37c1d2251218ad12257c84e691fa48d9fe85a24d375908e9549fc218337274925cf46c2d9796d4b61816518d3fabeecdf352942edd7ba4bfe278ef508522b652613cfe26ca2e80927116c2da4585e873b2bba305ebe95218ae646f81f42c0b619b6a38ac46e1b810296a3d8eca84cf2561a4f06a5a09bea9ca07ff40d27bb1062cb44d4713cec939e7218ac4513b24aa881f35117ebef3e1131d062d1ba6bad12419f7924ed921814fe1e0d0842f46dd7b84e8904942785ec2262ead5867f75a548ddd62dc30ba26090648766e43c9e92c2957df9fdd4a342deedd0dca9f0dba344b2ea3a7db6eb502a903)
(pk 9 28 0x994a269237b909f16f5c722d1e2789a8f2a0a6b70463879b918bfe745bd5b731cac21bda4c1b784dd40345f7c31e95165a6db6ab6eb47c111076243da2f74760f7ea680e5a1601bf9042e8b44f938fcca3351dbccc814a34d00c98107747e517862b602dd37e76f3c73f80ea4f302feb3fa6a16534b12e54278d1b79b50badea0561842893b0bc1f253a8e997980d0b3a94c364faa1ebe62f474a36a14793026350b95a90fd1be40a92031a49fdf1eaa521c5a0d6f09c69652dbca6a288badea13a3790fd540a754fa5a2a92f576f338c090c27df1d9a8692b52afbf5b73c27da5ea2605e7a165bd862485bb22e58eb9a36a10a5df1581623e436c9e9695024f828ed466799ea3f32a3b9634a3d6f4bd422e36f4b0433fcfaa3d04eea43a4362e9a95139925423e4e66d89ef751a953235e608f23dcc9f46d426c75a50aeded1d2565bbe1ac32567cbe86c15481e5))
(br 158
(br 174
(pk 8 25 0x41caaada519f39886541e7a9aa6451cae6579f603d94ac93d2907dc362962c47d5d8ed95fcc4d514ab64cae56fe3f89782061cfe9052a7fcf12e410e80bf6368b7e884021e5b03702c6c046677066fe4b9b6149eb0ab621295d95f0796bcc6a3316d37d59eaa4ae51be7a1f56a6411d611e8fa662a847f169aadafaaaca04745a7d7637395fcc3d68eedc668bc8b3b09452372739e52bfa986545b5f83466c8c80b2546c1d2b7ec765b461928c3c15e53d0058f77dd1be767c13f20c586f0f9)
(br 139
(pk 7 24 0x2b4114a4830ba5abe457da6d29bbb20592e412b3acb6546fd0de86445a99b3347a566f879fc8b159a897254afc8a6f205670ad94a67f22f791bdbafdbfe434583c41a68e5ee76f55113ec56f7f3df194562134b68834e969fdb2390cbafca2c1e76a5578d73c822bf3)
(br 181
(pk 7 27 0x6d2b6ec419975bf444ffd280c05bf791aa95325307c5b48ef51bd5f45807ef464586aee49eb3e31e8f2b9eba12375100cade60ae08fd5f2af4f39e3befaa84d33a5b3d5f7fbdc032b4ca4b7e0c9b0298cbeffd3e7fe2d5b7ec05df33)
(pk 9 27 0x35f519d7d9843211fcfeaaf19acd2a9aef83267cf28cd82ecff225e52b2b63dfa3701878141375e472d9159a18bf73dd447a9af99fc8bb8196fc7b07d18560a3ff9f2401c98251df641106b79eef80dfaaf61398cca68592ed0d299e0b0159cc2367a410f09c2b67e57e99e33ea0f74699497f03fcc9a1a73cf67a7f19abccf0377d32f33be3312198aab33da484e2137efdf53f944f5af3d616ef80c23890c9943c19f32083c32c20a079c92a4b9f0c81764afcf63432086e9539d6b4fb239d24a8bbb42393fb657d9455e0592ef2670e995cae6783dea146f542e2c89a4fe08f7e7333a587b2e7abc22eca3c2d0d287b4a6645ec8320f7f3dd46339933d3233beca5ef8c3ea0f4d0c9fd4c19f30fe42c8d1864ec33af28e2eeefad6d0944c6bede64b81667cae6570e7744b9ec459e0a0668d9e6725fc8827a970159dfb29bcbbe4192af0ced4834aa3030cd8ef55f456cf0781f34f3df32b1819d))))
(br 166
(br 186
(br 140
(pk 7 28 0x3acc83f0e84775f2bad6115d6678187f0f5ac5532f501d90de4f26edb3e77aa2a975f4ca757fbf71e32bfc7f3752a381ffa7ed19b9ef897af6e881acb5e682dd16c2d126eeb81bfa89e7f35de71e7ea186c0446f34fd4e3845ba0a01782aa595c06a0d93a6fb26d8dea36ef9)
(pk 9 27 0x9fbdbae54620c0ecf41079e6fa3fd92be7ef845007b9078a4aa56957841d99bf2a857d27cd71c050213a9f37efd9456ec7aa099dcfb817be02b738ec66388acf32be751a2affbcb8d9ebdd786acf55bec8e86a7e197e767b19552ddd7caf1aef7efa8337ebe9eb18c606ce2f08a851fd5f74c3e7c9f1cfa0b702bc83d9e0352b1a8a180e98ff3a6e269f13c430d71d449f77d3e7caec676ba63f8f27ca2afba8afbcf7ceac708af5219ea3d8bc6333c91cecc60753f1f943f3b8a38ff39e6e980a8f65713d8e0647b1cc5ecf8bb93e0302b3c6a67e513dd452c8eb1d3e27acd74cc72c333d1303bc8b7caeb7b3ebf508aa31c7b1dbaafbfc820e4afa91eec330331d557ab298bcea3f01899d9b07e267536fe1bfafe78fe2257c3ea2bf6dd44b5d4fa895f16affcaefd8e9b6414dd77c068237b64fe43657f21b05cc6fdc17902f9d485bdf5780e763f2d5edae6eec5aacf29bd4aff18ccf2339f27c14d72bfce570f5891aabedc8171d3e0713d6f79013a9db3d8af7365563b8c3c7ab5d370721aaa0a7dc60337702b2bb0cbfd))
(br 170
(pk 8 25 0x6296ea321b16b6be9bbaf6afa54329971b754603411981d41078d436eb513ee5d2329f6bb2bb4202b5f74af02a89b7cf2665022d43ff8678405410125cb73fd320f614b54bf463d72d55070a46b9357b1485085952553e0b94275585460332b0c1275fc4f0780aaf1912fee5ac0e279b625fdd5b6502b8290ad7dc947e633caf4beb864d4dd028b7192d03aa5d669a8f2b90512072d3fccf927d9e0310e831ff3ab3012d4b3b7e86466adbffb43f3b01b2b0aaaa4cae1f5bcafa9ae9b8caf333fe338e7fc139f2bf2bf5c9fc441e0703dd80c07fd1c676c21d1936f9e5143706523a331180bf68c955131ea42975)
(br 106
(pk 8 24 0x1260a8b6e75678d8d5bf071996b8c05b46301f738e01b694aa0d84c5e0eb68dfb3d17777e3faa3eb140b37e3f6d7983d050c1c9b764127e50cdc6eb9750060bcae3b07de355416328ae9a971e3c6e78ebccf411aa498d5ee36d19b1ce341118fc85e38d59e6783c7969c940821c789f94ec936b65711b1f73ff1698fff190fa2aafac71e4cd7d239d4a0c3c27798d50b0c98bc7fee01aa8cfca95114c80d7d0121c786de58584e192d1f9ef5fe4beaabcd2a138fdc6c73cb1c660709e9ef94cb8e5070574c77b779a94aa1e4119ed14b973caff91960abe27ca99e820e32d585c784d544f09deebea655b3d6119b1c0e5a6a31c91e408c99e035e0999f94de22af19bae41493c3213ba8b4afc783f2bfce067c9b9c7fd)
(br 98
(pk 9 33 0x4788c6de4ca9f02a4ec8b92be1ffaec5118da4e50f93e1793f450def3ba02b4e547907f29e4de5a0247f1997d4ed9952896ed74bbf55b494b15ff20e6e8b747b8d0baf8db6525bf374e4cad90103366bdd79e479bf557ec0e36a3a256add0dfcaa583edd37e131cdfbcbb258067cccf2e307dfa92c7551b56d0b4b328d9c9d8cc88bef967bad7383e757ea5a48deb30a433f285cf55fe46c2959cab1fd401d03858b96ddb96b8d9d52d249bf9e4d98ff328a01f3dd6b5bed3e3741f132e48f0727f64abb9956ba25fa9693041ae90dfe0f9276d67ebc7997c270d9d78f148d84d9eb5b2abcb67a9e4cbe63199151c1464192dc33055a898c77fb0899d466cb1e6fc064f48abefdadeff5ac972b60a535a898bebd3a89b08ff11cada338f1746516f5eff95d731c66c55066fda157d940ada6c479f3b42c60be38175d6f071e8998c2eaf84ed0815940efd57f975e57)
(br 192
(pk 7 25 0x1ae971b1d8c0574cea11f04b49e858bab5d7410196b2bdc6392756e9ddd1e4436fe337a8060af2a6e499128f098cf5d2def3e01d1e1faf8ba40f6f15541ae957d7a816ede6a2496bb1cc5e8f352953e22d914407f5eab0bdd8e334903b1bcd32022898e3ba9cf532760706e4fe5016335086b73b10e7db21156b79bddb94c875eacaf5ecf)
(br 88
(pk 5 13 0x21febe7c75ac430e852026d81417f511056780d2aeb0100ebf96717995dd497)
(br 82
(pk 8 25 0x18e59944970136de5374cb6fa125dd720b4bb8e9b1ceee3e873ff5d2195acd3099d09d8d432eb9639ddc271f52eeba5ff34cff85708adbc358b7e57750e5ff2090a751f62a63a1e1a96d5f6570e7f43214a18320352fb83a7cdea95579db5cd722018654e279e34dddc79191365b78af995ea73f395fe363afb6576a157ffcf74aabea20a144655790acaff3ae93d4d7cac9404229d52d8e25c6ba8fcef2caed43ff2bcebfa193ca67dc3e0a39e239432f732cca9405cae02cf227a525bc520cdce2a80df3f91ca654a02e5713ebccb64a5f55e0409ebe82cae228974ddf3aa9455bc7016595e31fcd6f3f83f95d9e0227fe8077ab4f086ca651650ca1b192acae5bdffc7799a6031e7af13c114645d3ee7ceaf14b3e83)
(pk 8 31 0x2541f2780f2ac72dc6f64effbae4731e1cb5c8ba3a495fd83daeb5273d29b99f675cedc272be9f0e58e8184eb5f267a5466ffa24abc6d74b63abf4195b27e5466379ed78aa06fe651ae23950b2de93ae736db9039fcb44fd51f4db03d7ca80eaf390075e4f1957d4341a51ff95c74b10e48f2452d8e920776e0ac657aab3d958e967f767967fa9955e96af96b6e0555796bfb897329ae4f63539be2ea59a6c23bf55a877ae1f133fe66cf35088d41e572cff3))))))))
(br 136
(pk 5 16 0x18e36c21a3f7e9a50574c8579906abc8d5359e0f)
(br 170
(br 180
(pk 8 30 0x38c88e665dd57d9ff3f189e9f28affaf1aa762ca92c85caa8afe4fb15c64cd25309836bc0c4a8d2e84e0b6844643cfa1657eb15245bced50b9283a0313cde0dcdb2883395d1213c16439f60f152411b2a13cae893486708cf0307b5d95c1c4fb956e8ac864a82f993fee0a73985ebf8e558433326b9a95f2d66ebf46b0b6db957b2edb83e3a26f00bae7462c720d6e93c3cfba0de2ee06e323778ea44f919f6041fe0f82d70179931fec54eb6bf65402cae5255a4c55ede63dbfe5bb1d117e8ac41a75ae2d129f9553e1913c5b32bd81c0596bce36ba5505d6a928e12bdc6825a1907a1a5c73068b47473c0e4c0d5b2ae1798b4d4868b6d20e52086ec5b2e49c6fcfca26032a2dcae2d7bcc832f7afa3)
(br 186
(pk 9 26 0x4113019a5320bf94d73363ac52981f51f18676f09b5d04fde61abf826b75bd943c5a13d96bc06c74e809d14bc346c57196b95d451ec973f8476f30a0b2bcc973fb5c9916a60f7173e2dc4c23461ec61fea31a6655f1a82ba940491d0f02839a6b7bb16e5cf5e7f13ad89f4ca4bdd125a057980d5f336b92eca824f9307cd104d70f8cd9734c5be120818f68b71a7e540cf2b87c06fe35f2b80d3ecafd81d06680fd64abf6cba4814d2b545bac0e0483e7522562c0f2e7d73b3f66669283caeb56cc9c1d8c8b7f01e0eca6eeb7b8d34fead8fde63382ffe78ff4ea7d95d451ed8a3f0472c429d62e1006f6ecd7c73f90664336935c149633533dde6052d3774e9fcc7d70f01d5f41079bbb147e7f4b1ef3c96c3c622ccd3282c29513cafcaeaf94c973b10dbff47ebf8e8eb98e06752d28eb6014e9d445555b0f07722a382875af0102b3ca60f693b0a606c9d54edfadd25c8bb5b1d320e5196c119)
(br 176
(pk 6 17 0x20b6e13e9c970c907dc83320ead8c6ff4e8fd8ae33dc5b0498cce34cbf8720f014e89e5)
(pk 9 33 0x15e9d2180382fd29edc03733a9ef22a1638c67938101d6f46d09041d1d6dec70cc852d4d1fabd94824d6f13ee2c06b2948772701cb59c9cf6f4a0128c1d2ad0abe830298e82a30141ef7538386b5b64e42d44c7a568774195bd1ac4427c6fd6d3b044feb6692b7941e078386a4f814986568335e97067ee2d036b94d2afe10954d7275e7ed1bccfd1357ad0140cd7cf6d1feecad89cd146b46a761fccbf84bd7029351abec51abcca5551aad1fb6a14761dcedfab43c3f02f71b5c98b6655486da42c115ecf02afaa97b9fc7e0300f1a8c45f32aa532676fdb6bff1ac52cb235b725d2bdbac6a5a3f4cb8c1ef779952037f4fb5282f463fe7c980b5eda760b259af5f94826399b49ec3fdfb7b8d47e7181a6594eb98b33c3c9842afa3029a6fb295fa05b280cec6a2155578672c7e83852a4c0590bf6e4a9f6dba2d4198d5b7fcad8b96f3a44f09f3eeb7996f220ac9a7e942356e8db5322d033b7e8897f3a90dd60579afb2d192fb02f29469a1701bf5d6f30f2683da4135199a55540aafc2295a41c109af5ef31fa8d8498c60e033b22a0581d1632016d75b09a884d46331bd1774fb1d2dbbf68b6851502f8c31ad0f3be57))))
(pk 8 25 0x6d54aa7eec34036dd8c8bd5f01e55d6fd19969b417c207eab298c3e947176574a9b2887ef30be555aec1ccc9322eca51116debf8e650cebe0eafa1981a456d7a651e85c0d855f42c105ee730d2808061e9a00f1c7ef2429303cd43c9a8a62a152818b61fdbcfdca9be36ebea70d54e34cac587e3656f32de37297da95d47706c13f80bf73c429936bd94c2f86f290a2d86ede1105c0de8eeb67f198835f215686ee705f09057d56d96547e8942962a548bd5f45cd3cced6f213ac3cb780cdfaa36c2396947a0401b9a0bac93bdd4e0b9d9b6633f8fe42b9f72af8975cf326578b3fef5e602a5261dc2704eab9d7d10abe8b7ebcd6f01cfe3)))))))
(br 90
(br 134
(br 156
(br 116
(pk 7 26 0xaa617aaa3dbdc3ade2c80cb1dd6c87da61eb08df417af9be06bb263bb31ea1cd84c3c96ab3e25c383e681547ad0274ebd952de0fe327d6f53cb4d202b34d6eb6897c6ece7de13ef98e9de5258988a1d5f61bbe7334a8c57ede6fc46694b08aaa8f7fc34978657eed93a1a0a52c35a50f295b217116fe3b9cdd0256c866c1ab7cdcf)
(pk 9 41 0xfdc226231ed3a1a2e6fc591fb684dff7082b2c771eb4a9db2eb072ffee17916586da873cdd1e6904afac50b03709d201b786a6d5b2d130d73c3a5fe8c1abdaf81a4f8ce3b330fb8eea8a3e311ef843341bde7e9d8781f31218b20a88a75deef94fc6aa5187d3c635226e3f7fc6e8d5b094ad57d13717110fb8b7476f5344f2a8e77cf822c43f9febdcb1868c97d9709d457b8457aef63a59d5377024f55f59aad4b5d2a9f92ede11b482bfa2b6f728f48faab37ebfeefb0c152b662ab1ac591a4ba3f1e4db6854af3725f7a55dc0a9ceefacd477b911ed7dd85d3b16499451a5ebdd376c88cf88655050f1b3d2a36f93e7f04a5cd3f55b4b778bab555a7876c5c28fb25a14c2e6a7ab608cdea4fd7f61a6abe0aa7c6c84f21cd9a6ed97e88ade34e859390c30f2cdea822b6c22b46afb42d91f816a8451763d353a07cd96612213fab79f0e650167c69cf1e90ade65dd2dcdde30ff52872dd39de94be77cb72c89f05133d7a72e1ba789ba1642f47728868c96e3fd1fa970ea313c26ca7c35527f53b09c7fb663d65da6c869e9454753bd29baccfea7bac88a9ca2cade02c754e9f61a4accfe216d2a5eb8c45bf95))
(br 174
(br 106
(pk 8 27 0x5f42e69b88ec43beb48e91ee537cc2853f75d32b12fa6234f2cadbabfde7f1eca87f5b01f76b45905ea898c23f091ddbd2a7f3de30f5d87846a52d3f7cb083c5931655571910d3fd9a117137e43315565454b52a9a0fc32375edc62d94c86da3b869a4e2a74386e50ff6e5beb6659a71c31945fc9ff3c5bc216961b88fddbc8b2aa9acff506d961c346fbd059873d17759b589b6e72d3d33586ad8c70899dc1)
(pk 8 29 0xf4a8aec42092550f9e595536cbecd9fc7704cf9a692d008d00bd20f5ad4bec593fa09691008e71c7a64e837da6bca83fd06885fa9ac74550c41fd20acddbc89e1254114099468071c02291c90dbf21d84df2bef44f515738855455cf5f488378969e90206edf8d982b9ebb82cb42042441952370955eb19f0efe4ab2f900b1a912b5213c272ee59cbb0dea2567caee4417550d1db65efa905323d9be593cd48f472f21c5ffa6876e4161e78053262bdafa0d955a88427f19d55498284c0dbb215c49813b2aa0ab6dceef31cf78c3d1f8bb0efd718eed74d25aefdb9fb349b8667a7c4f3dca7eb2b89ee11b3b7953d23922438e4d913dfaf488adb1c5d8da55de5a9aaab7b3d67ea09ef4b996bd5b222e343a5))
(br 186
(br 154
(pk 9 34 0xb296229521bfe363b9b305a10d5fd2427d7771b1cc9c7d50774c7ebb6aa753727a7d27947924b745aa108a1f547b22ddb90dc0e8948274c3d8ace71b9e5f4332dbce5fe23b9c6bbb4213e5dc7affdc5e0d68f1c8221c5f275552ae2f4358d7de7d9b651e5c99078d836e3cbea8ed19e91516e94a0e48f4a968c4f28ba4adc8940911427ce709e1bb425063fccfb83da377bdd952e946a99013dd9505880dcde7932fe0fc9cca26455e886c9e946c2cbfca99397d1ba8e885ffb8bcf485b93d2e3c8a113273d955bdc4c55ddb2687a4b527ba0a1d5dd32c74908ae351b43239943d95715ceb55193c95ef059877a49968b5e9108ee734f82acf110251ec80f81627a5d8f4caf1887267a22237eafa76e36557d54773f9b6d92d310f1e8ee59a996643ddd0d0b29884db5ecb53e769255f56a6c3794bdbd3f658f59e04aa6df78ee3ff8d28c4c1acdb2b27f73d81e4c83d55decf56d76c4c4196b8d958f467509f93ad63b8f6738375487aca4f0d9195047479738fb907ac3d9273026c965bf)
(br 182
(pk 8 31 0x1b0c57d87349d85f0eee20f0ade7596439ba37782e6e61e8a05973f98bd963f28efa3d8236f7278c24b27ce8f6085f2758bbc46059251ad164c3d622f48e022ca742fbbcdf2d21a597d87a505c27a1d6f0be7f3182ef6101c7059f23d873fd480241a75972dd8ac7417bb64ea2cabea55f57b2d6998f5475bd48ec501555bd85970be9621f934e54f9c437a923f5bdeeafb65d695529d44369904d8b25a79aac79a5f431f354ee648252bd79e314af5e4053217cd34b3b65cc555df3e614b4a9feef1ecd34d71aaa987a9aba6499b94c9e353b0b746cb815ee7f164c405de1e314b4d7ba64d2aa9530c16ca7cdf5f552bd8b2e3a0c106eb274d564a03852aa54f9694cefbe41cf)
(pk 9 34 0x3d594a5296e72b65af5554198bca64a0f29dfd64ce84a30521cd5df1e817610ca9fc4a908f6096b1d77bbe44439a12286f4b8e0e901106a505deeea82019d25c39cf9c4299f2793f759e48bb21a270a6e25e10868a7f7a814619bbd30854271b944f5f77587ba5298fe1f2df38094834e9d659f94a7bc9bd8ff5a36ad8b282ec2784f43bad6f59a0cb7ceef7b8b33e0d708f66ee7fb147e9d29af65a0faa61efa690e8259911ed1a689989ff1c76c761029fde78c023ff042e8da689e12f2730d8fe1cb9f4251b6cb9ea80414a53526efe78ec77de0970b1e643da31b164ff4fbbc0b87c08ec048944a0fdc9669e15a9eaf3324162a5cb5dc2581c23b3afaa547b8e8d97b08654b5e4ee08073c8296591e8ddf4c20227c63d71a5a544e686cc32a826fc13540be789ab61089a58425af59f2a4ef180e386c115eab6eb95a8cff9fc95f0209ca05cf5d945b209554163bbc7a425a132ca7dd6c6a4c267dcf97)))
(br 76
(pk 0 0 0x0)
(br 180
(pk 8 26 0xdb2d4adeff9846e8dea7b327cac31b2faf4b7598f6a5d83746699be7f6d4bad98754a7ef8a9879f08cd27c3f7ad746cdf4b13c295ab0e096bacca65a92d618532a00f15bd0e096859710a27d98879f548082abe59b137d4659328ecb223ee348fdd65bacdea69ade054d10b0c86efaaa543784b664b78b5e9a8ef957bf18b34dc2a66e5995492b2e26e731f8ee097ecb74794c343c5dcefcf86921a752b0e5177e9d5b759680e789f1b33d0b5bc4265f9ca6efd155b33dcca953f192bba56ddbdc69cc988a3766a82593beb73bfff2618a655f3f1a80a4953ebe85d345ee8d053e6cd3554b54b3dc669fd)
(pk 9 37 0x14a1e24ca86e957d82daf9ca7ffceca5b320e1b8a58a5e35329e4371ca3fa55c4d2821ba3bece2c3f518e6db523bd4d2ffc15db214b54e85af69d36cb7a55992b863b94cfe96a7b8afb087061c073caf8d964a530d4fdcadb10c459765a7f4aa6b0ccb4f9900d4954d453d32c75ae8d451756abed052a6d84aeb5510be72d5283f76992646a5ce56dda65fba507a9e596533d6f2d10ca9957393f88eca65b9b69d5ed55d6625a35654cfb9c6010fff8eecc59bf627a94d280a2a5b98b2badee994aa9e3536d556f7fe7c8a80a550e35299043e482cc153cd85904d4931f39eb3e7bf135f67651b11a691c2738d3d6f63a953ac9a6c90ecc5feb44fb1c314bc52a3b6c7311a968d9d96f3a7a8129e217aa184e722952d1db108baeb5a9efc044d5fa90d52acb92a6d8653fac267604934af9c86f534aa4242792b24e3eaeb6e9ebeecb83ce29f4ed293f871bbd))))))
(br 146
(br 174
(br 155
(pk 9 26 0x1cc1f7a45d9f39b9934be793e77db912f493c7676dfb36e4ba5f3dc97d703b6f3b99b769a528a3992ed2d76de711ca96d66cd6c0ba5e6897ef0d497a799e619abbdee05710901a260aaf9d40e9b9eb785d5b7109d3e544ba956f12e2e6f92fa1ad2a444bbca55977789e32990d9c59e87390e79fbeb5c76d6a4cf79472a069fd14e3349a12175ae8384bf14dc655b3cab679bd9a89703ab6443a3874fa0c0ba5c326965cea3f5ecefb7a940a5be54e6a32b6274f26b4c02ef7d1134d7dabecb81574c4f1b5281ddb68104cfc324b826a428aed2e5ec7e6aef134d4f947324fbce0954a9ec40bcc91af3c0bd4a9efbf074c5c4fdc6439bef7af91ac2fe187663329474be98cd4e81a57b871753cfc1d7192f8fafda74c69f57cec76db4d97d1f47e4a3a6934eb60fcdfd06325f541cac1)
(br 165
(pk 9 35 0xb59d8696e3ebbd6601e5f1db13c7fd4746f77483e17f3c2df97bafacb8ccfc837b00838fe0fd6e05518bb0eef017b8366fede1a8fb16d0b091fced96f1945dc3c04a3704fc6a051ed8a2b5998c04421ff903cc8ecee097365bafab54d3f017839f0e2b03d48ee7c8209f9e77e78c9f11906fb150ab6897b9fc1dd701f6f0de7873cf2dabee34faf74a4cca80532c41fbf92e76048b9cc3f020fb2ef71dd3d7d097760e1bbd988cd052a2de3f77325280f1932e39f0029746bb7a658a9a79c1eb5a54b5bf907dc643b8d87f04c52b52ea719c682d768cf39feb34eb149fd713dee2b1d8ef8e94d715868ed8a84c6d74c738fa0704a096b153abd9ddc0a9a32698eca5d77ba8c8541b788fb993f26588ed6f10bf93f2a3500f1ac855aa54fe3f0ba0c38ec1b0ee3311a8b63da087946a54e8257b1cd68cde433e36b92e796b8fc27f184f3a60aade6c82a8c71f96b8dea5b597bf2b07814ae7f1)
(pk 8 34 0x6aa4fc0e635985f1dde49762a9d0b4fbac421b60efa01760ec2706a78b69f598fe94b7a9e5f40f198310bf8fdc15f6644ba656932321d8641d4f354a932c40f03ba87e799aa62d21e0806cc1fb4f2214eacc1e3e9a66307d7b269fa7cb44f62b8cec33c454c1ad8ccf2ada094dfada71bb0c89fae14f879a28a6fbac665a6956dfbda6ba3b8d651bce9f0bae71dd3ca3cb9472a639936b128a1e4de6973ebc12b68735134d76ea50133c3ff26cd721c3)))
(br 156
(br 158
(pk 7 25 0x35d463ffdd0e5f7cbaddb143fade58f679e29f1aeec0b1b8ff824b10b28799e48e7b09d5e699a1fa37ad8ed686fd7ab6235f5ae4b825f7290fdd29f2dda438072bc9b1150501cb8ecdb04d2eb6796a6f783b73ecf5783e7f42d4f2a1bd22ab62dddb2e51ff4f76cb4752e5ce3bd79952e9cfd710211db81f3e6e84a4b8ee379ee94ca82d09458823058a624f814d33)
(br 125
(pk 5 16 0x2bdb5051f65a336bfeb141556d941e9f53caf6d0251)
(br 182
(pk 8 33 0x29e26effa30f77acc7ecf5b84eeb1196afa5d20f454dddba2df8c44b5cb0e7df4f62bb14a3a72ebc51d2acca30f1f9ec07085db483f2be3e83d4eee948e55fee34a080e7b5983d3ec53671f2039d9a8375dbfe975cb5bcd489667838142d3e82360a57b5dc6366941d09fc6bf934b89fd04b56f3328c03de3ff5da10740a5499abcffb464e53bfc120f8baf2233fb5d3b34cb5988534af67f6cabf9e3635629c4fc09af1feef2f66c5c23d78725a088cb412ef6eb424be21490cf681cafd795)
(pk 9 34 0xba605cf3b288d47b2d742f4809ef692054fa2ac56d25c3bb3f8f6e29bee67959ae27ecc2571a3ba8e09454563dbe74ddc61c666e694f39eb565de721c6343bb14896421737db47d07d7d59c15bc6ab9c79d973c77a51ed3ee2f48156a9ad080732a94cb4fbb2d6d0e7a6eb587014edfd975b9e504feef25d471ad1876d74385c12bd96a6fbb75d653d1938bd0b43582ab565d37372974f82f472cc9717bf09129b769a57ce3dcd4cd4184bc38d53ea36edcf5e00ae31f4271ed7d03abc6c2636f36f77d3e76cb83e5b92ed1d31d9e7810b757c76c66ada08aca5174fb8fb9c5b233dd85d6b0e9f66ea1e94035e010f9bf21cf652f79dea2f489f8704a2eeeb2157d1db19b8a0fbd98066e3bca2a55d3b3cb9eea5a32d5de829a6fb8bf9c9ee59a1c75fba68db2b68fcbe8be6f969d67d28f9e9f8225cd55f20b6bbf8a5d29068c0a02fce7f1ff423327c9752a68eea34b024402ab6efa8e22076d34a09b6bd3f672a254149582a3bd2391edb412678125ea4d74d718dade8228b04ae50e707c4539db2b54d678ded0d2951ad6b9db71c821f71b6b81d5e76133b5790a9aa51b5eedecf3de59bf876eb2ea96e4052b4f))))
(br 186
(br 121
(pk 5 12 0xaf6b94d5b651316e63f39525b90394727a94746b76657cd2cccd4f)
(br 141
(pk 5 21 0xda96bdb292057e86fdd5f2d3de695f471125cf94bc66bd49efde6282191fb5f3253)
(br 182
(pk 7 28 0x7b3b3f5f6bd419bbb5d1f53e2d98cb4ea6d3a5bf14f282cf43decb7710c87f8fcbea5d4b343c0107112d3f9bbb5d5bd4f11afaaf8ed8f6ef4971419652b3c7b21043066499623b532f602a2a3b6a548e48feeec463b82dd4c968f66ee9a7f628fd6fef867c1079cdc52d3aaf7bd3ddf3ff195eeb2d5494ddea501d7)
(br 169
(pk 6 23 0x870f7977a086bd252990faee30155fca53e494f507b97ed5b6e8894f41a514c1c9f5bfbb3c32a901)
(br 222
(pk 7 24 0x14715f6697528d5157153ca7bbda11f69e4d2cadc8a0518e3a6d950d65bb14a6635bcb664e3c6137577c96426cf92be440f0704dc67ee4ac52ddea757177e9435025f39ff4a49771885335e0bdc3c14f81cdb2a5de4fb8aeeb7cf0c8b7a9015def2a381)
(pk 9 31 0x263b1284d5b348de2ef182c51dfe48d6f2835a02f7c57e7fd4ff320f1deb905e4c44d28e932f50715ddd87608edefc7e624ffce4e1cf2049ae6b4a532eb25ebcd42e2f2b590d6c724a5780e2e3e83c74ee43cf324ca093dd0c5b91b0259f6c6217701ebba7cdfbae5dc9144fe32c15155f0e441f931fe09af77bd59697dc991371b3c76c57f977f5ca64b77c1c5d3f26956c7b779fe537443d878cf75a640be53e26bea49b21d323663044392bb7720874609e6f6c6695bc7f9e489e65bbe8d67b0e5f87a3e7e51a42126f9ce8997ce297bf15eed9772a29fd3e57d6c078299528141eb7329da58faef8b745e4f878aefdf4b0732c1329b1f3c390e135e1b13a51dc921ca0fdd899666d766190dd3ff7820f71038869497da0cea92296b60f29b14ec4d6f25f288ae75a98b5d5e7f1fe6a7bcb67877d77f729a453ceca369ce37b42630e01ac07fdd41a0904d9fd6a6226ef5ce4f65d52023bb734f))))))
(br 192
(br 158
(pk 7 24 0x3df884e923ba7442234611c3abc2353c76dba69049b369065787cadd3932375f2b66a0dd7bf82eaf026562795a1ff0e032c1e19f1babe69b5d7bbf6a77780b146eb69957a54b50f4a77a5a98af4bf28295d7)
(br 218
(pk 8 23 0x3b0855ba2b5e3b0cc116e1e22f210b7bb32cf6b8ce23bafa5b9e713e4d7d736e824322ddd9c7cb3d6bca1dc4badcf632dad5f52132b6263d96884adccabc8739eb88304ebf1476fe2093779febeb1d439d8ee7e0fc9abd6621f3eee310fc5de028dd973771ecb74f87895ef5eca925793b03abe751f88573a49e778e76d22a12b28859e56cbb72a91ee4d94ed523f67b696afa3914809b14aed8a073fc46da365a191dd6f4929058c7e3b5b83dd1)
(pk 9 31 0x1fe266296dd761309bc9fe211db991b31822dde5fd4f07f3f26ca23349a6eb21442620762a594db53e5aaf2d83c0f9a8f26a5353c4f5ca5220da5f048b710abe7f04a08d8ad4f7f8ec5c1291086bc963b092dc1e3503ddb873d20dfa69e6ee859a4465a1312bf641adbcad6bea7db52cdd27f85d536b84c6dd826edc476de9174d2eb29b5c856d4b09a5f5b94f0f328382732c54bdfee314ff16d7d931df790a531ff7b64e6925f91d83825746594c5b25d8a6939b75056f6ba8d662c7574ced5f09dee7bcc9ba495af36f4a049ae5099d92ef207377413a26c5af3f698a7626230f6d2be9d109cb719e75d041e530f7de4201e5abef77ec1e5496bf24be4eba6a52de8bcff1a44e25f6994d9ae6a43dcf1b87f9356c6db4464842f27fafa131383c210757d1bbbc5af64d73bef7abdc44fe744c46a07969252c14a9dbb3)))
(br 158
(pk 8 23 0x3687ddabd0e4298d8a53314ecb4d933956a3b226875c7b9dc11767866af6556d239a636cf4cad50e6a7eee73f604fdcdc7bdac25c67ee3602b5049a888978279dbbb29512b9eada9ceca7d735cd9964baf0ce37026ba5f32b99b3ee4b824fe3b990fceda66c80b29d9b0fc9794ee090b6c90b10b3f7bf871e76e94c0ae553a650497fd828cf9524787011583eef4ce5c1d1762da7728e88fdef5b15b152388596217e99664b45f7e716ebcad872e8884b5fac5138059ec53d994ecd8ed4c629933a3)
(pk 9 26 0x3e71a0933a215ce904fce321054ef5362ade96da62af0995ef6e635e6ee31e2a0a59d1716d71bf897294d7eb9ae57bbdb2e3955f8735d0e1ad7cd12e87222fb0565412dff39d1317795e44efe348e3ba75d84195eedde7199072fbe33f6e56f579bbe78f60f88bd408af052761f5ca2578389f21da25c12e88039ed75327d040fee0bb5d887f76e314577040ec59906bd6ebdeedc90a29538882f5bcddc7b5edc40e6a08d7a1cc6744660ea646abe9d9bbabec5362649b5e549535ce88f7450edcb257bc26dd23ff69b40a95e2685cc4f6e9b2dba5c414b7788c3ad46cdf31d7c87af074c4ef20bb991d8490bdc8451b9efb757a5945d0bddc992b435ad4d4950beb7b6abc45a13b1ec4dc5ae62f56e46a279320a072d995e9aef3fd8a3f0742e579b3b42c3277cd4d0eb95f953de7c36661fe0aef57c42c5298d8ccee64efc10f6f7e371fd))))))
(br 154
(br 174
(pk 9 34 0x4cbd11ce22efd65b73c121995c65eedb9fb2f864ca6d770fd88db3e9470e4ca981ee7070c6de0d6c8614947fabb6fd98aa4fd1775f6533196c9526255fbd6359e13d7064d4be83841cae22762614afacb9cc5b3f13dee4b90a3551b3d76c0efda1cd8beb2bad4a0d890d52744becac10786f3c6a26d7728951edf4df85f37c327a52bd625c986d6c11ab3d5b03dec62041d6fef5ae32760743b3cc65a4209e35de428d5eed7419ca0f67ba836026fc46ff8f6db989f995c3a65bb65af74c89701fd3aa1c05de8ca36f0cae6c1b4704efd2a1b5a657511dfe9b6216794cc46a070789b5ea8dc86ced94552b51125f03bdd6f3fa1eaa64377b758f7f55b1098b5cea027719f6f56cec12757eb5d3d0d0396d2b06208b88bb9f83e4b94c4617c83fb95d7b2d528452a40d6fd9cd4556c4195173de94df67d50134627b2a96de05d2e657116fdce27eabdd9486db0b9c6cf3d1c125d6f2de2f321f8db298d4a5b0d8572a3257cb79cc5b170c83c856796909d66f96956b6657a767995e164a96dfcca82ea6525c32041153295653a884d75f45cdf20f5973b195b31e0c6dd2bde3)
(br 158
(pk 7 26 0x5a6fdbf7ab5a1778b485d62b6b47d3176434547ac65f7283e9fb42a39550625e1d560846486a9d6570f1e83dfaaa5f5db285f3d81e040780ce805e8050d252aa52d3632b896cd51a0e78ed5b12a326d254a3db435e0852fae1b534b)
(br 182
(br 156
(pk 7 22 0x1df25442af9d8f75c57dea5d2f18ee7c3b9695ef1b1da5811eb8fdc7a57e59db2e6da4bf8ff3528cfe351bcf35e1c5a1e079d839aec4ec1c68375c7e7f8d925e90e94e625c7da3539568e6bbf9552cf4ff2dda1951ea14a5ef86e1c379e6570f21d8c125876e096aab2e9f678baef6b8d404c40e920f43f1)
(pk 9 31 0xd825c76ddf32323427550d3361e92fc63ae964846fa71ba8d14a6dbe169b0cbb0179bdb8368313236342fcd8225d247d716dc46428642f84e3da696c168d8219fd81bc6a61e8ca6a94df298f60e2746e79252bae169e8c811fbe3116b884ec46070f0fe3fca0c3ecf0dd5a34f99e4f7b8d4c923eba947b3527d92eaa215f61ccb808f64b10aeeaf9b0de7c17135cb47bbb3e0a64737f506afa1641a399f0ebe9b1a9d4b7814f988050b37cfeeb2d3a98ae9abe350f2941e95e326b5d542fa98d2681cee41778eef8b7eba1d5437c75e13b0ef6583f3bc5a991aeb03c452f04856282f7d1dc3b6c51f464273617dc4065ff467f7a3d531c469ecd4394a192d77b1d0cee7ad422a12dd0e2b09dc524a8aa832142f90dde8594c469d4d5f65431dc66c436991797b9d11a685f5f6094c851ab8adfff035e96c2e77f7ac46219070fd73ad46a42b5d37cc43213aa83f5c7a1b2ddf1ae115e8dd7e57))
(br 94
(pk 8 34 0x6c3de31137276cf3abee2be94d2442af88b8b508ed94c7775ad94a4f0be2961ac973ce2394fe3483b7107feb4ffeb9067cc6075514692ff8d03b6e362187130ff1a99af144492b7c679c5673a54d3f96b88630d9304495b5f12a7c4db7c195e1f695c658970ffc157e0f5ca524cd7db9aefe5296c21994b4d6529947c7df0d96bbec1a4a58985dd7a0caf496fc2df32d73b5396bbe657aeb82c4af2d37e77f177c642a8d3d1ec5d09cec33ae6fd352d41bbe26361ddc40e1aad89a6b29fffe6a6b9e825de369d49288baceae3310d6512e870d707ff0f)
(br 198
(br 62
(br 64
(pk 4 13 0x17dcae657aeedd5bd832888bbe027a2b36d97)
(br 207
(pk 8 26 0x10b17736eeabec6cf451138690694a53e94675c736c3df7d95d7dad94cd34398b5c419d8b41c4c27266bcafcf306230f18320e573f1dd9ed707a830103a1cec4cc57d3e9df5bdd4ada55327687317a3d15a1d462ea646f3ab3cd42bca0bed7069885f77cea088bd290c0f04d31dc36039e0fc71297d95e347777d943be3a8306e570fc0946e6a6c9183c5abec8741ad94efdee2ee1dd7ddf4027d09ceadb8c9bf)
(pk 8 28 0x12380c9a809db43a54b47d1292389b2ba9b351d38d2aa22d14f8f2b96ffd92adf84e62065467ea575a5412c2ca33e9b6755f71c278eb953f06d78e41f25f1aaf67f4387e578be6981f2b8cf7183c4a354383f7d065884e208fd7b07d0e9512efe41261f9dcdb12e3869c10c9883c4c275f4f479dd4c771a559e190550b1aa5c84e31a865bf09076d2a17e3c19c64160c244dae410f12f17738ebc0f192548cadc6b0eda550a0712ea66571aadef80bd290a17c1f044ca6873f315f417ca858db3b9fc4a011dd057d31190375b11ade076b9d1298ee42afa25cae13c975109c13c1eca8782dba8dd43618f053a2571b2ebd9f94cfe859073cc7072de850fe69884ebe908327f6bb8e54191b5a6570b78d1ad1775ab2bae650e9503f7c196fc9a8383ef)))
(pk 8 27 0x38c638eeb13adb3cf4021e5329797c21c6a0915a5d44d9deb42738b2be0ca743a7d972672b9d11a92f5e32b80a7db6ea0d24a07e23213ed2e0476274aca52a9864c4eb991a983af1835a0e27f7cc7716fc0f95bca5a3fe241eb57b0636419467d6cb5ca20a8e9f78f19c46506542de2d70ba475b760c97028a8044f0f1bc5107cea024495110a3a3a637a95d94a2af60cc1d1bbe5a36822ee783e86bfd8e36af873070d64c8f4e3b8cb4e3991bcdff1299c5b60716ca946caed97a4723251438ef069f1bef0830087a16378fb97a3828fa52acac75f61b95cea1ca5c72fd6c0e379fc8346afef99777d54220f7e944bb7e7b9393209a39fbecb9ea1d9491c0ecae091bd5ddb26fd4483831b266bc3a20bbe754c809e8668fa1))
(pk 8 21 0xa90c897266bf2fa8ca982eb075b92889634be9bfd725d3654cabdddb09a8c95cb9e38b7ea30749725df6a0cedaef18020de3506db8fbc52664bb6137a873b68405335e4aa2a214b110681556543941aebd7db181b2a02bb69255192eaf3d924dca568c353ae3831261c72d0b65b71edb928bd2aaca71b2d18794625f8c0e95ef946951ed0eaa37eb65795f5bd735f6e09e59afde133d6bc104ea6457ac954328c3c7fa55de820f44e0c6bd783e57))))))
(br 98
(pk 0 0 0x0)
(br 158
(br 120
(pk 9 28 0x12e7e3b307fb4ae45ffa45f476e4052ba9d37ef2731ccdbd1ce45b4a0b95735b2474fb47049d2b65aaa7e0f4cb0afba84417ac30e0e6ade0d122122f51cc198bd4cb0c11194d4ac64cfec51919dbddc21feaedb64560f16c9d211fd8cdf93be4c60844eda4f2b4a6fdcb0f4b06ec1f5a9471fe13f9830f68ebc87b4ba6439a582092a1687394fbc43887fa6251cbea74c68d2ce34aee0947d6c5298b88ffd60cfe0f77ca6adb0cd26884c66c791fb8bbca4796b6821226fd5b34d8e9a4c6f59654c202f2e4e672e5f20d1c2283a9f65dbdc9b93786c898d1a7394a23b29603ea54b3f98b14a6a282b4652ec8b44ef2637a6110de717246b9d2d3bba73bfe1f9fd7d2dd9551eed36e57831ee87f51773f52a9728e39f494af492e14e94977a4e52c7ebfcfed508deda3a70625a9c39fbc1b11b0662c5fd4d4b17330729708e2ee029b30917783b73cedc83cf43a616f720dc3fa290654f2b4533611fa4744de218db7f4605fd29551a39cd90acc3c58e7f4b9694506e74d0d66cdce6e67dad6d0b6f7bf191ea75df4d15a65ff6d16a660653a177fd54dfe2b115bbe99a3274d86dd96a554a87af)
(br 156
(br 116
(pk 8 32 0x65aa228fc974eef84a20cf6874abbc9a7732addfb59a4bf442adabc09764b9578bdccf02da0a3696c8af3f2c78ed0ef466c25a7e9faabf3bbdff37eb34d496d1b71e6ef59fa864d8a86ed7d54d496d479dcb5a5cabee43959eeb4f7ef876dfb77acdb4a723c4ebc21ffdf33d71d8e43b7a12bfba68addfd725c5f5e92eee951d9737e7594514b4294976c64ec38637633ef017e143086b3a3bf456ef25cb5c4ef3d5b0e9b643df7b09b2ee7cbebdc2f81f4367a7df39afdeeb1feb48c1)
(pk 9 33 0x1952ed977ceda132d187efe2ee79ba228d26c693b730158cdf0ddf55b1ff5e67e5c05fd316d2d3d7b8114ac3d76dbb21ecfe51dcfe3d9a25dba25e6845cf4dcfdb565f5c7a3f2d331e9db65356a9622093fb28db2ecf0f8469aadaa9a47e967f53863ae4708054ffa97dd708ab6af61766bd9866d7ef84419eceba246cb74ff9258cf3c0538ecdaccf25d6bf49c56b77d5e9630fe9dd1acc3e51e5ccf4b0f33c9733ccd6b3b8130b28c6efbd046120ed62cb12fbd46af282f58ea3cda7ee1623f1e982efa7c1eb5a9d1e859090668d81282a3f286db6bcadbb015c504f75c7bc127f5cc55ef56f80b971af34777925e53290b54caed9746b35ebc3b9b015c6ccafade7c39947ed663b68d66eef5ca73077c569aa923ffcb1d6ba213be05055b57a9dfa55c2eb3f9faf4660f6039d7d6ba17cf55bcac28d6922157bf46682efbccb35c47fe99ed209eabd2d46578177b3d687747969b95))
(br 174
(br 116
(pk 6 26 0x364f3e7bd2a311885fa229afd9be176956c564abd33dae1e6bfb8446976ef34d2a0967aaa6fa846365b0f4d87feb0ed743f6d67aa8f7d5aea5789aeb49dc233)
(pk 9 30 0x3f9c9fb0dda108acf6c8637cf3282624138e13a2634f94dae367a6621283fd35c896b67dcaae2ca053f9e9b304eff286b95006b871e90cb42129d968dad6fdf9c4b9a83712f51d1f3b43327ac5dfdc3562f28779c5ce63ca85d4e971a8e99b6d0ad628fa44bfbbca1acac679a4fe331c8d33ef529969842b953667aa9083bf97a717611c14b8ffde06f47185941915bd4d8e52e07fbd4763044cd887f4bfbedc51c82ca03701ad071dfa77a69dc14d1c834f2a39032665a6a00d6c43699bea5cf55f61d0c10c6323bb20fb9296ef21dfa98df4f55a7a99806b1bcafca8db87bc5661369a05fade50e4152ecf07811d720aa0db737e368d4655442628736e7a643d95ca653d85b199b0c632a60cfb8c6c2f9ff43b8898d05da5c0ca5cf5e51773a236d0bfe3ebae4773b68ebddfb24a0fee45f7bd04411fdc4dfbf55504837d1953a5de6546a873b08ad08e98e91ce5c69d1d4d0d8a472e26d8f6fdcf7748883ecb88dae94d5b4c9fcf4cf5f555344595aebadb70a6097d7ceec044d0f3df51a41e4221d8a85bf69a7e6956c44046aca3621c2412158883c55b7a90d358e94c562111011b5a0e9c22676c129889066aaab62b1b33a3))
(br 180
(pk 8 24 0x23046c4d296aaad87ffb18866bf0833de213b0e9bbf9e57ad0667ada3d8ad5f05360948ffb3ee014db0e543843042dc64b4f5059f2a7e806bc6e64952bcaf7a53e12bee7ae4aed0d68cf7fd28dd8b73c7a6cfdce885629a6cf2996ab6762d36b5ffcdd15a8dee626e8a415f3b6e7a7ddf1c98d84ed5b6ba42a5afa20dee62a3ca2d29f79b49d3f2565afaadb5d679b6be129b2af763a2c4335a0cbf485313b57bd2fb94193604c5310b9c2fd95e2e9f3b653d99254b49d3f827fdaf0e97)
(pk 9 23 0x76c75b4c434bb2154a9394e20f631db4d0b1b208493a5f408d4c465d64136e5cf0fcccb4cac751b5d52a1d247eda5a214d0c83d4c5bfa19a1cecb6bc824c8bb646a18b28ebf8042aa52170e7a8cebc17199110dfaaf2d43cabd03c25fbe9d98884fe531fbd6d0cb3d5fae20915c2ba69a25dec38833482557a3737cd359d295b991b1a9ea0594b48bbd2a214939aa96b08b47b4aa707c13d4dbdd5e353bc0588e3eb0f3e3de7d4cf54a8f68c2b3657b128d684b8e9bd557f16a8e09ee1e531908456e0bd0c94c1ba5497bfa81ec4355a25ebc612df51e8c816303dff585f319be5a623f18d78b63729bd6d4b5561778675c0f0f373adac731c6e093a2194b5990a21eb754ff77a54be9a728086d675e5ad7cf294fe687bfe9663215aea5463caaf29866b6924fa8a65aec2716ba7de968de5dbf)))))
(br 174
(br 133
(pk 7 24 0x7e11d0485f3ab72b78d8cc35542d69703c64cd21fc107477834a90769b41cdca9bc85d1e710e1c4be39f9b721de7c1a9caee63348d37dd1cdb9c8c6347a66e09538b64df0622c1ac3fc73539286bb93732a05074123b6c7410d7ed4736a5ca1fdb50b713185f57d4ec510c3a546a020f4ebc8b633299dfe8e26938f9ca63b6f41237c1884fe537ecd)
(br 135
(pk 5 18 0x1b4355b16d5dccaef4290db1b2e0a98bbc0e3da52fb0eca3b02534d)
(br 141
(pk 7 23 0x31a0a546a029934cda095c5fb3f6283a1f532fd94d8a7f3881698f50af24e9136c34f1cd5ee5ed8cd385542e69afa9d074db57d55e478be64a642b2ea562ade35fd16cd8f78d5b4d13)
(pk 9 34 0x31c22f4b57d214ea3f38f91b5560c5a314cb08fa8afebd40e36adbf695074ad6d5f595cb5fa8ebf9cdb6e5bc1f4db71c27edaaa6f9ff7621c5cdbac1bc5d251d9902b47573ad1e728f95f6e5f4b5d72bfa03a62ffae4a27bce2d34dd6beae74ad771e72bb0e71c7f43f72b9d3a391c73f4470617db165c17113f5f5db06dba1c8695ca328dbb1d8d03b06db847f5d65bef05343f262a9d47ec1fcef21a36e16ccdce2655081efb4d075831e7ca3b7589e12fb4331c8dc4a9a17d832140b0e30fe868ed7d171360d8c7eb10d221d32b045635dc98436f4c47be53aaa5a9a42638e27fcff1cf5d98eb41fe3a197d0731d326cbdb6e1703b0ab6536330811a98f4a35c9fb323f1aa94a7543181d071cb488c2ec84f57ee5cc2dbee4f752b727b834d0c5b77794be8d9320959c8b53a0987c2fb2b8b4fae24c0aaaaf82f65cdf650be0ba2f09c560bacafb983732152bbb6c133f091c498d85f7e8d7663dbcfe7ee0c63b28ac6f1383b731c4e94eb9521a68caeec0ad74e27eca42a6e1137e2af93241a95e81f29b0984d9fbad9c49a545b4d3d2116a971dc1299b6dc887953482f48385ee44b781e3))))
(br 165
(pk 6 19 0x3f3c46ba69682db8f6956533ebb85e8e71d790e7267d28d4ffccb081935f700b3d6f413152b2ba64b5248e7611a8e5e437)
(pk 9 39 0xca1eca55b852a74e814c46a02ef06aa7fc871c94b9edd717662350bad4052a0e41da01bee39a58241caf9dba7f77914dc8276354b87bf9912c1cc532953f85c7207f7a9b1c7bbff047b55108d4052a9267e0eb660ca67ec3da3a14bdd324bcd1961d8e9a14884e896e9952a5fa8349783654af195b2af1e5700884bed8c1beedb8f6cae1496cada550b3498a1c0e7ff3c6a9b9ff7bd2a66bd84af2bfddc6adb3da3a531cb2b99eaf8d504b4a69bff0a5b4cc611754e020fcc90d3aca964ccd1a64253ad11b158e8d4a6caeef4ab06874167843b4cf07f20d0694dea923f514feb7ab6af4ab8ffe82f2c23201ddbf6233a8be4365d6a148154f047e01f06ff8fda58a43ed296bc5b03cee7f4dc7697311a94d2a191a4954b812941e036f03e69b507c9e6643d8152a3f0d7957e57124a47faf33099330ca1fdc0e0cd52088dd69642aa852632948595cea5d22debc2721d474f21b74c19addb4450cde5ef343b8360813decb5cebdcc6820123539e50d34ccaa0e2fb3f5d2011fd7cbbb14330d08a533b1dc4190d8a2155039ef0983778845b7fc773fa0b088a54a7c66570fc6e39d1fd))))))))
(br 120
(br 106
(br 135
(pk 9 27 0x10b1ebd3103bbdb2633a99f890ef3c7ab61a41aa9aaf80a44a63193414ed54a63f0d5bdc6adf7c0338b38df79c7e52688534d563ee707783ef9eab6871b29bbd5504841dbac1d1b6ed77e342c0e62eb92dea39dee4ce3901729dfaaaf93088995403318b7c4a2da7447b071f40a214d3d9653b2b65e93181497791f55f1094d5b1b0c686448fffb74ca7afdb64df25dbaf389a586b97cac0691b381dff38ad1c9d15f6362b190f4749a6f49bf4b3f21c0ddeffa3723fcafa02d6d541db798885f774a59ec1797651cf48242bce3c86f480582065f5e7deab8308a0d2bbe533f51f347a327fcd9c43f79829d128a5a3f28ed34a61956d8e18556757c13f7e51f46234ca8fbec7b19d695fe332adfb91572bce214c41c04eb56f674d411586b727639479e8fb832a9ffef908c4558fe3b9c8f5533fe93a312d9d88d547ab4f4f18e5df2754cdf98c27ff19ddf94629aca09ad9fa0e321e8dfd6d5f42cd3628df3fcd0dfcdcaab1e6777cc4a786552e733c7bbc8df0c9756cb4263257de94d6f374f)
(br 141
(br 158
(pk 7 21 0x4bbf836fee62e4db4e57854361f7993b855f1ea095f8e8dabe05588dec2452a01ec8f206412991177787f83b745eafa7444c247edb509c0696aa7fd4c8ff2af3c9b7fe41b533b1269ead074bfe0aaf9a63daa9d16398bc9ebfc6951d1e3b8c51fe4ced7223ffe7a62f25d540a138fa53454cec751cdfe8b525c15c403ff9ffc72d19)
(pk 9 37 0x7a5b90c9731b5d5a87d69afb1e695557ff47ab58a5337e1a3b8b6b7802c145e8a84ec5da8bcfff4273aa9d41869bf318896b14a61b8aafa42aaa655f1dc5b5bf1d31cf5471cbd3c6ad81b87c9e464c32c0563bfcb7b0865c617af089e8180d7ff7c463d9df3fff51f6daad9bf794546c727b34318f22f02d54b5b4e37a96adb97cb701865e7887d06d6f418f030cabc998e363bbcade532d7108cd0155e4c8557c2319ff8c6af3d105e4461a430b98e3d55fffd3ccb457067921bbe3082b0653fd11abe6ee5aad9faf4c2ad8644cf55f5557bd29bbbdfe14f0edcc33229ff5dfb40145ffd307b711460dfe27c5ff1e9b1fe05106533aa080b3ab8bf5686c0c574d2ad86ed6116fd0b38e1579fa36f40594ffe5ab16d06dbfdbe3984638298e06c212bd2429b0758356c4de5b78f670991fc696e5f0cabd832b))
(br 143
(br 99
(pk 6 20 0xf4897399e70d1bdfb05de56dc36f773792fa94b483832a9686ec21f71cc182ee482123f1683efd6cf18f3d3ba0efe9e5f373df4b)
(br 54
(pk 8 24 0x7fe7d96fc7718f60d84f52c836e8a79b4b714be15f8f20c24dca5abf4708fbe0b94ff489c548a9d247959ffdb91eb506e0a1b0d906e22b528655e5aea6e532634543b631e0d323bb2b08b71ea391fc48f2b37723cffadad94d2c63b34564cc226ea5486e7d29eaa260dc56fd3a8bebf44db73cc4db7712e4fa0dc0a60f155f15f2e6a409a52a65497e3d2c107556c7d9e91b02fbcd7d3ce41b6ea382e1b841b06b5844cf31b2d0da5ca6262da6b2b09f63ddf0dcc812f5178df2d36f5b79a6b0877267af4805fa482b7ab71eaf897c7d2d5bd5f9916e8f3f85c9791d0837a53a7bbe4786eff)
(pk 9 25 0x3651e0a2ee3b8b6e2bd94cf40c8755b1b5cfe90babe093cf4f02841a39d8e5313ff85b4f51d0d66f2a8d934655e744f7f47a6755b5b8723e9592e2a130dc44db9b7050140c2e71c275bfc6f1448bddc6f85f4d2d613d1d20325f3989a8ef387da7bf46de0812fd63bceafa8e32bbe26dceeb69a3fc6c982e0b8fce405d1e9e13c25c8975f40a25e95ca7eb015683e416f8ff5f6cd480a829a269f6a78defd6106f6a5a905520de76ce649c5cdab67dfae74be0dc825a4cb9cb9c4cfa5356cb71c5bea9095573bf96f41c21b7a3d05e08ee3786f7f03f940df641de0d5db837e0899f98c17fd5252be92fb06211dd94b7fe53aa4a936034d610db6ea39d9329de9cc7485c17731e156a4c7674a6ad8dfca1f58d34c19efe82eaa431e1b60c37fe3df491f84328607713109b903360171cfc8a96c3fb7b89e83ec1fd1dd287a2f2b1e47958655ee5f2d75)))
(br 178
(pk 7 33 0x618ff00b6d657fa3ef1d455ddc7d32bac798efec45e7b7fc039aa530d556b5284eff8f68abf74f01654c3639ead11ef5bf0cbff3f06e697eeb654f91963cd99472367511a9e5ac661909863304c39653c987b4f77fe80b5e5342ddf0d)
(br 145
(br 154
(pk 8 27 0xec05bb3eedcff3f7ec0667c3454357b2b63e9b09c3647bb0833f4380d5b3f96d523d8884ca61b1e256ede37d5b1d66fbc36b54e6232539360c1b47b0c831feb5e836ef50641a2afdb6eb58f62d87f1ec1fe84be106ceec0b61a1d955b964b33aa8386cbdaa4feeb5acfb5bc97cc4a2d93bfba41f5396a4d470bdb1b3ad237c32a4060f8e3ccd9fc972c95d97bca558f03f863fe5bad9874e7a441d93ef3bcda3c5b310dcc947c192ff4195a1d85d54777ee3dd69662671dadc32a5b77a4b7fc1c1b28f33de5a2dadb0c0f8e6f)
(br 158
(pk 8 23 0x115317fc3f307e456fcf8aa82fdf71e192527f3a2dd8ee2799d67529ff68e8d95f7b71f63d68748ce1ffdbb309e96ffedba588d3a8a845655537e3a4f405a70fae67fd76fc9ff4568e79fdb64e21fe7e75cb108eaab68f2ee5886423ec8e954edff5508183e917ed218f3db3a5baaa68b5ea2ac70ee117f108545e7b7dedc45f1525ca3dabc9e5cc6d8dd7d4c9890bff007b587f71ea50b6ce1ffc4970bb65fb3121cbfd18aabf4df9684ae1d38af9190e92d95)
(br 203
(pk 0 0 0x0)
(br 174
(pk 9 31 0x22f3ba5e99c6d84c3e6699c426061fbe711bebab7be75d3e28abf6ecda6f1cee9117c6e1d274d32d87eb9d6f1c7cf689e3a3b169721f16bf44a2373f130fde8267f23ab78de1f87c5c3f117f11ff257ad80ab55a0fa681d83623f6fac6094dbbb89ec751f67fade1c913d3f318db82ad18d0c7a05a91cf6b2737f8e606b073af09b47e267ac2431dd93bc9bf673f70603bd87ec2ba62e9a2fc19bf02c6c0567428f41feddd89b084d7b7ec14dba9cde4ba3ed1539ad40e3611d19c6e9717ceffb2737e0fe38ce2531ba8f5b44d7d4c8d84b2a7e8e921bf6c2a91a3ac5af0bffc4fc0b1b18edcf83798ed69b46e1ce39828ec5d5b2758c71777d306060b8d2a499de6f83e05539cd843fdc86d770d85ce385c8877b41cea9a7d1fb5a8bbb8811d670dce87d175bd2a3b3f56ca91a54e0de536a828f7d9f88ad5b28a99cc701b1edd2a1a36eecd8c6860be624334d7d1f9c81b4a3aff9bf02ddb6e1af38ec5f7c58e118e8b81c76c46c7612b6ad4856f82e01f1d076e999f89c40cbecad4e5)
(pk 7 24 0x5518c4c3789d475c74b5ff0c92eb6f218f8bd1c65968de1a99348fde4f4ebfa7ff68d8f246a92d3aa8eaac19e76e191b18351f6fe98ce2da8acb2a6b6117a260a7fad6379a83617ce7eb4955db688cd96e433a9dedf8d3fdb89fa01d5072af748f588865a635b11ce6337e1a3be203ff8363207ba78e306fdda7537e1756c4cf2f58434c65b)))))
(pk 8 32 0x7fe423f2f5fb1b5067963553ce19dbac1f673cca9e568f54cc479a55d7e524a3f5d316f09d47af262f1fb68b6433a9dfe95b9aef9bf0f7f56e7447a6baeb61378e317ffc7921646369d3abf6cea0dff37ec71f4b5c4984d2a0e0df956d7d7a53a072d0747d7ce7537e633a2ff96f5e187be5b31bff7d87916c8c4d153157b383e65e2bec37fa5aeb19d6e05a69d13ce342df4732abffe6cfe77b3a9d0b16dc47fcce07ef5bc8d4501d695ec4858e903b2bd1eadc7b860d1bfd2beb74f))))))
(br 154
(pk 8 27 0xf447f5827678221d6c4bbfc9517c33c120cadf482df3bd94d85f109fe544f4380ca6765af5a2a7ac72612ace7a8ae5858ecf5de3f09cdf8f62113c5b57dc50b5a779691b8bfe84e59df8377c47bf83d4bab6fe5aa0ab66cdf5a42d83eb2dcaf91f7d1b759a6972a25d6ac18e56f3b75d1f8c67623fb8d0f5e0c9da1c1c338cfecb58975a84e0764ea0c05b7ee25f71d5b4fa5b391e5d1ec7f968ad6f3fab63db8f063bf8345e25c5d13c46bc1d2ce71e0c695f4791e2ee0ff5fb1b245fb06da9f460ebc4e2a0ce0fbfd8e3e8cf83263f7190f0427155781dfa7a01ed6591e67fd80eb4418f2b95d7)
(br 139
(pk 8 21 0x8d6b7daa55eee691cb6423374a103e9679d4c5a6fbd2d6bc3bcb836fafa5a1290a60c14af998b54c235b01499832d19a9e54330b9689b074198e756fcdac2b789b290c7737e7560cee3c5ac7a555b37fc5fe51d6a0fb1d2e03a1c435ae51fa3ecc583556d18fea0abe248dc27b2892983626f85ff6629687f5b3d1fec6963cf5e6fc66fd60ccaee8a3d319db0bbefdabc68b9cb9c17e3e55fe432fba11c8cdde1c93d83319f)
(pk 9 29 0x1b25495be9bf1e752d6245b2748d84db88ad555e7ac22d97a197f29e85c14eb7f3104e63f5ad6b43f7f31d53b0be62be8a7635a1fc7d8eecc2732bab08875b00a47c47a5a0e75cf9940cc747f7637b402bfcb60296e6556eaf90340fda85f5f4c4eadb8e6c838374279caa1adc9d53e42cdcb25c19b4b631f262f2dff48f23facdd3b6f85f3bf092a5b6d255b9f207f1e6dc6240a65be98969b6b64388b88ba1aeb7a326d1d83cb8244bcad69f51d5b4ad7802f95f6479b194b3cf7c2eb7b889e875981c996b578c66fc72224307d456147d9d4c50b0194db753e3a8e25bf70ab6195f5558bc4751b317ea8ef496367a4f3c8696cef170fd57daa596a37080cf24c7f2d92f067a0a16f6954083dc816f23b90a4337eb7bbcd9d5fd8aa756c4c06dae31e660d814cbdeb36d42cdf2d1956ced2cfe25c66f485fe96a4f0cd8b0607af832cbfb))))
(br 156
(br 134
(br 72
(br 106
(pk 8 28 0x574f73681d4b1ca4dc32ba3d9204d50aeadf1d16dbc02fdcb31d2c801635385dc2ba2df324a00613c499e413df3381e312bb4f3bedb6e9fb07986a5df538478c84f307d7c995380aa59761bb05772e787a1ffa14ea92c8835ec6d34aeb0b0bba74f4c5a3aa7bf4ce6d90b6fbd30e18bcaa9b6afb741d68ebd286b48a058a95f1738dec873cb134aa83ff49ab412908259d1a73ce25922a167f69e09efb04ef9fbe7792284a32896a78bbeaf968d89b8ca709c3cef9655b3f73c7d31d67059ef9dcca62af8d83c2ecf6fc5a010f03c9b3dc74f2ddac4ce8e9c7cb8cf4e31383a3b79fdff8f47a5aaa231b7edff18e1f20f0df5147b6112dbd9e04b2f18df1df96717d34e54d6137f474db1c4f41fe4db33ade77e8d63db3ceee763ecdc2361fd10d49443f58f)
(pk 8 31 0x2e4525de85bd2a399d3ab5a944abe5a5adfa924beda369b81328440f8c439643ca9114870e94f1655f457be54a88ec9f1caa83b94429a0907ad445c6fd053cffca92be4f74dd5ab2a6cc9fadd54f989626f352f535cbfedc8096945baf74cbd03cd4dd21d9ecab32d7154b4fa8b5243ec93ed721672e516e5ff04ca80cfe47f9eb556c0677941243bd1ecd79d4a8e77e0f6e4a2358f27c4f8489a578db977cef375d84577d2af343b729f01aae5078e6a7b8b7222969579e5caeea27b4a26f0ef307de93b4cbd5deb57ece654e5c42d92a7ddd6a50e777086976216c9840cf30e798790ef47aa22cb72a7b1))
(br 60
(pk 8 19 0x23e4720967fecdf79a64072933fac28738931e72eaf9befd6208588b8cf870783e218f6e5f57c4dcfd27e8b5888b2ee8c55f11018ae81fe947e8e8c45751e09d9c7b37e5bbb04e7f8daa90d9ea716764cb8d28d136b0dd144cf2590b32c7ac61db2f32bffb00c4c429d1646c465a891cda987747ac22d82f94af9b18b2da86e696a3512cbb42a38133c2207c63c9767cca02267ad97a51285997f6b5619529dfea49a26f24332e442de7868293d8eff564bdf)
(pk 9 31 0x16a02bbd358a24e695dd1336c95a97a43d53bbe2344b11b4ae5ce331a7b3ca30c6d72a9cfe2e40ca932f9a9e7a5a7f719cddecf4ac2c037e878fd26ab7df650dbb0b95f2bb46d0895dda9598479e9ce04e301b7c07477df7e84fba8f0d0b3b936d5dc0667d3e94d08ec1402f23b989bf714d1dbd3769e31c2f49fa06a9a32d62499d91df5fa503f4e7a5952873c997f28dbe7267b083c31f49b6696d6e41e0305e36a9797eb0b668c12a5fd86f8745741f2bbecbd4fe59d481df2cf2d41e72951532b5f4e751073a107405a35a9178d9cde977bbe6fb72ff80a1e6d9fad947a4747253d4b739729dfb4f0b34b0e0494a3612a565d93f252c9c4b6d50a3d86fd612dd76d7d9946d0c036725da9533e3dcaefedff0152c3c340954abe7b8866d9d3e0f06c269443ff874f76d806cacf7bb999e65e2fd64ec265ea41e43dd0b2a2078e64d2d39d2b4f0b201f78854f3b1171917ad6fdafaeb2d4cad48625bb05297cc052afd0173fbe4a84e43d4969d83ca9397b47)))
(br 146
(br 78
(br 145
(br 123
(pk 8 20 0xc37ffb9d22e42e8bc1f1b70ae970e72eee49b109fe1a431682fa45a051db71655f40cef02fec2df4ae73ce43070e4ef4bee8df4fbf617492e83ff7711c9df817640281da8cc764dc5c6f65fcc268dc9738d14e37d5a89716c5c866fae704f25e68fa78ed1e12e57d8ce4138d8ba9e3cfc48693fa53d1eb521bbe5743de184bab9130330c0ae3bb4628c1d16d976eacc1f86b05ff43de183bfb9c96fd0ae721b65c5b74fd294f95)
(br 121
(pk 5 12 0x2617d75192f2b2e57db2458e8b586ca0625e50f9fb9f53c51cbe3)
(pk 9 26 0x1ee1761b6895d23a6cd7715d0ae8a4b33d8c3a32257cc5edbb5c17c251376b9ede0efeedad73ceb9db7219a17b9ec22b64e4179a0e7f5341d02b9bf88e3fa1381f861a0eab67ebb77d661ecd9473ccf9f1985bc3a03a2f5dc07fbff75ac44d93cea0f3c863fd5dd4bb72940efba178fb8ba95c749ef4516d28cd4e9f1121b3cae87f898bbf5b63ecf7328bfec725f728a9ecf1fc912eae47f9d95c81cb5b5f7e437e804bfc0e11de3464d7eee7369de18e4a9ff705efdb3d4aea32b93dc25120a17d3fb780eb4f79ac30163d3efd23dd86f5725152768b527368f74a77bdfac53ab91be8c3f3b221e03aef1720fb8bd3eed0accf39cc4539d371bdb225f3c4bfec86b9d246925465721a435ce9bb3d4e223f7789383eef6788a6eff1bea4016dee2c349218f7eeb68547de0e86b64a3220a83e9b82f52da818679ef24db686c1412b9dc497d4e7e0f85f4b03b0c4211b3c6f89a5ce78ee7e11d3834e95ce0f9b70cefa76596f6353c4217dfe799fb2d284ddd24df8685d359e17d1e6310a9621b7ad46d4faf82ef37eeb94f0d4b4f933bd93b292ea3548bab9cd28f03b0d253afd6d031ee4d4a031ee7f35468f61bf40e4fed089b5fe112eb274fcb0f87)))
(br 173
(pk 7 29 0xe3a52d0b9440a87174d21ef738c8b42079fad552a7884edb476bd9bf7121ede22171bc2ed7ca35a57ceda6a9e020e71a1fbc76a78050e2db2768525461e4c04741d875ab8c06bc0f9f00b7f9bf24e9bb2736d7d4a43495a83ca902ade51fb460f38f9fec632bfc621711349074ca0a9f951fe76cf1f83f0cfd6d33)
(br 187
(pk 8 24 0x784d2f9ed75f5b44382e68ef8d5e3d35fa910f9e0a710a4a28fca67944887bd089cfb20299f5f656ca9ee3ba0f81198060182bf59703e044bec9963d0d6514dd5f2cd96a7bc0353d4a6f11eca726371b755e3313528b6efd189721c3a439c82f115184e529bcf3a1ac775f54fb9c626ef993f4e396542659e790f4507c76dba07816d71afa12e07bd1e38d2d7c0752e54c9fb950ee3ca5ca8749a317b34b6abc1ccf875f5451fbbee3fd17dcf57f58cc24ca23e944ddb6b8c266c26dd247a1407e203c90d8101da48f07eb91f4ae330dea319a1fbc760757b3c14870780da947fb26fda4577482f4e82595d72bd9273483e22da5a335aabd0e0b9b031c75f992d5fb9573)
(pk 8 27 0x1298dd8dfbdd2e1cc912f1e135a518103d3ea309d2595c63301edb0efda8c66e3030101ecce3cf2ceb625d68355b368396c7f10973bda92ad969b6bc678607899da1ac0de205a12bfdeaf53ddf02ee99e05a3c77eeb31d271220557f99c41c9dc2137abe97598ee7e64034f88a9e873f6e6efca85b1f522dfd21d86a94902e552bf44201d7813fb77d5b4fe7b68a3cb7d1350f94efbca5438beeb2d33d4a4d6d8751bf442eb2d3b0f32a1f5c6d5f52e3f57a9dae3a7cc0a5dbf7740177b47bb9933d3f2a3369))))
(br 96
(br 94
(pk 9 30 0x47bd2723f4e58d5b6d64e91cdcf95776e8de4cfed85dddf223a6185c1de2ec63b9fdc664de4cea840ae5b77caee574c30a96b050ee0ae1163c37a886f0f27cd4051ac3b6402b0c0c5d00c5c992ba65af1153d3e35f48e4a15d11d6e76e134d01a5bbcfead911d029e935791a23cd53202a516e5b771ce351b6e8ccff4cb0bba3dfba0d86d9bdfa94990fa5efabd5b1b62b5c2f824a76991fa37397c249a3403a0c5ca52e46dc5de99f1f40f350d61c6debbad60a7a4073d932aee6f1ff23ab615d3663068be0d3f2d7e40f350e815db23796bd1d7a463a56b903c17829fc33c8066f8f17bf2ba8dde6994fb0de5b2d50a4536fa3a05737857e952d98ee96c87bd2dbbf63691de69916f7ea088d2abdb4ec17997a4de07414373e4f9df058721c1e6a245317d2b8abce6c538c3a640f3556c35634f82ffb1a07a1dde05347667c912548e7d17b17d2c0ada369af20aa7c8332af6b8d50e42038064d3efdbcd32daad8d8cd5e68ef9b32bc2e9fc3a53eee224a21cc6e57445e36c61b9914f0ae344139b5bcc6afdc9)
(br 190
(pk 6 27 0x19f1e7669078cdb44cfc069f23c840b77d7d5798cb5a3d45fa77bd25101a1c142df11a85b0e9bf1fd0e99529bf67bbc1d1a9baa3b93f70d24b7)
(pk 9 37 0x14b5f1bdc6269bb7406b5a92d724a5afbc8f2b21c4a1dc2b9ba99528b8067381f1146a925edbf2d7c57d90c5b045f307d33f74c60319daced8a4b3be3104040672f34fa1c14cbb50afb798f3750d5ffa0eddfbcdac0a39c30f3fdb5874c305e3f7208705392ba8f4e777bcc2516c1d61a6e7b0853929552260f6e6d61cc384a03479bf71075246a63a795223e1ce41d77b88d533e923cb5eea88726315ba4a97702d23a7383a6fd8654a88d52486e3b25b8e20b81e0662022316e0a873774b0fa0f1b77c1c14ad6d053e58a3fdb5e788cc03afb58dec3fd3727b0b7396eaa5b2dc96abc6e9e01a88d4f2232a4c9f2b6b88dec31f3857dca9e772deb717d8dbf6af8d47dcac64133718c50e2db698de43f790fac673438c66db46f57c470467fa4bb9ec3eb2b88f6571e4ddb2e2051cbd251e5fa321d37017998ca201e8702e5da3ac3fd03a6b68ee3da456a8523824dfb97c0358c95e915d1bc39a7af7f461c88a9ce0db6b3961fe8572a523a5dc6a4337ef2e5f28ec873b9716b90cbd3ff525df7902b8816517a4565b8d)))
(br 72
(br 106
(pk 9 32 0x392b2ec60b9d34fb48a62f48e8ad24a353ce02a1d2cc41ea7b5f967b15c679333ce431f7f5c4e337111ec01cc9fe6db55eeb2d4b311fb8c1e3a59e3e96e3d8967fadcba5e47beffe8896cf737915110babc06332ba0965b31a4f7ed6264ae9bd5ba79df3dd8c4518c0337c6f04fbd48663551259d8fc1ee321ebc0e3604f6bf23d82b8de1d16ba72de232d5154ae65c2f6c65bdaff54f56e09fa83e4cb8a0a8c66f992d43c6d834a31cb2bdb5892db4ec2e367ed78aea169a26caf9e1ce476954e888453cecf1b7192c3c7b57810e5c482af2de18f73dd2456f25bb58d45747b492945866fc6f5928e7720077db79e4fd4f7588446fd1ecc4094175879e59768833568ca12f9d8ada3f51403faec419d361b3be332a0d6d0b269986c1ea719bfc78fd139454f77c6fdd)
(pk 9 42 0x1454f937a52c1245e36078724ebe9682b8adde9a3907df7f1b88dc0dae46b96f93f0b08a0df0e49c427f5ac1f0aab6fd837f153a7d5e073b16b82af5381cdf175f432f814ae4e7d23d21324ff324fa67acf496b997ed3f5f1040d242eafab696af71bbdae6622264ec05fb7babc1433012d72a22a79bf5f1bc1fba43a9c033907c3b7452d11758cd5b108451bc030abf71e6202f77a56be826557e3c687bc25e9254886f032379f3bd89fc57d45a74fc387b3bc6fc3a563d7390f2c03ba77b74840903499b8fe8753d6bb908fa2a7c17abe942f775ad0b56c93bbc0ed78dc66f4bac45c95ba7f1c8defd9bfef52652573c2dd1f041eeb1167a5b5c05d8da683a37abcc70c0aefbf92dddf4909cf7634dc6f0755f6198ad6a228bee9aaf0475f39fe333dc89eefe09679a8cfd0a1ce2e41f4fa1dd2534b72f7727e8a108cc0c3943fb883ef243943f10e5cc779d36e5241f4fcc839838662350fa8aca872f79621ce5fc1779c31fba8b7539c1dd90a2b06b56d5f77da1e4adc8455ad5237fb884f3bf4b55ec1cea5742cdf67ae761a3c6a3328b4f1175ad43781314a83a51cb8e36b2bf9ea76bb652a6f83ab375888d58651a5))
(br 105
(pk 3 2 0x95178749)
(br 48
(pk 8 35 0x83328707abe0fa837ec57c3fa4dd3795dc0a85a1de71aa1fda9e947fa9c2b866c3795147d074a7f16840a036fa4fb87b8283e37c14d6ba1d2848679c5d7598a94e59e95256d446bcf653981237175ec1e3a50b77dba2104dac1f08664e68f506435ce35493ce9422e80ad441a54bfdbad9e953f8e772133059e7f4a98dad0e91d6a1cb96b51113882705578f65b9448a9ca943965fdc517bbacfe0647911469e02f7c8f77fd26e4a2e5f378953791ea2cbb7466af08ad1dc3a3)
(br 54
(br 115
(pk 7 20 0x10b5781de493a246f79a8ae2af8134b820ff703abc46e4bea3f7f237d387f3785a8a0522f038ae8dedc824f3a8ca3028ba72367f07ea56a1df1a7af01fe822fba9f46aeea90d28e540b1bd66c34e71cec8df07bd3738efa5f59927108e4686948269d0573d288fe2f710989e7549fb6a71092a73c64aaf02ca77b8295366dc93a1b739b38797)
(pk 9 33 0xe3038cc08dab69b9b57d2d56c6c0e330153cca16029330f28df014dd4f3b77879ae99411bd4f1a2b60a6bfebcceecca77157c73390bb0e08e97105e9e0fa9c055af7757c4e64af87882f4cc83805820fbbcba53b283e161068376e362ade79deeeda360f2d4b42c840992334d6bfb805cb5e11256183eaee1b054edd77de7dc1e7bd7cda6665fd241a0d352573b3c0a6b8240abff6294935f48505493b14b48341a683e1d272734920e537c6f9bc0c174056fa8a85a4fb8135f07bf9fb017f54f2a57cdb05aef37a5974dc83b2260f2bf4fb50dfa551311e429fd066af2ded01cc5d8d8980a0394d0819fbb91c72a4ae53cd880c0b1e6b9ae0119a9dae0b1de2a9d0263cd28236adaccc4e4fef737ea44dc0d6aada16ca3251b28b75e6cb8e4c415f718d9ce5ff45ec5f644dba0aab604e28c6c46679ca790332fa47faf3d34f991bac54f48eabe9577cb736797c64a5102fec3fede369571811c7fa9d310f00704fef241f700c9a54a2cbb9073976cd280e5bd5f0ba5609441ef48720a2119a6907896fcaadb68ca725627728b6823bb2eda07908fc363f6d62b3c1ffa6d33f229ee34ac17f8fa3))
(pk 8 23 0x23fb5251953e4f4d983a3520e19e5dfc788757c063d2c257d096e1dddf952c41f00f252a54532721a18f21a8d2d23a2bab56e54e03525b4e712eec612a49515578880abe8716dcbefd1cb9874cf230e5df7251909dfb97e3d66af82b973e84a26f186a29e78f147d291c4c2731af65bf1012b7f13926f91bc6a2b4ac7b0d156791e18e3ff46c4296cf6e4e994422abc57495a923c6a73a272e5485b1f5b57d0b635fa05abb84574946a0eb89dfc79cc8f5b98c87c31ca73ec87b28acde699685b239dd)))))))
(br 106
(br 158
(pk 9 30 0x9537c780bb91e4a9bd76cee4348e0577dba116ef129fdcdff5c84e4c9e40d346ffe0dee28f3bfd1df523c3a019ae51502a3d7d7583c7ac4df32816790694e4f247bb10e120b3ccca5019e6c52cd7247e130cc8ceec47bd0f67aa8dfe83a6574d9411ca35a563c2972f88a1d32eb779cc178eea70efb979678aea55fb8f2fb550b97d1537bbe1d34a8ee79e2e5f678aea4e5cdb86f5a80c45fb1cee7474e3baf49de01b68cc7e12afaaf988e46b1edd23c88f1790bbecb9bea2193ee7f4459b872053be19a09c88b3c8668eb8bbf013bef7051d9880817cffc231ec5205ce64740e4aea5544297e8a3e5ef1516a257948eb6e79d1d4a8cc333ccee0aafe9e72705c840a72e799e6db2052f3b72f7fd80619a23a82cb9e6546f43b666f1e328f417fe02947c8527e9ec1ee68cdb5ba5b3288cf5fff7d376b94b8adb16d3b1596afa3f7965deeaaefb3ebc0e73e6892720f0a7280642ad89defed00b051eec09c0de82e6f610e6644790dff82019c8888c6c6f5a43f98058248fc4ed76cc286858d80af7f40f6561a520b6b2ca80814ed3d11bcdde3791bfeb15853aa51101333bced1eafb28fa36858087d5f47)
(br 154
(pk 8 32 0x6f3b47f19fb038a3adf2cdfa2bb71fa07969738c0ebd9bf15adc2df2c834555f529bfb5bcdff311be16b3adfc7ded90398c6f9948a4c8fd4700e45117a4e6424cb137eaa48e34960777d3a73a7034de97760df331e08d4710cc9b0b4d96e7fe3e560a1635104cef737e1add3fad16c5601feade8f0fa6d5f119c408d43c47a7467efaac14b3179808d6b64c87b0f6ba5bc858a1f95ab66fc342dce98aaa3c6e69df01e97339fcf79606be98bcd7b03aaa952a354c8d930b6083dfa991a9da160262f40f8703c0e2baf35296e995ec6dd2a1d0388a819c92f04fd021c80b100cfd0f7998910e59f0e7bf7c6b240396bbeaae3cfaf)
(br 170
(br 166
(pk 8 20 0x6782aac3b69543dc672ff12172a439bc07511db8b6b1277dc0535009981776aae362b8cc807f771cbd25a86b549890c0532b9c64ab5028192c760fca6d823303c9814dafc81ee9876aadb83b2adec56d2d6117be96d6f77fc869d6289933c6e2222de1c6a03818b61677999c40989c6f707aa46f1afa40f7a405fabdbcab6073bcf9f6791fe0707918698cec13fe96b9915fb5b72f490dc56e7111554c9476f37)
(pk 9 28 0x36e3179ec0ac60289d4a43082b757c662325c2505dc7b2146a20edc62331fd040c04e423634e86825739f25afd54704a5a35b7828a34bff1cd7d84a486afb3c446f1edb54a3991d14a060556cc6cf07a8e061775cbd466995edc6b7bbc04c4975c5e0508bff0e729e95509b7d1d5f62d23e22496fb148ca960641ff9fc4d0b2d7988bc0160a4cc823ac542ffe96f37ed5eaa9d76afa946a870150e3500e743c5a6fa1d5f52a8e440329504e523a230b8526355578380ae6e7d2b596b76b75796a451a5507f82bc8fdff82075f7e79c3dd6061cb6c2e01dd9bd5f20d28cd0b7980f5e87492946f85d2c9743a9de6ad8fd6f820542d5ee37a8cc881e6a2520b6abdea429be212375a3328e4d0b32839de1e46f0ef357cf322113681bbe9433352dfb8dbabe172da74edeae3288a38cc22edc14df79d481acb3fa5674277fdb57d21988144667b4bd47eb7af61ee3dbb4c8c76ade2dcfc07874a908ff7bad218525ec9924503a3888c61ce6cf2f63db19fb0f052deff8970dba3a5fb81420ed6ec76c429128a931da850f6beade0f1fd508bd6f1c100704851a998afcbc516b3d6faffd))
(br 176
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 174
(pk 9 23 0xf9dc52a3ebf43e8d917ad0be656f92bd66df352808d47635414d110f1e7680c6f0cfb7ce1ca9209bc061a430de7d00cecda6bf6a82e22f337c4a2d2100c83e6ada166fb08d9db1abe9501b16abfe1a53b18e4df0e5d957ccaa699a793f1b7bdae99beffa754ef33c5e2d82ee4a8077d9daf6b78fde77d05b87361f9a831ede9e973c2660f933195faeb9516fbeb15fb1feb466aa36065152a55366f88dfa3f2d56f3c0bcc8153a2b9be8ee2355650d22f7621169dffa5119b6ee2cf54d7c4de642ea9f30ed9f96947fad4b4f403a5764e2156c6c8bc749bef357c884442b3c0dde73758d8a281baed4df798795b03c61bdb4fd823a06ad8efcf664e7d0d57c4603fa85642039e60fe80f54f337d54443c05dd8c66c42df9ead834ff2995d87e4233ce33671bf66fa9e8a5d3dba654af7ca0f1080fe3775477fa7132f196ccf1fe3403ca25702abef31c58e1caaca3f57f270fd1795f01ca974dc50ed20f8201b287c2a60df7b46747)
(pk 9 26 0x297109db787e39ea55a9c4e42eef01e54c4072a6584073b779954a76efcf56de4b496c52a99823b01ce7dcf25bffe0f0d61713f089b62905e872029d0838aed168f77635cec28a90d0b0d9677b1295973c0f023620cb4b81984cf389ebfe1cfdb162b68b40c7987f7329b01a92592fdc04f4cc219041f3b2c1d028ec1cbd89db703ce402e12f7b426f2e0bb5542c04da66077f872d2f2078688cb4046a1281d6f6292cccb63616de90f9ffa00f2d3a37a35bf44e09da1665624dff6ff97df25a02995bc6c7ec53d0f801f7abf05ff0b81552cf111bcec1e02553625dbd856a1a3f016790f28e33abeaf6050beaf9eb289a646fcd86d4439f7ba67eb3d841f41553b4e9eaf646454b41efd417a554a276cfdbbcc7bbb6e37f7d299e3602c10195e3)))))))
(br 98
(br 174
(pk 8 26 0x2b65a177a4df75ad56b106fd96f2236955bc340b0babf9e03eb9b22fb0bdcdfcaa7955da0e521acc0a058fa9f2d7137dd6f4825ee393bdb8eff442793f1c79442c2766dc1c469a42bacb5fa04f236ca6f85f5bf687910c1d7b59b8b5d5bd3edb942cf3c0bbbfe0b153a7ac2554136ad88d9c4233fc884561a3d8fae28fb3fc2522f3f7ec3821e5678e92a83b8d6ad0bf6ce7f7915d04bf7ccdac4cf5533)
(br 178
(pk 5 14 0x12eba42512e25ce499b87316c9bf6e6d61f62af4b272d9e9f736e4435fb)
(br 125
(pk 5 13 0x43e53b073bb995e7654f7ed9dde2ba8a90fae334d)
(br 109
(pk 7 22 0xd5efceeeaeea7bbe9728b42d96735d9eadb8c12f48eddfd72d7ebfc12c2967ada3371b3ccf36ced0d1c6d3d19f5e1cf7b331c35882970e7ae304b65e909cae86fb5797ec3ffd276fd718b6efb4337)
(pk 9 28 0x6cf18fdef4ac11ebf50b872de0e71bb37422972b7075c57f8cf4d726040343bbee3553b0d6b80a1627b91244d150d56c6f820eaa85ca2afb5dd7ee25e508c5204df03b5fbd8e9e715fe2f4ee805af916d12db61dba33719efe805877608e56ebf43be0aeccb556f2d116eafa9d0736fc79e35dc6db80f9f5f65d0a7c87028066ecf366b9c49bd6d437fec7a84f8f886302bfe1d3e36da2db43b26bb8e9e25daecf7f288effd09a5b156fefb8d669b8ffcf039ae07ca38d96be4ba095ffd8296f6cb289da88226ff028b78e9479f26eca2dda6c0a5fe7f07cf5fa2a86ab67ae2ff08f7dfa1183d7c970e43c14f8abc66db938ecb1ca8e36514802891990c0ac6fd03b089a0b6564a9f953f469d92af4cf871ae76f91be17608418fd7b9623ee1b0ef2adfc63ff3c3584667ac3bf65ad47552186a9e229f63780b6a77cdcb57efd202bdde8057a44dffc51304431b5abdd841c4bbbe7ccf038d9da1cf42d868529f69bbdf2b6f90367)))))
(pk 9 30 0x76032dffabca23526eb8520196bbd24729f62defabc660741fd7632948064ba77bf4a6b9aef4889df03826bb67cdfb472093fae22f30e0673fdf4385a510343bdde08a3a8911ff9f319475dba52fef100c6b900d0eefdadfb578db19b7b2503aa292548a56159b7e2a38df1e0ef8fbdfabda160707c44f52d255f79897872581dbe2ea8a9acb83e26bd9e738c6d2e7a39a55f5d6f48761a0eff9bf1fadee34d3d132de3f117fc1f3a920601d2606a5892a807d1db6ef8f38753e3eaa92ff6a7034957d694abdbd207f31e9e322f5771f52c4b9bc7292f357d4471ee776081e831e36e7fbcd12e2bd9179f8da4bf534e3af82e4bf7c5a5d3d2f4e39f758b4995f85941c781e64378e97ed5f3b1747e7ae312eb40a879dfdbbade91fe44df4fa3dfbae134d3527d0f5f4f35c66873760e1)))))
(br 96
(br 146
(br 174
(br 106
(pk 8 28 0x283da0713c04776f65c777b4d5cec510aa4fd531fab6330ce0e6c7e76859178ace8b156aa96dcb44a42a1d8605e0b146ac34ed7d5b7ed359e531080c069e0fd9f8c38cdefd8eeff7963a71f157cc5e635086643f7671a2f3f74f01f278159779bcaa477050e02e7808d4d8ed1ac06bd838764f68e8efebbba931fb7509bb087c84d69d11ff5b0cdc6670134a09d12d36353129bf58c0f80b0e9b98b0c297998bd938de0161de682cf3a94d5b5f6c603e5bde4d33aa8382531bcae44c56fd81ab63f172831cd7c22fdbd3cad824aa7b3cdb959a813d74dfb68fa533fdc56b418fe646fcea0f988de17a9283278206b24eafab6ec05dc88b653caf6e12913d320461871cf7d774190e06db9a40e0a6685bcf099a82e0f9d6a45f45c7d3a23f02a69d53a3557c5626a78b604de5)
(br 94
(pk 8 26 0x195b4ca5376413bba1d34d9351790fae351196637e719be434ed4e45e4c2571d937ed9c6741a78ec4c6ce888c42e2716753dfa9a530720d6c361fbb2997da7b5d860d934d3309a6adc83b43fcfd4f671e40ccefdbf4b7e3f771d862ede2f29a9f2cc889fdae33118996e0cc381f216d26414179afd2fb4f3ce191ba64d55b391bf940d8a9d10bf47e23759954cb41556c5f5d9d53442e262ca4c0303a160fbf4938882f53c420a824d98bb4cef5003269afd53f92988325b34fbd91099c399c8ae88a51118721d3e7f1083e5353f5c6d82d73bc32099821f3c6147190a9be49dcbeb58370cd0b37c1799dcbfa3ae305731619bf6ea5)
(br 113
(pk 0 0 0x0)
(br 78
(pk 8 23 0x19c0817f9b78fb364647e0335d04853881e7807f652f989ebd93039050cae70137c41884fcea6c276a01c55fac32990fb4679379bbd5b412987faeda66417ed6f57cff29f73cc9dee2d94107c41adeadb5c4477b74d09ffb54bcd1522f57d4bc65075f67bbc6f6e21ce51d694d15f8782439bc6cfa436063228eb87797057b586d9e7bbb6eafb656f13876bcfb1b73965de9a927d91bf78103e4f27eb677fecc34bb95f65fa51d9ff321eee1d1113e1fcc875f5de82a50b89ef34cdae5019efdb8de6704ae71349f672a7b2e3782b9c9788176e13b9ce2b9dbf0e5136e391b04ae70dc8716f375f065a4ce51a93bc17ca37abe045ce6ff31d80c826d66beb28dedc86f42d5f0dd6a33b28be67f9b693cca6ba26ee9426f39907)
(pk 8 33 0x35c9b85710adedbb7826d353a9382f37c07a715bf6bea2c3891d02615e1ed75f4df23252bef3d509949bec8bb2eaee1726cc3ee4a26553bccae9b7d1d07bafb6bf4e4af86e42cdf311319194648821d907d5f02038196ce587150994ac19f32884d95e62b48e84ce4a2e32b95770fbf60ddd79e02bc3828109c9d57d5efcd1d1965d3ee1db96c9442efdad5e74f0140c32f9cbe6dc4533a7c73b2cba24df87397cdee332fae08a574032257d442e057ed6aa7fa40fe1c9382f758649afafd2bfe4c5b5e6b57f)))))
(br 180
(br 104
(pk 7 20 0x3fbfdae6415fbdae0201e79dfe7ba6543374d4f7744d7219c522633ad63d90d229cabc88e9d10cbde8cb5d48576bba1c0b8ca15c0ba33a272a90cb18996757816fd7ba7ccbc380cf7631ae511d548f7b7167ba340afea51)
(br 94
(pk 8 27 0x11ce5ac0ce23b378d72c41e0433211d59b50917a5c127dcfb5c5ce245fa057efa1c826309b6e0ae799a4ff04f134dd9ba469908b66b92144f77c3b20c42b4c17dbb14fe5ada06019100b0313d3e3900f50b64e8cd7e81a390475df1bda85ba510693c0caeefd0d9907365b787a0c18a1f75a0d069971cedd5bdae2bace1b78ddd80e44cbe2b10bf4d435af3be672be70954e0f313b1981cf9ed601f5ca2eed757bbe354d7e99d9396b4d57c383740ebb8cdde0dc6f00e7db6e6371ce35438c776e836c8c842afa0f175d6d76ba36439fa94a59d93145880e1d27d83bb21f8cc6d0e711758afcc196707619269fbdade2b1ece8b8bf4cedb321307a7dfa6a1ab6e211d8b80ebfddcb582f0415d5e356bbcd462b3dde1ce890e03d9c3)
(pk 8 28 0x2faa2ce1d80c2d80d4dacd7205ce89b28d18e8874b3191b36be5f77c8600c328728e830e6be6eccb6f6b016bb3e50e4d4420ddac32215146a9f9a10864e8d7801f039eb8bca292544a7cfe6e8c9bbe687b58cf2ee1c9083954dadbba6b5c523526592867ce76c8cbbcb69a517cf6b617735c9661d02bcbb8c56d5ce859255c5e7790afb149d11c8d7721c9ec2a40e5328196b8712d46e7017150a2727b21c64b30bd78e8cc84cce6a51864b6c6007662dac952ee7447bdd455353e63e22bee23b83d04fedcb2777b8c66ddb5fe8b580de6a3dd3a29f0072a0abce8b5dfb79b6ec9c6bb23d96b51438e576d1535ce1917764ec531a471dc5b218ac5752eee36ba689abdc4dd3d8d)))
(br 186
(br 177
(pk 5 15 0x7a4bddd668a8896f361353e949f021fe786459e5ef94f9a0dd9d7932355b86d47a9)
(br 94
(pk 8 25 0x188b8fe6885c60fc0c9b5d2daa11d89b894d3ea7e500f838761c00c9e2ffb3adaea2f01250f051dbbf3241361883e875bddeeb111b7ea68398d3e26a1ccb04df7783afa5352b98bf56f1fb8cfe06b5864a9ab7a9e363f71b5dd6f34b7e86e7ff7242607f100c84dea529e5f60930d82f8183b5cc6f57996f6241b334a58b86e2a4b07c3806531b4fc907e4e645280e6fec1f997c99dbac1f4c98fbe4d5396e767d00c91d2665f07d24c40eb7a59da2a9931f103c17ddc21c1dd8896a5a6bf54f3fb5cd44381d6f46e0fbbf34829a6c0353c442f8fdea3e9fc0aa6b36bb29697b34bba47d02bd4fee2fd96a583dd8350f9f7f81217af)
(pk 8 27 0x744038dba3945740a7f62ade1eff45b6bb8cdc8f75e9a8a898b3360324907be76369a278393e4cb5c543232f828f33627326e96c6505bae45b4540f4a4c80fdffda384127a668e13c15c852d5e21728777dd2651f65e909ec67e8af1b6579a0d1c9e91c373d20dade3ba1cdffa7fb58972380e48d42d4ef4757b5d5f7a44f6ca080b873f6640f63798d4864d7f1920894a3d4d3c0dd27d7442115a850e049764b4ed2c15c3c17dd26f58076a6bdce65f07de6a54c800f7bccec376c8f6dd0583a481e1da3f104f364374e759abe054954d1cc4d43ba54958d544fd5abcd5e7f0948fdaee3514127440aa78f6b7)))
(br 78
(pk 8 25 0x5bfecf6ade65020e6d9d6280583df4429604a0f4a5aa78fc03b3a598c42d74ed4f537599665aee34f8ce1dba780c9f82d2ff6be83f017fbad322d917b14847b2fa3f0c84a9675529d8ff876bb176e921bcb79c8ce2a150bb8fd4aecbe1be247b5f66545e2d19249debaeb0c7fb2da47e27ecff5985d2c4276019dc16b83aa5f732ade21492d4b043c5d839de53e1de6b354b5ed4996f2de0b065d969eeeab565c86510fcd2e88e8d9967b427738f7cb2442410fd7d5ec42636781c6573abe5ab7a4d3cd8a6d729e69378620e529eed5222cf6b899fb33ad87ec98d84a7c85656180c0919af)
(br 98
(pk 6 21 0x10e2da242e3b02378451ece883ab6d77199e76ca624c744244210d78d7b59980792ca0657e2a49a794f19)
(br 106
(pk 8 26 0x174910afaf3129b56c661c98cc9b7b2518e494633503c5b95d8abf63b070ae958921da78665bc399602c631d7c2281c5b0592dd10de0de4c0e72cbb8f88259b87385dc19296c6f65dba1157390c05c4f771c95d190e401dce53f6eef7bb84604161c95ab63303293ee635b8675ef30e43a2dafbb59eee0cc3b652382b8e5323561772bee72180a4ee43fd8c44a6b51187e6c46fee36231f96a58c60f2657f8c03821acc9c8dbf192508c6c6b9e7bb89bca78c4de5b0c49d6c6631af1d8068276a25b8b7cf57a666ece064aeb271ed2dc4253a2f7c3)
(pk 8 30 0x31cb0dc491cbd80cc5fb0fb281fc31b4530417712d87107678a9d135da795fdb98639212cd86336b0c303b59a52c7b7121a95152b0de67b287c66046aeb19e646704a65b30bf2ee58ad779911d4bb8de0fa1da3a62864adcfbb875b52585ddba320bd7718910dece7bbcf8334f2d94f02e6f53db96e96e4736e339b396186c030678988574ffb74b22f7ed3221f5e48d49b0c4fc936ea699799d8652d04935b0772b19120300f1bd9bf64f90b5c1e7ed89eee4fb39d93ddfcc6f04ddd294b862f6231f9694d6f6d62818c59d4f6bb0e48335bb58993f936bb6ab68a8894a033667ee454091081999db93e6bee71dac2bab5e1996d487030245b07af)))))))
(br 106
(br 174
(br 143
(pk 8 30 0x7e213f378e7d0dfc4ffdbc34e2ce5774a3a8abb993179179feb521b6e9aa783706a9e86fa9072ecf43731d2fb3d84364a9bd8552826dc8352ef02f98fa6f954f3bb56dee3fce44f2816f3d85de9b8e56b2bf7b46ecbbfe4d4f1b2d5f4b5b49515029cdfa4be041be6499af8fa42b8a68ccb5fa9b8ec6cdf19973f98155b3fcfeb5774e3b474057a13c8486aadbb0b3d524183f0d98cee77e3ff886c162b0d07d36ce26e6da4a338dffc9a9eb786f7a4be4ab3cb78d33e50b4987d27b3cfe17d1775bdc5d8ec1b94830e5373d13c5bfb0faca3933ffc0b04ca0599cfec57bbf4460d53e69d9945f05deb0c54133667fedb75a9fd6f10695454cc0c2d40efa825a5527ab6c265765a8be45e3337de6af91)
(br 141
(pk 7 21 0x3e3182f48385fb3d334532d6330eaab6260df04d95406620212d484f3c011bc330d896a698cce266181f903132999c85075c46ac557d4eb7a8356c364405e482f535856a4f)
(br 133
(pk 8 27 0xc0e1f46c98baf3539e2f57c07136731b155b298b69d53de43f3ca16db31d0c0c03aa914ea36cfcdaa4365420bca82e6f82b897d81d16e56be1fd386ddb66fcc951b2b0d98c690e1fdf6362ea756f83943f23736437aab63796e18cef504751ad863f0d1b57ca6f330d0f944dd9b4c7769d7929a9e6196d57f46732ffc8dcdab6da27a9e78bcb416f29cd4f46e72c37e9a8691103715537c95af8837a968df53c6f7ec06267ef31aade213fbf4a7341376225353d3a9afd796181)
(pk 8 26 0xe7feda12b14fef3be8ed17b65e85206b15f5feb57ecc3389ec391bf4fd5f7c8ed682d77b41c7b35541f58a1db4775f612d7b8c61736318d96d483af2638395373a1cc40ef73eafa5f45c54e3f99b5e8b6cb8251ca8ebeb2e6e901bdcde0ebcfea68f31281cdd28701bc8db3879aeeafbd33a14b7969327e4c5f46d842fab6265a2badb8e31cfb52f32a08b1837349df8b6cbbcd2a3f30f93a828fdbcd52db9882dfd317a756a2b0d218fe65fe870ded01bba55b00c1f1de5974daa52b933fa45e736cbf68704a06f25f65597c307e9537d3c2a6fb3f21a6417030949534f0dfee0dfeece0fb327bc39c96f256ab18f70e94f378d3cc0e226f9d9e6a7cc9b2831b4a93f2c1))))
(br 158
(pk 9 25 0xd8c91794c66adbcc12957ec1937832068ef27651e1ddf077825a19050158879cb76c42fd3b12b851d4d46b6ca9e92433d0f29e1d3be019bf63ee43108fc6dde353918f9174a7425f51efe9eb5e21e78dba0a4fbad0de3bca9bc43d5883ce52a877a4efdd11e9761f818859e7ef7e399eadd3c679c8dafa3796abde40333023f4c466cf14d9ed74ce6956f2a08129d10afe55e720a5ce763cb10ce95de8b4d86b4f4abddc2302ef67804cf37947a1e08379c03330cd97c65ff4866c4335a56e0bc828f401ad9eaee97a5323592afb64e0e96e861b3baf19ffa6e1de543808cd84264e6b7b70668ab5064d8d2a632ffc3c79f8852b818241fff1580988dbd065f39052dc6f71cb8a2a796a2a1d2bfbe7fd4f578166915aab881ea60546ea3bbe360e90cf62d14ddf907be14866494361b191bcb4c47b34a09344262531f55e5a0ced1eeb60e96e6fc9d148b6475c584b664e1bd4432cf9b8291d815f3c0b48a031ec145ba3ae2af1e8786c67c95d)
(br 154
(br 186
(pk 8 27 0x380f0724af62696af6557f3c7ef35a93cbedff7eba84f6324fa4b403b9c42f2ca9fb5279c4ae3953955e6f248acd46c7eb5ca533b3bc3d739e754bf5055e7a3d875ac43bd4d1183b950e79fadf6ba1b2d807044c832ab7aa41c6fa37af8fd873d3388fccfd79ec80b106f31bfa3fa41bfd3cd7399d0b55dc8ac466a046081adeaf42d52f3078d456b4640f10499bfdc5a16819b3a85cdf57a5af60196bd0df5b3b79abfc60242e6f7a41781c4d5e92353189f320d83cf5fa323ced77281936d778c27de0cbb19c3e990659e5abd9581)
(pk 9 23 0x21cce3f08dd41d19f29e70788767711e7059c80e93ee3a872326a21d9c19033a80b3f1586a723aadc49a3c1dc82fc643bdebc6781997cdb07c561382f73a867d22983d2595c6b598ceaef0cf984103490cabe0b7b80e5b066bc56f35a2dcdc89ecee27a65832a3d3c5159900b194d132bf9e7a765508d41e711228c83c167271133d07d74a6456041bca7e351edee21b79d12d16ba83ef3038024c327503f7cca3f760780e4af041d56f57cdead9f99cb6643f67c38322b56d06540caf6f30b83a213fa7504d96fe8cef71f8443c3f653ae7bbef30661c37fa213fa6a654c2d1941158d50ef3168110b6e994abd2be56e55fa9a760122b3aaf8048336d74ea3be378b864fc99265a4a8dc067ab40236767f410f0067ab489c5be0dccf9f18871a9b60f84b29eeb78aceacb8cbbe5b5fff))
(br 166
(br 72
(pk 7 20 0x6fe4761ca2f721c3a37bbeb563a43f90786103c137ec5439e94dd89b1710dbf7c6137183c09e4d4a3bcca92ae2ef8b605a933ccc4cb16d5ececb547014ab1d9e870398ebc3bb27fd)
(br 135
(pk 6 17 0x3b2687454f77f709a985201adce20e31f7c99d4f703650a48602925aad96d9e36ff42e92d2607f2653603c16d16bd)
(pk 9 32 0xc805197a13330147e62db5b31ddffc7a2936844b46a331fe39d4bb6f9c0a048619d516c7f26873600f8c26f544ab8403ef302c457b3aa4ad78edaec328731e54063b01a835141f6149317a7fc980a5b825b86c3ddfe73f6d2d38dd4da3d438cc91e9a8335b1e91ff84ccc27fb77d87dc2308c464b0968daa839c62d96e775237e438cd798e8617d52d1d094bcd3a754a8b7940a0ea8a194b6d318d405c6af064ccfe1b1fd6c4c29ed512df3dfa077daaa265efbe997e9183f2316cdfa77080af4efffc612bbee5a02029a84db56b6780dff57d7d553f5e9980e05af2f6dafd36c505b1b70ee5a3aef577f74a9df029d4540a5af743bfe91ce4319f205af46433262a14ea1c7ac4762692efb2829d5aea644a9184c7d03e3005e8cc89bfffbf5527ff3d840fc4031d46c646afd38fbc04b52c1926fd9c627ae8073211150bff9e132d9c54437e131578860e63afd679be3f71abb98cb4ec03194b77c1d5153201ff41d515ff62adbbc4e09c60cbd3157e28c7075b93208add8a1c0a35f70eea957867c8d)))
(pk 9 30 0x21c996c209303f73b54bf4210d303317988944e8bdd4cb40396aaca171ec0f820458c157d246a1902a1c04e8b8bb20d48385aed97c7bbb71ade530f862ca9a0f327bd6c07c7107696aa3a3122f82531aa664a690c0449dacac74ea534d2dc421e02ca904f67b94c3d87a68d085dbb7075bd5b719c67e650f732e2b7a68d53a020594db5c695c732b18170ca1d2a6302cdeb781d942d216536ce6bebccc4ea021e42a48d4997b7bb1c692d1a2b3fb153ab78fdc7fbff00a82c56d2141f5b778643554b4b75abf6bed2d3442a97e8340fd456cf7f5ffad6b57e81d56bc16d952c5d64e65f3f83e82061496e6954b688bf5327bb73ea214b42e0fa65941c032a5bd96bfc85bd69342cd2adbf5521bec6bc19ef3fe45e613950fe08d52db4cc620503f8241a5467fa3907c1996dc41f4adec19a57ca980a6e46fa9eb9c5e311cd9280a042d869ec7a9b9f71315d1cf929ad43277228457a4fd433aa8e3b46b31c831ed471aa55b53a7f94c0472af0771e1)))))
(br 170
(pk 8 38 0x15e82133b296b62d0f3129532a782774a5b77e94a40cddcc46ac50296ee29d3f01d4db4d2f529edb94c06076bcd2b7c663a760701e510f5baf4914cccdacbe7fe0cad6af3a21b9af84228685acf3625a028183e412d5121bafc8871a0e03e3a9ece46e9bbad5f7ab6e390202d9a2a2ba901f1d6559c05ae8756c12572fbd5e91c882341d3edbbac8bdfb45566d72079b7676d4b3b26838b66467e31fe2a9253dd8d958ec233d7bf47269014aa4bd466dcacd861a574825a995ae0ecee379809b699529af8633a38775b7943b1d955ec226b37e8b43dc66b93180a54d21a7b)
(br 178
(pk 8 37 0x3bd7d7a5866cb69e196dfdcffeb9ff8a925d5f38fa0d634dc36722de2333dc98525b9ff3dacc330e5866cc320c61c15a2ba41bd9d4344dff6fcc463f2024308a1a88299299d55b6babe7e1b87257289915aac3318d69ee253de9883222836cb523e8d4d2e24371b6875fb3bf7fc03f29bacc4f8f0460fe86dc3e37861aff80ebc8f052095fff4b37e5bb0db759ad5e4c38f5acf77629ce9ba554418f0dbf7fc32aab0c7bf73ad3de76a855f02dfa0793d39d669bbcae7218081473bac7)
(br 98
(br 109
(pk 8 27 0x3786f0d6bcab6539c91d1eb70332a0b048c4af939e1cc46b5420d0743bf52389a8a7a765182e26cf18ce6e7a4820f9e1072b8e6edb85dcb347b6e1f01bc7b6e6f03ab31bfa4a167b31e37b3d0e49cdf4f8bdba65f07d3edeb6b00dc11765fec78f6ebae48f62327a68ece4391e6f2ba075ae03ecf9e9b91fc63315d3723233d1dbf04c6de96742c5d37e0903bf4e89dad7ac62f528a1cb250721864b1e05678b71be47b)
(br 136
(pk 7 27 0x3786797df386f79dfa963433e2db86fb50083807f496cc77501c4a91cc40db9c0c2e417989d7720d06e7ab6d943d9b5425ac3a713932e17727dae916edbe4057b58a4048d57d3e87288cbec6823905)
(br 180
(pk 7 22 0x6dd6b0509ad21d89945c629d19288516343264331b3cdd2129dabebeaa9eb8cdb90e6f07479c642e4e7282e0e41dc815c146c8cadec4057ca071e5acc7f405bc32a3213cad75d6047ceb716e25029bbaed90cc5eda2dd78050ae378d)
(br 125
(pk 1 0 0x7)
(br 99
(pk 6 17 0x44a24b5f0c81f1a67abfb2a2baca7832a097a49503670ee574671e737d1c57c3282a7ca80c13ba47fe9ae0fb3d359702cf91e7b)
(br 166
(pk 9 29 0x216174b16d9e5a5316ca814c705e0b09d9bf0a5e9028253eaf87a32a7c38e5b4d9c6190214f7f98cb4a205cf6bb891ceaf49758fa678ca09333ceb9529b1c6f6e1bd2a922d82402899f11330412cdfe7e93879e6e8dd4f4520bd61127260de32a3b6e0ae0ce387c3789fa61c16e6ed951d5f77485f0b96b08cdae4433cdc38650dc61270cabe1fb4cd8cbfb71a7042f8dcbfcf4069f57ca25cfafb21b430892713872e975abbabe69639b06e5131b6e34fba406c52d29aded9199975c2f9eb8c861f9536e31d555cee3174a605c7364ae1208190eec37937f36e1f42c4476d8eb14d2235bc19be9b2d56ceca7bd6bb894f9f61758cc0f930b9b737e12b5c2eeb19b270cec99fc672130980f9b599a72a71eb8ccb4f5b486326cbb2ded7ca1342f5d75818f14edd1540f85e3cd91e46729544973c63cdc6f1afd57a59d65f79e762f912568ea086b08de89d706c6955bfb9cd75d6041c6cb1d6f23c998ed3107672815c1c8f0535ebe42c3e6fe541239b5)
(pk 7 24 0x8dc6f1efe54ec256c824d76537d7d34d544d9f1e0943a5a8186ceaca24e6f953a275b58855b2576edca8e22074b63a4b3e099e9577e51f740cbd2d93b3ac7bf80e32aa898863cd873252d5f0e0e412e58f01715710d3d91e03fa25a98e46c37fa7f56e47)))))))
(pk 9 32 0xafbbe41f047bb877d43785347bbeeb0a6abdeafe578b67c15d1ba69a8c53664319aa7d04a66f0796776fd2d57b14cf98a637f6b191ea33db88ad632ff905707d329a36a3b74196cf783c038246fe61b8db9b071cf419b45664ea45e67289fa5a32f42ead89b899cea915341c8da6cc9fca3c6411bf0ffe084982e1bc1232c3299ff261bf2907ddcdbb3cc89e7e410dccac3221f9df33fb1e9b6198d1547a837ed960bacdd20fca6b79d415758c8187e42e2aa27bddccedf897dc442fd94d5b75899bf619ed0b14cdf9d4f38381d38d3304fe26071a1eb8e70dbce6a03eb8072cd701d795ebd868db8c191ac794dafe61cbdddb71b759fdaef300d687d3c06fbcb40e6f0bb867a27c1599bf6d57b2aa8983c261aabaec23919a3e942face237bb81d1bade6fbcc5b4be07d6c4de42619e2a510accc4a7cb2b6c31b79133159c134b686fc061b4faf6108b0e0d6b8dfa0a478a80e032996c375b2dc356306532c3db8727fb384500d4402c67894ffd898cdc6b37e8b41dff98c9))))))
(br 174
(br 78
(br 146
(br 145
(pk 8 32 0x2d6fb6fb35bc23e3399f8fff77ecdbb8ba83fe39d2df525bc3ea79fb194faf6d7498eb2617dd9c56bf49b8612bed56c8bc030757d971ddf5c3f6a317036d3b56c2f8fc031961abe018295dfdd6a5f517aa59737f28d3f31b2cc3ff3d2a2e650523ed9d6a2201838d2c64da7b2e0fa7cb7918e6caa781c7731b2e0f9d4d96f0831b3f711311d7c398685f339fdce1f97db7b273a27537ef765ccadf32b385f118c94ffd0fc26e419d1176a1318ee754f83e147406070be02f3dc7289814d2beacc4667bd83f269b3a37c4f5ccb8170c6fd663d8d99cd22334d5977483cf345e01cf80b3a95db0e653ccdf7ecb4660cb4ceef4181b77968ca3b52d7bc192be1afd11d074f00b965405f2d06ce61dceb78af9f931ef46050799)
(br 158
(pk 4 9 0x25cb9bc3201fbe511968cd0e07cd)
(br 166
(pk 8 23 0x28efaf7171b0cb125af8e454e79f87e06632d77d008787f6a4cbef5c8035f5f4060e13c3ada4f2885c64aba6cf4f82babbbd2890750e37bdc034bc4518ec5c0844d83acf4fbcd32a543bde5dc3676e31fe7e634f9370f75cb6dce3a9bfa780b7b8c80b3a82b86f04ed672a7d1a7caf8785b1f6cc4becb4a0e8df9d52a0eacf64be9d72cbc4af95d075738dec65992ffb9c40b19057e949bad73865dea7808376d1dc6f07ce5cf6e651c6ffb3038290e02a7b3ccfa931ab659cfaf63b9c6eca61fad03fcd2a991990f95b683)
(pk 9 30 0xf038424d43f1036b839d183d6627f110e78ecf7034be6ba739f263b6ba531f83f46adacd9708dbc7b44a7daeef731cd4ab7fb89f94b78e63bc3d3cb9c2e6fa259e507eecbbbc2607f1731ce1d6a06fa3651713cdd140e6be9f28ec88844a3ee9bedd5232e37abe79c241526fb27796c279eb364eb537edb8da9e01c9e9a0f937646f4eacdb5c63302729539737edbdbd6b077096babd997ca6da0f9aebb2de7795b7a36b99488469408079a6304f65f260279d596dcd7476e640d69a031509cb3c14077780d4f65678741f4a29ca6b3c6f150ab20f89f9405a9215ae3307573885a49a09e3f24ecb87b29353c0e91466b56dc6c79da4dfad603a9ea2c3996a445ae3207a1fcc2639acc6f13d4a67cf805a72b6eb565c4222fd098e794654f54ca92af37eb8d6afd8ccb53e36ef5bd4f99))))
(br 116
(pk 7 32 0x6591d4d16c7e3b824293ce4313c05b179a46701accf73109d5b4a21bf0c67e2fd0d9978f1c7784016c6cec337f723989e031c9d4a2217e95fc7710bb083995c60f9bf133b0bbd33cce8d3ecb83ab3)
(br 134
(pk 7 19 0xdc65e203675a8999fe908ac72786837f45a8889a6442ee91d0175bd23927a9292b938050dc73976a157722ee4dc9bfd559505fa3612be4e7440a9f64f710ce39ca7a4df8c0de5bed849e8aa08940d12814f619c4bb719ff75273)
(br 92
(pk 4 9 0x30fac6613ea5c5e65143a5537)
(br 106
(br 100
(pk 7 25 0x3281c23a1733b0befd32057fc87afa69fb6a3d915de029353c11bda37237033b071a65b36afa266367a9e8bc1bcf01e53f4b406eb130fc132b3c42266353ca6ef20d7e5401e39980aaac23e8858e53d41bb25728c64d9e3bdd82594f46626a9628186c8f18db02aab8a1626af81d95e61e679c61e0be53b1981)
(pk 9 28 0x63848adb82f2b1cea9a5100b3c0687e27107610e5e897c370e031f88c12099fc7f426075a00debe8233bfdff2de2a413f2d22fe342ddf805c634ebbec826625798a0c555ae3fadbaa59e222ba0322f822113612984d32aaa7b0bcc7de33a90e34822886efb430bf9e1a3e89b0bfec54ebcc0b12556ce89e9d56ab79376df8dc5ef94655bf8c0904cd8c019988669c9f0c6355717e81cf5340cf940d5f8dd1f179e94c0eaafd1ee1868949bc104b0ef30f1072ca8eccfb49515fcf79885fa03ed07c8eb08457d10bd639b9e37131d8c0f00e1e5b0243d505bcf2648e998825b04d481eec26613f64cb69a7a71fe81d553743b2b1c0c6189b88ff092db29dcc87e1ddc91d3957c7d3a9375c9fbc73d0a78c3f059458639df403524cd5799c72a2564761c77f1fe894036d4a96f33e5095327a9ac2c319a9877cc9dfc14a99fb9108340cc61339adec77988a9e41dcaa4adcaf1843c7fd37213cb8467e5da417a39c2cc9d2a67e5071cc81ac09320357ccef66f))
(pk 8 36 0xc9e54af83e4dca84b5b5c4a817dfa5081f6e57e7dae7d0bf63bcdf6a7797471daf5d0481f59a8b04367f81d660e83e8592fa8aaa8979caf8640e722555f55ca9d413b22718653e4f6713771bbc15c1f6ddfa05ca98ebb99e674ab8a6e3dbf6db8afb3f7889be83e919e44229541ef05e7627808fa9f04b6e21037bd4807196bbdc1d19e54423d01109d78c95aa4ae79effa41da4acf83facdb007030757388d3a2eb6c10cab676c2b5bdc0741af89ece9a515e95f2653d9e19d71bfe936e8bea56a6d83c130e13332546872b8d8e0eb3cdb3b67f33ac3721f0c415a3b649c34cead84559b9807a79450fb20cbdc0414c399))))))
(br 116
(pk 7 22 0x7caf8494574e6929e16eb217ded92b6df7ec5aed55dc7efd6d7ecf3b0db7461bc73970d72672c8b7849559e9ce485f78724417a296f9777bb8126f03d5f1101a6bf7894e7b19dbefdd19c62b1dd4efd3cedb6189421d9e4cb366019987653ab30f46896c98e4c6301e528dbea780bd1c4b33e7173)
(br 106
(br 180
(pk 8 32 0x8cf52a00cfcd50ec2eb01ab295fd04a9dfb30810cc2a79fa8c71769b447ae9a42b282f7f4257ecd8c2c52aac8ff0c5658afa4201ad0f40bb2a4050e3519b38db6f0f0efd41c360f9a33b65fb5ed2ae2da7f9bf4eb147e532d1163aa29fced04b20841d0e3f4e8cd7b1aa9f3cc3aa0425b3f1ec77042d9df15500ccd84f4982fb89dbf5058cac96f4eb6b0cb23f1b12aef53e3a22825ab1be8c758f98d4020104bdc6af3677ec6c0eeca920c3b7c030f29d05e6ef1136ca6da37af65396c125bc0dfb19e746c37cae7e5)
(br 210
(pk 7 24 0x767502cb201c1b796f2336cfee253d532e38ac41c75a416536678ed6f827b32c2d5b0b236a62d639012cab65a53159b66567550f32e10d96a55e82d838ffa1fb827a4dfaa7b0b1c0594236700cd9fd540bdf4b5d72a165d907ccdfe3209bfee16aef39c7011a9b6aee85b14a61ad7d9e7f1bc1d5bc1ef7f5)
(br 103
(pk 5 13 0x6781c13b43ad6f70290e72439a90e1e6fb0c1cb7d2b5f31)
(br 230
(pk 9 33 0x7eb8c71b093b97078735b6c8d9866f02367f4d5eeeeb03f4ecf0926b7c0f1654f42ca6c2cb0e00776a79659eac92f886deeb391bdc6c761bf4eaaa62c21285ab6773f56826cf0933044fcec1507dd65a5387a1c87f5310ef4f37dfa564d42666f4ca3d0318937284a1cdf53c6acf7e8c70cb7bbc0902c311438796c2bf8ec226c3655556d23a011bea54f7bb84fec623d6fa508ef6cb2efd53da9d5ea066dbf6aeef7756c67043b38ee75a81cc5aa141a963a2af715d1a802c755af92fb2ae9968de3346e0aa8a360f77815d6f71a82dc3b7c456a826272aee5f5055b3d3a90f969ece0e6d43e8385991d3ff4f613a8f56a0341ca553d37937aee049a8126183fa1ae190feee61b6c3a56595868235f31e679c6e08b2e2b780d9eb554884053aef1fb8203096532dadb28795)
(pk 8 20 0x2d46e61c069582af82c923b54dd2dfa2ee473b3808ce6a2119f89070cca0165e9e41a70240cede8a2fdb0c120abbd5f0f94529f2bd600bd53bbd5205c60f378070ca28254ec303552df95eee11f37ec7b2a1c88aa537218ed8b2bf60ea9ef779996559c53b39eaa55f6cbde1c01ee4ed153ce9ee4a513bf1dee53964721cd492b8633b0eb24abf75f83938073dafa08d9890f6a0f778f40cefcbbded63f595d6fda176aef063ea0f7190f2765027ee083a71d3ccef7716d90ec733a9e22e3619da8adf)))))
(br 158
(pk 5 16 0xf4c65982d765613d4d86af5417fd5b3320b08372d1bfd9446f1be19f3f70756a0295)
(br 136
(pk 1 0 0x67)
(br 111
(pk 7 27 0xc217c263f196cc36f3b1dc67a7a68953f616393065fef67ca71995c6595bd4ea7eba0b21256611bd6bd619c65a4e3e22567d6a397787cf245e665ac75b55ceafa3ec4fbff8db40fae6567a24ec1fac8ec892af22226331c865e95f46eca26b57a47233ebbac1297cc6a4f39b673)
(pk 9 33 0x983999d36fa01e56bcfb8c6c938fc989f261213fd9a600c999c49e0b10999e16fd1fb1db3133cf8734e85d3c4419eb21c84e305f2828a2c3a0b7c41a75ace66f8385daf9fd5b2cfb847cc1d006db0405c9a08dbbd351253fbc39be09ca5cec405aeeafb8c0e57f6426ecedcc3a694525f3906e43ecb8d4f7bb090bef5770e4dabe4467d70879fcae3616381d594a142c874be7ae20fa9ed9f48cfe6eb0dab7fb3fd4801a08cb8e9efd8140e6763807595a54a08f55931b5c42fd53c59057684456f65cf3b143da8f703965aecf350ca02c12c8b5ec9aeb596ad32bffb5ee0893d3cb5dbca2ad597c44b5f79fb0f94fd63d41ac80bed41d173b901ffdb8c6f3c1987672082b9df45aee5a94afc6ef2dd9e9a876115a9efe3d0b2a7c1f4995970e3670ae8b6bf2435ce62cd0de3b09fb4f35de9441d57715d7a67ea4f39cc132a104a78eadb3bc8ae82534d979933d7e8e5ee353133)))))))
(pk 0 0 0x0)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2.result
