import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4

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

private def cellTable : Nat := 0x10006280028400340f5bd47b1e980058c002f4f3bcc7a1e58003dc001c0f1bc5000398003c40000a0001e779dd800861dc76e00206769d980080c003dcebbac761d5800169d474cefba4781d18001f1d073e00116739cd3c2e61e472e001bd0004e392e4400366000aa719c538ee240023e0013e709c1386e040015a00049000f480084c00020ddb750001b372dc400080dbb6c6f1b537ada1be6ce000dc6c9b180025c00130d7b5d0005935ad61b06acdfb54729a98003ec0011200087000e5800111a468cd2b44699a134ed040033a001966799d33ece40007a0010c669998001ac0042200047000198008399464ccab246599132ec819863e001b9000fc8002098c62cc6b14639898005918861e000f3000e2800814003f8c1b050001c302c01845fe000e85f97d30abe1865eccdaf50006580063c00350bbaec5e1758005e4001a0b9ae45d17180054c00146001eb000fb2dab64000a0b5ad5000262d2b4400376001da599652ceb216e58cb7ac5000768002e16057e001725795d2c2ae17056cbcab46a1598006fc001c8abaad0006c2aaaa4002d8a9aa5000c080074c000a4a7a9d000e129aa64003aa001ec52949296a415051ca8a8d000c58004494450e0012f00047800689404fca0a7c5093d28a9e400182001f44e939800521384de000c84d9358002f9344ce000150001580008c004560021e4b92d25e9640001495a544c129262944003f493a4d0010a24a9240031891a450002e242904000d08fa3d000b723a8e13246e001570009b2328c40041200028459158007191444e0007e449118006611043e001584390d22e8611a42c9da15000a18002b90841e0014e419058006ac0010081a05000be8006b1003fc809fd000c4800298fc3ec7e9f4410f980061400096002283d8f580003400458799e43d0f1800080f03be00221000ff1da7640009c759d43b8e980073c000e8739cc3a0e5800740e438c7b9c5000671c2704001d600183000991ba6e0de36c6f9b43e0d92126c15835e000ff00049800154000ec699a4350d18001b4002d06799c340cd1aa664001aa001a4328c9800308c831c6598d000ad8005d40003a00030308c18000fc0005e002170000b17a5e4004445d9750000d800048b82dc5c96c2f8b517e5a4004145996500106162580c02bc6195d000d715a560c42ae000cd000e480059c003985394c2a0a5152520aa28e001930001a800778a027e001902789d8001e09c26c509350005d8003e09825c4c92c2889518a4a40038200070248918002689023e0015e2388d8005840013c45915000691124408c21e001e5000f98000908420e001e22088110a404003603f8fd0007a0fa3e40018c3d8f500058800764003ce00067000008000e8741ce002241c8710ea380761bc3b8dd000bf0da360781ae000a9000b80d23406a19c3c8cc21865126324003360008c188618003686017e001b70000c8001585c16e0002c168590ba2c4001142b8ad000a60aa2a40030c298a41785180052c000ca001e10002f09a2604e12e000941284909e244002d42388d0005b80075c000b021885000ee80001c000041f87d0011307a1e4004341d875000040721c4004381b86d00021800098340cc1a865000f8062180400bc2085d000ca05a160440ac22854140298002f40036a00062098258001e82408c13845000a30421040010a000a40781d8003881c06c0f835000488001840033c0b82c060158002d4002ec098240501180043c00222001a70003780057400400058140300901a0400e01c0780c040050320202800c3180435801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10020200500000000000000000000000000000000, 0x4505d540a01041000000000000000000000000000) ∧
    ClosedState 279 (0x20200500000000000000000000000000000000, 0x5505d540a00000000000000000000000000000000) :=
⟨(br 102
(br 174
(br 164
(br 52
(pk 9 31 0x39df1bcb8a776d87cc45639f3b84d4743be67fb84270acdcef6294a77708be1577fa3ec2bcebd097ffaa171f781387443f04bddb63a5ba35dc4e85794f12c6cf551c4704b66a8944bf43886c75773bdee31d5688ef4f03f9edce46af1cd715cce19c33db9175f0f5f74134d0adb502d14b25b394a82c3388c063f7b00c793d89cfc553c27326ac761cd1b2a8cff53b3b4e82af6bf8e8cb453d4ba5e8032b3b81e46c7b7dc8544e3d97d1c1383cbcb2db719e28d296131e542cfa2b97ad88c16972e6d9b6ae38fe95502cd9ae4b6da6f56c6db571bb51bde73b234d7093fc570404b538c1cfa45418ad7c3144b736f2e27d6a3bb55c74ba6b4cf237bd770cebe45cfa7e409c23d5afd1aa51690fdad1b7695474dff2f5845783a293b9a8ac977e5dda22e27e1625d890a8caa358254857d0597f7c7214d18ac74aa8546d0467ce18339653b95c163cb8d6c8ce62abfcb9ede64d)
(br 173
(pk 7 26 0x179a2ae84a34631b1d13b7501291b8ad04df1f0beb7af916ae1bf1836d529b7019f5862b16f7e095d038c4fc494f8124e8a204be6564c573eefd2196ebe3689c62a57e07411fad85b5fbf92f5e4b8b88bdceaf410f8dedf46c1b1d291b89caa45c28adaa5fff07eff508bc5eabd3ba4919d51b5fdc72e835f9342aadafc2fbf83c883f115895)
(br 41
(br 217
(pk 8 26 0x7dc93dce5539a35a2c513d8abe2fbbc260789c26af1f87de42cb574afc3e13114f68ee4d31f77203e7f47b114895e228946ff4aaf363f7cfa228195f42352fc11c88a5def4b0e6bc961f2fbde1617e0ad8db55c941fb54ba5b7de60374e181f22abd04b6c78fd0c979a7fb144ba50f5fd1b5dde28d2db1e553aa1416a12584cdb56edb114070c13822a252f9ea973c8a9113c45045b4b157300df7dc37af2f)
(pk 9 25 0x1ab14fe4f2239fa3d65cbe1fefa192daa4121a09587e97b69be59e854faf10d7e6dbdb7d431dc8c4d2e91dc24164537cbf1f8336c5f357b157f8f6870ad52f2fd6408c0528a4dd04be2fdf9c49f88f7d0c209b88da682c06f752e9a19552e2f4b2bfcc7b748f8263f1c7f4d12f2b9f4fcea406fd29d32bafe846d912c916bf5795c7f044b86d441b512e19f63b89fe6e9018bcfa3d60decfa6e477bf0f87e721fcd22db82f721f1fc83022b1514ef85edf866fcb8e56cdd2fbfdb498a2760715b7d043de45f552eedd1312eb22f269bf1bf45b435fa5897faa39d5e6dd153e9fa0d7991c29e752e9ea27058f6e4965f07b9df23a320940a787b578cb853fe87dba0b02d2c4f2702dcd9e39268bf9ca307c118f70bd82c1203509292e5c83292f84c96825e3903d3ce382c7b559abf2f9f4be5ffe258ac5e97391d1cd787d02830a147337eb22a12d298f32b66f))
(br 85
(pk 8 29 0x18df3fdf73a8e729ddede61f1789f0d72e24fa7718e176d1631c7ef792167a3cc0fd31754b227cb2d151a45825aa48e2c69e99c03d12fd3bbbc595f8b30ad5ff1bee77f1ce7b5fb5502d33ddde8d39efed11d4a3da157e5c496429787eebc29ea11e37ec782526087942fd2aa8496824e5b0ce2030a0dfebdd048cb67b96adecd718ae633915d16fadba0c5641d513b6a80c6ecd2b9ec7e7a8ada2835fd3d622fd1645d7c258f7bea109a30fb1e2f57bcdce73ba290f7dbafd9e4ed026ee8a9e8e6c2698be5ec789c2c1e43c94e6c55fd0aff7d508e3be750037275dfc79347d271d39abc4ee9ebda787e45c6b88ea109d6ca39cbeae9fe943f2d934039fef8b6b21ba58277f978fed15fdc6161e2d6736fb14aa4af7bb2e4b9893c261f6e95)
(br 84
(pk 0 0 0x0)
(br 195
(pk 9 23 0x12e078fe622f20bdbca5aaf257389d8ffe95a77c8b00f272a8ecbb1ffe6f9ac95ce82bf7507cf7e63d951162c89c75f43edd73b7ecf7d52d5f0961f5787b746d7d3eacafacf0ba5a2af2ff7c27fa71c0b6d14a0f56b49c3a281f25224d08b7d7e8b135f3444548b51e5cdb15fd483968e422f7ebb8259ae97128315719fcdd2f8aa081e7f115b12ed69dc5fdb1ac127dba13b97d09abcbc9122f84a244afd9e51eee6df99d5fe62c9248e92cfc4eca967ef9c2b3e5c09db4bb9f48bb7c7ef69e4088b628fe726fa7d0496fa5c6cf08be123682fa778e9b65ec50bd7124d1c3a7f679c3e64891a6633cabfc1d509a965474149b3df4f166cafaef0cbf17d3c758662af1677c4f7b21cf42defd66ee5fcea4f57a49acd35dcbc244abe5cdb5dcdb5917aeb84d5efffa5dc2f4ab6709a62fa7cd737c9a17eeff508b27f0bfcf56dada4be5922f61)
(pk 9 25 0x6e1f3a92cd58b19ea626a4a825b1e4f522c514547d6992a2d617f89c0f21b15adadf698d3f113ec2521f1d284f50f94a3475bd07a328ead21f5845ef217bcc889e8d399ad1b1d251a7247b22af0d8449c75493caa8b2b09de3d6b4b443e464b5ac9e7bcb2f22793af862ea5f078bf76cf09ebe862f2a9184cd6dd68bc4b3de28287be59e8b7f88b79138abc5827afb8cb66a7d62f68b6782c8b6da7b15395fee452e927680be8bc0317947fb6792cd41f2cfdf38fe8249679eecaf9be4e1ec7ca81fb3c06e47788b755b407fd3e81fb8d57b11afc100d047edfd1413b5f798bdb6a0e8e8b28e0fa789e96cd17c3c82d6fcf741115780d9a165d707b75c62fa1bb807b5fa0b2d91dc7e7d36afa0882a7de7f9fc5422c308af61fe690c452f3ea773e87ebe22ed8bd9a0b432e278f9806ea5dca90d6dfec407a36be7513ca8d61bff8c31222292ce46e92f37d7feda08b86a45011b8bf6d8afdfe3a8d498357f087be12864947fa34ffd611a9d9116565c0b1be1f22e17b1d3a88e0c6d7192a4bfc2bb68b650bfc554854a588ddaa22b165dee112d9f8e7e8e5646a229bfa37e4d)))))))
(br 172
(br 52
(pk 7 21 0x3938ca91bc5c7047e62f7237a863f8b21db480373fee7259fe77a568e1ce17f8de2a55584e6236990e10939fe967f89d2987152a9365c6d2ffc39e4e7e82670c09d36b08529ec92c6cae2e27e5d7f90e07861ead4f6c5c6727d87e17387df4d351d3ae551bce68d27d6f584d76e4389b679ffbe317d37dd59ce1b749cc551a828087d5e27f3)
(br 118
(pk 9 39 0x8efdde2ebc9622b6cad333de64d4f458c00535dbb25f584ada57f089c7bbf8e9a1d7f5694cf2fa2c71a1fde5fcfe4eb9160e275ce44f19756128b917f52bdde5fc8779991216d68ba3b316d9747b1a67b6c6fa92c45139d580081caf114562f6d8c0e271525bea63f100642c7b34451598916f9259c7d3bb85f2d26bab486396fc588b35578fc2dabf81d1d882baafad2e9a40fbd33d2d17faf3f816daf5fdf22b771ef5692ea67afe63c69aef94b7c5f16275c8b8157fd440a2c8a40f9b3496f567c590e969d59de224ad226beb8558df566bfb01cfe4b114f22a6dbd340533f4521bef39b6abf44ae534672088b447163c1ea1e7ab2abde833ab6b6abd96a75c8b3cab1976cf739e272f798b7a4b51c6f468c6e763cbafaade5c4d92a84c8bbf826a4cb53ae2aef11ba81e26f989c17a0cb4f71383c4559e7b2cff12cfa1af2cf689ab572495d2dfa344a9d92bde3e6bf8fa8c1c496a9624cb5de63f9eee237395d7c45904faf080ceac67253d533ebda27d8d7f3eb025342251db4522f6e16f5ead23f19c9a9683dc2866daaed14b7b0b9ffc1ffd52d22da29ef69)
(br 85
(pk 7 20 0x15e2bb6bfd3d5fcd64a17ab9ea388577496c5e5c2303eeabd2ec5f7c527b2e85e932f67bccdd15c9a6fbc9dee14146c4eff153973beaf8ba23df37f8d7dce4b49579343e2f95de47738e6baf170c137ede2ee3c03f717c9c5fff3ecb92e5e63ca80e82af0ff9db92e2f81)
(pk 9 34 0x6ea044ff8928eae5ae715516572203e8c8f98a5d4af399239a4b7c7496579725ffc97230983cd618a3225de08447ca9be3e87d08bd1163e928093b256f4d4733a69de7b41b8c9abbb10db96908188e0b84214b2efcebe73bc4f1e122d1b2bc312d63c74e34b6bde59eaa5ba0518fc1b15914b9d4ae074b9d4751dcf6bb908364ed1a2f56334d4146dfd8adce7161313a035e25c448e5a794b07b9d722c89171010f912aa5ca94279fa12e5a0f1139df08be66f8bffc1c65ea2dc296db93ae96ee9ab3dfa2e71ecbb92dd16e8eadea3507c6c73751cc9c7783c45f4aa8d89cea3a4aa13897f22e6adfe07f0977e7b72117af842229e3be4b46cbe57159ce4b3cd5dbe8dddc45c0f0c8701ee403290a87da913a4556b2e07af906187b4aff1538b112f95c97af2f03cfeca4824b6b52210c35631790d2bfdee9725ebcd148b5080db68feb0a5d0de7bf6e2b8aee42643b1ecd3a9d5bdc0786974bb7b3b))))
(br 136
(pk 8 34 0x3c92b14a2e5c48cb67534515cb6c7924debcc3e373e1db48653e0b4f5c21277bc8212dd0ae232135a0c0e2b6d867c4e0b4f5c9f04c939cb8b7da05f261865ac8ca8932ee76ecee61ebc6aaff71bc4612ed445086365586733597948dd11c33e273157bdc74dbfa09d3618545377c904bd0c84b688e31f18424e5370e1c3875b7ca2b4105f017bcaa6997484169eb90d3e0935b9c4e10b93b6bdb4bde498737c29d2c38c82d1d29adb5aa57086dc4ac4e62352412b21f696cd6444cf61cdc37723fb75a2a190ad5ab7e2fd8f04521792292073abb47c4363cb6095f82d24743a491a5ab713bb5eeddfa1110f0fcd164f1f9ecab)
(br 94
(pk 9 32 0xfade1e41bb8142a92438125e723d4dc2ad65216f877aa187cf76ad75c21f0eedaf217386fbe418dc289c055212f27637b7855d746c1e43f30bcd47e2b25bcc3fd3223da379a109907f6d0d24ef1af191b412e95237da3fb77985e61ce486bc2f4b7390e2eef7b6c84a8b6e3dc771b4a8a5eed3bc7f0792cdcb74ed1a2719d84454e51fdc6ed2115831978fe002e70782d512e9b8dec7bd171ebe62746bec611b1a97adedf1140a636ee32bb693bca8bf28e537850792cba5355e12e67c05e3fb99f49739acc3c1b70b3fde8efe43b694f615770476e3273254385176eb8a9de4b620f5b008e1d19aedcb69e94c2b9dda27078b70c61edde6e76390a3edf139c83cd7bb221c1efc02a330f5f35c7d8c526f41233de0aed2dee9c2da5040aed2de89a2e3d1430e8cd64385bb786e70d739c290fcc4e7bcf6b77227c5e00443ef83d3d323b457768aab2fc3d5d12c39ee48fe6d8feea22579557baa67)
(br 92
(br 182
(pk 5 18 0x42cbb9bfabc125d46b747134d02aee4686e1729cc59f5a744394ab76ef934bf91)
(pk 9 28 0x1d5b54aaa1fa55ea9281c7572ea3815bd1691c4212f68b6dc80ae66afb95eea57a14fde631ef73aa8466bc0e1f2a1db5f2e8c721aba908aee8e50a477f3fcff5dc85dbce19db95b1ee0a1f9bdaaed138cdf9f47d6a216f814556472a58fde682622b167445d7ff68b7e885a37ae573a08a62f6291b857f323b457691433b3949f7f8adc68557ad22cb4d1cee5d50b20e66186acb2ed3517a19eadc63f8a4e5b6bf3168add79dbd5c88f3bb80e6dabce503934dbe11d54d01e140af3415904b8ee4d9ead27d74d8e2b1085e6f5a9c888da32751d56d65eedb12e2e627fdfc2db979cba83c615d2d2395ee1569d5c38d1fa038490c84cedbebf19768de35461f1ba08bf83a49ce83be32f37261fdcdf6dd79872739ca85e3ae8a18a975bd04becb9a2e624efa5f74d112f6d3597454c5ba73417d5b37c88e372b6c23407e5395da3fb8c12855fbd7067d7e0f9549dd1bc6f619c9238ac3eaf42afdf54222ba7df321fb845ba02f9ef837217d03afd7fc3861c3f8dbe71c379afd5ffe1f5adafc42db61d7768bb6ab95e19ffcf2756d25b5f90fcc86212dafcf22bf29be16987e37b9cd2e23aa8b))
(br 204
(br 84
(pk 8 24 0xe4af251bd57fb875f9077cc3912febe46e18ae826b5b15da68cece79cbf85a27c1433b8622e73587c8704ffdf7982f5f5fd3cfde6f40e5d7fabe392f9bcfabfb34a688a836d88dfdde97cb78715c42e7bf0bfce18d5fb47d4b87a23b9ce5bf5e05ee53b7381e1b8d7e27292db5418cbb41b042e15746dc62bc189c2383732b1b100b0f9c5732433106bfd2df6af91bdf3e9aa785fa3b9c0e1f416f8bcde08a36f8bdf4dc371786f04d58a6f64843f4944f870c65d0e5c393c84ced42e76fd790c1b3988b7c6d27abd0632271bd7fe767db8b6570e525d1bdebce49e80b7c374a18ce54d75bc9eaf5728e16908ae55e61cb6e0a46cb7ce36c8619b625aba762d838f5606edd87038ff7e13ed5884276d)
(pk 9 25 0x10dd341b347943e3fb6d38e090cb703f0ff4db5d34447cc6a961a8c9ab51dc36edd61c462f47f0fbf2fde7b68fb7fceae7d356db6d6a84905ce861130fcedb5a24f27cf5deee99ee96db6a27b45bae76daf92754840d7317d7393c21866ad5c12d158b8fed5ed0f5e0ba69ab114560757edc96a135b574de602b127987d136f6d1e4bc23051fdb6b45ee4f1f209afb5bf7f04ece5415f27abb171145e4b6dad55b209b699dbb504be21b15632a8c8bdc36e231f1d61c92d590f9dbaaedf750e9e30424775b69079de6de825b61f572a7bc91593e55fa724f259d4fa92868dce321f03d27b47973afe7527c3e4f191308d9d84d3bc6bcc47427b2d67997f7c2f1d5a59ebb745f32d144ba389758de6e70f90f7c2fd50f5e1d08285f1f432a0e1e4390f73b699219fc3a0b7464124f0277c4ff31c95af07de62237154904b443476d7d24fa1fbf17c8492ea109557d1c79df05f1b49637497d17dbb6ecf57c109122feaa495da2d342adba0a4a5a6209156adbc112bb69e7425b73))
(br 166
(pk 8 26 0x3e9c5a92d8dc0a1af4def1b76f8938cfe8080c4bde5668a857db3892f374b41c2f038fe378dfa5e6ed0d55e087ab57512f79754d6f906fdce351f1c7f5da1f7cbcca49d9a92d04c8370728e15cdcbe378bd4a9655bfcb7c38d648da17bf43e66ef86f04e9a0f68226ef7ed27b20d80ddab7974b6dfe307d0df2e3e7192139cb65f5fa0b7f1c0380642378aade2f47f5ff0e736394d14d4f25d9d80e21e300f7c5e2ec1749f7b42132f3af)
(br 206
(br 60
(pk 6 18 0xe42d2bbe1c4e356955e032093867c31f1e1c034b83d7feec57a987bf95f4261da6357be18dc644be2a97f9c977ae73)
(br 80
(pk 6 19 0x5f47433990ce23789eab07774d6fa337a74575f3563cecf03b92193e5c52726a3a7a96dee3f8bd2e6e5dd070e43115518f385d76ad5d2e3b246e9b1b)
(br 46
(pk 8 23 0x860eaf31e19f07929c9ecd338d5ede5412beee7195fb6afbdc38bd15eaa17abd077adf0f9497c19f72cec6db4ccefde6b2865c9255f4deb52f0ac6c2ac79bb7cde9128548aed6435dc67caf725f9dcaf3aa8419e272bffb35d9e1870336fe94b7a829dce5bf5e6b7793b9fda77116bcaf72095f96c46f8fe81ef7071ea7135b7cbe6f15ce67ce92f414bba1b7d7eff1fc1edd91559d9cabf9caf61cea3f91709c550cbeaf7ae250afbb25b067a3787358dedf13b9ce4beab)
(pk 8 29 0x7f0ee7f319de96aee0cf25bd34e371276511c0070ee939814c3b8c1c052238cde569a36f700103bf124288eae5584b1781d8e4217ed9ad47411dff543ef5f87f39adb7c30f5e63271de579a600dcddfbb2250eea3b853c61c456c077b1ba36af30e630c65be9a01f0ff4af270c62f412a34c6300d3c457e1df7a20ad9ec4232bb8140eee64fb7dc9f4479c277cf0c57b87139adf49f3bd0dbee7d6d1420a1f87fcfef1b89457329270bfef071cdefdf1778c3f3f87e9e2a9187f2797ac737bce3713b1f67633b3208bb99a62c6de9bc0ee07dd727cbae9ef31bb91bca9e70bdbfb6d9547bdfaf1fb1bd453ef35a514754746c4e5f396f5ce0cf559ceaf2beb695e8427b80ce6bc0edb15d28af1d715c0645c3cc7aac19e579ccfbbc8223af115f96d0d8b422b8d7236de93e1ecf))))
(pk 8 27 0xe5c93d5c84c4ab5dd24ddbd1fa3b9f3ef15f6fcd61c20242a4c4afc61edee6e03e1efcde5221bf4c27ab8480fb661d6c2f4af234f718767794e366975774f5b60550a97496c6237de98726fd044565d3aa7aa13716308e2b8c4d1d6f4c454b7ce7398c31c8fbc6319df8715ce57f9e81fb639bf049c7bd187575b37abe33be701ee5c7be2d99d9eb9870f739111b4b312e282df018ad2d028b7cf0dab148a6bd1b157d302974af16fa652d58a6933e6f97c4455ef61cdcaf73b3b3d70ec9eb889e9ae5)))))))))
(br 186
(br 124
(br 117
(pk 9 23 0x15d5edefabcc2f71a33d96fbf6398f6a41676115a69e3be9687e2f4451e61678ea9a9ed88260597908eaf1d7e3e4bd638ebbd8220e3d9ddb8578235b16fbccf6395a991cff36da9cd5e2ccf30590a236afba87c4f1662e989344badd19d4f6b78cb1ca28def449231845edbaceffdf1d3c5f297289c9ab3be98134912135dedcf521c2f3259f4e0f2df7dee558f1c7b3b03fa69cfda744d50799cd8656f590ac9b8353acee98e9c919246bb3cea35ff9714d9b23f627b2330432638e2e2cd7e491999591d4b28def98e47e606cf316dbe2b4172ea904c5d47531e1249342b9b0fcc599265c6b2b8f7ac9b5f9a90ea38698bd92516fc10e87936c45b26cad7e666ad90eb3b1060f822641f11a95036d1108acc7cc415de4aab1c62475e6daf9c6a7b058925e11d9abf15b9de60e5f9eb03)
(br 121
(pk 8 30 0xe504ec4eac61114561678909717f8dc9e1098a9d5c7ad6d0a2bf48ef5223c71ec5ecc730aabb51ecd5cf108e1c7971b7dd11ac84f36492d918387b3d6e15ba3726a82c6e55748f5bc4d4ba727307a3538c7fdf2c72d81cb3d302dfe9203ded3ccc7adc31b01e9dbbbe5b82c0dbd364ead8f3d963c5633eb2daa73be49479dc756ea326761746f3950909b26767ac5652574ee1e10efb1cb2294f28f0a49539be1e5d789d5423f2abd84e611567a2dc9ce4451850133b4d81d0a32373a964a76c13ac9a8c2a16dbc47e3daab309ef60b63c6eff508fdcc496d908253ba9dbeb08c2228dce66fbd68519279658e0609d6f24e925c29b6d8c8659a14ead61ce85c20331cde3a6b2c99ee8872153d47058fd8f16537ba27c950a3af)
(br 137
(pk 6 23 0xe648f5b717954151c6e6ca855c7493ce497391bdb7a7384deb1f8baf049cbaf0a07ee905cf4e23750385506e0919eb39ff9ad36f1)
(br 109
(pk 9 32 0x7085c44226ff18f98ccc285164cdece1b3a31f3e68510ef947730756262f53abcf410a7d9e51c716f416511693d9c2f5e3c2a6a7b05b3b28e4e7f8ac5eb3d47350708dc29ce7bce108acd40e05964f5ad706c61278da0f73031d5bedff5233c87418cbcdf1669a45a5158ef648da8deb3c01b53abe11198471b52b17a8e299ff366bfd47191d5731d4925894728e5a754f91346e325c45e2ca937fa4c437bd6467830f0f9b54d5fe1bf9ce639c30c6cab6b9ccd67a03f85238c7f9b731c19f29ad45e8d3767a52a751daaeadec21277e959e5720caee903aced87ac0cffdf6d916f64f65ef2a884452ba9dbeeacdf359e8f5d1c0311403a3f98137f9088bdf309ce3ab6acec4951edd88598ee1311b50a59d9a3a37309548ce6e918eeada98ef3b3ce192cebc7f89f7c850379df9ce945708bd233da2a75d7230849c7b6a87b276a2b193d63befca4ae5dc7412bf799f51c8ce72f4db0592496628b3b1241f772b951249dc2676871773bc74aa052889aa3b6e4adc45d5e971236f56f4f595d7e8ebd84591c59cef6cedec8dc8c57920eec731d2599ce1ae57155d72339d56c22cbbc8d8cbd633bdf1df7e10818771e4efbd39cef4398f1093ffc1)
(pk 9 31 0x2340edf4f1d6ee43a315dd5847e7e25bd089e6f7ddcc56943d388e147a91ff975c6f5546ce107cc699f50acef12a82c3c7565bd99ed8e07292a234dd7bdf6b1eb3dd8984067d3dd3418cd9cb7ab83ee7bfd4e83297ad6459feed47b03f7cf72142afcd51b7fa34d6f150cd8b2491f8c9cc4d8e0eae48cf84d1a8570a787e13233648cf35c7842f0a79ee7e1e49638842c610eb4cfd08cdaebc0dd3dcade535539eb2e83f33b02a79d5909c31d8a8d58ef1394ae3e1f89fbe326af1154ecaf53bdcc5aa7ac7ef1308576d420bf903e0519f37f846f2495273dd24e8af0ffcf7d36e9a5113afc1e26a14d51b7ff3855bef173df51b4b26a69b9c662a8d0ab4fcc2bb6a746c6f617fc7b270ff69ef908d3bf0a9ad1b7f9bf1a852ab567f885488c2ca2a19e96710964a681de6371b40a097389f7e32db4688a55158e9ab1c93ee0614abe4d1c6f518a9788702f7abf5d7468675eb8c1)))))
(br 164
(br 117
(pk 9 33 0x5d715cbc66732e5bddd88cefe337a8e88916390d82f577516e66c7a67fad96f0a0b485f796457051fe27c16a2384df44557636f5d0bc095d83184f7855ade7aacf5fde47624bb70b188ca6c96e9a0bebc8e0ec16bea85114cc9ef7814b32d1ff677dbf18817fe30ace59a70bc2f7c914d35049605d9c4f5bfd0cd3b8c6d012c7d93ded14145455735a0e69449b5b184632d01d93e0acc7fb3d52ceb22dc19f6fcfc22cbc573f538381689dc8b7e0639dfd6fa0e380566f90a77e7fab9a3ef18416bba14ac05978c4f72ffaeb3aeedf18c281cb7b3b35a485e6483595f9be7d3262cc3df5588256706d1dd9a5953cd9bf04319b20cc95bd96e6a8db5bae84cf6b3be2c8b05a228dee59e056b2dc2d8ae7621a6b139d99114617f9ca376f15fea335bc64af4e0702c0c74638e6a998671e082adeec4751b33b478f2a2a2db863d4519d44d2766f94c0b1331dabf49ec455c6cb2bf08a135fbea0c16ae0abbf8f03acf6f37fd93ec11d20e48ac18c8ab39abb60a1598bf59d904562299f3)
(br 121
(pk 9 31 0xcede3a7c6f7853e9335dda2ecd03329f2dae55953bd9274512d489a72da073f13cbc0f494ecff0bd8aea84942cbdb34092f0fd993845c2f2a0791adfd334d0b0c59a02835bcd349da84064a5216796d748bc451599bd935dd30922cdc8174d0ac75b0da591347be5b4ccb6fa53ba312c9119958c8bdfaf107bde467b4528ac789abb954e6922ab795e030deb22289ecc4f325563c1ee3237b164a455fe1dc2f1712915fd156eb6c3747c20aceecec7b01a9c6d159ccccaf592e917be2762f0b1476632f90493b4b2de7b02a9c965d0193816199bd1c06dd8ec791cbcccfa114ce15196fc6214bede230b0bc120b39afe675e8b48469f78814664a51ca2321524dd6f114a3242f183c4ec75b7216429e135859e1af7b1b5f4c496e52db3416025888af6465aa052b81dd48e96df5b69b0cfb8c9e66a71174cfc1798a9df2c77b158da2285fc64f4047bdb048892c0c27cabfc5309dec33ea72d92e879f)
(br 137
(pk 6 20 0x12d392ce50669a551face32c791b62822f236ae2317be4967bece32637f0a8dc1442d226ebba4737ed5)
(br 113
(pk 8 27 0x18acecd1d93b252dff2836f92c3e05334cc95be4b41ace2b52570181e35b10b11862cd9b0ae9b7c96d52ba0cfc1f8212b37239f099b65588d7065e0e614c4533ead993db6c50183df2835b873851795fa4232aa4dc1f0295c6edd392ce2a8dbe824b018a4bc1e231bb8dbe80a095c65f2b79f85f06f759198dc6f51955bade324a3d88d9b11cbaa3372df4119cd92c06830902dabe6665974ce567359456ea72aa0c45199583dce2c8fb149be979c28240682d52782ce9ee50f98729fbe6b1f9486e962cc1bf)
(br 105
(pk 3 4 0x3dc91781547)
(br 135
(pk 3 5 0x248ca4e1ff5fcab)
(br 172
(pk 5 16 0xff3df0beabf867cbae90f23256e8fcf33175df134a22f)
(pk 9 32 0x1986e1594ad702bea0feda6d5ee998c28adb6055aed1544ab4b15c218f9ad715ae252afef3cc6f35c1fe931f8ed528e04abe14b39fb30de3b93642b3593dec7293087bcde14e77e61bacb4514c77358e89c3bcee2d7a4280acf8fe8c5d451396d7bba651dcb9c379e87c2f5ee6993e1ae134f4135294cee15a28d149a6130fb9efe15bd90f8cf985367ba9ee7bb945c51a35cf8a59e8d15a8ef357f0bd96f289edb481ed3629166ad7e1c4fa8d7e6b851d369c9045c4c9693cf83e3be642b8435cd3798de309de5fd45cf80dc856467837cffe0afe88c1bf0bde57fa56d59e03dbd791d29f51c29c4451502b8866e4979e296388a1f1695792d1a6b2cbde063d9495c12bf33669f9f744629e92f3aac3fbba79f5cf9f4a7fcb7dfbcc0ebba34ff6ac85de81f5eb756713f9d1b3d474dba9dd1b57814aef12adbc7b52b3ba80a4e37548577f2405492b8dc95ef11f98fdaa272ea846d0910b9afaa9c6eff2fc36c7660379de15fef6bf24a79c28cf3ed9e4919f1ec9e5facf99c2c70c39a1278b339d2438ffbc52857818cfb357442b94aabba340a4679752493fe0f688c219f46e77c1cbd8ac6ed16aa4a0c12047571cb346aee3dbaa79acbadd2f))))))))
(br 172
(br 118
(pk 9 27 0x9a5dcbc8df557a0784facba8d5fd35c2f26bd8f6ada138774767d544a2c7b3d8c27789eaf30b4bb917174ead5602d37a17c92573bd81e75c0b51670c6b6c4d5fcf5b3ce19eb455388707f1e2e4f8a7a411ea2654f19d7e12bd251aadafa21cf52bc0f6a39812e35a40f36ba67090fee409892c95d322a7136cf096bc1c2af7b09279c57ddcb0f4d21c93ce514595e032311bc71e4ae7751e2a12ebdeb5d613abd4269522dadae73b1ba6cd70fb1a32ac0b6cf0981c96e77dbff18ef38cab3c7cdf33e4ff0a35b65d1e64e4d1e2ef18f5b477d7a708dbbbf8950abcc4e1dc5d13454aebfb84bbf1a2c78b15e4f7722e3841df8c9f57aa7739742ea864a2dada275d27c65a4b6fef3b3c3af0bcdada8db9cfadfc4d22c1dec209df28eeb3a05ada073188a6a62db2eb9d7f53be83b8de98b9deee1469289a077d675d5edb5fdf44507796bddb8f161e2c3bb849a7a8af40a7ad6d4eba6bb9f8d565127b7f27b611d582d46f8b4b4af27ff)
(br 117
(pk 8 25 0x3ea17a0461114e58f09b1c7535caa1567427046a976766b249aa51ec93c6c48b37f9c0f6f3cc55155febfbc59feab1a60ee726aee22ca97735a48bfc4e338de27579b4c5d0ee22da9c3ecd9e3c4bdeedc25838925e22db93b74ecf7bcadab78fccc7d72f7b1d6fe3ddae073dd47c48b19d81f9e2fe459d5937fc01f88ac951b116072685a3ead36d245c08cec779c0ee5bb4db4b9e7b2cf92a77bbcd1dbfc9132d)
(pk 9 27 0x2dc840f9a989cc84b7585c2b3c8b2303ef872435e3a0fc1f32ee41e11bf67adcf6d56d99b7c8ddcd64a07c948f0bd55e8b8a1c43e3cb70a67ecf27dea5c5ab1e43a3f13848b07cf443acffa1e7e2732551c9f0183c1dd8f229e917ee11042442297e2fa811f9796e9afc602d3f5eee6b230790fbf24524659e52cecc53d7d7750e7a310a36524fa3e16f5c6b783b80dce44d67be3c264126abc13554e66b231f21c708fb1e0746d5ede9ac9d3d1d492a1ca35e7253d1692acd37d1c44e2a5117919bc27ff10e21c9def3d9563f4f466812abfc96b6e7569e8bc0effe17b3114f65dc67cc7bbc933bbdf5e22c270cfd7afe7f1992484957f259afc4c78e6f12e97afe66576f92f354e179cbdc2b5a42a870a9357fe310e7103853d78d41caef16da771d2515c959e09ebd56e30f1bd7d115067b17a5c4bcbbd784f8f079cc0edf7892d9d837a4b6ebc0e55399dea77195ef17ba9ecf0bd9a770877c96ea0de3a2f54e669dc54e6556f92dd47b33b6987b37a1c756f7fd703ee9cf22c954292c7bdcd60f6eafe7899dbaa3b1cf195b473cad9e7d67a43a31197)))
(br 228
(br 104
(pk 7 25 0x10af3014a68757be4b41135f516a761d037e42bd9f56c46e39507dbe829b22970fcbcd56230e824a22698b6943024211e7085c81c9ea745b6c66a9fd35c3f849778d217e814ab3db510b4e0566f1)
(br 60
(pk 8 33 0x14433e5141799d5a20ddfba6af63a2cc8e62db6d8c123d8df5b72df45024870a53a885a437564329b54298cd8114c3e0fbf639c813e62a52db6ab740943971102d28c29f5216996ecd7b08169c33ab66abd0c7b4ecec3a5dd340800fd5a2b551db30ff0b48b08915c29eed72d7050976e6aaf79a0989d599844b456abeb771fc35852f053b3a040eb5d1a5d08968a16d4764f9c5b75ee215faee0559)
(pk 9 30 0x431abd5bb253951ae8a3f94e91d5e8bc42112756b5fe62adb178fef7be96df5049a2bd4e5b70c642623fbe9496eddb6e795b535def0499a9a4b9e6d5bec39d6c273cebb496f24cd4361ffc3f5fc22535c567ab69315bccdff6b97e9e0b422f6d3476f102b8401e9c6f7e2dd4f7e07278a8fd6b97e536df9a038dd5e36f9815a2d037e076a3f94d3727adea24a2e73578a8bbdb82d30f5e3f6a22cd55e031f836b88169596fe6f13a60a094d70892131d888139bddf4e4b7f11fca37e0527a90814b1fcd67327b9d6712c897ffb7e2e84897e205315bd8e2ab61516deffde43114d945d2ec3b349ef3357b14d53ed8a2eaf1edd37c5771fcaf2e9095eb3def05b44b0e145d45de0a2814529e0ed98cd9a0384b6c1f33f793c42051ffea418dc5652db51c06f157989ecbe1415b598f7dfe142ada694ea9768987af3fdd58d604b783ad719ade2da7fc6b769d1d93da28857ebb815c2b2317bb90c54cd6f35084ada9233ec579a0ad7257f8a6729ea8ec1dc5b4630293d35cf6e1d5)))
(br 188
(br 60
(pk 9 26 0x315f902ccc7fb9677b0feae1edcd797fce1168cae1c3e39cfce36ad5354b61f75640ed8955c39477e23f3204e2441cf193eccf6f728b87c535918889cc54aeaf73d097e061a387408deaf5ba3738e4a88f8e08b39cc887844b24e0cc2d22368c2095b9163f96cf64a75492cee83fa3bc3adcc3a2c1210f875bbd919eb73db6d19741264768a0b51ae73c589c3b9d5945c533fda62bc1018c3ff9644e4f8f636a945db4b9e7b9e845e1ecf07b77e8398515d652acf11c9110789659039386bd349a107eb78f119501cb8a2e1d36b0115b579d7e40411d5c5fc2d850a628bb4d7e095585b44b355918f67e31c767af42c997b21957b678ecc72ff677d7b08b2fd577f38de2dd587d6b78fcd4a6e328babd639ed88c47d6d4aebf4104f8edc4b15d9b1dc6d55f8ad1ddae7b22330b6de683155bd8e55718c83816924c4ef9b10ff5c29bd8cd9d8f664ae233b2ab738c557f27cc9ea55c0c3)
(br 92
(pk 8 23 0x1ac36e9d582a2adb586fb362a37fe9bc16fff5bdd92b857dd9dbc388f9e40acf0638169f1a2def2c8a536fb8763ba6b62b3108b574dc33324d9c3729f719ef88b27c0b6ff1b31e92379d5d26bce7313e720faf16cac28756fa5c4711979b91522dee5b4dd849b2c945d67435ae29ac222cab8c1e81222148b29b874db9f416f87f4372dd2148ad708d86fc1f53e1f2e36cb2750fc388bcc54fa7125d99380ce1d01fa807be228646f9ce7278568844a6817b)
(br 52
(pk 8 23 0x1a89cb36791a1ad72bbfdf528f3abca40ea3a3b3eabb1cb66a2d92ef67396c88f767897fe27e3b5916ea4096adb368a3aca3b2361cae077babdf67a2d99f18ac33c39c6d4c21133df16722066680f87bf28e308e21aeb2dab3c1e077cb1e5c5c66ffd138956c06e472239711018447cb65473e381c04fd56eae73a88a2eba35e339cae1c28e719e6b6deee309461af51caff4070a6fd84855b0eadaa0939ade5b4d9111abf0e2bf0e1e03fc79d46b9f0ff5fedfb3a040e0365262271855e2b371f9ecd4eac06332a81971cfef3a7c65176ab457f7fb0ea240e75629a061cd7)
(pk 8 25 0x18fea3b36e5c95ee07bbc9f139162c9870e2cefd78deb5071eedc124bad987bf165cc37f384a7d60373158a3ce26deca5654761c89b616bfffd5cf59571643e54622bdf9f7cccc66aa2ab539f1c5432563fd1dabe1c63a89ac56df078674836af25afc7d70eae1f2912af3106d8a1f25404e7e861f715c573763cb9c637d8473be352b16c1c5fc88af0d2e9e96457a2e353d9b4b3115fcd8678712b526dec6f1581d7e308cd7e5c4562c60786df2f43786f72fae1a6cdef6d95ef6bf16c1f0e9d95ea1114335a88af3533358de4b6d2073d88d453ea51722c6f6d8a81e9129b585eedf15afd480febd22df152bdbb9a3))))
(br 204
(br 92
(pk 8 24 0x62ff86f3abe16987afdcffe3ab6ae959d5ffe5e6ff9b93ff1e62eb69d44969ee8e5fe169f7dc57bb8ead184f9cdbccede64e7b95e5e544492df7d11048dedb850168fecee9b1d6f79b54ae5d4b8281fedfaa0bf559d88a373eb0b7aa6f2329861255788a4b02dbd36abe9ff5e31ace420c2d4e5774313a0c455792c1c579095857b67f9a96d88d7a40a236f5050210d7e3861527fab87d6a6b6c6571fd7fbfc38831515ae1c45bb026aaba7757acefadb0281cc4565268b7ee99b)
(br 84
(pk 8 35 0x1876a18b527a6c1b255b6f8535ab8fa65be0ce67d7af11496f3158d662529b1f9cc1b2557748c3c1847a6308da71cb96d0120cbdf56f7b2e9b7202e9a18daaa2a3f88150db9144df1f392f5e21d124636bd9476308fc16a9a57943c735ce982b559dbe74f1c3192cba3f28b82d620d8d4375713abca2e3ff99cec39583762a4840dd9a8dd26b6f4e63088aaf0fbcc7fb1798fd1dfedb82d038ac6d17945b6328bb8c87f5db09e5686b5d0257028b6e0d96ecd06e892ebb89436dc1856c55ae6a8eede815010855df507872dc7f3625ed8c7fbf0fdd3312ebeac709)
(pk 8 27 0x1674973908aabc215356f68a523aed8424ee37495a75472e9ed8edccd1ada2916d971a7872dc896eae72423f8375d2b978ba972bb755b416d73e7a19ddbc325d0deac9e7385d6b5e756bfba686073174b1ca78e891d58e61088e445740a4ff315cbad56d8c0ab6096dbf4b31404d46e2a97178d34b897870f85e91211ae8ab857a42ae6689397e612fd4dbb1c527993d7a7a3d5827a26ddb493f54431521e3039675baf4b39871a649c387d06ddbae7b9dbe0a909131084571cbfdb16d016193c35a256c8b834ebc3edf34d1792d671af48b790ab81d873198763ad8af4907651759cc65b03cd95b4212b13ea7ea5f814517499b09)))
(br 113
(pk 7 27 0x4630e71dbcd6274ee95647c9e864ec8c738713f4c27620760a723b3454c55236b6d983c4b0323b07c0efd0630eccacc51f974e58757033bf13f0fa6e75c03051794892afab8edcf17d5cedf05ae7adcb6595face052b9cc945fd30ad5)
(br 84
(pk 9 36 0x5261ca5b68174de22759c0a279fb30fc8a430725816df816b9d8c87db605578bd9a974374c07fa8190c0b6e16cfe0ce77f83f267d1b6d252535feae5b5122739627f8892dde222988ccc57ee9edae85bffd027221189fa97882d73addef2bcaa181d0631f192e7fe1fa40b4128ec4eda4637d0b6ba57ef7959d30faff91412b3aa2b9d998b653c605ac4e303db94db78ac0a83c72bc3fb3af1099cb82473f24b851497f16da02831592ec44ec725e8d9cfa474ff0cd0ee9cbba4a8c5ac599b1bdc392e872bdbf989cd029efd165f6ce511032e4e7db70ba4df4e1c564b97902c412b398c721665d676d82d04adfea4b81a0c6656259b31f8b30e0718d36732959d060300d67595b0f8212f129398766b380fdc1fc06b2621d8faa57b8bd5ef13d55148d6731da47266638ee7038b7b3d0d739cde1befeb72acb0a88b24e41aeb91fa877c2f2d81c062b0871d6e833119f8c31ca1df82a4a3f114647faf4d8ac513ea918c266f2abf694d8adefc63656c0f2f3dc9cafb75f806faa6d062b31db4f7b)
(pk 8 25 0x237fb5b52486e51f5958e76936c7a295ce3d50af3d7e270e31510dbc3c5e169c7ef1ff87098bc730c8dada2a13c939b75be1ab61dbedde17d41d9cdce7ab0ee35627f730f5ef67090dbff5c7e00e8186f639e1ffb4cba35486f7c63f7bb94699cbba37dcb0fada8ec17f1a09512e0ec3975b49eace6e76fb9e4ef163ea57bda057f15f4574d7ff0b5b51dfc58bf8abd96f6895d7e1e2d0df16eae9a2add3911efbdf0b69f101e86db4bb6950b7dcef6e78f75e571c64dffad23dc96fa7751c268d35abc8dba725715e157a5d1647375698f7b49c71b7bb9e26ddc73a5c7fc60b6e8a575fb54f6e7aac268283d99952e95c7ee9a36bfdbb2ebf92fe2e37b8e20d359fab9df57e29ba68bc0a0b70f61)))))))))
(br 198
(br 124
(br 143
(pk 9 32 0x37c72b7295f1a9cccf81c26945076ac622b9d82496bdb504206a40b570e52b321910ed86f19d506f3bb85ecf4b963c7b3b49a729654eb3dc24595daa2937287a4d9df1edac49594eede948effff706f8e4f59e88ed16aaceb7965bae16f54ef71cb535a4b300dd43359bd8a42caa7e2e9ec45038c8675501748ddda09b363cea3f359785e0707b1c75013563ceadd1afb8fd1837d3965da2f6a99ba5eec79d47e4e3dc2d4e3b5c245b8e4f3c1d8178b924bc0e15eabea573958e17bd84264f7ac85fba2486fd50b39884fc2b17a7872d44e352b1a84a776f8c2322f2bb6dbd3728433ee113daa7e6fee925a96598a176978b29e5bc9472e5bc276f958c8f6e51ca0639b76e93d00e4fb9eeb22937bd26f71c126e3919749d06fd2dd2c9d465994e2b76a3601ceee963f38322b9dc07b602c0c0ed56f5baa13a8bd2f3dc65ac19f41461ee42529b357b32403df333c88a6f519efb637193f5f)
(br 101
(pk 8 24 0x277363f7684dd203468dc4edd279cc3787d6e5d6f4f13d721a8cda34838da9c6e2eb909a4eb3c0b46ee9fe8df48e40f7c9b6a584d5ac835b06abd7737f9ab3fe4b7a6b46c73bb8eaf90e6988ae36a53ac94d1b9ecae3dea9980bd21ae53df9cfc7b7abb8067363ce97e677bee47ae2affac2e9abb90e7e164cedcba475bd4da843eed4684c7e1e0bd6f4ffb0c92a8565953b7a662649df1ac6e183996b56dcbf01934bf458f5f9e05e2e3d7ed3374a34263f27827f83c3f09c13595)
(br 178
(pk 8 32 0x36e0c9259a896d313bf647f17485196f4385eb5954bf1f1ebf89cc7ae6e430f1bc2152432b4682b5f1ceff7c235f3a07d1a790e3663c6a560f8dd1a0b2913487789acbf7fee159aafc5f3a642b972ee1ebdf97e7ae6c8dddafaa9df475c56db7b8ea5c641e5b259aee883fe10afdab7a5f2cb7dc96f119bdba5fb902a5d0dda59ccb301382d47cb966159fc0e4152b7adc2b6b05b7aed2c950e609ba3ee7964477e5b6d86a5edbc5f0b37f542b2ef7e901686b9a88ba24f5df586c7bdd1a37956f121c976b399cf5959e2deee9e59ef52dcb773de30c9fc24939f1b724339f1b3d7469ac6f2ace6f13d608f5c4b47ba1ebc9059caf84d392ad8f2c873bd6993c87ff2f)
(br 185
(pk 8 25 0x7e6fdfb6c4573c4e2b1ab93455403390f718b72e4dbd84cdb3d739768c8ad36e91b9ecbc7ae54d624978fc64425563b8c06bf0d52c14f62fef8bf4e5fb5c37f856034363afdd3ee493db6cd37b8f86fb9bf0866dfe468d6d8f5da9ac2bf70b26a9e3e2a2f1ab8cea835bcd6d5178fd36b66acb8b634d21521529dcf4b9b7c3ef69213191b5c62f769654eff01536b6db1eca9abee724b2de4b866fc1813f20318bea964b6a58fbd)
(pk 9 29 0xad24dbb442051901ba7a63aab4ef84d2d078d571d9cf68d1ba5c67b652e546c4e0869dc83b06dee5b0f964526e1fb30be5ef6059677ca3a79ca1178c0b2b0de1fe91a6be5114067910965bf7e495bc3f4b1c97ea85ec7885be52d507a9cb245ab180c2a2f5b159ec7af7e0a2ab7a5fc99b78d9d2ee63d70788c9e2f638e654b6c7b74e41eed4dba46eb9ba77dc2dea1d9cb39937ce52e86dec6c7ba70922ae621b38bc3ef72f8cb1dda976fafdbd43032f40e572f1289a62f4db8d1b2d9e5cc72b56cf0f9acb2df7f8f5df2bea36a7869b99477645f268e761b3b852e3961aacd5014672ff54d57bbd77bc15fbe9c5f0b10fbaf143b3b87442cb54d5da7e0b50b8405a3864332698a87af08d70c7ef92959c26d52cb9eff56927acf029789a70bdc9c3adf97e9e5970a182d8eed25ef9c896964aabf029cae7ace754b63bb416dd708e7be5393b7adb1fbdc2f863d72aff030168d1af91d35a8e2a72d5019aaf82350dfaf84f25ba8d83c5eb0a34d6130fe18e9e2540f2f8151b1fb7561099d40f2a0b7fb1ddadb0325a66080b7b93dc6054d833ed5477c965cc54451963bb45f031fb7)))))
(br 92
(br 204
(pk 9 26 0xd32b7f909c843d279798be05aa38607e846a11fc0df94ffd59ab1d97eff2dbea9d239bbbe394be89b49cdcf051bb21fbab4efe31fba7dc388f382f204fc42c70fdc656412af30a611c0ad3863913886bc14856e9e3216ab7cb63564b0cdd7568b9e7cb24d511108b681867e435bfccc3a6c7f6e888fde6df247bf69ab8ea9739b9d5ef76fb7444e40bcfedef24bb9ee9a5421f325cde40ffb0e1621ffb54b8beb14168c3ffd390215f55cafa934f219df529aa241688b9e7847d6af54494d1f85ac21fecf0ffa209afad6b83b68a19cbd340b774a77d79e050db3f3cafe52fa73151843b3959e5bc61d51bb9c11cdb6a95b758e3b65d06c77b2865b1788a072105e676c3c0923ad774d7f6b688ba891bdfedd04773b9e163961daadd038af4f1840bebc383f8770c4edf116e811f9f7e1dc17c3769ca19dd538dcb88238db860b2b6f9cba405f31ca1bb56702df8d5ffbd7)
(br 172
(pk 8 24 0x8234f7c72813c77f84dde710e75d19ce40f0951a7f440b9e37f0903da157ae15af62e70eecb88655561e35e55ce73231bcab41250fbe9e28defb17b3c731e78455cee7bb48845e2b5def68b173cf74e7bd7b09fef1c3817bcc09de1fe1411bc92e5bee3230af69c3872afc497698c3f1ff9efa2157ae40c362e4098720574c3a76e92bb171ebf3f1abdfe4d3c55e574cf3d7b084463cdfbe22e69844bf7473cfad23d89d722df5693d71bc81c3b9eb0bff8c563470cb889ece6df78b9d8727)
(br 188
(pk 8 18 0xf2af119abbe02daf191dc60f2e237bf3c9a5792e6f6bdce4d7ff68e326e1c7ae31e464de3579c8f5e5c0e05dd30e13d9e135c88999c476c09a92ccd5a40e40801275f561855bd7f79b492eb6212bdcedb2d81b9e2af711a08ce30885bee78666b259593f0cf35c9ac5daa3d7d130e5656977987e914de62049a4eff5fc0bbb20a673c9a6dea8ae18a9cc07f72b4a5ed76e8b89125deb92f5f6100ec3afe739d75aedf116e815efbf)
(br 48
(pk 6 17 0x87244d786c3abdc251d25cfb4b4d775f99b1dd25d1670ea1e321bd9cd5ee52879e410f8d3972ad125f74168888775d7ff1)
(br 212
(pk 8 28 0x397288b0e1366b8e5ff2efbe722246c3a67a841dc9761da6e52ad8a29ee4d2b4beb7b0f77af9ae9af94d310beba21f572abc31b426a04fe2f768ad2f5e3b3744d3fd6f234842bc79bb30c075b331efa64ba1b0eae205ba22d456573dba67ee57698f9ae03b6a7b6d99bb5d2ea2fe33b47baf11b0e868d8bdd2ea61cafe61083df4d4552e37b0e862f76c97f87b1bc42b179d39739e33d7237dcff5257e390fccf7bf74b74f32303c270b8de2376394cad23df0a67a3b23b5d57a26bfc53d5354d51355f2e19df1efb58710938c3b4c6a1913feae66035aebfabda2fa96bf4de104495d741c4536fe36d87dca35dd3fcdc396bd270c7622d5003e17b9cbc6af410f88951ca4d9e2715c53f3369bf59)
(pk 8 21 0x797af24e6f657df0ad98bdcf07fbeb2391f9665c73d21f9ced88dda0ec6d6da04b2e7df87eb649fa71ba4531a637b25f5ab5df843f8e5409a7c62f4837f57956bb9370e3d8db97335fb0f240a4e2bba4cdee0f410f96ca869ab81fc234e057e73c148136b14513afef16ecb9c885e3f00e2115f195dcf46fb4062ba9a71ae856e563afc5bc9afa82903e240afedb02b173d77b863ddf52e467aec74315cfc6ad990caf8c536fa3b016d0fdfd5b4c5326ac8acf6dd95696ffd4e97d1096ccc03862ca372bfff))))))
(br 172
(br 60
(br 134
(pk 7 27 0x42756f9b20f46b9e27098abfcdf86922b739bf8e6fb9351a845b71f1af4c87ee3928c08b0eed79670ff758bb309dd78424e9dc956f2e397687c6affef83fee558de6fcb843e7d259d2c434eed4eab78ea9480d9c9debcb3a925c47dc87fe378b7c37f9ed046f13c912abd7c574b2f)
(pk 9 27 0xe9a6d2477fe791549d55aed13fda6bf813cf39de2e4b36c6ae05b026aed90fcd1633748bd5e4b1ebbe2597084e9466a2fd7b1c3e6ecbf688b2cee11fdbc97af633c1c91b228ee055e1fcbceb9035a42f45a35d21feffd73eb9990fb5d222df0ffdc2f7d6210be343e17c0b6c96ae6d83b5380d5edf2f816ea96b80df596f45846b48cec5c03b3a91cbfca22f5fc414a0f7f9caf9a6c5dcf40a5c54dfc617daa8b968205a654f2d531797e3559c65697a88b6aa70893dbcdcebfe1c3fdaac388842d4bc5d511cc6ab187dbe5fcaf2a1df8cbef35fb9d02afe973b276a8ab386a421fed0bd5c1b4470860d8e4b6a9ff7e2767912d17f32de8611c21ac68b01ddf2cd7b92974d32f5fdc2ff57beb7cbea42b4e0f66d71fc630476fbfc6721276533e8153c60eedb5632fbcd7e0629969eedc976a9ed8bb35bd1ca092ca46f76afdcf351f878aace33b3b6bd42be73c89a22173c12ff1bdcc210992d8bbe9e412b39792443ee73c24d0cb9cb238ab796892fee11273c2d6d253bdb7653d811ab40a35fea76d29e92c95c38727))
(br 52
(pk 8 22 0x5ba3b37c97aac5155a50c5d8eedfb74b83b8fd35d5a5b4f89c294f370f3c7b9e8bff308d39edbed512c811f2df7d2fc2f5c817939e4b93a07fc2a27c5c0be18887ca215f3255fdebd843feddaaafe11ebe2273cdc286df57a5cd304ac2f19681ea4e452f2d0773bd7f5695848d3d437fef4d53bd7f4f5fee10023fec38beec84e4b3bd7f3c83ba7a8edff870a4251aef5f634eb9791d9f902f65bf48639ae6d2f27b24babc2c5f8c676708a9ccabc68d0ab4d8bb556e37be8e77ce15bf8845e435e17d46bccea7a15b08afe1799e53d6ae1ecf)
(br 68
(pk 8 31 0x17a5caa1b7dee92f31ecfc3f91701afcbe0840d8e3d526fdbfe2dbb76d2d5158a2f58c7af6f354fcbfd7a091bd094cf38b5bbdbccbfaf8b708df80c563f8ec5bf0b3b73b6cf65d273eb9685bd9fe2093eb6995f3d25a1265a5ef3115d2bf410fdbbde6eab8245bcb6d72bcf5d05cebfbe87fb4222af373a1ab68bad30893c67a5fb08217b19d92f54def6afcbf5a437debbd9c5a7a99e8edee579a80edf1715cf17b5347d609569e78155bcba1affc2df2b4912b4ee8af04777b5cf46cf2512950cebadcba004afc5cad2facb781f18f1968975a5a2e7476bfa7b870bd7f3908f98d618acd53f15d27b41179e70febcbf1fef8352f3adbb69c39e66a3f29a0f89dcf7e71ef9bfaa33b2f15b0ebe8b)
(pk 8 19 0x104b725bcc887f5e1f7d14e1cdddf2fd7f6f494ea2ae7a7a4637be9bbeec3c6844eae797e7e5d4b41f03e45180d4e75f337e4844a8565cbfe1d3b17f22a13da771bd24af33b688ded5409c8ae565df4d5c392978f2112a3792bea7a92c3a5dce75b083da77be3f2b484bc3ba698d702d597057852d7992d359cc1f1787bcd35fc5ce2981221c6225fc2d16a99a0b9f0ee7c3ef7739a6d46a7f1bdef3c9d4df92397b958d835b705adde1d1725c444b5abcc7e93baa70bf9e39d53577c96ab480108dbbd73767a7b8977f61ca5aa9ea9d2db0bd40f6eb1761caa5fedc55730f8ae398fabce5f5daa4b6dcb738bd70ae5eb773c2ecc933b5d71c51b39b55ba1e7ab443bb9c29ab09779ec5dab3d5f))))
(br 94
(pk 0 0 0x0)
(br 52
(pk 9 28 0xaf07d0496fad16fb0e4e0bec3e89ed1d9239abc5c768ef592ced32370d5b52fcf1a6a273efe17f9f5e2cf7d6f521967fc56dbf968bf7ae1a6444ebf437d4bbfcb2adabfc098bf182bcf7f8d359719ebab497c090024b6d72ff6797f6ad5ed1b08f5dd34d32c92d13d9e865f3cac25f8384e96a5cbe863096d7e1ddc6bf816dd02d59a9b57afe3881c970f25fb4a2d163bebcc799fc30ff7c39dbff96f1fbccb6462ab2139a6af25b442cffb515c39f4d59eb8fd7f5f01cbeff3d7085ab68814f6bfb9e0940843e67381f1c032a40ede2e0397d7f408aa75d4887670ff9d985439fff0c8c0adf1388f68c8ebe73b363abc69c090cef63f9cb4ff59c458720c083e54f240c76569b5ccc79af2f959e67939fa25f1e606fc9a7d3e5969751db8d3ae7484db3b30cad824236109b6e4b25b7e4bc092daf30f678a2f538c67d35b669824f57f97d876d2f2194764686e308a5ac27af5a4af39e095d5)
(br 228
(pk 9 33 0x61c1f511abeb28591c87f52906a9b3cac3afe05bac7699da532dcfa95a3b4585169dfe9c81d51fc9a050ad26a2b4ef74361ce4813de38da76ef41b69c61323f934cd477028da3f93d6ff33b56ce6d57bcd5bfb399844a4909eaff3abcc54e53ae83291858766acf00fa7799ea5f184eaff26b23ba6adedb289cf663d77b7bc8c7f27d797ee2c215921822d3b347f34d15b75da82f31b8c67b29c257e81b3975b62fe9db76ef788b14dd34a4a27b1bbde3f93ebce2c427e5b8d3375ebb54004123f89c9afa9ec224e2c1d8a672a04b2672dc42092f354b6a71bbcca717e4d1ffeabc3e6d4d718d9a7160a2851a7db0186e5bed978a7bf7d4a6828a2f210bebf40be828add61c7f34c4e4d78b7bc5be9d9a298bdef1fc9e22be2c1d9ca112125202ac8b3a0ca5ef10a2ccec70699350272c393cf5dff7e0363b17076229ca52597c58bc224a6beb3d8382e902fad8bd38f60a4be38dda763b6d7e727307672af98bff85fdd90b4a7b7000b3178fe4d0fd64224ed536d7)
(br 212
(br 36
(pk 7 32 0x2a158bd5723e956359d11c644515fb45f5274e39b7a24b04718412d530eb615d7cb76b7f772efe6395aa7e0e5e34b9cb0e27eaddde60b42734c1dc7f6ff516cd0256eba5bbd535d024d7591ebbd8b253)
(br 28
(pk 6 27 0x353d728bef4948ac7e0ece517b0e864d6283b8251671ac88b2c82d27bfda2729ab9e92ef36e97c7ec39a6aec5146e95afcdde9076e9bc25bbd4e39ae6d2531649cf681)
(br 20
(pk 6 27 0xfaca2b895d5ebf9cd8ae7047354ac21d116f758e6f7a45b37356fc6bf5e77745974be7a9a335c517597f90f85027b)
(pk 9 33 0x8b123bec6b72cba69ea639bb42e74d73d469ffa7a476a3c61176f7e4ba3b2b1656f6b9bb7fa71a659d1117aae10764d3d8fa9355c0b6ddbbf494bcc8c7e0011795bde15c309a8611c2687617eee8674ee8aca78c9768eb6a897fa2c2b9355ee743ad2c737598badd74bd95f6b8003ab35deba04078a4f5c849a091ebdfbebde1ab7af0c8c9ea24d37288b08b7d6a25f2974123fbd75fdf51767a574d73b188ee7a99e7d6b27a8b2031794a5c45f4cc56573df19aa1db849e748fdbe2b194da5f74229743799d8c2bfa93dca8156d05b533c12fa97cd5bfcc507ef776deed38d4beb0ee9a92b3bcd7e4f3cc93bac52fbeb0f6e2ba5ddc7d8dcce9ac50ee357aa3cf74e57f3aa5d0daac3b849ed315f7734d8abfeb686e87ab697d241d9cc63719d8c966ae89357fd16c514b77b376d738dea57aca05c89116533e826a2d35c5447b4f56d8bc735b70bde511fc9e3eb2116d6426965be7251279779ce44999ed024e159257ef33d92bd2b5b9243b1cbc6dd1b857e67de9bba2d8a28a286220900161c4eba5fca2f35c13dbbd9aa6f775ea8110daac9f514cf5cd58b2e41b5fcc3a2ffcb7e1dd9))))
(br 220
(pk 7 25 0x9d77b6381c6e66f8b74a9e5dbd739ccd64f0294b6c44b615c133432ae10a97873934530768129ab393dc326fc2b5fa1ab90d6535ce50ce9d7e2b029ec1dbe2cb29aee1394ae7e5fc59c39cc56bfff18b9277405bf39394e3c739acf7718eed5ff09cdceb3a48256ed6de7805bbccf333c59ea7b5f)
(br 36
(br 244
(pk 6 17 0xd6fdb63f1cace8c8b19f1910c7be97a7138cd64ae2daffde6a9fc5f2f16d3c0d3e336e4ddc7e8b06bb76e0b4b3874d714f256cba02af99fd191dece3117e1)
(br 72
(pk 4 11 0xf5c42b75f25ace6adf96df58729a56d)
(br 240
(pk 6 21 0xa7d52b8d4acf5a77d334d76af1863a247e71e68a57466bf57a5c9ea24aef5c5babaf9c6b22987a9161d2e53d79d4b22f2797c9c5b90b9422f62b9fdf1681)
(br 48
(pk 5 14 0xde87ce496920f914bb0e6b6aa8aec3b4ce33f017e96c12d5)
(pk 9 36 0x62fa34e477aa4d2781d02b72b9ca3184494d7c5a3bbde3f8bc0612e2335c81c3b7c9afe64d0aa9512f797ca740b9e633947f1cadeac6c392d5c2240f9cb0ea7408448ffd36e3954d0eb02b70891fca697c9c3d75ff8b0d4f2a0d58d6f292f38cfccc8466b21aa13daadf17f4dbb8c0f93774580cbb97cfd9a399ae5d1ec80e564f63bcc4efa421d6d38cc28b74d7c582d6d229a6b83bbc99fd1034ed517844be2cae7293c7aebe12088a92a49cd38bce9575b80d6c817b1a8c5e6bbcd06db05ad4ac27e99c5ace018294a8903bde1123f8c65356e423edb979aabe6ab94d5f8b1abd96aab85dd16578e6ae6964a75b3d838ceab388a072179ddcfbaa8b3d4bbad8a2eaf9ae0f952efbea392974f7d274b37d8c27a051cb0e521b4dd6f13db89fab77043772b2bd8145bb47f1f9ecb25d66df89761cea42bf29a3deaf4eb7ed173c15aa110c6f34e18e3b14c6b35c3aeb68182f44485aa752f3a52e592b91948d4bca94e123ca48bceab603e7abe2feee2f2ffe2dceaf1fde68134d2535c06f5cfa6acd75d0c6f615e97d5e8114d35c16a2f558a7b73cba5927135fa59845a6ba04e2ccd31b17048634d71b948a6c5ce2c0e7be3268bcae595f8849e5f1fca6be2ce53f9d7)))))
(br 244
(br 72
(pk 2 1 0xbf5f)
(br 28
(pk 7 25 0x6d2ca75debbdd5efa97077156ddb89c9ae5d3d9cd2e66af73f3c59fa9a3b4beb9ea0ec459ef74cd6ace531cb3b31f9ec1df8c5e3f934e3571cf34dbec3965f54d70894765f1fc1d93421d3a2c7f29afa8a6b0be2c1d93f44f5394aedd56d)
(br 20
(pk 7 19 0xa7235b8656eb64d7d3d845934cc569aefa2f1224e58629c89eccdf4a73d7337d7408bcaf0ce5b0b6c9afa5d331b81ca5d2bf3d94e466c7f9678c3b8a7bf333da5c44ae72ef9ba6f0574ebf7d7bccd35cf5584f7873453c2df1abd7caf27)
(pk 9 27 0x10c1f597591efd5edb2b9345e3d8d35cb226cb7592f916da4f68629bea4d09cbcaff4033c4f3aefa935b4b9e7b23b9ae5717ad97766a5cf6c72ee81865717bd706db77289aeb2cc218faedc8b1ef448d7f4e7f9b4bf5d1eb94c59fa9425e4d39422426dfce767d3430e19e1c148b0f97ccd7aedf11911a664cd2ba7413340c9a5b6dbcc65aa3bb34455ba75c117b64d18497aa036391ddeccc1a7024d0392ce2cb2b3dfc3014bc4ea2116facb2af0ee5ffbc7f1ebb453c86164f27a97cf6b77d4b781445c0ba4cf1707718e5905cd117d347a9171dd389d7cd5d269d3ef014bc4d759271a6ae4f1fcd572ab68d4a7d56389ca5f517bde4f2bd650c6af6bf335aa3f158dafa53df98bfd4cc5f272cbde4fe739479571fc5340d690b74e3cabb742bd25959cdbaf0c2f57bd35ce7661121d3a7e73d535c676738b57bdedd03b1c5e5715bec768119b74b37f1bb4e86b0b1ca45607394225b6bfaddcf2c8bdf57c067be306d81f7ed5ef4b6da5427901f76ee30e4de9a0ee271bae9a4d731ba38bf95cf2ba2cb66acbe2756d16d64bb964af1d9ea2de4d4bb749e5929d6cbf57ad21122cb8caf7f0b3f6bc8259664ebbd8d303c9e05c89))))
(br 20
(pk 9 35 0x27a4f6041dd6e5920717116125f3e8448b43791f88bdb04905f58eb67a8ef5f14cc74e4d1fc224af5ca433cab822d30b6dda73d5a240877048e743a7216f90269acadc6ad5c9a34c12e529cd34d71bce55bb8fe8459a73ae9aeff3d4aeb7c38d5a793d5ffa94d0a73d52e591fcae1133d18ce5268a7aa0b3b6e18a825be2221331653daf3557e9dce570891fc9a04b975b46eb4fe2c73cf946990a494d5babbeeeb7d0ca2c3b46ee6d8ffcddc50f377d545845c735c6ea2c24ccb20ee2d91677b7d35c56d10771138b332795def04991d8add8ec225339e6ecf7e2cd57a8e3595f56d17728969b75fe34e5c8612228b14cccd19aebfb0e7a97ec24f502f63778f84864bd386f43e549a512218d6ed324fc590f7c869e62ef610b957f37f85fe3d57de666f5c69a04aedd0895b8fe79f09ca137a4a7df628a43f797f9ae66c3935d64fabd8530ee4f584bef8b22e6f938b76aa047f5127338b28957111fa2cf6b38a62727b84be59bf)
(br 252
(pk 0 0 0x0)
(br 182
(pk 2 1 0x73b7)
(br 276
(pk 9 33 0x36c1597bd22b63bb44e52c3951ac91ebe89d3673a96fe64b210e2def563213aa8b96e6ed7a0a1ca197a4f356a24a2ee7df8d5c62b259cd5ea25a26d2fc35db476df5ffdd51d2ae077d4d92d7eb63d713885da31b176ebeabe277e915afc97dd2fb442b5fba69d5a21f79cf41783bb70513bd13aa4bb08352b6f4613a83b59df4b671f4fd58ebf7989c26eaaffc3772cb35fead25d2bce9086ce01e216aed7bcea2b492f0aadd876388aed6f9d4bed5e90aebc05353081fb657c47259c6a26ff771e66b77bf4596f5d3d4df036d3bea8b1fdc61ff545e5b3d7269bee57bcaef8b73275d643a7eb3af02e448571cbb66adf814fadd34637bc5b5ffca213cc216fafbd92b6ba685f24d3563b714dc5c9efd4b702ee925bbc77740964f52ebfc15c6af7af3bb977c538efe8b1abff3bcb25d3d55a423ba77cae30283b05afa8a6318fe2f2696d8bac259395ef7c595dcc16d22e05c2e44eec8e95b9d2b717b0e153961f8ce7c33a56c96e9b7739e5bf8b1eba9efc71fd59c96c3b1ddabf0ec1abe915ddce6f3050bbf4dbb8558cf25bfd410ab9782dd105b605fe8b6696f5a5611bfd2b25695d22e57b3)
(pk 8 27 0xc39c8dcea736df18d5b6c1d9cadd2f9095e55f78c3311cb7d117dd431987a417ab92d6cc3e3948248ee395fbf73cbc0e08e52734b9cb9d5ef71bb75bec397e496e7490f99c630e437e5ff6b45cec757a9a1aed9d35ec3bb461126bcd5b9ce6071aedb47e9c7e470cdface09563799597e0ae2f0fabca78c3b5fb504bccfc4e6d274b6cbf768bd0c6d6aac6373cc6eac611c7f6e7315b9e0a021ed289c5f195aced15b8d13ca10b56df4a192442d1258ad5e5e54559d49d35b04e2e05613ec9b66a6471b52fad86467d11c17d9eb18d7a5be15f99e69b41bf2fdee22865f234117b9dbeaf3f2fd2f56ee6659)))))))))))))))
(br 178
(br 159
(br 137
(pk 8 18 0xd15ef29a9f3581defe8d8cdb824326e94ded7aeff215678349485a24f5c8702f3c5341c5bda9087af6fc65b8ff45cf5fc8dabfc125f1bc0a32f792485874b0a8aa19622129a6b0c26fa42e1ce4873996e9e5dca690e73412509adce7743c2163c8592074d94d3d66b07afa2c931231a898840f0c136dc6ee9109ebae98721d2ce625a5387eb749f02118661bd77d1eb97113927b0e4a2992ca24bb6e7ca87d5)
(pk 9 23 0x38c3b7b29dc1b17ab389283cf4d8b7d13aa64d51ebe7ae9365673e0dee6a828960e731902a850ce755a249429cb15fdfe5dca41fa31bb12521b90fe49671bc128746dce7907557c9b41dd1eb9f2dbbfdc48e70407f7418689e735e41e90a2618a9cfcaff7babd7f59d0e1bfbc038797c7e5d59c264b0b6bdc4d257d5fe20c2acee96aca8b5e57baa43e1c84071541144ea94d76ab1a23bea76b55ebb0e71db843ef3cc310e6e10b930e972eff8070914ce6bfabcd6f77f8dd6e536ce59e9e41a5b7604ff2f95eb792ef5c848dee0ec4b90db8885db7c3894bec3b8dba22757fc1896c399dc31aaba86ac643b76215e917d040dffed08a18ab56ce0deed0f08604bab39ab873f15859e4943dcf1b8c6bfbdebba48e7a8e9ef7851348724be53e5a2412f78cef892de6e188185712fec12f97b2322b29a3788e4290edece25c3d11dcf59f746a42d9ee97bc6344724768bfced5d1370e01deb6a87615b0e16429489a3541daace0ec871bbdedd2e82e7713e07ddc05f7b441603cbb44815c66761dfe001851357c3d7aa21c7ef8b7ca675b94d29fd))
(br 165
(pk 8 21 0x2852ec3889951dc62150bb5bbf4979b285d49b37ced1ffac3a6ba9c4d5f1c3be9b345edd872f9cdf5cf850a11fbf354ec1fdb09ee5276dd3984d6c5f0d07c9d859f4be66908adaadb5bca38f901df05b1026677bbb41e0d61cdf0b1b816c466bc723928ff57c9e214d89edb61dd4e53fc16214396e376d87d5efa4f8510bf56d2817e8f6783dcf6e17eefba3f9a663c5f3522e43565badc29ae1cb7ff0680d212db75f56f17aede784443022dea987753eb7fcc0d1190b8c2e083e5f07cb65f61e3b1915adeaf6d95)
(br 189
(br 110
(pk 7 24 0x7ae33b8cbf5dca9b9adbefa80a8e876eff07afd5e88e9b5b18feb399b6f1ab6899caf356d17aeb890dbe5bb357125428dc33f68fef59f7de19c24bb8fd58bb9b97106a33c7d5b1ceb86242a442acff33529718fe9d725bde093d6e50febf76b45068253aee9bdeb61b958967adf495be2bd516ef368b85b51d94bdff57e4b04c08be53)
(br 117
(pk 8 26 0x2980a128dfdafc647161fc84d5a059af340496098238b7bae23ba2836a3bcc0e80814657ecd53fd0cebf89929f77d0a5bc4b10bb5896f044bbf19345553453d7f482ed03e6842d15a2a75fe1c21df099f093556ea766974a64d0596712d7ed416fec63f5e673cbd2a96f046bced53942f60413cd1777c653b208d5b54424b9283357b4b3e892a059a975b12c073d77fadeb76a94dacf7a8925944ed8e474ec12e8a9625f1977217bedcbfb58b77ae9c07937dcfa9bee472d8d7110e5366cd84bd52b)
(br 112
(pk 8 32 0x7bc5dcdbcd460deee524207191eb80affb64b39eec638afcf5a02072d991d6c66b6e79bdff52ddee16d049749f7d4f5a476d25b9afcaff3cc63cf3573a8e07295fbd73a6211bc210c484b6df0387967a5dbf1852422e3b66a5b03ea9cf2b1cfbb8b70a1d856626a13b6bc6cd291c61e092dbd7ba24f19ee423795454b63a4adf2eff4bb9173bfc9a51d0b4e3d66226aee1642b34eae77ca2688a08ac1d8e24aff53afc1787177b74d949b251cebeeb78c8de4a6b7388bb0ea76f82f44fa6a9b1e51b96c6d55b8b667214845b1ae1ebb7bf24bd70cec4e30b3ee6bffb45317782e1508c98a8ed1385ee318551f9e1cc8fde514aa0f9524ef9615ff380bf7310f357fc52d6415b0d)
(pk 8 31 0xff1ac2be568a424a1336fdeda5fe816ab9f0e438fe7aea240790ee824c3e687c6ece6ef80593499f66bded143b14c416abf3d773ca56703bfc64e6133592b9daa2a4b5b375eb16eed4655356aa5cb88ab34c47342955029761cd43e2d8d0e713ef18bd741b7d9a5bf982c840852e15dab6445b16c644e98b63a8a1e41292da592f11c2212f79eb53b35be0be30840a7acac31c3bb47f36deb0b3edf0ea25ab45be2143c871bdee13359eb51297465bff82d022deabcc5373fe9ba6f8cf94b542688ee783d4e6b410f92d7e299abfcb6850d))))
(br 172
(pk 5 15 0x3390a364eedc2bf7bf0adeb2dfb67ae07237cc54c3d637d5c6d5)
(br 177
(pk 9 29 0xba108434edb829be79d61a028329276d125391bd1a0d134716b38470484944d689eb5f7f9e4722b7bdedc29bcf7296ed588592ed0388bdc9f0239f04ac396283e08f5fd257b9d774ff0690e7ad0a2b37609abdf0f5c16f888f8827adb68c5a511cd68edbeb7a36ed7b90489ca6ac6b86238162842e64f37d266c56965dc222b7badc2315c090ebbaff8708bd7851fc49b7268e7447d8506d06a750b350496f58d146439cd4eff50ace1f7b869a26af7cfaa77fe8a6f9070eea3df7f74a39b68c0e0f1916feffa8db0e2b6881ef5905777ae7bcb729a427ace6b7b454b087dc22ffe6887c962b4f12a08ac451b07bff7cffed5f373450479412f9f56733583c740eeab39ab468dc4186b62268b02dd2de42c09cdba227ae421091b97b9423e5bc2bf649db0ff4c39fc62a58ff11c727b36edb0971b867ad28db092dd18adfe7aef72540a7b52056f468eb9c7f4906843f42102efbdce10fb916fc20540a79fd80b06184ffa1f3787aca66a0d114306d1b10b7dba8d3d72bf3)
(pk 7 17 0x5ddbd527b3558d017bca6f238f5fd47acdcf7f98d5057d46eff7190e04ce4169a3e5d5799c74729aa12136defdd2150221379efc39aa2e9aed829a6537b680bde53791c83f536fcc82d346f09b873943b))))))
(br 66
(pk 0 0 0x0)
(br 184
(pk 2 1 0x1cf2bd5)
(br 214
(pk 4 10 0x5854e622f191fabd6794e3f815aee1)
(br 194
(br 159
(pk 9 26 0xe4f74bd788a3253511cd7557f4db7472157b8cedc96e0779387af11350b0421637e935425f410b5852596d0cc5ca4bee76af6eba60e61cacbf9ebadcffaf112db1fda2dc3c85229b0f0bd5b3a6876e5243fa17af75f17495cd7f669f9c4a796f11c3f768242d1cd78ff0b7b306370de05f691402e895f27ba6308246e873b8a5da0e4182dd34b159da5d7bbe5b6cd098dca4e4affecb6e9038afdef581e873546a9284e1859678932e41c1869b2890987f703b9d5188a0771885b0e5bb4ca9aa2ae4059c87ff9b60b02c8af58dc1ae1c93a8a9c887d55b06eed09ac3877b958c7e308f2b173f8b6f59cabdd3049888b0a02c8524d59a99e851bbb67726dda0e1748443ea958b3c2c836a07159d46f193d6ed4b1c8aa910d243dbb2b2da4676c2bdca4569ddfe37fadd3fca46edb49154f81)
(pk 9 30 0x16f276d511c4d0595faa3dc84a81ebe40a89370c815b1f6197f9c447ad8782447b087fe76b70435e5b2916c736a8a80c192e86fa72382547a70f8d4f5aee09106d6dd2c2e8592f7cd5cd085b716faf3d7bb90a044521c161d41dae2becfb2da068773457ac5188e57848161f7d4ec21d6c74e1ebfa211156c1fcd25f6821823688aa77b8c2976fabdb65f7d370ce7bcd82f484960d8a8ea0e08243e1153b1742d5e109b8bee6dbe99a2977db29156e89a213768e769bb34134a2850ec240f0b6239ee9909ac8c3e82f238bfdadd491c950a9f85424376a41ed9894e527163f18487d5037852ab7955e92ff3b65df5ee83393ee39098b541d8c2096d93e04e742aeea26393bc0a4c3177d51babdcc9b0ca353c16bb50daaf5959f55e2b187251938bfbda2a72351f03f6df29dc9683469bf8e0785884a41c1f6ee42d55e357ac5b917f8581cffe79aaa7234ac0e8099bdadf0e7772108434a241e2dc857511c2d7c4ec6bf6140fc69516fda39c844563d2e0d21c56d5ba7acdc4a3221315be9))
(pk 7 20 0x5090e04ea4d2037e222a5f6a8369c81b3cd51030cb6224fed1adf97d3e73cbc6377103ab5e03f09241b4ee3683e0e4b0ff6c9256bf7f95ebe2f8de4b2899c6baa1bd0dd331356af990203fd6de1602d179f92c1a6a95885f2dae2bc34c96785)))))))))
(br 174
(br 72
(br 117
(br 159
(pk 9 29 0x3afed678c96a228b492e07c92a12ffef5473c44bf8afed6f649809ff062bc6cff732a9d426358234f146212b5bfa8927c6bfef7153aa365901db6a5bea2b89bb5196e25c5a4ce2c692557fa125145ebfcf12bc92095438457f80e55ee352c96c554490e8c9258c8b2df042a73f53ff140b813c48e84847211b912dac46dec903ca896871b44643a50428dd480ff88fdfc44b079df8a5172cc99252609843263543b694678a4711b43dbdee4095de2f70d74a25a361342879eb901508af07fd8a2160526ed03b54ab19dbd689de6f71422f8bdc85ff2472a11dfc22b55b68a68307417bc3897469368a04e7debfa1884a217a87a439765ab548f0cf9e5470c65528a3592a8e1e90e47b56493d11b12f4e3931aa58d55c2e28346ed115b6de8c9dac4ae6ac8f88e369243fc488196ad6354a7c951cff8d5edda22e02830a90b14c522c573392e3d5dcb8863805bd6215131ce1ce7d0129abba4d4739fa9e2cf338b223dcab87abb8aef588f8312fd0aafed58e3729eb50a23bd4de95c8b3d57f5dc5632397ea2380100ef5f45011cc8a7b1ee4c80885068dda026de937cea8af870c88adb35620b5f)
(br 137
(pk 8 28 0x4189d9b68ce96836a7560db352621cff2ba33f20c0c57bf7684cb6aa2b5495bcbee993c060e2ac8c6d550fc0eb7a563885b70db2d1a9068cb71123dd37307abec46b4496f550674b4a931f9e2bfbd80f7e5baa2b8b2dfd9229fe4a92f65258b06dd366b6ce4b632fbd922c945f625bbd6967cea9b77e357308b26ed63a0c7ffd82bafbc59a69a833d92b6d6236bb5aa8d8f6451fa4d7ec7039904c62ae25916d14876dae30cfe20b6a9d39317aed3da32a87a427890e22354f812491b55d3768859a7f91473fecc3c09501621f10ea6d90a8ee2c643d05ab96fec84727b4260fd264296497320dad8e43c1)
(br 99
(pk 3 3 0xc3a32fffe73)
(br 95
(pk 7 25 0x17df482e427b57dff3a9e5ceca6896be80a846a5f923d7050291c417adeca3a0b14be88e592a413f0c4b2a148e3d29aee50c28e726490b09ec51b25913fdb6b3cd4ab09a02bf25be8fcb29e9e48b05b457724afa4d0a8c87)
(pk 9 29 0xbf9aa35977698963ceaffcea83639541f97d2d18d56f2f8fddbd320c047315653396223851238be498da013bdbd3dbd6d1c511838ae870c40b757f887e9aed4623d5356bb91e311e8ef88e446bed172a9ec84493921d0173b2376b1c43045a416072a130c9bd5f46ce66c9550a927fa368c74421368fd0ae16595b9168562be97c0bff2de5a7d07156f4d529a4f0e78a48c3b1412fa3189530e428522314e6f13979b45eb5dc422a108f53c0b412ac1e1e8c91e45a4c744272fa85091e0a1ce61327c084bb45abfd0296a8445aac54ecb78530e8b0f588872b15d7cff7bcbe937ac43ff68c1e397fa7822d4e8872a61cbf1b41277067da991188efe7546c55546d88f0ec5fda3625af9c76f11f69ff7e3a7892cbe4493322a1d259d4bfa330e560c90ae96424b897462fe43a301b57f9de47b107a4d8aa10c70e446bec9b7fd8e6dec71ebbf11e9e399d30eaa2fe4c120990c989504496e983c65ef23c06733a78f0f7c4aa62b79c9eb8ed825425bb608c91662ae78a790e8a3913b5f1ea9e2d26cb7a779ab59ebb842748f46caa1992a13ff0ed111a1d03f571)))))
(br 112
(br 164
(br 135
(pk 7 25 0x38fa6b6c7e79fd04b8c9345a23bfcdc379e8bf59322c8ca3455b777148761949cee6d8b2934689d1b7f9deb7b8cdd2d048ca587ced22854b28f02526060195cbc3bcdc277fa7a298bd3ba53b4c9161f1e829b3dc62f397f9bbd88dfe0d95dc67b6d87a5615897e87f540ec06b70b)
(pk 9 34 0xfa1b53d6ab6c8b719143d36ccaee2f499a83b967b531faa11bdbd4a29ad7f19179f5ea6ac8f4974b9f2a87867c078bcf2bba8e9eb149ec526dd221107926d52f88e0bc9c8c0e572ab8dbaff629f64a36bfbe4b683592fe51c889dfe095dc1e4f2ddaa07114646f3aa36ff04b6d475fb59cd2c7d3a9b6a10f2aa3617ad8bd6ebfd3d25afe95777784495f6142f12f445e86ba0df427c29c5251b13d89adaa4789ebfffb906c8b1fd323b74d635e286b92d1b5fc6244ef356a11bcaa2fe9eff7294bf9c91923c9344b64788bea7a79859dc3700c89d36d7e62561cbea55dc3d1cdf518fbdc466f52459ff16946cab3bdba254ee75d1fa2f4034b119d0d4e279798ad061ae0f0f955470f4b2cd3565fe362472d2925fdac8f7d12c9cbfff84e1f0f51b9509065be4d6e394b6e8e5489616479648c688b029a78fbde921ebb48c3b36f54036a9251e5e31dd02dba55bbc92ed36f548b0bf74c614d26b65bd27447783dbb6e6dac95))
(br 185
(pk 8 27 0x119a2ff6a9dee48b0925d74a676a89a77bfdca591a562f4de8f8670f8daed37a2f4bc2ae68f0960bd3d296c4eff4966b9353d87aa446724b872de846ea30f42c09d678f4460b0f1a49e0f7a5614a39a84b30abb91e256b11eff559c8de879897fb74ab16923c431a279895dc8b23f4407ee44a7a3d1ce1416d45a3528ac1e9909f0a0b0f8d246c3aed562beba22d2bb91f75cb7129f5aacae349acd50a27e1c561087ba2bb85617b6f3fa468bd3587cfa1fdefba152dc8c6320ec06756ed079acd5956554b4ef39a6b89a672dc2dd2a582dca2c565bd087dee7abfdbb7f)
(pk 8 23 0x4905efd411ba320b91d358e52c078592cb237930d27af0a07fb8c4a90477afe425fd19d5b14ea0f7bbe9acc6ee14c2a79f41e854907bfe27bab5fc4f624b419168d8882c82f5c625529c61e854ce44714a4a2c94c57e2547eeb0e3a83c97e9bafbfe223ee92c4a82d1462f0f83c2c5b91236ef7f34494bfa094d798a87c562f0b7d0f5c83888c623d0b5fda36e4788f1f3ce08c495769ba5e23c3d0836ecfb746097a2fb6ec3a7a94d65bb98ac6b6a2327bb465f53d0e5774bd14d70f5e62b8d3d70f8bfa5a7704be8b1afda3679d4d61e9ebdb91e9ec107a4787623da31b13cbc2f1ca1e5614109eb94d18dc6756671341d9b7baff085b68f084a896e31a4a6b75fe47c136efe7dbf195957)))
(br 127
(pk 9 33 0x4296ed5ab436ed10cf9e416750d24e92268ebb481e91f0e09f0eab15e0793a37873a42b590a5eb14285ea8c859721dabfe138175fee689aaf5bb81e8f0ae34533d5edc1d9cadb4071f97a47c2b454b44e2c606f2d2c73ab0d76f46b67a1d71d338248cfaf7f9b29e57bbc13f0e67163476f239d475ee973644d3bd8a47a490e55a3829b0a7aa8ede81c479f8ea7954ae6c89a779e58aff0590e92e623c4f7fa57b90e9279dd036caf6f0a13965ea6c8e8b1a777fb553caaa14a77b148712ffef7dd1e88cb689e535b68fc4510b3542e695eeff4904afd770590e2dd1da8be1e4c66abf98166f45ec2c1376046e88cf1d49c6f17c75d5e8af2e712977d5baa3b6d1b9f2ac89a5b059f85fef067137bcc58ea4d471bc2987bd5044f8d3246ad595528293383e6e8ecb68295ee9dc69499cdfe6c8b19ab491d853cb15e6f58169574139c291e77b9f356551bc757709a360f3c90e2779b910b871ae890ebb91e1ea4cf5abce6dd8d)
(br 139
(pk 5 15 0x235aa5495f86bf12f5bd3a85123a7a8e4481753981dfe7b95)
(br 137
(pk 9 36 0x2a8de21788a13d68c29655cce2345a4e0904c8ae932476d27b1a6ee08b82556f47ef963a3a389da0899de42845c2b5604ae320786715573ac1a12fef149099c59c9d3e7a62ff0a0e01a5ea676dad11a8fc1e15b4a33c90b2650f4cef4b204133c604a8dc96b3cab6207a0e2896464e5dc0b812688c540b1ebdd248bd0cf952c97857938a789fc46a4312b0a9dcf14ef046ef895cc5a77deb1e08e0f8d1cb7071b78568a936aaee234589a593bd8b871872f6346b6eb9214e96e2326a153d5dcb2133d667662d7f63d05cc2a823a8d5f867c644249f1271198f21e98bf82d5d05473c9ac8f628da3f499eb08221396da62dd05db8d2316d4e649a7d776aa33bd3d46a8e79214d4bdc647f889d2c31c091116f16ab444e93410be040e1ea1c2a62c96a121d24522f153c6498a30f4b2152d28163d2907fc3185258891e23d287a6b40a78620ee47f889ef8a53c68e7908d2ade3279f17686bb1e389acd45e918509c67c3d098f52583a771eb59284d43c7ac16ae35ba9de3a25b9127e287628f275dd1ca7a271c42646931dfe26a93fe2cf05a4d1e1ca10bdac08f109bfe95cc7e4f97)
(pk 9 31 0xae45e631e1121dd2f2925312a9e84f9179a36f51185fbbfe4925724b9c4637709a46438dec7abea2834bc518acaade9eb404d64b046475784c717faeeef1e25e7ae34399dd1b871c98bcc0e6c84d5e92c387afcb71c88a54b25de67946b0e2d29eaee0f78dfc2cc3a0c2b14460bdcc8c5b9eb9de5ef10abd66b46c2f4a4492c583de637a3447870b7fd092e8d0e6632587a1323dd7530e11cbf89e2449637afe49dd3aa34ef62a17dc15972502a5e63e09ab5f85a35bd4046e324792c264a74bd679429161cb24e4f13e2b84f0e3d896508ce42442642a546c61dedc89a47867459c7ba2bac91b1e8085cda8da22db84c873a9bb024b798ac2e090b470892cea595fc68bf2324354b6b30fee61ffc78df9d58a85079ed24b2ed41bfdeb1eb0583c063f9d58ade292debdcd6ed2c938953dd309d42522b418c884e5bb2399dc121ebb511ce68d3bdba5927d784a972e4125d3b9d5191e6b497bb144e43817ba1e905cbb49e77964a9d))))))
(br 90
(br 112
(br 164
(pk 8 27 0x8b9a3f1971a0c7b1ec3d883d925b86445317b312bf5bc8f0c9aa45159063d31cddf12c1e740f0f56ed45ffde573505c137c4e41df87c64d4da233d9524cf608fd51e1eb746f6a8442e36bfcbc0741f68b3cd4ae49c174b55c662ed46231e9ec0e321f9ac3c850f4d4165e0dd48f6c4d44be31285c8846932f71bfdaa25b737a6d3bd7e3b06b60d6c5d3018dc1e4454545a32fe56113888e7708c88f837221f1e844e926960f92e5a258c9fdb11f899f18b4d5633348a0341db96ebf8a9d4751a221f5bc0633076c8f1eea97b9d80c07fec0bab9c70629a36499362e17b3b4b46b0ca47b738b189ec7e22fb2351ac3caafc4a1617b981e4a963117a7a8ced2b1ac16f8ec3)
(br 103
(pk 7 21 0x18720c3efabb2de8bc5e9ca1bb54f40bdd1ef59ed622fae7d668a7d1659e167adb90a3d0dfba9eab84b18ad87c4ebf56222cf0ffa2f5bf6e3572f4c2ec82efe45c48ee6d57f896270bf563d5712cda1e4f9bd075fc6f47bbb2b0896bfd1429abfe05e1c9a03be82ce53161d7f356ea1c0f93)
(pk 9 32 0x492b8947d1a0fb5b758e6ac3bb4078e7be32851b886dc0f8d15ccdbf74c42756d53db8d873bdd203638b49ad28ac21ed0874a8d955be8d359894b41677a4b1722d2647b57ffe9bab65bb76fe6ea4a58ae741a5a8852506358f835fb5870f4888f5fc5586dd111bd24871b88db75da926aedd28d7a2c411ee536f778de6d11a49f7fcf4109da44e6aedf1d4cf4b4c385b5526ff47643b76084ae505c87fe4135eeb44bc0f271bd6a1f1b8de2146842a40b91a1e1e071a710f99a229b86b9aa512c31297a252c6439451bcd62f6fef4de8dc64422f46d1c0f7fbcdcc73359ec691637f83b18cc4b55ea3e501cd59e734788f3d4b480bf6e8fd3fde67f8f4e61f92436f6fe0840f8d3bfea187c9d859bd21978e22d2b75fc5e9ad6c1e90e85404d4422b196fb449c02e0f1696d86b9afd1396c5e831093d73290fa53ee88de92bfee8420797a5838c40b11ef64aa3a6a734aed02e0a4b6de643b720e887d5cf60f8395)))
(br 117
(br 116
(pk 6 12 0x4ac5cec525fffe8abfcf59e4bc550b12e3ce7820ab12212e5e095f8fd2bcfc46296259d)
(br 136
(pk 6 29 0x167abdbf8ec9eb8bc268527c6af598cf1225f5ce7ed46d18a9ccea0f02ce833c8b0f49445c462f4391e6b7d)
(br 92
(pk 4 9 0xbf95f0e46824bce551139b448f)
(pk 9 30 0xf69f8bd8e34785bb48cd51e95b49ea2d8a23411d258bc96cf1e2cec3dffa379a48cdfc0a78e1c7d03afe45a0b0e8db12729678d496bda75c5e3f7995b6fe312a06782cc69362f8db819e1ee5a4b70efae162aff035e7b7bcd1eff22dca56d0f4ce2de1645deb2d91e793a88456e98e92dbefa61dce160f3581e6b2a6f8f40e3c5edd37d3d6bf979271b11a2c92f5eee1b619dc66c9d41d97575c9db1f17987a824ef2661c1cf5c1e8d8d647fefadf7b851a6490b0991607f3b7c96fa46bf9eb8251bf797733b7339cdd9c38a9a9ca794297f11742ffab90524ec6467971189f104d1afe23931890b399fe828f063f148e499aecf2091c6cde91ddebd30e0b359079c568d88d873a9781ce614f7c794b1d236e74a05fd11722c463d3b20a65b247639cf9c960f57f3cdeb628f5a17fc5bbb9e7a233bdb4b3e4d18e9e278a315deb170a7f51b11722d3e2bbe46d419b2c7a8ede83c8f46d7f114e2dd33d62574d1b078ad540f6b25a084275e6629eb2598930f775f8248b0f504bbb98675762e6da1e98757399eb0b46d192456808857e7368a4ed1b1de70670f4b74283ecf05b7a05c9895ab3a7b6f89cc45c27d2c64c4265b2bb1f7723cc39d3c79cf1828db56f91))))
(br 137
(pk 9 38 0x27dbb6e1633afd19bbbd1c56f1f8dc8b4991e8573e62c1721dd3229dc7464e7fa0bd31fabfbc4743cb7923c51a49d48708eddcd2cfb8f377b418b9a48d285b72dc17f124f4c1e9dcea438def940be97893e7154124ab9d4fa74352bb4516939fea362ed5394ce78a5833d0a5bbc5f526bd209136d438d41ef1468fc6e3a857bd2d738c833e04e985f0e1cfc4e7c87576b07e855fbb445e23385c9f21dbadeafe734181ea58e4ee37b7a4f7eafec47d6385f9cf6924b2151a51f53b91f384cf6af45e4b4911859ccd62bfe2498b153c8858f11b1285768e219f78db92c9c251aa31b82e45d262c6f468cbb57e3f428d4aa772939f6b7383cea4f817823aff1b496f5817ff9debf73e7505c9643e1cc39bc21f0eaa9451963a0dda1e9cc4e6b3ea57383808ba7c5e551089b2433e7ae378884c3d0785fcf83d6db59395d7f3b448923dd4ee0451b1730b3c9e489a624e6dd4a3a92d1e4093e5723fe85c48daa1c316db464a3488b19c3db73a95cf5afee7d3b80e96e38509dd3399f9ba7419fff095fec78b49551b25afeae077882cea226a7acfae61737a22923221311d5fda2237b26216814982f8797)
(br 105
(pk 6 18 0x6f829763a7a6296bfcff1bd2d463a9216f10bc9d0be277945c631bd010784dba438dc655e9dceb7713bbae1dda1f)
(br 127
(pk 9 28 0xaf07a093cd781f0a42c081e26e9272503cde47cb91b771ba791bd1a4e8738c9547db087af5710f262f47187a5a0527c5e4592a4c26438de62cdd9248e34aee8db980b496e89f57c290b261309d0e5739cba77461392eaf1e9192390e29a351b1a5acbbf3927cc733a429d24d73ffe10fe77e1d53e0ce83ba3f498ea53090eae2bb89f58577793742d1b0eb8f8d02c95ac4aaf40a34afda03d8a3e4a47b6d07c0b0f6bce739dec7be52523d616889a870b488f6a91c3bcfcd4d213e1d895bd43c281e23d2e348e26b5783b429bd5562e686f792b688f48e2f4e7826acf4e7fe4eedd6ab6d9ac7f988f2aa8e37a4c93b737634ae7915ffcbc2e10eb73396e7aa6bb9c2c19f7a2102f9d5ebbb1e0797bcc2e109fe1605f3cb4459fe879302c0b3b223928d27a19e752b88cd3a387)
(pk 8 31 0x1877985a14f61e9871086971ddd258f469e4d639c179b36dd873756eae161d209ab8f750ac3a4afdec059d4aed0f488963aed0b86e62871ba0b8ad2c8779a17a6214e68e040e0e84c876a354ee1d9a1e82ef3af02e0d34a0bb99e58f376096edd135196e7a923b7a4f8d262cb4b9f4696ed66eab9161cbc118ee1ce72e215fff837ff7cb1d6f351bc9433e2f5a28d49a05e20723cf587af33149359cc179dc21de43d3160f6284d0a4aaf788de9dd25fec3f38216284eee4aed42b1e2dde2164f8ddba853d617712c5c8d009a662ff4081d3b9cc7c6e9190ee763c439bcc5a352e8d8583d0bbe128bc6949b7abf158fca6bcc2d04f5b54d592de27901663e62157bb4f3beb3dfe854b93807b9a4814646e4b5dcd6e7dd46a1505e2bf05c3eed17bfc958775))))))
(br 84
(br 137
(br 135
(pk 8 27 0x34872bd7718f5feae71f882d2bd5357f62e923187ae23f10b805fc6bd2fdb8caf8ea4965c6ed6d27780d8a6915ffc6a3fcefaf444be430c5f55b1cce0f2ae17fa17c842692f17c5bdebf29a7fcd7e71c9561185dfea475258bb1d06fa5918dce235f0f6678fa837178845297ef63dbb209b74d717d4d0bbfc63494f8591b9a2f5de23d7de94d3c78ddaf64b7ff19018fec733e1c094911406ed74d2c8fe318cec397e5a37af10959e6b1d2908abe338a926190dcbfdda3fb0f261ce6ad3ebe29a8f499ccaf70e8b0bf87e272c383dfef67d39c653e19739ca7a035dc94224635f74925a8a4646f1d4939f10cbb5e25e17bd84c12bc5488afcddc6b78c60363c5e320f1fc12961bff85f7164b76c37ac3464bd6831fcc49eb91efaff07b1ec3bb49c87)
(br 127
(pk 8 32 0x15c84210317a49ac0bf384c06805bd4f0174f4f8eb9aa4481768cf58f2fc0e592d25d72f97a2c65b91647c9069072a94d1d23c6e4faac0bae9ed2619312f8fdeb1ebc53584c5f438b2932e93c9c18def4f17640ba3cf5af8fd1a5d3d90fce688af3d3bc45a7c805184c74e764ec53442e7acded7a73bd9a2870f13d0717a7ae5c550139a17814a15d257c5fe78d8339552a7709b1ea38bc8c4e973d7fe2b8c8d9371384d25a80195c035f9ba51c5772ca5c039ba5d265e2f4f22c767a36c784dfe6c9aa4b99a387)
(br 159
(pk 9 32 0xd118ab9f272867f0e390313a4cbfbd65fc2edebfc0bf88f12ae9b7a442f71e30e544c27d1c092417730fec3a4db622bfce5bd019eb4b1ca7ac0e3fbb5d35bbc502bfbfce6d6248f4d6b77f9b2bfb34e60bc1a5c01dfdc68322cf59889627bbc3f8c4db52dc86b9d4dc1e39952de0cb75d1b6fbdd2ed1a5f287ae32ea0deb0b8e77a5bc9827ac83bb465c6de91e939213ec4e5262bc93d6de911eb7b24c6ac88ce11732a8a8de75f120cbfb95582e5d10a5a5353b9558a0546cf639c9fbcb22c6778d24587a1ab0b9eb99c63049ac1ede9572e04262832a97c7f0bbb51916931633bc1e871b68c46e67ac9c0b9cbc413027882e27398b193dbd34ffd29e249073db157f2fef58596b038857c5f7546caade80e315f2fee4b76d83ded06491e9e38a8da5d2862e4a36a39d47f07adcd632967889ed4eae61524bd6727ae1e916ba0f4f133a1c1fdd34b0790e55152fc985fdcbb40e438aa517a5fc45885c6b8138c874083cf38712497c44c2bb9358aff8bef119cf95032641bd661de36e10e4257174afbdda351097d88dea53590e9245b8c0bbca4c55c08bef5fd4810cf6e127f64999ffce9bfcbe7aded1c3)
(pk 9 36 0x13d18be2a2fa7c34b9c8d7cede817bf8e66e4b82ffe1ae1c90a8b1898861743b0e2706757a8d9a4f7fbd927c6454ef118dbef21fc411bdc31b83c3d1389f0bc084f78c30306b1157c9f3d70c34913d86d788aa7a490e3763c4eff08d631ae5cc7c6c0dd3dce55b77f89cf5a5dcc5f3d6f14ee57398dc544f2fa8b85c86150bc098a2f954ba487829abf6e976da2bc36290e273eaac61713ef58e66d3d8f70221ae88a77719e4f05c57c51a51c9b68e622b6c1d8fedb4a6a4ab87f26cd0888d3d1b62a0173314badedb63d58c65fd8847bd3fe262d1b2a833c2e5587e57228c76e49cf41fd9c85c456da0026e2c6475f343fbd72ad18b4955256f072dd166b71bfc4e0a55c29ba28db91f8b18179ea3356479ac0b9171b346d49af8923fade3f7f9cc1c4f21c263a55628b19a694d68a5d5d6405d5d2e1e9401916a7bde22d29e975f28e8fceac5098c633a49f2be2746c657e6b2b1b15bc7112ac888177f89d8f735dc1e6af580e938701733a5de474d74cf2cb6d24838455d5f9a6bc4fedeb18b9a4c467e19c730b916932fef588df56c52a2af8c489d43ffb2788183cf95ac7349a796e22c5398997fff6a3d6114436e74cfcbe320536c34b))))
(br 127
(br 135
(pk 8 26 0x1deaf4ed1d51a368d1b3cebba7c522f277468d63dcd3d08c25e4096b0069f4aea8d83e5ddde4aede7095647163c6835e49adbbd1644fddd2458dbde9a1087d3bbc80377b998fc618cef5dce52446e66903ef2d62b978ae49a30f5bd398d205719c9ac433d5f39e180957a34bebadcef7185c7adcff83d174dc7f7b17c6b2bbab3426e763b7af362b1e0f43df1d39cf58f5a377d8f07bfc9c17d28e99c17c390e4ee860f1a51a21d2a49ac7404886fc8776a7771975bd1d079651916319567b81)
(br 123
(pk 8 25 0x57a1d757a7b63c0f393a919acd17b2bc7a2af7a1f849a27ad2b9ce6bf2751c09c8b9a25fff66f6e7989d489c3772ef287ae9abe4c0cef5abd5ec9cf5fe1393d394ddfee30fe4d1e34c3b96e070f57bcd9a0edb4bff794f9126cbdb6d13e0ce47a7c5c4240755ff6db4f6f50090f373d87664c147ccf9ba7a4f42add8d2825bd6299cd94957a5781c3d6b7796e9e8148b318371191e27476ab3380b26e3798fd6427d180746a4a39bc0f62d8a0dea6485effbcc46b8b7b3ba784eaf2cfe7364d692c53953ba8f1b1fe032551dcb1e873fe340306cd5b45e63d77e7b1082f6cf3ccf5aee77e882131b3dcdbd1ae36268d71a6acd11927b71cd6407db96437ba9ad28a2df454833ac825248b1583c9c1cbf04a4a34f3d103dcdbd66884b28da3d7c22c3)
(br 117
(pk 7 20 0x3e4c2e953badc73fec39e58f09ff81d8f3c8fd8ef35f8b497d1a3b66a04d901710a35c45713e8e4823d29eb769ca5c56a39793b8bd6f284c5a4a6a5ce5b683a3b669b29e196b1d0271be7)
(br 91
(pk 7 23 0x3d03c37a30da2fab8fcec61797a0255d7edb3be77346bd3da4d3c17a78dc8cf5628d22f5eb15c9a23f7469fb18b3a27ac9c0fe74a232da8eb99cd5c6c789ef6c518ddaf315885ce43d788e5d029dc6b89fbd17a388ac07af2a8fd8ae75dcef21cb8b9f46de6c79e52ee63a6b)
(br 99
(br 201
(pk 7 23 0x6ad49ca3af5e18c0cede997c7e0ce0e450c848e40e8b3df8e406fc3d013a23e19c3d6221234b703cec6177b97cb245f1252976daae03ae11e9e1342e55e25b69ace49d8ec78fce61c4385c4e6d86bafa4d7ec7e90373382e0e5e7b8e27443dce3786fdb4b3fa57e5502e8717d16de86f2e9339730873487a0981)
(br 212
(pk 9 30 0x1563fc38dedd71636acef2a82e05d3e61cbd2cf14d3ae882e16e426d4a29ec6938b0494d7187c6b821d135115c647a7a5e8b2d6be0f51d7f71efa5fe4ee9e03c9ea38d12c83978eb7ae36d86f6d31a2e988854d9e59fd259e7eff5701dbd00e2f4f7442e688cf9561f23c7526e4728e572b718c4d07e344faa9eac57b84c752e1c49dfef58ea05c9e6e1362955bd1345f8d21dfe5939e7009d17bdc652de8bdb49cfca3a070bd438bed5a5cf53e515d0e17138bfd2931dfce0fb0e52977b89cc397bfe61dec68a78beb21eb9cc47f30f2ef71d05e5a391a61f4f13bd70eb89f13c35cddb672a390ee31f955bd1631d2ea4d8a23c9c558b1b8f0e398d7f8a5ec4daf03ca53c26c77d48d473562c677d795f8abf13f9c872a9a2be2bb1c07ee0fd4b8b3441c746af58be4d1eb31f5e4e689de3482ea39ab2f95f0e2f81cd13714d593d51a27f38e8afb7272ab15ee68e1c4ee9f3f86b5e179685f7aca69784f57038af8735607af826ed2f15d744ff39acf597a134c75f13f49691261bd7cd3098d713d40234a3ae7a867d18156f34cef05c3c2c68f17f145f4382787b146f3becffe44b9caa2791e55271d3909f7a03cb89aff73)
(pk 8 30 0x7bd265d3bd1a5a4371e89e3b0e3b4ba689f3f91bc657e3dee52594f5870451904b0e03fd47e4d7ed719cf271d949ce8b21178bef6976d8f580e535b619f3117b8c6ba8e710b84cd6de83d27c5f378783d2c65900e1eafa057e8714d4590217afc984f85f142f87f384faf9ca31eb73939020785c527f2e4982e5717deb18c4fcbcf403db89f0e2cd7ff60f7fc9dd5e1bb44a6adefa83d092dd16689fbfd264786e57404be3f13bd623c699dea39bf3abffb1162f31b7a7b4f)))
(pk 7 31 0x31c0e739dc0746ed0ba7cb20f63ae47835d7641e135d44f8f9a2f64a2a8fcee31678fa8e9dde5b48d205dde02e9ff700fcedb1b9cbb41e59e3e77b8d9a6acf2348bec59b6f605fdc6f9e837460bb649dce69457390ec751dac17a5142e6ca02f7031d1cebe7b271cffb0e13))))))
(br 117
(br 123
(pk 2 1 0x63bdb9)
(br 159
(pk 9 25 0x29ad5877f97cb23f81c22e2d28d7e5499f2fb23c588f5b549bfce2cd69e355bb6d17c3c0a2280d2c626b0130e1b1ef7ac6aed11507e2e98f1927899d5c354a0e57adb5160155cf5ca6a5a0854d9356a38e283392593e8d84ce683fe2b9eb463dee62bdbae394fbdca6f8b173d77fc9888e7afc4b7c99c9d9067ff5d126ede9bfc0edb48b43875112ba3cd16b49919ab5f091d4170493e8302037e21016bb65d1b6a3f88c9eba580d06458d3390bdb9e2ae5baac3bc464af8e502fb6871a62f444a854be451e36ede51944741ba6bf9758855bc45f4f4999c873d7c38be22c108a070491655a0c08060915c2b6e6718def11a2cbe072498cd709ec399d678c3392e46db41757499e2e7fe422e9eb0fe091929a0540432db03b53c60edcbf93dc8e5ab62e7adb9194d2aa0288e6ad8a7aec5d1b099501c658b98b3d6d6492ee8cf1f79ebb8d8b94d73013a2be236be8f1257ff1db42dfc46623c98deafb152e3fbb5010f08f7a5ff9f41a027affc4a920710a0f0e76a0e092631a020f6da877b)
(pk 7 23 0x124c77fc6c0ba36a71e1dfe327311a5d9a93193d71b15cadda3f2366b5f114b12c4d010afa2e7695210f5a76f624ae2c3c09247e9e4191f3842c3bfc572777e0376a505ea31fa0dee7b154e6b78fdef76916812bbeac44735f07817ff25ca9eb197f64f6207)))
(br 121
(pk 1 0 0x171)
(br 123
(pk 7 29 0x387e5236a0a3191158b91eb7824ef24c3c87372fc5e9ca731b4accd2581857d33110406f5c770454103dcdbab89f1e895ab24f8cbff6887591cda217f339cd244ee5008fc77c10187a751ca82036387aa407b7db8e6633563bc3d62310a53badf6789d276e6ad1668a1c857dfeaf)
(br 143
(pk 4 7 0x3949975679e32d21ddaf7)
(br 105
(pk 7 19 0xd13bc949ee69e8ac1ea38bdda47887344e61f496dbd71ca8b44718d5c5d28b8c6729883dec72251f1df247e6b0d2fae2b7180d166dddc2f8222dc68ddaf587ae4a9eb9ba68d839c47b7114a4dc645e292b61ddb2676b560f493b6b224909bd1fe75f)
(br 112
(pk 9 37 0x3e0f4bd876891969476fd8ce2ca3cee25b72aba6bae250db35e6c70d707adee7c744a51d19de438ebcc35c1e8dc9084ac3ad4d6251f00fb68d824d4f5b1de63a0f718f4254b0fef4b3c8c957f0cfb9b907d470d706d8e3a2b4962c1ce344b2f0f86bade42c51c878bd0bf0e10a1c561cdfd54ea392709bd31d6f4d6062dd187cf5a4c1766928f5dcc8f18e941cd2c9634d68ee062751c8f4f76966fc212bb1128171ca557019eb4cf6f58b9ab0f5b62df7e214cf1f02f871189eae7ad8910d55cf59f8227297a239cd263a46b707afc8d1f07ca7dc56f61ed8f3833e02e965fb94623733d71eb923977967f1846de3cef46b870e5eb1eb46c392c7e5a5da2344a9f7239a2d873a847b439573a439a3243b8b89c8408b6e77a490b7a4bce11a7c27deb09c7ba2e361decbf390fbe4d4658badede9de0897b06b5fdc9eb7908f9e49cef5c1eef479369b7c60f5de3df6dbb0f262364238b6dab23cdb61dce72213dcf4735f919eb12dc67902bcd06323f29aae1e90eb21117a9dddade80cea4389db605d197c1)
(pk 8 38 0xe44471e9118f5708b99eb8da7b017108da34b6d2d1fc127b4f5873722d1c0c1358ae821e05c67269711ee362587d6969e8fe3385c6df7016a5948ce827b358dad47bed0439ca5bb55de2733580e34b37e258a587828d2c9ed2446dfb0f02269ac491f86757bf1b4d68371a8fee0f7047f26f7719ac45db3dc7a45db8e41c8de981707bddeb11b7e269e30714093109ca73115e60f2ea67a5a4595609813d6b73ddf97137828da379c04302453d1f90e559aa8ee99d7b92b7a7adda1e965a26b0393896102bf8b1ba60ba3c3824aa6b3aea08efc94fef776b8c3d4f7fcc45e4f)))))))))
(br 180
(br 143
(pk 6 30 0x1fe26974268d73ebb99d5e9ccf3f4339a933fcfc72877bc6b6ff93fccdff116936458c0bc113cf5bde8226bc4879278ed89f8a25f7315d47d732e7f951d)
(br 137
(pk 7 21 0xbc093d6067a539f7463ef108bc2e5dfb41e86e91d35469ba5e46ddc07ddca935f15eb3e934bb90af8253107bd612cd7fa26af84ce66b55a5c1917c8a7168045e223a92953c1f848ed8675622974be045f43178a8fd050216393fc3385d9a922d2c54a7ae05d55ce8335a19cc2697084a82c7e0e2573b450c1ec7895884c44d4d68287)
(br 127
(pk 9 23 0x9da7cbe8d5bc4239e3058d42cff99f4abe4373351157cb3ce625e60457379babb77c26f71eadb43629e6c4a78945fe7559ba4f6b219d4b9ce07c69a6f31d6e84cd6875dcdb9da03f9cd305a7c0be34d757a7184956434f475ab4937fccb22fed845627fc6a2f9b69e6dee98924f6db8b787e6da7440f4386e1ce2682e8d875ffcbbc96299c0bb99ffc67957a28b866decd6f848e473ce870dc128dd10584214dbbb78cf388ff321e944a6e517346ee163730cc337aff2f3fd238558a6945ec5494f1cdba48effdf39cac11529cc123221159238f8452497f1af8dd33f983819c9fdb2ade66bb709f5f092470cffe156671ca129e46f18e897dc7fee81bb72cbcf7c114cb6cd6e30cc96fc30675f018fdb6352f17c1c263ac5799c8ac2f826b17c17ff0c81f7c2e84adfdbc4859338a57ca617f4bd62505dd229b1491c452e8b3d2aee0f35833cab0279cdd820b2c9751b6e27cbb6981)
(pk 8 26 0x62150b811608954ba642c549158c93c6a499222949206f58e5563e449342a56dd05892e7042f526a90edbfc33b1f10b55da7259279eb6f79ce339c858af8be871c8aa0f8894876dcbbdc042bef122b5412c71fdbbb4f59ac56c527b9c87191bef8e6149a6e642137f8c8acdb2f02db6ea17fbbc4d60dc7c2e970702f022e2076dbc24af8bea317293109a8c4bd72a82e5e1177c7ad6e6a8217c094c256f9ccaad337f15053e2798a0c1e55b1caae736dac730417bb9be71249ff3d77d4bc2cff8d8f5b6c14cbc42956e6f85b1d7c622f2fb6d0e0bf249ef12f3593b20c25da2b1fbcd8e2282c1e1805824a47e37b15aae9b98a8feed312326b7fdba050c87e207c450d7d06625fe26b74d6f5bdd2e439d))))
(br 60
(pk 8 26 0x731ccbc0a34825a2478393bf68fe03e6a5179cc2ec7fd0bf6ec4260781ebe0396963d771f16301e487d217363dfe0f049570417e0b9bf88db72d9110e7d830240a4888874bee1fa4cb9da05d2d78af2faeee35b99f7c05cdf4fa0b6dfa7d72db39b8c5ec5115fdeef59ee439d3fc725b8292077b8e87d2eaf2a02e945502af1d2efcf87045cec7bfcdf7d031f90ab4929f5bed15b6956de8a96da23fafead2223a821e9ae10d7a5c4fabdfe1325beafe5e6e8a9d5eb1ce048710f870b)
(br 216
(br 164
(pk 7 23 0x6fb9c566269ab72b6aff0db6ac68d57ba4ea737b8d33fd269f39f3533fd1c5564356d2fec2f79e4935e90dbeea1ba1ddc1bd3f3d39f14fa74877f0b75fe4a5157ffb6258d4f0e951d427da62f5dc1e7946d9e2a37afe6fa3c477439d28370d8abbbdc9e9110edc33c1690fde751a5bbe21a81cc61948ddf496dd5b00f4a2586d55635796f8a124f93c2a5e17)
(pk 9 41 0x13f9c5fab4397bead149d8fc6e0e5203d3c872db987d1b3134d8a94d63af74b88847c3f13c5ea73babccf12cf27a183ef87af67e1c4f219cf397fbef71ccb9e2f518b698e9cffcb3dbfba824912b9d0f1a4325c1ca99c0dfe8a62a1befbcde3ce8d9f63491c96db17c98e7b3dbe4af139b452e8432619ffc9edd1d4d74b6fe23c4f04bfd873390f5e4378816a1e04317e993ebfa182486a6c9a0416b54b60768b611bff50d5b56e2197d8a35b619cbc43e77fa345eb6224b0c582e6379ac2daa38130c0cf34ffc794f25873862cf734abe1057dfee659ff6343f0a70fc4253fde30c249f469a2a5a6793ec2252f9bb27f7f315fe5e1bb2be94fb051a6b17fbedc55bcdb64fa34e62f7d2fa3d35c17d8f3a35262b6dbcc7117afe6a4b11438a4fab6bfaee2f12c06bdfab5f66b7a5b4ae97fb9bc4565fce64f8d12de41bd2b9de2975fc6eea7bb64252919f6b17e6a6cbc57f7c9552e94fde60e147467aeebf923b99d5ee43971110214bf79de23e114d51b398b4b7adb17a085e1f63d04117303a0b1f0cd76e546a3a98b822f35a345443beb113fcc2a4f1f0872ab70210b358f79bde439cceb5e17))
(br 48
(br 92
(pk 5 10 0x2015f39a3455d36aa4c0bbeb6d1635fd045a79c2b5e59)
(br 228
(pk 8 35 0x1c91dc37477468ea014a436b1b456d502b6d29a9eaf092fefde534f502a78ea37e8bfba17edc4a17ed0db41f6d6eaf2f61cf797d6e2a4a1fefb0e4b205ef2f3127bebe4c0baa2a340eaf2045f0c8455f8837bb58f1785c447e731d1509aee6b495b00ebeeacd1433b1a5bb2ddb7bb98961d5f048693fe3d662f3fadb5be4b409a8ac24f5cba716dd05af102b548d0392d4d13ebc3e84bd60038f0256cd141757978be6cc985a48409756823a6479ae4327efe491fe12534f5c4f0ba34ba0b57d04ead35d02af478697f9d47e2a479eb87af775f11fba3c5cf6e168120e5de0493f7abde617988adb6bd63d7c3858be418374cb68103afeaf3ab61d6457c08c43eaf03db8ac6d6da433f16fb50442ff05e6a8dbc5055e128f2deb2053ab61daa7ae535ba63)
(pk 8 22 0x788ea4a36130cb6971e4eaf357a5c546f2bcd21637c2d6fba26b82c24abfa1f5dd930129e8735cf54f82cf43bff8adc2c93bbabd7d8c1a5773756c2df49f3ae3d64d773a4bccf5c5e168da3c05c33552735db69eaf76eadd5e13e0b69fd1d398f5bfff977c38e335a0c37bc549f10fc49f03978730d3d5e1f0de6a7283f45b8d21f98559ae6b7d0f89f82af39b57fc2e019b656ed2c8a4fcdb11a34eda587c55eb1083ffbce323b6e0c9895b6533a6eac5539843ce399d21885eac696fb76ef5a412dbe836e7ae4c8f17849c69aeb64d79d71b645024fcc605c6f39a48c60e218df35c0ee985809fec73cd05a9a055f)))
(br 228
(pk 9 27 0x12f5afe7346a4aee492ea5f74425b1103f7e556f91ebb89e4fb6c2f86f32efd1096ceaebd0245174f2c96ce5eebb8ce2dc30481304bbc6db8e504a62ef1a8691c0b66b816a3deb0294d13dd58eadebaf90c8f1fca5b63a6b256e977af6f4f55fd8a812ad35e4c05b0c6aabf161c6cbc4e76293dcc097d0dd94f073d6b76f4dd9f78e20f1eb93dea6ad8e3e83cd75f2e90fc47f4a0a70c5ed627ee85ffa6b17a05b4a36c79d4f5c17a586f15796ebd0be953e3b4e6bf1a43f30b84f3fc2ec546c369fa4c337d257d8778b74a47f85d3b05e125486c489643093a2121ad9fe69aee227d2d85e0851d7f7ad7cb6756626340495468be87048675f40bf98bf243fbb8bfbac3abde3ef0bfef79a35da27eee9aeff9356d17c733912d05be5fb3c757ba492fc697737ecfc790de2bd8d290c454bbe9cd1a5f6e12be8fecf3496edd2a218adbaacf99f2fe1db483563eddbef78a4fceacbfc99e302af047c52e5f6785a2fa3c5dedc0ef5c87e6ff0b)
(pk 7 20 0x47867af3a6b6d51cf7723cf502f7e9f1d5e2b0e2df8a198ab7e76adf4b9c93ef7a67a4de63ac3abd56057e2f3869ae05fea1c2782d938110e6339d7740a5c4473be66f98f3f186160ec980bfd5b82d0de672378c683cebe13e9e392fdb62988f4f354a46ddc74b2316f8acc67d863ea5e718ad9db057c1737cbe86167b93da605c91ce455f1bdfc5eb)))))))))
(br 180
(br 84
(br 182
(br 112
(br 164
(pk 7 26 0xb78d46ac63cfb3a0c33ac876e9943f273c24ad22f924b4dc65c6a718e8974ab1bf3da2e6adf2a897bbe5f16ad241fd42cafcd4cadf6e7d047a71583e096fe2e18d3cf4e78398bf19a2832e99c7d6c7f7ee216708e2b2899dbb29d7569076793e69cdc7e2cc5002e3176d70a29cf026ce5907e9cf9f78126e436266efb8f69)
(br 143
(pk 7 19 0x3443d0f1b4cf3ab9e10d9d009691d37c73c76367a1a228bce4f6cf16336427dca0d36669320d67d173ddb24371911a2bcf21253a8d6a228acee92ce935946d1a46a719e71cef855f0b9f3d8246b7fdc6c8b48e78d922c6df2c33d7b8d6011649e4a6734717e9067b9562079a918ab9e7d6ba1)
(pk 9 30 0x347eb9cff7bd77aeb20f46cf2f31141dba536df31061d13eb31b3c62dc7de1ebe88883ceb4e6896323bbea22afc12b38fd7b187643b74f3edcf73d72f7184ee7cf4094f4bab5c8771b71c5cfaee5011edd2d2783d1b6fbde8310e6f263a4a8f5dee5ecd76859d117819a2569b1a21bfbfe8a86fee228bd79c68e7be0e1eb965cc65be8dbe988e6620672e765ff99cf72a9d794fae3d71fba41fa709d8db97953d19120e3225ab2c84fd16e2da58a0771c90626ba209b771a0d2b7cb7728b68116dc7e2c99cbaa773418b36701db8a9f1701e4ce51b8a4d8b826dd6728b835f16da65ab5dc63a506e65d71ace2b6398fbc0332ede983c975b8fd4d5c6dcf5f8003d37bc87a70a92a1ad70f0d5e7a21d81f6781e6ae2cf307066ce074f43e9d77ae4f4b5fde07729ef03b79964f5f4427934eb9260ee30adca59d8ba9d74d1b3c28a0f2a1b141037d21bdf91b8e43ed09255e7a2f8b53ba58ed4930eedc7ae1f39fed799ac56b5d4ebf6383c0f628607033a61bdbad7076716e3192dcbabf4f54e55ad771a57983dcf38ed0317a6dbeb3d08bffa9b1788a2b4f5d22dd65d26b15956e36f41cbf2220efe086e20e0d9d3d6a2c99db)))
(br 110
(pk 8 27 0x252d9a988ddef0772762f3b18f5bffa4db4b75b4bb3b37978cf0fabf139eb11de54a1e88eb384907b5b4d97fd79b8f88357e0a29f7e2cf59a6227ae6b511c92a49be8d28a33975d773da2e6332f2dcee1395e075f9ebcd112dace0d9e8f59f64cac7acd4fab3b601a3792b9ada487da2f357bdc65b60f7695124976c6297109cdf5d36fa4b3ba4bd6f7078e2deb44e6076399be92ddf397f9b21a76e672c92a884533cd1eb3d7bf0b2a24bcdb3b37c2da4d8be49d4b20f7d39155c462075b3de33677cf0c322f8d)
(br 117
(pk 9 29 0xf709889e474be21ae25070797a0b1efa11923b51b59fe9b43b3475ce10bd4c7c40e3a7362aeea121c8215a4ffcff9be73645e12bd49be751d057e444ffd08c924b59245ea70790eb7be9676d446f46bdb4b2ba7ac57be39d448b96ef3087fdcf39a089a811697237fc536799f2a88bbdd8adb0790e3afac7842788c54525cf1592e5e22833fe6c8ebd0ae85fb678e28f15d439e3da22e8c214972b884262b639322851bdc35c5e9ab0a2622f15a373fc45a4211337b241e236b0856c2b2685f6f3c4a264dfed3c66c4ae7911d9dc50bd6debc4e66b6d885244496addda5bc91109904cb6cbca9f4e5bd8d84ee6d2e9228c12d8a2d69ddb62ff93571b358e090989a8362eb388bb6c1b25c84b269b9c4ee016f5be8d8c5ef5b46323a37a7af890e596da54e42f070d)
(pk 8 27 0x5d5fb379a7a338b486b9ea1362e59539d349abc6762e59e73d68d0383d6e1443f813aa448bdc2395b6da40cdace9219e3dceed5f8bc1f7ac4d0d770a51ebb119ef46e743b053d237cc4a8c4feda4ed2575dee12a6cf5acedb546367bb59b6b117f88f14a0eeda9c1eaf60a1c9b179987cf26bc51e2e62b3952643add1a9df7c892462e6f71d2a751eb2d81cb3ebc765c13e597236d73cf43a7a268bcf1517b8ccaadd2e750396c341556d36e19703b155e7505d73972a22e9dd676d945ce8d5fe8874d12d9eb6e7b844dedbe2359192a358bacf07b9e7ad24e911568a7721c43ef9d40eafa11f5df062e77d745e07799cc55eda851af7fa3c4f1827adb6add1a9dc0e5957834af3ae7a5ce75b40b937a58cded0bdce61dacc4f2e54d9ff))))
(br 166
(br 112
(br 123
(pk 6 23 0x39de42829b435bdbd5f8c8c257c6caf6646d562be5167a476ae03fbc555f92dae2506f7bd62bc6506670ec7ad1b4717ef592d465e877bd6dc5748ed3d3be9c21e9)
(br 99
(pk 8 25 0x7d49337d5ca3b74dfd9ab1c73260f1d0dcaa086e0a1bbeb41d78ccc8ccd66cfa830094e2795fa3b62233e75fb9904676339994506deac23a21e083ebebd1d68e3476d0632a76f41d81dabd4900c77029b6a710fa24fb9dcab9b67ae5e00caff538b5bd26f9638fd0616f5203fafecdd7ea383b061726454330c7490833e8bea7c1e7ab2ba186f7ae5e09fb70d75bd3d21ce6420f3d715431fbe5065bccc761bf39ce30b44e69c5bfa6af39cd838db72e24db2939fa23b03e6b99df5186de335bb71cd1ae2e19e6ae81d9f95f061b9569deb)
(pk 9 31 0xde799e6554746a736fe98b04cc844644391c5d2036dbfb669dea382d31afa75628de5173210760e393a716de9eb20b6d6eb7b1c6f5f888e8c88d9807410d73d73bcba4f21316349d46f1933af0dc39f1a52435e668d9b2e639ee1af0ce88bd3d6b09d5d26c9cc9ff4e2e77100ba454d45e5d8d39944cc74449c08ca2c1038c80cf58e8aabce79c36fe84ee4449de0909eb0e97afd8cfa7221e7746cf59744e66a2716deaa904affb367d2362f5183b2eb3476195e3d70eccd9ad6175d1a365ef34186b8fcaf6acd2b189c851b2e8d243ade832d9ab9520f39f4e2f5bd335eb118dc35cb6cdce3a46cc5c31cecc89ac87366d99076bf0d49c8d077384235ca27783b27867c1e3790e6bfa3596de666e2c5b5babc0a9359d36716322f5f8b6bf6a57b329dc9cf02bd63d643ae8cc3b1a265ae0c9)))
(pk 9 28 0x1670979d45bd335de8dc31ce7a27118eb6c6ed9ff0fbde81233d6a773ecd7090e972aace4fb31d19bc9a8bc5488badb5a2faef790e2ef39e4effa10b1ca506b39aa9db66b7d4da7a6cb1e37128ff4acc7ae6df40e438cf9d6735275b3cc0fd22e8a3bf0401736debbb8efbfc9c1b6d84f4e169b7252b85d74add44ef2b99c2a33e21e096c6770c254b99db6a3b0fa4bdee73ff7deb3fe05a228b98e8668722e440917d288ac6866321f7d54e07157f5bd57bcfde96b3419e439adce110f95393bd050f9e0bc84333e8724cb8883b09a5acc74b3c135b840e4135a5ab71d328d0f88dffbe0551b7d9be573d0443d397443f98e8541d6ee443d78682f22e70b611cd632134ee751d4b598cc7d5e08b32f2bcd7e0cf3c8aa3416fb44ef57ae143c51286e7d9691db379fca332a2dab893f942da830aedee2476e521e6979486ef37105095981d1d844661a8d7e439b0ad787c3bc0fe72ba5076fffa6708cdd267359d063e83b4bb673838cf348ecfc1eb9ba577bcfeb80e87b68a24ee1b99cf33eb71ebf94a445fe9f2b3df0be3437e6bfde94f))
(br 134
(br 178
(pk 8 26 0x5b6ced6cca4ceba1f190a5769c9dd88f35fafee23227e52de122e87619cfee30b956e10957c68b186f76fa5c5f352da30beb675579552e2287b6410fbb45e97292a153a344c57c347f709ab17c246899fc6dcaf5ea2b69182acd7e69948beb6498622e7311fd75c2972578f3c3f155793b9ca78a504b6d187c2bee2df390efc5d155f46b85be872ddb6e95f8ac7f3327d3c865dff1da29cfecd7e20173b3842be1ae86170e69ddd22b2aabc3e6b0b975e6e16fb138dea92357fe6b1d846de9cdce6b5f59c1db1e130f9a63f9892acf4bb7cf527cf405c8c74c5a48de674f41db9dcf7bb71435b956e181)
(pk 8 23 0x311ae1bfc0ba51f8aba4e98232529b02fdac71cc1d6c8166af094670d4423c2332f297390d3c52ab21d1be24ba042336af3a493357bb58e52628619495b03af927be59dcadc46eb7018bfc506047a77196fda047073b4e6b64da0b7abe6f43f1a2f99a0d2507cc5bfc71c17a4dda0bedc1da0df2a4dce5a59e9db8b8da8e250fc4ac230882ea27197817268a2bf0cb6c437043fd936d511e9d2653ef28a3e243f337efd1a0718b797b79c5b05ecd5fa852b31e2514627ebd19508e84c1ebf198bd2c3139cf1aff15810cd4e5b493388272afccf0c95be62ff25c9cf52f8e5e773d26ed5d09))
(br 110
(br 186
(pk 8 24 0xf3277872d1b5eb1b88ae3288846103b116fc3d613be47767857fa4987b6719eb6d9d924f3c6ffd2d87c6edb5fb645b6dcf4578dc7dca8578d2e0b8fce386f3f79c6d93711bef823ef1ec62244b4dd5e7ad25fe3f79a6ba8bb331c7adb6122135086fc0895bc7f08e7acd94eb83b28bb306e1335c375b1b7e8938c55f56d8bca24ab71298beadf49e60f9504868f30893cd7106c25c6fa8a87eb693512523733cd02ebf8d)
(pk 9 29 0x72924a4ec66a4b60cc238cb9cea517696fde97375ba0d8e490bd7ce75b44715b1199198f484ab60709a4ace6b7f83d6e2b8ec4a05c5bb77d4a24ddcf639a0c4261b6c5c5eb291b99cd8f7b174a7a178455b5f1fa3b7fbcc0ab994fbd99e668a5092dcb625679a05f6cdb6b11cd9b6492f9799bfde70cf34d9895ab8b632f72496cbc431a076096d95c569327dc2374f5a202ec5cef4984774a5b44944ade6ca249a51b76ebe1790b51c2030dca98e941d8c8bd38d883c7126211c565242be2712a8b9c7266612cf97af05b8d9bbf171345cf344db357688bcf8d4762b3105d7c7c4afaa3b128dc2ada2e7f7a3b3cb14d767a4c2dadc4334a3735c9669abcdfe11c5b5ba53941277b1756317ede296b15daabdceff66a4d11c23a3b2e34495e621d96fd218fef1bb44d52619f1eb77a5161372d8dbdbf59d3688ee92d21eb1098a535076f349ba4b8bfca2e628b652d0bcac4ff415cafde4ef260f1856e014ac6727f42b0ec33bbc51c5c5115a4d44bcc421bfbd2d093edf93de9a27bc66ad7d1a27df))
(br 104
(pk 3 6 0x73915ba34d9356cd)
(br 206
(br 187
(pk 7 30 0x19a5d5fbeb6c0f6688f9c4d9cefcd30efb97e4494c5b63f8c4ab6d7fa5d0c5fcf3561df12d85b55ca1039e4ba229de516d85c7d573cb563a5a0b3d16befba262c7bdc543e13112a8c5cf9e559ab25234eabbfdbe77a5c4d178075384c7495fe9711575b36d2f50216d28bc7a43a67)
(pk 9 36 0xe3538730c510b8dd255ee77d77b45cf1f5dfb690dcff94db685be27c3433aac0ae3e33ef067abd078da30a344535bfd266a9b0ba8467bf0c437842a224d81c6bed0de0a4cd4e63f1a951aeda5a176f8969fb1db6071918f99aa4e1904674766b63a84a2229b496f87d9a860dbf092bda21f17a091fbe4a4d5191b240e02d79a235d3646b588ef63346de0f8796c377160f8de879e126379e64e9221bfb8bf2d9b8cf3808e661967911ca4b65d53ba79e5405193988a6ae919d88afb3ebd6f928c5e84a1184630cdbaf417939e825445c916f9c67049285b6dbea4c239f5888d2bb9ab73d36b38455879c0e6c8aa49b637af7bbbca104eff19ce0f83fa2229aa6c1e0edee22e73118ba157f3c720dba4a4c5c59ce6445d7a238611a9f9eaf2adf254faf9422847c466e92935f39f5edb4db2a512516dd20963bb5ce0f778e7fd2e13618950524effa2f99ce904d62f237490cd6af415f17df47cd18d40b84ef1e71e13496fa5c67257fe28f7f79da0759c652d6db1c3ff3498a304ba229a9bf7ef96197e2f0fb7d1b1ba35d2cd57f1))
(pk 9 32 0x1ba4ed8bd0fabce92136cc2be17848da4efe637163cab3b87c7ee9799885c9dd2843ce2310a5a545f2adde1910bcc45cec776928a82e747d55fdc0bcb837626b4910a6f6d36d12cd9c65b6209c118407218627c88e1bceedb04b8d5cef044aa77b381b5e397e52adc2816e2e7661eb6d87c42be36beaf74ba08ae94d949431fbcc75cedb7e804c35f21adb1e2a1f39497480e42faa5c4504861a159eb74a0ed943b692879ea14c12343e646d337bbe5431ca53cc8506ed4ddf9b60763bcdb8a4ddafa8ce30b7c7287ece922324c54bc8e8ec758fb69b230be504b3ef83437971581a22645d6dc30afca6df98b3815747f3f2d774e4cdb3717ae04517798faa541374985c7c58bc6de7b710936cce1ce5c25db193109b7c89d4741a0d72de57dc630d5e1bb9d36b398a1a842e317c9ff1b31b891dc2b879545c648fd40a3a0478ec1bb6a05f28ce0b8178217c3660903908251f21dbe6e05fcd1a3279c114618fd3693bff10fa8883c1a075cfad472357c2e2a7ab17f8c0e9713b86adae738f172ac87a7)))))))
(br 90
(br 117
(pk 9 28 0x688f2069eb9cf1e5f358ae871cc3595c379e39bc9b2de9ebb7f351937cf81d0218b4c371e5c4ea7c935cf8bb0086b81c63c35a86271ef526f4492d6399b6efa8aeec5e71cf248cd968fd3448eb909eba05fe5e19a6ae3d899a6c345f7ac5e44fa0d3a3cd8a48e6cd333d6e70d18b9fff124bda950733a662f5e68bd2baf9eb9cfc7a50719162ed4d8da0735a3738eae76a336ee611d189154a5dcbc1326e4f3e5df7c465c71e0451b9f3d779b7ca39a4a2fe1334358be2069cf9a3adb21c93f4ae6faf81cc797d02d14a2f3218be82ceaca2e70e3b090e0b46ccdce816daef7d762815a2941b9a2f82d74b09893bdcf9453e31f13c4eacb6a241a421525f784ac5eb9f4bc2e3986ae6cb38a97bd81d024f9de17f889b332d0cf1936f224323db1f7842ae0b1b60b93fd867b4cc46cec466b639eb353105118d5ac0a66f5c757f4317fde3a2e7acbfbe0caba3626933e0493e3566c65a26aefa4decdf4da89fe870cb7d7cd53575657034145723fa811ac6433f42e532b)
(br 121
(pk 8 22 0xa97f1b9abc5639bdbb44a870385817b63719494db7c791cffd24d59cf0b9de7ae1eb9543a0598ccf24e6f89f1e5b89d24b7af03d5fcf4f4277b1d09d2a366e85c7377961ff09e07e8dd04deae69233e7dc2271d221345d7adf4ae43b347e62c658f49a4884730b92bfc5ddd47be7c9c2739f6b7d813a4f60eb60a978175e9b6fa48579f3c8d6463a3ad7ba502cc261d0f31227f1)
(br 113
(pk 9 35 0x63cf6685bdeb7edc56d35368d8da0f28a4d775388a3f2fb140bb384c6ecd21daaf35f9995cdd014b724873160f1271e6d798aebe178be56b76a9b46233a73e5ba32a5bb58c782ece59cade65277adf7c6217257300bb7732d90e3af941874bf671f5d193e6a7b19d3d3bc8776814533d773e7169b623992efbcfa42b6fbcdda6257395aa0b8563e9b312137cfacfd32b8e33d944d6dd29732b1ec4617d20b8a4a2b39d66748a55efc4a62d576948fd363719099ad259af36f87c126241fbf06dbf89e25f6f90e779ebb9edb2882cf71a016c27b5399dadd6f19249cf1e8373e15b74e8748762c5466335121dd2d46b7e0fa5034567ae2721c7be99b1de793d739afd6e9b0b80d665115377cde20badcf5d89371a2ddd32be3d36cd15e3454171d7492adf384e0b81c5bde7d844ebedd36edc70e3cbeb679b876d04ef2a22fadce8be3a516fc681719d87c45b04ebe3e9b46b74170af88f53af307c3d4e23ae1f3392642713e7c2f5bb14262fa573867dd6fbbc6f57dbfd2249d292d9cdd229468d6fdf8e12c31b36de57c7ad394fba06e3d773120f3bde25b85c925bbf0171f2d9d17e35adeb)
(pk 9 29 0xb1f5de0f0d3cf1d5cf52977f30240a4f8bde455439eb28926719d5b7dcffa05fccf63ca31568a04df7af747516ca94c275de49e61eb1f2a275795dcf288e868811a58a7ace63bcce97fc0785c43fa47ccd10fa2de9cd18d11f6a06c683ecc3ab465e0f991ef315b92119517b9f468cafca6059583e07dbd2a66621aa70aeecbfc45c420b134877b0b707ade3e0b66b7a37b1d4e54a51a0e37a1f3139bda507ce8c44d2b90e6aff1d07cdabc930347565526db8accc5311721c067ac669ab585d34ba7a9672b316eba5eb2882cff6a934dea1c9e81bdef821159eab0bab0b6975ef6e854636ee629a4839dbb7a43ef8241758529279f3d6e78e96dde0e3b719c6fb3dbb2fa929ea163cff8e34add0483cae7335addcf0b81722e7fb8d0e359189a0a02a7c9ebead17b0eac9a6fd795fd22b3993fd5f09f7980d7763dec1da897bdc636ef95cd56e0fdd14c75619e3ab07a88f2b619a7561746aee2b4934fe87aac2698ad27e9d5f1bbc16ef6574fef9a9987ca27565b0b38c64e8efff0cc7cab9fce0ebbe270d7312bb84c1ee7ddf11ce31e63cba1bbe6ff48ad36e603179ab6c7774b6ff28bd7))))
(br 166
(br 112
(pk 8 25 0xd1af43b9977e719df9a9cef595fb673e556d99956b38c9aff82159f3467a2c741949aad81c869e59cbbf3cdb741e109d1ce21dcb7734890c968ef71cabc425b5b80de63ac7345a98fce072a109c5b75fe10b75fee64a5e39f57adcf582894f58953f4405dd07a9c65fe39cf7e8dd5b8b70dff25333d6fb9bbe0bc88a9c92894d907bfd4e93f4646d9941bcca57ef75bef49be739da8d45e8363ba6f3824d88a08699a070765d14dd34d8bd638cef807fa17edb35367d73967a507b7c5e8ab341a2264faf7dfbd61ffbe1aa2439a4beadc93d2994ef59e66a9bdb3451b73a48ea09c93c874a10e293d1ebc706ef43980ca495bd72f5ebe34df1ad795e0539fd2bce8889efde737fcc1ebf3909452605825fea95e5403fd5be9)
(pk 8 27 0x105f5bdcd4dc3469cc74691b1bdc09bff26b88955e68363f35498ea8a7a5c8d4322432a6fee8f5d9e2789f1b772fc1bc6ad868ddfa398673b12f7152da5c45023d69ebb8e751559bf5f8f0675b2531e77145785475135ccb669e3d8a51709282b8f55a5cff8659f0267585983d79a9379a8e8d336e9cc549f4b8353f446a2aff39dbbf7a4bb9ccb6416fba6b70df78e7cf2199aaf723a3d7e71103635d2fa87))
(br 186
(pk 9 25 0x12d2fe6c6a5ec738b5787c4f622131fe693090fd1bf486ff0688a4c87df1774f664d75b1887e104ce605629ff1a39e353c5b4391bf48ddf21bea533237c5445b74c1cf8835679ae4d75b2ce25f19ae520d6fb36768d4d8150e21f6cdb81289210386ef580e8159d44a4efdbab70b3b1861d5dbc30b157ea8f59b5b62103b75f4fb7e06d3866c46442b679c6a4c2734f321c3951156d509ff24956db7101af5f3c9ae093d6dc43b10a5c331985ca75e2ac87a240981055aae30b6bea531d68a35b8b6c43e2dd5d7495e9340ace1139a5c3efa2a3fc34c4944477c39df867d1a70f9c86df0f8b637357b9f77128579c2a42fa3f81c3e17b70b0a83473df6d25b1a4c82530b19b2298477b998ea4a5d0ce3125c66ca6d761a35b482e8ec1add1df10f5aea3524ab73f3c73f7784c7b7714f16d9cd6703a9c9f73b8c173ab0379e870a8930d26664a3715c7a3b71a79f494732a0b415b8a6e7817f10aa1cb69739e90cd3724163a62cbaf3237c425930c866652e778e290e295f8bc2ee923ef)
(br 194
(br 165
(pk 8 22 0xf858880b2a977b95e227527bdda8d7e816a2941a253a83487498ddef7d8210e55f5e51a5b016947d709452bdd2e8d875cd939a0a4c741a37ff127ffbe38910ed52b1df5062b1eb351eb668339c2c563e352f36df66f6df5da1bc17f93c6f184c58a8a69b331117956ce20b34a28363a6d291bf56773c1ef7af0454ab659ce4b6c41f49ab18ad677b9c5838b39c85999ebdf5f)
(br 183
(pk 7 20 0x18a882e8606fdecce9984094f3a7aadd0a6f7876433a6e99d2e71297af1eb017dfb618b357bd70de340b69b8a63387c64c5be30b9ece6fb1c1cdb75673d0c7e734b86e1724f7cc4e7a1ce775646b539cf5ee8db7ae0fd)
(pk 9 27 0x17c350b73312936e2e77d21aacff3d6a237c2c77c5aadb0416b6e16512adaadbc78be0b28bc47c6e3554529e2b3a5ce4be870f16222ace137f8dca8cf7df496bc02f74be82228dc872a6633b39bff45f7d1bd7929b18e9b34b948bd36af7d433d65b2f8dc2e2e82c446651726237806bbcede8dc7e04bd7be0b8bac61a4c6edf7ba5c44f5adc514f4add063cee7b749e227aec297297b9537c87363129eb1ebb75f0890f1f361eb66ed1fa5d3618a1f38fdda52b3a6dba7564fb09ad6c112dbebb153a0c1649ef8c649613634bbdc067ba92c2eac5304667e04dbb981c276c7b36e8dcc58e031f9eb1cf6106dda9e05d456e071f16ef58ead9ed9ce2a7262975b961394faf087b08ce495f3ab2c217415b9cc17f4521f13af0dba3382c3ec52e7564f0ad7b6d3643fa07145e27ac0edea4abc66ba932917feeff3f9a7f954d5cf5ddef1b6e464d5da37a6c5339cb71f0ada17058de55add298ee507f9e587fcb3e49cfeaf8e1fa1317a1fdd0dc3e54a77f9d1dabef5cb773913efb9ee52a25ef3d76f5470581c34820c85fe8ea0d36cd111bb54bae71503b20dd5b539ad8dd0b7f90fbe3d61f1140ec776b7dce9ef18d)))
(br 198
(br 93
(pk 8 25 0x5d5f9bbde8315ba422b9c1578fe6994bde924210f98bc21739c8888a3a3e5fef95e123defdf5b3bc4df0357cdc47c56439ac21af0376c5e4a21f9c2c2f24df83821f335359287dcf8e37d7fb4110b811aafc0d1f416d98f5e81a73ff716d8670759cdc69c1ec5dfe4efcf5f17edcc49cd8f0994e3e698d3df1a6e7393120905b4533c0bba2fbc86f63e4a044a1f49f7fa5f88a9b2a9e426e9bfc64940ef17388bccd62a2b3505d045eafd51a805e7fa7d7213358e8d644e63573a78346b03955b)
(br 165
(pk 8 29 0x10ec53fdcc2ee149bde4ee0b6cf79c5bf3bd72ac8733be71c45efa0bffa50ce693ff7dcf19d87af894d5fedb59db2cc16db5d762e7381c2ec57d6e22fc98d2e78de0f1f37cd305bc8be02ff67ae15dcd3312dc41634b9ec521c1eea810d41e17f1099fee768ba68173d8a6a37a8e0bf985efa5fdd1bebe69b14a233a8edd3e85d774f37c345dc697359c1afa74dff702dbe672e2f8677ce4ddba509b748717843673cb7de681222bcccbe95ee63c7c9e6a868cc884ca873098eacffe0715355b)
(br 183
(pk 6 18 0x6a076ebea6ff688a1321c0bde1f1b8d7cc81c7150ce162120417b666156f9ac5ff706bc4171ba6d3ba5c75f487af)
(pk 9 32 0x7fb30dca9293b885251b252770c19e77090ceb6fa4d9287d04ab7d8113ebdb67fb7c2c0bdd371052096e8ef040a8edf56930490eb39a6b6de65b0584c845e10b326dac21fa73906dde23e2f8aef421d25b6f3822f7fbc5da66fa9b1d114b9b96e367fcd5725fdf17c0b97f9c16f74b90daa5272731d5f935debf888b7d28d5b3a9d8ba5d6e63ce857fc63fc5296cd25382c23ce17ece0b92a1f9e393cd9b9f0aa0ca4d35e642ff09b7d8f17fdc5fd50e20b977daf0a97c73df2573cc4aee78f3ee88eedc0bbd71a7fe99e26b9e559cec2dbb02ba071e6bf8281038a6f776b54b6974317e6d8e59d98cdaa21af02ff40a33578de05788be43f6861865b5b81db7f50e71ea1ae8da57ae2a1534af894a2929e150f1a7ba6b789b2297510e0f78fb84c27950d19b1e18be037681cd60d27ad9266c672e02eb74a69fdd16f98ef359dcf115ba36108a7252e278f9befac9b74934ec6e415b20c09ba67360847ca80bf42a0bd7e3c2dc8609d33a6a243b73ab15f4529e5f62edddf354a41c7af02292a3357a4beafac5da2e782e8115299f56f9fcd))))
(pk 8 20 0x78a4d5e3bd3415390e74d7c172ee2f2a5b18c0afc722ab7f176b9f413386739fc6c6bf39d6cf1bb9d30b37c7e2b671abbe0e119b2492b7ebc2b039a4ba196cb393d894466e6e7835fe2797a6c6f61888e8360869f893f7d5f8f1ac2b5e28a1f8a4c0bc12bcd6ff43a70d61f39d343dc4d559cbec47357838c44d8137c2cac73d9cdb0b191bbb4b6815f8375f05954b61319639ac9502e40e20beac175e11df8d)))))))
(br 84
(br 117
(br 137
(pk 8 25 0x39311f5861c38c6db3d61fdba308763ce35a88c4cfde108426b57350531c3bfc1a0cf19f89acab70bd930ed4872a19ae86d7adb68322d4e937b2943505778c4936a9e288368c82e626a0aa7672d0c3bfed73506b3178c5eb418ce9c1edb3581b6e4f7b034177fb9cf6a7108181c3110bdace071941b0e6a93c70bc2115cbed73fc34ffe7253d60f15d3c474edb591676a31331f9aab81dec96ef7cb49e934b08d2c45ce4972492b90acec741df8ba9aef8b71a5aa77d4b2237b22c7e933d6bf2580d0607cd06d257fad76d93b7c9acb28c5b9ff9c22ab8969c124ff02a747ec9ce646a5e0af8746965b95c8b4f14d78f4ce9829cef58c3abb19b)
(br 159
(pk 6 14 0x330193deca056e0b8a988ac0d8c4247e4b05df446cc0eae3d9eb969161fe4edcf6076292c9587278a69ee5ae32cf260b84302404ae537eb5)
(br 225
(pk 9 26 0xd4f14b37c8ae994d12c1c0a08e06b171937ef79b6c6a25989541715194918f8b7ece4f08cd8e2976623cd12a0d4e33bf916bf18bd91941adedf228aa4cd42607c73dd7e13195bd6e6a5fa2d2678f38ab340ec739811292c789ca88ab14181dbe0bafdeb19bfd7ec75bde621da81dbe937bc1ab229f0e459b76e0d15612ae61dee131690cf97f49364bd68a0426a3be73a6ff4f4989e1709ae7e8e4967ac1e222f423258a23d1252fcce04e64d8179c6a17158d85fd9d1b0e331fa0dc588e3b82e930af6b8fee9964f5cd97fce9dd6f01be4478e25993979e395d6749538ebfe33c3ade459fe12813d623730782e4b62a6cc522c44b0364b526cff66931fade7ad8e3b2e39caf3662a382ef307a5dfe6fb963a78f718b0f8f466a3292e75524987494dadeae32813d6e72fe9e3bf43632b83663cbbe5eca04b26a5571)
(pk 9 24 0x5b8cc1a4a2782de712d7f262e9ee9c628b1ec0ddfcd70f37b5fb32324de65d2b3dccfedae069a8ac1c4f2fed7590ced703bee1d4423ff5bb9efe1ade44b9d9f8816bbc4d36c1d449ceb2396a03d38d42e6f869167fdfce6e7a1ce9815c6dc46656db315bde659539e76e07f78a2253c77c8b5384d3b988d6466245ffbe89a31b7cd15353fcb181c5a41abfe384a4dbc893a9ad3b9888e36e712ed83d6e459658e0ba89cbe8ac08cc6ce38c7342b2202cd9f5371b3edf8cd7e96253125b4416adcef0493ea173c5a57f15114926b7deb187e7b695ba8417571364b22df561c0e635bd265fcd77bd4e25bd6f32c86123c71ab11eb63ad735114b2db05aa70682e1f9aa7bcd985fd3e5fde681333cd658e79cb51b470e733fcab9c517ac22f0e0b4b20cf2ad2d689ccf5ad70b6f3d8a61e844f85c1a4d00527df9aa0c2d11dcb6dc78daeb3ba64581f1c5174ef4e39d44e43466e3afc06836d9741dbd606f3cae53544848e6c393e510488928bb02035e68cd55ce785c4654937ac77f3c6c99f))))
(br 137
(br 99
(pk 8 24 0x3dea7723f465f90e6697f3f0ddeb7d4e5476ae3d60a233d60752a74ffbc1e5bb34242e17ecc25a3522d26afdea77d4d83c5f2627afefae92921ffc464f9227ac8e4cdec1ebe781fde8edc60f7fa4d3d57a6658c7b14bd63d7028ec5a57e5bb99394413e9e05fdff5f262513da0d365521f9c2eab9483c9e092a7cba454934f38598b4a363a5992d44bfa2c4f270d69bf1258b4b9ee7a12df1e2b979d33da7ce9d389f5bbe58f15d488a2d29e9265ee30b8da56ba4fc50e1782eef204f5ac9112ecc0bb1c7)
(pk 8 29 0x6a9b22caa46625904d5def49df954262f1f814c470a2c7eae6b870069e9b25b99b663d225d39eb2916e7adec8b539d41e8d73cc3916ae0730f7e73d2c124f9ad08c53677964aa4b3939a4a1c626a15daa780c4f072908dfba4345bb53ac72ce2a0de74caf423bf51b70e439c70259236f59cce49ecc46919ccd54e3f0191e70c518ab1cd4665e4b21cea72d61637088146f63a9b0dbbd2369609393d6e739944d9ff08c46ae22daa5aa703b1f0e4f9ae5c339774b1cd4c56703a0416964749e4b11b870e722a6b3993871e1ca143b9e052ac9f2c857213aa9d016f6ce8cc38f77f925fce9441277a04f59ace6e73927fd06a7ad2df56f418ebfce44455cf1a512fcc219f3e8194b1c7e663932c7902c54217))
(br 105
(pk 7 23 0x74d78f7eeaf3bc4f31845eb1d4b8d3ff1bdcc97a751c928ef0e66b91ec3422163c385c17a78e64eff51c24179ee3f526b311bdccb8b9dbfde670c6c4faf13cc272a3b0fe2a116b91799ed1b1bd5eff171973bd4e2d25963c4e0cf85d0e6f79c0242e0d4f51d42e139133e5911138fb3)
(br 127
(br 116
(pk 6 15 0x19a354627ce727df90e1d40b9dbd6602ae96ef5e6abb153b8ccd1dabd07dfdd221f1cc3c99aa53644f51)
(br 93
(pk 5 16 0x2bafe237b4ee3aff09e1cd940abce67ac1849d7fdf049dee7)
(br 69
(pk 5 15 0x3dd7ace66592782492f58a5ccae51f9cef73cd6f71d)
(pk 9 27 0x8ed3b9248d1db1c5261af1176f876fa50bde7887573bd67408cdeb3973afe090fe015b75fef5ae0fe62fab8d29f927d3166ceb72b84a34c16480a11c93269eba5c22b7ac2fe4dd20363a51fd2db3c1eb375bdfb1cae8b15c6e667bdeb25b75c7acad8e630060a51f306e94f7bf11b924cc274f6cafde8a6ddf559cf7ab855ab98dcf2bdac51f39dc49045cab4a8c256657749bdcf24f3b0fef171f322efe18c1249c96a9e498255facea5d2cd03d7161efe76339d440fac21323d677bb9deb159ac912b5a78e9b6cd61d67408c2724e1392a055f2e61d0e21cf5a8e9ddc69e96328bbd8c7353bccd7b18c06b7186bcae9dc745e825673d66b5fdce2cb9a704aec66f6794b45b48bcef00a2d9f26da48b8c62af9c8f13ad722c12de81f02a5738fd2e03926b28a7a9c877317e4eda4cddf46c4aa268b58f675c227849de2c6e7c50c600fbd63bddbe4fa5063c388a3f10bccc5d2071595d6e45d7895ec5977e69bf7f73c1225e717f17916949f70a3b18c7120d94a53d8adc203514f0d318d3deed6d7d73bdcf27ca20913bd60c69ee7fe29cae709ee5d269691dfbd671d51c0a37a3289ab0493e0ce5c1ec7b5cea37a3b10ffe21d161633a6ac9faf409adbee7a1))))
(br 121
(pk 6 25 0xaf0142f5d49b45cf0293e21fc4b28d4f874d9ad2d30e53ab913d6117307ad182446446a42814fb8cb89de173c6ee21ebc73be578693ba78b2c3a5aff4f5cf279eb276675)
(br 90
(pk 6 22 0x16ba8afe46deb628b4a335916a70688c757ebf988279ce15721c3ac3f3c882d78d92cae6abf8bfc48773c8a51985c0b919eb5b916a707b9e9f10e4e9ddfe75)
(pk 9 35 0x288a35e57cee572bdeb0693bff88efe2c8accd0a273ef735298f477984f24dfbfb33c4e7636df9dee789a3883dca7ac8b0af595fca2870d3537d2caf2f3580d79df9be9e2f57b9eb707b993b7221d5e628303ade7bdb04c873a6f835c63296b35b67acd62b35311793c960601aff4380d1da48bd6ef127b961e34bf04a358f5baeee3078bc1a510b9be5c44ea39ce4aa2e7b6d1b0680c4d5ba347c57cb57f669f8511fa051d93872cd26bf86b9eb0cfb6c3fe2c382e3a7e69e6fb58bc8c23e98e2e1311fd8a3abf2b92d99a86bafe0b8f7aba1fc54e77b1e2729ca5646d078746d0798e1c4b05d35a8daedb666a533f7f22cc385caf0278a7a4f89a8d2bb9db8d7f05f9cb5cbcdb5fcf69e941eb399dbf03036e9187464b4a7ac1ec7b8cd76e44ff3d627167ccae31824d6e76a3a7775044cd46ccba27cf4ef7f80cd60528d5d02ff039eefd9a624f089e21093a4c0cf913a8deda58a8dfec78110e1724d3e289878196874bd31f4481bf97f77b9e11b563d78afb5d3cf10d757b983fbea6edc55c3371ebd8a9e9cd7f04bfcefa715dd31f88aa73171b1deb663988efa51cc8c4f77119ec3c0bb0f6e51cbc462bbfd0f1a0df7)))))))
(br 118
(pk 8 26 0x750e9bdee277a3b25a4998f72d5f8148b935af7757955f5fe4a026551b86152087f1923f0a481d6c937f03cfc2b3af311b7a92f625aff2e10baabc07adf384d71acf79fd09a2a94fa2a4947cf1163132d71ff8bb9ea0f46fc47b3a78dcf09b1fc28d1344b3a03baba2c67ce236c9c2948859a63713d94d5a48de322d8f07bdf4e11b1191611348b31464b17aee074d96d02821357b16af49422df16b089a8d07fc47679d50e7d584873ee3ca22217)
(br 117
(pk 8 25 0xc781e247bfbcc4795b34d47affd4e8d856094b57f0d167b3b0b7de713ea23c79dacf1e10478434a39cfa336c55fe498f67622eaf4bbbd4d19301b25e65659f4e9e814bfaee9f037fd182bff23438ef73cd61739c49f10912d6461379a3605d1539de4381bfee782e54e79fe244a34d88944745516069341082f9cb89551b17f19d9e0fe77bcaad151b53916af66ca2412690e0b867cdc22f0840d79c90bc87059edfed60689951ea9603c17fff79f13e0b919ab02eef3ab73c0bab69cffe22789521c468b3c4bca226a5)
(br 121
(pk 7 22 0xc58d616b77885d7f5795fba57f3e4b2f1c5f46e86a772590eea5bb76ee3a7f9ec3c62fa566e9bbf4d669b7a93408d5a1dc2f1c79ba43bfd8f7d1d4602e9488228df6480fe79ec9d75d753e6ad02076da7aa722c4d273c5d3b089fe909cf146eacf1e37f90e2309e491e6b21dffcf3bc74173440d7bdd5b)
(pk 9 30 0x69ac2768ba48f3d5e6e727c871eb78a3730348b5849f239eaee6dba57f2e84e70f8ab4a7ae7d8af65dd3e269de3cf36ce3514ef3e933b46b794b7a9b19c93c6dcd777798bd5b9544d23c2648ea746d7f359dee773cbba7ec20364f3ee673c1aaf45eafe5773e62cd66ac949fc78e746bf4d949a929de574388b2327c4ef117967878cec9a9e9eb2eb868ac0a9b21f7474bc519cf2721c46f34135b76ee9e88c0592e1799543473413535928787caa34cd1188c56c3e2570bf9f06b46f851b75eb11726c9a3d64e6a896171a0f5628da9ba8f1544b1a35e7c47f488b89aa23ab13e4e8b3369c92af5ef2bb85d3114122d24973331ad1b53a6ce7efee74f6c2de9cfb1678a3749443462d271e43ad911d7ebfcfa21cbd8a63c846b1f5dd3d289f7ccff55145e644114a62af63b7a6b0f90e5473fd17abd11e945444161e1d5955ba7abf28b9cb61a3cc8f885c18b15bcdcf4935b1ee76eafe051f2920b1e8c574923c8b19469eb31696411abc7f48bbb17366ea1ce363c2e44514a757d7f8a9d)))))))),
(br 164
(br 174
(br 163
(br 106
(br 137
(pk 8 27 0xd654f64fb7bb6a70ad6adc6bbf85e717f8cae476b5a9dfb1acb4894d6257ec3c59194bdcc5dcc4a8e54f5b3e0597c2e1ad095c94a1b2da59f5956327d5a79768de5c1e92f380f2cf4a33e0bab51d77789da2bba7a349adc2bef132acf88f2a6efff2cf898fdacfbc817730d7ff2e56b939c976b6bf4597f8965d2c358bf911bdea33bb684a7a3b6c2f889556304867523733739cd061b3e437d0bdb6d1fb357538542751384d008ab6d1351d999ca9436356d4ca9adca9878f450af9429f1b19514d27307bc44d569ca7b9207afdfd0a9fb0b81313956d4a179768d32e4bffa3)
(br 127
(pk 9 35 0x31e737c9f9a9de7586baeee735994e472d5f511533d449655300cdc11c631484b7a03d375f1fbdededb41b99dfd9d8d0ebff9c48d5fd5473d41726b9ce45f3fc655a73470d8763f91360caaef03cd55a532de6aed688fcbecd2e9416291fdecb7f98e7f3402e3394aa4af15dc7e5f1ded627bcf45dac79ec8f7c2fd695ad5b6bfce50f4bc4a8b06b83182c8f78cbb517ab4aa7fe2837ffa389f5e7f967dc090b8ff05c169547721ccd53c1619f73e557baf89e72976b3cbcf8404bb43d7ba7666319ec4d09919e35b52b5184dde82cad2f7084d0d86e53fd84d79037cf895ee268186b03df1ab90de0c1ef9bf603dfaeaf5a2bb8bc4c6e4f93cbe33b7373e1aef72ea9ceb39739ede6c57883cf2df27119c72e7fab55373b18cfadb61e4ec35d470ab46d341cf865d6416233483d1b89ca5ec1e978d6062c9533382fcc7f9ff6d9f)
(pk 9 36 0x6a5ef3493ca5b42059cb2e035dd75f2a992cd92a928ab3a93b2aaee8314dfda8167ee70980dabc7ec5137dc948dfb79a487ce33525910636b25365cebb84c4d1cbf6223f2a87d250266b4ad2b65d646a171e6233f29addf27bb43d13b91ed93b314528cb24f1a42fe1f707bfc6f1b6d7470bdccf750c92587bad1f1c65efd8f6093392b9c228ac9fbe14a350a33c4b6b5d8c7f8d21b250b3dc7abe2f928a9c95d531281f2efab451b5da1e9d6123392c01bd8f93c173709a07d68a85e449e491f738dc53eeed3943d7794222f973a9ce56f83c067253164ad371bc710de733f3d8546f8f37c4a6e6433771ec7a27da682a6e692847e7b267c56efc912844aa782aad378457b6d8d239aac56cbbdce445a88da68c94c2adfff25c4457b4467afb30c789a51a57776a9cef279d46bce0f41ea93fc9bbe70bd97cdb220f13fccff2f0bce6d14f4e52b69541e22bb9d6392691ead2a6f95a5e16ca06359178175a0f0992e5c326b7265738cbbe1529bcc192f0f4ca6b6fbd8f67aa9b3e1ee8b194b45d1e8c637aa61170b5de85da593c8f6cce51344b2523e137fc5fe6559f19f3967dcabc9e9727)))
(br 178
(br 114
(pk 8 33 0xe31b84b9a0f04af9166a0d95a54a3c29b742277c20515caf30f4446b096a55a8efef152382cc5aeebfa14711aeb5cef117d19e47b7a720b45c598953e136f8d946e338938f6dbca3f6da23229b6fb2c79b6d4c6a8b12b166e2b08a32318acbe188b390cf6d92bf82e0da8eaf237bb7c9dc887af34f1f16db36cc75a1e8c5c32f82e751a46daad4eca5ac461b2b5287f6d83bf128eccf30b02ea7f412995f0f4e506ca54e7511f18ab2f95738be470a2fe8ec22337895b272048990a25bfa7c4a47f55313e8f1ca6be22764a48e2b27d531ada96fb75a35eda4d7430b5b)
(br 72
(pk 9 27 0x1fe140987d2ee4aa79917d56f25999d4b62db5a4a7639729f48c8f1bcaa6b7d4e525b9f3aa49f82e0b39947115096c4622593d5bfdf160b7d4678ec4edc95a3e5688bee888c3b54ce64782ebe193e5667f9bd2dafbc40ebfd19a32de5f228e5b6967d29817db44b971eaea1166f5317cb6fa1605cbe0db346e4b3d511cfc5f9205da90a628bd5f059ca3f1c4e6556f524885eff54c7e63f6df46f7683c38a7b2a513e4f1ac325222afa76f1195cbcc6bfe35d691abce366b6d36ccbe49f79abce5ff1d8be3e54ca9b2cb9c6db5ca233f16c2e233d530b2a05d426a7d0f223a78fde6f13fe5c54447aa059432b23d1e2a38a88a3276fec63d1ee3336b098b8c911ee34a718f45c76d66aa65bc4a4542a488fdb7ca3b8fe59475c5a4e4748ed500bde0aa4766e3091e49b84cc82a94cc265507b28b89589455fefec71232b64a8e07914b97cbc3f86424b2cded1160cb5db0ac88f6fe30ca3cb7338aaa6db4ccb21b87bda729fde6ad82a276bead5ba89669142c97157f6321b6d6a1364c5a47398b48e27168045e84cca4b4ec6e0b15bb4fc42cb86561ff51d5318a9e7e0b97fe822b554d009b635c26922a6505f9c3)
(br 84
(br 137
(pk 7 19 0x325b8976cba56307991669d7cd5e2db4732e11729f56519b98e58b0be556f7124622734bb7947a1917bb47123ceac512cbff84ba5234f9aa842e63cc8bc6735b8db60f11c02132ca5394d939b794566bf488ff2b71549769d46f4bf14ca9c672a8097cb3cd38b399c7b64b854cb51a9596f357d5c3)
(pk 9 28 0x94461a3633aa646d2d5a926a46d1579bbdc46ad21cbae2a3894d166bb55a47f114dc3246dcf125c4d6f75f11bb5537fbccc59ca08b0d2e0dbccc8900151cbeb8ef8ac72279126862ed9ca0ba55237d94db87bca34c1d8738646e756bcd6f4f4e551c261f495c44d46cd34a4d6afdb47335231e8637f6322e252b77b9b6a7863325571849b6b2863075ced1bbdfb69cabac52c8fee32a8acce36df92915955ce46004db42e19c2e3b6cbd4c721b14af9a9c63d0ce5f4bef95adf2a9c9344ec727170ce703e19b9ac435c5ccca19d289e4d21ef486725f51f7f8901ebf1bfa768dfdb11538cead05c3d5f0de1d088db637bb464aa5b1899f4934d11eda27934975c456521f35ab1abca822392acaf739b9f6f4ea62dbe0bbea1836251341af0e5c26b50ab341b728547d1e9350f79426bb50cad0dd1c8626f1256d098f36d22f723769d4177d8d82b1b2550a1813c63393d7c5f7d25e188f34ca1f399470ce8bbe4322b8b314837719a87f1e9cb0d0119c457b865c8a3c3154956fc90dcc4aa4b79106cff27c1e39d87c96513d7c244b9a2b2f))
(pk 9 29 0x4afa0cecf19fe92f611a694ea929e39652cf22390b194a8958a8b2d86f7b87c9f0faeb4ac20df67825282edcf7e289e3fbb87fda2f0fc27eb493d3af615954d7c23078ac55e66ae5ca22c79e2922469b94d91caf355897559d5bdb098a55247faeafe5bcdcab2cf3fed3157f40af8458abee8bcc71495fccc1655bacdb4e52dd1777863fcad36119812eb133e2b53b948f78beb0c72a047284903b6ca025030c22ca3d2dd2e0918cce36d658d8b0eda057c7fc37187a8da2c5f0b25c155f5fd2382de6a38971e25155630f1bcad2990d9496bb92387a1176ccc66198b06baa82d4763d771bdfe13758657146c6b25152fa49103d67da1b691e192fdced0f47d5e9d844ca4d0d464248b117b6e30fa367c8597125abc4d0b8e3db4bbb548b7861e97cba3ca22ab1a027284533817b6836cd290a97c65941708a565e111ad45476e71ab3553974541c6dffe1994e539c8c576d0a91a9c1ee76dba226846be653563d0bc8cd626aee38b9d8a2de1dfcf24fc0852226a4895dccaa985e646fad3c41eff970be2a945e175ba1))))
(br 88
(br 223
(br 127
(pk 7 18 0x1c49ebb8bc739b8ec67e2987e91c5f0cf20fd3f7cca5becf92e4e149f89d5afd9feb6b3cd64583b74d2de361e3f54cdf4793ce64f42e2f7381ea76deb9dda32478bc563f867688a522b6daa687aabe430f4e6e7f3)
(pk 9 33 0x9625af88a3f7895417142126e29bc4eb32c31b198b2a96dce1bc289a2f294a334b6ef3aa14533cbc5fe75b796ec6f46c26100a490ebaaaf81ecacfd5855baee6a38d8c2fbbd3d3d6773ac87e2945f78a8614869df9cb679222ef424e37a944b2ef1738368dade1308535651657d7f2582e942534a36134eeeb22751ccbffe1b7b46f3b49c9776adaeecc929e04cbe5b07948def11c52bf60bf0cb62f7f99a5219f86ded5dc1e753c9fb1bc9e935ab3e03d7c44b7c315aa6191bcfc19f93be0178508bbd2bc57750bb45632bad67c6f3a93dfe112788522ca1339a4acf8df5a3e0fc33e1eef90c7e4fad0d739a011584c6ff3578b63f12f0a77399de0bb69789d64f3513bfd2eb3e6f299a9d83c06e33c79448e714bacfa142dcee92fd9b63f813a653867687a21d7112f9fe0691ca75b4ba16189c862fdd93d3d429cf7c6a4aa17882e7539b7a379e50a8d94bbc5bb3f6f08897e13ad67d0a7ee187a0babc6bfe2ff68de0f49edfb78bf1b13b36b))
(br 241
(br 102
(pk 7 21 0x9e3f17b9c31b9eec6e7d62acd2deb214dce550992b7c970c6a2f94dbad90c9eeb0f90d94db5da050106c56371fb3167fe5ec29b1fda1fd4c1f90b0c4e7bd7c3e432aab3e72cf72d2de8b2a67f)
(br 137
(pk 7 24 0x1a2be50a327c8f1ab651b6f4aa5ffc4b79768c88aa47063f78f119ec4c224e17e84868cf3242337157f5a984f89d1ff8a9b91cfdbb42e3588f3994a105dff2e2b18db9aed4ba85bd788a6d50da855b8fe4b713b63711a9155b7063b59b6c4cf92db5336dec23ce949e91aee1378bfcca9717d55ce27fa73d9f)
(br 127
(pk 7 25 0x1069deec566625db129fbccd4715dca9e3deef11de9e26817d113d952e02ed15f17dde1342bc45ddbf9c53338607b9c17759064bbce1b7c9e26a323b938eb358fdce0b86f53351a4a3ead9f0fe0fe1b6d29338be9485f2389dec3f9e66d9a6a65df91ccc06272a645dfb)
(pk 9 34 0x566a3287deedf37dfb6db6f0ca6b7611c5dafb8b14d530bc548c255f17c464b770acd0477bde4779ab18ac7e5522c7833e9eef845de691ef5fa10bc6ded059226ca54f57773bc46d27c26bf9d6ff5789cd64b05c9e27b477d4276a351cfd869f76613b99afefa843e2b7f8dcd5e60b836b32a0a92aff0b9d8b3dcdf46f91c46e6af13adfeaf098a9adc20bb9c2adf1f14d561783df735409b78bb9c5f66a114decdf11b58a90aaa373d9a84d5e920b89ae73bd42c7ba942db9759f1d3369fb53ed85ee470470998f716811cf76b78fd196f515a89df120b5ecb2daa011dabd973dd8944dc4b2d514a759f70b2c6714cdad57bfe450bea33aed2ddb41bcf6d05f3b8da22e3d0bf768b36cfeed668e73e4feec531b4dc3534bb47f7bc96f9be47f5328e3f2abe51b5b68a61ffcb358b119b65f6a961aa517b28dbb70769ea05776a91edb4671fca8b0659f62d965bcfdec36ef8531fe7b712f2397db9163f87a4b668fd5331656088ced43f376ab6d0a8f7bb74d4e2997163daa69db1fc566db9a1b5bd4bf69b6cddf0aded9c3))))
(br 205
(br 127
(pk 7 26 0xd60bb7a0d96de2430f215ea3f90cef4a59f6a27b0b5e89ad12cff09e5e62152822a517a1ebbd7cb3e0ba1445de2d13d4ef733289ca98461e0bef29de4afd98f21b59cc4d139491a784673b8677af9d6e721d9f54cca54c47ad85de64f9dc4a4613b5daf9ac30dd0ea654ecf8aaf67979ed8fd81e699aa157786731fb131bc8767c4e6504c79469f5a2abfc2b2a97e199567c172f)
(br 117
(pk 9 23 0x3f351502425299d239a68d351a0cdcdea4906d7e5125998c0362c4b66ae23541b8b0fe7d6328327adc671cc8ad56dbb6199a43f092acbe46d6352f8d29aef239ea1e9711239fb2d0a62d54465c7de2c8647b6f0a6b788aa986e66466a3583db5b9b436cdd29cffeca3bc94c5b1e55855cfe23bd7cb884ce6ff70a14f146ad248aabf84dce1afd5e2bf85c1eff4a7ec1d9228c66ca73d6bb188ecf8132b47bb0478f6af6412a14472566892d4fdb34697f9955ab759f51e9d0605ccaa6d55b032b7f53ea8d7f65a0c71490fe1503db328fcac14d436f333ea8a355b3563b98b6f4b7550951c911fbdcec29add5a4f33b5451fdef6983d2d98b2b16d991dc4515aedceccd0265ec2a19c451bafee7c64bf6f158d61e0b8e2a386ea12abe55fc6d22c692fbeb244f651fcdb832dbc8e41b50d67705c7a01ade4f93d0a333f24266cb6d41b9d995fe37bb2f)
(pk 8 26 0x2f55ad13d519ac8f5b659debfb7a38b1e2db9b9c85593642675bc45f1537a1e23c96b2795683fd6bd96c32263307f89d6444a4e0a91e56b84be8d6dfb1f5d65942d97d6edb1965914ee111f5fcb7369de4fbfceb73846b4172b71e65a12dc478d6444e69a05b6953f60bb9cca9e1bc078f866b2ccf855d6a305c96494f5f17e844697dc461f32d9f18b948af6c3d1b86766a3b5fce551cef788ddfe6cdd84d24173ac5f4a2d250d6a0ce6db49eb3e652f)))
(br 214
(pk 8 28 0x1129caaefea27e85ce37358d27abac1e91786255b2eecf02ebb078af88132e6d9a2b5651d68c869e04a2c0b9e49e432bc2097c48e84549ef6df111d18a186eb46c47ce2aaf05fcc43247f34b99445cf24a7b23fa331d6ca4d1949c02e5fabe123d47874270a2cab5d9543e49f71b1a0215e7ceb138cd3dbefa26afffe63de6372588decd43e971aca964e75b1ac96440bc040bd0b7cfaf265b3e2ace751e19186ddf1a85a4ecaa23b3e51d9889e4eaa11f618887d67c4ea3bcc8742644f378cc13861f2a2ec4fb695b44d1522ca3a7b843e27b512c0acf8de728fed57b054957f36f695149db7e49e753ad)
(br 155
(pk 6 15 0xa986d116de3177127f661feb19b6a1849be91d1ae30c45b69e4fd9b74226acf8ac0f8dfd4db1596f6f5b3174065cb7b6c22cc12c3bae550f2dd6d532eba5cabd315b5)
(pk 9 24 0x14e59ff21d4cf32af23b2dda6d9f8550f356e3cd42e73f697369ca22cd22e0c2afa06cfdecb542a6d0db9639bc92dad4eeb7091b65ddbc1b4b9b4969fc90fc116a68319e1add6f0b48315bceb1836bce19e6db4ba786d4ed67c1688b281b66aa63f176ccd356f41fd501167de00254cce54d162851e1254c13aa335da0c36ac8fc2d3ea5e35b7df6dd7c3f8be46ac626b8542978359f3946722ccda9825aab67b03622ff12fd5eeb3e2a971ac974ec7e8559f2c8fe7d5971862f8f8ad5aaf09e1b07fd0adf56cbb8336fcc1161bd89e76b34a97d06bfbc8e80906caaf7d68a816a9647f2f2ec3f0cef7b69992d3f9516850df29a2c196c3fc09068b6adbcc855ad35c325508f6c5cbc153f8bdde07d6aee56a35f0bc12bbb9c8d5a00423e1b94ad273ac271b28c95d342bad5d8abf6664323f450acb8122cf5f176befdaef6e7593eff4294f3d1ead1e2684f9fe5da290cb73f508bd772ed428eb5ea433bd5ae707b286b867ec717f89c2acdce4675a5ccaad4f3e8d20f0c9e5ec5b4f9a2f084eca1fcbc15bbb9d3e04456e968239c5a773a9cdec9ca7eeec713b620eed6f56db8bdecc30f8ac706f656c3f88e7b9b52e405985bf4e1a239954c675936ecfb5))))))
(br 79
(br 232
(br 143
(pk 1 0 0x15)
(br 120
(pk 4 10 0x2b43606ca9aa183d4243759897fb6d)
(br 112
(pk 8 25 0x150bd8b9cc877eaceb0fbfc4086d183c59e4797f3f42d17037765928502478de72fa647738ed3be1dfab329614f8e6b24f7fc877f234a12dd87dfe35d0ea82c691c9c35879612d2179aeee15e7c2f817d0f54a92349de592e2fabb51ce6186ba1bf85bd868518967a323fff0877a57f91e7597146c779789cd8c17d0b9f23c4eff2589d8fafe7373bebc9760f2cef924e7fa5c4961f71a36f71139b7c53cf5949ed09c90ca9b26b129385f771651f39192c3edf7b93b5fd24fab364eb39a0458d42e31135836755dedc6b1acab9de6146b036ffa3967dfc9dbeabd738b22251ec26b4280093b59ea19e9ce50ea878b30101eb377164a3879396150c339d77237521c9129ad28a32b797524d4bcbf9d4e6355b03f9c543e224692ed81ad)
(pk 8 31 0x35a32b5a5c4f56fa14699923d537d57f1a5e6ed226fc33bc3e4b2b6481b3f3510b0d1b6fa8e5b1bc69059ea4798b154a2dc02429b6ef1a47693eef8051b07a85e60dab189dd61cddeac60d9ecf28dafea1666da18fc6f73a9c130cc6c69738deed2ca5237be4021e43f31a938935ae47296ca055d63f408bd1633d84d3d8692431764d683de68d8979cad4637b7c96790f89dd4e32161fd2849f3bdbe2f4ab0589a793db857ff702a2f13ab529ab1c48f4939a85dadf65ff))))
(br 223
(pk 8 32 0x1be2b4dea50c9bdf2b2bf9ccb8a487fc61f24879b6e41e978979c72b6be388b7daf116c1f67cd45940256d4c3d2764b3b4c90aca131382ed657ede71666bb96da8b7e225731a978eb9242d9f220f41e91f33e888beb66a0f7985c2714cea92664ae30f5da5b1be84225f0d7328e2947e4f9f561c7c51d709a482291f7b7662cdebab9f2ee8e0f08abb0300fe8beb88db1afe62e30a215d6ad712f14935efacf8034a6a22a3bce846b5d971d53ccdbdf56a495a95767559f29876a52c88ad504a47316df2e2fae3158d6d56e277e632b3e855d2decb1583d477884d24ea62ce6b616cdafaed2e97c3)
(br 214
(pk 7 23 0xbb2eca9a60aa4a7e85770dd643e70561aac252a6992dceca32934154ad15da0f2ca7aa244a4784f202e75868c47a4995eca10ebe279399d68efe03d6c9c50c33afcc7593e26956bf9e4d6752313aef7c058d29acaadff84e86e4e76ffd1a92c3e46af3ffed9f1e4d40d9ed564b57929d43ac325321f1ef7cf3fa252ad945b37855c9aa627fc2a5ded49ad)
(pk 9 27 0x44064f88fc44742730887bfc732703cbcad726abfce4d466cf88c554302114796f36caab4f6664f98b39c32cfab50c4c228671046b4eb39bfc1e8627e73850c6aafd089a778e213f70bed6170bc1743fa59f7d3eea86711ad7b8bc1708d6d892ec93bac665284b3e44d5ee0f4b1b6546b86ff73bdd5a4b921aabe54d5a11f10ad56d957d0ff4f97e152469569defa21594e6bf97cd5f4d65e131c48f726c8be3ea117ceb23c555a926506b96909b9c42950b86d5b8605c8c7f471ec46549a35333997647adc266ca1619c2713c51b1e5b13422d088559ad222e91ba17d270880cbaa3a84bb2a7b7f89a8d93b13fba53845fad1793ee763c854649758447c6f0986b115b4ee1f27e844a5f50ab5259427e9dcc27f311ab4d91bd437f1943c4b56f88cc2ab62dafbcc2e179afdc0bfd02c2ec8b1b7b425e131f83ce62f8be4848eebd17738eb4635ade73739299beaf78ce090f5b6ad9ecca49f1285711d63ad7eec6b1ac9135a6f6145f11c2ab41eab11995eee10784d8b39d9efec3d1))))
(br 70
(br 223
(pk 8 25 0x489390f4162717f6b14c16228513bcf7c1759f1c45fff50976eae15f35111915b6d0a39d105cad4f73acfa010f02fc45fed0de262f578e4d5471b84d67c968511971645f22b627d1c1ed55f768d27500cde7f8f4e7479ca971cf089c7e804ff62c2656f898b9cad5b3e7685c72394bf5afd8be37a154723de22cb99defab9c568193b3f647a5d3c3f0b05ce5acf31b824172e9ff67d02479d4a7f4df0fddb5a17adc9)
(pk 8 23 0x15a32ed1a5e62a2686f384a95b420f7465cf1e708bdfcf1779ab67c031aa8cef19b3ff4f14b9cc9f7d3f967dda1eabc548d424e0ad6bebc604ad751edf5a296412b773889f5cdaa1ea795a56b58459a491a87dca1479f42f770fafe5de1558da2285af9c16388d696ff78854be0d87eb45bc79421bc46b54495145f16956d08e57ec223d7f8fd939cad8beac63e0fab5b24ee72bc4531399fba327739117d71a6483d03d7c1fad2b56cc5afe37bfdcc63c7cd146172b48c0d83d462dfb677ea9bd8123ce57d24e65fc2e5e10ad6a3af88f56b99b24b2b4de0b9fb789ef253c5686cb767c720e2729f5a1bdcc4f40aef470bdab03dea72b55ee1fb72a309ecf9020f79ade2996c064ec5e2739b444f727287a48ec5e3b23c17fbf2391ed3c2cfdb3e56967cc8f11df))
(br 173
(pk 4 6 0x25cb6b3e07fd2762265)
(br 61
(br 214
(pk 9 26 0x1193cad6656ef95a55bacadac60f1d6ca80925c8f6ada12e1d9f1cbff9f12d1a01b7b45e2ad1aa9f5fd5ac5db6ae8696681316f238de0f3291eac742709ff2eaf7b91938adff06ca558cef24b33921d9f21baad8863dcba02668c8f3bc1e5d3932aa6379c29ff50122f863fe5d5fb60d83c3e5bd68cdc96d531ca90cb0e0ca1271cab6026e3aa9c1efecb6171ec693291062da767c3d279ded17091e720b9d623ea603d67ffca4ead12b69ccdfe8d1b3eb75daa72e752ca35687deee760f25c9c2756f3e433ac8be84eca0ba021cd188eb6b18cdcfb95790d3c09b46194e44171d6caad404c593ce4d1bb3a83df52b51f6cf98b276cd0f4eb7f9de6fb2bdcdf86af36e48061eacfb982af6cb2cd05a1eaa7bf0604e18f7ee654091e8d87d5e62cea3783c4f427b93dab9f05c09c33291f3)
(pk 8 21 0x73312759a87da223316735bde29e4b2b4d5acf166d53549ffe11bf61679bfce64785c3728ffe05c3cbadb4167b78b35061bb9a52149488eb12b927acfb2ab615e65c576e7c0bd9f3e93885fafd8942cfad40362c18fe89f8459ffbbd25a7ed1e256519f89f86522bfbfceb359c5ade37ab6485646f12b495fb05888bc17f71aa14d340b445e66b3ef37f91e7587c17257b994e637d0896285a9c9cc9e3f0d71d8c0d2a8ecd7ca3448cd223f13905e695da53998b19818adcfab6482fa12766762b7bcc5b9f51d6f0199ff8eb50ab4ab0d75bd0aff0185e95ac115dd524bfd5a85124880d2bd84ed982cf672cd73e835688d47bb119786bae26da7b6a91e39c282eff5b10a7581bffec3))
(br 127
(pk 8 34 0xf540a7777b690d74f4693ad0a0db1e72274a72aee8d8fda1518fd91b5b6d3846923f545fd17895bee131fe77add5ea56da8114d5a9e0943d3d06a3f38274a14d3dfee739fc4268da8ec59a28517dde479cad5731a97c4a9eca17c5eef51ce62982c8de254ffd8f0b95ad1312d57382fe63d87ae31d907b8b95a7bd56db67cf108a06b3e1fb0f5f17e0c29b500e14db4bc563c6140bb514f44f7b94add518ba3c3)
(pk 9 31 0x5696db6d565839a3ac2d15f3573a52b53cef1fbcc46e75ddbd5693ca89e066c8e51e2575817a7b91f9abcceb0b846e13648f5f3affc0b8af88fd85825330bb923789b2e609eef1599bfc8d0a54531bd1b2cbc47c2742ab5e60f0f9cdaa7593f1e13355e6ff0f41e2f5224c49ec731fb3e2c2e49e253927bf6391305d5a6c85f56951f1edfe0b858fdac1528e7ab584eeb754c582e4b3f677af82c9427ee7323cf53ad2a0d8f5224fd8e7e2ad3311e2472fddb588f850be9589738ad471d8cbfa2155dea8e67ab9d4746795a05d29cd6c4f12e77298e15f59f428aa8ee76e7c6d312758ac3bc2e9ee734d33ff006d62d9ced7c179dc6afc5061ae6af3ebba8e5e335c42505d7d1d7356bfa8e2f45a4c583baeead73b1e2ab09abdc9f12b323f7a788e7fd5ae71310b5a833ad67cfdaeef12f9fee66ad1cd1e705c4bee7137f462339b7948f0d77f62b259ac1ecd4193b3f861cc371964eb152d8bc4e5f21c08952c8f65)))))))))
(br 166
(br 120
(pk 9 26 0x177f30dbe757bd012de3e0fb29c83611c303b2e5c9c559a93396f87ce66505a7d67eceb6e8fdbbc2cff14d9a729e4e4548dc60b2dfefad0fc3f6b6e7b25ba5a5d6c6629fd798cc7d9719b79a6adc860e3f2939cd4444e7ec0e3f150cb33cdd83f67c48a65db152686537edd1c38a152df0d565d71adc29b52935b5c49a81b3569b7e5d99ad07cfa82ddd43150cc36e4bf29b28fad45e862235c52581b4bb9155b3709c2da1a5cb9965e80b7c3e65193fc1d776f405b6a9c3e0b54c6349a8e3ffa06c327ef94b9d21416f7ab45ebb0f43efac3fb707df4babb0f59aa9be45e07722ec532edbc472e65178b7911f1188db8ea973a33322ebd6fd11bed4cdb02e5cba397e41da9765d0f5f20db54ad229732cfd5303add0cb665192a07a46d5016f8c8ffcfa6498365f9f9adcecd155cbe45d525f838ce5c5e099ad6c54166f07c0f9d66b33ec14311658cbb7cb8cd946654a4b7da6f87c3e53adf67f46b2249978ab05ce402e4fb0c2ff307ca8186d9baa62f576326acabf406a38132f865df385e1636d2f80afc6a7edf83)
(br 114
(br 127
(pk 9 24 0xe20ee6f9b96e268380abc06663223a383bbea4f17c904ebd17e34388585f3b20cf2bf84475a56c691a64b656b37b87e9317a467ec6cdbd356b09c1e693fb0b7904e1e4f63d1aa3ab5561e4c927bec78e2372fcf28c792f79927dc278d3781de18319aa32f99a011a9484dac0eeea5be8bdc5f8d1d938c3b1a55c932ef5a8d01b9037a7b58e28d2f9cbbc37a4b7a7081eef5f1c24e7787ba2269ca501e4e0cf12c682c4abe46b96ec94a3c4a46aac6b5a0d8ad920b811aa3647bde92ea07c1036936f45d7535850dd7e3ff32155a5e8354ec964c7f16332391e42aace10f5e4ba2ad3ce142bbca3d6897b4db7cc92075e7470c93509cac6a5ac8ca3c68e873bac76f5a7086c725e3a9e5ca018c8d20f5f8dd4779d781e3526b8426af5a20a2b5b4e48f74d6d26b13a5106930b6d21ff197feb9b63ddd)
(br 175
(pk 8 25 0x191d263f2509afe754289d1add2371241d1156dbdc8562904ab84ea276e8dadb7b95a72c54abf91b32093b1e8e5ac83962df4454bce24cd2c23923add6280ed6412a270783df741af8b7bb24e9c7e0b19dfc3a96538398aa70f24fdc32aef30e918c80f9665a7eda0cdb39412305be55a1317d1e99e5e410dccdfc3119d52607d63365ba478e89c132a8d0dc883fb894b0f454aed6e73915a8c2f41738785f1a36a36577d591b35e582706234992fe55b)
(pk 8 28 0x1ce1fb856e48e0b2e266c6c6937b7f860f2913a3477f979869a5746c6e0f46f2393b24a58a9283a9269bf2ad6b76bcd58c5e4464bb6e895968647fc894e82d34e33aedaa1eb9f35d63044cb2c8c96035b95c170433ad2f07816bb07007f2571d52f3725dbabdc3f295b83db6751b9f88f8db6b6d5353a368d3582c3f07334b2161b9cf92a934771483cd6e41b41cbdda1dcb5b016f91ba31b54e57336d8a425a95f03ad9b652446f0ec98bf0111f6997ce4373e809d474b6db539fbcc67fb08c760bfb111f9d5e65b437bdf8dd2b80c7efec16beed5fbcd268667be12995fd3b9748cd6bf5da4cab3a87afede6e77bb7ebcf64bb3756adc6f35aa65236bcc1601c0444e2c65ce3f76bdc757edf83)))
(br 72
(br 117
(pk 9 25 0x965bb5179f53703ca87f821a99720be5c6ecec2f1bfd19f6d68ae4b9faa6bf768cb9f0ab05fcb32b4f72ba3493238e3bd37a0b3a56fd3ec7723c2f3e59b911b148f1d036e609f5de0ff1533d3b91efa722990496fa159eab4c8eaee7c572f05a48eb5ff0fce7daf98d43a3572961ba77fa428992eea35f3151c8e7fd00a145528ab2f1acbb82bfc54f0ddf5f2db0593c760c72391d51cfb0eba789fcec73f2750bcd518cf2ccb334b3e56c4fc50bd6506946161c98923c1ee7c060b76ff8ec927a4f76928cb15241e7ffd017fe54ca27b9f732e12fd8332ce5cf8cafe2a778ecbeb9ab118dc9803b5712a982c0674f2c327fad00c1e924a54fefb4e4ad837d7998b1a48f49aa97f2ecbc88961a64b36f4b73cad42f0f73b28e1b0bcc87596e42a6ef914ce5aa4caa111795597d31a9d06c66decd798e4e470fe3cacb2eea6e36acd190711845a86e0ecd79c1034edb57d59ab75bde63f038bd5c6b6f502a389f0fe01462f59649550bfa635a55b2de3ab7316348580dda49aecef05957064903df9da57129b85ffd81cff389ee8c2fad54c6b4ef042f2f46b5500d9fd5f)
(br 135
(pk 8 25 0x3ffa36bf9d41e7d737bc4aff7c9e55abf9ceedda07bfc69d69d6fcbfc52a98aca1ff98cb1a62ad8de920ff5a03769e58a3a721f2a24caff442fdad76b35537c87e6d0f3f48b8672f27772c54f496cb468a96d7f460e91b6e5f92b523cfe927f51d1a1eaa6cd5f81ce56df280e6d328bf3223fffa038da5e11f764665cb0e7fcd65fcdacc0ec6d7ca368d14cd33903aa6cd5dfd43913fea299de493a9b3ceefe6516ffcbb8d11e4f9d7ea3627b9d911de5ff18fd9abb2ef2edcdc3714c6ce4ae542ec1dcbe5329986da9bea4c553f0306dfab77fa7765f6bcd7c1a6779fc0ea9afbe91e16af)
(br 105
(pk 7 24 0xdc443a74d7c1a5bb972e5bd3ee24d47e37a02cc74dcdb55d192edd6509e277fb34bb91255acc74e6d63d91d138fd24ab2e378186e0e0f79997da05a92d8375f019c60356cb9d4d66da90de346aae6e898ae9e2f82cb68cdd237980cae65332225cfe47ee5e5b86636c2d0b539736eed77b7b35aa3557199787a8eef376a024b5e391f)
(br 99
(pk 9 37 0x1b62bb74d49eccab3aabd06528eb83c8f138fc8c59ffe7307f47dd3bda2389637d435d2651ecf16911b653c163ded788f3ab59261e24dd4e64e8d3ffdc0f2b999de1362c666f0bfa3997fc5a5cab4de91e463f7a8574f851d353f27e9ab3ffde24fd5fc7e46275506f07afebf754091e74651cccbfead63c65a398b3de1ebf8de7f89e147d27925fcecb87e33ff179f555474683c6f1d316f7bfb4052452961f579d42c5581ecbee9c896a50676a323d7f3bcd5ab4ff6eaa8ea14eab64be28ae937b8e83d5e82cad7a8e724ad5b23d8a7787c669e2171e4f0d71a500a4bb49662d948837721eadc7e0a66db35ba4c373ca5fd2cdba9916a35878de33cd0e96e44ab6ea906b8386e66ca291bcd672550f5d30bc1d9666b35b198a56decb35010f472645eae5b87549996c7edb03768b622e24660c66032d91ffe35bf0cc676cef28f24a9b98de35297691db8de995515b6e37fd473468de5e3a726577f603323bb46f190f19967d1cdd2c367b5569cc5e3357492afffd5f)
(pk 8 25 0x1249dd7c8c9df51b12d1b54f2258d74ee13dd707bfdc8be5e8d71e0bf741e857f9b2378997f1aaf91088de9ddba46fa8363c26d6113a2fe29f47c116a2fbea92301a0c3fee1cdbae406fec6f4056f1d76a0ceaff63c26cb0f88fdd3c3280f98fbba4f232d80cd55fbf12d242ad6d2e8c49972448178f202cb22214be3f88b34f11c18d4c81b41a04571bd1b95f8447c37191308b3b0de33b391f651987fb46c87c263789ecc1b1d04c7e0f0fa3664378d0bcd649d3270cea89eca1ae4aa8bfee4ee2f39971f54fa992e93bbf6b40ccbfd3505afcadf762a4de6756e9cc3daf)))))
(br 102
(br 85
(pk 8 27 0x4a92ce5c8c373effb14721dfa6d7ca0cdf51cc926ec3a667e4b664b13be59a833eb5d9564ab7bb44483f320e12abefeeb84bf4bc4b33d119ba8ebfaa781f042ac765c2c2aefeebcc030b493dc91afcbf19664ec827e296b19f389cd937fdc4675da0fe657641792a976065d9f976bf31866a7f45717c1af97f019b28d07a3655358bcf96625277390a27722f8e324bbbf15e0c5fdd63c26b62f8ef92af2a249cb75becc3ef3154165)
(br 41
(br 195
(pk 6 19 0x5752798286551786f767fc1a9dda4b21e58a8d595bee99f6bcaf74c851d156ae2577179e596dd7b901a392dbefacde66f94733fa824b3f)
(br 217
(pk 8 28 0x528c16d5e607668d5edba6270e9539c163e2f01bb5ee8313fe8beae35dd03abe944aca036eb45e62a1d821f2b83ff4fa1b6ab9096ed533e76c26c7b7472062a7287cae7cc13702dab6aafbcdfe2f0187d9a2f9fbb40e276e8dd061bfd712813eedff6119bbeb2de6f70fef86e7d2f0a8fdbe172e1b8fcfaaee1d2ab8c557e09945e8311cbbead996dfaf20bdc443e3a0db7d5e03bf07e05ed9b74eac6cd19dc625ad8bfe47305017d3eb2b89444547ed4f9d53e5b6535f8576d66428372fbdff2659d12d5d9a659fa312b90ec10752d96036da0db34572f8d896163aefbcddabf03fec3)
(pk 8 26 0x2e8fc0ba75d96c6aa45b4b36d27bcd1b2f8a945dd6d50b65f5217b9da09d34b06c0776cd15d74f943a76a8f98253b53f32f7c223eaf148fcaafed4e0dfd7985ebb05be60c57c10fdfdb9762afd059ca5d2bb54815b0e537bf0754c4076d2dadd1dd2e5239bb2edab8c521671a027f202aa1add87f9729209b9efc53f3fb0449bba75317d4b9436ab6d038fdd353bfb345ab14a9b6d038bea45f39d9fc4d62dd96eb6f954e8c4a071ae59715520bfc1e69a809016a55e62ed7db6978e6031fc97dcca0bcdc96550196c3f1b9a94b8905a546dee650dc3c9e279597198ffc82f5f01fcc063f152dee95edf16cbd0183968a5f43e83ed)))
(br 173
(pk 7 24 0x2de4983fd9ad1a6f4c864eb1e191b9b437df54cca970cee9263b9fdadeabf427df998dabb32a8ea754caa4b7747c7d719b888c9accaa38fe027daf16f975b9197d01cb0be4776a4233771b356e071560ad8cd04a89edf54c0e22977d5472a9196d6f83)
(br 52
(pk 9 29 0xdfeb6d1fb2c967d5a67bddc4975533e9d7183f54d9aefe41bafa92be0de606caa163505bfdf4a65cfa5f2b91aeff475a80d8af92d846be967df30be97ee5512cb86b0cbc3a4e27d786b0f2c436af30bb717c5f96ee85233afcdd9666a9ef9e6ca27a045325d481eeb57994ae547d4f0defcd4caa38a8f8cafa7d1d5f29578960cfb473777cfaaa353320fec312ca4f966bb9703f7e5d36f896da4b0c7c62a75948a69aeae644613ebe4ba79dea3fd2ffba1d4bad9f594652a1e7e89abd96294ba586b7fb14e6031d5f7cb1eaf658af389ecb0992fb82c81099acaa318ea0afc063301a085b2dc4a3b82685fa83861280d9675a7b9dee3e43194bb2ccc8c3e4b62efb4d3ebfde6657388cf3a9eb2c4f4a2a37a9f13ff47e733589f4ecfbee7bbeb646b03129d37f2d7cfa66e72355007f49c1634528d609ad1a25556e80c4e837d364e61363d6c3f16f2d8f5d8542c57fa42a513c4f8abf8adab3f74ca0fda87cb877879968319352bbe83c01b4d2c9ee78508fe4166a576f4b60312c1b9c1e4f5fbcefe0ea512a06149e2ad5133eef8461b8209e88d312f7a9736474eb0188fdcdec1a057edfc5876f)
(pk 9 26 0xbecd0c82d45f338cefc838add01b6abcdc9d58a4f3a33712a3be4a9b72e2708b58d7dc97df32d7ea4f7af1ac1826428fd5c744e35ee8ce968cd54577f8bcef865bcab77f4fad13a955baf315659efbe3e1fb1504e9b5214da34c69b9ff6eb4483e62aca1f2dd11b3da686970459e29e6e454297db3c3a6e834d72ba9cd95f138865fa7179c6bad51565a13b09e60f0df14675389e75c3f95d4e814eb89d8a1322e14dd6659f609fe95ba97152687cbfba39bade40505c67587da997ef7657fa36b35d36f8dc96a38d4fde6292f57a0c0682cb6aa75d2d11d9be7e651b399180d0c758ab087f046a3e135f58d78c835e7bb941bbf0fae2b2cfd0625bcad86a72a52e866fb2d9a4b9d70b105a8c8fde74e6d8cbeafcbfaf4b5068603259ee5e02ddea4319befa2f41bcd630897c74f287d351c319d62688ba0fea1ccfdf9a9b845ca8d445cfdab776e489)))))
(br 84
(br 122
(pk 8 24 0x15034a0eebec7a0cb0b909b2c57921c9a53d389765b7d551d6962a6965c833c5c32492c6b04e5f4b190db49d08294eb2a3bfe2599e28e4549cbf3ebb33a949cd04aacb4325b1506ffdf1544a73f4bfdf2fcde39cb12b324bfbe716fe4c7ff9d45f5249b98e4a9f4e9f436996584c7576df66be5fe9252c783e0803f91d7f680a4a34d4b62f5052cdfc50eb38a7a52920f2ac758a3f2a8acb9ce922abac3a9672836fc34f86694267376b2c5ea9836c5293165ce5e692df259129123c5bad2d1d91c52647a48bd397f9b6aa3a49a7c7c27c7d96c5114ba192c254fc136ce49336894e7ea5eeb9f4364b95cbcdbf9153a67ec776a3afc5e8bcbb3a213fb64a2a9695dc6cc2f35f34f)
(br 112
(pk 9 27 0x222fecd3e6c89ca45ff2e3658b8a9cd2794693d01460d946a608b62a776db138afca0266933705598ce2a797f2522f3c86e3f80e09b6aa3786f9a2ac6a186772d138de5daa839015701c4b5293668bd96b6e5e60a6ec4fa5a010dacd183d01139449ac1e55e6db3f15383da40526318008fec54336cbb52a71fbcfe493fd8cf8932628cb53b6ed18d26f3432a99ef896a95db8d1a7307bcc0edb1fa1df96e8db6d7f39e9dd30aa766b13b3a155ca591a4e5d87bcc13a5154bd04884a3ca36dd8aae4708c6c8db5867de8fc4ecc1d82de87fdb29138bd46b6436489cab87e432ff0597242f59869494b5b3cc6d196dadca4f227468edfb50bc37ad8bd2aa021cb6cbc555b4aa7798caddda3a716bf832fc1e7131dc370324f981c5ea0273253fbbb0c97a34ed2b87a791f8bdde50ca90bc1eb35b2de5a5ba3b719554e1e81df579aa67165b5bc93db830dc7e49931b2ab15cc904bd0cbc89d1ddafd)
(pk 9 27 0xb7cba7b9cd49749bfdfd9fe4982f9331a7a360cf5fbed14f92676493af482f2794f7391ade83019277e73179481c3d352086eefe9be2b99bfd3e3b231b2de679067fbcff550bb9f80c0ef318baf0f4e7f4a5962f259a93be497c50634f3aca84f1a253a03d3b762717911f4bbff51d96662f4f25976d6f913ca8e2224a038f52aa3b7a8c339f29f3a5d8a9d91293e5d9713e85fb4a7d18ec833c6b923b2e7d0cfc92efa7cd4c755677fbcaa11dfeb31f98f6aed03b2c8ee5e4ac50d5714b1a867faa3b4c666a2f551565515d3e4b32fde1a9fb346161974f9b21d934d96b71a40e5554d180c8f1713a83f2eb1b60e339365b3464bb20ae9ff7a099fc89f968ae19e409d2ab91f4c62372e3a2b8c9bbea69a4be295524327f66eeb3ef6b324c4fcb799a9796f035e91b3de6e07255bc4f6ac55ddf8e76a5d97c1c308806c9f4b8fe72af44cd63e59a51ae5c325a0c6f1d2a94be89cefff5b)))
(br 112
(pk 8 24 0x350c87124916a0f714c5558225ea52838b9ff0e25dc8c69e5ba86b0b351ce62534a04f2369b21e83ce8e79c723565a368d01ac3247422a4a9266f5d766071b5e64fb75fe112f2ad770785e544b8d1bc7554a3df85472956c863593ee54cd57e62c732235865b199524c0d1a391fc2c3f7f91e55bde5ba782404832576dd2a99efbb443499782d0105f0dbac50d75fcdb220338b05bb5296c6f73bdc757f062a8eb3883d771bce4931a1a9c493e25515d353adceb76a0ca39934cff0d7550bd4a517e6a96022fd4e2f930bc1eaa46fb2199d71565a53b303e1aacbf07f26cf7c54cd64d3ae6e73bfd0093d2d56d0a4a683191e925be730ddd30f7386bb76406479995b4078f635eeed1a7744683ccbcfd)
(pk 8 32 0x12c832f331267e73fffd078e5a70c6f12ccd4721dfa02379487c33a48fd02a3a772ec043aeed98c6ff0ccfc98ea05474971a3dce9473aaccc3d5f81d471c4ea739d986178678eb5e86769aeff487e69e0e5989fcedce55b6e18de83290fbcfe43ac333f35dd9eabb9d799110ce6d5ce1f76abd050679fd3d5771346355129fda0998f2b5618de1fc53c87634666d9d679198de4c0e5d994689332bb2332946b92afd1cc8ef8ff1add4f579c321b4cf2bba34e6c5110ffbc4341396abb8deff0f90c8bde75404a55e544a1992dd6b3d2d06e186d72392f46f21fd12dd502269e42c4a7f7be19d983fcd34f2ab8d1a9526632cf135fb18a4dce719f4f5474991e7333aee7abccada27c4fd1d7e4042c5e9cfe6333fdf3cfd00ccd8acd79888f43a57744b5b)))))))
(br 175
(br 159
(br 127
(pk 8 24 0x1c7a67309a49765c6db3e6dec51fde6830380e32f9e7c62de44a80ee89548e38656356074ecbb2d81de7049301e190cfdab5044e653724d3c8d809264f417224def1e56c907f82f239776ee20cfabcc6737bba5c947a5db891f28556ef4176eb8558c4a370f0712c19e47b9313b80948a4c834f995b9f13b5b5f0ce0dc670de083add265ba0cc80e5f32801127ff1d8649dbcdc6458ce07ad0924cacb7bcd1a330157)
(br 137
(pk 8 23 0xdb1ee0e35cb42ad68838fde3c3fc99bd8ed768c2ba5b588c6e56159c696931b506c7f1220c97431b7e4ad763f858d3476ad059501db6578112db67b19c122a937ca0ce2c46f94d70dc826a1320fdc1b5a76048fe5babab19cac5c563d1af2c11394b0ad5d547f83c7f5f2ab74f27378994ef39d906bee4f92a43970698303ab855f2b2cc8ae2a313feddb716ffaadc88be4b1bed90211c3b7ad922ecddec82e88e629971adcf912936d99758cf9f94b78477bd27b2166dbdc1)
(br 117
(pk 8 31 0x3d9d30adf2c1927ce4cced023fa5a1bb163d990ac453c1e192a4ec83b78f64e3f21e85307345c85d9bfca043d71b45194473956e2b79a0cf39309aac2ec92d064c8d3aeb78fe073eaeee0dc25769250c98ae5c9f920741acfbdd7f3293dfe754109bc4d662e934b56adc5f5b182e5dc5f928c7ab4ceb0260479aedecb2cbe35b650a4b93cf89f7f994049a47a7fa3cfaef649320b89d9a3b683b749d08644b1941ed959427f8396f18c1e3fbdaec572f8a7c8acf6471830b3e44bff65beed06641620cc96f25eccb4636fa674eec16690913c6419b4716cb0701d0603e5995c60b5587283b166d95aa87ed6e2a6e1f56f66493bf30dd8a339ab88e7cb5925c954ad97688c527df207133ee9be57bb94d6944083b8b06fc7261b9f224e2cd6447e323ce472e9903df2934b57)
(pk 8 25 0x1764567c96ff05df2f65e6bba4949d52efed045d98af74b9adec95fd914bbcdba2a5d276459efc6e2496ceedc7b55a85035a24955772e23063a76f32070f4110b4b958720e221e9c2cb7f9f630f43fbd582e0fbb1b6e9a3c795ec1fdcc09c7ba6d8bbcb3fa7719ccb7bf714c98bbf92effb56a4d423485832460c4b2b5f0656ef60711b7bc53a844f70492569307f3c8d9c5d26a2623871759d6ec932e6e4b9ca39422693aa571894e150b952e7513bcdfeb3ead2fbd439077193bfcb1662991c93e97dd37a111972119226394ac8092a848d55810e64a3c56ef6087d5895013eaede222b3fa852e69a34894dca8834a9755b2902fabcd2e338941ce1dd57))))
(br 117
(br 135
(pk 9 24 0x276cb2fcc84b72fe4aaa8ae249d92d3a991d7cc32ae8eebf7d58a98267efab0dd2da70fc7acb3daecbb3aaa92711c0edb0fff3247534d0fe1fdd5976e968d3ec8ad3754f1e5fa3b958a63a098a9186547acf05d026df1219d15f9b94eaa40b347a2ff22cdc81b711437c7a7a1b967ade587f0f54e137a94f530794deec375be2e2473ff853d3bd1e1e5335f95cd141c2f3ae3957e9303b2d76229b6bfa729ca64ebf133b8aa92cb2b0f28b7f2a988a32f32aa777d0469f794cc937e38b3f223f12712922def2ab94eb718e5a2b7d586433825766ef9332ebb894473f0ceae0715b1fece296fc60723dbd5c9d9901eab995bc176e49f362e5d395ec8563f0f416a9a4ce53305afaaeca23813d14ce7b0c85533a291de4ce50c914327f4e0c74e3f3d8243d38b969ec8fc121e9ec45c7864928162eea22be526222be311dd86354c56bb0fffb49be41397f2815d5b27fbd14265dcb47169d87f29b2c924996926238a6326f57fc48e674e240f923ade899c82e6e2fcb7debcd77739b9b27b2bb23ac9119ff2baecb1fe3c1c67763c886c9b86ef61bdf8ce3f2b4f)
(br 79
(pk 5 19 0x3646927c772cf31314d1be47f27662cae0ae456f5b6b7a57167bc922399038ad065b)
(br 155
(br 52
(pk 8 25 0x1c694ea15e2726f43c37937c96c374ecded224859713d764d16eb8d148af73f6e3a715ce78f02e0e3f0d5f18fd67d8a1dad131c8e55c7ec51fb3ad60395c8db5bdcccbfd315cd69696c6ee9c772366b2b2fcd58dd263f5da9c5f2b1d05aa6c5cc50b86f67c0b7edd302e0e8c072dfa28adcfaee3f356652fa4cffc5d8a0785d3d129dfbd05875fb479bd215c8ef5f1630b1bac75b6475e2e9e96f5a330bd1)
(br 63
(pk 7 17 0x936287f3f1008bb37938a8ee46f7a0bbf12aa61bb31f9274e74de9267f196483c2649ff5b14f7e560ad77c5071f8db76bba2399416224679accc228c91d1be99f5708b656092a2afc8aa75853d24f3eb3e072984ace5c2f9ba3b89f5b46c9d927f57bba6708fc0e92120394c8db29988d25fb2df5357)
(pk 9 28 0xbf18a5f46ea1ae4f46c1e778bb97e988ceaf107ef492e4de90087a5d297e565d77f69d9bd49222db7a970b98ae105acf8985de8b8a62a3c174477ca5d345577b87f338bf4e3963b9f2b6dfefed5318d2d74d4e0b82d76450fd966d2ebf18e5f92ed1acfdfa364f9fb7f93c3fafdac9d84c22878af2e114240bbac7a97ea7937303c3f93c48ffe13bc8057cfdad8e15772538586e570e27f17e9cbb9703f893905e8db9c6229711ad9c82cafeb8b67c9fc670fca77d5df9ec9e53eb9593dc4b174b9f2970b16c5697db3894bb17059757768b153b888fd4e9daec8e827d1953ad7f62b25c51ea73f8b2e231194e3b87e129fc2a8511c450482d8bfc8f5e3079c4adc7a9fc56742b3ad76e9824974ecb7261d62dd68249ddb8eb7291e22254f05cca7ec4bc2447a98eab8470a0f356074b9282d7696a67b9f33721b88d8ea53ad0a467f37ae47392d8b09d4ec4b5a39c775f6767191dc22e886eea8d247d59b4f92b34456571b577276e31bed9c6ff1d3abe44c779ccfdbc53c1b4b6668e5c23db3ab152e4f14c456b07ec6d09377ca9c7ec2c534a24d6dc7533143ac55f14d265b1b9fbb15cfc5707124dade95c8c47a669)))
(br 127
(pk 8 24 0x37215e21e0700babf8a78c5778eff1e7217fc47b58177881725cdc7e1e70e887ecddd4836b1e66e56067e1577315d1e3c278f1b3e8dd8c8cf390df444fa99a25370976fd86affe36263648cfd9c597cbb63d3e514124fc2919ec16bb1a51b2f91e388ebc2c535bfcd162bacff78b9cba5fbadde7393cd1c5298d15713f17e4349d06f0a472f2471662a4ce741df9b9ab19495bcf90f4cf123f09184cf93f17c0bb768ac5ce5e3bd4b92426deb317dfb1cde21ae13079d0ce48ef945370aebab9242fa47c568a5595d2607c2b87440d71561eef1d230995d3d33467a512be4ae8d8bae947127a5eddce15d23c090adb46d2e0f371eba24efe62eb91dbc913d8a74f30da532bad)
(pk 8 29 0x7cb6c37223f8c6feda28fc5fbb05873e2e8b9b3f28fabde87ea73cede4cf94e83ffc8dc373ca5d539d5e61bff6de9f29d968a9e2a847422ff63caa7718fc3cba282cbb759d706ef122e30fca86d3f953e987fa67d265d95129437538c6feceade83826755dcb81a7d9718fe667cae723b6fe49763cc5d023fb17968aaa67595ce9a5b623b8cbf3632fe9fab393a72625bb6534a17ef996823a574dccc7a23ef283a2a94472e2625e9d6cdca76d8cea8a4ec121eb8c7f3f2a64bedf125d7498fee984c44c8db7fa54b54e2a3f74df2151e8e72e3454ae9d33e8ee11de522b30fe1e553b318b1bb786929b9f0d7395f83c9d96cc595c0e7532e5c649ed68316e0bd172b)))))
(br 180
(br 127
(pk 8 27 0x6288cf85493f64d29138e2f1528c5bc96de6972dc96d3a7887bb793ba09a7cb8b4aef3e4629355dcce24a61d667caf41b91c4f12bf6f739333e5b9d2dbcd2e7238e58b13128d14a5b5782418955e354e2b59f04f0ae776d3b74f8953aed532de5a0794cb7adbe4e24449b65bd119cb8db467b9ce2d4ebb4b453728ca22c18ac82e7399b66759ff326781ebe4aa4dc7c91b6f2de5311d7135b0f2dc53c7829ee9e58a667d3c824ab3e0ed1ad144554dc4c28965c0914d5d0664071375c276f35bbc3ce533ceb78a7a958f7099aee38a081ef241d9f167dc82e74835737a5decff992d2b1f)
(pk 9 35 0x4692894e13bc9e092371a271d399104718a7782e3489d11d3cf55d952349e36b748c77b9b9c693a89eee13ba3db11db52244ee7c47c21ae096f465c8e11577f9ca49b65494753ae0ebbdea2b896b89db2915aa63f4473f88a716091b99c53027f9193a93c130af7057c231a4657e8439d7c3aeb05427782edd7ecded9f1c8260ef81db54dc6229a36f14c72dd9ed4e339e7ba3e73224146b14f6747229b76cf8f5a10e95650a12153dba75db73a9c1778b1eb3e735d9de758fb5802548ab8ddb13aa61e533ade5714c7d7762b995f253f7ee1b89e1f02f8b89e94d654a7f712d1f3591910dc45c8e1b88d45017728f2b8b3e4fc3a1ba325a7b718ce573ac886fc274f8cf6da99f5d914a70957cf67163f7084ce563ce64567d11cfda761d05d02640fee52236bfc749e32277020feeb2b3129c954745f4f398cad1823dd9f7f9079c4e2fee82e7ec832414d1aa9b9d7cf233817bb78b15a249dd2a2347dd415bb46c5f7bf7214ef63d67c94ea73287fb5395ca5ac8c3c3f60b9d39cf2d78374ba7593cab7128d24744a716f292d4eceab3e326ec5d983e5c7ec5bc57db71aa66e3f19201722329c12aa498aca5b9183c6ebe1539ff508fdeea5d066b5b))
(br 110
(br 229
(pk 7 22 0x11f8f19fa816e82ee773e407dcaed139a3b4f4be5f83c7c233a753cb63c67394260f57a49517c88e111098ddd3494ece54b047859854098ff0beb2854fba35a36df222ade576896ebe5f9586ee66717c882e19d945f7d5d90ca467173c6893a35a5f88be617dc90bce7ec2673fd08d68f3e7e24bb8d19d7a7617c1749391f6cac1)
(br 215
(pk 8 29 0x19b163af974919c97fbcabb2deb453418d1e1373ac92ef3874573b77e87feca34e6654f4bf4b153e8f824dcc55ba945405ec8d262d5a67c2fa9daf83e338be039b9cbc50a4ecd6e980ff2af3760c55adf9cdd079f9f2c58676f64c80bc5d32767341ab4173bf455a58e3bf6601e526b491d5f1f2a33258dd33cb50646dffb82fbbfe8e24dd5e1e7ba33ace6ad0f8efe7259981db2942b4fee4754c79526374eb9b26b74d5e4b3f7967d316cb97)
(br 208
(br 63
(pk 7 22 0xbe1d6fc0ffd0f33358948bdce2091e242fde119d5c23fa66f204f98ef256517c1e652a7d237b97c4e538af24b0f83ba515fe2f4125d90255ce517e045f92c53ab9c54177bc68ef789c20bb9a34cae73a5797693fa5db35453ed4cf70712ba9bca7e32cb25bf697)
(br 41
(pk 8 28 0x3e20afc6abcea80b9c267b7b8fcdeaf84d762f8482701fa6f5a689a8eb96e44aff72fd5844b1e933a1d7b3779c72aba51decc70af888fd04a9184a932b91ec5231f89d7e14fa2a46fd80fc170db9e47e72b1e1317d2d813ac1fc5119e745b99ce51fa02d34d9ad4f47d60ed455dbd88f08e236c9a681c23fdbcf2cca237d4b4fa4626419e8ae5e8cb833b996faee52fd98ad5f6c8275e41277cb32877ebdf84fa7e19cb71f88a239951aae4ec6674875eebabc3a559694338fce47658e53b32a5928a19ce8f8ef157b8544d5e4b111df1a47bb6f0e81e7efe846fe73d68a876345f85199035a26416520f98cb96641dad2397)
(pk 8 22 0x945f3a3ad689dc6b9cdd22f7129503dce13829712c125727507e345bc122119e9079dee412a0fbd894fb05fb1f7851a5c6b0981ce47153f25c327e822a4b5e48907f5a0bbc5febb709ed2e2ae512a58ae930492c93bb00e94130a712eca0fe87d38a53f3840e3ffecb7968a893b78d2ddfb20be9916ee653104fcfdbfc3b88570c15787c967bc53fc94e193174c8abfb4692dde257d10157a5f4a2aefddfae2763f19d2d104c9cbf5c0973569a689dddb174473db307146fd7039d48f190484775fd83e7482170ca4fdcfda5f2c17bba70995da140f9323c3254b7b3206b52e4b65)))
(pk 8 26 0x7883dfe0b91e1bcb45756cf4e4719d77f444938502e73b0f5fdfb13dfad61123ce4e1734f4224d5d9c8e0badc5852bbc232477f38fbdd2e1de3ebb32ab5eeb7237f82e54ad40c686e5612c18acfc65171fae77c8e9c37f7f8aebe7d0b89a49b3291cabf3296f266e40bd837e1468aec8e667b32ab50a2b6f5d8bf2d2dc568d3d99aec652d6d99e08468dd7cfd999940f678ad2e96708a9c2be33bfb17e34f62b1f997742b175f2beb77f6bb039fb56e5927e974456dadebb6f506ef39a7aff1f919679fbf72fe1712c29e4e1dd206b4f78d204ab2dfd8ce081ee197af))))
(br 103
(br 215
(pk 8 23 0x3f0e85d26551d8562ab506271c32fba4cf0f3ac0bdf9c2be7d42a9ceb13ab6bd28172fc69f71ff58a1d3f7f6e9afea7159d5261fafe0c4a0f0b1283aeee73eafbcc55fb17ee55bd7f54c16f65f2abecf92e92b62f9f5f74bff73f62f567e842feb742b7bfb688dcea3f942fd862c9e5c1d669567c4ae5d34b01c5695b67c555397739d431c768d967c9d1a9250af859b67943ca12f31bbfb2cf97dc9fbcb)
(br 194
(br 228
(pk 7 24 0x1d37a15dc695fa4ee8c8e446475b9cbc2a70db0b7abea775f98b3add735b614a1117d733e9fb5632b08c6ccd7650ab55e0f039d506aa5683cd62254852495f71cb1a1fbdb07955022a3d60bea4ad9bbfe46bd9258756c452dcdd065b959ba7ec3b207e5123f48fda15bb8baf8aa569fb137278a14b62b65a0beb8a9ccaa17)
(pk 9 25 0xe8b6be228ac6e2f8be815b5d82d0605ca8d60ba3596e472ab2143cd23f6bb316ea3c8d2e63f7ba254112b164285fe9c27eebc5fff3ac0f491fb2c54950aff5fdb6af6ef8ab44afa92a1128983fbf4b2ac5dcdca5ecbe96c1233ab47ebb5f1ecf3b15c045b0b87eeef2c0b4a976ac625d388a4585a0c3f7f6bc8057f05d013acbe557fb2c5bad736e5682b2b967b337d2b687dc0a98b7d6b77f62be13acea447ad19ab5430a7b2856e5c29fa05beb7c825fda0c97371f5b33dd9f36dfb1105d1b115ecafd2ee95708acc259ca751d59f3f696da702e021dbb29469260cf64a9c4ba455425f371cd8f1fb1f94aed0a8d5d7fa735e2b8fe113f25796d54726eb305d067b3f65f199babc467aebb89fa5feec0bf9151c99aa975c1f1a94b77120b3940b222f85c7efe8175b15c17f94577ca9ce4715c2fd22bb912aa8ab67c3a0baf836f))
(pk 8 23 0x5f824a1b85d0af3b717ffcf105ce57ec92b6dd37769fae3f67baf2dd2c07cb1f5e0953842fc296e4ff5ceb255fdfe55721fb315cdbb6e2a13c291089ed99e23ebbdbf6cb1e5f5f84eb7f89844629113ad128fcb75f3982e4b2b51ab666f3154f5969f01642afdb9ca15662fd6fb8e928a9dc5e928be02df564a458a2995da2b757f5aaf101229ebdd98be9641752b55e2a0b9d2dbe9962b6ee0b95b0abf97e0b14cccb334182d6e2a44965b7ed9d86ac676ab96059d0dd9897eb8e55719b4d0ab96ea333f3744e12f09cdba2b1d49ff9e4ea93f4b64b97248674a8ecfa7e05f1e3fd7d6e7ef2c83e63997d0a447ec456c5b468bfa2962ffb875f65c396fc378ec7ecc33a3b412ea9c1e9e9d6558b)))
(br 89
(pk 9 27 0x6507efcf9417b782cbe2f9ca135d8fedcaa5b4916f572a5bdde05c3ebaf5145dbc9fba7385ac1f9dee243ebe1359f3c5fb20b91fb371fbddfa3ec10faed7e652157d5a0fee95524b6ea04a025d1b8ae7c8f8dcb611dd45ba4f6bb19cc8eaac6651b97ce66b08a820b4bfd8a1c5d0ae104ab558c7e7127ed5a2a829575d0255058c72d0beafee53aedb65b08ab9ca5900888e51f1ba0959bab3e1585e5c0ce75ba62d1d9d7f43a0b9746bfdce82bb24dfdb752475c95a5496bc4a25ad6889cea736eabc7e78abd265f7ecaf374567e17e5af92b87ecef5f1350bc4a4d28b7c925f779926e506cbbd285c7794c931915929ccefd3e82997a94f24b7bb4422fad1ad57b763b1297f9c579ecef7f6bfbfc4e7319cbe8ed24d61f112a92f85c83245f4ea3f3167d1fafb29f4fad6e72aa49d56c2982e475c7ebb1bb444aae8546c56926511ad12b99d4d5954f65b972b4bb2515a3416727b5f3f6652d8fca8263ac5077cead5d81c7ee16d84ce46416fda3473f4fa94ad734a29a61f9cd0a17025d6568ebe938eb751fb2a2a8e9cad9f7fcf3151965827f)
(pk 8 23 0x5098b24c35d94f275ed99a0aff24baee639f3b7422f491bf118b3685683b3e74d39cea77ec73fe2847dfe2b3bcfdab1a35042e3a5fb78905cab4ad73195b1965c97257f91e9341b747417399cb58fdba8743e2b59f112a2846f2e6f576fda492d78dd39e153bfc8d0b8273d375ccff8ece1b3e3f0fd6c05d2cb967dd625391fbfeb4779cd0a39b3ead49bae3955e0b958137ed025f85e0fd)))))))
(br 172
(br 159
(pk 9 28 0x236f926b0b7edb256d3babc95ee4ba3427f4e4fed272e5f295fcb7b9476fec9771ab83623063382483bb668f953b64995bcc0db8db6ce027d129ed27017f65512a306c8b59f57ba614806beb78a9548dee5b4ae9fcbd920256f37160aade5f4bfc86dbecc18692b9255799caecf70c3295db69c8ea8a0f57bccf6867324e2c57a980c1119c8aa027929791d58d51447e62b228924bb95288e318a436228a5e6f711405b6a3175e43fdd9d37b25ebc37bd3f9391fd5473fd926bb32bcc63432ab6d115fd88c1cb24be480ee8572c927f377e8e2d9726497fff6498abfebc8379331018322ba60ef52cd4183d5a37b917ae9955257c832b1254a0c45f65e66d10494be79915c9069d96deee2457569fb59f415dfd5084597e9095f26b13b6c6f3ad42ad6ebdc228c1b66844ad7d67c22ca2339ff0adb6b6114b6b7c3022dbd6ff2d12e954459a2740422d682edd2d95aa65c6580c27795f3f6b3e5b32a19559a97bb36c93748defaff88a80eda4ba1ba6cd754b)
(br 117
(pk 7 23 0x73b01dde2f4f2674edc46d3466bab788deca73f25a62cfe08abe0ea8bf21a55c4b4eccb7f6cd1f81c45e24538fcda4ed1b0195f4579afc08bfda3b8fe03568cd56bf03fb3f44b7ddf3e5963f9f5f570412c36ff791dc679ec7944cfb8901b352650cbbd934df91b4f22505be5613d7d5e255ade7ed2c5567c067791e332fb90fe4fcb2caabf5b37d6f4b4692583)
(br 103
(br 120
(pk 6 16 0x8bf71fe7beb7afcfcdb3e4fd987f5a1146d8ee1ff194e83cd3df3b9be5283a13fd42e91f2b5429625bce083ffb5e0e87e4c44a54efec7e755781c498a8ed3dbcf6f3cb)
(br 114
(pk 7 23 0x1ecbf39d17492aef05cead1383dbabe32eb542542b3a151d22158262b056c56ceedfe9996cc80ade6bbcc5fd988a571d1594afcfc39666ea5b7d974e2deba0eafa58d2ea2f84d1af11e5ec9422ba98b01e49eff34d7fa2583)
(pk 9 31 0x4b334122dee112727d013adfe412a63136115c576789d2c7bdd207f93646d6e83d2d5389d1a94eb0b65d95f9556f49a59c5b75d3458a602545419dce34981c7e36a5bbe5451fb8e0d7c74fe4f92396291cc8950bf56be4aa5d28d41bc4e845ba3b2e4b9d6791d112686914910efb88b91a55be3a76c74b499aee759cda289a37bc47c2a935f7e4a8ed6789a7b1fc630bfefbaaf337d17dd452e97cabccc0efa9eaa6004234737dbb962b8ae08ebb681f8df31d34183df4cc566b5f1226042bbe524957cf6f36dae4f311d1465dbb7ffc2b337ca088b2d5e7e15845997d055e541f7b9ee48932c1f6762b221bf7c467fd8d8e495561f9425525ff2f5a2cf5f6da074154da2bc4f1318feec171e29dcaa49422a4565b433e0f03afc9612c8ad87f03afd6e8088a79158e939bb5e117cc1cffd2bfb1583d7f4042e6ebfb750889dc8960c723e8d026941e2b7889de69749fa5096e08b65b96e379ec7e072a6b7f9404ac53c63165be9d0aee1bc2e15d2dcd7627cf27f0964ffc5fd2d1cf9dd08b938b6074082e88edd07bdd7f1a39a344a6f1383dfee41ffa5fc18c4b74aaf85dafb2ceb6e977fbcd02af4187ccc37fd2adee3fade1)))
(pk 7 21 0x8a5451f68959ac721fdf74928972e3f3297e569520fe69141feb524949673824bad8454b9b63ee99ede63f159d0f1fb374aaec654ecea7b2d8fd980fedc9825ba0d9ec7f1fadf2c15bfd2d74cff3f80c3d7703ba47ecb31ef6f31533f91fb24c8a1587efd9c93b4105ceabf0f9287bcc92f35f19d9ffa56822afe3bbfb404a452e78ebce983))))
(br 181
(br 137
(pk 9 34 0x1a62982e7f1d0f456974a287894da1beb51b3903b7a2f52506659a0fdfb46d7f7fb344c4b6b09625cb4ae716804fd2e721f9b53b84a7f17fde8ee56e6aa636ff67b07e95a3240ce7aafb6dc6a9b6d78a55bd69d5f5391c17402fed9a25db0fcda37b6d54c0b83bf62fc995bfe42ab65c7ec95c9ec2fa5926e1ea0d182fd284d6e338adc6c5dfd8a63adb47e9354cdc62ebe0bb5526ba5692bc58a3f79ae31fcbf8d2f17f9d12b912c95dcd63f64e5d7134b100c28beeaf17f8942ea8a133dcee8cef0ba545133723c4eff1d568e28d8da2f57e77a49c9afe8cc11471e29f25a51d0b89d3b80d06fecf6e7cef09a4b757727a1e2b73067372fb4453f78fd1dd531387f264a0eed14e56a947dd03cdd6be362a589626db4dd970f407cb95f34e632034182f4217c3d03fd1b45ea36734bb35250577653e9ba83391ed9f025b36febe5ffc44e7ed515a2a3b8fedb44af612eff5a095da0d5317f4b0b87a8c837712f8c47b6328d9104f528f51dcca4dfda0d6f2324c8d1b5fd7732a77668acd705c488bd959fed36c47770c9b4bbc6d6e72230b88953141e9dcb)
(br 127
(br 159
(pk 8 29 0x1c347298191eef3dbc4baf013ad0a0de1f5a3ac9c35cca49a7901dd28ee4dd8309f716ae942fa51bc03ff3d836a39cc0eba4cee2b1053dba2b1c5c9a4895fb1346c1ebfc23cc8ac1b6e9e506ff5f5454051b39c6801afa025d992b86bbfd2a36735453f636cfee7cf27edda5741a036f0feba1704ecf8574bee03a4c07abe7b2eab426e3499ca53fa0bb45692834606c0edd13ade716e17f99567c13034045a45e82e5f1b5ee324efd913b11d732dd4a7359f97)
(br 183
(pk 7 22 0xad0f5ec98b7bdf280ae95adf5b9f9531b45d716060fe06df5f25c1e86c369f8b637161bc6d3ae3375b8daf9405b68ee06f6d019019696fc62997cce7d67cd45e760dc0dcefb4338f8c85ea3417a670dc11be1b3ca2fc1829b58daf76f926723a3787e088e6b833a7abaa286ba38e99bf)
(br 143
(pk 8 24 0x7fbe128da6f3fdadc2ad4f3a8a999c7a3a54e4c931d52afc6e13d29c4ad19f54d5148a01ef91cdebaa9b8d5145d5b1cee1d7b202835fa17dc8095cea9d89e6b1dbb8726f7ba31ef533aaedb67b175770a0b4f722a4c4c07b7fffb494e5515b7fdaec12db51a753db751dc6e4994c7f3765a6fab65c6b3a7f7069aeed0f4c8944e93231695dc36928fc8f6eaa60339b7d269e19f4bbb41fc8f4f13b36a4cf68d709bcd11ec9)
(br 191
(pk 8 25 0x93e2c03e3f938e4c2eafc6746ae02f0407532176dee4ec572a2a33f683f287e93368e583374c84bfd8fd7e3702ebaaebb22d2d62e0ce7cbfff206a995381f78267441571d195dbc9ecfad0641ee9fd8dd5319930f657f91ba0ca9ae8c95349a5a6d0cfefc69e03c6e974f3ad7e5d6fa3464377793b096d3865ab74f49a3505448c9b4f7d9f02eae7d67b29958cf79b82393b4b4ba7d699e796d8e9bf0a8154507ea638b038f956f4a9dab8bb0654cc857339f8f4a9c7708c943208f1a0e2570974ca7ed67d0a075c0f0a6be0bacf81d71f1765a829d81fbcaa8a25971c58097793c4ee1405514a6b3e1c5b5ef9be93373fc944f0a13c6c1f0b8bb29b75e4937d6fec4b2e063a83ed)
(pk 9 28 0x1bca0edf053390305fde497546855a33ede6e947314ef0d8f765a94f2468d2bb239c767ca3c2807db545d13e567ca637add1abb85346ed7f6ba27e2819e8e0ea9bac4681eda36d3ea29da33ab8064f650d275947315de6769e6554547718b3fa363bedc92d95dc6f46f3b1283d8d231bede01f1c113ce806f976906a63b26499474f0f4cabbb8dda0b86cde53f4b813060a62778d7f69dafa0225df2eb9f1bbbe14c3fee8243cfacba8207bca141cf9277cec853a4d79309d87eda6fab567c9dcb89e1e93b3fbbb2b65dced67dc61fc67ed12c2cf4067d7d3b0f52ff283d2de6f879caf8e974f293bb8264a048f60c974192d7cbfb3f9f83d1474ec0ebe14e4a0b7c51d7e1429f6aee3f498edad469ca0eda5bc1812fdab9905e9b47ec5791c6f06d2614c37829a50f19f391cd34373696c68eebbb8c4ff94c85a43e8c51e08ccd7468224db4dae50e4733067f636819ced3bbf074971d07fca0c41db071f82d04493cc9b93b4777b)))))
(br 122
(pk 7 23 0x38c119250f493cb1f9ed3b889d4454f6f42791504de1587ef8e7fc348ac36d3cdbbe379a68c9f2444f13c248abb1cec3efcea46c8549edc103decc5ff1f0457f89d5ab3e576e8883f7c57da36d3ca8e50097edd276cd01b14da3f3a88a583bd3caafcf6928d83cea5c2a2208ef78ce9738b7f6b3ea146ce68503d5c97ff0695d1138b157612eebd925d4ff5f412f)
(br 121
(pk 4 9 0x39d68bc2665a31f92a4dbef9)
(br 112
(br 177
(pk 8 29 0x16e8cd352d6eb146f1b475244edccc5aed010e6456da0206a14b13dbed6259900eee127c6e47c299115c4465aabb4b46d8ee19cd00304a78891a59fc031fcac6fa5918da7e2e8b75d2842e02d3ca593e4fde5b9faa28bbc627eaaec37952d1929fc4b49b8934dcd03b9939dade5a0ce6b3bcd919356494cda28e8c6c82456de929b467146d8dad54a28ac37a5467373b7fa4a363274176fe3adb29b14299905d7746dc644fec4540524653b82508ae3e968dacd15fb83e2b83)
(br 182
(pk 5 18 0xf95b9f93c8b11718a66e2287f036ea3bb350662e5e14cc85e1ef70df7c2f93)
(br 125
(pk 5 10 0x230d958da299fc1ec183da111ab8aea8a4b229b65e3f)
(pk 9 26 0x2a2b40c3d369566aa285a6ddec9c5a3623cb112766b1f1ea75b4d1c88cee0a9b8ce0f5b80e02fec9222f640669a558acbc3f8456f6581df2dd1f32018c81e5740551488adfd9cc8a0bc1d6f6586b83d2c4b3a027e4091eaa69328e969dc537f811466fc61b9286e716a9d2770aa50f81c440b94c9df344b2eb3602ae5b8ac9057144e8d91ead3bd2d7f889224251bdbe7a07a23e314dfe4b3707a45659477ca56d53484b039cc451a77114ef0dc96e44b2bfecd53225a1bdba315e02368aca2e32d53f84ee447c4eee5c8e461fc2d26e04ab8a6ba758460e9659ed51b57f1b9d5a3244fa06b46b231965a49cce8645d3f92d3b1de05e15b29e254ee93249d031e4be08399d437473741d9a41bbccd3251f9f2a64449c1bb88f14577f615eea14eb1e8564b11596b78cb35bd7ec5baba4daa2b0f2083e9e07be007fd9c8c5031f9b59696ed0f51b4044b322783fda0da021132969fda5b6df26fb98ea7ee32284b6281c3e1e8a67f115181e54716cb7c9fb56bd91bdda2a3255b14257273236aab58a965e1147f3a05c4285c7e933ca027f25bf28e1299e5f2b2c658a5ec5dc67ec3d76b5609011983bb))))
(pk 9 29 0x1247ab147bbf8e5258a14d1acbdf4fad509be4e7589e943d880d78ac69929ef93d7dc5ff7f7420c7f7b7946ce64adf7d71a553258967ecb15910de3155ecf2bfb9fb464ed44abc7fbf314da3d9d1cc081c3f8259af7f91eccaa75b0a2ffdc7baf62c27fb80de249df469e34213eb5cc4f759be4edd2bdfb37dc95a965fb161eebc9622e7cdfe37097ee6a9be59a2b1b4fc3c92f72f234ee67694554c0e3256fba8ee13965a0a79d647be44edd17a87fc1bb15ecd6d51d57bfb019d6026b45e461e56959c78baa767c0d3bf1b5fd8cefd6a043e824783b0446f66f87bf61194cf767c7bdf87c06cd1965abcef50b85fe4fdd17ba82b113ddfa85040f72118ee6a8363793b193d9cd9f1b59726208ea3178fc450bb5a067307c3dfe32932b1fb9508ffc32f63caf92be4c031f0cc18ab2c5f763de967ba5390b87aed))))))
(br 182
(pk 0 0 0x0)
(br 178
(br 127
(br 114
(pk 8 25 0x1ea133c53da23149f8f460271e173858bba1f98f5b6b1cb3b89fbe2771a5ddc2e4f14a1f36e8c48e7427cbf751a62d611bc9f243d523b45eedf2505c794f2e9ca349a247237c2be114f282af0fc5ee35dcaccd1b0ff5374974371f993cd566b161e162af8be7f67e5d25edad127849d74f8ce04f981ebed15ef4339247279a44f9f24fd6327c981d5e49b0ba4c7c022b1c98124c4d1bdd5e81e2e2262e35e82e5b3a0788fc77d8a1d6886788eb81c38a7a358475c6f70e995586f08d3e1ef71d432ee1b74b15e35a0ef12e94919419a4234fc691b6b09f0eea3a0dd294568b8c693a999f5f0b4837729b6f8a7c4ff981e6716313e743a4f46e0845c33c3bc21beb4230f49ac294578aac8d6b2fb985)
(br 84
(pk 9 37 0x156935b8cb532cf72ab43952eda94518dd8dc63de944d3655eb842e73c903a010f82ea3a784d5eb84ca5bf6d74b1edb4ee7341ab57106f4f3b547df70bc8941732b84ab56ef405f9c4fa549538c655b84caadc509aaa0f89a3e4008fec5095d8c2e936f4c7ae28370ab4dce26bcad6636d33763498ba661eae3bee92dd260b95a30170741bcdd232662b32978122546837083cf22b365ceb605cb8a4fdcd62d9d46c1d78a58d344d14a3fb8c3d417586b8d2e207a34b8c90dcc89dfca0f5c70654d043d8d92526cc837ca95d2252f1f2070f417371a49dbdfcc46a359ef37481c3ddf1f36e464ab6be37cdb5711353e5c0ad6fad37037f2a9999cc4bfbd286e0f070cd3f4511ada36238d07ccc7a830b69500adc5668899997864455f81c5617c9f1864cc5fd21bc3fe60f407f353a4d5341b8c1ef4a34a981cac1fdb40762c1e83ccefb916f2040ec8a3f71849ba9dbe5f9916fbfb71060d9acc88a3f719c58e9ff605d77b5bcaf3931da17c9094f5a284dee3a5c458cd9001477b697e1154eb76f2dbdb681d050617f9fb21780edb4ddef1fdc6671c6835b9786e451e89337a98455f81f6c83f91b7fd8eb336dfd95c3)
(pk 9 28 0x37ac7df8bf3b8c692946f46d1abb9d47fee891c5e7287a2d2e33767a6adf51bd2b281f5f3c8ad8f46879771303c1746d5ea39cc56c781e67fe4613496b0bc666edfba5da3362d28dec54f0ca1f46ff9198b3d51b079e7c47417d1d7e1f3ff8c8d772784cb898b1d079e46f39b907fcc6eff83ce65c19b7954ea6b23498ea0f191d35c924898642e17afd2c30943dba928231e652505064fbf3984de6f9159f8ac7c2be45df9c25640dbcbf372d84c228bba7dfb7cbb9349422c378ae994872e1fc814f203a2a339c568372496ace35b8fe51c8d8f3932bdeff740376feff906be15857c5f46c789a72136fa0995ea203db530bff54bb75cec56f7436d838937ee51f55857d985f3b57ed14758f2fcc5a3a7b7c930ecfb754c0ffe3327f496e8319cbc922b5f86e5e662cf6981ec7b457b8e84e498ad90fa789ee4ed65167ffa75cca973944d40ae9c3e270bd5bbb686da9e4edee6578a36e7433906f6f47f7954f743132de7f20c90e48b011584ec8bf787cca826f1475daf03f744ed6e2b432ff3ad)))
(br 139
(pk 8 27 0x10a709051b8def0280b7a5bb94cf1ff6c22b945bed976b46f0e9951c94db4b10256f7113eac9699f422f9fcfebadb506e245fcd62bfd1b1e728bfbe11f717c1c235f3958fe1387743fb6d41a3bb34d68d89a2b63c2e39653dd3b38966990375f36dade251a16d47717cfe259e8e98b00bb95f3af0907cce125814f15a62395a226ec7be549a0f8c5f40d0df9be0d30a233987b6ebe6da672b4de5fb4d2aa8464cbd2328ca7f0dc53dfc11143d5f407b424d7d02690ab4d2147a41c7b9c733789eca46fdc37d6bb4391fefc8dbddf10b02db5c6df4cf21574e1922a3f910be8dbf42cc228bf9a2a33db36f6c6f9192a2f9a0c960713cace753)
(br 143
(pk 5 15 0x971b99ad394264a822b49db359c91985ceaf31f8ba2b73748cf7c3d)
(br 177
(pk 6 17 0xe120afafa775a51e353c47a2867298748bcce8a6728ac1e4b3f68d0b8c581f077c0f6580b950b8dda863f)
(br 121
(pk 8 27 0xfec4529b6d3b40edb56e03a0d6f729b4fc8c9a36edd09669b8ff5b3186e0969a16ffdac3fa4d631fe6e451fe12cd339f2429948a3fbfb4b2f094bfa42f0dd02a98fef783dc62ef6ad994e67288a33c989306cd5631147f23f64e9db0ff00ff3b67d598b54d2ce6f661a0cca5632adca813be17c04653a119c95258c95b3d1c5532e85e37b8c6f0a17a96d3fea287f40a761a4fac6ffed1dc922adb669acbaa9d084694547a56b84ca9e1acd22a86648f2b34457f64672fc8ac3094882e868ee2031d87a8fb46da5b77c0dd18728dba232a99e72f4ab18de1b978885ff274f1a53a8cdf9921ccaba44c736b08a19f3a8fe62c5e9625a76154f1193d277c6eff888a93d2558cd62f1e8d62a22df336f663f)
(pk 9 34 0x6f0df24abfa9de669aac6e77b9c590f6c83c6fad24d3457b61e9cadb4c59fb19e696f070b6cdb69c595336b44b335589612831142fd0fb8fc662b1981cd25bd56332a3366a0c552bfc53568fe183fbfb4b1144b2bb779fc9067fbe5f579b741e12cd7488a115980fee4f112f3d9ed21efa310cba12569bab18367ec7e0727a35babfb9d4ef738b320dc963322a19f27e8de6804eb76a48c9d0ad664b0793b178c9f56a9fcc041bc181dda1ba0cea790b93b739449519d05ec8fc451927bdd013785b798d23b251a5f73812454e7163788adb6505e2fc17caa76629bded14db09a9c44960f7fd69161d7f9345f33926ca27b951a4ec36e196c711dd3359c8e22fec79558dbae32327a02729b6953faa4d58ce50c8f45b2f158d2ce5f940dc04ac499917dbc1bc9b8b29f344b0ad6c8f338fa87a479cacdb68bb34e4f078ceca06c544b0c1e223a06c5647722a8a0f4b134cae317b349d917e4151ba4c8d9bf27c8b7ff83d5fe12e8172696ce9b987fad0cfd4cd860f5fb667c86c22ff612258b7a59161265668bf011588a320e5bcb7adb8c0e1e88f27ffc174060c462f8c8ea151a94e531ecaac67f6e60f198f4b79781d07d21145667be436df9b9))))))
(pk 9 24 0x36c1e7c8f59a457b8aa0c6715432f99f29fb6f71b9b412b2a783806d665996ca9336c8a0f19c063283c137c858d463cc3ddb66b75ab42b3e329184fdbf313f6dad0089fed7d9a3ab3ead376e954b79fdd341bdc5467a4f3379bbda6d96f7b9da44c9cdd301883da72326e35c186d2a1b83acfab6ec5f3541d42ad1bd9a0f111b464454b0f94b4e5397c5309acf994a7e35d93b6f8887f4052d677b64762f8f48a136ee0b3e56de8c35dbea393b1107a96d373843dd53846502ebe6ebf9ad25264b6b7cc581722a155acb4f13b2cfb7dfde69bc24ef55b9add7128ee22b84ea80b9d93b1d12bea3a22b549e47b5984b7e79db34ac388dc77b84720fba23b3e7be4a0c0dc25d55be611567c3ddb157e542841f34ff9209da45253a429c2855f237bb9db6c8b7cc9845f644f3741cac93bb167c930ba7683392fb7aa387af96dade6433aa59f5bdda5f15b30ef4fd))))))))
(br 186
(br 84
(br 137
(br 166
(pk 8 27 0x196fd92d9ffcd8da80a0c6f49b1c3389ba8317d5badb22bb1d48d71a232f1b213ad24c0c4b3a539381ecd92d7f668bdf252271d39b3e59f550ea96ca1b9d41e9c89b1ff446fa9d644a71380e49ce3f68c5e4b29d5dfe7cc30a7e7d924ece3149e596759f76999d0af0e4896cac7194444ead3f63b367b27263f6d70d34c58de30a5a36a71675fd4f0c267ee6c4b6517936db2729cbbf46b23ff119b437497ca9db6832919d83b2dc9ec950d8a265a6cdb5d2b52d75d1b224f8cca8eb3683c69ff8610159c31540c8091a6c6f7c978454e369395bf58e94047a796ed7b3368129036cd663708b129c1f6746cc772569cb98ce4936c71c87acfe81e66225e1c5cdbd959df4554b178959a326c2ab34ec0e6b7cc397)
(br 182
(pk 7 24 0x1f2a8ae36227538acfb18c7eb3a3152a93619630ccb095f8873653a3664db8ce9362b3363fd29c664c86db0709cfb7c95567c630629fc8f8e4d9d1e9a2930f58f13cddbd11c7e0dbe8de2a72dc4aa0323159981d065e4049b539ae9)
(br 102
(pk 8 23 0x1b7bccc462bf90effa912cfcaa862a318bcb799bfdda971bb1083466650d9e19b2523a129b94a366b317d82b624b46c644a5eed364888ca4cdd2fd96712979f92e2f7316b929c97826963a436724971781dd2131ffd36ce474a56712c6c2ffa2b25a9d955c464a476f2a9741b03e049606ece76c181b377c8941619fb25ce84c3f52769dafdfd10cdcac51d2939f2466c9bc7)
(br 94
(pk 9 26 0xd19b259ca83397d40918a814fa2de3f7684d0abba474560dafd8e03b931b81d42f91981db650adece336259cac5d1fdfc67036e510ebb35099218bdb2233a333f603801faae431b9b726494f8fd008daed364233686d92cc7da1ff8e8cf3611ab9f7b597d202bb6fc51433fdec99f1fde188fd5ddab71b4573af97498f1904e18fc47677cf3d0607409449be35f9278e119e96e5f4491e31033e413249c46674e51ffbcab24c12663f195765b1c49919b11a49cfd3b575dfe778c2b3eda4fdbe8a99a7abbb7133926239b638eb9eff05d8b84f8c2a76c991f7639655212915fcbcfda360b81dd21fa59955c611b46b2b1fbfacb2880b02328fb864f84cfdbe88fe79b18818e8c537c60c6bf8c4ae37f784d98966612221b4e8ce66ace837c81eec57e10fb05e900aaee5186d405077e289c8ddcf3a9fb0996788a30d95d90ba5c0b9d12a6cf7b9fbbbf849a3191f974ebf7ab9da55484a36b34dafd6728995c6cb3671c2d)
(pk 8 21 0x3708d3efbfe2ab286ee47d699955c22e7469c92e8b1aec10e87a6e7d8ba7c263afa527db3e1f910daed07bfd9486e5d6431f89df4e51ab3e0b948291b35c6ed19d7651028c2a4132f128cdf782eff5715eebad741bb40ac4ff81658a4ef4bb2dce4a7bce65186233618c526e33aeca28340836b5c0a56432b98be9c8882e815521a5c7797be8a2764db872cdf2c5d674f48f18c6f09f571a7c20ee029e55d8ce769995cc63791e2355967dac659eb1119d18c095219b38e93)))))
(br 127
(br 102
(br 161
(pk 6 14 0x2281d5c7dee2b47707cda63d78e8c61954b79efa98db8a0dd5fe427e90120559c56e9572f)
(br 109
(pk 7 24 0x3e3bddd76f988dc6d00f8954cb237afdd23db33f224e9019d2ccb7ac86c2b97abcc5d274b34f8034f1f1480d0662c72b037f9527fb32c83b8c61f3d8c27d80d74f92725cc70786eae2f13289fea4ff63ac89c2f2c819b6a71b47cc8077cbd9447b2f435515c62b20a029d)
(pk 9 29 0xa5eebf01b9f2d73a099998afc9249f7292ac922651f9dcf37b3d4f29124a74a727bf6027253d024655bb5f35e7c984f90374ae97e57c53dc9daed8ae72b9987c74a71c521c4b898b0ffc57be0bccce24670bd5bebf9de37a0475890055714a7abb4f18d7405f9638ebddd2fb0ab5718c75363386050dec4b158f2e10e5c93be62bac57498963aa8d326cfb46d3d2aa9c6101bc574ab62b1c75942ea56dace093ec9b0527be4a4fd8c2c7272ec04652d6e25174d5ef64d1427a933b11154e17939efc48dae30c8dbda036a4c23ed5457178c30c3f70111567184e9f2063dcbc1c55591889bb6116fc76cd8754b33f3e452599b21b8d1dcb21fc708bef90c0f8a4d9785e4e14576270ffbd6774cb22b4181d7e59ca4b8965078e4d97a78745bd8a0ca66caa1871cf78c627f91fb8151d560c6db2ca7b282f52c70907fa418df28666c769ba48c75f6f619cb80c740f74cc807cb6964264d838075315d957e15c4ccaf7b4d3c5285e1f53fc80613527c902a49cd6d14ab84c74951b7d8a48dfb39c666f19c3019f5971360ed34972b993fc642b133f67429fff93fd9457a70d935cb2573a61b1fb27b4d3ed53af37)))
(br 190
(br 117
(pk 7 24 0xbf95c9f1b9453bc99941a5ab702974c70ef68ae6cbbf73b6de3a72661038937f93c3d3237032deed0e9b86b80cd6186ce075915d06660363955880e570c5e6d981d6fed7b27e0cec7cc3715d980c0e01bcc176c134a3fe9dc225b60546d760d936f93731ce8ce495431f9937020709)
(pk 9 28 0x4d8a47ec7390f9d2e9ae7efb457695d1bdd3e3f4d8c68ecae3266137b826e48f11daee9629da74d6fd87efde9d8977294b3eff651487c64ae02a563bcc32fd8f6373ce7f4d07b455d85c3f0c63692a4c0a499fbb5195c7eceb46ce71e68b764eccbe23f6093292aec0c320d80d6f6d8716697749fe52ca19b3e272a814371f0c3e6092cfb13c4fdacfe280bffa3506e913acfbb40a973f78e59f3f7363d0758ee4fd83de749498173f3adde63bea3ca3292a5e4c6f6da6d063f17414319b98fe60712aefb4620749b1dfb0e71d4ac80b9487a0f70abd0b680bc9ddb9ceb2aca259098ce95bf3d0fd80c0ac4b5c3380e6e4d84a5018239366106bb9a90955d98ae635d936379374926562b83f26468ec7e6f6de25094b80ccfb4339980d47393104a6c8f5dff9271dde676ac864186ed5e66f664cae3174704aa2ba43d7980d06622b02e39b49af14090b8ade671c931f3b5987ec407f303d9b0287cdc0f999bab864ac1be6c794cd76809db262b86c610366e0fabd376f4181dcf861c7199f2b5203df4f))
(br 234
(pk 8 25 0x3855d6b8da3e6dc14062b03a0dd25bb140739e6f3665ed0127ecce787b8e2ec272e28da3577ef05c8fe7abd70994a209ff3fc4f3d49836f6892b8ab8ced701936e9070ae0e5619abdf80a3d07ac50ecedb7015ecba46d1845663e62bfc984658a0f57a6c6d114cd3bbd9512c79882d01dd2d14677c32fd8edbb4a04dbb9e26e381dafe55945e65723c5c576139eff80a62573f4f199fb182398a6ceb51cc8c47a030e984047ed074187f2d15649db1a1fdfbcc7bd7e5f99c0e6e921bf9a0c7eae19f64322336dd8da46368a8db713299c759)
(br 212
(br 166
(pk 8 27 0x12e3a4066c333230abf1d7eed02863becfd99a8e7b0399257d5010287d7e2f930cf9d81cfdafd5e526edb07ccd5e726e3219c708e32dd9da614b43b245e6212f26fa8c233dac5d01ff71b6d06f657e526d0ed3230afdb65211d514c525c6f64f65eed70cc7fdff1ce471798954f66618a45eaef3011ede62c5c61477418ce6c0dcb58e63995ae3d2de6276cd86349a0cfac145efa8ccdaf36d87a186fc334fb6d5c37278f84faba95d)
(br 110
(pk 9 31 0x2bae8e53b226e4dfe0e4ed7efa9b4c981ed968967cb83d07a76601523e5a675b7abf62945763e394c89db11deda71c294f9b20a13fb4b14d3276bb0f43ada6bb241a60a9f5fa029681cfc461d963a562a1977dc3f2b97ec793312ec7cf63f789367938c7bd8edeb5c3b3a2e25b75dec849163191e191369f0dc3dfe1b52f5e49f09365e80a97bba64bb136976938bb376192b0192ecc4fa6d0f149b31afcc51b40e8318d6f310f47c158db2643ae6cceebf8143dc70ec49aecdaed7d575cc74f976335e229c8eb705ea4fc689b5c2bb1e518d8af78ad6bb109f933326f9d9c8e19faadc56babf31fa4029b5f5391c4d78b69289269f1f25a25931bfc8d164fdc388a50667361f430189f7c8390f14537e31c903df22904aead7498c67ce8a0d99abdd249fb9955c2d1498ff2324daeadc8b3e4c6bf3313697a4f70931c123d7b)
(pk 9 31 0x12badce437571aedbe55a05d20b6b91442da63629fb0933682d394f814bafafef04b450eaad760cf39d4436f9a31297bfc0b5bf3d167c7c64cc1293276971f9cd1abd8c94fb2bacf76f4d19b7d2e9e9449d8fddb8f3cc8fdcda47b8da9f6381df2739c991d3597f13017715db842d2ff6c3f16d3dfcc9eafeed62e9b5afd344facf09ad75fffced63dbc30c762c2d1c997691e3a1374d1466dfb154fd9f66b28b9c3f246c8dc12c76e2577f9ca48f418dcbc7e204bdc1bb34b95412b711bec6f398ea7a923275bcced3ec7c465e4a6ff391b0f45e1ae6b725fc4c469efbb8fc41e764f100a620f71c6f12cd90e4f8a7c0cf5bdd83d17955c8b768be20cf7ec05a63e10bf7113e7884ffb8c00e8d8a869f0c8298b8fc4f11ead75dfbc3b3289c2b08bd25bfe56e319f6378c8e94fcd98f020901e188eff227622770962e8d1e936395023d11a971ae83d3fd2767c7c03e3937d2bf1f6a51a17b287b3d7b)))
(br 91
(pk 8 26 0x1ef4f0255d5e862bb30180a3d15e9e5b8f44e86a71795e6c9dfb407bf19a4db62f0f41d89ca432aeb217a5be61bafddaf315d9958b252f65f8fd998d198e81d83a4c4fed405ec8ac3ebf066ed1789aba9eaee10cdf56559199db2607158f2dd8fb1fb53cd8adec273ac8deca357eb72be28aff2038ac5fe67b18ae2b978ac635fd5d4ef77d47e31944fabdca20acc74ef5b8477934059b84caf65642fb78294f78bedeeb773eec3a4f25272fef625accca093d89c56aa2cc089e52269ed76f7139441e0ee3a3e279ecaff22182e282b572c9ae7737dec8143d2cba65715aecd63ec4cdf3ec9c7dd38e9d6f7339b14edf358db26f70f41edae3ed48d75e2c877009079b68939268c57f90ad373b88e04779d62bf6629194637996d)
(br 80
(pk 9 30 0x156190f99a78eb5959f3f6d15fc98abe913de2ba2ee4dde14ba4ef71c9a055eed213ccc6f17bb4668d4e1f931d7bacf9ef8681ff0daa40b71e4dd2075f9a678c0a5afa836809d3b3a9c45198fa0d3e27c63064c69e6b7bb8924d3b5ae3efa493779ef1bed249f19d37e0a49949f98e05e797631db988b7fbd1dc6d27c0a3fcad4a9d6e37f90c58ecd547ec7ed645ef7297f85e9f360ff989b27ba622bdc3e651abf296389eab788fb13cc686ba3ece52e87f243813c49e6b7ec62c6f499f2a5189ec723e97b127daa7394edfa9dbd2e9836b75bc7e077cbcd5c931f8c28d2bafdda5925c5fab9283b4b5d29e31861fa18289fa28ae5e8da34559e326f340bf60dacc614694e390d67de148dc7526c77987cb3ef1cf3ecf89ea7bdd0cc72bb6c4d67ffc01e6d01969c918bcc4aa78c9be4078d1591bc718be97b0c2294f43337d801)
(pk 8 22 0x18f06e6d8af35aef90264e19cd1a6b08fc7dc759f7be19439713e4e43798a2ef14f8c60dfdeb7359defda3556036937bca2559b98fe614fccb53ce73153c8dec89c52ed2887afd80bbe5f9173f3b57ec7078e87c635b8acf93edcebf37798c8fd938757ec7799441f0ecf84e1e98e270935a34fd93f9e036fb1f69ef94bb9ef1650ae9e2f7d56f7687a0f76fa47ca3196f965ce27159949ee97b)))))))
(br 122
(br 123
(pk 9 24 0x4fbcc5615a90798b4f73dfe06d2b316ff46d8f0f47fc4235a1115b113d06a9ba48a13d9f089e6b292757faa9062c8f9543d7d80dab88ad8e28dd268dc3148934f80d00a79bc24f2ccc9e835fac89ea44f3da8eab584450f4c5c8ccc7a1d9d015bcaa0fc9310b4a92eb878ce4c66561bf68334fed9cd3c7e5087fcd5c594321c6c8dc02bb88a49878c5ecb38d70648be6432b164de1588bd2165f7da2979a7e385c5ce37bad5ae7158781e522673171229ebb46c07278eb22b2a113fe231d3c7e8044f1f74d42945aeb34e09f0f02a92cb9c7e1b5714ee53b31f777da1714fe30df1e6695adb22627b418ae56ed0ac3d8e0acc87eacc7ae2c73ee9e1895b66630a1b9e27cdd8f5391b590ddec59ad7391b63bb6840f333ad420d9d5d237b9df6293f164529e27cece707a8ee7aa6c7bc435ca9baffc368abb627f153d08aeb3363a36a77f939bd1648d9f9b)
(br 139
(pk 7 19 0x1e578b34dd75ce92d21bd6b1e5ae1ed1158c67b1f64a77c986693db2b4daf34f68c6caabf1855af37b5d94afdb6b259cf28c666199318b4f1edf25614990cf998672e6c0f29b8f575df22b49a6c669e35c9644f78ea3427acc9938b267feed)
(br 161
(pk 1 0 0x57)
(br 151
(pk 7 23 0x5f8a06dd607cbb5b5a255312bae932882ba7bee4bb58f0263a626b24f17a0cae2c82bb489d500a529cfc664f4f82659ff0948825da3f7d46f25b1eff399d1f767cfab8f9c626d0c73596a38cd4e4462ce8452ebb312c99d93e3a95f21bb2cda037965e831298fa71d0da35fb4a729fb43c3a92561dc704494772d9a6c9cccd8ef6509537373ffc339d955da4f27)
(pk 9 25 0xab0cdcba6ed17a8051a229c4aa750967bcbb26d3db95092506ab1b62b9c5239e2f593a6a36a4da3f11b597cace83158ce09319d4267b9710c9e2a7239f9176eb9b47ec4622c97910cd64e82f591cb31599617910286714e60313a5c794c5662b25b112ce8962f0eb35214a5cf686f94a0359c568393db198cd641222a5c4e3a9324d4d3ade8d98a840aad149108b0c4cf8e8de31550659b4d7682a37a02ed56b30493c9a8d17a512e55b66dc30cd3b9c8d91236c58cd3c6f76c90676cac0933afd5ca72365928fd4636f19c9e7b65ab71c434a13293b52e457e309c8e2c7398ac6f1d4987819ab8bc2b8e93659ec13ad2b52d7ee5da4ef3d07872cd6b94526c525ab51b4ee332f73c30e22f28ab5e252836398b9dda9ed848dd098e73145c83cef7d98e4e9474d9ff)))))
(br 117
(br 151
(br 167
(pk 7 21 0x6d8f2b1632cb0f4967b0366d0c91f3b253a7f8e375cb5e1d72b48db6c55d7402d111f39d49eb8a9ce77ee251ae3b51c6c7b2e39a2379af773c9eff6da0151f7a0ba643666a5bdc956b9cfa988eb44a3d3dd3c37ed3d910e863b6228fcf6c5d19cc3a47b58c5a6835cd622f683775d4cc5f9e1de7cbfa7cb94eed54d765c44d0f49dbddc4967df31c7)
(pk 9 28 0x57dba1129aca32e0f2844b090d82297a1276d939c449f2b9d18862ba3a2767eb7e8bee24c8c6c478edd8fcda5d27d6e269a20d9bacf8baef2cf762b9962ef949d3832c4e2c7ea749f186e3687f6ee37c8c87fb60a04e686d6dbe41b284d34dcbc7ff3e450cc196711989ffbe4a4f05aa995edf8e0498f26049f99c375bdf2a766a0ccbbb2e98ec445178fcc23df2d2647a85ced6b8cb349e83178ce17dbaa6c71b9581b6db1cc7e988f628373b178c55c6702ac9421b5747e7be9d1b284bccbdb7d4f79f5697279b9246e743ab228e38f4377cbddc488a4ec633dcc5c7a0f69db6728c4990dd64f7bb3fd1e35f3ec462330632c24bc31cb11f672ca0c9dbdc455d32d8f02638cb35676dc99422f495fcbadb0272cb28da4c1b53dae658dce91dd9656f62a6ba6f440e3cea6c83c5d6bad0f4443afd9de11b3e7d943e2508cf89f933c51e54cef8049e121b4748cb261ed))
(br 163
(pk 9 30 0xfa8456f1face19a98f2ede58dbfa93b41bcd6f49f733b19cc5818f2de76e17ed8ce121f2e76b5100c320941bfd677b8e26b7d7319799dbd8bb6ddbc9da5c4a06255d66a0de662cda7c8ab551f80d760b8dab3fc9ce8f402a174c6f6f2cf4ea3a5de61e98acecf97bfdcc591417fc80dce550dac5b985dae263df2a6117e4f92f4023cf17dcc52ac795cf369a68228fc5e83f91e8d962d18f356acfb35063f196e233bc4b2dbc5050ce375d9caf64615aeff27beb956df34d2cba6154a985c9e0a1f9c46d6f80ab898c7dae80a3d66b32a6f92b2ec2ad08cc668d3e30a0c5547a9d6f31942fac5fda048d67e2de9c4ffbae84d0fcbfe42e914cea984a46ba0499d6f11d9cfb19efff89426db8176c0908befe67c87e455bddaa9813d312e68cece337312ed857ccdc267cad5c7bddb89155ae4ed067ba9c4cf8bbf9b39a68b4dbd008ac064f142a2d63fdacc99a6ca011692e22b0f7ea1712a6d07bbe255dd4c5daa626954b4c599dafe19c155a4f6f9459804a9d451899f0993c649d8afcf1c3ca6d92ebaaef90ae45b67ecd1580aa2bb4b)
(pk 8 34 0x167c77c974f693114d90973888fdcec1b39b716dafd7692edcb2cbdc2f3723c647b4b8187b4aa9bfcbb2050997140945c48629e54669a2f466ce1d6bb5fa517bd9712227309a9c6e7b492cc9974151f566493051142623ff40acf8e3f712735f9ecbacb1ba498c711663bb3065ee0cbb335f9581b19d1dc6b2319adea27eaf705d4eb73dc239252e73f2c70904fcd9a2b5fb6d5c933346dbd3dafc7139a7732cc25d2a68c30829679263ab8cc7a4bf1259d7131f1e2b8d719fb88d2ef3229960e277c72cbcd3b067fc33bb2cc9865ec35c53e3a76f372016ce6e36893193ade6bfc72b00915aeab81cf6bb0f4b2ed1983df0cc678e2de6eb2f71156e65d3997da574662c64e5069274cb1bf766db71199f374b4d354ee98fd98c606c26cecd2ce45039b656bf4b)))
(br 167
(br 97
(pk 8 28 0x7c57158dcc5ca901ff51d028cef4d8a55afb14bd9d6291ba6c6d53abdfe0b80d8f15e302eadc71194aeeade788f9c3efdc9ca7294089dcec6d27dfeaf639f59bed3b4528d36a73db1ecf95323f14b52c54ee0bbfd4ee78e24efdebb356273c66c4abb29ed3b5d6924dbc5444b02291572da7691ad016f8ab537c676b8cd64613c714bdcb925ee4b2b93ec7579ec3d157ec4a15af0fb926c947bad1907df64b18f228c4d2d7271b5fe4fa013aabcb7a6ca20d9975e23a7118dfb4b3beaf656c926e3b936eb1d69b1ea065c37521d6ff5d571557fe70ce38fb1aecfab5c8676e5fb59)
(br 102
(pk 8 24 0xdfa48914b950daa9b113c4497bd1bc054a7373855ac368cc909eafbe312725ca48df62a657377ec2a7bc229456328ee70a7b34126ebb86e5e237db904ab36b9a63adcaed27cff7d97f048285fee7ec4f9a6b3d3d02ba25cd6d3706d7e1359ca44645daae3ef9f5d73f6bb21588b7c6f29d8a2bcba525dcc57bae6b7b8bb24e20e4aab8bac4a2e3551f62ab7836a39546e54c88f8eda99eec4fcdf3ec9f8e7b2fe110e64413fadfc6d08eda5cdc4e2cbd86e22439cb9f75e191bd8f0fba6e784c4e1ae7ec95ce9f13f4e66fb9adb258e0dcaee14054e62c754ddb2e2362542f72574c26817392efbff1f60491559b)
(pk 9 34 0x14f7aa767d3caafc45c2d15777183b9c89ebb238896d3437cd1766b9be37af53a946cf6494bd8f2a663124da1f5940c985e05551e2a58f0f5d3091ef0566afc3d0182431d4ecee780f5bf2f6f7bbd9134960b8e46f4a134887c0f4ab4d0dc9f0531e0fa58d8a4549659c7a5e34d25c4d3b1d29f37a9eff2a92c3e37bed5c0f99630a9932aa5b7601b7cfb1c4c5b8dfe37974aecd13c546e030f89c172a8ba446db780b67cf79fb10c6f6113ec956f119f674a7cb8fb804e9b59d44f3788f9c6f91f713f1f3612d6437f127c6f40bfc4a7d43d19d9a32b23afc475f122f51dd674ee4b491b89446847b80a065ca9a6deea42725e6c239b117d8ad880a9b1f1ee979e9a63b2094954c9f05a779d714f7114f2842e11bd9f60b8de753bc9f3dd3d5efd88caa62f363763c68cdb13aabd8a23ae96e7d3e628f8de77d9f24dc678965dcf9fb1935e391b689361b74b149fce59f638ef3acfb59f2493b9c44960b9498e33e25fab05930971d5627d5e9e6db10fb93349df1c947b965b4cd9b6636e20cc9aa83f8a0b47e7b26e9c937253a582e44c563d351)))
(br 190
(pk 0 0 0x0)
(br 116
(pk 2 2 0x7dee4b)
(br 120
(pk 5 13 0x5f91397388a368adc6ed294b8149b29464b)
(br 113
(pk 8 35 0x1365532275bbdc1b74d4e9dce6df1ba043e3ab38cb33375acd2b7cc451594e3aa43117acc19671e876fc3a0a294b07f5aae192a12aec98a77b4195fa432529b316735bbdc56d9f2dec86fc6e980c467e8318f99371dc45118f59a2b74fc875f265b9d98b6c272a3f3e7cdf5593e735be5ae5e4b0f6b23d0277b916728ee22afdec74f952b76f96f9b74d063f7183bad17beaf646e1e92cbb448c6051ee4dda6126c649ef3258145292b78fd5cef49be4241f00cbd1dc1e83498a6fc308cb5fbda317ba6faac83e9d85f9a4f6fbb496e9bb)
(pk 8 31 0xafbf5e2b3172c940ae7409658e5e53989cdfe7c6e9aef3499c92e1498cb8066263a934c4e63b5a7864aff9185642adf1398956aa63e68ed68cd39311350613289289eb60431df35bc6c50eac9bf1dc59cd2bd44df464795f022cba87afd8c45929af6f87ae9730a96717164a4e4bc15979315aab624f6fa36267c562fb5cb2514b9d43dd48ed6944b28d428d53928596f93ca45f5af7689384ee6479a69340b1773cd8dfe9bf7b1c975263f4b19d97e2cafe4cd3af259fb66a6cc43d7693c3a0a571784fbcc4f7e319a66232ed4defbec71217a973afc1ef6813f62a72c72b814aa3ad140e7bd2cdf369364bcd2b6eccb1ebb42413d4f13cc65934d022ce2a366b0cfbd8e55cdfe11d01a8e55ad46a84923727949c92c8f3dbedda2a931b43d1f))))))))))
(br 161
(br 127
(pk 9 27 0x3a656aba7a8e731f2b619473edf60f01c32a8de730ffe453d6f3b11895a3e4ee91eec4ae5636d890d5cfb2dcac626f4982fd904f1307a9f1c16e9778dfdb41ac8aec76fd78c49ea395a2b865f8180eb23ae44f00cfb49b17dee7b387da9c56ae339edaaf94773bc6d5782def2459d74075f8fa1a0d8a77853051b5f29315aa68ee6e6f94e1f59dd18b1cae56acb9ef170803ad721ca78ee3c4f5153b74ef6515af7570597829be40a32abb55740056bb145d3c5f6c5d2af1de5ee1638f4788ebec2e1d3de92ae5959c53fc8da1e81c575d370dcc22bbe5aa7b185075e114278e4315f7cc58de36a4f3e5f958a7432cb743dc7bd91b456036f8b24ef762e97ec1e81e915b60b9f6dd7c9ccb631bcf972931bafc02a38359c7c27e7dcec7e01416c71f7b22b3a05aff4e1b8613df7eb38f98a0d64596398c317d9f)
(br 122
(pk 8 29 0x732a9755a63e6815b6e963d2682bf20ab8c42ca20d29c7e8313b1e72bf49b6c1b46ac8ddf23a089db38de316e88c901c8a8dab5e23eae0a771d2784fad77b84adb3e46d7e8d5aeb20f4cdad550b2aa614922ff0148245d2fb164fbdd32cda059bc4e46c3a7dfbcef4956b75d24f1b4aee4575689fce5ae3d73e5550b9967c299ec7a07984aa115f63ed3cc527d698e2a83ac8eb2ab14ef3ed8e5750c1df1f32c167a6671ca832c751cd3455ce3a30aa9744d288dcdf20d6b9cba511b8eceeb39072cdff6450e3c6cdf369a2e659e01189cce251e0cd10f5c809625146c1b3965c90ed9f865f989ecac13b92f)
(br 117
(pk 8 29 0x12a70386d19a08ec5c168041be9bdcf783a5a12836e205d38457bc7184136e1eb1c466d3dd56230515dca63e58cd09969533f083298f5ec0607ab4c98b7b2c415c8a0bc7a4cfb65b98074767c82747b8cc1c932cdc57539ca32cb06c776c2bb1c25ee06858c2f6474c25b6f646f96b3e05a086d4e1b83905ec06336737c13ad18e591e923ab3acfb929d8e560ac1b57bf2fc8c26033941bdc1630b6d647b2aecb59f1915a6565ee2b2f)
(pk 9 36 0x1cec5db6df0a6c412937b9c81d06734771157ef631d8b6cb28dd2cd0f5530295c35b4ed694567c0a0b9cd244e4ec0e6e13d8a669c55f2bb9d6f954674775b91653e6a4ce646b5c7b0737cb78ea8eb389e0b751a732760b88a4cdc1bbe564676c03a12b5eedf11395715a82afd2104defce5d23d031ab81ece456a845c741aa6398c2c44102d6ade7338b7b24ecef53a5a5149be58eb5c06e9b543d18506a9988c848f9ce6d1c4fc8de1e9d5265141048ab174908c36091147ecd6e944fb0189d06a718455ec8cd9daac73982eb3ea9814c6bc3a5d5ae07191b4a2a98158e563f674fe4e662096db7d67c3d68a36aa796232f01f0d7dbe43ec360dba5085c498fe6b458ec79c8a746fd8fb923f7cf07dde0ac10f1428f7c0b9f6c4cd590ef0daf20cbc14e455fb6dcf8fbd91f9c9d6fbe4df8331578becf8926595ec5c868a88dc17ed8f3983ccb2c912497b3567c63c1f64319d718beac0e68e3ba55e59df00dbeb3ecd3118473f72ca75cb39d31292751539111fad0b))))
(br 105
(br 137
(pk 8 31 0x3902e85268113814f6f65da591fe3682e7da32cab4aa2f29c6db3ba58f661799094bcd6a994e58743ab266b323098de65958cccbb45d996ca4fa75c4dcf71bc40e36ad759c1339e6f7ec64e494170dfda09cee53ac996cd1e8ca5689b9e4a3edae488a98246d76d70ddb791c6d11d38261e6a99a7c0f06f09cf3b8e7ae9560100cdb6b7796f06d122935fd5fe271bc0999a9d1bf63c4c964a5cf1fb2f1bda2277fbd924f6bb2176b525c94e6e509de463d0d75a1340246d9a9ceb29c3446e62f3bc8f0f44eff558fd8cca51ba86594171def13a8bdf623cd127d4e8d25fedb3282e2b19dd0bced230189d4eaa59079ca1b2ca46c6c79fb1e47572a89d56669dee13710e84fdcb4f1dd19fb250bd9e2e77daed2b13755a527db9ebba360f789e24e3f498ed9f)
(br 122
(pk 9 32 0x2512c32b9ec9e22495921d38954895de1b4a4c6b48d9595a7d87869beffcc79bca1c70ca84cdda36830b3445fa9a6031394b96d3a86bc6b4aa01e7a3aad7371a13de07f56595b4e64cb15916e25a25bfd9804a165bd8fafb3267f8f453993a88a2b38b50b2c4ebb83c91cef7d88165aa9b71c2f4dc9e1bce255528fb0362c89b8cc4bc6b471796e76bb8dc6d1652be49e2f808d18d8ac37d3bb44e4f194ee4a5d993040655c6e4fb9ea73bcc64a4dbd07a92c99d9d5d2dd08a51665c630cab0f76c1fe55321ee38b48da4f39a4c10ca4bec4e376d8658ba52e229990e364922c7d9c38b659f2bb788141665a77789ecc8693e7d5646d6d8266e27258265b991a3d2b6ce27d0c8f13c931d5a9ee963dda973a3ec6dc9158db9262e9132b55c3d1f662e6032f1f7fe9353b959f)
(br 117
(br 163
(pk 8 26 0x533d974b20d029aae8ab4baa9836edce50ab848f5aa734c177fb148f2798b099f7f2569f8a3d0cb87e3d390daad35ae14b5ac8f3144dee72048f493767ba48695aab3455bec9e27d424e43d570a60d3dbeca1728263ca72a5c6d14caefabdc0a565e5d9b8ae56b59b1892a12b9cb58651ecd142db2f068999a5650ef4c50324b32ed53c77ecf77895576134b91f8f0f6cecf8e46ba13eca1572ab99ee3df45acb275aa6789593e7505cb3ffe099b1866fde3ca1e780d7f8abcf13628cdf5e84e7a7cde99baa5c66f702ea943da3daef8f5a0bdee664d788cdca4587ae12caa67d8ad5d198a3bc122aa7d5e9f5be47a4589f5731fc22bfb233c70ab26fd731cd8c7ecbd42178598f7650bda5)
(pk 8 29 0x23023eefa6a8abbe39973b2cb9c7e2cbe4e81d4f8e8c64b3ee25bcc204fcd682cd9d1ae80b47b61f31b0b2b11a4dce321ebd822d1d6dd816e66391b201a1463f73b5e585924c5616bb73954672e483abbc17263812655c23cb3731c0a6c603027b4cb02426e5eef64610af6d762a85bb4bc2f0d74292163632c95d8e139729d2e5d8bd27772134ba49ecc98e0a0b1f38e051973b1154cb2e9bb72defcf83753a3b3e5ddee7ef1e2eb3412931b4239685bd954c56716572cfb16e7cd34642f72130644e0bb598bb6605e852e1fb76ae979a2c7571b1a5))
(br 167
(pk 9 26 0x34523eb2b1bc455bcae32fdba433674bbb5427f827d28c0b48c0a2bc70f61a4f05c7c0d19cf6594b8f46f4e426fde3c72789185aa6ed29b3e1965fe262463630ac1a82937b0becee904e1657029acba373125098f767b9c7ce40d0b8eb08ee89d7778a087ce417e788c261eb841e9139a99ba572328437441e8efe7c4e47b858afaee79cb448d64466205148f8edd817c7813ed3135d705c75183d3c5483d590dac7a5b5314ddcc56254c2e3e7fa5d6715aa8c6bc372f11b3e73e9759c06bbdc23d6eb453dcc971888a37bba6cb63d67c4e4f375fb075972acd35dbfc9e55621a6e989cf9defa869cb6b98dceb59f74cfdb1e6d1bc1ac365dba37956484e260184e1ae4ae45963f7380d8f139cc9f2c93cfd88e4acfb7447ee76f3f5306265cea1311467b6f46f19c525c9722e74478e788aee47eed25c9c92aa390b1b9bb96c792e7417fbbf61325ecfb1ebc724eea46d5ae699cc5bc36482cba553ac46092e2031db902f4805659b54ee150a0aa6e97f834de8ea4a788dc967cde49f71fad)
(br 172
(pk 9 25 0xc4ef0d3d437c56bb440f0b9c88a3e22970898a50be4a0967c174113a4d7aa67f9495d24c504731f7b88a9d18743f3b9260d2331497383c52447b1f07d5c0ddd27a2627d9b532a61739f8217b9f4109abc3e4f82fa2233b421d3cb46af1297a09de0491b107ba8c44f8f8bd5f8f2cf88c895c1cd1e584c5e95647bc44e036898b857763e5c3ae473754163f3c0723bcb17988731f0d1141590eb76b3e8d1382ee963deefdbb432cc65cf7224baaa48a162cb0d09b58d6a46f00dc84f67d8e3a35a7763dfe751adee63d35d8cbf9130886c23cb693ec7468454a48a5c82662cb7ec6389d9f2ecaa75182f39509ea77a9c7e271d2deb396308ac1e407b5677486d3962c732ecf84ebc09aa8344e0332ce977c739496aabe0874b270aaa4b45f573a85772b834cd2c911fad)
(pk 8 25 0x18e78a489e09012f55b59542f72a71d0ea3cb12ed67ba32ee69d7b1c610fdd791b959167cb29fe47e81668bdce450c9c9581ca72deb3a071caa2f19835a2329c06b2442d8dcedef5ae7d5e8281668fdcfaa46b1e4c34d17ace3234d37018a77ec8b6380cd3823151911ac479fad526394a501a46e9abc1e378e9542682c7ada105e228ad1b57cb806c44e4789a22f7038ab05aa4a9370b9847045629c77d99bd23f63d08eba9189c899f68c4e1e8ca4cd767c2c989186152a71b9cf93b89b7a44560301f3d5527b9a29826286d68c5c98e32fb0379dd21e8fba11f))))))
(br 91
(br 114
(br 127
(pk 9 26 0x1055d06f954eb57f0dc65f3eca5a192b5d8754e09578c87a0b49eb5c324b7f4094574571bbc4eabf93c2ff652d159de05d4ca2bb6243af62782cef7d857f13de9e8ee2f1d3bda2aedc651629ee4c9327024f787a7e369ec80cbd7e1e57cb6ece5aef6569b95e74c8e410b3b5995e2f8d5d875c6e17681704acdd191c447da2f128e277aed3c74a9e289e4c8d3db74646f5bbed48cc64f631ace1451a758b0387a2f6eb9e52ad3b42c77fd71bcaeb273e3f74d7f1d3a3b32feae2b8f4b214879afb40eeb3ef4e765ae4aa60c824e62afed52909d3dc674cafee4f8adda0e3dd3dbaadf10567d7453d0c0043d7d84e132f9b1764d50dd4b1749aec062b40afd3c51590771a2b3c229d74640e2f15bd87b9b1598d369ee785b551412b5dc2c7ac2e34317bb57ed50cbd8c651c1c8b830ce6cba28b7101917264def81c4e2eea8c7530e859c38a2c998aca6021d49a6cf7f28f)
(br 117
(pk 8 25 0x198c584b6cf1cd57356ecf6c506bf15d5bf5c03cb0d61a47aecaddf288c6b22b8b25f2618b627118b37febe28d633c581188580662b34a1582b5762cb03afc7e960be0cb24b33244967419d2fc163f25ade1317b2c0e66faf04a7316bf6f4fb70afef154c16099224574fa0c62cc5b746d7e62910950a305f06372bf682bdfc6dd115b35cf35b1e8315ccf7a6c88de3db674c79df6e1df71e2c48351bad354ae1e86f8bbb43c4799abb2b8254c9607f69532b3d96b83d8f3e2ddde35f8bdcd54fb9f4268aed5a2b2f9b)
(pk 8 29 0x394d81c7ecb6ea0d7e662d2336238b1eed374de4f8f6164f73ef89aa3a34e715e07615ae7a870bda8e1a0b13408cd5ce14fb9101df2718938470b10d46dbec51ac1c56bf7b54cae0b31599d327f7ad19aa4b2bf768c9ed029b93175c6e7d265c4cda1404165272a776b158f1586b9ac325e53a5912bc2b5f95e7203468ad495177a371f7058b1accab47b811f85962f9c2eebd4ace2bf941996dc4f6572973e0f1587a8d1b92a0e6cf74b0e45336ccaeb7418fd7e2b25a34886606c162c2dda74268f7c2669b1fb7d26dd2b5b26fe2afe4d9140278d09f6274601aa4c4bf57aa6ed41998f6c77cba6ea53dcba4d0c68d271889f9eb5267b9d75)))
(br 108
(br 102
(br 203
(pk 8 31 0x1bd823792ddacb2e266275f9487c329de9ebf1bcf666b3658177c5c4aca133a38cf71016ec35cdf0310f456c82032d80a71230d70da34030e23ecb5d8bd067b2d98a51193797f234d1982b85fe31ba72e3652e13b33984c3e824679d009079b5d96c957e029d31e73b48f743781b32828c64a3a9772af10436462f0a7367b331b44e73ba87636ed4b80d76318ccea71dd9edc2b21b5fec4bb199b414572901be4cb7b0f814578dafedc821f4d87b6c33ff3daee513bd3cb75fd7868ca51ca29e27f44e10d81b8d8d39706d4f759ff4edd57fd)
(br 189
(pk 7 19 0x64c97acebf53ab8da59006676c71258a72ccd5e197f20a16578bac5f27940f33279bc758244fb4c9426319feca25db37bbe3ac134e0f20dec59fdeb61d61a357cd88c65fbba0495c16bf2903d180cccc52e19db03f540f4f178699798a09de9b7395c0dd0ff9be82270380d0775c71998bdda16f9af1d0d)
(br 110
(pk 6 12 0x37decef7386a1964cc27313360d75ddf4e826af36bba8e4dc34b8ba748d577f566ac45d3e2fda6fa778a32e34e1ff8a2975dc35cc5049bf9af)
(pk 9 39 0x7395f2ef909dc9be3e621a5f87996710c9d03b7bfb406d480ddaaf315f99b6ca606a8416aa0f56a85bfc355ff51d7b280a0c4e1f68ab7ab48cea77c8dae33940695dddb8973795df2b79198ca394cff096d8a56c47f4b38394f0c64af288cac8aebf4b0a70d236eb7ceb0f8249125bcb165981a35c3579182d8857860f25652fdf464162b18b30363e2cc119b28cc8b6e9fe16a4977d3a196abea460f315720c576fda2dc1eae3a9d03d947132fe46206f2c6c61a0796cae8621dbdfbeac656fbe40786dbab68ca94b7dd02c566657d50da6604868d397435fb54ae5309f36ac82ae8435d57250fb2df55ebf2bccb32b231b72fc0d37998581e6faca90ae1a0b18cbc0d463319fad1236e1a5c3e5782daaa2453f231319987c349707c3577593e596626665388b24b9bc1c82325941bea5c3e75ec0690622e51c36cda186130f94a34da5426ab4f7c0d80135414053a43758fab04c36b60341dbe2db13dfbd1755c741e17ab21582b89e70ba0dc36614ebb0fe8ca06c3332c9ec57b71ef54867b0f0010141ad3167e9b89d665dbd101fbe94dfaf9b))))
(br 110
(pk 9 29 0x13f7675bfc8f3a3f39aeee70147cbf9c4fa8c0734c3d78df8bf9c77c3a442b2eebc342887d3eca659ee6c6652db0280d06f94d9b64734226525be58875f4caae25db8ea4db9d765d9418acdaf9233daddacea13365da37a3ae277382633bd14fc94767f441cdc30e235c652234ca25c435c9fbf90c3c59358de82f9af0def19719447c307abc8d2ec4f911430305666caf923415fd6efa3e3283ceabf9ad5e2b23418a2c4a1df8bfc35b9a6057bd5c65194886e88cc0e0341b6c7fcd9b6ff597d56e1efd28ff2328683e19bf83c5e831fbb56ef9259116536e6158eab918af2e00d9a5d881e32ed8cc8e68faae9b03a0df2931640c7619b18c5853becd041e259d1fafdce4bfc8747cd6191765fee9be5f51df5ebad14d30f95c2bb728f7ffa399767340f0d6d3fa711941f664433fb0c4f8ba1233866db2a4d96269cc5932abddaa276878cdec08a933958cc34df078f85e9d9be7c1f8d)
(br 93
(pk 6 20 0x13fd18cfdb416508a55f8ac2fcb2d9cc59251115a013a114b4d8b2ea4127f9c0dd51abb70bc97e2af23)
(br 166
(pk 8 24 0x15952e1f7fc584ecdfc1a3aa1a3cbf9630ec5111e58c47b560509a05b2e9f1cc9774d45f4056523c1b611b7d353dbc2a8359a80b8dce83611143bf98cff21a7cd5d9f7624732b6f8919a0d36a6df26b254173b895f977bf5e28bea1a30f42d20761d9db03ecf4faee27f849b2710d3f967c5d3a5ad140a21aed3666bf0592a7efe5126d964d889316bf0f41a0b1bd2d68a05dc405078f72e7d36ae9ec82d319e19c75478fd9486f632938c67f0a9ca291c3688f7b19a91d954ef795da628d7e897f66ee8a70785adf708dadb398e9eadc668a512fd12e6bfd5e1ebbd0d75ecbb49b6b5fa025272191f3986b8c7e40e4b12cda32c11d77ced29036cfe8936674fecb8a27cb7d3e3883444ff6516325dab19601b09b63d26d050ceab7afcc734cb336d8ef3acd4d945f6bf9f)
(br 94
(pk 8 29 0x1368c35d7e82fa865e521f28f36d50f57ecd25d4475461ae3ac6c714114787beddd116f0c8c6f7c8e21aedd46d6c93721b70f44d15123dc21ae8d868a2fa562ba5d26dd218695504a43e25d45990fea369b21ef898a3c333392db84433de896dc6728ded835ac4dc3159f569721b3709b4c6ce6441172f06b7ffc2b35afc8c965227288e282556ea6c3e1e15c970d1b3982342668d8f666d60776845443d669cc1e139b3d95243973d94026b03afc6c85a37be1f0370422e4669bfbcf82fff23114a1486a6c35df24a4639cbb45f4d60faf)
(pk 9 29 0x36328a79b86664d9986d740dc98c5ec36858ccca136f7ecc335407a36bbdabf0f57f5bb692983eb3638c376a4d6eba2717a5afa467252054f882ca1a5b85877949c86dbe4665cdd13b5bebf0587a7b3939c45bee9b9a4694d53336cd1b496075fbb5ef2e9aa53028ddf51de357cfa909c8f4a0379f7500552ef390989c6ad1e2e868534a73b01867b64daba22a90cce6c12651d06d6e75814964a528243729f188daf9117674992d0607e99a28c0d0bbb0a61450d757e66ed1786dc4ba6b700d88c621991d3302ea853bbc6c60f5d036d58584dbbc366e5fc98168cac6681aca4db36ac35c0d6b41058e41df46f0f4ba467ddfb08521d0b3aa6c349f07bf48ebc070efcb440dbb3301d55b62aae9887a37cb8396daceca1106b37f93ee14107bbe06b9b543a16faef5840d4982c0adf7687a464fbe99b563e57))))))
(br 102
(br 117
(br 210
(pk 8 22 0xb767a5c0eed56914c62e998976a5baa59f4e130ac0c03550eb9b66bf1ded11def559eb23d5773a2eee51ca1aae3ad6e5109a9d768b2cf28e51c36cda10396f7e970183cb3d64a104bbd4bafe86cf3ab9f51c1e59799f2cfa705332b95b2d3006f768bc54273dea4dddf76553029651b28dae329ace507bdda24f2c84c74a277c094269838cb7e4aa76be6b49773a667bbac7ab64ae13025161602407132c9780c59cb1b42b19f63d7e04a33ed38afee2b82dee9612cace8ae8eecc7d33da2b81483321c7dc3253157b41ac4e7c3b5e96c756f49f12fa651a11543df2508cf9d3f71a74f364d)
(pk 8 30 0x7e3fced9c120dbfcd66cad8172dee573decb66a58ce1312fe5be5bc1c0597390db06fa25df8ed9bbb01bfedf4105a160767c8c82d25d453bd96052ca5abb6d9780a23b3b35532a7dabf7d4b82d98624bc1b41ecd397de1f8bd5daaed02dbd532585e2666c4563315e5c667d5aceb6712b226d986c1e16c641ecd9ba7129d26fe4bb2b19fd1960c9b2cb4d12efc321967da037364b3315bed4ca70708dd0cdbc5b64f15aec0ebf2cbe9183cce0836e3c33ef9192fc9fe70389f4f07c083acdc83157f941899b996310a6cdf4dd9a6b7ba0c56bf03955da06196b6a79b1fa3672460da5d9a13159a2e1666ef8e856096683c1673046206fa15b2c260b2f3e463362fde5335f8641c5905ace2f19837b))
(br 109
(pk 8 25 0x37c1e2be3c3d544ef0d035049a698ca03590f8e85597289ea028d77187d9a46825dc33fbe584d1272b989a62f09918e8698f195a61351daa9762596321a571b456621aea706c33e66dd1d3957e1f00d2c9a0030df91b5042caa5707acedb668e9ca8351cc6bc698cccbcf4aba06994ae0782916af00edc757615c349afaa785d02e08bcae1aa392cc4640d661f2364e09e0ad995e24a09eeb84de34ccc0a2e8ba1a4b1b5977e33db1a60da38a70d0303504e67dc37606cca32b6339725cc634d477c944631348c74062f4ba50df5e1c43e056e919de4f018e89b026e03be41b5381a6456729968ccbaf410c8660b304cde4a05a7c378a6066e8f95e8333250f9d7b)
(br 137
(pk 4 13 0x19b2c969b46a84c48c74c480c2682e7)
(br 103
(pk 6 17 0xdb625e2e15db7ae982c19f6f5989e3e2c21b047f868987e5170bc7e86cfd06bfc6f4dbc43f473fd28fa9e2b0fa092e1abb6fafd777082c3d4ea1)
(br 110
(br 98
(pk 6 17 0x34c75613e9c4663dfb8695c6747198fa09f5292e1c52aed968d06f69ef7e25378fb079c820f06cd9f5de7d2fec267be63cc7fb9f5db234c7d0469a51bdce34dde5877d89)
(pk 9 26 0xde84c12cd038f28bd7e0331164c6ed7d4db5fab88cf2bb557e1e4d8bcc406699989d2fa26de5813f3f57e2b09bb45eaee620341364d332f7dce27d775719cb8d33a64d17a8e4f9de2759e6252e1e4d93ebb92ec489c759574131fbdeeb85122e26ba7cea3a917a2652c2c483c0fe7bac661ffd2686fb3cdfbb9bf8a713dcb0ef94463658eb27ceacf13dd8edfa2b7c95dcf0cf8a0917536faaa6cd5bf6d775d92c272f3465cc5976e177f766137d43ffa117c50e818a7e43f82bbaf06bafcbf037381c1e3a6537cce09b63e2f51df51965c3403fd7c9a6aed7e83312939ce8947c02b665c1ae1a51c9c973137713edb8274f9e752bcbd37c4c5f8ebe7e964bf57314d84ca41a1e3a97e3e312d9098e8342f5de1dbb8d3e706dbb92835d351d76893b2935d36a98fdef57ace7292df23283316d9f55ca452d34f9bb14898bd7706b2edcdc7bcd9bec47cfbd780e062b3319b59367403e73160466d31655e5e26f2c7c525131589158bc4dfa03be5be9b4a4d8b2a608faa26f7b))
(pk 8 36 0x18f2f154b35e66512bdcfb6cf659bb8752c52593719589c3ba75b8c2f388e7c2b0494d7a8e5153bc5a2bbf3ee1769993b0b0385667532eb828c9e2f63317b13b5965c1d6bc5a435dee0b54493b54dc266163f46c0a3262068d31e742f370d1655c4ac4a6c8d1f09b9cdd37459cb70aa60346dfe07310d63cdded23b2b719b6ca197fb1858dd6125369fb19c40dbb39dbdfa0f02fa684ecc38fbef85e83c1af7bf41))))))
(br 192
(pk 0 0 0x0)
(br 93
(pk 6 20 0x1ce75b742f3719b5b289d4e6ff27c5b7212d09d375ed5e32b9c946d57858a2b282f71953c65fa2723)
(br 90
(br 117
(pk 8 27 0x7f9b37cf967864c473d9491c0932a7ca3364b39dac9b27cbde7cbfb3ae80de7e5c4df39d11b73c3d03867c44670482d9aeb1758aa8168ce75fd674bb6c2f1e91bdfc4e7c8c0af9c2b8349b89e7e6d9af63d95c76b84d586916937d70b3e4968d8bcd64502c51eee7a311b59d51b73e32bfa9e6c5c5239b273a7caa0698bc5260519d36eb03597442ba7c9b654b52ebf91a51b24b255b02a6dd6531b88bf3d67aee3adcfc6ce7ae254e4dfef73125135afe7b2eedd925289548ff117ff1e1628ca74759ed9a577f80ccabf59c1dc563a11bad7778b648d859479cff39daa4a2b3bc5a547355d7365fce2554bb15a616d1a5de2759de3a1a336fb15dae73292cd325238f)
(pk 8 25 0x2ab147128a9c658dafeff3560d0bdad6e31e79cd5e574d9187cef738c5dd3c41e93bde6e869efa66acc7bbcc484ddab0efa0afc6df88dbe9858a6373a6ef5f84cc48f963dd6c573aee15f68e7bac3594585cefe236b62b3136e1cf9b374bc4e1f5f92d75c3cf81aa98a765fa82d7e46d58b63719bdb32c991b63c56b716c9d7e6b331ad1b74677f31e5ba77b1cfe20f49c9625db8ad8f7c936e6bf07d947ba73c4e2556291b3459496bfa5510516647e3ee4431e933d86913649496972dbfd5e824f9d))
(pk 7 22 0x22ccf94d99905b6744dc32539df19f88e7b1ecc89b61abac537f742f148766caf605ce6feeae895458bf4fa6e9459834671d62df8eb7cace074026b11393d4268186268ceba0d7d28adb843986a0594c78edc7c30eb37bafc861af117488477dc2656289e40e3cb3ba43e7cc7ed9f8a233862e8489ecaf919e29b67e43bf188280975ad98fddcd)))))))
(br 98
(br 120
(br 117
(pk 7 20 0xe79b359f678fd1fafdda7595332c6507c4262b3db331e9d5a26d19cd2ec5333584e8456990f0de0cf17d0b0dcbc4dd08ea58cd3693178c896750633fab2285a69b6a92c66c74d9d7e23278b5b112ec5622f0388d2c66c75bd644b3ab763ccec4b8225989918f68c60ce731d1b9f328e83682933de562c9b88fb49736d9)
(br 127
(pk 9 34 0x3d4a4d8eb5d8f1c4634d82caa1847c3193e91ce1208ffc43d3afb44d62d4c07a629f46e10b874d6e1e79ab18a93058fcc53632e7c27e2e79568e23e339e466b2c62f1a676b1c9c5ae4e2c63b2134ee6995785cf5907328f053e271358f1634651d64d373c0089f78b9e2f1342769800a8e518d18a2707f9e0b82d27538ec385952675918278a34509318cc2ea669b8c5fba1cbef73e591ec68ed04656ee9a0faec66a613178e2379ccd346b9f7f28e1983b87fc6fedd078bc3d4689dec1c41e1e8bf75de24f85473adda2c6c55fc5ea771ec612a98b7bc7c26388f12b6947b3d18eb853b8e23278b06d4db9eebb53e6ec69ba51dbada57f28f8aa78f119484d8e3f3c66def059eedc0f57bbc4f944fada29a66acf64d00e8d8f46978f7c6673b52e07ef89a94563dcf098de0df84e8c2208798a9f0e2663e8da33863547ad04d04ef05ccd5bce28965367557b5477858c871130f4c52e1c4bdcefb)
(pk 8 35 0xf24c166c83be4c7e92581e3e9b1beb497a9b17138aa27f1462aa5c9dd1b5893df5089d91c9375859dfe7c016aa1fbede8ca6df678a5cb3ba3ecdf314db9898b29b259968d444b2c9ece87a09c454055e66a88ae5c2ca5ab4d678b1235d4d6f1b2261bf48ad6b7b33b1bd18975928bec338e3a8fba6cc63ef9beaf0765d1b31bf68e7d4b1c730bbf1980f1dc72966bdb14516988fc4539d63b15d452e623025422893949a6af7b629cdaceb3bd534db9e8d9f704416982dbadeaa6514d989d62683f1e05c68c50f749c3baca159adda378cbe5ba552ca0cc58f3ed361346994bc4623df6ef39ce13bb3508ccbd4dcf63c530f9debf0b8fb2c988752dc69dc4bdd768ccbdd20ba358f5b)))
(br 180
(pk 9 27 0x46fd2521beef8ab810a2537d2bea6c45bb13f21b9e6c5d591a6758130d8e0d1d46a7bbc1a70c1a2cefbbd9a971485cae6e237b138a2335453c4db99f256f988ebd99a004f17aa84cd2c6573bc57ad33bd65f6c5008e2f26e0bbcae41f1209bacf1a62fc784965532dc8b89e8618f3edf251bbed678e99c3ac2494751a0bd08fb317b13867559428302c54f8fb2855cef63f48baae8d759891b363a310bb1c8dbf02eb600205deebf2edbc7e53a84bb2d1389e0bc08c5cf50964348672ab0349ef6b5c4d965f72e3bfa58bef374a2e79642c93efb288cf3ec79431a25469f69e4685c4f93dcf78b14a20ba0ba44e979ae09766d327dbefb27bd8f6fa4bbecab2cad91cf40d34cfa25c7ac28d73ba5de2af9e04966bd2bad762a847da093dec9a1564d3ac4e7d7db15947265234e7e95cc4fbbe9713919d2fb431f8fb7b63d8afaad7e1)
(br 108
(br 102
(pk 9 28 0x7df915beadf12b2d5e43dfc702d748674962ff1c747c17859f8b231b2cdcc73e58e6f62078de6457b931288e23bdadce86970d6c73977a3632626ad43be1a37c07facb74a34e2e743410347c638e3f1ded059cc9e38949ac96dc5f2590397ffa5b51c5e8d7b9bc750c4b97390ea7c59e15716cfb1b17aa1579ea828d738953c1a1f09bdc0d6b3eab9017ddf3ec31d9b128730f359cef9445e32185677ca020725cbd64974b0e2fa7213312515781af6c4af19c703c1b360592d1c06e5b1c71099892cd6ccfa3e824df392e0d2574d50b8595540d0d7bed32e2751631341e5b46a8e367dc1c42d443b0c3781aef4a292945c8a24d9d4f94dbf631929069bd7f3925a183cbb2d3638e95e5c334a4b1bd8e652b9884c3e0f03c4ebb3d8959427be820d77246e3469beb58717781669bf637687c2677b65475576302f79f3284d7f135bd2d9f60a8e8d3793ee11d25179443d685c23afbee28c32fe9e1c58e57508e92dc2df194dcb873b94de51058ce28934749e6240351dce0b1d135bd50fd4d5942f55d93ee1091a637df5ca0b09a8ef737aec9f70b7128ac8943e82af1d0986fdf4337c35c917)
(br 165
(pk 6 15 0x59c2f8d5e3282fa9b197b40b2f31c16976f868fa264a9e195ecdc66c98adda77ace669eca6bf66255b0a61d4f57)
(br 93
(pk 6 29 0x194a2099d65a6cd61b47d7f59eb3afd36b20d35abdadaa12b84daa533659a2cc17683c595d3de7ab73ef882e7320f39f56c964f)
(br 57
(pk 8 22 0xef592bb340ef940506526b21a58cbbe7206d54166fcb88d9909fd04dbe52d15b6cb4122c9ebfaf3d9416f80c1272d55f999492ebbcb164c9beafcd0ac2dec86c4823dd7867eb7c1665c33de5557b16686265dadf9721bea082ccd7e06c1d5ecb5bb8976fb23edda7dbc13259f89b9706be83cd6e7413eb93eef947311af7d06fb0c7b3b54b29e24f942d64b6fbe863ed3bc2c3afa5b37fb4df2598a5c9f4186bf3eb13ef676a927db8864f7691fe20d32ab8fa32d67b9d73a190c7537dabf1572c574b15ff4cd89be4b31721ce6c64aeed1bd4713996aa724f430dfbe4b97595d)
(pk 9 24 0x62df40e37a08cbd9de064ae4ca4c49db300f279a3bd2c070b21db95c1d7b331dff4cd4f23b93e195d74730f8661a1c53eec0d5c4faea39e69bf0c0d228bac40043169e7abac779abb71eda6570517b06d0dda5617ef0ac74937b04a0ca462ef0adc929b90c33b9834aa778717280b9c73df41208cff41fc71de3bd3dd6b25d8572eb63d83883c072f437b1b4598249a7cef059d7762c8692eba2ca5b28fc2d2cb81c64afc713d5c4fe13107d2c4b3607d2df9364db3496cdd40d5b05cf733098ad365e6683595da2fe699d6e7be6f8e9a69b2a8bdac2f27fd0528fbb27d3d399ea8dadcb657669941b0439efa0f38661a4f9946665cd2bb901a75dd91ebf3c8ecd2deccd61d0d0f8e6c4c625eff679ee4b87c6e13660d35ee2698a272478fd3d650379c731d8234ccbbe01c9e970472ff01318f637c5acf51c725e0b3ac71fab361)))))
(br 106
(pk 0 0 0x0)
(br 93
(pk 6 23 0x134e2c7b296d05365513944d30a608698f2784dda0d4d9d5f4e6653677cfb027da3a857fad0968fee479d628f3a4c17)
(br 123
(pk 8 26 0x389bfe8d72e1bd986c989c554d05cf80c47c20f3bc270c624d91c30d1ac4f46c7bf2a91b365b6664e430b18f0ba38b951b0307b4c6626555d9167b21dfc139450f8d339e1e1322c9c5d8980e1e63e3cbae955e4f0d704d713bd7f2deabc2e455a184c4e37a6dda4de2b2846c7b478a63c2cc5e18663c71e7a8e1307835c640e0be723caa379d623dde5342bf9bd3c37a325e774d81aaa099ebce3f769b2f750d69d647bc547359c33d00b55069894b1e5cc5a6dee6cbc547232763ccb610a1237b9b213572ab1416c765d6aed3d1398f2e09f5b6f5fbdc8f33e1789f5ec673605bbccbd221a311cb8deaf3179ca4aa5793994ef2ade247beba9cf568c7c34662cab293f634f0fbe9cf93e6f2c9def12ab990d8f93)
(br 135
(pk 7 27 0x1351c8db933c751cba75236b63f1b9b247b9cad57099cd361a6b70a4cca32f1c8c26bacb3f388cad3a75aee6cbfb121d742ea1cf5abb0d09a4c9f36714095118a25a3ad3aca2d3119a69b0ce3ac8753de246dc82659135de73d1e508ef085eb1fe98ece188db9192584dc2737d52390a29e73364ef46caa47cef149a8e651f31ce536932aaed8a4796ccd282e27)
(br 87
(pk 6 18 0x50a33ad2e7789a55290f8174ab0aede2597d25ebc6e620366bf2bbe83cd62ba53168e3653e4efce3dd560d77a790d6dc227)
(br 78
(pk 7 24 0x4b7d0e54528514bbd3aba45daf0f8e4cd3c1d39fa0b46cf51bc0d684d378ab191e1f39ca1b2c96e75789f9b5fdcf35b1eb41a6c9f47c26d32b56de2551560f431d0f991ca2ed1f834ea9b78b291e933ac17)
(br 116
(pk 2 1 0x54ceb)
(br 196
(pk 4 7 0x45a3709cab08bdee1f)
(br 60
(pk 8 27 0x4a27d8e0f708940cf73dc7c6f4248d2ac2236c9616981e13724f8d907cba78b2161a655b2ce2c77393e323ade8dee1078ad94515aeb632ccdc86a8434d75e5f16854e0318fbb9e62b305b1e2f49b5119e39d5670686e5704cbd8abf4bb1ce25898e224a71bb37694e67363a84ca2c4a30d9c79d0794e6662cb73e0f1d01b90e827426672320f2b1479c62192de955c72133719bdb9f0781e569b1642c3a7e09f381ed3fb0c7d12f6cb81e6f3a8e92e5ef709b1cf61f0693d684f47)
(br 102
(br 117
(pk 8 25 0x63f43f9b5fa5c0ecb069c8c4b6c75faec33e1b69c7afb81df519371b16413625e5084c8daaca2c4169dc1b4b80d7ec711e59538d98b3694fbce3a50879c2e43e5ca755695d9568c344b80e8c5e625cfd094e1e757394406fa72d300c8ccb3a03545895daede192caa63db1663318ac4c8890c5f417f26b192b15dd3314b119c89b7b98ecf1c858d6c48e77280d421a3df7fbb08efe745745976a2ba027f7143d899998a3078c4345174d1b9719b28ae740d34c06e4b72b199b20f9b37)
(pk 9 27 0x144660d6381c9606de95cfa710d727dce096ab33b668c1e4b9bcbfddb1e131d0f8cb628f812bfb14e21ae5fc9613e1629ab3123f810d79eb9f3dca23abb0f09bfa958f470cce2a3b6463d1de2cd618fb9b2e7c96cb0199cb80f1f330d74ee75359c2b3ec21fb65a6252feb3e8e7dc71d659c23e1d9455db925df403d19b27d1f8134f84624de2bcee708e38f1a694d5aec69aad3e51c94d3e70cf14353c5505eaecc1a37b9c611568ee7df58f0987c742c7b118aebc6f3373ead28d8bd61019a6f506d3f433e954715b9f3365a6c9631fe975d88a21a07d08bc6696d6508fc941a6f0bad75e1ac97cb69d1b896e65d8f0987c9c2b83aae6e34d7fc79c2d633749ac56f674e3b9c1a9e1ded149fb9f6592c4f7e1298bb4e58e5d06c974df4ccb751d1d52c9d7f46c9746253774b9d8f09ad81bddad370a8ec74a5500d470f86b84c384e25ee9195bc3e19f558dee4741ac565))
(pk 5 14 0x26cc493e75c3628ecb857e5ff9e27cea302fa42c24e95955e1f))))))))))))))
(br 77
(br 189
(br 120
(pk 7 22 0x3dd37687a0717b2c65b98bd013192ea2bf12fba6fa909d6994cb7d3a59ca609bf0607a09b8ca652efa37a71e503a021e5e9826a504cabf18dda7d0f1788e0d64fa59e0f38cca45eb65fa596711cb8cfec307d76b33296cea098fe7026dd3e6b291ac0e6eadbeb8ca4dd1ed3996df63efe32dac970c25c3bae65bb6bc1325a39b)
(br 102
(pk 8 28 0x15fdd88344e7372da0d8313be6f0303a8e511fb6fef49e6ff4c0dbf2e2c51d0977c0ea39711d9b05c4fb625b6c798b17dcdf660d279b2370fb5d7b02c4ca22f51d187ecdfcf8949eca01a751846fd83a8c353666a44e658262b741a833f663ce3280daa0b331d5520c4fa902b2c4e5532ad825ef66d6f059b223c541896c5cfa8e6f879ce1a4dc111b588cc4e20be0c4e1936c7b96d31263cddcb2ab7d8a8c06e7c64b76b1d3dd5ee7cd6cc6633df19369a298adc6ecba98d6b6335da2f5782dac74aa37b9e4fb15be4e3da78d93335c30bd6597)
(pk 9 24 0x273119fd2ce83345993b35bb504646266b78c43c0ff4fa626b4eba5ac5512092d0d0632ed5b39994c7d0fb231509de3d20a5a0509994172512fd3a3ebedbee723431d3633e9ba0d0f71e9329e7caa25a7d919ecef1b1b9f86dd32965537d0f40da0dcf9948c267b4f1d03cd84f7d8369cfbc78e342de8d8c1a4989c339c9d5e1bfdc8694e71cd3c4d54c96c23ed55be198bdde593d82d42932a96f74171d2318ffa3a4782dce33827d8331f0dbd15d898f0d0754277944f78f2ca191edeb741ab3adbf61fbfa39b1059541a9b1370e84fa17375ecca048156e4dc189646ae5fd6483620cff774861a653dbef46dcb666e33ac4e732c9de7b02fba2b8f5363301afd3c3f6b7e473ed4c09fd6eef834df6534684754ae807465b0c57426759f61e93c8dcc1e36370b7c638f09e270c86ca3b2e2190e858929ec5e39ee72e809196c96af0a496df73b15bd337ed43040ceeb04b86194bc48c5bdd9b25dcedd27b28f1b707b555e36302ace0b93cb29b398cfdcaf9712e1995ce25b10cb61578dccdba4632ac337befbcd)))
(br 196
(br 120
(pk 8 17 0xa43f533eca9b2999c6f6bf3a6528353858828ccac7cd02cbc7b5b0f68f9c1331ddf0c738ea7c5e463be1cd8e9d4dcf84c5f2e7d296f83d8f3eb0285f36c71904c970ce357e59057e36b2c470c5ee33706dfac71d05afcfa17328f9f43e46970596d7e50c331fc619af21b28fdeff6f888c3bf52e0f3b5b26e8f8cbbe4b8e5fa1f3d9384c0d995f76c330609c30cbb4968303b35b66ee3ace7ec59e5d06167ba759)
(br 108
(pk 9 23 0x3a5be3bc2ff73f7f4e93a7d6e9d65539a347426b38a78c1aca1974ad9c7964dc318b2cf3d330b2363b2e4b2b8479369f0072f9a831a29f05c1e037684f1c4fd7a8951711a19a24accbbfa13f9aae5de586f5785afc327beec6702f352f71161f7f19c691c3225adafe343c8e5fe6bb4674f80c1a527ab04943c7ef2475d8367a25fa9768272ea16f8679a0341b98e83c0f7bc3015ec817cd571eada434f748e6fa1a5f9f3dc13fb1a05a183c065746afd2c0b036359bc61681659d9a6c1edb11df96d8fd220e6cb38586ea40b0f5fbdf88ed2ba55ddce6b15c4c1eb38772c4a9663cb92f9ae7cfae9731cee7be03f6d94fb0c2376b3b12e8a6b4b97fe719735cf8341e87368d4f3b4510ef91c9473cd73a0d85be59e18b0ddbac75b29c3b8b74ef1450d2e0fd11950d5e0f39f126d9ecc48944a5a4479bf44ca130010dad9585051b1453e19a5359fb2ab8c9f2bb9efea7fa639bed675afc1e39e592d2fcf97e32923fd8d59)
(pk 9 33 0x80b969f1fd90caa7dadb419ec160303afc0b2f2908c6426cf344fe7dfb73870fd2dfb3ba5dace2f2a9d6e7dbae727e585725fa373acaacb2a68e19cf361f2598f9725dcc17667e91b35cefd84a32fd9ec2652b5d99779633af2197ffa4f5ae07659d6dd9ae734d87d2e4ba5e88309da65cefdbd96dace0739a181416bf02ca5012ab35ce463f76739b311897e9788f2c969b0f961975d1ecfd2959c6e5febc26bb83c5ecb02afc1add68b341605e192ce675b9d361f7798eaf5f999ec16b3967cb20cbce507b9c6e4b02a6ce61fe907c744eb3cc71da5280fdbb098dedb2bafc063aa7578dd967dc797ecbb38270c864b9ae7ccb1bf495e0be77ece7738231c65ee522909bdd02052f4ae75dd8add3acfa4ebf2c21627dde55119458abf9d6dd59e7782d7e74f7cb0692d361f39b849e831a20a95786564167d66deb34fa06e925b2c0a9b2a87d7e734bef904cb6fbe8ddfb5787d368b39ce7f165)))
(br 114
(pk 7 24 0x1957836378688a2701afd96f70d7eedf5231664a16459df73d6ee80daf3a2307118f28b23ca67fa6e87956e040d17b3502e7430f424313356ad75906a1906b6b3824456ab2d9abf408e81cc6068bb5ab5ca2863a22858cfa406a9257d74d9632319d216e7d42df01a1c10b7f7e959d0ccc83965bc7a6eb11bdce07c7)
(pk 9 27 0x6fa5ca4dd66bf585ee1f4684c96190d64cb4653869efaa194db35f81a70cba926c9544268d39b18dd306a782609c3c517fdf13cc8f9aacb5f8de524da787d6181ad1362f658d7bf2e73257391b749c464f20fdc45179072ee9afd0c1c06c32b4b09388a6eb9b459a18f7e5c4d70a34fae8c3e1665e3936522713ece43c78225c97475a1f2db9d7e82c73afa46c434ac7ad13948de3a970f9bfbafaca13eb507a48373b2765b018b683b79ba1e35edb54df522281a127d0994b4c6fa9cd3c55b9607cb84a578991e23a76e2a466b26698daa069985936afcb32c6554cb03d48190cd606d6aede243698de5dd1bdc06efa5d0c9e8f0495a163c8e536e9955a7d646f782f4589c6034183c1a455d0659ace2295a31e59d067dcb3e5c6853bf7e07b7c0dad437b85ff53ea0c0c167de9838741627fd71a0b2fa4af7d65e3bec2701f675d0a66e59f7497af14e688a18d5e5e73b6d8385ebf832094998bc12af41992cefb8a62c300eaf6e99a33ed2ee766a0f1cc719fd02c7fa6cf85b59f6b21bec87bef71cf751a651f6747dfd253c49f59f4627d3cb3e8313abdb6339741af766ad75929c7d023d))))
(br 120
(pk 7 24 0x528c7e2284fdee7a5d8ac7b54cc1fe91965bea6fbea5dcf739ca3b9f63093b0981d978e8609bde32c462525e73b53addcf3931c7c4e7d8ea36cd411e83d178e6175e179498f46864424d8ecce733e235becf1a116df50c3c743fc6001433ec07466b63b2ca70791669cecbc3ec8afe3e3eaa2e7c159)
(br 180
(pk 7 18 0x48c7b1b5cd318bec0047de398f9a21cde298e6302739f744937c2068c67746b366cc5ce3739b7cca97c51f7963eda672fa06ad75d968c58d70acf63944537cb7134c1db3564328ebec7ccb0fa045e3f190cb12d7591147dfcf3ee9)
(pk 9 29 0x356bcae7d26e98e6e732c9c5e78a57b83cf13ac78747c8937c6c7035888d3edf27a43bf94ee9e6ace46af26dcc3e5fc5ff4742da8219228fd7e071aa64aca71d07fea85057edf332de38597c8ade3769b5fd42d162e09315f81d8e5bcb07d9a62af2768216313e554534d90c246685d9c868f08c9545a2866b07ac822a20f4304919d0c40f36f978825aacb5f936569e05bebe4cda7315212fd73e1478ceaee5b43345ac5927363284bafe214c17cf93c127d5aa9bcd5fa18d8cb21aba04f1df29338f2df49f278bc649366cd8dcb7d22883c375906bc536a126d6d8e158393e35f61191e5b1d23cf6283759bb63d6e74123f408de2eced38a66c4505ba60368b345e57936a20b29661d2b6f80f7391c36f5be03625b9672ee182fe46f4b536df3366e388c1cbf8ddd35380d0c16462f2ec1c0b2b31e7ec731de2c402574ea4d989475b278816e48274fbe7fe80e9b5393c4eebd6763cd64622b2d775fa859a0d1105b9d8f1a17894dd4e322315b116467e4239bd52342cb5f1c0eb6fd83e9e91e3a1ca090f0c83f9b4e07978b2c49b037043433c6fb27ae75dd268d416f9ebf5c3bcf1453c23e286c565)))))))))
(br 120
(br 166
(br 222
(br 159
(pk 6 20 0x38664e5f51b56e3180b34ff417f66b52f30cba6cce63da30c94fb23e519fd98fd371b60b26397c8aa5ce6133596fe989cb60e4b24c7e169b)
(br 153
(pk 8 30 0x98a48d149dfa64790714fc9558ef6413f09c74b60b63d8b0647d9b82c61392d7b3b9e9dcebfb7ca02cd8a1cd6a8e7d8dfbe1394504b6bf9dee7ab444e5ac793eefd9af6faa9c6d6d88be4c582c720efecd6c72ab14ad3aed1f36973d1aeb31d0149f38eb13b6c16c5299701f11099fb32f93335bdb11d619be9619433877cd93cbe5011b9483cad433a6fcb8f275c7a7725d88d6074b0e9759a3cdaeaf47c86ef0757d84c4ff4f21b03704a9c68fbe762ff8c51d2fdc8fbe98afbbe468f5fee743f30c50dace4eb1bd2e75329e4752680bcdda3081d8e371f95)
(br 177
(pk 6 18 0x2db79914db61d5d1b6931f0762bdbfb2ce298f429e387b1d32a46d3711a19ca1e81ce58a932deed32209bd9d8e5376404fecdcfc93f3058bfb305)
(pk 9 29 0x640d9ec823b4eb73e5c77c9847bb384494f532e93633b62a1b98e53d4c75fc9c586e0d8c36700126d8fd49edae320017b13bfb12d6daa28f29fba98ca6d8e2242bd3314647455b8836f96d83b72b30f66eb77c9484ffe076da09ac556c1f053e9ecfdb78ca3e0eb766a0253d9ce5317c827367fc456e3d3b6b44d98d3b356ef976c3398ff26fb7e9cdec8daf941404e8a9f6aeb6c314dd3bb48093ad92e19427fe32d3b9e7541393cb1718c169bab1a4d01660f49362e39ca59f356e05a64334e8d07af96219db2e81dec1f3ebda3132076dadc14930b3a69614c33f4b69682cff5d524307a36ab1aa6cd6394a9d9bd914858c7b46b32072b763315b2e46fbbe113225de5bd5b9ac1e65522a13b155bcd60549a0b30dfa6808ccc899ec1532aa769da6e5540464bd16f568c60d856a6cd2a7da220b02953bfb6d98f6ed150f5fd9925c8d4b10c5988e18de32316b13994b6935b8da0541f903d06d4e7b3726c0a74ede308bd1b9938b1e51107bf27cada020b417f619522a74657d6d9ec16862a460e334dbe5d34981c6e967e0fb6c6567f3))))
(br 180
(br 122
(pk 7 16 0x8231cdc3f1dbe77118475b94ab6a0ec1babd6a6e30ac5a997653b163f54c1b5ae75c5c22fae72987e5e739d77c0d76eee3e0766139f4430c117f998ab5dec131d863ad76002299cd33cf6a9b150cabff15)
(pk 9 25 0xe69d445ecce514c3151189f9ca2f145aadfe8a2b78881507f5145fe29b98d56c1333821cad5ce054291e5829996d9f69c2df6fb796bbb9c0a6735dfe860f3aa17e5352d8a63a99e52db0381506ba6d91950fbf2b546d4e33db1f36cdb51f303f4e5b16d88b68b63f4373b0187c2254e299b85d7f62987cea866b7f9ab1fa899b9efc3f3379ef822f8a1f4dc1614e767ab2a5bef84e4fb32dd893f635658fd950fb7d7e72fa5d13fca08be289ca262591c7ca27857d89b2714d0ce7f38151a378eabd28be5233bc538c87dc252031176f8376efb3f6029599e18b3196f87d1a52629d0cf15eac0f2700efc5d09d44ef4399e351fb69faab1f65515139b2850a89d56469eff841ffb5511c0edb5d5b91d89b66ba53db9ca6e4bfcac5c5301b66553a14cc936c5df0f861658d6c45b1d3724723290fb9dafc7e1a6aeb36a4f43e55d7763321913ec54e45d73160f3ec8b59d422b67ecf2396bbf6743346e63cfe4d43e5aebb04415d68bb47e83e59ca672ad77f8013143b2099b15978e1fbfbba311fba706c0023e7341000fc8bb6e32875318aa7dd41afc4453df31ca71fcd7b))
(br 216
(br 192
(pk 9 25 0x7e8fe8fe6780c3ebf73d69549e91aff79273ea5dec273f64fc284f5ac9d6cef1cd2e4431953fe1883fa7b42888d555de9fb29018a9d0e9e5ceb38a8887d0ce6d52a94c023fceffa272e8dadb1defdade4be5935e679bd3f0377e65ba7fd9f4ba3dff81d96de9f5b6c6d4763f030decf261adb9c82d719ed0dbb2ad32b9121f9a836fd9319430c8decc0df4caf5ecb3e2e1bc0c46a4359762139fb720fa4cab548bb9e428fb4bef56720d481b3d81f5eb920c7562ef7f28cc3e5dac674ffb2151dcb4e789c6d62c0a6f7cedc6db4d8da4b6212676fe26b1ce5de09cf6e7c289a74cf6c7476c5dc60f6d8db7f5b9b874ca1f5689ca9f28aa4cf6fa77a150d560aa724c8ec77b9f8e65116a63ff97e5be386c6a8ef54fa9f9747d652477d7416aa3b1dfcfa3ab4e79de7d93ead753fc9f354356b57a68cc83fe8c4655d60f8e8a8a518448dccad651d63651c308b9c55de26e18ea4cf27ec5e2a46c5c3e62eca671d83c910372e8c6b2ae70166c64061f1d6cac493dfc5)
(br 122
(pk 7 18 0x7b06df56e8933d81dfe821b5ae1d9a90a0a11e78f6cba719700ad7358ecdf293da9c0a65e8bb345ebf751eca78ef143ae3b3dafdc69e91dfd786a73ddaef925a6d0444eb6297fe6cb3aa181b723ff8d4e5565bea76473bab5ad15)
(br 102
(pk 8 25 0x27d2e9db6a24bfc76bae82cdcf25f8c1eff154e366d5be7e4d85db38dc156f104fcc9f2fc8b6d72d8e65a18141c5312e46309f906d4543f6e3531fffe8667f9a08f893ad1b0789db63a6e298e33f035121ddc43fb73962be5bf0fd6e06d7422454c7cc7d627337598c7e4d6cb25f7c62530765ca8cb478ac732c1de63085363ba8a7750e997d1f199d4dd1f62b1efc62e9a9d013ed0686e7337d6a079d59632c73eaac131ccf344132db41b34196d3ed2e309a8ab2dcbd96f476df718a6f64f65d1531d5)
(pk 9 27 0xfddff1ba62ffe8a6f96681cb672836385d19f120f79a7d9655b6cdc55fe6a02c6a9d963f6fb9cbf374fbfa748c542f97039bab61bff5749d3ec5930d37fb14d6222b5ebeb9c94fcf861960adb4fdb84f8de3b187e974d64b6f9f80c0ecd13f96c5cd58cb2da0d9adf4fb4d8e1a6b3628a6076587cd6fe7a658eb7fc61c727f5fb03f05076832db345e9f65b131948c754a7018c9a89c54e4a57e3743c6f35aee1e7fdce57bba6e94efe376fe8627e7b1fe88ccf2c46fa0045bcd1999a1bb35989db8aeb99263f09b2c1f3562b2cc9d1ac8c461f9e9119ef8fb1f4323e5d07a19abe58e52fbaf4fffeadb8b9ea782337dfae0ec120afee7fd20e584588b78adf7edec34d985784f9504ea5d5b87efcdd429cb34d67edfe2a22835bb8c360ab3a70633a2a55bfe18ea0e7fb84556cdd15c56a9d652ef))))
(br 192
(br 105
(pk 7 22 0x6674cc6c503d68f50b02f847c1f2ab918a3ed6753e65c3094c23625586339329ca98fe391daa66ad529d1bc8e527443337cb132079cad82763da02c7cb60629cf61f1d7fecc1e18899fb9cb66e13919e46e665e65)
(br 98
(pk 8 22 0x289826adf523333eaae8b8dcd177b68a6475384efaa4cc613d4c54cc4b6f9436c5cea55f38aa16e31443a86eb6680bea346b9ce604c469f865227df67d077237394c113fb6339c29a2e5148e99e27d7b1bc8330c3c5e51b28532d1a35019e8d95b2a93e73271d37da8e3e3ac4e792af3d743ad8bc311a7f143a16f86d9157041e8dada31dd3fadeaeb938469f763398472e2afeaa875d5ce1d2aa5df64b9370f16b4467d05afccc267346bcb9e37b9cfb07685629d6647499977c5fcebfa0f5f995bead32397f0b70a5b5e83b361dfa732d87c6f3c8bd2a81fbeef)
(br 175
(pk 8 19 0x11a5b15ce7b32d38338e1127304e4feb84c7a9caa46c53a09a5f2c5e5fff66398aca3f63cfd8238c91cd809e8a35684483d2653fd392ac30644c7ecb1792cc4a77ece62dab4bd1554e7365889d21ff61b30c163dd69cafdf51829b113f6b5880910744e1beace09d68dcad3205bf672d51996d20232716193282c889ace3f04fd963c0efaf4ddb047902d1994cb821121dfa2ef6a90e238d1911575ae73eca7758eb21e2f36270dcfb25d2f6c6d31ee4389a6fd2023ad8b7b3046423627d48f6b30983d1ade9ac4e7244225e84e667dbc9cdf4e7c1daa56e2afcfa74ea1dc71f)
(br 84
(pk 8 27 0x3d8de7388b1dda52378db8acc0ebf7d4673879c98bf19a36e7780a7b5d1cca2d61bc687cbd82f3c66bf39d9bb2dda5236a9c1e8ecef3a0656607fab17051b58ea719b17cb54dc6bf5b8ebacfd805c5d6ea99ec754e2e98d75caa22e7ec9cdf110c6fb00a1b3a07ad8abf423c554c1b7d289ac1e3b0ce71d07b479e3cb15de7d333174774e03edacebf14afc3b14afc3cef759fb3f09cf6376288beb87bfba27dbae3db309f692de3b3bc0dbf65bc371aac8dbea7edada27769de8ec6d6d9744ddd70991bd34e62f259187c7432f76e0dd9bb406db1f76e275f81cf61f6fa7c727ab190396cf6bf89df76903b1d6e50c4edb6593)
(pk 8 31 0xc737738fc061e1b89e4c03b73a7f573c2726789c36deace763393eca497189735a970db7cdf2720ad994972373119ed19ee707a3b050de397d6f8883ded2f75cfa8890ba4e8d312c8e0977f476650513d7b278043a7d0d858e7bf91a351b07956ed39931f6ef3fb768dead0e86d1afd81b1f991d6e0772636bea6e4cf3f67d273ef4468938eb9c45f9ef20a6f7aa230d946f2866b2aabd0f8a24714eb0dcdfed5ba084c054b178d9bfb6c822acbe598bf50e878075a03bf6bf16ff46e9b23c71f6a4cd3e996faa6ad2325c180d9576c271b9b45e9676c9fb09fb5065273818fddfc1e4b3f14717acc070c3a823c91c76a99debf944475a3eea0c587d2ef6727d89cf5f9658da323ccf3e50b7692e0e7586736b39bea4b3858a61f7519a7)))))
(br 172
(pk 8 27 0xd149da5cea3acdb882d2da023681d0463f40c6cc0a8297e98f63e3ded8c2a981c3f93cb07adce9a5d6ed53d81c616a4b7987e5e1fe69a293bed4185ea4edbf1adf474227e06ffd2e7d7520f392cfadd79bff7c62fa72f3738ec31987ca818cb7b03bccd5f53aeed29066f6aa7eb380bfda0c268ed4c54d8fc92c39bfd55cf35297f65e1579bfd53759bfaa0fdf99a310554cfbcf25ee85ecb0194afd6fa2906fec11c1680c6b66fadf11776afc3eb754ceb9327)
(br 176
(pk 5 21 0x2620b6e6eb4c836fec1e5b259f815be62cde985b46119bdbb4337e521f)
(br 182
(pk 8 24 0x721f0a6dc61f932d2d7edf5be56b13e88bf3ec27fee9f58fa64e9b36f87ec49c1d27bf1bf7e55405f529853b631e5584bed72fdbacb03fe4036b1f8fb07add5303b35183edd7d19154d7668a60f376f8f9429fd6b6085301979f5830b61ebfb10c87fcc146a1b6e8bc1ef35ba5a076dab4d5196e645b078c65c0ef335fa7c9d19ef8fa7e2f82374b4e2df4fd6f62eb70475637b2f3414040e6a33e9ef28e7665b607718f86f997c9fc1b34531047efc82cb36d88547dbe6e8e8cd55e62f03a0c971d02bceb483750ec1fa0663)
(pk 8 24 0x7d033a8fdbe4b17b2ce65b669db362a7d5fb97c8b6c48b72e07f530787d9a0a32f338b038a68087f7eb73707ecd897f06db32ca9996a32c85bf337fc9ab498a0ced018c202b3719f9973ae76ab4ed8cfeccdfe2da0fd9b2ea65693e87efccd3aedb1e8a02b9e22727ee5a4047e6e1bf997e661f6d8d3ae16d6a7ca6bf50a693db3b43e3714df2973574d8b98b6c9776beab746bcc88bfcb5b3924c1c32bf830fdb53b5987eb60766d4c734baeb9f67ca73666b07b9efabcc14c6a211347ea93e9befa272aff9a9fe6ab60fba81ddb3197e3e5271ad89f45152fd988b9ccf847fe1121f018dca4631856e34ca8bc0edb3fccefed72c2eb1c67f6a6796c3e3181df4d7ea230aa0a7d0c2b75c671b16c3dc6fa0a4d8559afdf4b7e9ba26f87608bc61f3ad))))))))
(br 182
(br 159
(pk 8 24 0x6f0c16458a9c9545d80849ba65a96cca16de626e9039ca1ebde5559c7ff418c27fa08e6505942330ce5a9b237c13e8cb340eb5ce61e8fc6f2b0269356aece5a9264e551fa02058305aaf2bdeca84d62a974982d0596a4fa521e81d8a298c8dd674186cad14ed74ebab1b154b891babd063f3596d422297432ab1e1e8d79606175ac0631afe6d86cd532793282c02ead68475bba2352018ced50d3dd5aea58a09c337557e816535e6e9ac9d89feaf018adf54b4e55d87a371962b3)
(br 180
(pk 9 25 0x1aa41b6c455098a002a1139f62a3e6299d4c5b1d11e289f2da853b5c675e5bef80eedca98f83fa27ecb733b9d906aa185ad421c9b8cecc37cd0a7b5c9c8da304c5276376ea34fd8ab9ce576bf2de58615baed5341800b742b7ed9abf11b33778542cbdf1f5fb2350b2c54fbafc700088c35b753fd5d88a22826e5ae3e0f94c4601fd62e1f03f6fbacd6ae28b77227117f9f6464fb55bae13a9cf7d076707c65df15394b96bfd62a0d5e6f1a6c51a9a629fd43668d34382df32ed7321568cf22add1e5e62a461e7dc53ea7d6780cb654daccdead3dd3edce2a7d34c36a9a1944b5f546ce2833533ec330fe521bef3c27f3ff1c83d948311ffaefe2c51431907f3b3e9e4cae7bccb49e607ef9cca9f3dced426b331f345cbb11b67ebcdc20fa8ac273508bb0cca13bdd666eaac002e5fa98a461f7bdbe15e7a84c5663d5941d96bb94f31b153dd3d44edb19f6722ad12a6d1faaeca273e19969cb7a9c8dad995be44ff3353a84fb8e7d8ad7b1)
(br 117
(pk 7 26 0x18fcf026c5fc91b1191918c537191b12e8256f72845459f3267cb9b6d06f30ac8c2cb7fb215ea81c298fa64e529d26ff66dbbb584469f074644d16e30cae9f6ee6c82542d4bb7bcaa090294f8fb71ef62a7193f065adf80a116a749aec561d72c775ae0729c24c48ef537d71133479631d6f1331672b38dc12323a05358241cd)
(br 201
(pk 7 19 0x18e74a089824062298e972ea02728240e05b3df11a908b0631d99b98f7e18e45ad28a020a15b1d94a44918c7ad03e8a4cad4198fbfd201859a2565fb471f6ef7975062b63cc7bf7182d8bb84558937c5715aa56aa60b663e0f52a76ea0d536abccc59984caae915b9c552e644b89b7c7ebf7498a640b5e5b)
(br 192
(pk 7 23 0x23e3fae793b37c15ec81c46a596b39746472b5077de03191388c15568354c356631eaab54d88a54ee67c7d93c5093fac5d4eb79ca36b3a0cb38298974f546a98f98e53a22dc14b7e9538ca0cd58afacb70298a3b8ca0cd55373d26a2d5)
(pk 9 28 0x539cabf6e2073319901a70ebe96e8216450c26e0b4fae50395806f1d7e57672e9260a713b653d7896c11d525b8f29f87de2e22b6c1dab48b0ddab62a9850bd5cae786f81d9ddfb172bfa4076f39f1b6a8e9af9339ed5db18e444ba96d08ebdf58125449d7fca355ba2b41988ebcf05b3b7ca4c9303db56dbc063f0c7baaf43f9eb6c6c5cea853f662cb585aaad2091e5af56eaa60b4f4a20ee855d25b4fad5673c4726d562c5795b7f729d3f7b54c406e782926569747e8578b9cfdbca8473cf18eab7454de73cfd974c8513e86f8e6a002e517f6f9324f17466abecf1dd73c67fc2ac64adaaf9119b63f9619f7866fc41dfdbc6a5bffdf38e73dfec58bfb7c9953379b6c7658ab54144146df157d31af23445357bccccbaf0b15ec4ff1e3747d5e72b6cba0f82a5d017c83ed46aa9848dfbf7ca02db2fc7d4ade0f806a45340542e74174c5456df54d2e5532158cb1287173e5be7e290185857aa7bc2a72e396d2e05191141f6a0b3f6afe90fe3))))))
(br 190
(br 180
(br 137
(pk 7 23 0x1fbc792e8d06ed5fb1346cd522116ecee0b86ed506dd266379d46de7394339e868d6a26ff139d63782e7239475e77712c78ea35c6d7cc10466d8e9705dba5286726559ccf2c2b550d4dd2e663f41be9c84c6a537cb988db6c55ffa9ccb58a9f28f7cb8aff9ab1b803fffae76a76a82e4fb1)
(pk 9 27 0xdacd546273f60b93645f2c4536e90ce9776f1a99e38d6e4e9ed92ed14c481746cd389b7370bbe98ad4e66371f8da0517a0d992363e098e6eb3751c88ce7171b8cb1f5e236eef92e4663a6d8874d5cb7c977552628b7ffa8427367ec4edd7c9489e8dd9cb9893b025cea7c708dab91ac0c6a45bf961af3c475dac36eb28c721ea82ec5b652dd1d3f69e95197d274951ba56d7196013ab55beb71f2eedf0e91430efbc79453629bf8e379bec5a2b9c542646b705daaaff30754863361d6a4097bf1d367bed72d73382645c5304db653762e551d63ac9d8b9cc6f2a9ade27ec45c8f7cb7c52cf55c29dbba4dea83aeb42acf35556970dca4ef0f0ca6c0088b89fc53171fb55188c070c9b6e9979c373c53e170fd366e899744e2af176ab1ff04c64171158ba7729079c5b9f13be24c5d9864448c5639bb7ae970ee864a60cc7cb8cd8933ca65d958c4fda9ba1bb37bdbe2995533c7c3725b0637814df22bde41ee27bc0d8a86e7579ce2702b12dc1b2b09cfc99ed44fd3f9fd))
(br 222
(pk 8 29 0x2ed1a9719f6de321931d9948fc47b49b076d8e7755b09cea9b7188b289df1d7603098c2b7b6c7e0786808d58267ecdf6add416a18ac2c52a7748c81c56ed6396cca865473bed3a5e28ce444732a3e2300c46afc7ed0265666038643339b11a183807be76816ccfc32fdb6c7dbb37fb52ea45122432a7d4dadcf4723d79c54eb21ffbbe4ced868d708e89fe7fa35d6a01628eb1321839017539864155e65410f81fbe52432262bf6297276f49fef92a8595e8637329cca41ec51d38c7caf3c1d60fd0286152059fb34824efa4bb32a1739c88b6c52e33d6f2e9d4752676cd82c3e2372820566332a7f8ab9ce5d2b618456096d96d8f4d8fc64c40b0702a14a78c6b234983bda6f0c2e16f9322dcf0b6682e2bf3)
(br 210
(pk 9 30 0x1262b0f81ca491d4eb73e8e836458ca090a7e6d02eef6e94f1a354ee7039aa5cc5be27f7464efff0e68ca8d79e738ff54bb0f94e59c63d46d18596d5ff5a25d9848d454e505d30fa9c513095f1a4588cd55381b2b73e627fc090fb50d72c75ca09b42cb73519f189f2a6e996db9ed522c9bcb04ddc3e82cfdbe8c54308fa3b8661f0b5d8dd774de58d597045132ea02cac5275309c67e8273b32090f0a92e5693410fc659a6f34058140e7ef8c2a1ebb94aed0a065aead06dba5dfe99ae455943f1a95b2daa7d0b3e9b51dc82e4d56266955dad84e73b28d66e8647cef03146ec512b0fe5caf58b1bdceadfa09feb50ebf5fb2085c41fa8c9725fe9959819b538b22d1b1c4578f2769455bc1b0288abb294d81b37fa1f3a13a6cdf1f05cef04b9e8d739f51996149b07d9911ba97e7cca228514d88ca1d9756988caeb961d14ca8fa338f313ff2c562a035bed0b3ff6161f158cb9be61ad38d46e23a733cb355f2c4a77529e4c530756f6a55799d4cd6bbe4c873e58884ade338c204a2ccb053657673ecd6e936a836f4c6ebb27cd911506666439f3d8b345736199badd8ba4c5426722281de61b1881c3)
(pk 9 24 0xaddd39e1207667fa57b6ea13ed68b66e7d821ff38d5fbed39e44e4ed853b50a3394b1757aa13ab28abcccb1864c097188af91fa0c0eb731185da42b583606cac0601827e8cf0c30a849ec33e9d0f85c309a948250cfbdaa165a31487d36639a151dac504fc3ff30da3ca3f6a6fdb99a1f5b807da56017e19eb744e0ecf684696694426b7b2d0d6f2616668308dd96477c6786d3f14c109a3119e8c43e6ae68deb411ea9ab8b824e5e2b736b2396fe796cfaeca499a93e184c407a2e222a5b3d8c196a62cd038362b13dfa3146ad66b5598cf2c15c771b8fc6d68b04379b00a2b1fcf5960b0490acc6a37d1454e98e62070c520b1fd7a159ab7c263252e78a9f6b4b6fd8e7099895bfe639880dd67d730c9ba390c8826543edf3f6af7786a0351ccab4fd8bd7b2719e7e52224629822093ab444a27d463e0367ed5622ab2ede331d0f9b84e05d693e227f8df9fbe13b290ce33d195edbb))))
(br 102
(pk 9 25 0x4b53fe5aec455eebde6a801117175a65ae6e7d605a6302d7f6d57287aa5d49f58c6e74337555d4373e756ce016094b57e4bd15fe7e5aee583003297d512babb06c1232627e72bde7d61d8f7a182c8bb7e381343193edca2f28aedda0a5eae563b9d56552987cfaf91a6fec5dfa299f554dfc71b8ac6fa3bf0255663c17396cc717a0c32fcfffdbb6e02d8f0cfd9caeedde798f758f26b0f83e740fa33166c707d2eb717818cc3e6e658cc2ebca81243ff748dd962b0fd49fea2b38a5fff4b794ceb9b39e463a9d099cf331f1b8281d5d2f5234372943aa531ea12051cad54b814ca397e81e004128ede4fec2c394a6e91fa3b4b412bb2be84161d83d4a6a12e2eb059fbe790cf23af751623436a82ffc723e285ea824b9d2f55792c3955776630ad4f0c865b5d0b7c4ba976a4bba24808dc14bae1232d6d5417a594396130b02cd55d8fd4ef50480083715abd7e7553bd5427632ab965a712fa3e6a9a67ddd45875d2a7509f6d57388c8bacf05916e79543fff6e0f96cca3a542aeed9b5)
(br 94
(br 222
(pk 8 20 0xeb9b1e91b33e85cb66543ff748531b203563b5efc8666330b82d2b18ced0b038740ba90e85936aa7fbc98ae831bd6847907b3629f93ec040f42f8b9f6dc52565b334d82ea4ca86e98ad8f769d039bf7e330998859beed1b8c92d7e071598cfcaf231d2a14dba6cc4e417111f2fe3d4c782e190518679e81c13e7ffb172bdca893f62a150b5438e05db8daaf03adfec857be9b37fb454178598c2bc71daa49d82445184dcdf05df97e52221bb97ca9663c2e02ffe9b3a8f8c72be99316dbe42b2beabc96032cf25baa18c9882dcf05)
(pk 9 31 0x2d8b67ee6ca46a176e1fda9b7354d81407f4ffbf63831ff9aa5cfb5d31678b076093bc0bb0a84006ddd2053a0182dc5c352e8156fb7d50c618edc0bba07ffc06d5930255ecc05bedce46b38168cc93521f5081c6cea9fe6712f342d742ea39b02b1ced6a059c4b57edd44b0bc7685bab6c6510fadc519b00e1ae9f2c4658e0aeedaad7127426770d6916e635080083b6eb840a4cfc5d26093716eba0dc142e0027ecd35ae9319d421cae8179e8e9b269ba6bfd44ab284b6a24c58e0edcf62f5a5c30a1fd82406b3a0cc69b5841694dba84a2e0ec0ae7b456ab170015aedd07ebf5d62e5beeb1c2e5a0281daa5263870d9ce4aceb6a52e9814091f9bdb8053766295fc9b946a321679b093719d8b93647be7d1f1e81eca1d2a0bd48a49bbb1aaefc732ff8b6fac46472ecb4bf37d49b8171d1e9febca28a4feb83bf9ffc5e4b4d956190d8f42053b4a45be7ce7c8a1865543bce5b99c32bb0904cba371e926e96512efc22723e1d1756c8dce62d2d19ccb42d41f2a53))
(br 86
(pk 8 22 0x1b2d46a351906eec130dba23675bae7376ebad80bada1b9c86e5ba0d9b8fa12298c7c2099deca4303384faca195d70c5551ff0fc12c70b4a774ceae74157b7c060185dba7ec2c62af2a02d77402752ab505a2a3e673675394128d0f55e1f3598b3c8752e45c23f6f8de1fee82d429fba10ba0b50b521e38e5dd16e6c4da89f9bafd816550a05dda2c3aaecfc8d8a48bb55e079b4690ffcdf0b0f8141f1d579570854faeb413ce395e2a070bc1e03415fd5ea4161f721bbebf62c3fea3ef)
(pk 9 27 0x9189375ab2fd1f7be7de15d8eb5100d427dc316c881712e1ea83a0bc043e55727f8fd8e50c84865777453b50b8758bfa1add70c53aa1d73e592cbb81efbdf3fcfb03dab547ce71f67ece9d644389fb6aa34eb6e82e3757b90ab15612515da6deaff3ae147d88d87c2cb6388176991a695dcead4fb0a0f9bc464b1be5dbe0e84d776ae40b8968c3c05ce87518bc969b0e89afebbabdbefd80b04b51ca1fba18959e1d91f2adcf9540677fd6aa84173ecfaf2e5b46ffaebde459ca321e836cd6a88a2b1bb1d066c98faf02bb5be9b5dc07ce0a7136a831abff1e731bfd01a8447ce73e592dbe227e231b8d47d76e76f7b74ff73ec7fd31fce1dcb0eb9dd55e2842c07be7d31e74649622df8520be9fdfbcdb8556b4ee05abedc173f6e746bfc33c2949d5bd1adcc44eb1bd2ec71d233fcef1f329995)))))))
(br 180
(br 166
(br 114
(br 192
(pk 9 26 0x20df4df7d153d593a18cbe79d0bf1b7b6396efa6a722a4682273d87f04f1455b34d95fda4cb3b4e1398b7e6c2fd3904e8687be5b4e2f06c6bb6368f6305153630a0c9b3f9eacfafadaa33990a588cb9db7ceff71ac743ffd4f03a4b4ee132389a720d09bbcaff71d5f1fbe4c489a1fb94c8e6c94e1a1eae9dbf7b18cfb498ee76663a3f3957e5b3238ce112d5b633846fbbd7e6788577ae874ab4f12beca2035ca3a5fd516cbee1098dd25ef42b7cea5d23b2efc5afd6e513ec9c2fb9e9222f33df26258aaf51a8506d4cd25f9046ebe8657fd1a94bed3997be63cd497dcf72f3de6c53c19ad898a8d17a6df4a56c7d428eed251ea665ad989f64e250379f6fea9c455845e141b9ec759aebadd1a2a0f73f8a1df70e9e53c54d4e8dc56aafd44288747fe7f0ccf7389e34933d45f654c4bb48fe1349428bd7ee7daa4e4def91)
(br 201
(pk 6 14 0x59ececd06331fb1237361ffb8e53259cce188194f127bdf98f17d88fde69207579384ebfdf1ecb6731a23afbe6881e6f6c2719db37b95)
(br 237
(pk 7 20 0xef62b6c4f8f36d6cae31f79ca073769cb3af813466c9f4ea6c324e18ab6fa7232cd890c74887b32fa67047f7b4abcbea98e95f9e15b30b8a9b01bdd041e4afa72790de6798f3afed8e538998e3a654422b7a0b9d531ecc78d9ef6258a622f28a6d75c4f0af718f0b5f96233ee3c5b4a132def67d51658a269118d0f663ebcbea7237ebccc9779f)
(pk 9 29 0x1df1d71ec1fc3b8e2bec52acb754cc30a708e38f01dea67647cb5362f6f2ce7cc767b33a0c3a73fe87fbf291eda81b308a96f664283be48ecdcb7b38ecb9438871b763c4f33b1741e88cd061dc7ad8f641b947b32d14d76f9de6e8e36f4e21b948370c29f6e7a6d4e38b3a8d6e910cebf5bb4553348031de7be53d55ea1998d2e13ecb733cfecfa5f0f2bdd3be46919c7ff78334e53bbcf16fed44f5037b5f8884d0cae5b4d8e9991bef17c4e78b137479e6255e9f609fe47444ae815af0a54c0ffdb1e09c6bdde78f2d9432773a1ed6fa9b6dfddb9293cb3c3baac42bd93daaa9fca3301b7cea6abe536575f39e749e13fca1bb7fde54f2eee4cf3750ae7334d8ebe514b45d2392afaf630993dde27ad733891fdc5f99bde1124e9dd5ea18eaef6a9a4dd06be577738dcae663f1578f59c693bdca432f8e84f36cb04f33f1e79095e2dde8d515d))))
(br 108
(br 93
(pk 8 24 0xe87b83b88265e3d900985947d76b3a0c883e1182a2114f0757d065763a51483eca72074195f6cd61caf94d787b6525358eee8a475d4191f669ac0e8363abf9c2f919b1ca3384cb5ff71b887d94be4f5db98741f72237e3d97d27544a49526b7f9f289900db9b75e63d3832d7dcdc5249cd1b39c98ebf538faedabf4cb1ee4bddb64d9136c34613edf8e72883d7dfebf6ebdd28d24f1384c3ed3)
(br 84
(pk 9 21 0xaa3ae9a0eb36da7d6f0c34ef945c146ccb977f167d3c9362efcb363a7b85fe1d1d8febd87633fb28339bbcc37db497f9a9f27e1982aeb845d7b2be0d4fb8833be5050ec917002371661d8f7102adcbbfd8ce0f839ec67367d6bf63e686282df4986331fc87fd8effa430fae9487637d9995f5ccfb7e36c3b11295f99994e89f51154ba3a1903abce6fa463701f6cf7d3a18884737ce2a3ee2eb0711d4f97eef0c8fd9b6d3d0c84713f9a27de4f78f6bb610ea65666caee79233e58fce6b1acbc741dd54cd1107addb7366f98cf311bb456e1ffde968fadecce9c3283c550ecac2753e39d3ecc3b3bd6f76be4329ded7e3d975fe2f664b7e8eb28ac24f9f589f002052e22eaf8a23ed117cd8035f14e6bfb0dbe5d137fe5f661f1113e9e63df85fdbcdfeda60761969c1ef308ed147627e18e9715b8cfe5011d998a75d7cf30509fdc4dc57cd3bf18ae99a5d3132a0cce2f57)
(br 201
(pk 8 25 0x5fc5c1a4ca14d7e7a96d84073f8f70d6e36c837baf53d5d0bebb7717c5f9edf98bbeb0f6bbcf4bfb887b9e851665f7083b5d92594dc49ec3f5c3f038dc5411cf31d8be1b84777b74baeb929727a5a778a6bb66c7249e58e8675a881d7e28a90cd7cde538789dee36e189bcc8229f7114d9b2866ca3e411557d0d36379acce4329d9abcbbaf8c9adb6dd7bd10c948a2cde62bd66f67b9b46261138ccf77720efc6266ca4d9cc2381c53bdbcc647f9f)
(pk 9 30 0xf90112ccffa23598fb836034ebadc3f8dece73e1dc670b3b3d15b80de6f909bdc1d8287cd127199d0ce36adc0ae65f839a23757bcc531d357fb6fe8c4bfd17b80db7067d728d3199f8ce3a4dc183fb67fb9459c9ca64d8767f86bd88ecba1d97920834afaf5ac6f3983cd28ed8ba48cebe3c9380a4d01a5757ebd476274f5239c25f19d5ebd8f258c7b4f3843483d04f6b7b9d24ff4f7857c3497c153e57a9e8f24e1f3f80f1bd7c3e298fe27492f2b284d3d5d606f73eb0af9e4262711b99a47f3d991dce9275fd71e4e19e89a65fa579f29d91d6ca4f8dc9e7bd10d669418c67b1497f8e9796187601e48eb6b19738de43ff391a46b2abf0ce387324f7af5f3ea526cdc92e66397dce49726c6351f3eabc03a399afc6c63763ef82abee121b1253b23afc898e2a929e0f88bfcbef21797c2295cfb1d3649af7b87fe44d9b188be87ce8c486277ccffc5e22378c4f0bdc543e4f2493466d63a1aefbb25adb0becc541b317b88b440d7309ac21a8a6c5d672a0c68fb83607861adb990e2da8a574e89eecdb6986133bf0fb71385ec004d12fafdfda1b7c0e3a7f0eb28dd8eace3fb7c3e321fe5ac770fdd53e8c4df3d81c3e671ff3e37dd))))
(br 84
(br 112
(br 153
(pk 7 18 0x43331959cab138a954a7799eca589f3967c9c94afdb6cb22e7468c462955e838a4383128958bcc1e37fa08dd7079de72759c4a549df37c14ddd7bfb4a3696e650cdc4ce9cafcb2eb87e386e2bfe599d)
(pk 9 31 0x4675b4475c13585725faa7184d45782cb5d89f4157aebe3989ac33d9eeb8fc6d1bb5b5bd402075f80089f96b350630ef97eaf6df1259c0efa90632aebb2ef2db66535179e4fad67331d1119135b4db1a5188e28ae546227d5d6d48c576fac0a8dd3e0f316da91456cf6733588b9fe43acb4b9e46aa39e0be98b7cd7367d18a366a7d9b2aa531ebc4a55732372c542ae48d5e501c4d2e7a2394ddfbc799eb34faec43ff13be1577cd19b6d9ecb67257955d270c2de8fde60741b1c1ecd6298be8bd73b6f84519d4d70c1cf4e77c11857e054a289d5325cb2de642bf2e0a9209c457cee4ae4cbdb419cf362f444414fc31f905a8694db9f246be60f3a12a319c28a5726c853989c9495fe4d34a44577315c71695acf92f0dc9f3885ebc86297144f9d18ff60da9465c4e39d39b0a93e9b628e8569cb7963ebed9246e3f56d928dc694028c805cf4493471d2ebb5936716cb311d5d7778946e1d91b3fb6da7c74c5746dbfb198d97c326c4b8e792ba37f4257d4c708ee46bbb9d4728c5e731d4026cafebc08a9252a8cb34d9f92bda95c7e1fe9caffec33f4338f046ddd74db1d8a3766efb3))
(br 110
(pk 7 18 0x57abbbae11d154c1b3931cab2b9efc12311512ff57a0d6f7e11396fadcd3e10ab7dd42b2e01a08e262b36fc31f30c6f5bb1d7e1f46b6dde176971d0dbff46899d5c4b7ea1cd8facd2e389670dbe8d37c9cfb75c66ea332a11bf0f8e5575d)
(br 122
(pk 8 23 0x368ea9d9637759a87e1b4a92b3608de65e385648779ce7418eb4f94ec4d91780c54761844c7bbdf32c7495bf1a311a9ef15776fa34ae3a79aa8fbe8944a553366826541ee74f89fdf799f5cec87dc93d2ab7aa98de2f63cbb8662df37dc91bf7fc1f6fbe49c3153b33d9abe8e95c4454aacd39895c98b265c5381483ef491787df4c896f85be771d9bf76eb59e8de78a722c71bcaa737d73d2e3aaf455e492221f08c1468dec72a8e8bdf52e2a732d)
(pk 9 29 0x334fa0cc46919252b9ab7acd865d0be7a4f6bc25473633bf09df15794bab5c7f6f608748d7603fa57ad58cd5408e0515668fdced772a833dc27573e792f29387bffdab57b9d04e6791d27dc81e2b1d8a71f155baee5e507bccf2bf224dc68e58a378e49caa23be21b92ac55de315ce2ab34a9b14e38abd2ed20edcf8cdcc3e4f9d57e728dd10d454697ca2d9fadc511d825b99c1ef36f9108dfbfc9f3995ff4ea7f8cc8eb99dd9b936ba49e24cb716f94bae5ddf4ee7d528d5fe7435a77d25a448f7adcaedc553a76233cd076ecbb66641d5d7fb1cb60735d7a09f62ccb6a4499c559530ce726eccc506cd03b5618be59a08e8bc3bf4b71d6d945df283dfe5d9b29d1b27d2a77513e58ac779945b6fa3a070c5d75106dfe2a7fb94af3a24c35b68b7c6fddf3cb0b9e465c33abcaa6a2a924fb9f0f9a3f57e75399c9f77c9c5b357f8a93f1aeb))))
(br 112
(pk 9 28 0x149f30c118049e59e1b3a92413dd726c294935e46dfe0cf91513eaac25c77c9e536fae4f73dcfa49bc6f889b19b21e1561e87ee74f16ec11b0a4b9fe712bdd67be4670cd3113cb141e2559e2f3ca6df26c6117225e7733a74ee780ce60ee194855a522969e58e37b144bce1bcaa7362d9e3adcbcc93ee39afd16e8063e59a56289549775e7973edd12e383b24fb950af77eed0da28040e6af7007fe5e499b00c897fbac50d2a603579c88b2c3655e4f73bfc1155b1ec2199f6381f4c1e4f967b1dcdda521f3e0d1cfdc238e5cf770e9a562832959c6466e432378cdc88b6d7ef307a36520ebb9f06bdd5e2bfea67be4dafeee07cd05bcd57a9399c5b2d0dce0ae6bfd9a9c6666089b39e806bdcf76257165868e251104707835cef74d9b1aee827465ef832e7fde6c0f6a30924895e5e373dd256783fe9f79c54e432928324df8bd1b596338194eb61126e49d16d9704b3c3a44deef835fea09f5ba4f17bab9c1e94bb9d6f707b7dbd17a53aac2a83c6e4acd53b99fe98e6fc55ce1d5b798a7fa03824d8c89fcfbcc29b90189edf4a6fd39b673963ae7153a7049b5b37df5ce9b4115379ae9f8d)
(pk 9 26 0x638e524c74d8bc69698fe3899bc30c7434e18ce4b043ae634caa0409c33306c74bb2aaf3a868d8dee151d0f9adcfabd8f5fa093ee779bfcea0d398f7920701bea2acb1bcdb9efab7127c5ecce79dd5e9a2a739639cc94ea30b8919f7875018ced9b9ddd9bd51c57dc1db11ad440197976d6559cffc9b29d8e3ca73eacdb6bf03e68f766157365a8e511d73eff08ef30e8cc18606376a3c900ccf0c61098de075f87d8ee7397994ef8ea73da8ea673710ec11de613277e721ff9e7bff5d6497d7fc69049433ef83502336fd1c81bae4328e68d35dc467cdb9c69f3edf5f9e58a0d17f0c94e863bf75e4975dada5d7c75fb9d8eaee82d486bf7d219b8c92da9b3e7893c835be7e2bd19c7e94d6c70fc29ddbac75b16bb834f3a263fccc762abccb73eaff73a952ecf2298ce5dff9a8af095f1a9e3e89b4952256706fe9f53d8a9f1d957a62d13dda83445c2673eb9f662a3f3473422b6a7dd)))))
(br 182
(br 114
(br 151
(pk 7 31 0x2dc86cd3207ba4889e8c9487bebae5bfd025cac5c863586e8d6c262a76e13fac667aa6e33c8b133e8eeb788af7ad71f96c6e903be5c4a0ace5f218accb7cd6fa4ac5f6c3f36c5f2f112dec51b37f2c24416aa9ace6c93e1162e7c239cfc33f9673574aa7060c771394cfd4c5c7f6619e3ba411d9ae723af18b49139ea7d927e8cd890e97dacc5f9f1067542cb1317df77427dff7)
(pk 9 26 0x394bb05e8d0424be6e1fcac1e509af3764874be9443cba724fb8969b9eff2cc857d4cf5da5a64925d57ba5762b7d43fd3aa6f71ca0993dcbc67ba1a21ef8b7375facea8abb668238ad395f04b5dbe06d4cb6e301e581cd52dfc9aaf95db3544b94415de5ba59a7283ede5bdf529672dea6611974e82e36a62efbee06c55e6d144753b176e9ac6a9411d96075bd048b66849be6f334e529f171a6ee94737a0411d76cf1ca8a57b51b8bd9a869222b7c18562335b7c946c7ba48e2d8ccf49ef16892d2db643cacca1510ae19e30a708f2bc953bb16e0f799ccfe299d8c956df234e094183c54a19dc9f04e196e0662c46ab0acc826e4466f0cb65ee50a51eed66caf84e2b5d88aa387e4ec8b1bdddc683190484fe864865b73e62d0dbaedaa4b531ac2b2e9ca09a708fd42295c6a98caed99765baed7fc94e432d80c9ef139336ad4cd9157b8e537098856c8004b6565b984cdeed6af251e257f4f72143f8cb3dda0f1c2f9e518a468387f23784599e648860db59aacc5b16e9d1abdbe709eab7b557ca15d144bfee2fee86b1))
(br 108
(br 112
(pk 8 21 0x14c7e6dee388dee1275dacaa796e9d34890acba248e663a12398e2e32c2ba69a2d59912428768333191d07b1e7a6e9b8b7444cadfc5c1d90a12c7091cd5b7ad6c7049941e7566abc47d286df647a11a3baf798aedea07b1774945c2833a929f67bfe62e29c1bfa8ffba4d9d331440c323e2e3f8f98bd84677718cf853442427da20a2947171fcd33b1aee853b21fc1c77717584a114c7f1f144257748e5bddbebae856dc5d36458fe1fc6751331d5dc658ecd17771146891a6531a9ef675bb6c7ee366a0c1b63a8919969ffc2bbd5)
(pk 9 24 0x5d395c637174aa728535122b7aadfe45d5d8691632035ca68d09912508366781b96db2dce506a852d34635c6db38be4c5adc1aa128b4db8b8d673eb22c62f175d267996a3d4c5cfe7419a11cf867fa6562ba3acddd0e5326eb3b7d1d35637a8966c187f0f84566af71b7115aec2a59cfb6f660f0fbccb6c422b170d8c60c675407f2b62831d18fb868ca3e73fba01db8cef44f70f81b33cccc5ac2276470c5b15b9e50face998f29889d0685a24667cde321d8a2395672b1a76e33852dd748b1ca1d8cfbc4f9ba3d5e40e37ae91a7d1d834106f89cfa79aa11cd58baddd142b34248318d3b5469b940f03fb8c49b90ccb74f213250b67f4cf32cecb8671f66a0812797d47a9d6e8743c3e145e5bb4ef724722354ea79aa2eb35cf9fc64f7a8aa768991d676eb319ba54285df1bb4edf0a6652d2787dee27709efe22d8a34edf4b43e32d587fbb669aacdd21a03a5c3f8cfb6d047567190ec3323a9cdddf18fbfd9b374e304a0c0eb3b7cca878b856b3f91c6f26785767b73a5ea06dd92e0d5dea9a2d5394f56eb8469b2daafae37ff2ee892c6569851950c6e1fcdc7))
(br 90
(br 151
(pk 9 35 0x851797fcea43372539d44643e43f76689c86437d40e1f41e2e29b34866e3211b6742e2fbe4380462957c75429ff0e5c5f0fb9dbab729e1918e20d0f8dd9adf4ba349500b779ee778b847eac5f51394a75b2154eccd10f1919906bfeee93c4cdab7a4428e2e7408e157c8a5de2ff17ce8be1a39e3d1ae908e6abc235f139bb00ef8445b0de7793742da9c5371b716daeabc5b837f8ddbafaec5191d17a340e0d6f9063b8f1fab19e685f22dd5dc5ea39189c0e7239ca62ef7579c8f06f1192b0eb5921eb0dc25103fc4cc67aa73990cef87dee3ac4886f71bdb8c87ccdd28d73cea2dee90cea51468ebc5babca273d6a665a19065b03b1dd2cd0cc302745c4cf8d71a510c94d7c7483f163c223e316616d9b0ffd5e53cbf3e331399ae7a7728e8ba49f237e28d4287dfef713)
(pk 9 25 0x2232869fe28912197b9c642b650cb30dd8a150d398fb50647e0ca71b87d964e2317ee878cb486ba29b440de94685e562709d6c3ed497dd0cc1b4c46c88e6d1798dd3d6a654c5c89ba2a75e79d3aa031f5d707919bbee3ecd15a9d471fafdac0e11159796c2b7c8ec303fd34a0fb541ff7662ff560d7c5f251345f275dde2e717f777c299ba4ebaf8699b56d7e9a0c6e7ab340e74bcd9a55e79be56698e83ca2d1351bca072a8e9ae5a4a6ab7896aa66ed178823954d64a51cb865b834f2759739e54df1d3a83d1ae763c264ac58cd6ce7b2856e3337ba0c7c2377c557dee3abbb9c26f307b9f63cea9733ddc71a8cbc5d675faf3541a70cca5f5d12b1ef1579955430b17c51e4913f20ec2e919684fbe315ab0c3473ccb0ac58238f13a15ff2e39ca25bafd9c1a130fb7c94ca3741e38d32f834a80d316655d2f8a8beaa4be88912c542b1d5e677cf81a9714d8a64b718b5f7380ddb8a889ca973a70d068cb72990cc5c90a7e239f0c7e62d060d88b3b3e553665b979ee3e33df3293b97c5f5b0f992b3442ee899b3b1979a4b7d8fdd622d98bb9f192503fdd7cca8d738628c267563d7778b9d2e73df0f83e741a6f))
(br 151
(pk 7 18 0x9df4ea7334dee7fa9ccd8a22d1044568d0672b9f19538ffef0cff828d04ccd9a2b04720dcac50f9f65dee8d24b9cd64a0f1bb9f0d3c867b9d8104e956d678d6a27419cc893e5b3340e8349638cfb84ff4f73a0fa53debcc4e7c311639db2f728a7a46d31ef66e2fb4d3902cd39abc3e32e246efae9e9e5cf66025cc5eacfdf5f)
(pk 9 39 0xb3b13956e09c50bfcf1897c9400745d02fae3c5cf3cb6e728cb535617f9ef254e0c9e34d034c8ac465da5f16dc411dd3276a8bbca88ee93574ee25271718a2cbb7ab1b9ea5db949efd715672d7a35329ca04769c08ca7e070ffb607d11db6e255ee2e57a2ee35ae408e50a2db69c08c4febbc5c81f945598bb5db89163110d8b6e05f57cbf5c86397c52e3a4fbeaf55d1f5b7847dfde174d17a75db6f17189fdef5af6e18b40cf4b75d0c57556b5c865bf7d9cb3911ed732cd0c96bb2cfac0e45ae84859f6eaf59a3e9e8c200209337fbdcf532b14652fc0902652e86e3a98e4d15f329ca3a97409bc689bc660fe4e72f9ab3cb9eff391533b06cccfae3a3e378beaab5c4e35a9a0c9e321d84f65cbe94b5f7cd17822acbe548c256770c78e2e6997c3ef71bde621ffb9e8d19de2e56296f468acd35d27d70253ad71b9ca1f40dbfbc86395c8483226d7b75784df4cc3ec5deebb32a5c0e8309e041fcd2dcae888606f76f8b7095f2881eca19d7669bef331bcbf72867c54fc7)))))
(br 178
(br 122
(pk 9 34 0x661fe796c7f22c670e7c2aa7bca2290a4289f822f59cc4ccb6fa8257c266222972507e858a0042b8f0aff8961f3c2396ff94336dace22bef3dbf11c2933371554df28fcfab6f319cad4e25330ff4fbc1f644839ff45e8211de662670a051f9f56d81c7943e660556379959e7d222b693d46753e8b84b439a286d72147f286238bc120759c4507fcc113e205f7953faa9d67ae866c43e4598fbe2f19de2fb1893cf2f9a8a9ea8d3ea5ef319c677e251f7894cf34f01dd4deac154b88a0c7dfa953db88e50d38ba5303dbfd20a7439bcf36cdb0265ea7de1f7cae90783bb354e3d8c2da3b2af5c88b54d3c023d4dfdad700144741815c6f940ea7853c734a9c68ce9eb6927915e7a2872f14153c28bca1411dbb91bc2c53d45366a5c7d684abfc9e26abd4f5e42b3939ffe5e53d47e791e4a93d3d1cf50bc7de7a8fcf7f991216bd32259a5d14c2993481e17285ed59f6dd)
(br 114
(pk 9 27 0x5d5f7882ec7ed91aa98128b1d94f02784b67d2b669f473d890a65c679c91f849165b1aa67dbf35284b606c47f4469f15798d75e7211d047525bef7255f39eac60dad744736c3c330ca2e99e7284deef12b0566ab3a6c11c947efed4eb78ce644a23bdd7c5fa9a04e578ae808e12458575306c653edc3716e9defd219492e8acf2f17bb9f63d9a9aed105ce504b33eafc8a88eed3893207178a58bdc267f54cb78627d99f6325128256eba4cf3f2149e3f5be8a5bc910a6e5df32d754eb4846899899b458a4f63dcea75096cdc5b2a4a429fa4c08af7d63d42131799a1a679b98b8c121bf9928011027aa858ad108e924111988ca0615536d8d71a93cf6f92bdd7c5fef2800a23b1ccd361f6cf372292b942a4283666332a2cfcf06d535b3716d883a814f97542866ddbb164865be2da6d245bdb16ece6e2933316fef28b7372ceb6378c81fef081e8156317a35366cbe9276dbe558cec53ec1ddbaf73b45eebef32b16c2acd36f72f8bfbfd3ef)
(br 112
(br 214
(pk 5 16 0x2d99efa18ad9a05d9a3ee7ccd3224adc6abf9f4233aa6fa4a4f)
(br 108
(pk 4 5 0xfa3a17f99ab63285)
(br 167
(pk 5 15 0x20d4d3e9ea841770d4cd3412a774da3cf3d425852ec09e5fedd)
(br 212
(pk 4 4 0x1b63e3a27db81fdba1)
(pk 9 33 0x3496788c2e3efaaee08c688d466882e9262af6bfae3597f6139824175b9cb73ae9c536fe78d1b77095254317bdcdf1bd8040e2b5c5188b9c1ebb80a547cc416d4a73dd8d0c59e047d11f8d5bc3674561322f05b7dcfa9a2fa21dc59ebf1f8ed3c74024096ca97988a88e0f9d0274543f79883bbdd4ebca68d7a057674d94d9e066dc1b0011e6ce6ff4ed86699f2b19140ff917a2eba6ff9e21f3c2e0fb50dd897f5e4a2fa12eea108b1f1076cba86a170ab48bd5e0ffd748ffef14d12a7e79ef62ff2527c09c2759ea097f56f9089678f825e52396e2e8ada4d8cfa0be957cf284147f1ca0c091a9e1ba5db005e1502dfdb739ebef5e536ebd23473c7d05474ee320ddb738bd3125d17b809a1862dc731bcf50bfc93ce46a7bdc830c9294e7b349e7aba77efc0f36e8439417398b7d8bef36fa4579ecd279281fa2c1288e3af7851fc5494c42e117efa2472569822a88ef71a58ae725d12859af786a70029f1b63e2a3cefb1495ee63ba0e9d0b8502fa83cf207454e7afbd9a624a796ebde7a1d0bac49b38d8a4b35d3cf2779ed0876890a79f05f485a7255b06914c1798fdd215611cbae91f6e95ea843f6e50e69f53ce8485a38ff7f6cc45753)))))
(br 212
(pk 7 23 0xf566148dde6c52d8dcbf5d2e36da34bbef0ac23bcdee863f4bfd46ba443f15d134121d970e8abdb721d092381266531ab57a4fcf402fddd03b30a8d3ed3d2ef8b716e8a69274a1a9943025b)
(br 222
(pk 9 30 0x1fecc1bf8bec73d981df57466c77ba5c471e2e9f9f7cc0bdbc0bdf80cfe7849a2fa9753cfb1a0343f048c9d5370ce1973ee855ea7ab6558378246941e9b0f81f47056b9d6e720bc8ee10012a21a7cac327ef3098eb6c875c3a1284e45458c0baeff89f9243df4b83343371d1fbac5556156eb23cf1cafc26921f7b9d6df79c68567a209785fee8d87ca407d1c1430b84544700168a72b31cefa5c55c221847223643ebf410dd980abaab14a08143e86748667245233372b02f1be25f89ff13c4ad0c0bf0a34b75d4f5f60a6fce5029d65c4d5825ee2f09a7c27d745605c561800b8d9b453d68ae78a5fe7fb304fcc86faf32be12dcfba25c4b6339f693e9cbcf344ad568d4f850e3ff661f36ca8ac59f856c728281c85a715e76dde633fbd2068df869f78a345090f9e59f8598ce04fab3f48ac378d8513c467a2d9f89faf4fbe753)
(pk 7 25 0xe534574243f14f88b3dbc7597bebcfc41f290b96e14f13f16d9af23e9bdf9a8f1d18d2bddd09143e2b63024f37f8a813041ebf6e83423b35b632ee8d797d836427ea78a4add25db736c122dd097446dbdfba5cf3a667885b13f0ccc25f50e55d2dbcd09e3f4e3e93453d3d1594ce78eb788dc9f5fb7ca43e16d3cbfc75f6dd5640addba8d7993df40bfd757b53))))))
(br 190
(br 114
(br 137
(pk 7 18 0xbb191a9758b74c7a31d58f3706c6f63be536c45264e7e298a6eb5cac37b78756a9d06d429b432dfceef0d6c734fa378d04c628d670189d1a4fb2d6f408e86c704a8466c646afa526cfccbe9)
(pk 9 23 0x9debc1acb0dc56cb1959c4b8e20f3deeaf2a1de966323aebba44e4a2b6ee71cfa9df10af93915b1d7c174617c35bec427658c83d06196bee4647ec5522eef8dcb707e39bed5f71eebedf620bdd8f76dea975f9e28868a911297f742e9192afbcc7ee9629ab751a22c784d26043176a5d9bb9f22c7b7c7f3654be193a22a9c628c62cdc1b3901bcc3a2a46cb2f8dc6b72cc374906c06a78126e3623130cda8cc12de42b52326cdd978e11e3a84ead5491fcbe6b62835b6664daeef89b85354e8d53693cf1d77c3b6b836639279f4f17cd4e795c53630bbcf4a14212c462c7661bc131e0437df094e9d0dec6c5c6ee7cd82bcfa724bcfdc1bc78d69b2353ad706c6e0028139ccc2e570c2e8c2c422d7c4e3890a8cfc756f490c57f7c18588470bfbb1a4a811db0a2b05c09fedba88e6e1d15b519999fc78dd04b17f603408cef71d49f30f29aadf760afcccd762a2848ad4e6609a905c8b769b976f797cc8d4239e62b6263cbe971cdf31248dc3fbaea45699e66c79b1af4fd))
(br 78
(br 137
(pk 7 19 0x1d6813ea94ca5bea894dd8a2b1d26c94882ee9197e96173ecd15b1474450d7c2201afb2e344a7e11355ac344a32660d66b2c233673ba3b4aacdcfa35d2cb6e8acfa86ace3f5bc52d577408e950567701b1b96c792865978e9b29d8f0cff131a8cb344aa64c1)
(br 167
(pk 9 28 0x3e2b0af7cbca867562afba5427ff3ec78fe0e2728622db758eb1ee7dfe9b3c589a1d8eb350d09854e75f036e9ff6512b9f35abdfe0de10bf77092ee097bd3f9ef100d9afa4a6a08e25656298970894d457a5426f911969dee5f0aa9c2abe6b7d2bdd1282b75836cb8606916d8f52a0379eca6256783aec2df6283bc6c7e09313a2873be1335944ea3f351d628ad793deef1bb03615354db1e1b6d6f2ec340922e936dd2be315db7fdce9afd50b0c12f2ba4f164fa9d7c3af1cc55ea015de1b7ca7654dbdce7ff9449ec578c2886c50abef7b1e4f825ce736ea8eb38343ee4394a44b7fb98f435e512d098eea5df3e315af96d095cd7a6c2fa1b97bc7f73e3f5bfe9f46e9dd96af0fa8837fac7b121cf0aff1bce672be38825e2214254437c78e61a42fd43821707e37095782edd10adc4136114d9a86c715b757c435fa70a5cbeff94e096a2199c875e8770126e7abfdba5f32a7caf018ac7e325f73fee09b9fa181)
(br 127
(pk 8 30 0x33b9c72de08de22b175f0a6d4e97303f8fcf98e0f28ccf5dc4aaaf11284694d05d2712aafb298fce6b0971c171e51bc1b44731d480d4763c389b98bc4d6d9156481702ed9c53de2505cd9495f73a78e4a2379eabba8ef14939a344c1457c1b3ac5f72c52a9b2836f452069453cf9ff8f02fe2bb83fd2a38acd693f205e6c55154e9a562ebee7c264f359ca4ee86e498d3a493ac5d4bee429898b93eed61409ac4b36e773e2b05cfce798fdd3aba4ff4f59e29bb8757fc6b9f177745663bac1fe93758af86f8a73d7739ebef1853756e7e279b337be3777dd2c7351580c6f05d25ee3be6310ca794fcec559e39f104ffc137fbd4be313fd7de692db0313cebf726de619f1c136adb25813dcf74a370bc3)
(br 122
(pk 8 22 0x141b7e47fcca5067212c514e058e40b52ce469c8a6bb9547c558fcf7f9ab0d58e3e7af39cfa131d077ce7b108bcc39edef9be4537d88aee9045f07d28fc5f62bc5678717ac10918ef8f52283fd26ad4267249f2c5030c56214ea0dfe6ae739659cec463ba1ac12b39c74d68479ef83c26f17389f05426ea53167a9d47c4f5dd0ca8dd1f0988f49846273ffdb63a1fbb)
(pk 9 24 0xd46b2ceaee06f49d6cd27ca2e40df72bd05541e41c52bc47e4734720b35e60dba54e035bd6741be7fcaf0ebf73b4266a3567019550ae962abca83ec5205d3f2af152883d282bd4c1419d27d9a0da854ef732e49e5143fec5df00ebef9cf1d72456c205d3e091c59be3edba391adf220f9d0f2f38c70b8abbeaf6a9eae74a0e871e7d7b7cd55b8f8241727dc84a15723e22b38ac0f3ae7cd58d59cc6b9e11eec1d82c506cc74a1c6bd023c0292df0683f3541b7f118ea98a4f9b18d1c3f3ddaa0dda7be398f9637188193b80cc5f2f9e3accb19f7a38d6e46b351306eeca713e6e04fec065d5bdeea76abcc1b4088a839a1eed66c546ea14192a9c2641e3df272f36f8360366ed806c74d9598b8958a85f52fa8ef34106ce42f0c1ccab1adf114945df91fdd)))))
(br 90
(pk 9 31 0x1777d4df7d53e5523862731f7cbe51e49ad6f6282e22b6d030a3104748e73df57337ccedd1cfdb8d32e7a0693d36ffb19c12d53e7dc535f73b74e6c71f01b32bddaa3fcf8bbe3967626519c060dbdd2e2229b1502276e88a9e8d47f1e3cc7dce35f705c2b023f76a5d8ec781b0ca4e9ee05af10085d5e834a230889d6cd73f36113286123253517a131b8aa99f05d8f7ca6dcedc5da3fd20fde629b455bdf502574c7a15f514f17114d5ef4093617863299c04b541bdc0a0d80de62a5265c0ed8779f5789dd21f46b77c45618ba7c3edff7b744e1f99d2e2213e5403159eb0d3b9cfba82efa84fc487c278b12154bb141ae7d8e2b0da7e1f650ab9a2b6ac0b865e7fd44e9770abdff07c754fcf424aeeaa8ba462af62b74519706a14171750ac4b9e102957595d2d48646c38c306b15d2ca5119c4e2aaf3120ba7add3704f8f8fd5994e7a3491b8c84529970cd5abc5e56eef9cffaebecc498632c70464afaf4cd6a71986974f5894b74622609911517d3d6a06bfcbe74c8a5c572cc48a2195f639ab26c652d35692d47e4ff3e63d951ae95b)
(br 54
(pk 8 26 0x3e86f8e757983b8de2a551d53bfc9f07ce90eed98f5e40a7cf94f8262114aa75f62825fb470d72ee0d9af33eef4fae63b5987c1dca98e1e2e83d4fce19953a2f910b8dbe7abdf58a7d0bc68a7a3a53507e0db641de83c75e617138f38122130aabe2bcb17d8ebb098171f1bc74a84a4ffb6783a178d02e7d53c061362ea713b57f28cc7e83363ea7c7544cb337d762e1331c7cff6b0775389c321fdb288a2444ac4056ac6f4dfb81dcf31d4fb4557a7589dcf70bd45502776b39755eb176633811a4ea0ee4f28cb85f145d3f021317fdc6e2ab3cc4d5a6ca2ff5d93c1dd2e670c75ffaffdf)
(br 42
(pk 7 23 0x7ab9df562edf0eca51a5d59ebb39c6e434adf2890cb89c87ca6dd1a39955df884a1d9748b5f17c9c8176fcafa1d85b4cdfe63f8df51eba2816d076fff7f4d38f5b4f566dae84f678f53b2bb0771287cf565f13956c5fae0f53b298e4ebfd7d4babb4f09e7f22df521c08aabec73feedf265333d58138bbde5168ab3e3b)
(br 30
(pk 8 20 0x26cbe28f8bde09333c6047df782f8e3e7c5fe0ecf3faca3319c34bb2dbe1bea1bddadcd577c737f9c66ea434bb989575d4ee922439b3e9386776a77985c23c75dcb0dae5d19f4a015f29c71c4066613139efdf02efab17ebce62201c31965db65d0ef9e0cb8edb5bde6e4c7025766266db2ef3ce6924abe411c4898e29bb0b98ea22df1e186c7490f1c1366001df789c32e3aeef9e4024e7bcbef313bdd2e6a2c6ff19c3b31c2e5104e6dab03b28e4af163c2e65c5)
(pk 9 25 0x1965b6ca4be6629658168a515d8bb86c40f328f9674f01727e187c273602ff4dc57c795a2beabb28a6c9f1a0fd383e4faed6f53e2edf3fb31fccfa6e32fc8ca5437bb016186e029d436621e3f6911c74fc5f32a0beb7cf28670e6c2edeacf5b099475c7669fd45fa7e78e9ab3edc2fdec605fe9fd97c7cfed8a6c0b82824cd4e3f83ef6306e196e5176997b19d90239386775b7d3ee30ecff8ccd21765f34edecfc5cca17e087165434babdf58f3e588cd6bcd81f658d26d77be0aaeb863729e6c3e5279ba489eac75fc8eb1dd1465971d76e27c2e3ac8737be1559952ec9c2a98ff674fcabd00afdec7cf0f531e0cfafd85a2e0ff8f3c1719c4e0eeff4dc0805e78f94df3ca3910771630e717f17bb7dd662f6789ca22ee19cf19dd6b5df2db8550e05fe1f2c4779e815f559f4ca8d1383b99aec672f8ca093340259fe25f1a44e4faadfe514f5d)))))))
(br 110
(pk 9 27 0x55872bac25cffa8d150556e6e0a414da3b3dfdeb3cb75584d44807cf865b817f731d9b9e05e7abe39857f47e8d418145408f0d7ec719cb0afb36d719956b3d741d7f21f3af3c3aeef1d36ff3c9cf69b741a3abbabd66cc3ba89000e2e159d725434692d76dfab498b8e83bdec66dbad0a2bc733ac773f3def6128e1de7dd80a14dcfb0b741eec6be2df67b6cd58b9999c73d7c72eef09762f4d8c2728c84d7e66f7315df545f511bd17ffc5f37a14558f73ec20f358be1add029fe14d7dd615430ee14e34a21715e2605fdcc7034918a09aafce2638fb6c5f793e58e79665dc66ab969ef367b998698fdd17ce80abf51c0edd179ef9b2882ee78d09778a26605dbb35c0010ed36792ae153d374ead71cf33779169b59e0d6ab75b6815aeba3333b849a1d0a2d5a15fff4d33985bebdc72dd44714986f906809f7df812ef1a6517bdfe2aa24005611f833c2e7f6ba5d82e531de99e3f06f0bec45877edf3d7673d982e0d3df027dd5024ab7b82eb706bb506d5bf7ec850f828a459d63adf64282a0cc58e6240ddd5ae8165)
(br 222
(br 214
(pk 7 19 0x16c450d8f05cca1143424dc2a3eaf4133522939e6f449be0739f7686660bdbcc7c78bfd20fc91c5978e99cf1aa75f1bab4814e55799b1ee99b779d22ae7aefc405edec5d4486f2d6205df65da85746982ef181)
(br 86
(pk 9 27 0x242fc1256583bc7709ca0bcd3156c4c77584b855e62ebea7855692deb635bf17196db451e5068eb6911408e224b7ad2a7214b6372b4f0be995490b3d384225fb18b96d73e4326eb79912075c3788e660494d9c99e7584ccc1ac6ec2a1be3944ca8d06bff1e3f6e1328a8f2bfb6d988a7172b7d435b8da377d591a5c9d83b2d81d76fa238cabb1d3961496aa874ac521a9eb1edb3f29c5d9d2d75635f090fc3abe638b875ddb319e3c3f4b8996bd08095f216eceb0ecc7114477f6628697185d30dece57360ebdf2b194d08cba6be509983456c414c702adfd22f933eeca26568a45a9d449fb5d011d1699e5563c85ff157c97462968ad5a77162e2857414e1b39fe37c71894a6ceac73926ceac749e7d5efa827ec6cc69619eb854ebe291342804a4064a9739331119f89c21753b4e045f2df42fa92522b014615d284dcc53604b328809a1e11f)
(pk 8 26 0x4cd9e576bf3ac26c757872b5c24004b5cef5d85dc3fea14cf0264812ca5db7ccb8b81a540a18abd5f497081a6ebb17fe9fb639b98f4ee9159fe062fb1f17237dc091f00c2e0f83e1255b62dffda914f471bcd84a6eaf748ac3ec5ce83211cc737bf7780bc28eb2acd370ff81457c4a12cee9b7976bb95634afc7c77cd8c548c7793717734de54e7543395e292ffaf437fae04a6c99e0a920fb925aa4778df1cb78dfc8ed59761d5f3d5945d35deea134f84097eecf22c0020de18cefec1a051eabed3b5edc7282f3d176e503b149a2b1bb15916bfb73c76c96dae9e9f8185debf0f8ce18bd467bb34c8b3f6a7b75d0eb3d426890a89b432a8e8adb8cb411cba654b9ca3454a115050fafc220bbdd2e75157d4da90ae3f8942be7897dfb1cb3d81)))
(br 122
(pk 6 16 0x3710da625f62af9e7fb749a005de73c14a2335f6558549ae9ab3de40dbb2ed742af75ca6e2eb1cf0ece550ad7e1377c41ca94c4be835de050fbd47981)
(br 167
(pk 7 15 0x53577a04173943bf34245126a9ccd07fa79e377e50297cd5f6748266b9e2c77080b8294533d5a54e309ca32ef312b04d705409f6f15256cd4d9cac7824dcc5d026705dc2793d4e2c3a716735f0cc31cf2a7aa4b117ffc75bb4bbe2395f62f779cf708358e9bdf3e40505d36ba32df70fd7bb)
(br 206
(br 78
(pk 8 29 0x53875fb82af8ca8907c5ff7f91e71cfb19cbc4260307ceddb8959c5e223b10fa0a35d2e2487376f218acdcb0976c7868d748ad5e2f6e951ee099b19019776c43093f0eb3a21ddb150a0abc3e7ba1a890feda9da95e622b355694b4005448fc6e095210f1d36937628b137ca3e22f2921a9d42e946b51d1bb74a6069be5f4ddd9a6db2edba3a7e8d7494f08d4be373debd0efcc73dc06c536047a71931f89098ea480f974170a2dd7520cebe562ee678ada8f96252dd2e9f96f14cdfe8646a2b2f1b97547024fcbe411ff39ba5bdac2386e838e72410473a538e9ac27f43237035b)
(pk 9 32 0x2b1adee92eea80dee7ddd539ca05b2b1b8a46e32fee8fb60903e55be231acd07fa5eebe04a487c8b5114e446e517392abdee5bbf17aeef117cb6097f8bc9ae5fe7df5e1808e7fada48ab743ee74b9fb788ebc9891345e0b9d6bb833d7e87f2d0869833e34e62fe6a5a5d39fd2c7a1b9c261d8958f5581d94e2b1f3c9b2342e7285fb7bafb1e41515dc5e737fbc48dbe9b15a4bfc7e6a972539410184cabe789a374762f2eba8975f2c302579472fd027ebc29daaf018aca45209372f298e54527e2f83b2deb6dd625fb6e3b3c5da623cad8ada9d23ffaa24b5febf081ae12ac6e052ebfca2f13ace79d914c14559f7617dbe2f312d82f4286fa5e56a916bb7d76ecb845f5d067bec1c4f91f2da9d7c0f6dafc742423ce5df7d8f0897a5c85fa55817510370ecd363afc570c0ecd3fa508251a52bfd56e957e20767ddd86a458d6c55e92df791d2f24cfd5fa86bb7eca13ec097edf2dd22e3baf4af41c5a7427ec562a67))
(pk 8 19 0x1be41355b00e190cb613e7b1721b945bd503b16ca5eedf5fdbc3ff2808f1a745f82aebbc8d28a3157bafcba111f2377d5ec5d7cb780e2f6fc6f0813f5c350be3c8df1a101f7798eeb17339045f1f17a6dbfd219c6e561c58be1717e18444c0ba1b902e54e781924bfee51ceabdde02eef790be3f7e3dd4ebe1f3945fc73117dcc5fbf387c4f2fafbf761d60ba6ccbfce524e686be05f74625f67ffb9baf7558bfbe07c2e55b1e69bd4e133bbcc715b1e6e028ad76ad2db1bebba6a67ac292816ab9ee17fa88be0ba4ad76aa052ee7bcfd))))))))))
(br 114
(br 210
(br 166
(br 153
(pk 8 22 0x1ca5b666f317926667e8603acf7e33f9167bf3aa238c25b2ac5bd450193144fcfb53157c8722a96d53c624ebe0c925bef8c6dd7ca0c945bc18347f49978e95accb74b0b2fb7d35ce53edef738a888dd6e7e8dace66d142a1b2c6bf92db10c8b3ade3cae7d27e9f6a6836f411274e48337adc7db7abccc6f31eeb2d0a2b59b5ff216f2f2d97cbfd4513ee9f6479bb243f0b49244dd3ca512362f39ff4b651791aec219850e396c43a18ccc17b)
(br 159
(pk 8 20 0x4607af9fda345114a3d288f9301b4acc471b79fd1c9519834ae834dc3094cc1638a0c1b0c88e50fffb1ac181c6e62cb293d85a66df2dd0dfcd5e2a4e7b6aa19c8a8fefadd723c6d079ab8c0e8d95c3f25bfad8db57b7439af5f66271b4876e0f6b1e44b1a7d467cb30dcae54577239290d3cc55b386ddad1288f4346b7af91bc3d9a22792366de62a0de7e7506aee5749b58d63793b03796cd1525af90cc5ca66aff7)
(br 177
(pk 8 29 0xdd5f5dc7e31b89404795e66a4a7b0cabb67eb9c1a9324858165772c78af92809f71e9e8668e757390142bcd8f57c1184fa948506d18e5c5a773a5788cee586b3a9dc3b9644cb5b1f66a8f96cf04e92b2c8e191add65ef81beefd0367432ae6ebd92488afbed50ff2649316324a7573b7ebc7daf9695e1f9b7b598ae31294a2bba023f23c923aaf3f8faa3995dc19fabbb53aa1c195f9615e4af8955a3a5f3a9bc1f99e7cafdf79fb967033c769b56e371e7dcfc6157acf24befebcc16cb32c898f5b2527)
(br 171
(pk 7 16 0x1a9765fd6d488264fe7289d75dee931a98c32096d0c77b40754fa6769db7f2ff3676dd715190fe4dd36dbdd996f1a8e8ffee0dbeab73e6a67207290b09da917fddbe7b86ebedc656f217ea7d7a623af6f8f959edee40d394ecdb0726d6cf95259ca43646c9c222f47e0d255b94fb95a0d57b7c8f3de6c8cbe7b9513827ba06859eeea06adb17b)
(br 192
(pk 9 22 0x8d6fabd240dc996cfc32d40e625fcc55ea4fecc4643fe8fed6f9c5b29738cabc1f045432e47d42379e76cc880e6ab7ad05f623f350cc157bcb6ede0bea496a981cd444ad82373b52ff6710cc320c793eb1258d6b4950ccffbf73d851662511b34ee835b1911c117d1e29139bc5279f71891d79ee9dce573abc94548f2fa0c911e6b49568b626320751c94795f41b91048d570c663fc9fc86b56b10986ca9825b04d2c93ee3dd7ebc3443925bd7c6e3d9c50a7b9faa63d8c20d8dafedd373a0b8c6e0e313492488be96467b9ed98cfb4bae46d9bb56c3ca3706ade3f9ca935b8daaf1f83c4e09fb97c0e5b416b3657833d3217b598a4ab9caf5f3dcfc5304fecfb4b2cedb199b07f66f6769b89dcd97bbca3696c1630b5591c8ce9c99370657c10dedc7e498dc3c33da41190cc31f96c6dfeca4e76fab7a0fdc8675356bcb6f71f95191d0d2da9d)
(pk 8 22 0x9b16cfed881ccc079bbae4d9d16dabb479b766f6d64b3752a6c5b6a378a326587b4fa8f0897e48f7ce333e7eb0c0e291143570881f6efe2b4b33d892e7a3e768635db4b5be3ee085936b3949f2c46f769386a7d5749be5d31abe9ad899231d375f2e25f5151854bfb14ad8b7da13858a52c3c46fbe649836cd1e506be5fd9d39b1138b0ffbe0b40426573ea192945fd97dc6de99b9f058d62adf1bca495fd99b8ede4922290db11ac641de6334b24ce54b5fd8892cc4cc54a4aed431fa86e334d7f636a4caef33583f7))))))
(br 178
(br 159
(pk 8 22 0x670cbd96e04c9568ce931309a2776e1609d85e60bfd1aa04fd130582f04d605842c17b132a41adcc46915251c48c675fde604bcedf0c937d5615f0c88a378f293b5bdf526af0df9acc42bd99b74ab05c89ae1b74670493e8d63c4d394964f7d1261e222a94691aad609099caf23daf99abfdc3113c723bd997b99c36ea351e3582a1b7b8cf6e2c2f6bee93cb1e8d256ed08756e97c6f7d5bcc8a824729fdee23197dbbf51079d8243c131ec6fa15b8ce5bf8bec289b7b0596e8c677d269cf5b89a4a07ad0c85c6efd2349b35b)
(br 165
(pk 7 26 0x79fbd9a0753a37f6bf419f6deabd01251fcd16a06f7c545f72fa06fb47d99065ecd50afec33b62a9e258595afa5f76bc4fb0aa12a6b627958677d94ef6406084d4ed98d536821e0793df4bedff7)
(br 177
(pk 8 21 0x1ac48e1d429d54c1275fde075c7f49a854a30a6081d779a85be7b8ee37954b319e6a23874960c46f71fd6f1973d787bcdce789337b2f71fc64e277cfb66d9cb74ebc159d1db3494fb2cf42728d060d37fdd11ccd7c0d20e68fe7d8585f254b6f51a22c78c9acd923ccd6741b9ca173b1e4a1eb6ed208ea9c956f33860ccff054cf9a68d27d64f5125693d2d0623af5bb5127895bc67a2b9526ac6d106ece8d1aa33d90da2abc8d4e8d1bfb235075c1fcdc4d316ac6328d53c04447f7a55b8afe2494bfda35578adfd82d5b836373dfde7bd9bb779466b668a579d8336f7c1b9fdec99bdc9da029ae2581394b6075d7719527b85fd)
(pk 9 28 0x311906c232de2ac6189dbd8357136e99f2b5238db7f69da0ace462a37889fc87cf9c4ba90a7446f799d9a1b9f5638b7a37be41d06f3025a89dade808abd959c643acd07f129b310af3e22a49b04ab42b58919fdec7b04d9c1a31754188fcca9b518d78754934f7b9d88a37193fa6ba08679f38b68aa54e04ef526e246728e1b37fcc6b5bc74b63413cf8959d185c588df6d0c7be6c6e0e276d507f4fa9ef0bb541b5fd6eaf50a9fb41ef528c7f14cd9bb1e83190ca9fb48245ce232ab39370c320e1954da89b59d1e6ad87f1ec3d8caa7370e362bcc9ca6e36d1b7221f3b1e51ff8931660ebdb795ee8662f795b5a434477db833dcbe8ee3434847057c44e51fa0d48b74086d0c0eb83c7b269cae25e683fa119881b4bf795a1a88e59cc6a9911c75ecd506232a61b419b2a299c4147f445e3ccd06b949b19419cc3335b2b0a9a5bdd1dd261acd2a2beb0ae08254e664afaa243f54c0e0b92bcc120d312599a9fde56a1e8a15bfb05d26db5392cccfeed0b))))
(br 182
(br 151
(pk 9 31 0x1ca52815fc812b5b8ad13f73a599d26eaf19a44bb15ba4bfb350904e9d21ed1462ddb9c7ee139787faf20b453e73d3ce74789e3bf5be1fc0f3719337d3141c3850dcdb1b86c86c41e073521c189ce773e2b41aecd4fe56fbc3f09f7d4b34bfaed98a186525e13f7ce7c1b5457f4df5dd796ed51d59ed146b7d42dd376fe2704d1fef241e4f235dce332928533ad139f6a111c111f3bde23c5c0f2d8c8487afb8c4ad9b6fb5ba367bbb1b9c4faf2de095e12745bcd2d76e979761df74f8bbeeaac0d96ccb0927a857f17b3591c2256c116d4872b5fbaed7f3ec343f9f6458ea09ea09508fb0d5109e451e14d699c089e30a02076a8c89ec4531ae91591a5ff4278afe8472dd3bef27bc0f5bc44f96ecfe3286112b06c52675e73b57bdd0c57c63ea8a1b111e1a07669cf978a44fe58fe6271fd179291b86b6c58d5c5ca8a621b405f4cb3f823a35be37ed741405ee6a643f849aa2f270247f46049b876bc324b06cd31713b8c92df3f659f4bc8c6b821ae5b119d0fe628323d3d4aa5d21fcf786cd74b35f)
(br 124
(pk 8 24 0x538bb0fee5396ac11111a12728dba7c904edb9d31fc75ac321d7209af32ea615d38fb5385b50bc3659f7ca153918370628a1a0fdc6f8dc123d7f0fe8e62d8ba7cd62fb651aa11c89924bf9623d449223826b3a5db52a2b2ca9961673e1fe0978bf1d5dd78dfee22235b5215a26645b43a72b548f556a88ea93ba036fb6589a751fa4ab42c56b59565127b175d82c4d6aa84fbf70f5f765bcebc8f036a7df07fcf8a6edee7925b5a285f7aa5bd84df47afb1)
(pk 9 25 0x56e35f96d6774ba619d57998c74b9ef36e2d53187fafb7896c119d99f38d56096a3315bcc2b3cb5304a9ed43fb3c5caf5229f78d6dc53025faede6af53aceb5c3f84aa6b774a05ef1f82d18d46371e58d60c7d2f1135a7723391cb6e0ff2d5bb53ec67617859ab9c45be46b5f8d2409bdcbc12336a33b7cdf3f95a44097292a9a04c611b154de62a2b392a6cc8b74afd026f0ab0b3553b8d6e3799a871e3e96d5a5eb5d02df2b6a664667c725e15adabf34319488c1ed4e85e3952fa15b134d5b99ac8e2aeee317285ed4bf910a589ab2d1894fe7d916797740f287ad740ea9a6836558de837bd7e29b70590b8b88e9d441fda9a6ade3ca7db77bd06814299c30fe7f3940e3099bd974c867ebb59c120ff0222d4cb3abf8d4f6f2df8b8ac6ab38dcc5b4d06f53ba1bd771dd063a7c671a3ba18ad4e83815ae643753a0d5315bedb82937b9e73f4b64587ead53a75db76f0fdcabb0ffaa0ff6f2dd4518b860fe472ca98c60bb71e44f81320182d532ac7fc6159c67fbac46632c7a188ab703bcdd22bcdf9)))
(br 190
(br 151
(pk 7 23 0x668535326662ad06da2bb483a3b2d017beeced6244f523561ef8444ccb8221424cc616dab5960f4121ea8c84c4e06fdd06527e1cf8cc971280947df3f4687e9453aa308ce198fd0ce1e69473eb55eaf7e9148381b20a1a8445ef240ecd19749ab2cacd51b5dacb5b)
(br 163
(pk 7 22 0x610b0dabc94ea32f78247e5afcf148be7fb62da2c0b493d48f29388b7962d8d4ac7e324d38def1b43f6bf4db85034b7760682f549e127dc450d5380c8b428ae19c6dd579d524fb1a9c1d9ab54064b68cb315bbacbed)
(pk 9 24 0x3e57181a7222828d9a038ae18e58b14ecd0d9ab706e4dbe1592d97672cfaa02519f8563f185d2e303fd076ceea24e09f4afb47512d18568675df8324c8272755a0ee58ad2d1fa0c0632ed5f0781e4bee5defb74035d81e7e330e95f19266d2bc6ebe1580c0f3f308f94fead0ee01aed567cbda1e583127cf84c8ce777e8cddb9a0cfd09aaf3a8105c49959c4933b9f2121d1c5d46e5af5a3355907b68d4f17c1d5f821319079515f76824b508dc4501b2c5567a5a1a176654f045638a776e87f664980fb47396190f2b1f9b28d8cb2cef23c1713b55baf15083c06c5c94269622b6a46ad9fcc25faa11594e32e314dbc987f822d9bd32a7038ad06b7ab46633f4712904f69ee15fdaf16cbb768dd98255bfd92c5f41cb3749e8647b909da94304823bfb53aa2863498df8c5f5be594f6f29e087faa15aedb6f7333edd25bf54e933f9975e661fc56a1252f99a1a4de6646a9a48b5da6782389d2d7b88b4f49adc665b3227ff60fe912ba6a7151596d426255fda74521372c52ed57dd8be5b322b27ba459f96af73e9caf49fb86b5)))
(br 110
(pk 7 18 0x1fc8bd685556b3d068119cad7d299b289aae7afea2ef9498ad1509db99be52618e6ec218fde7d5fdae354cf1c596f76a948347f62408cd366324c3ba248118c0ec1ad46749a7ae99f5e45164485588675176fa3c5dfd3fea876dcc6810c6e50fe55da9b6a68ad5624d9886b25027619dabf931ac180cd523cc8ee78d281520d7bc2d)
(pk 9 32 0x1d21d85a6c05d8422d482c76891142687abc0185df9672b8103b6a05d3bdc2efcf59e165fa1196162a170b736d14c4f2ed290c68b5da9c2d39e3182d0d2893455382fef289e5e2ef16fbb47856ad7287eaf2fea9f589b15e675a1d0b91efad43b065dab5490a4dd6f3c09bdc76b649767bd6fc83b5a5436aec3477b9ebe169cf40d382cfe18def22c0b275d4945c0605f8b71810ecb45a17b91ea7395ab6b87bafc066c84d2d3f9e2c8b2fcc6338d95b02d0d6d944d392d55aef5ab5c17ba35768fedb5bd35daa8103a0c1b01afcd552569330b6f8ce72c9902d5394bed5658bd017d3564823b89151f5eddae647319e99ef91cab7a854e5ae8b134fbdd17e4c1f96c94bf5aab147c47299ca24bf679b6d573c3b20d7eef523bd3afef36d88ef863dc717b64ed6f0ca5b4bf2adca2d956a0306c93cb7bcc618c72b55f80d4e19e4dda61149166a98ca280a8949a0d6f14f688a158c272b514831d6ad9aa4c4c3afae5b426adf716ccf36357c8dce51aff7761240dda65d38bc2f6b3ae2f82f763bc348331a4ced31d50bb7))))))
(br 216
(br 166
(br 137
(pk 7 21 0xc43f663712d67ad3d9072d8e6e674e53c98bbbfb529cbb521e3e5ec0cbbe31ef3d81d267f9a25a9d5c1d9bb112d500cc536b3b1c6d63cd47b66e36a89cafc4874c43a8c4e66547b65b8caed5332f17f372ff04077e331a8ab166ad70195d7e2f25c6c7b53b34e4aebf4126fe4067cb30fcaecb52b3857137d4cd4afa036204d4a5dd7)
(br 127
(pk 8 25 0x1d00eb4cdb60deb45ffbababd6e42b16398ea407a70ffaa75325770991babc4ee9a0cc4633631a70ce3867571e74c38d68dd8e037d54e6d79847df97f2d13b556ed43dc29d5e69b539a8e98456bdbccd4448937e6a96c6857f13c6573cc366703285f64cdf16db1a6d79cbcd06fd4e3d9bf037cb26214c29213dee5a5e568ffde1c4b56adf95cc4067506d6ef7ba6a75ae0708e20d8e308dc1db662a759dfd998e96741df8da3d9f8928f20ccea8bae7ec752101327cad35d30ce8bc9b8c937d6b7a5ab75398b5bb)
(pk 9 30 0x106fc2265a3de5b6c03663ddcfb0bdee742888fc73b57cac506df51f8daf974d4f0425f70d3260d8dc2691e7db93dc6e93558e79c35af851566b42a9c891b30da6a1ab9af203efcfa0c73ed55e67377614d3abc6e57b57f6b3a0c7b9b0fd1b6caef30195f7fec81b4b0cb2c4db1110c9d01937a2e81231fc3f4da9c3f5db5589775e3103f932c2b5e46e430ade3738b6d8e91c188f349b571072f1c5af5f7ef601fd4e30795c55674153838e3373692cb792aedec5581fcb342da99e811b8cee3416dace7d65d94b8f2c73b53fca6d76a8a7f639c7aa1bd76d536a3b209eefc5219376aa595d99be3ff313ccb49af6291b891f9f5846fcbf8ecbf570adba6dad697e337b1efea835b8e81c3be65fd0b4e25af7ee7080e6e3198431865ef34f7f784b85031ecbded8d40e11c7b411ed9afc3f6a33571aea9ef375a3119b520efcaeab12cae673451aeda37cf8aedb1f91999794e190477d5edbeb3a0ccb0720cbc73e65066c669b3f2597f19539f29d7b9284f7788924f9d5ac56a3306967323f4b5fd8366fc184dad2092ceeaddc32bd36116a35bf79b3432ea0d9360e352a369180c962f8d)))
(br 182
(br 175
(pk 9 36 0x80875c646c5209c89dee22478f2b1d8a92075da0269aa743cb2debb0d2a9b16e7fe24bb32a17d2b8e365dbc671393b44735a0c8b1850149038ceb6889ca36bf96d0c1ef3e24233febcfd95d98b34d5bdf82b5e9b7d56c6874c4659d7b20f7b98b57ba607404fe69aa12ba9c64ac01b6f6ad68e5b76ee343cb4198b25b4079b32d6c610a99119e22809ca1cb42a22524b6c68f7ad11c14336c9ee4c55b1387f812b1c705290596835383d0dd49696f1125273e573f87f864597f6e69a4b69b7017d7ed450264a5b24e2cd9560ecda79d55ea75fbe8cc98e5c4bdc19414055141d9c82392aecd36ff9da9df56657988e5ee8693223dde59260d8d0365a6653abefc93fa194b4ac6c5c68d20def3646cb5094e4e571dc320a99c51fc5649939bd9b12ee91a1a12fdf7057060757292f)
(pk 9 22 0x71be8950f1ce40ed491e2bd168114849fc1598c45185b63f291fc34cb6384f517542b0314831e5d6a021ff342966b6404ac730c37437123092a03515028ee14fbfe8561f9baba0c4af646e0941b6daa6615c303461bb0ae3b9ab51486062304a1e5b113c4e5de594824bb66cd03652833f1260ea2cdfc9965e0195c38c3b57bf49bcd0646978ac2b578be3b9f598ae8d0acbd6c7bfec3057eff91c486cb5761581b7ca9d1dd6c2f86b7b6d2d0480c7e830fc5ea4afcb19ddb115aa52d74d4ef3114568357e6838b2ffade98834ad862bcd7412918dd8a4fcaf6609e59ee6dc341079d0adb68d4ee3a93337bcc7e5aec2bcd3e97bccd993df76fa81069167f18daae9a0c7e190315a4cfb8ecd057f55ca8a23db5b145d26e2433366b15237dc6e83545659796f5dc33351be67dbf07))
(br 178
(pk 9 27 0x45edc1a935b719266316ff2670ce0eb5fde06b541bccac5b49ad73aa6ba488a1fadcdd064ede607350edec97ff15babc7efa93d244513e4c0e332d99d068ee334981f8cd5e6561ef19152541a9cc4dc3766b6f3355b18e32bf642d0554eb6f7b9f2781dc331b78fa077992cd43b1512adabd264f093156e4ed6b81deedf6aa9d5e4a4f493aade0979e682ab71a19334566666989a9c256556cab23ca43325ee3393335d45bbea570c2b4f799ee66670acfcbc5b3e96eb60ac3c2619f25a9f9e71dbcfb25e7ef3ea791e933ca2c6a0d80484d6e1dd6948bcfd260b49e08e1fad8ccd4f4499a297ba8963c9dc9a0d6746bd96f998527d37e254edb1a6bab1adea251af6511d067bc24c89e0b9d5ecb8d4e9638d2c5b3222ace83b701fccd14fc719c2379784ea0d01254685a632dc5b54490e3b8635b09e639aed44b04766bcd5e5b417d338079f99253a9193e4152a76f8d9494329dc83dee96070dc3a2be25a896a76641f3adbf)
(pk 9 30 0x969b4cd4a1b2c6e9b0fcc8ad529610e164cbb0efd49a6cac93665799c07a6c44ad492685752197a3496a6eb5a87446afc72a12e3f090a933a4b17a3cb63b2067b9125dbd43f76324d485b49322e00263c63fc6ec6b268d3f8a7746a5b5d8680e96aee6b9e2479c38e922bfc435ba3172634d7a3c6fed73c60c42f8c09bab5d89679b16c0ac743d4e655e33bf759caf65a1b9b4526f2be140e7f0de0c6b0229359b0ad241b6b8bf37355de3d685a559365f99018bc963f0764cf573d6f4096c32127cafa2f24d6c7eb780ed753b794a71fa3576c5d2d497e0e00d76a5bd4088ae9abc56925452292ac4373dcacc72fde1f82b376e87e7f2ec565b276b3a5b43ca1b47712ede7d6fec37e24623255486e2f8305bb5ccb2c120d4cf19daa82bbc704cfbf1b9fcab2b40a9d6f1f93b2907f2ee012b5b0ae842b339f46e5b093e978125b4088f74ab5b7))))
(br 192
(br 166
(br 113
(pk 9 25 0x13a6c1a47bdcfb1fbd98b18b5a46a9a094bfbcb0f6c58a62c6ecb05a77d3b5446323c11e745a8829b41b9dc6c51f98bd529960dc9bb43cb52f25a48f679317319efea778fe35e7673b324b0e79dd4c162ad4a887e0df6e3674339646f5459cc5af683251d1233c969b8369c7b1a4c5a6db693bae28929ef3a93f736cf969cd49ed15fe1598cc634e324b2549a531411fdcfb9dc6cb25adc5e0f3e69da86acddb3604d8bf7314fbd537a1a0b1f5b08f6640da719f381b3a33c511d632787754b0f6bdcf91d4a4197c92363a33061db6283daa512f3a9c7ac147c31198acc5e7d85e1aed0cc991e27412b42ca4a86e73b6f2b307835ee6b76a0efcf929c4b8554ca518f304ef0695b8a5879e6c8e76f615c277b54cdcf3a6593b7bd53316829317c6c8f468d66c544775cbae4e154ab64924cd98bdf)
(br 61
(pk 8 20 0x1c9d9a37404c49683036b6a72a78e6fe580ed57265df80ef66ab2c63d1a8e3ab7f263bebde6cc10b74e82bf1d4984491ed43a4154c7faf01abe3cbbe57ff613b5f8311ba826a2bf2d94e82836f9f8e4bdda1dfa35beb10b713d17d6aa456d62b1d6e6c836df7bc0d9d04eebafdaa9354e181dfaaf6a1d9b276c795e57b5cb2fdf71c6b4e35258328e0f41b12bf7ccb4bf7)
(br 217
(pk 9 25 0x616f284e039f8584faaaf01e6cd52f18a6d07b4ed1781e4ce4179893a9fe8e4c506937c9bb1c65bb49c175314ff2c713b545ea9953e4dba754deccbbf092f2ad432534714da5b2b704cec98a6371877e88688f1d5e27a7323a6c57953afa112d57df501447016d78765b7e1303cbc614d92cc40e4b71c3fe595e46e0cc7544479365bd8f62fcce7b18f9dd120357e168daf963b2d11c6118da2ee4754c1daf1b5f5aa4b1781cf2c74df18c46a7fa72fcbf88fef01d11f6cc861411077c615f18ef2846d4c56c0d7225316fa3c46a2404616f29042cb66a8d769d12c5e6afee0c5f6f2a5aa99ecd7e95f8e4176a0df5f5a91ac0db1629f5369d8fbaf418e1629b26daabe4a34ad4a2355aa9fd3d9069d8fd8f3a418dad562835f293538a97e2395f8e1f75e6a3f25bf17c37bed26c70edf87467e8679daa63f4d81c5fec89d97c2c3f4b15a96af13b624a7def8d619924b7d4d87e741b669bd836fa4c0e7dbf63c3f7)
(br 74
(pk 9 32 0x75250fb4cbd92d84ccce4338ee9bdef793404166a97b2c20fe8e9c5b1dbe0b59ceb2657b365918db7e620388dc1b2c613347731326e1bc12ce5449eafc83763e5bb4cd1d98e0f4e038daa403548db2d73edf4056ef718d960b0defcf24b75536131de30cbdf41392b1d844e31bfb5f37fddcfa7728a1bea6d8e3a538dd06f71783e2e6f9ca182c1a3a393119c76ce9b74d061b83a584efa6308f63099c92d040e620b659db8bbdca6a65384b410778b8bcc5befa716a596a99f21b184f7f4c4bdb3e41c6ed55fb8c59e9fb4d59b02d931f54bb5aabf7ba0a6c5f6e5f8c5487967668c2a251d82d7bd6e0daa6bf178ddda8329d881c3d51a58f33ff65a7e198655e88e36a02e9fd19c313883fbee0b02ded93314b496f19ef8b8aff72bea663fd9487294fa7db09d1386c7ee57c680ebfcb39d89cccc27b99c317fee7ec8e7f6b611ec8f0418f36b2c2d9346b9e0f5bb1729464309fdc95051a358ab8d492329fa034cb9d1219eebe8d3ec8f05834e69c82415f494317e360ec06dcc7309ee671f834afe7c5f06a4c2c5f0f13875056cab5)
(br 230
(br 35
(pk 9 21 0x63d4c47fc9367f0ebeca4f6b3f3c3674a4fb07944795f24f5fc517634cf1fc33370427cee676540f5396cfc4d74a7dc6904df231d39e78a944bec9e5b0d218673aa77b2198476ab70e9b5d32fcfca9926646d259886c3533f4823586fac047879a6697875f41a93fa9aa3f3d89cc4a81a46139173bc748f1532e1496b61b2d67d9c9199da011546b9c4a74828f1f61e709afb8d58f1d8949d7fe56b2dbb58e370c8d59dfacb4d92c7dc119948bee52d4c1b62ee9ace7239c5be47f3104f451832f7ce59d3b91989528e7e4da08c56c3c320e068c679a70c9f5a98be536e75792d964e296681e0fbe6119a5aa990c35bef74d988d69b5b3e43663bdc9c13cdfd5f96e7b93334a76abf06c0fda7b94ed41b5fa5aed393f8b64afa2a76afa926cc496bf3787e6a52f97bba635f64967b34e379dde5)
(br 9
(pk 8 30 0x251c94c1148eb1d670c8e75a9f5b30da4a67fdadc326f1469dda1d461dfa8d59a3920f3b3a137d56eed03a9da2273707609f879cd2f3dd1b2a830ecd90a9662df149059988716c7dc11cdf30a6c96493a42952fe94b08e83d06072928b9ee43be4b7c941b5d77ba3c51f7d7e4ebe59c07326aed1ab129e0cbf86c53f3bc70d4c8a34efa8bc3abeedb7007244c9f73ea0d91bb71ebef370c3adf8d08dac626f41179c592d75c948079e52c54691a8f39e1eb721b640f2719cd854ead85fd1e483dda8d63aa688e08e27578c207931a699a9d2a6c265218dedd332192f24a4c94ccfa9c32cda8a5fd9b5f50e8ca0d53179ecafc776beab70c86d360726c9d4e133711eaf0c9398f4e07a9df0bffdb109d4e52f720dc58e989ffd)
(br 48
(pk 8 22 0xbf89a6d2bb2403c24927bbc4e6766ac77c296e273bf4493c731c273af513c5e8f3ea931ed7d0fe454cd6a2b76b69ab2473bd0aec63dc341cdf43119d7b89e6cfa955fdeeb741abc4e2fd397f5215228a5bf96a228b75c1b3ebdcccbc3a6f023adc08ff5674b4a54e64b3be7de7b83673836fe5b071d3bae35f74b7ab12da1d8ddf2d17e6c635b8bf8c429d0c8f00a88bd0c3b6e075389e1a1b4bfd3ad9633e8e8a27f62f03994d9fdb5bb56f268d2fe3ecfb7f932953bdd6e22f25be2a49ad9ce1a3568f1ad7ebd)
(pk 9 23 0x219d4d50afaaf38dde18d3c9673ea6cc3f87864762b3638c60d2b683cc90a86d590a4dfd2724da2429b47e52318358bbe3eed249bd8364b3bdc6740d21e28c74e12dffdc7793c75c6a2279eefb0d6fb249dfa352a41e720df589cf7e1d723eca39d04717a0afce5c59efbe3ec9273ead8cd2f9f1cf24c4829b5f836a981dcee18bc935e72fa4968a30e9dec503a586b6cef8e1852729cfc3f1d138afb8d5a7ae7331d689cfbbdf65fd3d247af477a55f21a095efab9c6d62b55d70781ce75d7a7fad3c941988bc1eaf2e2e7c9332854dbd9246b252dc175075283d4ff4a746145cb1df549f49c7b57ef9f426334a836f87db163b0fdc727d7d905f4eb15be1d9b0e9b95b4e7c9c8de4779d55e5b2a7b98abc1ec56fb9e30927f58ee74d99d9c8a918e97f4a117275f363))))
(pk 7 20 0x54fa736bfc04cfca6a3d8c0e318dcf7f3c32fecf7fcaf56149d1ec347b6a332d2038e48e54c32f7263efd53c07e33de6d034e50c83fed269b638a51953df29e0953368d52bc629bf20a9d26e7435bb725a098e8a4a91b93b72de9c6313abc0ee3309f4ed05b2cd5abfd9f599c9254f0c37adc7ea4546b0d1a9ecd526fa6cd6e57a91bdda639a9df4e7717))))))
(br 182
(pk 9 30 0x92404fedb6a07047297c5c05b89160da9c16cb5c6373172ac79527d23176bf2f65961a9fede7c9bc03b4f29e090434616a45a1ba411c1bb77bcf6735be184faa59af7b7c6ef91bc88ecea63534d1bd9a96ea8a60cc5d5ebf0c2cbf7079ef66dbccd72337e69c96b7d076732da89ef796ef7a9fd0383b6f1bf8ca71c295bda9785e1794c9a18ac31c1b9e03596d457537c81df19277ef79279aa732230693dd3333e7d8c2272573999483fb4d22d6ff919948fe7941b2ddf3aa62ed50787f535325bef39e8654f556f0c7064aa703ae7ab184c81a41992f3716ab170dff3c65bd1dd2d1850652a7c7621b8945254784c2f275bab5a2fa1d8e9238d413cb3f86befb88fb11cc21fc3bd21b0fef518aa66accf81d9af3cf757b324ccda9d9c93333117ea87f7d1bb6cc5673d5f3c67b8bc942ffa27e196c8674a9dbb8dcfc5c3cf4be4ccb6c762e6a075fdbd05a62af07a7746256f8fd055365a0c64e33d8a99b)
(br 190
(pk 9 29 0x19a963a238c2e9a0c8ec1636c7263fa3bbb4e2c96de33c5488f041731f2c9698cac9305ba683a24df15b2ece1db78cd9311fda075cbfb37ba5a52e940506faa23b2cc8df523f6d8241b418c8ac297d27a8e3a9d8af8cf47688ee941330ac67b453962a31d78a4e9a7638cf0f59cb3f69f967cb0fe0f2b0fcc61fbb689149c5aac76213c5f3f9c9f50d253105d06fed482daa1fba76f4b1ef2b31fb4dc92431d7d11660d21ea9cfd68fe1ff4d8e06dd26e19a91321c131cac0f072dcd8ccb6ad7d2f90e4ca52d2183edd8e8d73a488a02e33c676d8342734b2d064ca4c63b84f04b23f3c26cfec8f3ae74f543ca93c5cc74d9ef26fb19f4934f06b2d06ce23c746e930f2fb99b1e1d4ac75795031db9fc88ecd8b8ce4c1eb393ca518cd2c3094b2ce9dba08fc0e56219d568f29cefe81c55ce968c6407147e35924a928e93fdc7287267b9382b2d661f99cd81a4686b66d09c7422647f0b705f433ea8f2adc8d36b7b17e33c6d3ec638bb387ee472485434c76c8fec81c1132563176627370c8f8badd88e33c3d4f6b5)
(pk 9 27 0x39e293a3dea55ea7158e9d7e076a6dca73194e19b77c9cf5207c70c4fb74c562a3bee92e71a4f573c167caa754b72dd482d15bb5f207c5c22b35f2ce4b1fc6d31c25f2ed370dce7a90de196d4485f6f7681ccc2736150b8c7370398f886e8f0ad8bbdc1252076aa785635b25a4b6fb33e6092d3695bfd9be67361d4f101e33cf7d3fd0db7ea5da292dff21623c1cfce761d4473f958bcea563323ad91b6c645db82ed52df170be66c23e5828087f3a63364a48b5b57afe1de7889894461a715f6f449e212662d99a08892fe8f03b6f7ed505ccfdc6631fc4ae18e723dcf079d2896d2459f7ada7bea9d4bf15adca5ee1742a786339de2e73e2b33c73102d1bfc81d9fc158dd7f4ee6288e9f011f97fe95ef71ab4f13c2d3dfa51dd672dd4b56b441e78263ab656afbdcaf4782bd50d05ca8e79d74bdccc8f0aea85b5))))
(br 182
(br 201
(pk 6 21 0x2b1be3d4d363e784c9449d81c7f0482daaf35bcf71953f49aa7e1904ed98eea41bf00d493652419dc954ee95b)
(pk 9 29 0x9d856036570433d21d7bfd79ab8461b27e381e4e3e59b0b4327e16bdfaba4c4563a6df2a983b7b2a4a9a6c52672c4f54d0e5a3e5197e67712a652334e63a340c2b5b858f5615e38672df2b7153826870219576218caf44746c517bfcd8525bcb6a95d2631fd70fc9cadb39974e048d59dc308c682398b2a66aaf2b0ad96a76efb8d40f2d3554e526f32cc5b93dcf72bc475394417d2430302d2954cd4c59c8a52d0326fa43cb5d5ecb434b496b5bf3f9be1bfa46180abd77739adb6df63c6e9257192763eecebf0494a782ce95f14861e94674a6df257fbe59bf42278187f5b32c12324db527654f7d7e572d80e19963789d3665fbb7c866435c30314b1fe93644b6c63b95a4350944bf0f2901d1a08ef3b1a848568d0303d962b1d04c98648d9b1eceaa89bbbe5235e592856c7dc2340d963bcec7f02255681e75027d19f0fc3f0b542dfdd73918aa08643206cb724d9ef8e08e720300d48a6de46a2e0edbd2d63a6bdf81e3f5faee3a0da0afd7936090cfc8572d7ba8416b7812969f911efc9b930197ecb4b536a45229574980df2b7c77dbe3))
(br 190
(pk 8 23 0x7b8dc7e5657067da82c527f14dbc27ed1f7dddbd21582e1bcfe9ca0adec715498dc45039497c362905cee291bb89058da3f8a77d0c8562067cd38319fab4ad0b7c88af651a52c709056e30b351f80d2c228fc9257822b258dd5e539a07e0d99c3f527684fd7b29304746b35d26b3606e7ea4c456318aa23809fad526cd7492d4ef32b992b409f64654eed68a4ec6e27292d8d1ae9cb1f47ead321a8d4fd8f4346e94b12c4c823f59c3f4b43751c8e950bee40c723f4a3b7e91e38c55ae5630ab544b115b0496dd74a372cc59b5b)
(br 194
(pk 8 24 0x769881df2d565ba456830fd48b6a230afc0482d38976304e06b4224c8ed46a8eef215c715b7e15c776e9cf18d024a0bad875e4dccb93086f71d3f5c4eae90197e56d395b8e6a6e195aee98ee5fc9fd19cbf9bd0ac1b3b0d1a5139f4e8339ea4a18043a9dde4c4535e2de9c1e625494bf23bf3c8ee12804b8ab77c090c92dffd08f9ee91d658c8ab9c94adfa28d3ad91dd7eb78cef7b6d42df58412c5d269efbaf8d43a6ecb256f877e97c8c54824b658aa0149b6e185406b66270ab5d27949898ce7bc25c91e431b3f5ee1a8a3c37e74a24ce5fa4c24060ed69e456f949b34fcad42b9e1fdb8dd61016a8a3c5749b2cf29bbae39af3defe23ccf246a553ca24aefec0fac62b5a98b2dd26efbae265e39064c3ae97224fa56f158d0fc0c8f0b)
(pk 8 27 0x2359cb5d481c3a67de59efc36e057e3b9f656432a2fe1be506ac7f4dbf335498db49fbde4876f0c9a92e9cf7ace7da6fa40c95e699b4e5fc37991e6a930f1037e86135635bc1d82e2a930cf49fc2b61d3a0d2647d1224c8fbf5bfb41d7dbf7497ed5e6478a82af33a0742b348f869e3e5480e649e5b19a2df85b6d96c65174f91e7f768a7346dd12f792e9cfc4f2fd48fd0dda29479ab340ea133832074993f0c56a795b0fdecd799aa3bfb8001bf4476f2a6d3afef7cbd9313500eb5c569fed82ef779fbd266a1d848e95f258fe090afe9ef3f79a4c09ed310b)))))))
(br 216
(br 84
(br 182
(br 117
(pk 8 25 0x3578dd98ac4052e83b9776ee2506f1319f50384d592ea0de36f0fe1b8291734d6b826b45e62d26570a147f23a5dfd27b265dad8d4bc120f2fd83176eac4316d5f2cb45977be4991e9e8c597ebb6f23b82a0d5df631811f5c0ae3bb6598b3505be0715ad7c70cb67f211e5e39077c7db125cc95ad46f6b4cd2a045ecec224659a2b78a0d8ec512fc9ef2678b523eec8b509f2bb37278cb0db35f2c727aee08fad69356b8d599afb29eecbb667325235b0d5f69d865425e812ef179b)
(br 122
(pk 7 20 0x1594989aa6c8f4988f9ea9c0ed5ab28d0f057ade7607dd956cb02fbce999a076f2345d65375a62e9ef9bb4081e4501c2405e7ed8ae8100b5b7609fabc4721f0fb59bb468abc7fc27b5f3116255534c9e57799781e2c655b8caa3abbb1e7973c5e815d1f62fa1)
(br 159
(pk 5 17 0x7d9350956830294964bb555ae7de90f7fafb27cda08a9e244ba66c5)
(br 121
(pk 8 26 0x7f27a7aa67d1ddbe07194d98948fb4d88f575d0cc79052ecea063380ed909a495ea7a4df66b0e6ccaac8d93ed18ac1232037b9ad25f5ad39b15e31b165ef03ba412cb195b0a5ef765db32da4d37c6196a51a2c07eb2e301ae9ab49bedef62b9e6b15bb95a459eee6e9254021323d263ed6c3c3ed9bdc469e478c84cc5df015ad2452f70f2b7c4893b95bc7421f65d01ad7193549916a502929b167e96cfa0efe2747bc8b311e458d65f6e795a9e166ec8b749993c8cb62bbd5086355a049c22bb27a48aabd8ba04a1e31d1afd3978e3c6692c5d065d57825c49d40a031f88b527b838ad02c7cd)
(pk 9 28 0x14ef86717e9ef9f791e23d754e7a89eb20148f5d7ba36554f819fc6016ecb2fae45a0b8cea9ebdc8f2ad7a8d3fdcfd37f34f7e12da85f62a220f63c234acd749c948b2e91560534ca52827e446595d12bec476b8474ee357798e94a1e2afc459189fc7d9666cba558008e6d7df1f605fa0289f1cb5cfbaf3a97e9dd48b5edc7c567c938d332171579239790ffd346345964c67a5a1abc76d23ca0a5d08becd88b1ef574d814bbf4de1a98df5569e2bd39aeb91231bc556a1170a28453b1631381d27148d852fd8dbdbb3560eea12dd16e92211277d4908b8b2d33a88b153c6f48f3c32e4a7bc4abce3123668149f55d9e6f8228cba230f3d580a6f07778b71719d5f4e9c7bb49049beaeaf00134cdee2ad77a8d4647e2774c09764f045df606def050495d7e02e3ba669bccab1356ba363d8a18cbade83dc66995c89164dc08c49d27dc07fc81c65e2e315954d4e6665d2c9fb1b59d49e8237abd8e9256b45d9541244560021c6d73e6052647a347dd0b14592708dbd40a4d6addce72805475dd8a592b574c58de7f7d1365d8f9191e2722fa805e4459768cb3cf1eaf7a4d474091ee7b9d7739f17f8a9d)))))
(br 196
(pk 7 32 0xcc467d68319bb65a1b56e2af79be57bc06333ead671fb6def6e20779a0c1483e259a0189c3e27d76f78dd98edf80e3681595d315f1db2d67352187e3a9c33abac8d4bc65e338d16a17d9562bd7bf8cba1213efb513e25b)
(br 230
(pk 9 33 0x1aad74083c895c56b48f2cb14ef2e8d201dbb66a4b8e5d4e77ac88bdc56158db33c55c59bf7096c29bb27eb47bdf87916fb37c1dbb22f3152e8ce3493e59c7936f12f05e371546f9da8f760f5f8b2ae2c9171641e77bdd4ed301fde73b6adf6f12563b692b4d58ef95eef791ef12babd11f4fc6a11f7c2b5d025fa2d8b0c31cdd01509988bf78b1954f13f1f5dbc550257e327cba338bc8f1b88af3d07ae954765ef22c745e47becb25d80a2ebed3626a34ccc6f8b19cd3509162f2cd7a2ec4dddc3ad1519d5ebcd2e478bf690d6ecd221b315949d4b6bf71231bea22ab56140bbdd6272ec2e0baaf7e53d56bec22454599b15b84615f82ef7b8d8e45b153c0fcd4aaa743590bd23c3c456e24f2e89e7c9fab4ba5dbc8ab89bae77beaf37d916ca0ceeec6a6d0eae8c2faabde75a662f3c93ef9788d259e78a40faeb5a936c4fe5d73d8e294db1c16ed02b5caf5654256ab89c172fd8a33a6cae9e1d776ad30802fd1854eba7633acd5b9e816289cb6f105cfad5a9f2fd161b417f6b9badf5a052bf1be46179fbce3476a1e1b7)
(br 206
(pk 9 26 0x21a9cae522b0aff47f15a86fc6115edd9e5ef00134d023fad74d95f8c8b4ee558563189c1b46c3de4ae9e2d5f37663be53611c34d5eee7dfa90c31df9f866dd7575bc1fabf3ea24b5de4e43e0dbcc4e8b0a6fd671fcdc2b639843f2c94df9ba23a3ba6d6779bc5f5311840a3fbe7de71f1217eae5966dd738cacab31c2b5705389c51842b9b38fde67149c77e2b02ed85dacc32eda87c4e57551a814ad689b63aeb937ff5ac57c8a955f52b55d42f30fed4818ec45d7a73e132d7efa1216bfbc9f461bafe1ade5fb53119de22847f5a77bc4e4574d89976d40a5de33fb3f82612295918938fbfa0b9f27d818bd6c65ac9abfde2368fea1048235bc6722715014ba22da95c0631eecac459b8576b82619f50c8b0af0c6ab2e9659490d19e463d1add6abcbb27048acb8ae71a2d8e1760c33df9671b5578e486fb4a2b1e8d290ffd13826fcbb0b9d)
(br 254
(pk 4 7 0x7954cdd6a0dd26a7d68b)
(br 102
(pk 9 29 0x372bdf9482bc31bd5e2715dcdfba49e665da974cc44f9b117de3eb0db1de58450ccbff25b5d2fa52309986fbfa70ae7eaa13cde5b4d9583e557758c6653d544a6fde15fde7f3df4efb0aa83318edd36393b190767d64f0506eb2c711a9f2c061f15ba55e54a70fac7f6391ac87f9681f5933356f713a79cf27aacf5001156866554531944cd8b2fb13e3bb8940c76e91b456056a1713f19c242ceae749fd017f6f915e6e62cb6dbeb15e89628b702a7f7824634b40bb88eb72b8a96388a292b65abc3ffa33b18eed67f7863b3d0622d88637d663bd4c6796f558fe195905776093313d495e6cbae9b6393dd22b0567f32a17b9ea6996f090012bb513cb25563a6c4f577bbc4de1fc3f9d63cb415b9ed4b20a01995d24f291d22ccdeeaf2bd5ca86eaf3963b2c569b81e32056ff30792a9d7760fc6dbb7d4bfbbc4ffa0f6e2f30506e0aab3e5a6230298ccb2d838cc470cc4a89b67c4879a7bca1df8bfff5759748ad6ba054e095d)
(pk 8 27 0x1f7ffde52437c999f91e6a31da8de3b0369e3fbfa86ba32b1ca8659e9d66acbafaf94ef6381556ecbb63df97467291bb1c75b51df4e3195ea1a3cc7df3a6056383ddafdf53e3cee219d5cc718f856412354471bcf247865bb65b846bf45d052ed48bb7eb2a17bcafc62bdfa9b6d9d4e64fa8932a2c4a570bbec0cf2ed3cbbe7cf7ba976674eee15dd8f2ac9f32a89f10f3fea7293cafc3f051953e0f8da6a711a8aae8f25a438d7bdeec564f5c68ce3dc433aba85f60baeec783c12459d0156dcf)))))))
(br 182
(br 60
(br 54
(pk 9 25 0x7b88b35310790cfb32fae8d6efd1511226a2a86077495bee7d7ff6e89ccbe133465bf3465d68680d7d93de6222a271f6957773dbacd051e60d7d83c56cda1034fffa2286c7b175ea341e5523508ecb765f5dba22e14eecd63c4f1ea46c579917d73dba07ac89e1b5a068714f62cea3e5d97813317d0015ae5763dbb6f34d02d780a11722d8addad3ec68671e07acb1cc5ef81f551d19dfd21b1669f5645e2a193ef7c1afaeca3c8aaac8d0fb6a89b148b07d6b7dfec78f3ba06e187d958cb51cf5a7dbeb7d5e4abfb158f43550fb8d6f89c9eff62b1ec58fb1b19795a56bc81e9e2f069f594a16283f7c7dff8f5e140f48448d0c8b51d1ac563eeb80ff76f9941ae7026fb5d717aed196d0dd66df5fb1954e6751d970abdd24ae734d7f0377c8f5083d00aee0ff5a6545bec54fab65d97b1e6f)
(br 42
(pk 8 32 0x7f207e8861d591abadfa82fb116b6bb468fbf708b4f723ea7d05b48b19ab251c51abb4790caa84f7509c906b537c64326df68129cd16427e19568d1c58f63a3f7c4f2737c74b6c7ee8bbfa5e435693d772b5748811ffe48e597d8ecb1efaebba043b7c82d62e4f2eb2a4c141b1d7e6ca8e8d3a96d3650c317aad3134c7dfb89c592a57ee8bca11f5dd3bb1e50a1ef8fb65111753c3475208688f72a387daebebde48b3771671e0f1f5f6820f4699977be2b03f1cad9b40a8e9e20a36a38edd9948f2a06ee844e7e37ba4988fbfa4dc775b98e3fe691e8b15a1adfa12844e5ef203fa78887cc5f5d1666dbd688b3395a55be438ee6523cf50685565ba2fc50fb0a86a6d04bb22df46bfcb6bb93d8add63c3b43e1)
(br 159
(pk 1 0 0x65)
(br 246
(pk 9 32 0xb22b4593558dd89e0e11dd2efeb9379afb73d7457a10ca2c2ecf295c8b395451fc36a42cbefccbbbf2ecb232224bf8d1363cb7c9ba13f328898b9eba4345afce4ad4f1f7ba3303bcd1abf5453138b3cb75d0dba4f232b7dce55eba62d4750b34451a5b1d32bccae1f335f86975cccf208ef3c7807bb2a71e389b297d81fc1df6e9ac9c97644bb622eb282af3ad115fb764cae98695f425b0658c3012af5bd6a2c5dc7b1f2c1fdf2a02ba4041d022b8fb173560d5e4f6395827cd9942c98d02658f5a0d2f2c11374202825677767f71245a0c128ee59151e52a88bb72b846fb32d16dd114094cdd68655dadd75794a162c0d2b6ec8b26d1e5762fd70fb41aea6d7762b740041218d165de1bea3ed5cc80e5d7bb4025927a0cba112afbf6a391113da9bd1115e09d1a95d995abb34c34ad5095dd4351c8f91e69ae88c1942b62badeca1e77c1b8e014ae7ffac5cad035ba4f19f7f83ba77078e8fb2265287179b40f4822812debb228a7f7b8d61901667c6520e183902e7a7863590cee96e37889e52193c45ff366f88b9950d7719279a67abec75495ba18aa361afad69797846c8cb6ce473163ba6d7)
(br 258
(pk 8 30 0x6fddc3e527f4f5389c92e5167abfeb4cc746ac7bb23cb639c78cabca73c8f7996ccabbb1475647db7d770d0b61abfd1c4596e8482541c547071bdfedf49138a98bf5c8f332aa84758f06fb99abb0fe8b6f8bb36c70c80ccc748f63a6d9ac5592ed8b1f0c461f416fa18b2ad73c8bfa22cad7db91f6fbe63eca4c59ea812c836ee13df5dfe33916fba3a28a568436f9fc9e559a75a0b58e570483a04c4bb2cb9336a2b1e56959765934d02574d9f6626a8a2812571d35312c992f2a8fc22eb9e869b31692a106a9cec605315d9101a593b19a665164b1b848b356fb804ad2c93d0cd30780b1eb6ab5f62a46e7aeb6caecd63844ba6090d0a3a3c8c0a22bed77f5ccb5528e0656f08ae3b899e0d02b7100134eb4566281712c5c12a8a573ecbbf5)
(br 270
(br 166
(pk 6 29 0x3ceaa783504aadfad25152d8fbe15ddc687d35b4ad740b9e07772698ec95647b14ad272b995ba5e5)
(br 201
(pk 6 24 0x1dee5d3a899f2abcd4e08ef91a6b9a0c455718406af2866c7e5fdd88b4dad8bacc9b861e5745d520ac7)
(pk 9 29 0x1ab6b8a699e96956055dafe11644699e4d588becddc78bb2d5b9fc7dd792976dfc5ad23dcf7f95a4e07eb48ca88e8456bdd7f7d95f421f412ef7c41ade324723cd59995626d7595cf1f8688c6a868898e74e647dd9c68b6e8bb8256becab1d94021e3ed95c8b71f6baf9445848158e1f6baa44edc8cf5a5d916bf91eff6ef1a789697547316b702b9e036d23b24f9fc7ff47faf637d89db8cba5d9fcfbad864d9746f5b95686fa89b0d2b92398b1bd6e467636d2055dcd5b74329eab77d5772b825ba5d8c6455380eb5e5f6075f6bbc61fcfc1fad8d1622e846a9b1f814bb8f20dae18df282533ce506968ac1a053ec1598abe3bbe91ee7956575ae815d333ae38c7d823be563ce49e7f19110a6bb2adb8c04477726e1825f534dad38e5a4fd58ba324f6381456994df195b043f815360e19091ea1e447aa7f5380ccc56570fbeae85d79e31e5d8ca44b567d698add55dd471d07a783faedfca1861fd160e7d3ff5c56575d6398a3df62e9778ef8f38c7fb5e99f0235b0d71a046763c797fa7995bae7aeaf283e50cff760d2b824d3228ab5d0269ab7195ddf5ad053bb8ee71ee892dd72241afb15f765dc773ec31eaad7332b55cb5f1d06560fe0941835f35a7e5e5e1)))
(br 201
(pk 7 20 0x56efa08bae923c563efdd1a56919b176fc5d865de39794de9d3365282afa13ea072ea8407bf023a84e65662ddc7cf915a0505d232c7295dd983a35d7cba6f32efa4aec55086516830df1c66ea62ce9af2bcfc5637afb1f928899a848f3167acdc0403a9337d5d301a0c5681749656c8132bddf24639bb492c8fe660cd6abd48456ce603c3045ad092ff065e5e1)
(br 229
(pk 8 27 0x7d7e57ea1ad40500aeee2445a8506525932a3865773672df0f95c748cad164830d0dbe8fe47bc8f3feaf6e95aff6981b5e513f7f07879ad5d91eaa712cba1036331a27d0c834f56beabcad7429328b7d8b6af2bd975a652a5ded732c9b7d11409c959d454224bb659caa976cc2a62d96c43a3eeb4cafac7aee56a2cea3e50e2872fb7b97957e62d435ed41bdf7337d2d99445be5753aebec3ecfe8b409778fd21eadb8c05f286bb85b533d6b9650656ab88bfa82500a8e5e5e1)
(br 194
(pk 8 22 0x5173a4ddc7df1e545956053de6eb450ae91e3a6ad8f73f5b42eb970b1d36e7fd7165996c391d354dd6c1156a57356e783e54ccf8f28a6834d91e55a5a055fcc5a483488658e9b02bebc31746ad5c1ac751d06bf965c29b73c125598b4b48f6e8153cad1fefb0d2ac7d8e82807ad252afb8531ff5ad50d7ba784fad2a56dfc25808f2ba920d7b9101afb5b1eebb0c31964d445654db1723eeca15e5)
(pk 8 29 0x301cae055b824458474f0f57cf0d1f5ce6bf844a7b5564f7f33ebba8cb45b643c98d6788adc43ff3d74b72c97618455fd45167eaa1ad164ce437a8e7dd91e663398ab27aabcba4a549bbbb74bca0b37ea72023d5bd7dc1e1fe1bea2c621b568b04a86b419e3dde7eb9aad36e8ec97948f18868fed553a3454ad725684fdce7b3c73468dee9bba56b32b4ebc9bf7f34cfa7640fa1057430c1fefe91c56fba1fd703542f734ce4ccfb0d7f152f2bebff9f5c1a0f479f48c9f027ebaee19e11aec65964786adaebec0f50f2ef157f79976b4b60d3ce191ee7880aef5a556e9262c764fea11922218bafb1162b39f76810f1f645a78bb2d3167f2c91e5e550b286a526e28b14ca2eb72efe57d6b42da812a2b1023ccf435dcb7aecab5ba679f686faaee9eb5c12c70fd5c646ab25e5e1))))))))))
(br 54
(br 195
(pk 9 28 0x45b4c6aff1069e7d80f0cb35a0504d8b3aa8e74e347deefd1f7962ba0cb2bbaf0ceaddf15f84813ef3405a104c3422d763b6f0b2fbfaa151cfb771178f3a8477481e115cab7c1a3e55594babd472ed29f77d268ee2ae244bd2a8af7aee3ec3cfa8b63c4bbe829163ec3ccb9b089157bc270022ce29c76b9575a07ad9cfaecd48b86256f9775bc21bba62299be57bc83a8a5757868e957810b7f4cde6ef4ad5d95bcece260cbba240056ba843ef8cb2ae5db75c7c22bdf6e165aa2800ad76f95c34bb9326f34b62aa47d8dbfa95eea38a99a18adc4b853bb1eaf2e9acbc08ddd6a8eff4bb841a62b32b79c972a4bd087ddda512855ac004aeb6af1f7f4528b15ab22262d4750a777bdc2c7999977cad1f64bddb593b70995e6372b44cad4a3ef7cb30c4a6b7d57b9ef162b74565d2b97b1)
(br 151
(pk 9 28 0x1f1b87565f796a3a35c62f1f6b69dd8f0de18fb13a573976ad72da8cad1f70ce6e1718bd6bb1087fee75d17a848f2d87c4e09a34ee7ff08e94c75cffdf408b23ec4e47ddfd0bcc5a8489fe0ddd0e844bb595d78b14c5271679d3b9fff4ad34d6cadbb9f619bd403be7fee9ffc2e31f65ec7d7a23d3c8b36cfaab5babae140a8e45bc49eca1f6458a56cba7751d1a3afabb92ef76699a8e9dc3e8d6f88a303d16c7b8c62ff9ac3142f5dd0bac5a79ffc22f5c432d741d1dd9a03ef9995b8e1ae7d8d2ad4713cea771f6ca06fdec7b85c60f09e1e46479ad75d1b1d27707b7fdcdfa1458fa4e4784c0d5bd993d8ba7732a011f6c4765c06df69707ad8399ead5bb5d6291b855148b0355a565da7673be31763459f78561ea166ad703d760d32f481bbe44fa5ef201c47be47b9d75c95475d49b1e8d7bd4227fd2b5963f458fb66659d3e979be3e3eda96c5d7120f6699426c7b7c8b311d7d971bfcfc33a6d775)
(br 217
(pk 9 32 0x1f245eec1a06acf78e8b81b06af5ae5db2c1ccd7725fe50a6ecb27e1170316556df2bd6822a31f93caedd5790d891e6fabc8c8f0fa365b328681b4e2a8781f1a18e5ed87fa67d61189ab57be8d51861070c706292ed33ed5498d717174147d58c363dd8ba07d3113106d0ccaf93a60e5d81afcdb03d69760a62e6ebb90106c06e25ec8de0c55a7499b7f295c46fa073f2bf7ccd64dba10b7b75143fafc0e8b7d83f3578a3bb2d88e977f4bbbf4690c0dba65176447d5eb5c23cba8a4f336fe3c6d231a238ddf40e075d5e69b76e257ea17ca576fa02b5c5dfc98aa29a6abc0ebb1e88edf50a349d80095df2ab4a02e2416ad75b183b184cfde0c43f7613276df0a66108acc065d83bed4231c74995c6ee98dd527ee17bd8f22d6bf195e66e99c5bd9114aec7276e14096d0c6e45e697655156e93c450dc23f2bbdee24cc9dad773ec79759a3ed94bc41ba66140916716f654ee12b8e24fee32baa2b847dc1a854ec7be5a96c6ecb07c34cb9711beef9c6ccbb2fe9)
(pk 9 26 0x944655151a8f828dee255e34dfab5c1adf328a452fa8b02a78d5a5da75abb91e6d8f758b98b3de2f3e5646aba2295c4f4583e8cb686f90d591b81aba2c9fdd9a631bcc1fcd01a3faedf9015fc995c562949b35162f0bfa4de24fe94967890ac960c1f1bc37a9c73748c7e66026bae9461f3f8bbbfe2e2c9795a1f2713ef1af0fe84cbbb8f146932aaa2a3b994b2862ffa0a6d8c6ee58a48ad523c635798b17e3ecd8ba180ae7feaea4c0faef48ad8fbe2b414319a68345586432ac770dd90cad422b878c5d33ea8ae30fee31b80b76db2dbe58f96f78aa5e45bd962fb174544445a7abcd5be0f86b74fb0c55f080cfbd2c5cc58370faeaa2844d5642baefb2328616a1a06c684533030de564b966bc791fef4aee2945856650f0a52efaba3f15b1f7cbb04cf82b552eafad2ed98bbf4b6db15aa2916c4bb31c8bef0ac05fb0df61e297e99a85ec956c7abcbd6ba5b4290781))))
(br 42
(br 72
(pk 6 16 0x7fdd83d8a3ed3ef1194343b3293ec513bc57e5b2ec3dccbb8d5dc654f0341e363491761e0ee594ee7115a040d72bb9d26e1b758f)
(br 48
(pk 9 35 0x8f11e406b475657439b4de247832ae09513aa56ddcd5a10d5fc3fd8cf23cb6a75f86b5634cf227356ad27825d8c5efb1f7ef006dbcb7b4cf7316b2fb4b5745e06a7bdebffc585fd650c4ef10d049d96d25fa2c876e1746a5d0d257bb7d5a698d4035d1c4ced42d55dc7d0df61aa1bee5cbbfa4055c12279428f458df7d2bae88ae31787e0c06cb71cbb49e98ddc4bdd0622971155e2f4eedf3ab7a6986998abf4ae4595b0c37f91d5f71ede56db815c311eb22f5d71bde53a2c4e2ea7cd81a7ab8c8f196ed3bbdebf976cd777d4322d898c2ee7bdfd2ef90aebacd65f4b6864bb4c3b3d34ec627ea8f24ff1167de1653dab1789cbb656d2fb508f556955382ad71fe03b4d9dbf8239cdf2277b2cd74a85f6f10774ee7ab8cb686bbc9a045938c69a7ad7069ace9b421cc34d92d889c95c75e4cdbfa0575267df7b690d34f4583b81a81271f65e22d0247ceea722e27aad8f)
(br 246
(br 12
(pk 7 25 0x7d6eddd7f798abfcaa78b06b545e86932c97415eb4aabb6ea349e0d5906795b0d6e4306ea9ab422ead9ba1e65499ab7d835b5683028bdbad32713e0d17a19e2d7739123b2c7ad7639ab49bd41abb13add9a9b17b8c060cf5d2e2e732bebeba349ec7a04d5b6911734fc43ecdd5b5d5f89ffa2daecaedd326ac8b32b1e8f)
(pk 9 30 0x16947dd9952ef655a69aee0795adc0afb0ea78570d7e22fa27509b6ca577b2dd668bdf5de2699980ab622e34459eb5afb1f55b7f34d3c2b86813206307a3eec56d50ad772e1f5168d7d9e2d3c7d917798fbf74ee27dea86bf116ad5dd6c1c6f9ff36fb509763f9c87ccdce49b2a85aa0c7de3bde5dd3d8b9e471169ff503d200c37de547ad1123caf3301fb95a975fc794767e88fff590fd77f5cbae3a2af3572d99462034dc304565aa5b2b996349b435b9587576d54f00a7f15a0caa57e97da045eba319f8f0ff8a2ad70b4b74bf87a847132a18753d8f5ae08b791635b833d24fe6984f7979994456ee9a09395d1e774540fff15dea2ed09378f14dae8678bad21e39bb2663c089d5b41d24b2ca5f5d069b3103de2dd3d4d6b64f5d1747c736617796666a1f2b9d179eafaedd3cac9a64d89dd26f5cbdc3f5a3c9743eca3d50dba0f2c91fbefb0b6ff6ea6cea65568ba8f3c9a6276399bed422e950ae18bbbe249907a012d9cc54d66aaf3378b1e763d6bb1450d0094f079175dd9a4adf4317a4c0d593d48fc5))
(br 258
(pk 9 35 0x14b9a4d695bfee932ae8a955d34e92d87a85a606a78d38d1d63bec4d9fdab0b228eb35a8d74bece4741dc19e78b163138fec67bc4593b2f79ef9362b1e2b5d8ad433ab5618b6aeeec793c0a593def506bc454517f1b1b95d644dedadef93f97ee7caf0c9e0dd65ee479f9ef7634cf147914032ce686a1bd2fb5d2ee4c2b8ac514c6629a7b4944814d55681177035a75a478a95b0c44d5b1e7fa79640c9fbed5dd315aecab0c78baa1647ac3409566989fbb9944eba6ac8b39f43cd628732aa4a84d5bede24590f15023efa6866bbbed8a270fadcfe51cd59aff21ddcf502bc4bb8f2ffbe558f5226291656b4f790cfecd62e9378974ac34c4e236d3578a956373d6b476483e2568f9949b22cd5d7bc56c7b14340a86a5d75266ad8e66a2c0f22df2b7de50e3d02fbd2034440d3afa6540ae916df8d1a6458a4631a6c59b5d83445e38d359ad2efc4ab4fb3c4b87ca5ee22a119ad4093cbfb902a4cfb3d4ab06bc48f2c851eb44fdfc595513b35423b2f11c8796c0f478b654ca4dbe9648f1bc37d8fb4f40aeeec84fbb2f)
(br 165
(pk 7 21 0x3ddf6df7ec66accd763a71b293645f526830147d81495abc5ba934f37afb8e6ee2e3ee011ba7dd68bb8fabc3cab23d26e411ad51299eb5d8ba4c7ff786fb9c55f63a80444e5758b99a4cb6f7b1c34f9604a12f)
(br 93
(pk 7 19 0x4123d758abf9ef8f1ab5abb6e93e5591ef7b1564652c956f88b3ec25ad22f16eb1c1f0d396fa782bada107cfb50adec72b41ae5ee4aaf4db7c3ca9ca4c8b6683cae2b4096406bf63a0dba4a2c915b1f7f4bb2f)
(br 159
(pk 2 1 0x363bb)
(br 57
(pk 8 25 0x525907ad7195fcab7381d04aa8d8a4742b1b07c9ccd248bc5ba5db92cf71b28677cad5b35434b3e1974f523c5d2bb75ee3fae9adce8d8e2ff15591391b5ddbe1e1912f24fa3d264915316df4120aebbabfcd418f8bd49bbbb9954bbbf91e661a2962e369f94ca6fde7d295d9777f395f8a91e0e374f509b8d75fef783d943c66c12e35d313aa5d266613157d7bd6c494d8ea7a2c6647bc4070c06ceacd0d40266af7194afc7504552e669f91686f7d0bec220fed53dba72973d42ab25b1e556b5cade304e1b7cba0d6ec91f8f)
(br 12
(pk 7 23 0x6e87f434bddc69ff90e842b4f0784d5ebfddd42ff2ff0227fbcc5a5a0549f19f67abc48f2c82bb557ee33fb751dc5c564f147b34baea4ca5b166edf64f5d12e7f7baede2ff7bd0256e391edd272ac26d04a576ba5b7d907c469d787dbe9dccc5d652ad7f7bc345b50bfcad2727964f506956f123cbb8f)
(pk 9 33 0x3288f069d5ba0574d5beb89d9afac514c6d52adb49a6c578b7567aee864599a45a0b9dd34541578bf2327dbcd02b5c898af503d95421fda61ff741231bb8ab727cbbe4db2e19c4ac95c12cd115e222f31677cca16334e19fd5fb97f7637d99bd3403efefb22e1a6f73951c75d35f7fea71f6f7328fb22cd74d1a7aa6ad4553bc9aa4ea11563d6ba04ab5d1b6bb197bbeacd04a054e22eba861122a5750b1eb5def2ac868b8ee352fc6e5b294cf2c8c2e9954caecf51e53dc451f7768622e2a57057d71a78e19b5c459970e6c592ec14444574d8e862ac7a6c12b5e5a55f185debcd686661df717753be1f35685f6c52ac36b4353de6d765d4181469acd6b1c1fa2db63205f784ebb1d7bd8f6286956936e83f9476763cbedce72b5c0af3ad2ac1add49dfc27d8a2a77639caeeb58a817bd2655fd778a78f93f93cf7a03c6831aaba3af786a4cada11f70c69b8e27a1a05bae37d1a9ef574cf0ded743ad07f1bb1d9a5177bd8ba1a4df61b362eda9166a95a1ac502b5d8e9332fdecd6e9387f20d515758bbead731f02cd5b2b))))))))))
(br 30
(br 48
(pk 8 25 0x69a7771c858d64e6756e2b3c8cf79d2d5ad1d91cb2ae998f57ef0d0e4352eb2fa1d9937d8f17d96c89eebbe37928f0c0d0764af1433a9cc56bed0ce675319942793e107a9bc63493564a757d397dff9e2034b3777faea7841e14da4994a3ddd3c26709bce65b7d6aa4cf28b25c59fa5d0288a1f3c5b4da3c6987f8689cb6f111dc35e4490d3787c2666ba3d7a69d48f356937bdf6057aa055d73d26478ecb878cca4b42c78c45ba12c95dcf2f)
(br 36
(pk 8 25 0x5d28516e7c072e82fae71399576c787c95cf2aeb5fe478bc1cc2ab697232cbed74ab3287d8f4eef7b9e661a11d0964f523dcf1f6baf3329560d2201e9f09f0d824156b345fcb681fe6ba652c9ab4eec79b24af7b9f0c4a46e701f5a46450081df4470d7723c5f8a1f6f2276d286931d96ec9ab73c1a1361e233d435ee3abc9379aaf1e5987ce9bf495f63d50d75dcf7fbdd36bbf1ae8bcab63ccbe20f2573f9650c1a8111669994aa36b4e7c24b947facb01974c59cdcf36469f891e4a13f0a0b9c1a224ee4652f11bcab23d260d2c95116f32ad7741b6cb29306bc5945e70dd88b115d9564fbfde31a5dde2033658f254ee9363b9ec570c34f)
(br 246
(pk 8 27 0x46569cf65bb8bdeeff2791e8b2b58a0c0a812ca1803590d4321cd895ca3c3e46f7112783bbc4ad01ba5a62cab6afccd2bb8cb2cc4d8adfe8d5d91b8cf2fbfa3a6b4edcca8173d74419d8c12a15d3289e8b40b9e06ac8abde4e3dcad9711391527bfdcf3fbc44957d6964344f815ae73435091fc24bbcd066ae33ede22a5943028348f50e38ad2baeea15f999d5f4cac7a18bdc648e13acae83bb9e230363e805f6622da373ceafa06cb8899a85c647833cca2f5d07b1ef23efdee15aef517659337d7d9eb2608ba79641a22467503784af2a5b328461a4c8fc5)
(br 122
(pk 6 24 0x574dddd160ee05068ad69ea387def206d69cbebc8aa34956b833c91d0c5e570793d740dff4097793036854ef12ef14ab)
(pk 9 30 0x46f56a91623e85f64bddc9e860d09e0f3909a367a923803e4cdc37d39257491a7cf28d0b1f4b54e5c6e9a1311231cddd2ef248e0cf09dc7435a23d36fa2979ff1aa860fad24a3d420cf7d255b12e828ee2a46478788fdc56dde1819fc609869290fe90d3c05dc446f3e2fb40b9eba9dd8a285ba11ceba221f5aee95781f079cae9bc4e4afa3ec4f2e13e3dcf037fd762e29e5dcad6a4c69aee8102b71498bd42597bbfc1bef4356d0dc6ec9e698d5e6864f222c62ae9a18d65aa73eee117c516b419e47e28976e24eff7d035cb8c9eab07aad977860ee9ddf58a295b458c3ec35e5fe2f5d71a4cd59648b27956e7b14ec89ebb73cc5bdd422a22660d78bfcf5430d54028f4b9282d87bd7c45b23e84f1462eeb77e57bdd99fff438f1866cda3dfe0d4f0b1871f34906bfeb428e8f4fbdd65f68173d74abdd909c312714b56ec272e7aa775f87ad691402568191e111f2eca92ecc0d86034b27a88a05e62b5bee03b98f7459a69b74d069f6933564798b2ca1a7a87849b3fccb4f6d24fa5c4fcf9f7a42f794682cfb83c79bbbec9eb5dfe6adcf1f68b408ad6869d6e39027beecd59ccccaebbf085deb51ae97dd08f5932ef14ab75)))))
(br 18
(br 48
(pk 8 29 0x9daa7a9645272e939ce63aea8045d07c95009dbfba697f4f0975d7bdfd5ba69239ab1d0dff0c7f42cbcc9bec27c4f86befc502399f77651e0681a4f408abc6b78c2c6d32d749a771f6a51627f3c793ad08221a805c68d1534d024afa3de1ae56c4cf0e86ba68a96df48f356937bdf67addc3cbc51ddc6fb402572a9caebde7bb105165a67cc9976b662dfe2a392da2cbbdae569a644bf812acbb35659998b9ce472f52eefe558fb2711157998b34d3b8ebfc3519029dc4fb3cb2df78a4c22eab3323cad2b56434e6a13d577e12ecb66622e1077154ee5e50aed958f)
(br 246
(pk 9 28 0x176056eb8c293f9f88f5d833ccafaa8b3627d5c7ba7d06bb79bfc6f2476eac8a4973424727d640c3795e7f15e6cac2c6bb15a7891c3efb1afb2b435e58681a9e163e3033e6c568d78923bed4201e68f2aebac504a4c294d98be91f7745845d6b748f509493f84c99632e37da8474aedd15415d6296e32728b03e345922652014f00afbfa1cc26e7a857f23cca3ed6ceaba3d7764e7ca98b46b14343fdf87ddd87fbba4c8fe16a4d9cf856d50fd64bfddd697657f7bec471a7d9314d0b148f1753c34eb4b2f739a8577e15f8fb5b070cdae5daee698e4ae56d5083c9bbbb8d6bae92e15c6315ad0f9fd8a7d4f0c6ca22d4fb8e3c8e7f805261fcae6ad26c70d0ea8b50fbc06d6f0f491aa17d2f19a3fd6a5c5e4adf2ca0a0127974e71e81088f36dd3fb340757195095af7f1852bf3ed7700139138dec7ad194f7fa4c5e38cf053141888c9a846fdaa47a4d8bdd98bac84d91e0f4f8347456a17d8bdc622b711e9edd5dd74c5917)
(br 137
(pk 7 27 0xd65da373ecb5dcfef51f72eba33cd4772b857514bb8d2aba464d55db58e775ef1f7c29dc34bb3d488d71e2eacbe81e943165aeec7b365d1662c46728ee037bdd25933252a5db74554e47975773ed94a12f)
(br 122
(pk 5 19 0x7fbceb5c605498bcb20d117cf2e833c8f11f42412a7a98b2ac459f6e7a8503c2f1)
(br 77
(pk 7 26 0x1cf9652e4ba35d2a84eb464550f40273ff45ebf74a0b9c2c6ad4f0ceffef39e85f606aee34558f01c640046701ba411ce90f66afd26a16291e1f4117a2c273744fdfc8f07bc491cfb776d2fb50ad73ef4b1e8d2fd17be789e2656bb340e8d356c7b74d350ba5008af08177ddf75ae950bebde45a343e82e7036f787dba9e2ac79d)
(br 63
(pk 0 0 0x0)
(br 97
(pk 7 22 0xecbc9a93c4ef2467a9480c264be5abc3e6b5a25eb5361f39a01e104f5b0422d06a7525dac9101f7d9172045ab27dcf7d57bc4b8b14d44f55aeedd232ad6c697694dda11565d0d3e916f7837cc392970bdefb0fb1e4bc095)
(br 72
(pk 6 19 0xe4d5bcbfde2c5ad1d96a9a607d4222fdc53bf5a2778bfecf0aa5eee5591e2f1ab0d345d65ba278d5ddbec3f9f6f5)
(br 67
(pk 6 21 0xc5658a814464469aa8de22d8a69cb9564aff3765c94ec57a8d5c6cc11772f734c0a03799b27a9fde211dd345d64595d1791e0d)
(pk 9 33 0x7d93d5141e2f66f4879337336306b9eba5dbdde67191408fbfa66b91777c81395fca53cbb590fb69ba6965be4fff0b19eabb0d3fd56137db9dbeab779a9c35d1b5087dbfbedcc7dd450fbf78ee4be6bfc55ce220f116cdbb8bfbedc89c0df48939b7d74d465770780baac7945d6bac9438a59e7d9753c7ba363caa82dd79b141e4f6fb9c54e4d5869477196556f35a3ec378fe72544eda57f3d491cd591e4f332c8bc1abb2af7641bd68fb1f4da85b662320475293538bf8b299ef2f1ad19068f38b7656b307c574f117ca841adb3349f4817de31c733928f027dbcbfcab1741e4634d654976a16eb1434dffb5a639691523e34ad2ac8f1acab1391ebb8fb2c669923bc5cf5d63cfa2edba69b1e2759ad7bc8f62b9ef50a44b59ccaa9763c26c53973c9f5add9110d150adbf9cd269b23dfe9e8b1fe1b423748b35ce723fb7dfe7fafe47a78e42b797bc548f7331435421e1173bdd42c7bdecd1527f98bf9f1f5d2bbbc49e2a8d66b1e0f17835748b0b213bd46f5dbcafe3d71462ab0fbff73b4cfa69f989f02035e4d36d237b1ebf916559774f25722b5a9f))))))))))
(br 159
(pk 4 13 0x586850c9f332cb15cf78b749e72fae1)
(br 48
(br 75
(pk 0 0 0x0)
(br 102
(br 110
(pk 6 24 0x261f72b3d365ae9463364f759ed31a93abd770af7ea4cd447e99e6ca0fbed16477836a9d8d763ec141f66986dbd395fc1ddada112815aebae2abbaeac9cf559ada70a494abeed7774d0d)
(pk 9 38 0x35ad017f8e9292386a83b4cf512190298c45c1255795386bfab6ec9d8def08ca7717b81a631e6de7631e58acb6924718b717fb56fb08bc37d08c1427209e45ea187ccf7192090d77f56e13598bed5ef31ab48e9dc1ddb486b9fc45969afea10c68b3e6d71a7cf26e048619c946bf9548b25c45c3048dec48705d278d7a771fef18606a973dc29dc4ebff121f21a51f645f3806b581a4e5c51a8da1bece697254ee92e15fdd3034fbbb79fb82c61a59034b2d3230ea9f01abc6f34fc5cf4eee15fc1faeaabde7b9e57f3eeeede3c5c2e7aff77be22fe849051630f8e25774bca84b269b84a12773d448248b7d00122e2381b3ce103619512ee906795b47139b85e4ec6e76d248e0eeb5c5d69bde6ac31814596a93ddbc4f186bfa0445f3dc8468b0aaf2fb5ae81799106adc868f2b2fa38afe139cffaac460340d7aafebafa22ee339f10777bcec645a05cf7f96458c0de121dae22ca957d3431846ba6b08ccb055bdf4c574d371b6d4495c12f22189dfd5b8d74d3247a1036bc02aebb181bd35f6da5cf35643b5d7f2aeee1c8691bc24ae91578a85e6e7aee25c3458cd35dd756ba04ab65))
(pk 6 27 0xbbd9e5b0d2d88b94a340a553a89c658ab055e62dfa1b3d3e74d7aafe47a4cd5927ef0aabaf17bffc5dd6de486cdc250b28f15de37d2796576fb)))
(br 36
(br 165
(pk 7 19 0x142664b856fb25d3dce0f9f61587b8fdeb55e5b4118f22eb48857addf62e8041a69e4b5adf23caa6c89fefba0abd3bb1e466665152b93c45be9362ec73561a5d93cae5dcbb7d26834020de112e3aab995be99e3fb7af31165444f5ad06a4c0bef)
(br 57
(pk 8 24 0x21bc4a13a284379dee9733285940daf5fdfe27037345bdd2847df58f73c7f5d3565927b845900df4b62aa2d1b86653c52e444e7b879250ce78265508e8a8688bc503cb26a629503aeefa3e07834b287be028fee79e46f4eee12ad8a3ed1614f1e4397138c5645d414eec7954ab336289d2e1a03956680fbfaa1a61ac570aeecd4ee82c7b7c0f45d781e554ee920d62b7d8f66ee844bfc1437b999acab1bd5e970b2677c3c97aa3b1eff2ec3d3bfd4fad)
(pk 9 32 0x284f2ba459ee03668fd7e02853e202c04fe789f846eefaad235dd08e6afd18563f5ff125d99119af99ee9d81b8215b2b7c7633a6b16ed77865d9ee3fb1cce183e55ba2732d1c2b8f8ae8db62704b2de665b5638d61a0ca4060e7b87c4e6a1c65d0100c1dbe653ed647a9a72e8d7916373dfe9dd257734d01abc943e7bafe9725eee0eee7acb3542c789cf7f31514306184ba7c407dd251976f186cd138887c9ae95f63ee341dd8fe5b4cd652ad02ba119cdf65550998eb9d3bb1e86434bc9118f262a53bb1e55739563a6627d57985d6a522763a7763e092e543b8a73bdd2ee7956c57099ba75e50b28fb1f09cfbdf0d1feca43114a22f5445f19e9701bdc416987c06bb7b8466cab2ec166b882fbaf28475be7a9a6f75d87c55d446fa1f25cfb06fdc7dc10360e0fef9baeaff07ca83eca3ec3497294cf3a8340ad5a11f606f219e9f18814db9ec71f255dc2bc69947e971bb4ccc06494d93aec9b8331434bbac87da31122dee0f1677c553607b2a926ca5cf63cccbf9d0183efb3fd28b22c6ba22f144ff4ab4fad)))
(br 12
(pk 8 27 0x21ba49724b974d38577df74cdd5dc137da3ba05d47dc1045dcfbc27faf338cfb5dc0a9b284e4cc062b255b2ac3033c45d6434f9ef789daa3196464aae140a6ffc86541f374ab7c528c952e9b2ebac911164622f175a43479422ca7cc5b9f1ebe28d1d95fc3429817bafe134583ba48248bba6ad713b9eda5aa593b18c60531d367222e05bb834553c24a2cbbb75d4546f029eaa77fd683502932cbc48f65043458af2e2998e22ccb903fa2d0ffd256ff219dd1173645eb454c581526652c9ea78b23c1b7b1aecab)
(br 76
(pk 5 15 0x19b370c7106b7458db48fe792c93c6c64faedc2fb)
(br 24
(pk 9 31 0x11601b1346cd67116413056693f7773d42ff15791d33b5bbcc1aefb1bc0a5dd3e15d09e7cf0773567bff85bddd1645ca12a35590f0443fde07c081e3de05166acec6e9a0ee5df9e2a9e0a1c7b9ed327af6374d3568b2c8de81028679cf79833dd34d5addaa2a7dc3092d379a2cf24f2cbfc6f78b022c3cff772c93d6aeca103ca8e1e29a19a68b7ab27cfb6d2feacbac7ba6aee3effc0a3ed640f22f747dbc5d68eca4efe1f6e5d22b2b989b23cfb9abcca3c91d18cb9946bdd1ea3e5debd422b5a224f1d95ec6bfb9e0eeba1a3d5975c6056e2ab086434f45afe796fa8458cf16e9a0facb716a90eee651e48d695e55ba62cabc504aaf92c511278a925642bd34f16247bb98baa6992604bbcd925f6bf8816a96571254da5cfb6761ab63cd69dd1665067ba68b18358a596d2699e2daaf2117cf24771994814f6d2e9ad54b4f169bff6e873b8bd47abfce52eabade1)
(br 75
(pk 7 18 0x22db48f9bb8649a3aee0896b994b8148bb9153287ac04c5a3afeab384e434408ead5a6cb8a0daa592af853ce3dd08baea5d470f069cfbe2ca28a09328ab5d6aa049e7635dc9c3f88bf89eed31aba1ad)
(pk 9 31 0x5f8df0f32523f65a5d5e62b11ab4d638e266db8d518466c97f71ab652efba4bb7511cde3ccf23ad58c6699ee6f37e5d8a3af3db4b553c7c95cfe0ad5cde626a0af84a703bccd89e640f7630ff0c34dabff5baeefb0c6b29b6f58cf3e58be2db4bde0cf3c59f606f4d279b4a91cee2e93d4523ca418aad66cc40d6d2ff184a7e4751175b83b8deb24f153f862921ab7418a889c94b71279ea6422fcf0fb59298aa22e2b8a38dd3511df1735c9e23da41aab13cb793c35f4e40d276b688b833c7f1250ca4351a724f3c5b561172ad3e18edc65ff3b1afe1e4c6fb1efbf9c7c2c53283b4311708b9fdea1632ace36a523fafe22fcf01ad4e98363988c9f557b8dec6106f918d64ec6fa92724cfcd4371cd71e58a2986bc756ecbf9eaba07da3797aa3ae48e6ac35c9e1e6eefe8173de62a628aaadbad52534c16b41aa7ecb545052efc6e92ee58ce3dd22cf78d3291af2067b56fb0b8f1dae117930fb62c714d27ef6297f3c86d0853a1ed2c54b8b1b8535d6e117e78a9ea2308ac98cca35605dc49e07ca93ce4ec6f1123b56052ac343d5cfd027c2051172738c1bab5add5df145)))))))))))))
(br 206
(br 97
(pk 8 33 0x35de7e3395cbb0477c8c937475dc676dd6a35d214f195dd2815ae5d8288e84ab1f6574fb557486aa32ca5745745958fbe25f5053bf29cbf7ddd8154271aeb890adef3095a591858e8cf1776cc59d5d26e15df5f2fb65b1c616df98f9cb50950dc7e123ec0afa93e0d1fcb22b61a3b4775bceb5f966ec15f1559b6aa096a1f975069bbb233ceac77d46c62c9b8ba56a178bed6174aeec79564593e571473653c45c36e92bc52e275dc977d73bfc2682f70f9c89e49d446b47f77645ba6fab147f6a2ef98fabaaa04fbbe32b2ec57bfad3a7b65faacef62ad72fcfe1e1ff125f8487fe115af4234bbedba4945b1e59138fb7213fd148497654175b)
(br 137
(pk 7 20 0x1aa415bed9abb3a6062eee8a5c8d72ec4868c8b1f9a68fe5966ba4f22b5a720d570c94835fe793bcba3be9cb3363643ee1be4a44f868a74229038376a39d66222792e91bc4ef6e90c5d7886916fb3fd28fb9b2ee5c4ca3938fb23114b849765e71aefe9425217)
(br 202
(pk 3 4 0x371f95ad5361ffd)
(br 117
(pk 7 22 0x28eb22cfbd6bc4065d7d71646cb51ff3e3be010fdcf8d9a74f8dcc52a15ab2f781457efd341165cdd8db55af47bdfab94f426a80fcc076ae4dfd7d5cf7b208e2f6591b718bc532b01a2cd50fe3ef54cb018288a3edadd8bc3eda95a84ad4595c4c1328eb27bdfa85f557af3e1)
(br 105
(pk 0 0 0x0)
(br 87
(pk 7 25 0x19a22a0c44e5f4d4b237576adfb2c5d2b4bd695630b6cfa0ddd8b3c481f9cf24343f574b8a6e94d8bbba22735a14f891e5562bdfae70682e22a76a1adf9d5b6b79566e3ec1b43c615df6aa46859efdd2e25759a22a9c563f8c35adb03776554b82e9f15c575ae77a8417111fd6702dffbc05cfef9e1)
(pk 9 27 0x2b94856bed9622a56741df86e3ecaebac7a344e072590d7dad37d5d741db85037e7ddd2ec962bfd2ab85ef4f87fee0defdbe83668bd674b8ce3692ce5f531458fba1119259cb3a0d5cc46596f96d95a8bf306efd3f59309f4f35a07c6af7488b576a84dc9b22ebeba48b46bc45fee37da63fa7d8a1f59a63f51cb3eedf5366b41ad53bd3cbb758597dcb97f39559be0db083eb1bf7c047bf4fad1fa8efa8bd1d9f5de0d1172e55934228a557d47e7d95fe9def3e103684bb7d276e97617ff23b9f47792dafb63cab0935a3bc3df6564a56f12a74027b9744c5fc60fff7844e4774f856b89baefb7d5c230b2c5eb2a12ab50fcd45e0d6b6bea3779974ef2c919e551a8dc7e37eeba9d75367fe383d041a1ad6a7cf77d0681a84aa5fa2c25b7efdd25517abbecd5709387fc49c6172ee5dd4b79aabbdf51d00866ee27f09a8d7dde25d913bd448bdf537d64bf5d13c34bb7529fcd2edd05e77)))))))
(br 230
(br 137
(pk 6 26 0x285e25395abaef507936ed3d6e87d87f884df94f134ad7408caaf51e69976eb2b6878c1f87f087fbf9761728fcf7d4672cbde458fb93)
(br 177
(pk 8 26 0xd4e31ab324f4a3527e9b8d69c8882ecd0789f56c328ba5aa76a8da1aa1d6a4f8d75ef11b27c2fb62967c70d775268b1c4a49642243388ae39350836a39ee8df63ee18d5160b86b76ad33b1bd015bc1be10b24b63c3e77aeb8c8b56a48ddd45df37bce9765d29dde7cb6f01fc686dd22f9d8fb22c45376293ef32b55d949315c8c93bb185f2b555e835382e77863e319d746d167dec515f741da5a36363c8b3f)
(br 161
(pk 0 0 0x0)
(br 204
(pk 3 5 0x26d8ea162ef293)
(br 212
(pk 6 26 0x1759ace076a0ddd8dd014194beb345e1bbec98d5942b1af79f44952b3a36ec0e836aba6cd328295d65b8bc58f56ba4563f)
(pk 9 31 0x278fd5e82e478d618c63514cc22a0ad7794cfadd63563eb660b8d40ee14b5cee19fce766e0a6ca6fc31ba3b57a8f2de7e38b3323cc46eb39e50173f83ecb31258daca08ad61869e38b8530a6d5ad1a9e52cf8b9f58dfe836d69f4866d6a1d2a57bf28a6f75782e0a351be39aa6b37765bca7de0bd363bcbfac2ba07775c8d1b7bba6a70cc7646f55984675f5a997c201dace7da89c8c941ee79e93d4760506ceb3d59433350ecdc18cd3ef15eef01d77b9a4fac5ea38535eb29181c1e54067bbc1a0506def151bafee13293d22f0c7cba6cccb3f1853629b34648f41b840d14d49ee372a836a73a076a9eefa1307a6c0edeee6d44783d44ab193df16f951da99f6583607299fa7652300dfbafea79ec3363031bcb2b2e36ed641eb0eb41f4208eecca0d80d5e057b8363376673bf956f7180fef74b3456dc542f17da9d8e532632ab8018fee7433a1d8249f0875d48ce7e9dbef72528e8761039e49720e5b34973f4323c4e4b549d3a73bca7df12d66e7fdc5d57ea8960ee66a87dd95d6542fb748ad8f46818dceb29eb7def07a85f627436e9d6c50da9efab283f59468afe88cff173d5a9f))))))
(br 214
(br 159
(pk 4 13 0x1ab2a842bfae7cae5b7bc1266fa8dde65d)
(br 161
(pk 2 1 0x56a7)
(br 196
(pk 5 23 0x2fcba836a80994641d9a3bf8d42fb40a6def638dc4553948f52b63cb6f122dd209)
(br 224
(pk 6 30 0x1f7de9b35676fa025d1bc4b034b55e669b02b8900c3641e38071dcda5f52e86dfa754568b5a33f788a3719748ac12a1)
(br 175
(pk 8 24 0x6507fad3bc868f1f61a4f01f9e7085cada757dd89ddf9e38f2bf1f8c3fab5c580fee6db16388aaf41a2395c7dc0465113c62feb74574c2ebed4e69adb405a299bae59c3fb9dabc17bf43e245681e73f7e70fd1de1ac7a194e56f3b4619c7bb0c3c48df8cacd58ec08e1512d5434d08ecc0774e6793d56f91ca7e7023c4719218e6cdf44f88ee7193288910df57f2a995fe9eab5f623e9df598a4f19444c0401d56b58ea74d70c9f69ae112ba3bfdc652bc63edb63f8bd2b5ffee4673fd338e02c5e1bb71257592b4cad511723cf22b86d096f45871994d8fe2b2bb89115e2e95beb48f05d515a2817e515bc6327d6a8a5d09)
(pk 9 38 0x1f61d36c1b57d6dfb9d0daae7630b8536f9258335ac48388e31f78671cc7a714ad87952ca3ac8f1fd99aaab761f6b247a18e88a0bb9e06569fd5ea740ae97fda41a6bb5ac5ba01eca75bdc1727a923dde3b23343558ccc603f08b3c48ad578fe1f66a5abbaa554d80f8e56fbf8c6ad6a18d262d02e781d36562cb9d3686072b4acdc8b083579ba9d58dc606d66fd5cbf333ad4e6523cf245d080dbb512a3a025d3ec24bbf129d7ee76b3be4aad53543ec9a5502abceb73c8f5fd6110df5aafb3577c45df763ec33c33ad46817126ae68dc758ec60d19b4ceb18cc40f27a18eb6cac3e62c0afb5fc8f03f5a4d40a6f8c7d9a647b284d3d7dc1e54a6e99f7b91b769d743ed4fbc86474253ab8467a9e12ec24af5bd58cb6a745c915cfb33508bf575de902a80c0accad1f538acad82ba7183b846664838e31af0c84dd95c8b1f7d23291609375095))))))
(br 254
(pk 5 19 0x2decb80d637d52568482fef3eb62e293fa0c32cdadebf156a8b2cf19ef933bc0af378a89)
(br 102
(br 176
(pk 6 25 0x595566cd0383c1a864b06cb63b1bfc238c68e22b20da5ac51fa0c9e0774db8dd8af1fd6496075ae0ec0ac7bf74b2c3f95916279655c1983566ecaee9658155e54595ff99c612f1)
(br 218
(pk 6 24 0xea0a31a0d5e0f437c81caa3bc0a670fbcc79acab80b367fabc225365530936976a652d861db748ad4e0e47f784b31578762b669fbea463387f9b57799a9a6b7516bb)
(br 192
(pk 9 26 0x63026bcbc4ef73c19ee16acbfffb1c4f1abcbe87cc69ae22e758765d1574d59e7a98955362ad7f1df7f13a9c64fe55ff8c63eaa3ffc31cbac2587d3487b490f14fa910754bde5553a19d7f4c5651f4448aa783f2ea0fe503d3c3dd07f283575f58ae99b56f1b828cb86fa65b28380e538e1bcfad3655f081a3a370dc0fef24d7a5a8303b6562889ab1efcf7afc3a18aefca3138060e3224b93a8aa897d6f93d8aa5d337971d4e59ecbcf06edb0513fea6526c7f7d0713d377f3107a0d5e5be9cc503ecaa70af3ede5529caaab3ebf29f281a67329b13b51a86a7ff945475b157a9d06137df71d615b7e3c761f97e0d86988c64b5987f6a076581a06bca9cc8758cb5550340ddffbba65bcdc0d0396f7cbfe969f595444864556a0de39cf1340ee9bdc14653acef350f9d34f6388a5d5e54059be3590c8d5a79ef3709)
(pk 9 34 0x15c134eb7c71a7a891f50b15ee7bf9e65ff1388dfab1bea718aea4fcf7f98a98a6cbaedb6ae9a06f4f71adeb0ab90274df46c550bdcb3c36389c46fc71ab98df2ac619a24451f8a98fbd376780010ae7f03ef3aa0d8e6f5bd36db2bd0ec54ce19cb081e37d5e6c74f2a865276ac608fc686c7f795f96125f9ced4c2064ad253662cb5ffbc12522711355b6e83e8ce666d7bfca37bf354b4671841b3eb497fb2c6e3a8b6892061a0f98d061fc1cbfdb031ff6a44bc9afd1a70c52746aaa5f82f19f7cc7fbdefccd36052aabacba4560ffef19c637cba5966230a0d8e6a74d127579a6d16289337decb4584806efc47b6577d11a519fbbcdd34bfaf5927cf5648ee915825ea7bcf7cb9e4d41a055b1ef15ab9abcdd2791169e0d029eacafb1ef0e9435711f78fcd6fc61458ab6c1a2b33a7))))
(br 86
(pk 0 0 0x0)
(br 75
(pk 0 0 0x0)
(br 137
(pk 2 2 0x2ec6fef)
(br 94
(pk 4 11 0x1a793d48fbb3bc765c2932acae65)
(br 108
(br 90
(pk 0 0 0x0)
(br 202
(pk 4 13 0x7fdd9775e8340a6549a0d2d2bbd946f1a89)
(br 218
(pk 4 8 0x6fdf92f963759cbfcd185aa3f)
(br 166
(br 194
(pk 7 25 0xaa330da7d3cae9f6dea4660a111d03ade88e30beb5633deed557b2d4e053ac7977b856f038ce99f51ca86c673fef0c329abdd5ea759e1a86fbf5c6e1ff4cfa3b7e4673eaf5f8d5de4ec6f8e01a3f290ecebe8ba1f8681d4e6362e758eb0cf0c77e869e93d6559f61bb0e995c2044ddb519c65bae412b1a93)
(pk 9 30 0x198a47f8febae9a6c1aa749a5acc75c7659f53696a483d064662d8bb1c65a834aea7b0cff10dd6690683b88b80f34d9e57ad584e49af5e4af5f5dea33175d73d2bd16374d4762e5e5494f4f2ff3bd1fcf8441a069f64d3d0d3d02a9ec221e594fbc3b2d507f9f1b91a5ac7bf09f0dfe73296af08cc4f8eca49ee2ebf106fc92e9b315e7caf51e57a72c5de46afec1b3defd0c06836aae8490cf4f3c91d81be7daa47816bd232bd9e9261954bff7fd123bff84e8bafa2f6d9f87e749e2e818ce3ac98a6bd991ba6c71cfbe9cae8ba7f7e2e848e4f0765506b34dd7ae9c90ef57abab091e542ea963d125f8a8678b3b9ea8baff1dfab0d4e2fe24e48ff9f7d15660da0d8e86a76ac767fa4f84d5c5fe51d6faff06b9c544634b08cc15a2e03e3b0ec0ed4afc764eb70b2dd86aae9d36b76c7538bcc7f7b34936a8547397018351d8bac505be7bc318a36395ed5d331cdc6bfe23f56ec534e53e6b337d068649e7efd1a7bd4e52373ac8f4f40a6ae9b284768f06ac2c7491173ad7f6a9de117ff35576ed9a05c5ce7c7e83278bd59c6edb23297bfd4f87137e9f57))
(pk 7 20 0x7f869651951e57659c7260aeecc24f5770c3aef74d5123aa90fb1d1aaf47ef65166a8368b9dee9bf38c0dbb59ebf5d0e10efe85d361ab0ec14e1d50feda948cec72bf1a4daa864fa8932b3)))))
(pk 0 0 0x0)))))))))))))
(br 108
(br 210
(br 166
(br 153
(br 125
(pk 6 29 0x663f7b625d858f7f28d8f61b49a19f76c3f830fcbd28fbe68953ec046d0d68d88b14306a4ca36712cb9bf5e1bc3c26730152c679625bf79b351a07)
(br 213
(pk 7 26 0x2c6bdf3fed39b9c55f27219af0983ced4f0f86d620d2581cb3e58886d9718c37987fb6830173414cc621affc8676c558316e64ce22199683c833894cfc16681c31f99f504fc1c7e92f5bba7cb2cc7eb8bb667948225fab7799d7b)
(br 81
(pk 8 23 0x3695ecc6118a93e5ec0ebf17c5f16ee663bb68ef8c525ac39ff1e649772e3cc297c5f3dee8dfbf932bc2caa333f10ad6299558bccbf8da0ff45329dda91f8a888c57c960d2a8c6665792c2cd35e619cb17cfb247e4b46c541e62f30523ba0c664c36b2c1cdfed0ec7b6f85a7e8e8f8be40488bfbe971f901662a148ce831fcaf053280864fcbf9305a35e61ffb4cf81e3e4c7fe7daf6d8d20b1ed7f06f31b46b29b7768850f20ca6bc96cb5bbcc1789)
(pk 9 26 0x1dab392e0b35e58e2171fa7e5fc7c1e83311b4cb0face0e5d94c2982c63f5497f3fdb88cb7c6ea4348df31760f86b2c07e70cbd816b52656913fd015f07d4422747e016ed2c4b05c18a998ce5ce30ca0deca4168dfa297d63714ebc1b258c618f2c30ef28fae2395e794afcd00bcefb4af0b2fe1a836d98837bb02bb4fc5d91457bff3710fc36836dc98722f8ffea365506a35ce9733bb18ced933684ef7fcc27dd8dd67029ca4c16cb152583876f23c9044b5e8094989925e4c4b0f988ddccbf49879cef3453064b989f81a0c98d26f3fe18bcf98da3149ed9063c9902c5e82a4c97db76db865da62499ecfc4f0525fa19861f9cec7ff219aaedbea3bb1714c6e3cab3afd0168a7d933e59b06fec6bed0fc34a425f3b336bc55fadf1ae18e524715f20abc340b334c62a9fdb82d8789))))
(br 171
(br 172
(pk 7 26 0x1ec1b3ab747fd36ffbd9dfd9c58794da6abf44703aec6114a35f202d6a5c3e0daef8c4bf4cf60769a431ccdb6f0260a7ca4ec47b1fdbe7525ff39f07eedba3a5f469a47b0fafcd40e52f7db09d761f06c1f073eb71afd1b2618c620abbb73e576dc56f3174cfffec0ded899ea5a8c2df0d7defcbf931514c1af)
(pk 9 28 0x2bd7c7fc6ff9b7c8fc3e9aefeca4ca239366e104da5f3f8a836377fd9d5a5a289d88ece0defcca23a5c54e3f9015c486c3716d3e5133e7e56afe6b85477a72d2bc54bfdf3085174c6ecc3e630757f2d7160fef957b311447068c25f06fde73b1bafe1837476e5f87d36f938b468c2b7930daf92946ab50d3688e30bfd675bdbcc418d98ea4c54be86b71851a22111f19ed3dd26376a4b41ce303948dd11f6c051ad7a5d6f7ca1f0dc360ff11d6f06dee1fbf17c02afafcfe0d1fa910cc20e28e748f4d93b6f8c866188a23afc3a3eb79366103f68ad0d57b9ceb7fa1494630989d6f0f944aa156af91f8be8c714da5d8dd8d41ff76e91ad6bb34d5bc6432aa68c91f27f8256868d5286359d76b7a1a5ffc11f3b6ecb4946b11cdc30b777cb3ed823ee1f35a0a014936e23845247f767ba760f85a0f83ade969cec3633364041b4cf294b56f59c0b6e0b4914b8448f6fa5fdcad751c5b6ea29191b3890da5ede867bbfcab119836524b51b7c3bee975b9c4ed92ec435969b8f167f067e5bb2eccdbf367ba5c2daf7b))
(br 177
(pk 8 26 0x365ce1bc645793e574146dfedd6dc911a5662bde49d1bf43aa5493a0d7cb6abc3db12cd297cf2e7de6b3fb8649306184724e74a6b469e5ba2741b907472a64a3506277b8689488cca3a15243fff64993928ccde2f4ae73fa41333de4a536e9b67daf411faced60f116f4e25c8655d48d5faafb78fa5732bb07a8f0109c5dbc86b8bd1bcaff60c66db5bbcc1e80a0cdbb3a30d367efbe4f2923570ff6715ccf355e8ced5718759bf75262ba7cdfe7c662d347079ef1abb13e2f5e6ff079b846d6929991e9edd27d4707f695ae44f512349e74376fb892b869ba791d22769e4610b1f)
(br 192
(br 125
(pk 7 21 0x175e2f9ce0c9d8fc6bf4837b1ec7c1f070ff7c324b9b6a8f63fd894adb196ab7d9826df860959abc96863f4db50a6646b2e4bfd06c4b83276df07d360e1f82f4c8657b52b51d1c1e220ee75be4bb24b3bd5edf56af811cde511ad4711e45e46b06c8fe87945f2b382d276fecc584d58dd30471bc0db551d990cbac0a3f9b2526caaccf94330cab1)
(br 103
(pk 6 21 0x579e65c7437899ac54e46140598d79c07c95f03897669625d9b1008e972eaa331b66c970d1481ddb046662722a523e2157cf63189c8dfd0dacf7c6aed8e9ac3)
(br 213
(pk 7 19 0x12efa314060c83b78af6b36641637028c5067b0d9fd9f8f7be4b26db6f6755fd86d7f1f79db51c8d7391dce203b6d5227fbd8141d5f36844a9cec0b5edf66196d9a9ec1d54cc9f51c556f07b9f1b5367331028c81c6a1a4b01fb4e70e97adf46cc4e4aa0dfd1f)
(pk 9 29 0x1bb38c222df099da64636f198f8c4cdec6616318081fe76f8b431b41c3087ce41e1325a23a027b578cfca1d059f80e3186fa0b8308a0cf675512971fc7bd7ce82dda2a1f33410efd1fa90e57cb3e085e84d041b73999ad795faa339b150fe532e2f83652f624b7fe9be4b73418143a6f1f87602073eb591be70ea7c529e9893decdf828d25dc874a86b4b73a6cc455f5bebe3306f2e748f46845eb4be822bfe1489d8a017f6824b35768a91e1a3133151d068586633b62aaf82d1573a344e1e53aed25a0910ec7b6f8882db6b727c54a256868fbc913d834636a83df22a0d9447e0527cfa71058be96932a92e4b271c9d03c1c6e3dcd8652e9bed18c31f47549c955269b1850df206cfc96373547f3225e4f6863df25ca9aa4598d91f8c57cb3868a9ece7c96746349a195536036be2ae72aa4d36863f038eea8dc53da2f858164e26d88db63f46501738a92ce4be861face6e43ed149cf7c374d91661d8cdbe3e088a77ddacc7e9b0e54bd8cf54df070fd33f47))))
(pk 8 25 0x25f7df1384ed6f63734d38b1ec2c66b10d9366171a4c33aa7308a91b423157b114307c120bdda816860dbdce9efe6ed1ec197bad35bc8e4b9381daa930cb520caea4521682353a19ed18f9fd149aa6cc7fb4197fa1fd3c62d2397c45477c836648c166eade42c9be5fdfb228b8b3d94ec25bfb35677b20519ed12eed74d3e4e3376f7ca43194b6cdc55234374d0445ec43bf86b97dbee77cadecd11359289c54bfaab128e03ae27e7c3fd686b9f4e92e166b2fa0858ca817becdff0a888e9cdbecdf76641110efbab41b1bbde02a910d9b1418b8aba02074b)))))
(br 182
(br 176
(br 177
(pk 5 20 0x4538b2760522c7ecd6d9fd254b2c5274dfb38c81a12868ee0d8c62b)
(br 89
(pk 6 17 0x1751489fc7d67688c6b43fe8b8565771992b42b5fcd1cea29e7bba936b635c33c43e32e903b46ec74996f87c0ef359d9a11c327e15cfc3f9b315209)
(pk 9 25 0x9b7189b2b6596e187e9e3a7421f4d76f8891ee73dcd4161f2b1f95ca44f99ce9a0a4f0d1be9b1e58869981a530ad0dcb6fabcd3050ea3c14fdc9dc30a7a265d0907348efd22872da81b332568b93b2db6c7eae14cd78c5f0a67445134cc277902a85a2e37d1f167b75d74d95dc6af1feee7b25752568079b318481a2df4d5e2b2b997a84e7ab449e3aad233cbc5d30f9487d7c653bb13c0e968a63ab3b6c4579845e901396d40be3290ff341b09e7eae278f8c84f9b622d8a662576693b1d1986431f99be55dd5eb76d8361387ece27f197c16cd2b1e2330c8ee630ea7ddbfcc8b656c5dee3087cb399c530388a545e91fb340b42b1f5716f621f2d8893df8c2f8f83f967f189a98cf668a6572dcad37b62fa18e89c318ad1f763dd8d787f527f82d42af190f8486d96d07ecc3e2b92e532b198283e4ebb96f0d82b0b7b988683e66d40d9b2bdeedb3502be9d63b88f27836ec0d47738eec7ecd13d5cc81a6b1e51ee3333dd1b9d5e508cff8ceeebe15b8c7f1faed9ab6316df04c2d79add9a159902c325a73e7f19520919f)))
(br 106
(pk 8 32 0x7b8e82d2fe477d2978936752ffc494e64fa951cf73aa1358561e7481cdc3f8f8f513461d41e4fa3b87d19346abf13457f4f7f3ad345f648ceb70be920546830b8efcdb8cf71f5782c062b1bb9c7597cd1acbe9d937cf8551d7d3cfbc681edf74a844d0191e3793b468eddce31c7ee5573a4d69911e4f47dce135b9cc6f7fa4aee972a07b340f975b3932874e692cd32a6c8813491bc0d74b9ca36b49f52e97937efc1e1c84d098acc8fbef269a010788afc54bfafa7a8d7314b2c1ebf15a0104d19cdd2e7c54ad69afe2b77d9a2a52164d911e65e8404dd4aa8dad39bb89eafabdff18a3c1ad7e6a7352cbad2b7a40b2b15468891fe206cadcb5b32835d6e59cbfd248f2b8de74136f89ae7113ce7a3704e35febf8ec9cc3632af11a7d23a651f0d)
(br 206
(pk 9 33 0x358a1a6c146e272d80c64b7d9d4f96cd07c2cfb2da37cb74fdecd5380f7a37a5ce5f47941e43159a367119fa5d774d895be1e13539676243320d570d157cd83748b60f7e89fa357193eb01b2d760d522d93ae1a2d98c051bc35dbcc062b418bf9a48ee97dc5cd4f71179aa20c87c1b117998d0652a721835778bb34d1e92bbe8af7e038ee0c61a375697d57688e2252bb83d0618da9c8bb4631e2e2fa54b87ff4c5e9ca27b8c80d4f0c1895e88155dd268ba737e49b350f91ba5060695c1e9b7d524a74596d0d4374c1e571a25b1d57b7db76762e8091656272953a0c0d41cd748584e2b41b0fb794c61a863723bd39515674770f836f97d3224c83f0611fc80d47ee65d787d0de6b7ba64478302a9c2c4674c2c3c837d031a25697cd1adf817d25456587fef1b97e3fa74b40632bb56952296fa023183cd4c46e1f2037eb381a64cd88e052034e06afe0c5b0b0cf4a3babbd47d6a03292bb34b0ab48bdcec63788b86b13b4df16bf4b57645e88630d4f)
(pk 8 34 0x681a659689e6f7d4314dd22ab50a4d7e856cb74b4c764a75f118596c6b0f44cb1ffbc65c771fbde6a31ba6de59c53069a6bcc4515e690c1f0b2950ade633d1dce81f1858bbc4e50eecb6371f8ac341243df0c7043186da29703fa4cc95f4865274530618d0c2d9a0fe1a863f29333cab874abcf4de8f36c52753c8c3b03f0fa3c5668fbab4fe23c2567bdea728e5b4613e4f2d9d40ef78762e28d5a3aa7cb07f23c6ea7cb1147618bb0d15990fd0d981d8fe8683cd2194cd1433a929a686609e55c479987f0d36d954e46b3cafd27acd86597da64f07ba5f4b736bb57bcc060abf))))
(br 178
(br 122
(pk 5 19 0x3f569d147f6685b453337a44f7455dc12a2e2786bb5f52cff79ea0ecf2a146dfea7)
(br 102
(pk 8 30 0x694e0d02a196fde54b9f836fec63029aad846632281fbfcd31712b3936df831e57e64f7ace22a0c652ff4f92027e6449f588ebf418376cf7397d2d8e94a9cf51174b96786bebfe3340ba2f7c773e83633da7d3df7e5b06bb4ce4eb8297a86a08ea195bdd4e1611c18cb6ced5be9b7031df836dca4673acec606cebbea094309814cd3c531fc2b0ac2b4fdb2df6ef33dcce5b93eb792ccdda5bf48587e866744827543fafc1ff34912c5b059f81a56fa25970ffb53e458be27cfe06f9f48a70dd14466fafc35eac2b2997efa09333219e89dd)
(pk 9 33 0xbca4769ea113fada78991a5a285a8d46fafaa2380fa2860299c7d7f20d8dc0b915b61fccb349e6891a9e3798a48d23750916cd538c83b7913eb6d17de6a8b6bfc16d3cfd713c17da02d50f8aeedb05bfc2dbd205d12237b9a92d11d36b3b89509d5063b7eace833a8ee27f4b34532e5f87a9c4f76aa2ef8f349a30792db6a7310b01bf105c310cac8374df9968b6e312fc18e17b544b6da222386c64bbf3ef707948a53c97279270caaf753e8fbc4d3c73462169f3f0639379bfdbea25a29a98a0d7e0b23c2dadd0b60ba3437689f47b75f33e4f68a16b54240692b02a0d6f1d195f98cd53da2dd0494c137b65fa1a7bce4cfbee27a3cdd2799cfa665b7fa896dea89ee929a7cf2d167a27c2864b7cc5afe18fe6b253981226f70f94a36253a8d18a18596e02e9f86560de1b3017f78afe8120b5fd1239f4f8aef5e9fe730d6e94028e855e9efa232be0adfe161262a9f4b98ad82fde3dd712dc323c3fa249e2593fa54e71264533c526dd6a8a6125f0d)))
(br 102
(pk 9 20 0x17c2c388c57cc61d8508b4c31ddc3b7e1de71a631fd03e893ebbc0f098eb91d77ced35865f949a6621d72a708ba66231a9d9616860594ed87e063cad83ff4fec3e4a2f878ffdc0b2a8fd0cd6893fb4fb3cbf3500cd5eec40ba700a1b1f01548b3c2e892ef2e3d416d31deec64f0d01a0f053a05d781be206abde42d09816fb95f616dbe4e95dbb4576e2c344ff81eff4f02d0584cbf05278e98c2949bb50a5acd028fe317895ba4a62bd98ac63193f3e4537d058a414f75ddbc0bed0886789663376aab5d5148521d85a07fb96cb7ed9d3a285f3f87722c670ed793fafe75a8ef72aa75e9c96d08d16fd96631a846cc3b658ce0a2fddc3c5adf8ad4e355b0cea5770b7a95f99e5fd12159bdb933c18f450b4f565b5ba84fc664ec969229df02d033112e13463fcb0bdd)
(br 110
(pk 7 23 0x1e26fa079d47876bd3128214fa635b3857e5356fd069ae3a82976829aee985c050a23e9719233585c8f790176a62809f5a0ca533edc8292259d86191da91f678d429a3e4c5d82fbcbb3388f0d11e0f65)
(br 94
(pk 8 26 0x11b6f02eecb637bb52d15b45288833509a0ba6ed0bb7209908af7663e6dc0bf725acc8f0ecbb7c0b790fe1aa4076740f2de0abca216df1ab306a4c14514982e5307a925038fc8db8bdc65d305c451b9bf5e76cb88d980a56d150a05c0a69a8fbc299982def26782a1588db2b10fdc18ca6ceecb65da92ecc8e7d9aecfc51cd01634af35e92ec163a877faa297696d1bba3c8aaed0b493f78eaee29925450482d5bbf4367dc44f5490e87b9f6fbe8e726dd3c9be1a460cf2eca8f805db91b450c98dea5bddd44a7abb2891e67)
(pk 9 29 0x32990f8da3eca66db7bb53776c6cd17ebefab7bb5494e2da56933374dee0eda283cd4dfaf259ae73e1ff94e7c0c07af867988cccabf319da759a7aa15c37bd76312a2508557d5e8eaeeff1bca30dd817aa067adaeecd0dd5f0f1cc88f52f8688a059d377dc05a9bb9fef3cf856953cf8149dc98e9859766ca0bddb6cd5dd7ecf7794e2ad146e32bf3a84db6737b96d2fd22d81646340d05a0cf5deb68be8c18ca1d53bc7ef2ff2fa9d4477b74d67276ddd2e3a8d09bdc8dadbf40b2dc3b70c67a94223b3d7c2da33c2847422fbd6c22883e6bcf8ac7ac02e9434780594b9f499a97675bdf56dccc795b0bef50cf19d3d7d329446528a4d1e74997745377429f26a66034181d7f0dde8d23585efa245d8e60761afa86176eb09d35448f37599953dfae1c4412368a22a023776db8d8d61158a8fd0a3228ad99be9ac71791ce7a0ea88fccd3d76b75483e1e864a1717c6244d146e7539f29929882f42d077bb74d0455b61e5b17fe944528f147dc1c4ef5088bfce76e509a6a247aeef22efbafa7a99c73fbae95d9eaca2328c6967d84059b2a1357bdbacf23e1a47)))))))
(br 192
(br 166
(br 78
(pk 9 27 0x51b8fdda070cea8646d768fce89eeaa587336d9911f97f725bc37d76897ffa27d6b51adbe11ad03b37944fbce74eddfe5f02cbe4b3a2471d7197d5aff28beb91c95790c4df521dba629479d3a7098be5213d53517c5fc3b0d74cea86930b17d4f361532d2606cc2a3e0380aa4d7e8450df67a5e9bf7ebfa5430348b7df5c35cc5954f234a3668bacd61f1f7444c1ee7071289e49744eb73be94ba8e80f2f896e43e4f57afc66eafb2652a7e7c27e4c1f363ff219cc37fa1f1127d68f986521162e75f8de36900fd3eef8e81cfc93344895a38df3fe6ede256a0f37c7c327bcd275689b8af7fd3e4f4983e073fe19acaa5f1fe677c9536670ced5290283c3ff28d50f173eafc6f6ef91519b7df6bf1c38944f51affc8f1bccb3632e2659a83e0de7ce90c3c75fae3ae890f7c367e9471f791e4895a353631bc37bac2694730fabc0e43df2befcc4946c61dfac5874d45e75abcc4732286d17d5f1cc75cfa195f7)
(br 176
(br 102
(pk 5 12 0x739a85b44f639f792985366df1919c79345ffdc6be23bd17581a0b3f)
(pk 9 39 0x9a6913e8f4986fed0d28cff8d638d7a63f11ef6e3218d38b82bee75a5d3e26947fd8d7ebf5616ba68bd20f1dd324decb798c349ee5a17deee9be53f8b8d4ec8e9fbc68697b88f08d7e86319ffdc75e835c697f91b8c3b8eb11feec705b17290fa5ce48c62f5eb9d2e7287fe3b237af2906e99398b8d361034b189687bd96d83a9f3384799df2b8c6305ffe5305b3d31714ec2f9a2427c6c73d63b8d47495127a51c75f74789d0db7ada27a289cfafa3c8cd226836334b8f84db3f17e5a7d8d144b19e2c1dcbca1d0fafccc26974f89f9227317ff36df5ec93b0b5649944eb4f0c9884c0ecf71a7174bbed7a3179eaf2b845f29961ff03b2728bc8c45f1a5f4eb05a1b6cf21da8e1929830ce476f24ff727bd30cef63ffae184a5b6cd06c537c89b316a6612a3d7c7e35ed12e4c2a3f3d3dcc91dcb48ed3f45c1f259794c486264620d47dcf727b720c2f6bc6725d31f56df298e63b07816c3250442d07b6c1b622f8be6bf7b78fc0385b8b98bb6c2c6bb70d27ba88995eba694469521f138a4d43ee70989c710588333263f3a76f11df8d71cdb07fa0bfebdcdb669e7babd9a0db6c47fc8c89d6e7cad17937bd1))
(br 232
(br 102
(pk 8 22 0x3d8075f2dc2cf605af5b83b7f65f07ffd9966285a73f81db64a7c731d292e8ede4bd1c275fce228f2ee6aa7c8beaa5bedc611f92c0c511b5f25f01eb1fb92e3a14555293dee44510d7fd550abf1f0fe6e639ee2f070f67fcb2dfda19bf0beb49c67e1853b38cda1fcc63b11b8cbefa308cbb4f9735f8bedc513173b227fa48347c1fcfc2cb7a59dae35f814966e1b1eccb0b17cca9c0b6a7fcb8d9463640bee351f02da2e5f1fdd8c6b8e14ef6f20f3592c161f7fbdd0dbe5f1fa5a730dbae2f98e0efa853280e625380dd363ab493b66dbdecb79f83e8c5f1bab18fd5e826237bfcfe1bdb8f72fa3f918be997b4515fc7f0f8e24ecca795bbb19ee31db405fdab1bb56ed14f20a345d7c7ef902994da4da9df20714e3b2de054b1960e17ef)
(br 54
(pk 8 24 0x350fc3c9fd8efec6efae7b1b5da6ac978d1e3285a0511eff3287f173173d9388f05afac7d63f0282cc5dcec2d07706d3e1b7e50d3496d47eb787d1a7f659ee0a28a301dec64978eeaaa246d8c2aa3296d02d76fca0da7e1b0a2d4cc1b0cad4f67f17f346b7e070cfd1ab10bd9abf03a5cc7fca66f49f059d3479511e27ca606ffcd4345f1506dc27fa8e3e8b83683c0766d7c5afd2f6f20a899121682dd363b6e4c71b6de43fbde9c91c753485ea517d18157e0fc36f90feaaf8b0891ba89cf8e2f995b63694c32bdcfe1dda2e9729cca4e1fd3e05fca938eca73dafc0e052de533cab18361b48094dd47bdb26c6d7f633752faffdc25fbbca19e763da6d186407cb3eef2a239fca73db101c2c3f8bec5fe82654058e371d01998143e33f24b8141697ef)
(br 42
(pk 9 24 0x38fb53f836cc1ef7578159616bfd2d3327beb5185962a0d874140e1fd578c4a82df314d834aa13eff248f7503ee36a930b24c9332059b7e505a1607658c29b4b50a3706df40b333fbfdc65f7319fd71ad121ee0e16629b12cc7e4b79966b6c0b53b301cdc059f9f41fb7de6f43bef2781d83e39b63698b45c0eff62e0b539ab22405a03c5c7f3998fef66a0b7c4441bfa787545f23de65f2a5acdec06f9d9d47d66dbf07d6fec3ff7a7d1b368d4f6e31fc8fdb0d34e20df4dbf28e71c3aa3ffc36a7b288f1d7dc47b50d2befeac3637630d8c3b8692f44796302a5a4be05a3c2bf630ee388507d1d1b398bd112473166b357b90aea92712fec8e1c46a478d5be8da7d2f0a0711e161a7dcc8ebf8e65e0bdac6871bf07f1de41fe2efae1a7de930d0ebe836074b8a834cae17d75f8cb0ad174f089a846febf468d2fa48e0fa5e9cc747827eea2491f91ef90cafd7c9663892be649e62ecafa4b330fe3e5633096ef7936a4b81a8f2a24d94d55e754bb1ca227d3cb70585e7e3b)
(pk 9 28 0x3b0a1d432c642afebe0b7d1bc2fb97d111cefa5c74224e85793794963236a239cedeac37b74d85a299f66867307a6c3e42a525dd505ce1eadcafa3b11511c8e83634322f839ef1c9719c31b57e4b4697c0e8c5110081dbee1d17313906a3b4fb281f9a40da77ab1b8cdf7af9a8f6313ed8dc0ac738b6f92c865ee11902fe817963f7688d26fc0524cda4e351fb731d3c93667d0c9a9eea23327c2c85a77681c30be53e3b29fa67f26c3e23f906a081cfac4ef60dcbe056dfbcf6f9184966a933de6d0fff2b28b7323ff6c7e30ebee790fedb49d33e8f069db3376b1c0a7ab0d2a25639257bd847afc693df2b8ca6037eedb768fc8f578da6a3d59a9fda2be511fc61d874f6d5e4d993a66d1971d4fef08fb83b82c7c9b6cbef1b4fe49fca49a78961a269268f17c7e269ea2c6df73e91c2149f652c61de8bfd7))))
(br 155
(pk 7 20 0x53bfc1b1ba5ab7f8b15b4e8ca73f0ffde28eca860e0fd58d0eb9765fe0d4bfbd5aa49e8a54fef1cebd28b44b3eb427ee0574c3a831f89c06cd197ca0d8dc67b6f79efcb17c1c06d58c94ca4faf8759be51fa917dd3419d6339946e6a05ad16fc5c2c364678de6475d7688cc1437793df0c752629b2cdb071a8f56bef94614770641aa893f70b19948fdee061f998160fd3633c3b)
(br 36
(br 274
(pk 9 30 0x720a9f0daf26b1132254f0ab089a350d0e9d9058f3f42247d738a4bd48d48e39ff74288dfc976470fc0e3763857b51e4a29e48d4f8348f18447b2923b8dab1498eca23feb9ecbfbdc2d585d33d5c6be1a6191da9c4d5843ee3463deca4770a6ac9c857b9aa08a83bb1d7edf46c8f3a84482240aca7b1943485274323d171e4bebf63be4f5646d6d25cbe1aef70fb7d6e0d2146cfba09cadc3edf1106bc9282a9e4652dbf829eac6f0d77d3128db5627febfbc91c4d13e8f17d94d44ee35e523b0cbd82d579a2f6e5be383c07a36649406ca3280cd223cc8f4e351f11e4e335ffde17d25948f5229f710d98bfee1f1a54e27462f923848ed68f7900f245f6b01e09ec46d4279b2b1fb9be64356715519526c8e57e396ef7861c5cf9bc5f191d7de37ee88b0bc8bf9c4aa0d3ab7a62c94d93b26505a75c1e4f8d2274342ff9c6369f27ca7d488874c80a79b08a6eb86e4d017440e6a6d8da1b4fcd598be22e1ae269e5a2f517ffc5f02fb80a3e07efe050b1a2bc9eac9f4d75693d8c4c76e314c1e968687b191bbc96fe34760f4b46711227ad)
(pk 8 22 0x5ffded101c7d07a3ace8267264657ad53d07d0567c724cd7dcc7969d4991ed14199127f7016db346111414b4cad17038588f49c3136f60b41a5aa72194ca4c7e43239ab1c8fe81f31f70b39117c9ec6b0edc7d66a0732be6b437208181ca39b4389cda2e9691e56d1ffc3c8198a5af93df6f1123d3b2be3b0a6ccc76a1b42d198ccdd5e620707a332c06df293541fb86e7b689eff27ba9b75f0fc3128c617b293de96b455120e68b8a6d4f97ba3c46e41f825381d0ad135793e40e9d93d17defa2af42d15ba247a7a0b55e9e504da7f))
(br 246
(br 8
(pk 8 23 0x4b8cb2965df39069188bdc0a1b5bc061b7fb0cc19064505d3512371483847b4b3c980eaa9b5f052bf6f49ba61f1b81caafa4df2b9d8f280d11dd319868c2830c66cccce334dbe50b4078241a971b177b1efbd62e07b957ace678e202f657a94174d0633c72319b287dda7462ff17b2c9b079886b8ab6dee4ed8e3af64603c1861549859470581d1db8c794f6055bd0119cda094989f9069363bfb14c2642b2b2c298447fa3cbd6da19ff8e57fb99cc89f1a50a927b09bfdc64f968ff5fad0ce4f55a531f02d4ba191bdc551f2f28335ee48094c8f2bc967a74308580b1f07d1e5f3ae2e1f1696d2985333b8c74554b5)
(pk 9 25 0xc653dab1bde3f3e939f65c930b071e40fee7d034fcf6a43f3a03950da07c1db7f4e62f658aa09d60d834755e6e0bfebdc1449fbc5479558d1dc3e6280a6c6714c6e76e8bb3430755ee98cef63a93f793b4476698874ce9b7f8dadb6617c19360efec7f329f2e38837d636b45c0ecd6d9d6f94611fd8ea4b78149e2f3329927da64d171d4b58e038182dda63a0dfdbb467f940b4f6a4f79fdf5cb7815f294c9bc5c338340dac60b5673142954169b1d499b4af24c1c6d3726c6f7d71d63b2dda6514c6d0cf3d1a5fe82db664d99988dd969368bb453d9faf814afffdbc6e7fbc954ec67d60d7ca7ca7e26a15a27582c0a65ad0750dedf4be0b0686ede541beb31ffb2bcf6643eb19c2d933fc1f758c88968a4313cecb43f8cecce16894c19cf29f593d298c9ed48fadeeff6449ee933ca7a65404bca96bfc537ab1eb5a19febb5))
(pk 0 0 0x0)))))))
(br 182
(br 102
(pk 7 25 0x538fc554b68c253c122c11c06d563948a43631876e3e5ab1dca618c6b1ddf2a763dcacf5637335396f06c7e90a5a8365e037e42d2196e1a2f323a555ab9a03f1d36322df1c6e0349313319f05a5207b545e08e0b4cca4f56ab39943b0f5c70cf948152d22db8a9d7fef0c4a7c67b8536ea70fb57cb1c29e68a2641feddeac0f1fcca1da7a4f7bf442f07)
(br 222
(pk 7 25 0x209fc93656f9ea3f4054ba63706c37818c6662dff2824ec6e299b7cab3e38b3c9bd58df0f15937671b8c61681b0fdba5a07f9d91b2e238532649e3a18767c8fe0a0a7674da1a5a88e318dc0e2b65990664efc52656d245814cc1683b62a7)
(pk 9 22 0x126b619fa0f9d067d3b074ca78d6dc93c5c7338b1c1f278bc3c49b5d50fe19f63b7c9d83e081a0f3ffef482f318381f9a27863ff24762e08d47c6c34749ef2856500d31a3c5ebf9e4a5f49e05e33dc625ef531c527dc79319430c58cc98c28286a75bd96d4520e23cbc7161f538de6ccb19d50e9447c7336aace3e320c266c583f267d526648ee0a3dd8bc5da96757994063aa4719f263397434470aeceaf04fdcb38283f8b927f45f4617eacd876351a911c3b719e7f1ab28654afc520ae363a9d91262e3f9f50ec326f2876a771b502b19e8a4cd2946a72dc2311c7135bc66c2eca31c71723ce9b2989f2a7c71267f3102add3c52b64d87625cd5b293cc4c8963afdeebfbc48d6e1e3529f1737e4c1db1c66189b330c13f70187c6f395bca64cb3ee2353282936f921ed38b8bf32879a4da9d7e4eccd6e7d0ecfe6599acbd23129e6d6c512494ff2620ee1b7c3e23e95f8ee62eb3863ef0f542cf26f71bb51afd32b2c0a2fa4d486588360721f3b0a6063f332fd1)))
(br 102
(pk 8 22 0x1b2be2f868224e8bffe4b4a6b08532b6fb9c0b551ab31a89832bf8e354f124c67abac228c20a2916a2525b67f6566387efdda17c8b36a90f7bbd4a9fe4f70f9918e1b7fdd36f750c6dfaa6a9aabfafaa82038ebf4e2b028c75f1de9a97390184d24f51fc5f530a35676bc946bd5fdf583e86aa05c97097f778c8d592f8817aa5bc44bc15b56e97d27bdcab01044adda4686f502cb6356aafb2e2a87cf57d192dbe57ec757bced6dc35f93e54834ac6c48b096d09d504c3eaa0cb57683674550c61a80ba4fad33c7f028aa743b024448a7de07d1414f96637d5fedccb6235551f36ecedfd8244db9d0de16ed039f90107c141262f937)
(pk 9 23 0xa275243e72f76fbed7a3f7f8a8d51948a40a1f311bfbc6bf2288eaf9f5c340d0d1d6a9eabe0cf7d7428d5a88f70fb3c63da0b8d5dbf4fa5e51efc03047861535e939f3e4c558c2d57be8bd0c0df6958fa6a3b6c6533e5fa712381858c45ff72d80c6ae46a3e02fd1f83f7e659d02d9d83e03ed1e4756f520d09779ee0f1de050b9daf2823cc91ebef6d8163eb53cbbd617bcc4fa2db5f9b7025ef077468a3617099124783bff1de0f2a2de3ff923feb88f0f2d5d341230f8e85c1608b717bc2d33417c5d44876ff5867a1a9d7c9b8d5bdeb3c31d7a1a5b8a8fef9f6273b2b7cb7174dfedf03b74d44be4ff57c43ddf4162b58c0a3bede86405963bd8858cdfe5047df16a5f835da5b793ea3066b1fbedc8f03a7b8e3c8a6bd3546a750a0bbbd6f016b5bf086ef6a0db540ff20760ac5c73dfdb8948dbe678e35638173aff49015be8098948376e1b4d4fc57aebd5fa295fbb40eb38a99817de078ab2a781f404172792cc5b9da994695fceb7f814be1eabe4f46a077cf8671d7c9eeb69c2f25bdf3fe33b628f0c92cc6dc526bb67f622cd0b8df3899dfd74900f5fb74305efe2b1bd4170577bde53))))
(br 182
(br 176
(pk 6 17 0x6583e6a0db6d9a33e65849499659cc4a4a209578cf992cb68383fd2f9f72307f6c514f07f345e5b04856e9326fbdf449b68a937c66187996327ebf)
(br 106
(pk 7 19 0x1f1fc5ecd39b9c1f2a5b659885e5fad12cb8132f97cd927eb7c0f748e8361f7d07dd2cb4d774de67968afc754fee8c5f07ab474e63fb7c714f488656779b6c7f0471d297187c499b0f5395b7ed40f509f5ee07d697866fc4fbdf6c674d37a9edc235f114b92f36fa65f9)
(pk 9 26 0x490922cd6f8d609c8ebe9f47c6f4789c07522b9f98876035382b574681edc5448ad3d46beb6cca5e079d23b84b8cfa3e0bcae2b27ab43b79b534734091368f2f52646a2b2b8c65306b2d7b264a5ef66a764771a69f7e32f8d4f8e15c1f6f03cfe5bd948c451ce2f1fc6e0b4b60dbe87646cd808be5353947a40fb44123f0182d1d293cab48c3b35154bc2df21448e2393ca4f2383c5732078f9481ecd9b03d11c5e9783ea129067f3648ae6a190f0587d8e4308e0d8640ca7440b43e0303d0d248656791cbc67c7d493a80c67f44a6cb6dfcca3341d8e4ec610494a480ccdf93543de50c96ccb1a4ded93796136566411dd36f8dc9206668fb6ece2b9b8ade6b80c9d8c222abca27d6a5bf1cc786db65df9963204df80ce65b27607867cbc9b517185fd2290b03f7c136fade08ebf05b36185687f2445fe6bcc035fa905b1dc604b56f2867e51a46e58ac328f9ab111c4e59627e93fc6b2412528d66994a247a7c193)))
(br 122
(pk 6 25 0x24db73d1d924735664485b5422787623e3b3dff5345e447e2e5b05a30bcc570946dfedc45338f754e0b)
(br 66
(pk 7 31 0xfeb46bf40ee18beb6cd7c89eed09a3b9887d36cd3219cb622e0020f432584cbc5674d2787eb496db31352ae8a569c41d9b7aa7542833cfbda2f0794285867d4ceaf46915a1e9f1d6b61305d8cf1fca19323cad0b13d5a56af89f0b078270c692df080cf4f647)
(br 76
(pk 3 3 0x27a85fa7d7bf)
(br 214
(pk 5 14 0x14afd6f191afbb4553adcbfed13dda55fa090d424bc7beac305def)
(br 202
(pk 6 20 0x1ee790585b506a12f5fd686a3f0f190bdd744b1d4e6adf87fda354f65d695b9a76af29aa4f2dfd7e31562e9305c57b270a5bd265f2d82d4fef)
(br 226
(pk 4 14 0x114a42c7f6ec74f50df4eb0760f19cb6a7)
(br 208
(pk 6 23 0x237dc2cd5afc0b522a374285a57e327cb6b7a6c005260bb6df5c0b02efe8662c65a28c6ff42bebb715bcb6a240efb69b74d05d261db45c25c98bcbef92d82c1d9e2fde27)
(pk 9 32 0xc65f432d82caf4a249ba42d4497f4ee119cbff795ec32d88095afc2b2ebdf8638353a3b955a86b7f6fad29cfc323702cb6d56f1e52d886a163f192da9c7903536e1ef513a42edc1e865b0b9ef6e82b1f9b70cad7e45157ce3e91f59c5e66a80beae13847e8262520da5eee27c71f4a18ada6a75fbccd4e9dd7d41dd18d322e5d75ff69c6ed4303baffd1a6b0bb189f18d3c34efcd4641e5b4bbcd0d776ac92fa6abba1ba4eaf77997c67758e9b785d681f25dfbe8fce36a4edc20eca55e8c896f78cd0829466b4688b86fdce9774d3239cc753ce242de4258cd0bebdde66a525e5082cb6b7b6c2f6e1aa3287a418cad1a9e0f1f81b2f512d17476cd432dc9ab8e107c64c72633926f5600227d91cd368a5f13a9cf2a147616d1841d96db8944160bcf45229b715a4cedc4691968a9ea3b28b8e32f0ff6e892895b1e684512165b153534c65b634bfdd6ae30944df97e4f1f0bbc776ea25b8c989f548ec3f6581c632eb8ada8ca146ebfad0fc34bb5016af92b54988bd0a9e8a8dcbf934bd09012915a146e1e1856c318175bef02def0b8d4163fa247c85c31a8d6fd3c2d)))))))))))
(br 102
(br 192
(br 166
(br 105
(pk 8 25 0x16f2f89d25bd1e65c9ec51aed6b2de9f14b90bac598929ee63589b14758e31638a627f151d70a785d3538e78aed24c75c341e584e6aa433a497d48a2b1c7f0399fb8bef903b1c1b1d476c78e72e0227d2e86665e8c0d0e87567960d988b0c3130383d19b8e50a52e5b41a1ae0f191d73e13758cb557b8a6e766ace2f4046ec7333125d3b3ace132daaf98faa6398426edaf38ca594778668ce62f4a6360f18c9ebae2a81b149dfdc4e446a3acaf853a431304d194e163561c924a914919963ae2bf9ee485399953c5e83c09b35bb1d67235d713ea41e18e9c343acc8a44c53240c09ba80c5e06a92339ee58a35179cba70cff4f1af687426460dbb4dc1eafb78136a4608454e8508e2997244967ee75019d60b391f)
(br 112
(br 209
(pk 8 23 0x11a364af47cf3aadca48674754f7b9da1d52036abdc671c8d2325bdd04e46e3a6d2f5a727a334629ec2b75fe18e945aaf76b1895ee49646394a39253a23822959cc435cab4db3730e9b34aed1b81ced9b27c4e8363927e4b6f711a6c6eedcb20f9f32de42566e4626a61b81c7e0501a0dd36aa59c42e9d175f573b66a989b3a643abfc13e69ca74b09e74c48c537218494712c296063927938a7196cfb91394682ed59c6e629b17954e66b73a19f2443ebcb32d2c6d4686d9b2ea0dda41379d1c839963979639939d0ccb72c7030c86495247153b9d9881fd3e9383a81a1b64e63a460d01e4a36aff70e94abc6d415f8dcb6c77c81ce497c76f)
(br 53
(pk 8 25 0xc48a193b0d71b4d6293237954e6676c71b3be3119179cfe896bc69a9643e7dd31e4f961608eb726f9c422a7668a7b0ba6abd7f1d58ae15ff6973ce43d5d8488fad3e533e4fc36b136c299c47e1c575677c86488640aed75b45e337c55917308b1e3b13e67334f2227f661c40efea3b179f4fc6f73b11399c9d547271898b2492d63249270cfd3ac0738abd8edff70e20d3442f4f723279129112aa9078a1254b935d7a8e491c7dc3cb5a8e0f469d65d93992a495655fa2a7f5c703)
(br 125
(pk 9 23 0x3a66b5fc90349110d703b389d5b20f32c1b28a32d183cc7037a8d98d8d607c97d1da381a1dcb788ce20d1f87e1e6d335cda5d62268a7b12071469396490681a36b8853a331cb5783c0607a5be83b81e9f4d79eb8c492de8d3ed551c4b1b3a36e6a87732c63a771c761ae49252dbe791c4af37b1d36233fe9a2af35a35473a6e63a7911945267f1a766f49b63ba8a2c554d19ef68ca2b9f1ada2759de55ef97fe7607fd7192e18f20d58434f54679616c9d65131efe233fe513e45c52ab00d14535b4abc56a8d9d101eaf01dbc1a8da8ef9471689d622bfb123df24a217867d5f6f51c7168afe51dd607fd1146d717180707cd8e96f0d32ebcfec0cd1d52a78f33c1dc28a11b122203419bef238b6217dbdd32bdf40f6b1d5b27351c453b03d58da27e233cd649d125b9f6fc32f474d2c6f17b96d00f2c7173e6222fa39f46f1463c20bdf3c9449c2959cd4b3df81a5eb1f2c22c438c30ea5a8e1ffd1eccc0e526acb5fabe49258e0696d)
(br 79
(pk 8 27 0x49de8c2e9b90796c6f02a0d36516a98936622f41e82d522fa19417ded1781ce988b1ca3b906939361d330c17a92650df5c58cb25a77c583b02aa692624fb55d613a5895f5cc27434123259c472718c4a37b4b9ec51d13b5488f37f1ca7c4acd622f41922a7276924fd1c4abfb9bfc8092845c592c7396d55b37aedc719ae58f5efacc2706bfceb111ae369257f4c5e91a183c71df06135b1249792996965b858feaec2313beea68b3b02e095637894e80ee1d7faed0ce3996a7af03)
(pk 9 22 0x1ae1ac7119d3c9565879c7935bd436d1ca23d4bd39e29ff3883a1a250d717a378ea1acc4a0a33d58d8f1622ed93fc5b194181dcf86b9b2f224ab1d6247d45e3b6f25879f4743b05cc4f9fe1ae7a8efa257abe4522f389f38e73d56310f3fc0e960627c52afe7bac36abdf49c65a97c8bdbe629b32db22dfe6bd24df32e98f24ee72bfe87618758e75be57c834727127d0c3fa3b9e43c57381864e4bfa913fbe63938e25b2b1fd0cb64038629071cec0ce76644e631d8b74a97ada7680d72df7ca5b35875d4e6a469a46d9738a7e80f0cc77d0a4eb93c999f51dce626fba87618e52c0c513a938a41ee99e474e57f658ea8ce28cff79612181bcfa727abc6ca9412bd1b5b8bd1993e48eb6f53947435879ec516e343651dfd3e1c57ffa584b0b36b7386f73c38ac27973b372365cc17a9e39dfc35cea14d29d65b2ad8a62f3961866b1e55ed91e7e8e4671c0cfd8d6151cdfc77d2893e8846e48d89cf1668d393dc695be6b3a61e793de5e9adb0a7c88e9d610d754c64d17929ce8bc4edf71b64d131268dfc1e2f18b58191)))))
(br 117
(pk 9 23 0xe54e3ac08fb601d569d7e5fc151b279f553bdc281454678dc224b7a6cd9d139dbb58e835bd967d6337b6dafc5e258386cf78790af9b70238135553bde0476a75c2991b225e8fb8d9037dceb078cd29370a3553aa8714186c759ef6f322333972ce338e07953464a6eea1d4637b257f6665c496fa1be38183f0facd59b829d683015540d8dcfe4b12819db4e336a73e283e15ee11246782cea8feefa9edcf3df85f2856287128e7ffd954d55f92c3637175145136b76b4e3303696a98286e5d6283d47ed3e506fa55028380ef7195bd5868e64a728e65ee337686ce8cd6707adc657ef74198be81a160632c4b0d0362a081c0d320f6a9a8fd365f24f7b1c07330fe7e3718d380e96d38853b338dd717e713e59d8a60d8eb80efac6a9c66c51cfec5415381dedda3d82c3b96bf01bb4460e53b3b7d12d96569a76acd8cec969b0388900c0e5f6f0cce262dbda8559f71d366afb80c75963fafcd6dea399ff)
(br 113
(pk 8 24 0xf9688bfa9659ea8333c624fed41e4f768dc19278c65c6f33d360ec7f7b07fda7446a3fd50fedebb5aa07a93137cfcf539b3c971d277934745cec65b9e4fa9963da52e2e1414763f7cae7b5d1312112190dbde55c51ec0f276298909e3b41050ab0c6f908e4bd1c0a73393517bea763791eebdb09aaeb18adea5ce4f5585e4aae792d9553154c78fa9d045e832598ae332758cc13316364dbadcf55385b23665c7d6745e276a7cb1549f2cb291929d885f61259d7ef3eaa99480c4e0f0ff6975efc1f331d62b9d8f7f2ed328ce32179998ed83c96e30512cdc9e768eda99491b821fa7637b09e462718294fcb1e028ea0dd363c5eed5f9d6647f0ce283e723a5b333993863f34e0e9f87c4e961b8509470eabc828a3ad4ca557bd530b)
(br 109
(pk 8 21 0x3e4f61b6a6a74cf00cc6072d9bea42989b54677e7f80663fa00f7c7c055bcf63087f555f9fe536504e6570a087cfed45551d7f5791a092e06663ca1f7d6f858376535058ec7fe743e5ec171c01d7b1e064eedebf638336fdf2fe3b1e589bf4e6586ccb3a6668b7ce227bfdaa0f0999b84d52c9212ec24f470cf8519beff309ce5201ff83c754f0437659a84d667b57a30a9d47730d01b3df8edf852e919e11219baed114cef6a834aaeb)
(pk 9 28 0x6b067c96de1ecbc9724742f0f2df1b1ef1e1796f4aca4966c73a617b2b9db9f3c9d43fe5989c47fa51d63d24e982b7a6ac7fa316cfd119d796fdf3a66228aa8fe2681b24f7f0b44556a0ecca16bf57a2f7d5473125f9f868de5118c7f00627688de51467bd8035f87d5ee783c6f25d61bb471c269d3447eab09a75b280d3a92b9ef7c23ac1ad406fbff925a2ff1d329a21f2e3444e07c10152b844492ed4ec6a38fcebfa59f7f62a14bf25c0c470547251e648ab270c7c2497580aca2ae144bf3f8a68be9f9eff259cdf7b1ed968eceb019ac052e3adab03ef696d1f99436eb9247309a0aa38e2c7f77f8adb8a7de7c3fb312897eaac2f39b2c6cfd038c9ac96e99d65c273319fc8da07191847b2f2587d7e1a3abebadce19869711d25827d7cb14ea27404261f254163b9e1482ca1b4f))))))
(br 182
(pk 9 33 0x86d5ef0383dd2464f1786a778d9a3fafc4e174148b1d7bc4dc103835533f80e452a7f55254c7d67494d942955be1d31988aa5d362faf01553c725aa9a6c0d63ba6be54c1405fa8bd9845c5e7bf1c0c1f3a696adf96f6495f2377d3999e1f57a4f6aad2c74d71847e53a761860ce9b346e2b184cb0d4193b638fea632d9bd21b3e619f26a2987d880ca99a8c2cb4122c1b5fa93a47ba9c6e7d1f3193bc743491f80cc4a7de54cc83e6252ba638c66adc457e5ae8cafcf7e90ca90cd4c74ae9844f13ebc8ce9985cfb9c459a1ab186548331639aaa996a98f8ba279850c0e3b88b3dcc606f2c4bd222d4852d4fe19032fb73dc5e25f2ce56ef923278629bf786fa4a8211d9cac6a742faf6f9be531f98c189794c0f33c0d36c3687532bdf2076fba78e1ad9d7e2f6614c2f62a4a9e685506d9b3d83d5)
(br 66
(pk 0 0 0x0)
(br 190
(br 176
(pk 7 17 0x1d212d47396c7314771d30d2a4db714b58e37b302d2d4d81dbe230436ade6aa42a093303b1ca4076a83270aa79b6833a76f1913b52a258f75ce993d8e5230a08a40e32c7721b20cb7e982cccfc35418c9386598fcf646444362503e39cfbd9b79bed93ff2c27622be0a9ed09ec7238ee43157baebb5578fc4c0bcd)
(br 206
(pk 9 28 0xa47e3f8dd36cd74b1dd307fb45211c3fdf14bb5376f09f46d4e76ff88e33df3a29c8580d93f9f63fb88c0372f72df0c11c625438a79ffce62d1c6e0190d7d744f1f17c9f7387d472ebfe0bc4343eabe9783256f80d2e222709a6cb6baa56f6681bed4374c11dd27d71c6e296a05675f2db6584da2aebea6a166292436971ac2919d48613c057c440b2fb1c0d541f9b427aea8e3ab57d47e6b0d5845f6c8c92f8a462789888170d9a07704856063f19551aadf8f75cc7abd0c8c26579e6388d7d364b65856161f18abe2763b9f0592d9775c272363ad86bd3f709dcfe3c2da37d8ee2582410363e628ee4b4da14884c7b9f836e7656d639ec85a3ae09837ce7bba8c40c3f73b970aaf8be96188d2e86c773ee4295f05e6bd40588b3f01a8914dbde3c678be440b2ac16387e0bed3dc16038613df30163b921c770fc3608e1380c4f534732c1b194045643dc4e497f53b4dc429fc4c0d8ff35ab)
(pk 9 24 0x18a4d8dc0672131ead3c166b611accf3863b034ff82374d9ff2e42b283b970c6acc9e331976988dcd5375e65954646e2966e43f13090dafa8126e6d8189c3f13533ebf82886d4969b01838be629b175c84c6e754120f6d1c5539fed07863af3295014d50c0e098587f5794b3b1a9c86a5c6f0eafa6dbeed463a88bc33d41e527f628a8124413430503dc80dc2af8096a7fa28a0d9cef1e238cd6fcd5798a033933293a6ba447117355f32a678be63fa936117530110c82653f9171119d8debe1fd8ed45f5517cc6f161d029f52b311f80986d4a40f2a29070a7011387f724d075da45c2cc5428da62a255ed1714c125d4f149040666530a949d1aaa88c2c6a5266d7e38d58fd309fb626339b759da20e29b44fff89a079384d7207d12659493e0b1b4d537f517d3c091345f0b51d8b5e47626ed8e4ea1d9faae8ba19e26e4bac343b)))
(br 176
(pk 7 26 0xa57c5216114cae825c299e18be8a384cdaf9def12925135bfee067fceb62fa9b21c90c7dd7c33b893b748bf5e3abf0ef6dbc05a6ddaff5d1906b316f2962ed74d05d215131dc75bc61f911496d4ba3b93b44774b1cbeb3861ed1b5b69b3fb3276a9133ca69b63cb40bdc45b318c46125f71549596dc5f4a5ee4b3a7f65256d46629af3f)
(br 206
(br 36
(pk 8 32 0x17f5f0bd460f584aabe3781fbd03d29d40fdf2ff6f06b1e268f8db1f2a354f11bb5d37de79bf24730a25c30e8d4ad475635f948bcc877c4851475fbf93c1af12549135d3f71ee7f1c958d58bb4160d8177e15a9e1086d4eb1c5f3dda959ef362ea9ff10ababf29031a9c87d47019e5be0d3163d38d45615055f989b8f76a527e018e8bff45d2fc34290c885605371f83e80b5219521978530114847639a8bd3c0596cea060d73a862a9b35bc4347951df7ddde158c5aafd4efa528b)
(br 204
(pk 5 12 0x396b4e3235fa4b589be260b3188b9daa4ac63ef7)
(br 78
(pk 7 19 0x31d742dda39bf1f90a446422d437b1c7f289e4aad91d5d67f868069e3935639d0d978c39b1ca48fc5d4f5227950e692754763b9cc5364a862adf7d5f03dbe3ef707c969b1544b0da96fe9579d45fe98d43422164943df218ebeb7c06521f2a837fc09959b85e0b06bc895bee929018361f07d7d5ee5ab)
(pk 9 24 0xe91afb86aa454eb14ae854dc3b252878e3f3a7f9015f584346c84dd376ba496032e8eafe16373d8fef0b0be1ae78cbfd0a09622e8fce7b505825c2aa1cd632fba4721b17dab7d365ee970681a9e551542bc9d3125a864dce98be9756f037da2fa909cd98ff616be8ee3f8246e37b1e923c9345fff1891b94b1e6aff6ade263bac7d69e02fbcc72a554d8347c0b3a4fe551b974550b448be15a189a353f895d63cd1c06f50beb0bd426f7018077e45c2686a8929dff4fb9d55e7de72508ad8a76a2692314f4129f7d2e7b8cafe19017d5797c1b3a2ebb5b78750d7ee4255bfdc14626ab7be40a6e432f8d456e9131d4eabc0a2e8fc72be1b3a5f2720521899aa33e4ba15b557ba4f3f42254049a9d639c8acb874d6fccb02a1efbd4415bd2496df5f31047099056df5da28fd2fac6a7e0eaf947873635bf0360bcf1f38e0621b57688a5d00c146bee162de0a6255be9f71cbfef9c8dcc72a268442de26a3e63))))
(pk 8 22 0x5385875a8d4c85b46761683c6a45075ad787e6f00cd4be32970729fa46b7e1ded32c45667f81abe654b8be44d42255490dda67361a90d55c29b097f89a0d5fcbeaf6c92d57afc3ad53cb39890c8616cb2fa5ccd1a4f6fafd2d460374f6cb782875ac332b7c38cb875c84d0d5fdfe35e137c6b0dea2a9f888ed55278db0a3106d78d4dc3a3193d0ca82b6aafc70eb5518c3bef08b86b1c2c1d2b29578fe6c512aa279d17aed2bc3c091b614223f6c832e4357c3b)))))))
(br 178
(br 159
(pk 8 23 0x344551b9e6b0c9ba813afdce64295973ecee3664a846b3e836cd79a0c0ea3a35f1b8851a6a91b957ea5259bac4e2dfdb895aef3276f915ba5c7ee92830ffe8583f0b6ea84532781dc2e7a0e3b3dc4c2ded6ed626a276651d8f68c9496f322117d2de3788bd9aad5961b714953e889968a0982e060864ff2f89f042b2ee7ce6a445c967078c6ddba75154903bfca1326ecb9cbead9f23daddee7e3759ce4096240f68ac37fa18ad93b06c5bf94776aa0c551289a4a0d6741b781bfa6f65c5d9726483768596f0779c31ca1b14710126a5302b3cd589fa2456dd1bbb4167b0f10e6df4aad906c4bdbcb6049cc324b56221bc19ff9a25b65f636f365)
(br 165
(pk 7 22 0x1eebef31b8a9aa5c9e2dfeef6b39c995f4808dcd5fdace4b3a2f8ad470f095535f32be9ed1d8f896b392f1d9bc4b36d2a6e9c31f362ffd4a9759d7715327ded0c95fc659fcdda59e0219cdbf17d6c1cdbdf9d6e754c2f8fbd96c445fa75bc5f51dcf3a508e88a9d1b17a37929cb1ee77683e04ed0b1aa9ddbf44f6526c3a9e2625eac1)
(br 177
(pk 8 22 0x33ef20e6a968a6a220ac0bf7c1477799aa7aa3b847c2b3678cf788f44d4d5b9e84299fc2229edc7fb446a0cd56715a79ab11076ed3a65284d40e0ecd93b1825be4b0eb570c46a52d063595906ce2ffd351bc7562994947c738f1f60f6943cf9dacd628caee6a4eca4958f32b4d03c94d56e3f4363a8e9e50d780d8ff98d350c3e4b6c8e41f466a3ac57991e783e70b8fe81c445603c7676a848cfcd774e36eb447f1e53c7d39a0d3e8e1fb12114a49cd28fcf87fe615c33deb70ff7149b2e31d7b8c9cb9c5f1c9d36441323e15a37dcfa94b7f99a8560e9e23dd11ace1f351593dce79220c8fe68968422c79aa8456ca1adb96e7511c0ecd8641ed81)
(pk 9 30 0x37f7ace6282f30cbe58e3ca723af334d4049e43b74b9e7677b0a7aa79ff61d193fb740d8ca0b6dba8ed5ed57f6639a25836a99abe40e83668f6cecca670dc9e9b3dc64fe46ddfa26c264b7c99465aacd54e0a916e492382befa326ca8edd36cfe651f16741aef9a41a985816826f2186f040ef757904830c9ef621993525ea8a905ac872e4699c7bdd47637f1818d0af8c5c8e8ed1acee7328c9b2fa7297286182e8cf42be6bfd904de293f9c6395f153ab61b6bfeedd1150995011d355396c63f8c5ec97f2b8915116f9a6b541b53addb8bea75b454159cf93fbfb258f6baa426a8954c0ef30cdb9ee1888ef6db3d58009ab68b7480a23b453fbcc966aa986b370daa29b7194ec4f1c4a95d539fd8fe64dbe31eea2b4538b37203da54d449edaab77f6e33396f4113b62ed0b06ea4f30b6dbdf343d9b816a4e2c37cd6d92cf7ff656039c69b6d9c8e096abe5670370cd93df4e96fec29b74d89812d5ce25a5012965d69a12e6d94b72a4320b5418a949910e6cfe4de686fda367e80f234bba43975b3f))))
(br 182
(br 136
(pk 8 23 0x54ea60d87d4e0f5f824feb74359ede5be39b625df5d4e588ab3a1fbcafcd3a5a68cef8c524f54cc82caf3f0f396138c6525b07be995bb752e29b1d88613df8ef93165a3b8fee338da9597eaf0fd482c3f62cd413799621518a9e5dfc8addd24f89e0f8c257eecd3dcfd5e65b8c956f1facec76271f387eb60ff8fe9ef8f08b9deefa7963e9cc71447f63a0aa6851b9d4b7966acd8627b289e1e71fee4e1c4a9689f88878b6220fdd9b)
(br 106
(pk 7 18 0xde1bd4a6c30e387f6a15e3c71b51f9cb7efc2b1fdb822df949926c7907a76af04d1f49be2375492d88ace326539798e2b753e59fcdf2e2b0de9bf726cd71e4bd781caa676e91b8c596e93546a5a371599237ea492994229b1308b92f)
(pk 9 26 0x1acd8d558de68098d6bb34e915e3953e9b78fe69a9ae726a974633b26ea635b7b6d2f960f9a8983a72f30fd4cc8fc6b672a6c72726d8ec4160eb54d82d8e320f66afc24239b195363a9e1dbf05b1d481e4da31faa87d53364db10fed454e5d20b2f0ac7f18f361b74c7e622f05c314f8e08cdade1b2df7e74b8d2d405420f95b50acd5bf0cd341d14d36d4c87f4dd9c1f091c48497864db3fbfdf519dd7b8d8ecd03aa6f953a6d49b65fcc8ad889bbfa9cfc15b3b178580108e089f53a4a0fd6f89c3e4a73f2e1309dc924a8c522e2aca15269bc5518c04cb71cb68b9c8e0f2304774c6e3cab78163e82279f4bc74e50544a953864a61bdf80f959171c2fcd0c67bf1fa4315894dd315a9da996cd4d9891dccaa2904aea76e26c2382d36c659960f367f14c29f4c9b08e1206edc6f09b629282b39cedb7103a90fe451cd799653c64db8fe459e6ce8fccb0b66ba4638e5bdf81306e6c6f41748fc0ecd718536a0b2b1e525962284c1b7cabcd4759a7c9599d5)))
(br 66
(pk 0 0 0x0)
(br 190
(pk 9 25 0x3f75c288bb566984f8af715110c615f1bb54e3a6cf5b3e9f8a6be76aef0c1ffa8d63b8be3fb5fb3d2e86167b96f450af34f72790ddad5e5a95b3f18ce2c521288e551fd9f858a6de1fa588a19c7027cc0b0703b038ac65a9f6302cfecc36ea713c7c65214267e925b9b3b43e82f962a6cfb8ea7192df48652de181ca246d42a5bed03b5f7bcb7858ac4e32a97ca9f2ced658caa5f4097be6c97724d86c86c55e03bb69c9be913c7f45e78653f057ee162de5b1c6c9b86fd23a7eb52bce9f47c0785951d4b605e59965c6515131196c89c6e447e7ba0ad3d0b039da6e09512b78cb452e83184857f43e22b5538ba3f1576a90fc2b36a3bb4509db94fe615a586a96b632beb1dee3abb61cd9c633b464f4d8dc644e52435b38ebc2bdb961f96f34fa4641ed65b45538fe5be981)
(br 136
(pk 8 31 0x9b04a0fbd422afa0ec7ea4453eb19c610092f536f2a8130103a9c05fcb9b091527a5fde653909adcf2375bc56636e8ac7963e65abfe4b7d53b4aaf9391d0fba6dd038582b52e718d0ce46ea7bf16ea4162f6a81ddaa77cc1815ad9f6ffde7d618c176ef9c705e5b02efdf4c66504b2df2d4ed313557a073f81ff841fb3ca27952831e588bdd376b5422f8e0b1e4aad4f78538422e9b653cb6473fee2c6eb3844c27afafc613b42c54634303824baf063cb53b4653f42aa997f23b54979963937c71d7ab61a24cb07a0c0e41fbadc6409a7669d33a7eeb77bc6331204c2994654e05ad8c0905c129de409cd3f0a42c5eba73873f43fba371e75b5ef1d63bb6fc2d)
(pk 9 22 0x26bc3167d0ba6afafd6cc7793ace485fa76316c9b5f4b9d17ff457ee7d130bf7ea3b2d014d988f8657f6b8836a6ac7fb65bd965fb5178581bc14193b5c45e3f4dade65bb6cf155276848daa70fabdf5aba44f2b1aba457065b7bc049a96e6c093f7cbfb15a92c36b865a95f09ba61f436239bf2de769fba5962f7c85856bf0acdcd54f8e31292decbc716fe4c73768a4317ccb86c7f7cd83ea76dbe574a76b42404d416b5cc731dadf9b67e7d4d8757e133517be8fd36b8a92fe9dd3b7e792d3cb1c1217dbcd42bf5c53da058ac2bbfb70ad89060955009fec3b5fadcc82fdb5bc0f093e85b365631fba56f192db6fe75452cb76b1cb70dea4070dade1674cf20d9fc6db1d7cc95e22077eedf091b204813eebf448a1b705a3e1e7e8a4882c94ea3788f7cdf92edbf0fc544cdf721a67edf256583b9d455c2ca7b824a2595b6158377ec7a7dd)))))))
(pk 0 0 0x0)))))))))
(br 134
(br 120
(br 137
(pk 8 31 0xcb3ac068d66ba4aa8029702884a5873f63adcebb9440ebf70b1ec3b16ed515ec93b6da1ebe55fb1ee7afe0704718dc266d4e643bf5cd8eb6262bd9d43ce2a6cf7866d58717a3cba6e7e2b457fbb058d5498762c8b1c6f07a75b91cf080ea22edcb0e5d29fd617723c4d28b953a1427fadecc742c688025d81b94ee0d9b251331bb1d874d94a8e378e4e92d8f09a34eb4390a52d637a0b3510ee537ce5125b2cbb9dd8a73afecb226b11e3b6703bf600f9cd5673ac0ecb39a776f4aac3bac108242741103436da1ea00a2d6a39c456b836db3da8e51a774c6e21cb03ace526b334b92cfccb0197bfc22a75ae75885ef2abf5a8e8b437a26f9bb4030a438de8d259c988fd8f0581dfe0d52db6ff41cb8964be5dd8de65dbb54cb2f33404c4fd8e9cdced67b2715)
(br 117
(br 105
(pk 6 27 0x4b9fdf91e3b134f53ba158f51caaed34f2ccbc5016cea640142ef413b72ef0e6b013d1629e56135bfd67e5feb0b4838e85ebec66fed004f6535aa0b2f1f3779a689146099973a2d)
(pk 9 26 0x7262d61f9d79bfd8ac763c35a703893852a8857e945802a3b1e02cbece4990eff802c38b4826430a7fe3c377b46d470dc5a41d7e7f85e58aac7a7c3fd772e968080f4776bcd06c7afcaac76c9005acbb3fc0f9603d390052c3d200b65531b2377123f4987a4ecc23642cc71329dac218379afcbd62872a00dfce897cb62668e9adf62172d8a5151c7421fecde839ec3fdfd6754d9a8379afc43b1730dbbb97086cedc424d2d972e6e0de15cc4ed96c78f5aa688598ba631e30dd9fee61e98b3a04e3b63c96a9b2e9c3a1346cea6b6890efb084e7e64b92f347331f977e13442439f6bfc7668c352ec1f2cf6401c5668857e6c91e03191d45bce310a7e717a4d8f2ad008ee2afe8dbd222a8d40b8b57ea9b14bff3c4275a2a3b1e3947dc5a214013151e1de7874e7fe10a1c7fb5c78bd1572f9c7d9c4830d9fed609feb28a772ef0e352ecdd004a7f646a6151c5ea7701bc7df8bdda07200e5967213b74413fd65114f96db5005da2163c9f351179926211dff2515e68710e0ad5c3826cb7d842960869d876885a30217d9d662ef2ccdc78841e5dc0151dcf629453b8c247a2d1937a8b442757e666bc7128a75472ec83c5eb0e3dfeb4eec791a009adcc1))
(br 167
(pk 9 32 0x28e4b10b1e8c0a4782cbbed3174c46c580dc221c7c4662c0aa39c82c8926fd85443aed19764ea510d71d28f7f1009c9bb3461058fef65479773c558ebfd2e5d9758571e15bae51ce7b928afe850acbbf59b22604caa00854eb1e4e0a9ba009b2bfbfb6e2ff05f09e71682aff233fb131f0d73af4c1572d66213b7c98b27ceb51d8a51397fcbef8a3aa726e15bc6d629a8edf98a62df224b90a4516afe6c316425e4b7303e324b0d72e27ab1ea711723a6b098fc73cf3ad8adf3abfd0b04151ca1cab5d8fafe374db7ca249ba9e51aa6bfb9e52216286f472abe4eb3986b467e7cbd86e26bae100a1e4df2a99ed16884aa5479732e4b887292abbe7ca71ae8206d274ee479ad2ee6e78a8a2e4eb221507a4e6b23f84db7caa64bb71935d858452ea7155d63aa1c6455c283da6286f277e1ad455373d87628ddfe759c8a81e58f20e237afd8e2c62f4d5acea38e63647afe5fe0855547c6ad68504d48ef804ea6cc4962f6f851dcb7de51b446385a4cb465406bf73e778e86b8e26b19727311ca2a146ba38bc969b18b82099a26f3bf7cd920aaa1c27c7146c8f3a72bb9190ad6eb1e68dd5fefb)
(br 121
(pk 5 18 0xe7ff964b7eb62a31381c4b1d6b1b8ca2d3932f7c44c50a9b)
(br 97
(pk 8 32 0x6f4de913ec26f35fd9c610994d54d26824f9e5d3108441146eec2caa5139b55a9746a226e79feb2cfcf628f85febd07bed8f7d709888ba8f107eb906bd63cf539fbc62d067a20bec8f05b518b79edac55bb697eb3f5a8bd8470e1f6e13c8f6e6e46f1cf1e1844caa74f3cab2718b8f3ec5fdeae791e267e1577a3ddfe141f312fd9d5fe02eec51c2df6758e7675dd8a43bf5b9e54111f3ec54e7c29d5ac084ff1fbf3ed6b861b3ba66b1ce8e3f6163ee9c6b8e830dd487b6a388dc4c1e90e212777ed8ffd7045e8f655da8c21465ef3fa2d222141cd8b3a9c428020d8c971233c945837f663c0c83732ed8f225f9aa0d4e8c4290efda515531ec42e945ac5d535aea7316d591e228d916bece63db1ee4c7bac64dc55a15bd3ad471954c8d8a9b1382416b4ee2f79c1f4b)
(br 113
(pk 3 4 0x8c1b35a0094efb)
(br 172
(pk 9 32 0x7bdb6b1ef62f46802054eeb388c7dcf23ca27794b0e7ece608217b49b1eb88bf75cb39fc22dee43b8d94109a2d293123cd45ee79f809b572df37d54ea0db163575a8e74c27232161c1b292aaac1f0e5f6f27506c4e7103d793a8bceb1e79e34e98ffe603e8d1b795fd3b88329df55a00a8e479e6711f6aa10b2c5a516f39d6623eda9de57b8737dfbfec46df29df6c78d6ec72263555658bd4725fc8f623756b7f81f46c78dee913a009d63fbb5f28b4d62f352aca887688877513f1a23e74011deeb28b9e28ff8eae945a68b546b9d0047e2f273fcd6fcdff31069c3d8f576802f37234ffb51c47ce3f9b2539bc72aa4788ffca235e7bc896721c48e0c194e8021f659ab11e5be7b1e600bfde6d517fc9e61b1ab5868a1dc498f1e82643b7a75f4ca74632ffba3a347df26b179573)
(pk 8 29 0x51df5594b0e75909ec29a80485e51a72297f7968b4dff309dcc3db923ca5873f639211f9d435685827d9bd8d97161ca493723f1e7cc7b798847e8041500519d6a3868ef49da00a30dd44ebed20818fe3ec394a317a7da3636bfb5d751ce6802ed01a0c8f288de39f33acfd89d1a711e7141f3adce738e68a7db2c3203401936a4989d04eb65ace7ec8f06c65872179cd66c42b177dac208fa3ff))))))))
(br 114
(br 137
(br 135
(pk 9 36 0x2008be214fe09a904f9e401e749abbd96daa9bf5a32883d031fac7ae472ccd92038e1879325ac2e995ce7a9a9eb6d46c56e929a65139bf8e772512963a3cc3ddc523be9f545db915439ce66ed6ea9d6bba67b150b0968d0054e43b9d0603629ad8e6c838877eb54ce41b2880ce8bb06def62a3394f25f27aa6fd68044d6a9446f365b6b748f21c3d3592916f3cd8bb3aa393dba34b9ee10f4e58abbb1e47adc1645aab2890e31e49c5a748936d621c47cf0c7388ba46919dc2d546d773a4f0f50c1e6b6e82ce48728d7a42bf59ac8f0590f7f2e273b165daee4df2c5477857ccfa3b38b6ebde3f04de43b8f1bdd35ae9b293a6672e22362d6e72078d44d7751d3634aa65262dbafd672bfd7a232f4bbf093687289b8371faee55b6d28a3748dabfb141e3798b1793d1b74ccddabf3594ba8aebe071d5ce977a057e7a37eb3563a6d8a22a390e3b87669a28f0f4066b6f516ba5cf671bbce63cd6e455da9bcb)
(pk 9 33 0x33316da7b297eb6293d7e931c90d7662befec6d28956c54a6da0e277625e35dd13a3479401e706ac495ac8844e8c5d47e5392dcf0a1c94b0efeda29342aceae07739a956390acd5668af9c8feb771bb506db3da341ee6b9ed51740772173c758a0f55d6140159ed5144d49acc67da2b023da9a2f9af383d3f5ae3d92115468e2dd3ca008581ca3863004e5023ac38c69694d38d6cf1aa0097a29b5cb5cfe2bb95ef54ce7858675d28a59f257404c5ec94d468d47f358dea39ed012fbd9bb6a9c8a24d5ae0b200f3b6c0fbd17653b30f5cf0a07db4335673104754d0059a340edb1eb6dbb84a7e315f099ec6e30974e5289485296675defe59cd6fc852b82d53629290b7f109cace51932008d4cebf88030d9a35fec19f308b8a67b35d37164cff654730e7e4b09d872134e14802516e8fe160dd0b87b397f62200c9b9e1eab8ae9e8fe0cf409ec3f8f5b6b32f4639084c5bafec7e8027562a574a350a863538ace3ddae9318978d52d8f9606e211849776379b28d098c59d277b3e14a2e12149c5be4f9c855f22d5d8f56730ede8383dd523cc3e58be94879b))
(br 117
(br 103
(pk 9 27 0x1b9474b31f2d6763dbe622af6d1092777facf95acf981bb2ad029331a73f5908ced4bb2d11fc3faa681a731e72015f126ecbe8139348426b69b5600855b9e00d848509984837e3531d5349e5ace2120d8996fb6f97dec790b1968257932f92d02720d21724cb6c98dfc134a05c4f2b1d67cb25888458a5b4ed53957fc531c45be4b5112f34fd8c92fd6c5812e27574d2672c759c5e827bd09380616fe7ebcb08afe16429bdf92fffadf6087f582c96d769cb1dbda986b0b3ed533946b85b09f296cc3525dd94e850e216260eef7afd67f3c8057ed53f58ab1ebf3e5585acea7eb5c4fd7bd660679ad7692d903d134a10f3977cf5aeba36da71489cb32c75674f762af1c699fc13338c785512ef9d7e0995dcf2673ecf1fad7589038c9c283bb9d8e5108526e70772bdddfd611ec1369d8fcf394d3c783572467bb57ac7b9ceab3c692f9a6bf31300426a5177f2625e6bf6f445ef59e9340125842f9bf977612fe262af9c2dab8711b7dbf5897cf2f8d79ca210c09cefd64b8020b629d)
(br 135
(pk 8 24 0x1965d2147dc18d2b3dd8e243c9184799f6f5cf6a6769eacea39577674353ee49004e8587d926eceb30ee1ca7df0e9ce8fc7874c3ddafecb1c544de8eb1ed523c0ebfe29bd0e9987a47b7957f92e7475d6117a358b496df66b2ff59960a8edd82f7a2f57f9dc23c3bcf8f6fb2efc4b45acb4ee3899b58ab03d21f7b76bf038a3fad7f3ef1cfd66621e8e61ca9fae77584d6c798f419d7230e548db911fce753eccd7e1aec78e2224f4c7aed74ae799f3a200f6888e2bf45ac5df39ec27ebc724e5924767721)
(pk 9 29 0x3de95b68cc7a350f50e8527a5ab5c7533afe9315011c937b6a57332f1aa4c2c93bf0a8aec5c81e96ea9238a7707a9dda324f2593b358899a6b3c93b5bdced7ee4de8f4930a25f736422cd5bd3bbf582c711ca59e4d68513bb042954018138eec81d50a85c9394980d89a9120b1104e36fd6fecea5c5da1aebfcb538e48d913ca14d548973e392a5c4d33a86bbcd98162f4b1c6cc978f32ce4c435d7ecd42a9c9e7563ce2420882b8abf65b35fddab7836329dc42949dcd672c5625da59848b46a53ff61e842711bb6dbd3d8d42ddb2479501391841c48e4921c5bcb8c98562979cb542172a9c1653a59ef766760ac99894d6aa9c178712f348f24ec2deb1f6700e0f40d1b20089ace47a2d36d00604ae49e1c22165e11e5f4a4081806d662252b916a35a7184e60c620f7ec819761a6541e7551cd1620b2f130bce225b646b5d19e68429347c92eec27cef5f63582f9d8e11e21439b210898d2751858ec7a15cf24ef4447bd9c3cbb2511d5bd4a2b97a28b595663e29fae7731e516da33afc16bb09a008c2c7e71f67120095d1b83df0439bd62ab999f2583d8105b337a614ab742ace402fb1f6d61ac939e7d8e83739d)))
(br 112
(pk 9 31 0xcdc83d238024016da583d7b1af9f14978cebc6b308bbce07acd0058e3f1792ca7639a31ebc5e471a17a4d4e4789d5ee72523401d507bd203316e71b4d435d3ba2d3146c4796308deb08cb0ee4950045d4b1f8bdd24240125bf3a6a741b9cc4f2bf1fba46159dfd8bdba6b0b0ef330e287078cd2dc246d845373dc8955e3d2be4cd6793121477292cdf6c7629566c89c5f761f6e464068d2ad7ede85a528fdd2e7233a1a5cf2566a347ee94013bdba27628bcaa1473baa2d1959cc552833ec8f331190a3662a14e88f3462dff74cb10b9f9e236b144d951ccd0a3a4780e48750e1af2f1c8514ede8df87e78ea2d0de94f6578cb256bbd1bd672943875ac7d818879261f342d3ce543a4b3aa8e379ad279f0de3bd2738871a547332bafe1c40c47a8a50de54c5806576b0879e3582de4a39616b73f1ce739f5e7d9d062d0e7d9ad47388e9991f249361d1b98273821f733d16683d1a73ebb9f6804c474cd7ed6e94292abcc3a39b)
(br 97
(br 155
(pk 3 4 0xb4011f928fbf7)
(br 167
(pk 8 20 0x11ef702bb0fcd556e790e2bf983d6b3a851d0e3eb3c4e54bb0fc7d63d45a47ef7dc221475587e577a720ddd8c367023bd15bb0b0f70293bb823773618bdec28ae816eb9eb3d0af65fad47460de7aa8e4f40a1425220b937672fd6bb91bec3ed8a0fa1cdefeb63eed0b040faff7a3083605ed956528b442320f9ca0107c17762a5282857d9761ea8e0b538df020ff680f9f24aee18b5d155d9004fb1310f25ca058a154a333eab23c73e67504e148d8faf)
(pk 9 27 0x6d88bcd2d6a9767eb5ca6bb51a0dbde808bb309b6aeebc39bb364af6a9499d26805f6f7058fdec6adb368e91f02da86b76badb186ce0d42c7cba420ce8da4b97b888fdca6da2b81f7b7da3b1f88dd9ca036b2bc171692d748fb738dd5e2162b1c43f4dd8f7e621d74539fc2976642294bb059501c1044d506ec7e4aaf9b01bc2843d3056704fce6a43e3d1a28a52beec16f6db20991ab58666ca493ee1edd3268568b8add93b6a49fec45aa8d4d8c86fe63f1e2c171687f729b6e38f6395f64241150336da71f2b8f422e77b27db1cd5361f693bb0f58ebbb746973db6b160a3519b6e780210a05aa2e161e0a2d35991d8a72bb91ed51976e3cfb0fb22e783d511f17648f0d71a51b73cd68eefed8e8329185aa7d8c865a90b16d783ee6c8a0b9e94c78a484e7abb9c06e11923c94fb7503dcf28b9d0a4675295797a5dabd36525c4fb2b9288f1f438e73f9f6ed0b1677dfbdf87e2a8d8dc2ce2162c89771b1bbb46f1574bd8da30854d68d5e57a581)))
(br 92
(pk 9 23 0x4e7eb3aefabd6ea0a77429676381c5e95d3b9ad96bbe737d286ee76a1c41f5701b937dceb883d63fccdfaf208bc5bcb7efc90f98b5f9260cc45e42178c38fbb58f468de2f93388211f2a410b4ef92cb8a34545fba1a5968026a63d9704712e24b74aecab17fc9ee803e61642cd9bd3ec8052b7442943e575bd967dfb9244c7be7c0653abcaec47d977df138bca2bfb1e6f0947d4f471f6576a0d8d71c19875c3d1ba35c426e81c97231ffacd64b043ae6a485b156f0f4baa388457f904f747cfb15dc86f772ec2ca457c72ec7d94dde0865773bc696e8660ace6b2563cab6289ebc7d9bc925e5449cb3357e037c9d5bbbd1c8cf8e524bd24adfeebf80696c731179bec798baf09e6d7137499eae033658751d8ede84ebca22763dd33ec6f7b8423f260b59c5e83e60864c2b3)
(pk 8 28 0x1e95681267bd89a4797655a4637d5752d5383d29b9f7b2cd07a672166c7f07baac7187257255a01365617b27563c8f42a9cc727af12c105b14850d52aac409ad2d221ebf5ba633b347f17a37b1dbd4653d789a11721342c3cd39896fafdcf86ba1481926c8c84c233625b0bf59d58e6b1bd5e4f761ac5db1daf7a479a9393c95e65dbd993ee0abbb228203279cbcd8ee7d02c55dcd6fd77f))))))
(br 108
(br 180
(br 117
(pk 8 26 0x42dd99811e15169cc4cbe7d8cfad4703afdb60b65836b380c3ab50d51dddb6ce2ccc0d6105a2d312f215b6927f5cbd6e17aeda92d62732df6c2f0ee07028d12ffd6ff920b73eb0a9c842ee4c280662ba0bdf2482c32216682db5d82381f34dfc718fb8f742a514d5b6d9da26fa1ca765898cd961639f121b8b1c09ee667f3dd88c599c908577ce475d24b097acd19efa8e57a5590e27fad185551c8ce67f89b307904c5acb09cc0dc8218231ccdda2d51c5e9d)
(br 112
(pk 9 30 0x2a9c9a4e60f490d30a52d611778de7590e2a757f84443a3601b5a8ee33c72d34c46f2c3fee9a15983d366c9d5ba940300cd27588777961a74907949a300d785e33f0a4ae10d7920f215d6de9a6b08c218c2b340a66a4e4f2448710ed1af6e894d26c9d53e3938b3a8c2326262dba75a151b01548e5ad168af3e70a15aa0da367553abc8745aff8d1cabb39d949adc998d4ca14e88707b7a8da8e073ad964a0b5fa2d1847791e713e628c1d23d219acc8aeec76e9009e528a853a1a5d68d1aa90ea1c5d9378943b28a5d9468de22545510ee445cfa34bd0eb76499652214636435e8b9f66a35965525d4439997725d2dd3c833cbb26ca7ae1429d6354615754f85a4eadd4f4ef10b1682c87493bce11ae48469333acf56884614213ad1bce1794b59ba39f39aefc29216e2c7331291cd2352494a5d410b4ce5bd1fcbbc91c445ec0c927790e3a4f5ccd637ffc10734d836e7c1e69bb51cd35dd1add6888b35168d1339b236b0e991d69f0ebbc6b62e9f7)
(pk 9 27 0xdfbe7bb7519e4ef37c6287923e669bc1a9b33589d6c7dfe7cdf6f4f3612a8f7cd51cd4fad28ea43a8f0a5dc21d779bee1351c37c2836c73ccfe3deda339aa317855030fb74d34dacec779a8e66ef4c423b304c0f3147a245a214197f76cb17abc736223d1353354858870f617bfd20690e75bfcf2fd68d9ada2520e7ef6151cd6d1079e4eb460a51a57511a7b1c6f42a4abc5e541bdad7e7fa51990a879221d1ba5a23d879fad3e084221ceadd04715357fb6d6883617ce6697e5d2b84d4e5201909e6730e7cfdae804b0d7a5a4a7791b3438d2ff1ec3454276ad1721ece62ff753abd364f398d09c9e4289e4a012e28339214d4f683bb1cdf82a94d28d74bddba44bf2ce27c2c57ddba79279d5fe3dc7cf2de93ceaff1506a05fadeca452793bdfe4393dfad7f04a3aedac7b5d992ed7759d472ecc5aa2a2df7291b82c65987b813ad47295fc29769b3ac1a42dff391b21442805ed76a39482c2b04ea4f7f90f248d39f1f51c26bb0590ee9723514d0b41949f633ddf58dedd27a2d4da0146811e09d5474a393dd78f734a6ccdbabb9e519d)))
(br 210
(br 117
(pk 8 29 0x21df3e52dda5745a1f28dbf676b0992d241bbcf12cd4b5c9260599e11b93fb32fd5625ae223fec467107207964fbb5e63f5f95c0e3fdbc3979b359afd1680e020992ddabf45a46a69b28300d967b5f8e232d41f8859acdda7d58fe5c58b94d5bd674191c101472ccd665b51ca3550119fa3f28cd558c9e1aeff6646e0a0c92965377a3535c0896e345aed35658d6f6db4291b1092432630bfdfacd6db5f832033397dc89f3f956627b478e6921306c0e8b5057faa0752b96bf01ba776931cd7daa68b35bc7f6699ad351cd6328b4967783dfe47b9f418537458fb84237a82961313efae0ee80bf593c91dff24efbb133ec20a8320dcbcc064291b58cf5483b68d68225c02a3b579f1cc5a41bf409d)
(br 112
(pk 9 37 0x644d408da8ec44531b928ce42b3a0d9a62c7f2946cd66ae32bb6c52254b084c9d3b73c98b2b87525ac1d520a25e58dea38420751db637836052bb9b8c43bddda2d1aa2de972d523cd91fafc014b4b91c46f6d8364799d9edc6ed2ba2d6586ba366c9d4a5bd51d9a3f5fb550a0454ddade5fc9b8c9e991cec23f0e991bb6a21c84a3c28079a5f9bd28e55e5468d7ddc39b93abfc6f3ca8e2f47e8b57e4b5851b155dcd6759821e745acb00e49b2169478775447b54368d0159875ac4f79d286f7a67500910de926b2586f4aa429a05418deec1c50f7e016ff8974c2119296a74edcbb334b2ed5c4fe58ce2d13f1a5fa3dc610f7f4f48f3c835ecbf29333a6f51c48f4945a747b5fe6977aa45bd2e608cd053942b6dce4b57b55d2c4073a675476a9e4d91672275df9a6cd0ef4864fcc66c253a68b9d253e930e90b2c5fc9f51f45ce0f46b910f021dd53120e6b7518e60f1bc7506338fe6655043a5a36581dfe9b3ac7fbb689379a6b190ff1680ccbbf16f4be922dd511b1f7)
(pk 9 27 0x1f7b45a35ef8face8efd8b92948f70a779550ee739de61a759881ed0ef37ee43239d6a1c86b9ffc3bb65dc937ce51691bb4ae4a6aac60da6d5e4f3ac1b2615d675dabd377ed15ce7230b6d250a826fa0abe4c9e7f3dd0516ea829bbbf83ce6212a89dbad574c8f1a4ef2542a4a2d1bd7b191c7cfb19f5aee52d526441e46d3bc69278c285738fa4929d419c84cd66a46cb3157c090a4f950138290a4c7f6f5048f3aefd02d5152a9a93c521a924b4d98ba8aa1eda9eeec7d00949d07f747309c7e4988d52d5e1d67608920fdd9d31723ad25fac5e94a8e8113f614a0e8fa1c3aa44a8e9321ca39c7fc111ff31cca55ec28e4f73b7706e9442b3b7a629b75688933ad5399b233adef3463dceb133f279a237264f842029258b7adb03185facdb7347e51c7c8d96520fdfa1c27225fea8e4871159ca6ef7c1ceee4c1b7124784de673f25043a1dbb252fe69c92239ba9fda30c79a73ec8e5dc2b453c7b9d6e646750a6ec8cd68b464eb442637a49ca14ab3)))
(br 192
(br 117
(pk 8 25 0x7afbdfac1a4872a1a55547d1084b194ed14f9bd1ab3bf9ee2a6c67eb5fdbd03c924c28f2853a8c72759b2dd305947ed3a9710d7359b2de9a8a7921e23cd0e6759bee074b0448561357b991d4cc269339465eea3b341b10f3e108421f56210697e88d24f24b99cb5085023f8e2556665828d4e867b492f6bf0300e3f581dfe49ca29aaedb0591c1869087df1c7249663daa919b2de8d6962a907bdf7df075960b1fc1db51b6b517b2c6ba324e5585beb39c92ce9908bd0d44f1c6b059bd927342ba69d3215845eb1c5ecc4028081def6da4b65d3afc6b8e2159ce51c1)
(br 112
(pk 9 34 0x136308da7b66320f6f4168101a01179adcedc66c82d3374719a924e584fc92f401b5bc8f6d1714cd18ecae2aa7dfe2171843b506c16574b0683634ae95fb1d677d7399e5fe6b3a0f23406a453ef0e20dcb0bd4921cf5078067146ccec3274035d939f01efffeb0ba4eb085a26934524de2aca2806cb73154349c435c349d294b5e0192c0365b539f52664f4874a46c94aba24939912bfa5dee443a58fdaa5703b7b1d8f6676686c6cca5a236da8fc0e520f6b7f6751ce340f2a669bc338883e8e119221f2c1a3975897fe8512dc60f578e4e8ef38bdfd336536c7a7344875fc5ea15fe2a17a779c5fd6f1a5617d773a7cd60f399d68c74d2894e29b0d2bf9d1bd961c51b65bc8d78e46e34214642fd70466942a3695d465bc8ef38750d1c48e49ce0333294d9563785ebcb7acb09a7107f389cd191b2a4b4917a1c26d2a4876bf538842f59892cfa64380e6cb58d78e2bd6c8d6fe34a308d0e55b0e88068549659d5ef293656163bace71d359cc874917ffc10e958435cc594a514ea752c4b8d658bf63a34384fa37487888692a1de13584b10d9e6c1a52dd60ea5b2ffc4b7785e99f7)
(br 97
(pk 8 31 0x1c8cc3489cf5d301228a804e72d28d3583c3ac4ca5da7104dcd1b2bd7497a35410b26cf6804a4e680c90f66bd31ac1199fa0c9bed74884a41680528cc6e0b81137d252210f84722c71ce92e6bc82660b74a143ffe1a4a9d3408f63dbb5aa0546ba47ebd2084717ac7154022157a790e0fd1c8ddf97e1f46394b1cc6694d6f91ab8b06d6f357d94046a6e3524d2daa3fa3b4605eda0fcd8eaae402b3835ec4aa43492c4d060fe3a340b2582737d229323a6168d402374095c65d20d94ade834d8239091db6d1a51af783e8cea520b41bfefc01d736311354056766eff7)
(pk 8 31 0x3e03578bc424f2535748d47e0351c2334951affc3555813f5f3e758d5de1fc6e5751dcf81cde35e9f728f06852017b468061f923324efc137f9ccd9b26d474193b40bdcd68045e8236ba42f65a6da91035256f06c2d244554774a0c0e270fb91c817ef7e0ea8d82efc1dd36804266ca8e6679df39a3479cb3ca9cae661f9345eafe8047175398cc1652692fda84d8e1f11b25ef4d637c29ee9f4689610ef8783fba8de856da4f8d2732c668c1460590aa39694d83e488cccdb60a482c6972391bc0b4da3e70de93fe24d6f3dbf58645ec77484c96b7c0fbaa8aa402e45e85169778cd96732a87))))
(pk 8 32 0x1ede63fa9d6babc1b7fa4a6c4fc28920b5864c9f067d982e4df24f9eac0099b04cd72db189f318ab6a5c432f7f3344fe6fff81aecc6f850d6cc6f72a1cbfe70870b2a07c7321cde13dc144a2122347de047be6817fe1a0870faabe41b06b45ba163237e91bae646720d45aaf258ca6c6f1a3377c068d354da0a9a7b967e9376bceae71103609d2af1329da81b57dfa49ac4fa53de6c8c8707dde06e3ef70a4b333a2fef73a856fb45c2e94f03617a30349e88d9b6f347509a8ee74028d8348f17a0b3b17f93f64b3b173155e88e8c7cd7b2f76f54e623aef708f64cf442ccd217d93305b9f399c8ec092632178d933470a230cc2c0843cf9bf9a230b345c842c472963a11c856f504e6b38e22f357b8eff8cc74d6732ad8ee14f02c3))))
(br 174
(br 72
(pk 9 29 0x867c8bf248697fedba3d1fae189d0ee24bb34c846d99cbe55b2cae831370e2f9bc22575213e1c08ae2115deb2c4d2dafe5d93b75ee9433a7bb415c7aa3b1596974a444b886ed96f973b719a6260ff76d612c97190ecb34cd6def4c43ae1db75a2e41ec0b1d77661a26f53ca8e9debe1d2fff90a3a624ef2249cb5fc4d21cde88aa69243ee854449ec72bacf2adda831370e7f90e86e6098e22737e0cecd88339a8de52554185397fbdd2c726f70e97249ac74f8c6745ab7ff1d38d99768329a8b57ea3b127ffd4ab862d93906fee34732fafe835dd8f7f6438e998fea3ee8bb5f3c885169d59677b760859ed5289cc41e130d2d6a3b743fc6907ea35c391042944ac5064389cfde610f76b7412a13ec3b91a93b75e63f7b8a838beb7810b071c3a34aa6b3ab15774287add11279cc7c396474b5b6884d32ad02e354d6f61cc385b74a6bcd8a4766cafe577f6cd4198aa681491baece58ae68527a0aee8d5fd79fe2fe59cc4ec762b74ab1d2babc9e72bf5a151e1f884cc3eed4198a055ef3d5)
(br 78
(br 112
(pk 9 34 0x862ec90ebb84ae5771343d3881956c53acf37ed40dc6e91fb35cedfdb2d168941cf2ffde8f94a3683d6d4731614865401b351b68b9155502c6acb248182cea42931fc43aa9269da37045b00ffd90a4c17ce0d59a5398a8ca8e8b442bb83c5e9e4a7e722315cc063af9c73c18610d3888079673bca8f6e02dce55b157f6f4654782bf0874b429d65573b19819bd559e5cf765b1cca9d056092daa79ed0e68d822d598e89a95fe75add58c6d24ad896198e60e97e40a0dba5aa1281d9b76228dbfcc583c7596422a790f5cb9fa63925a09bc821520b965927b57f7f6bb257390ba71a2fea39ea8b48f923507089c4aa039fdaa26a7704324213734c23bd1fcea0f6a82caa346f3ac3fc17f978e7921ccb60ee7d0dc8e77aa38e634645ebf1174c21117b2808c8bd29b7617c6c6f1cd7e760c6a87a247724297a2d1ae580c26858ccfd39d5283d831bc372a7973a360401dcbfb2ad8ad576a0c6f5f8ec15d9965ea410e5e382253b317afe43948472c0f2cf22163372109346f4a17bac9679624349f7)
(pk 9 39 0xea47719558f2011346ff59ea6991e26aee21e14ab1bc9f05b3279cd8ac78e887e329639a627e7a2f7eb2a8ec8b7a6720be5e7724bf5ef56e0740afe3f2abcd0aeb0780eb42d7a7a95528a42e1c56ed96c5664fa5226219c956c15ffad963f3140a365b1d3988b305cb93dac730593dd421c8f1bcaade83c266b51ceb058eb9429cd2c49bb0e3871f30f7e2dc68ab03a0c21af63afc87398208adf395e2510f24f2c5359d41622cf7c722ed9a39fd68b47473960b667574d6e07973651a82bf5fcb6e7ff0eb4baeea7113c954d6c525b1cc59bfc334f17feb468bb4fdf0ee1d6e07f7248ab4aff1d40acf5fc8f2fd5ac2fae321e8ab3c95638e997050ebb1e9452070e754390714e621f9c72c4ffdf27c3125e6b254140b0e723a49a3d3c35ff411781ca687afec542c7f887cb45a0761d049ee443b0ea723ccec527d6e5daace6620b4b30e39e14ce1e82c8c3))
(br 172
(pk 0 0 0x0)
(br 84
(br 137
(pk 9 27 0x1a64918108ec9235f7eb7f89556c7338c619cfe1a423f93508e8bd911aac478ec798f33c46261633f99d07871a82133a313bfd2cfd64f05f0f0e22279731f2c0be4aba2d74c7e4b155f99827cff0c27c35f156a2b83f66dbbb7132e74c3fb7e599642c706721c2f33bb2a885189cf97f58431a352a10e5e1ccb2563b8c43cf262790c96e99744387251573835bbc399c6b9641c70cc5e831f88596e25168db263a2273973944b61c9cbb0cf875341b496c5ca6dd8bb93c541b1dce49a1c8f96e8a699ac3218397e084eec6d10e5516b1c2acc15831a23221fd288c460c6ad603d87576f71492216d99e59a32e252711feb1190ffe6f4358237ace1a014190da621138a92a3658bed6ab3fd2e2522e6350872d168fe6b2563bf5f3d39054987658eb9c422afd64b02158d5e9ce6fd66a83296dae317de44f9fcba43ff68a7fe1c9ec432c0c8ccb416adb6f4d91d45a5db301d04febe231127125963fafb1c4fce29d5dcec4922f9521a30d333d8e52256287034c86089d7c9426668b474c5561fdcc864666d14460455cb924671545a6cb1c77f5866e727ac28c4ffe3d)
(br 117
(br 136
(pk 5 18 0x2f5363b87a557d56e5771dd887214cf1d3cb452df875fb1cc5cec5)
(pk 9 34 0x1fe4985eae5bc7aa98cb1ccec385e62c72a9a929ad7c6336d0e043875749aa6ec62bdfc210864d4ec741cb14eae61f2e360f41eabe8b86e45b079c46c39888d533125908875b9ad3b9f4517c4b31573f8fac9926ae61f8d5306fc67f10fa293e1787adb4ce7c87f19373108ecce439be1cdbd173dfa29cc7f4e2f8c69ecc2119b5bf1bcadb58e8345a3f5bcdb6a935f93cd619e08ec63d17abb9d3b1ccc46e17f4dced152d538ce171bf5746d4d12d057e1097838c3a30bc0c55536abf1917fa6ed1fe5a3f63c5e88c5fbf156632ca8988749c19e4d17307b14496f64ca9be4c64cf3f92706c54770ec8f2ab17a43aafeb18f46fed97cec68933d534ee4ec547f1bb1e7eb75c387f6ad3d3c93e8da30788f165c65e1cb63475cc5a7763f1c1717693f536f519d1bd4623bf9b65e0db1e326da4283079cc745e91187438aa2c6941efd67312c9e32a7ce0aa4d8a5e9e39d25188f1461daa784326496ac1ec70fe8728ee7493b04de8b8a3ae2bccf0cfb3419f24d28aa1d1855a382233a0cf62997ce414fff0bcd553201494603c18fcd91d17e0b1dfed63f5e295346ff2aef924c51aaf9a49f2497d3cfd7a22e24ba3de84733c3abe94171dea3ff4bbb))
(pk 9 29 0x2ec444654cc52c655b354e4f27a4f43aea3b351a49ad1b1ac8d0e543a4e6235a5854ae75849a343a678fe3786bb153d3ac55a3874a02d4f138e23a9f09e9488eb27f4cc3c08af4927b2f0f059a34bb92916c6cae084bcbd0d75fcf223730bd4a0c1c51b2549212923cd951dbd1fca6a547746c71087f9551091ba981e9592e91b306a388f1ca6ee08572a6f2ec3c2349153484529548f0de9f6d9cdd618bde9cc9c490eabb28c8f11aaa36bf889d7042f60c8294bfef410a3731bc8316b6e3428e94a4643790c10789d8e8d45b7e1c4824a44e8d43a55ac83336db10e94a585347b02be0371d7768d45a42734f8b19e4260f63c69a78be7f1d39f5fef44726098bf5bfd5fce0f32e278f5fe75ba516bcc0eb71bd33c96e334d4ee66222832963955ce5377cdf5fa08aadc0ee71f)))
(br 92
(pk 8 34 0x24cab00a02f9419562f4658e5b201213a88ec20bdbd92549765b7a62caac76ca2d862325da8984b7f15137fc33a3ca42768cb6c43e7f7be09eeabc154632c7f5def43f950ac99732c858e1aabb12018112e7946628b58f51d8e9dc8f2a8dedd6762fe5792a395486377931657ffb34a71bd4739d8516aee5d8dc9a49052c23d6e91ee4584b0ddcb9787c10b9668fe1e9d47e43462a8b502b64928e035bdc87cd662463f250de1b1f7c928045b6fb1d472fffe2a050f5c98abc470237c6d981ed78e2b09cd768d96c0ebb91e6fe5acf51c94c58a938ae31db57f9895ba4b3a2df382a0dc341b1c9242c784c5e1f21b1374e8812a9488e8b4e6339394fb82ec302bdd6f1bd9b747ec7a7741b9c428b4a4a681cdd1f57df9965716e9db626afd5e7cb7787)
(pk 8 30 0x753fc7af72361dce2adf11e86e721ada5dee460516c7a2a6762bde0dec37919d0fdec7be562ec535b6946c67d14637bcc47ce179529c045d1e8ddc379b9e045b268f2629e2db7cf20f7194d157bee9be26d4d7f3fd1e52063a2aa2ec6746261aee325923c363c1ea38fc6313bfc8f0fafe26e1d565791e7407a8dcf6edf3371aa6272962e0b4a68fe1a28e18e8d3ef18de6bf91edd6242bc9df8746b4f2dddc6e8955e7455992fef79b9c8ce5beeb))))))
(br 180
(br 96
(br 117
(pk 9 32 0x10aec92632e39ad92ef38166cd51d06c75f8263f5facecddb4ee0a68c27b6b2ebfcb0cdcc360720c0ec782036e6e76681d04c484853a33067fe40e6b413d90084cf5413f82675ca8c3659a5b1a48741afd18cdd41b35a483c740e94cb19acdcc667f039de363df29c6b95e90aba513cb354e07493bffc6acd321d105ed9b859a4a33a789474f2e739d2e55df03819a2402b09aa4bcdfe8101b3724935f3e0fe4a210d71974caade84c33b84a2551959c35db7f2cc06779a98979967cb2c037c9a823cb95621668b56703b9c038100725533259d02920020eebb1fc13b7cb413cd04f1ca99b1826460733b59c430430835c976668243833c35d532eace3f9c80cf2e108503211fc55970d7352f00dde15eeccb29a8721575c20734c02098aecce56111fbc1db1d05169740ee76b119d73e54666f5d4a2e10d773c5ea8e0f32c4c21731945a178688d54d66f77c74ef7f97e2adf0d70183d47039ac5e778ca2d1db39253d06c720d8b9ff7)
(pk 9 37 0x3901aecae6cabc723e3b7e3f8e609de6a133129257ba1c7e92ff1aa79bd514f5a28553893af6ecb86f6ed8e309239d472ae1cf3fbabb85eaaf7c5e39f03af3acbb9cf43938e51a049bd1af0991a6d0226bea339b2d10d79aab45a2f49398a245d5ea5a9dd67aee5ddbd28b9e68938fdfe13d8473232a84f3492271fc7649969de872ec4fc2399aab9776685eaeef6d54f3acb38ae873472f765c24aefbe553adef733973da281659de51c7811b7a7794a1eecd621ec2ff63c73277259c6f6e21354cf7ba1f7b8bceb0d1fed14910ee65c72e6759be9e756eb1e9472439560d68929d5ba57820a24a4e3783b7ca8109e2d585ef54cae13c933b974ee1a30084c4e4a9e813fd1bda8e6c9d61f4106c28934f13a492a087cfadbd63dee759b9c1bc0197a15d28bc26b3b71185c48d8cd6328b4ef3715bce516a495f2cd17b1cf3e87976e877dd058f661f2795042d9d899dad774d6e0f5d954e4a5964621491ca51989b1ee997038bc46497fb9f109c9a9441b32f44a4cb66712d654d894e62332f3c97725ef65b1e065cbb4f32ce77466639ae924b993a0a34973a13f38e60603955b))
(br 106
(pk 0 0 0x0)
(br 84
(br 117
(pk 8 23 0x40275df316b34d664ee0d7508575b6add183c5f2337c0f9c43bbc6b5139f9e1a46b0363ca8871563d2edf45a9dc641ee767649316f8bcc58c9740677898cc2b2e53b14776398b73a2d59cd45e778270464d7fe3649dd1912ec8382df2895d2636c07253b8840e0f972ad8ede99d9bdff4f0a279f7b9e5f0c574d20ec0e2eab8bf6f5b8ab3277888d9e71753c27b597c0ce781b0924756649629dcaa2a9973dfe585195c269718d3a502f4f41c906a9d05fe332c36754d6f1989a04663fa4aa67d6b7adfe4c7f9afd040e834623c77386c185a92d4682e711b64317244c678e73efa053e0879cd6a3ad704ffca221cbe668dbd409d)
(br 123
(pk 6 26 0x97de87cc4f26b63c883d1a463f1fd3d12d789f25e665bd84ffe5790a8adcae0448cb883b2535b35760eb8f611bb7f9ae4d1b73def21c4ecd6e5354e11fab99f581caae7)
(br 139
(pk 4 9 0x231d408239165b321d1ae7)
(br 98
(pk 6 27 0xbb09a32b9ad5e8b5cfb85471bc139e8e8cb327ade5caa34a281039b233314d8e275abcea46d449d7e82e7)
(br 121
(pk 7 29 0xb6ab03fe880db686bb1e945b9e8cdd621f9e379bd0f1464833c0fe112b58b6c4f24ee7d3b95cea3a2b8e8693c09a7abba364a54ddc2e790e78b7d71bc7f1d666b74d4e833161781944c5365b117313ebcd9)
(br 92
(pk 6 24 0xd739e5bd74d1fc94032d23894609ad1ac720a92337a5bcb45a419b20abd995e4a2f39d0bd5c4e23db31)
(pk 9 36 0x2048d366a49522a8845562389e433364127b51449f92cc19aad2f0862e63f9d6af4f277a051b1a4d6dd673855c1a4500819e4955059a9d5ec71932dd65406a7b585b46e7c55c13c8e26b4d98a7706b879e116c8ccde0f09c4f0331e708a0128b7a553591a6e34e7750a874d2e8a048151d36b3a9c7f4968a35dc5e9617366830891aee9eaa675944ab59c924702289c4f24e10f3c270f09605d42174a01152ba06342a6f63817dbf2c32caa33161ae6ac740b35b81c6f52118d4bd2a9c4a6ee93ab9e8b52506b703ace0f0695d00a34a46f3cb1f7a00c8b5845b21548b1dbd1bc1b39f3abc378c8fe93ce34945475dc34a7819d638a35bd2b81c5ee963a776584244e79b18437b2c0ea46cb58428d2553837a76ca30a5ef6e28ee3fa0cd64a329b534f6c7bf79a2d1a869926c9d637b2d9c11064483213aabcae0475240b374d00b15f1051a6c423acaa778fcd4711093e951a13c93d9a67906b84229e262f916ca28dca20da7763d36926b1cf0d06d3ba6cf527cf638b1e3483c266b5ae512db9aee5210a3332edf54a45a554708b9dbd2716cbd409d)))))))
(br 112
(pk 8 27 0x9e3a42753ad4773dfe37acec71b1b3128a06553fc428d198184d92946675cf84d07aee0d3214d7e58eb2268ac3473362d1992aec1e8d2a4986e50c841d9d4cd28a6768b47146d3bac2831bc01c92ad1a37a53adfee7ca4bc4a1565823a5ab0b7a8d88b9ea7d11d6e58e8b4d5cfb351ab612987a466d973bdc731d3ac33e30956bf27c655e665b7381cd99b06990948c83b73c0c2510ea4cd2d216f4eb3345b5c8e6dc087440d6ccd75234cf2c1903e7c7221e34e8959b7e46ff80675910e5cfa4019d626b54879c521673b64670e08e42133d107a8ebb9d652222f3c835360b7bb9f74b1)
(pk 8 19 0x82df5843e7f8bca9bd3a4a39c79611d511cf488893bd0deb343950ccab9afc73be392491293a7575828ffa4ef93d2a15257305b1ee95fd783575b1ecc5e6286af812e8c81d8f2f0982ca45d4372bf365d262f74d87f440d579457e75257bbcdbf1a432189afc6f2aa6cab1d27da2e90587d1a2a1d23ce0fc51ffdf196deb9da70c436b0770693fa24963d5ea6d26ff1d20596ff49b34a2c287fe6be103e670cf0c1ab095067249a2efbad1db31fca39d7d40e5343635878426b121789b6e150d0eb92b77620adbde342daed5e741be94f)))))
(br 172
(pk 0 0 0x0)
(br 112
(pk 0 0 0x0)
(br 184
(pk 8 26 0xd124bfb1f92927465c92f2b09cca35eafe6c8f305011c5987ccbf724e1cdfe71e49c68974e61f66bfa0abd3bce5bffd584efead6c72691a2131d01c91b626032ad170cef56c39e439faff57186928b8ec268bbdcf8baf6e786872783afb9adf566d177bd3d73d043a55ce516f9cbac4b57b157f1a48dbea99d6779cc4663d05bef96d94b1cd6676de918d7616589c610e954f59b9739962c28d04f6d1763b303aa665aeb7c650668899be06153a77b9e187e7b13df826c79e5cfcf0d)
(br 84
(br 186
(br 117
(pk 8 32 0x84d461ed746b7a0d677c8355704dfe333e972c960f2492efe8b5ff67185c63388da9ed8a0f45b2f8712a781c92e6839308d96668b64c26f92a8847b830a998855c8b6d7399785d92b81c5e9cd25a24f84caa33a36c89e8f13dcf07bfc968303198965cd4c88c46ce04e99fea9b3c715331e2ae7e1d18891ec539b7a7459c03c9833e2f4bd9a8046acc55a580e10979a9a63fa04977fc38cce8d992e7b4519cc0632871a6332ce968eeb78e27b5d8c6c7c39cc478a8b44a444a646bf28312ced388cbb4f6b07b49c392aecd372cc5a2d179b25faec636a2aa044c6713cc8e9ccd60362a9a49df0d966336a3ab38d54d06d8a77a2d018c9a2465e47888686443b5e70cc4767a710861338fe031937f9cd62f27b1)
(pk 8 25 0x6f5ebf8cb2737b8757bfcea4f12a8eb3b1d4e399d68c9e04ebc970e2227c91cf84d6272a81668d08475a3139a227d3baa95c54eaaf5c29455bf8579e5fc96c39d35902de80c8f3acd91d5fffc228173043264b311c536974f072cda8e4502a7359368c971ac75b1bd135570e15875c818b4d912ceebfabcd6925341ebbb1c6f1d399a72e871962f27a3192bb84d6bf81d1698abd365342f5b0d385763e1ab323bf12f382014f08ba7c2647b9abdbd3ac9d80e4d1b042452e4e7b192932e9d1a077394ddf))
(br 101
(pk 4 12 0x8c74136a2a778deaf58f254d89c3edf)
(br 100
(pk 4 11 0x478773cef579cdbe2da795d020d1d)
(br 123
(pk 6 20 0x15e18f32ebf638dedeb9e34b3b09ca4022741a6c6f06ae80c43d14f13c4d5e926ef13cc9497e3e55)
(br 139
(pk 1 0 0x187)
(br 177
(pk 5 19 0x7b23751c0e21658bbbd19e3b0d763c33dfd021daf58f876298f378bd578341e8d3593cef)
(pk 9 33 0x104ab15de8bd8ed5f6b80cd52d157ef1fd022d9353bac25e50bfada316ca92c94d73d18e0273be1d1a0487255b7495f44c3e28d1356b67cb3d73ee31d2b82ddae33e1cc5a35615d3b22b9968de5b48bbfe1b21c6a72ea212d256d531d1781caef561d57bbc4f47f270d77b24cd69e7d77331cda5cf4f596e99ada90e971daba2fecf441361e9c624cca26ad7f1c4939e89eb2da3870cf201da42565d39ca0b4f17cf8ed186acdcc1acb49eb0e0cf8ed195ccb3f1cdcf2f4a273da25143ae958aceca77ab1eaec217af22adde099445e5c3a9ffcc731d9a7846d40ed5c55612f208bcf2c73224b7aa3aa6078ec7e9dc9ec38bc35c5dff3bdb219c556606233b41b66cb8b8fc81c4255aa6b3b14a25ae0632962310ef2de83cef289d860ec966a3aeb7ba56163caa7aa1d754d3b84146260746a5cae811d0ea549579de0fc393c755139d7a688db399a89afe793d59795612e8ce7a68b6475ff0d530ef3ca55e9de030d0bc32d9925a95d181dfe320300c265f0c2d867a7a6d5e314934e137fc34db9876455284b86af2d9d1b22a2f0184c0cf4f03dbc0dd98ce0303c3a981ab08e9611d465b0192c11cc748cb75e8878127aa2155269)))))))
(br 110
(pk 5 15 0xd3ee73579c9d75a0b9dbeff153cb84f6d143)
(br 117
(pk 9 31 0x14446f450110acec382b1d9e4422f5992d568c2bef0b8a32a8e947fab1e45bc8e3b1c4e639ff56ab1d959ef78ff04d1921fbebef8736f491d063a331dadedf258ec945ce944132ca2077ca091de1cc59e475df464b55a4917204d2e7c41c3b7c959ab0a4a015bb91cef56241c556e7ffc1ce8935befaef7a48fd794ef3dd3833b515584dea04eaef2d7ed399ff7e7b639e4ae0d93634617a543638239df098694a6fbbc363811e5cd87fae416ff38fd8c42cc0675194cf1783c925502875c2b8773497e6cb58d938ac20fca81d7e83179aca3ee3382c71189826ab248ff7c0772a132adbd28ac26c80d2833ae944977ddada32339329a07899276101ff56e73de8a1c3382109ac903bdc75ce4b34442b09e471038bd62e0cfd143b9c13733ebed27ba4fbcd15e52779e967171f7739d9277559ec34b647bc917dbc363ff73c31e9d2e25b3cb41924bdda09eaafcf7bd176a61a4ea332c8f7c0377b9f06d80d0ee1923b2403fd5e8b9ea3954d682b08bcbfe83316de974f7bd8e8ab90d)
(pk 9 32 0x460308528b3ff613b0b17439248d9ae168b153d2aa4ebc1b46426870d1e55e7f54d981a07eb68c673d5c3a223fae09a8fcf37c26a39b86687931bc1e4a0c5b874547335b926895145edd2353db8526439d16ffcff498ce37a055e0f153d92cf49ce6688e77f316b0b574daac76f4ae32a729578eb9dcf3589d4732d18b6ba2ff6113bd8fd8c0ffc55be1a5108d6c742b895ab2e5c92822a1abf2fe0dff1ab2d75995e4b2573e16ec3fe5c5f5c077d14028306ca6945c6ff51c0e53240d2a3a8d032ce71a013d5b2c537bd8bb45caf4c9453b96baeb31d13bda1c438fb917e75d641057fab688834e2f42b960b56788d364d0a91b16236610978e2e7e3b468e8c5cb97f92b6517f88e4c3bee1f16f8ec3e92b3d7e4e73b97085140b5538e6d709e4cfeaec26acffe1491cdfc3392ef16f9d0e2c287135a2da5678a96d26f787))))))))))))
(br 114
(br 172
(br 187
(pk 9 26 0x3fb229698c92f9774e756638a341e2ad45406bbbde3f21f98bbaa534fb1c97d99f21b74b1e2746978be63d98fd6c7367291843aa3b84be133ec1e22c78c262db6925459ae9313a96d2c2f41bb54e2da58fcb88e478021303b2c5d9ad5f8b67b66ba4a50059672db0983d5a445f3a1162f3249f2cc757ef316cbc0f0c863f46bcc1e752d9897cd33ecaa30cce50051a8e2561e4add1a0f09bcc0e8ebba4f22a30f38cc757e6308fcd4514a467514e8ca95bfac7c5f39f24ea7dbf5a2d51ca7354623bf88cfc7bf9c714ee331f51277232273d5a721f7691a773ec44a9765fdcf11ad539a8a91e8021e419cfd31d45a61fb4448cce1c13f58cc8d818fde662ba0f14d1fbab76aedb688c8f7ebbf875a28f87ea4f3a73f5c011a88f92348fcadf3689a67eb59ca4753a802131a4673165d87b6d46bb9537eb1e87eed79270f22677924ea8e349cbec1f236756060d8d64bde3d9d4012953c69248f46971419a6795857746d67769c896fe272309f9e667daffd)
(pk 9 27 0xa37e070f5068d80e190c4d968b4802665e4b1bc8d8f89c8b42792e7afe0f4eee9098b3daeb493e7f45f524373ad9ce8f15aa227145f644518d3f5c0135ad5dc77bec67c23f20b64a4b63ec891e390275b252c87871bc4e345aa324a0a500e6b389b27d8710f251bdcf23cb66266275f0c51f98d79fe482413f0f48dd2275396decad3ec4efd669a346f1afe98b3a96d0c94f6317874ee388f34307ab5ec92dd2cb6adb46ab218b74e4b6deda01956c78dee145a4ac394e8d004a53b9d4bead1387ca83cb9f0c1bf9151cf92be5209ad8a5988a770d64e35affd39e94099e5ca58e7bebc8a88b0ec45d331758bd86bfa3e3deda41558772ce2fa320b93a6ba031f231ba636f6bf119d76c6251bfab73a6c3c5a0bb05cf92a00a34f6db52b3a489c06b72a416da2df37695a45b060c2ecfde6cc7246802bb6dae349bf6d88fa406e4e581b5bbdef66d8893cd76e35bb6ce7a32a044c018b4b3f68f8c7fd0f1c80cdb64a59d))
(br 180
(br 127
(pk 8 23 0x5f6b1fb691bbf5b9e28c6a53a9884c3e92c78c6ec5f5d1b998f2277eb53477fbca6233f5bcf9851b785384ef338ccba6df983e7eaf36dc5a0c6664a4803169d352bd16addfad67876ed536d8a31a851966aeef63c9ec7b3bd20f8cdecef214e8a6dd9b67e7d96e7bf784da70e63495a646aede43a468d1b4679225a675d99ba78469826f16a201900a55f0ea15fae00826f3cc506a7401469197f54b75dc677bcbb81ded2485b3c85da473d1a35a6497927210a75f19c0c8d51199239458f6b1f65113217692796ef61c81feb0f2be4afd6db58f3d93bcc373d9d14ebfd21d17f362d1ec95b69de277094d7eb35a15e63f8e42b9e42b327a9cb71f216bd3ec26bb57)
(br 137
(pk 6 20 0x1bc66d381ffac569c22f629b12364abb233db45e0989eddb68c62063325727908c9c4eed7140e136d8fdac6b6c8c4cd5c8b4f796c71c9d)
(pk 9 24 0x177223c5a9ded8e59d7e6633368e5b72ecabcb45a0f5781ae5553018fedb4ef821faf697b255bb901fbb7b334b78499ec5d50a9cf04d67d6756af482ab4d7251ed1888770921bd53bd447b41395dd39ef8027eb73ca23ec3b8a8d2c8e74728cd4fe63954e1dc9e2a7eb709d57e32c759d1a2a3947ce5ecd45e670ba46754e1d709ad8afd6c7250ea36a8def61de717576e93aa773bd8d2577f63725295fd7a009d4545e626b3b925cf1a51b184a576bb8742115e7bcd169f66a01c982bf6d90a8cb782f6b5bde68da9d4766918de77b966231ca2d749d676496c8d694e7511c923c01315f16e422315cc8c24a7b1363c80267049316826db830bc8dad672141366802e4678e46c1e322a8b4db4a83799d3cc8cead064ad9116af9ef2c8023f99b136cd4779a8ae4d1511aac7f76157eb45a6709a6a8b4d3335f3dd38c516bcceac0ebf6d885058f9a2497a00a9cf6256617edb2d8e3a070c5bd96620f3eb5b9762ac757766b3428faaceac068d4017494afcfad6e0f45ab3d96622a9488de5f17abcea6b27)))
(br 188
(br 52
(pk 9 23 0x46351d7bd531946bd88ca8d47c67ce7563151d692c66116b793565b10fd986b91edb01b6d401144e9f67564b7bdd55e331ece98a4494ea1a519ac10ea961f1931659f6791116c3db61d2146ab42139e8cfb2aaf5c4056b6ec7e678a16f1744697395ad33c91e56dfc6a5b5119bedea08c89d5a00d6abcea51f339e2335fb21ae664b11d788e363581928664704073d6d91e348e228e8c9ce9bfa34fb07af9191d15fda9d5a0aeb8850041b7bcfb39f5a29b4711951d32c2f53bc1313ec068024abe150f1d4be29bef06c0e323573d5303cee33822a0345ad61aa535e38805ade463e70c3bdac1ebfb1ead13ba68bfcf7eb39ebfc68573f401235e442c70d98f3a76a8a2d08f9ec59ef63f9976511d54d7f46864fdec2fc691a008d2792b619f6fd61a4f376511880dcfa2d4b4fde6c7dd70a52b1e0f4312f4a2d316802f3478ebb69afd)
(br 108
(pk 7 20 0x1fafc1861f1084c4e1fa3c6e247f94cb0b4d45f2b7623037f7a4bb8d0633beefde66b3123e88bbe3db4396d747944cbf640df3e29b35c51f789df26a3398c47b4c7bd476d236cf0c272224669f488f2f952ef45ec03eecfda2e900c95a2e934cef23c74e57d1a69)
(br 222
(pk 0 0 0x0)
(br 36
(pk 6 20 0x2491ee57b639de9ae796280323d4726c32b4e9c80fc54b4b646546911359f49d61314ea56dd723ff587b7dad33688d279393588a18f7b6ac2c48e56da67)
(br 76
(pk 7 19 0x5fcde71c4cc861e4a73d5e9d21e3cbb5120910a97d88bfd2274681b5d74b1447c25a32be1b4963d0c721e17c37d23af3350e9f81bdb7e8bb8639252ece81b5174fd4b4d5b0e6a66d1fd66d262c33361d7f3be009f51ae701ff57cf23a6a4b155b)
(pk 9 27 0x11a3f3db1e3bcc516c0117f2c5f86571d3cb9ec57eb0ab2cb6570abe52fbec01798c619cfdb16f8cf217a5b7b17d00734b7b8c613fad1f596802e56d89c0efd634a3b402d12d86795ac53c87f5af69696c7426fa8025bd7d8710b946107f5a7bcd0fcbf1db445fcbf2d18596796dbab1a6bd080b52b50057d8f7eb79909925aa201832cb72bf58fc2b0cbffd0c886eb87f1d96cbfe68757eb4cd5116cd4432d2b70e5b81f04befb004e7e8bc5861430c2803f4f733c96afec573c219d725bf457fd67d513df49873cb6d256763b35e630a08c80d965fdcb9d1da19ed9854c716ca208ff232cd74bda5a28f189cefdb4128997c3f5afd6c5138d2f8b1f944c71095dcf7eb393c8ea49afd1963f312f95bf43ae7feb139a9298c0da8b45b4b15ecd161d980d9cfd5b105a90485ced671c6959883820dbb4c21f9d3bdf4836b86b24c7c38d24a0e59f2e18691b30cd584daa515b9c96c4ee716e008d4f6cc51109abfa1a93afa3bb))))))
(br 174
(pk 0 0 0x0)
(br 108
(pk 9 33 0x6ac923333584c3a2f5741dab49dea397cead140332928b4853f5346abddae3a9ae5a8ec8d75646a895e89fd0beeacbd967d5ff48ab7eb3bdf2e7069fabec7038fd5d3f9d58eba4778fa511a75d285799a98912fcaf4ea4b542f0183d25d2be19f451d9d59defd6e42f87dec44a892079935a1574853a17a061331658bc32517570c394d2792bdb0bf59f49d8eed3d91b6b9d58bb2df78e9fbc206b896eb884bf8d91e2fc6b1c3f3a13fa09f380dafb912599284c8867b62f32d7cc6199632626633bd8264b179897c3c7ddb1d06c4b0f03dde666b69b4e75f3710cef3b6de497c821e076f6c8e2bb51f4d69224b5bc8e2271894a09b911db078ea0f2163e885f6d9ac76195026e524ef1b9a9457e272486366b1decd631dd57c4e3ab5fa2f9ef3bce1d2b5f763edd8350b6ec4e5171aa7a2d0762d07bdb6c6a54ce3f1d2c765948deed7c58dabf108cee34b6ec7f6b96b9ff6d)
(br 208
(pk 7 20 0x2d9251a2a410f92ccdf58d9d2bce23e5bba9926ebafe8b5b485a338e8cbb5dec3b2d3e4ccf75e7ca9a1d9f78f55d3e50a2adc1df95f2d177d4765d71d4c5177c280cf47d9e067abd3189faa6daae1ef69369af07be2d16add7f2ebc9fad0b77)
(br 212
(pk 9 25 0xc396bed2139b69ed16abd36dbf07761d45cf56571ef8c6b6bdae8beb4c3e88677b6987e36ace317be4aed14d701af86b558eb0e697ca578278e61c84696d96cda4bc9629fa1a4f6cc5bbdb1c7c8daddf4fa3e4e06cf62a349d2bdd8f60dcd21aef65f557ddba45ed6d4cf28b8a6eda575bfbc1eaf038d5afa486bb6c6ada8d59d153f5eecb14bae1deede66ecbd4aedb4a27b5b9757f0b43aaf9566d37617eecd2db5bb2bbbbcfa7b129ed0c758f559477a90e4a14fa4a3786fbb5f0be2f9d83ce4280f82c786e96d95077867a1dd92a5abfacf6da85722fa59fac53505873bc5575d56c5255fc7c827eb429d356bfd7a3cd0a743acc881ee77eb628eba5b68bd06ffa851d73a1aad8f067aeb896366a428992d6c8b55e9ec748557a2a7baf22d5b5ff764779565f1c442e9a494f1df5ea2257eb2a6af4f289539e97c4f7795f8434895ed0caee7628e9c8aa3b4b56795fb49de3d86d2a9e108eb7657e9695d74e18b5e7aa8f)
(pk 8 26 0x7956c49627bdb56717a5a2a07391ba314d4b41f920c5a5df6abc46f147c877e36ded1b8e6fca27d61ba6db212087f1c3235b1e6c87f1c4e3f6dfd3a7e618b6d512f94c6e987d5e34beafca5742128ab5f5150c7ef6d948633f34cbbe345af32eff63ddb8f950df4648516b6d7ec55bb8cbb7b6da638850c6efec630379976a62089c8d8754c450c7e6e6dff6e987c07dfb2dfd8fd87624afc72932f6d20952595fda30ee58b406b7799d))))))))
(br 108
(br 180
(br 117
(pk 7 19 0x313246971b8a7626495d8e3a3bc845d6a8b44605cb11b980a0eae9a60867cfee200a1dce577945b6e13c93ea73d95b5abf4462980b6169883e68b48b4ca9db6334610fbe69ce6d8bc4c1e25a5ed63bc9f336241349b8be9d04d04807e9acbad304d181b33b19237b85)
(br 127
(pk 9 32 0x2887b4fd15d8f6db399d594d3c938f6744f8ec4fb71a6f8b1c4fab3c8d36b1389f3eb0ec5fc709f453d2af3e5dd3819c9cf69e3cb1214cde6b07751c5eb1c752d2aee25b8eb21194939929ec070a2783fcef37fa7a69929550aa7e9215fe779d4ff299239b24f215e4fee9c1d0ec371e5cf9d5ba485bd2ac26378ab749d1ed19fe19e2982f7127129df3d199feba5b8a32419e4e46e112c282da67bdfe55c797ff39b6d06323fa9d8e3ab719cd6e729a551265d3d34de5774b44fe927bf2b84a2eaf4eacb76e2bbbe58ec9f1a6be75ea8754f4f66acf2378c8071bcf527fc0a06e78d1ec7b8b4756e535ef1a6671170776e26b27bfac3da88ea741c52ea2de8effa36466b2e28d2727a272691a3a9f2353d6e3c2bb9d61f9891bbbc73708eaee77bd433b508dabdf1d9cff983ff982d766b469ea0a46affb89528a0dffe85031e5ff2efd6270f8e815c80af74cf3fdee7560529a3f2e94d6e2c67caf23df718edfac9ebb57)
(br 112
(pk 8 23 0x38a8d3819adcf8ebd13c911bc755e390f3a99bfee91e634ff2f19a7c3ad922d2a14cae7363ba53d27cef113a4ea342a4263a88dd97ee251d365fe378a894a2cf9c0f03d89ac75962a4a338546234895e6b258514ceaff2b8e919b2a7920ec28a22dc6d034f95c8b4e874cdcc8df30371b14529cfd3f390bc20879dd62946236f2d6018ea36375f8850093e6a6c9a46c91b3a03539238f73d6893e17b1a5179910eadcffc1)
(pk 9 34 0x77dd87c38a8915ddc275a145534bf59495cf74f1bcf266ffbcc6277a7fe384c1a6c2852481733ffcff792790a34ba875850512393f44ff40262cd7eb490d7279d4f24f2e2bce6d545b2e5e1eef6a268bc9eabb9de0db850aa384ceb08f99241b70a795d8efd6378f9ee4bbab2d008361465eec9e1302dea27f0a487c6f79a3177248de68517b84eac757bfd3eccff0895ee6ff66118507f252e4e11e1079d7cf847a43dbfcea37b363abc8efcd63c9cf9c759ce6b0a5770a9c1e6b827bc68a285028d2f73bc0f916659c2c1f3f3cc4477bcb9847a4854a7513b1b4164b24331f3db58cd053c59c7d188b6154e7ba53bc693a91e58668d265dfe1ffcf8dd750af719749199692f6bf2573bcd06bce8220f231bcaee6d127b85fe8514ca8667b79ba4730ebdc135222ad17fb9))))
(br 210
(br 184
(br 214
(pk 5 11 0x3766ad086fc3feaa2d74a0cead767ca7b2ff194d)
(br 187
(pk 8 23 0xaf4a243b8c3390e31228b5238679e8a8cc86063f1d7b1edf2a796ee67c43bc9b68a3eee33eac7444eb3cd690a43822acb492357beb92495d168fd2d5bcb885338e8d2f31fa5a2a4b53cd17793ac0313aec7f2e7645aecd2c3d97a3d99c6e53516adceac7ef78dadb43779b45d1b2ddc6181dee3db345a8ec22433dae21fe5087d1808a916c289ea6bde02d51b725a339a419d4416cf443bc916a5cd71e449ee6dabf339b94d14745cbf26b2c34c6d6e2abb7797e8b4cc672d25bcf9d2bb3365fb8cf45d1a78b0ed84f619eb48b51ba2795f03b95b1a00d28cc7c96fa462ab717339276dae34b4399ed4475facd6ddc4267e5aadb093d7194d7eb21c924387c26fd7a2796e2168864cf9442630a2d5ba0cead9aad145e44ba5de2de6bdd858f7bfd5)
(pk 9 24 0xf708989d637b9ce46d579180d995e163087fe623bf2b7e976337991923d8afcb45adb4647e4acc972e412a335fa0d014907a092dd431f745b0c5d8f325983d6e8246fa55431fb5516847cc3730ba4ae0fdf83fbf4365b8cd61345aaf258793f664cfbb7cfb92e2257fb2ec62a4f91f92d9b54eadd28b466f7cb3dafc8b5f2bf320d3eeaebf613db9f4924d6afc36c69de252f9bc792a7cc29252c6dabf521f0f07d0162eb5dd37cdba0c7be91f5bdd0fcc9ae7e1df7e3f1f5bdc7ecc54f957f9ba65a333e47f54330b4bc91fb97c96037487f6e65d79f2af8274c28961e2fdfa197e663ff33ca02f2d0cbee98ce833ab1bdb6c5a1105a3686bb09a5ca55e1b72c9612c8c5a79c692eea0f8fc1e6b2a8cb2cf2af2525aefdc13859520d04f7af10e8c550d7cf345a4be9fec07ded7633ccf3dd0e8b46f6da0b4eb4283daa9e85ffaed534ab9d)))
(br 172
(br 78
(pk 5 12 0x71d8eb767917ce976a4b7ff03e7a1f28923b45c8f)
(br 104
(pk 7 21 0x2add4a28ce6ad3dce24787c7b3a8b4f506633e948f22d3a6b7dff0e80e4b9c73249d74988eca342621f455a44316ccd54b659ac8b6bcd7e457d699891ce9ccf51357723df4fba2fd6468ec69552fdcee9231bdf2134957f987d20ce9ffb9240c30df87634113a420ff484c331d10bfc7f2df235d792dcef210ef2544b11cbbeb9)
(br 205
(pk 7 25 0xfc54becb31637ab4aeefd6478ce96b6d2dcd33c98ff82d1a6a23534f189471cbd799bde2a6246e73943412fcf42a9774c1d97d5a0ddd8e95b4ead0618c0c674b4d3036a4ffe2487e39d71d5e69764cfb45a2ee9)
(pk 9 35 0x2fc0b6ecf75ddb80c6b1cfbfbf71e5acd2e70fd1aee5dbd5048b734791d223cc68bbcf5ec2279922a2c2a2f167b887ee22234a378693a23e4d841dd1a91c5dbca1c438d2e401b7aaaa384c1e73108ea345479289519e90ffe1a655b08f246b4569f71d1a487333feb4a695a5e576be1fdc6cf431dd8a6af29c8897cc895ba5a16f1976077dd4406c1f76af41afc06526a9d34851b0ab693d1a6343ca882d698697d60750669f746dce66430f6a8cebd168d352420c7eef16288d23ccf41e2a78b05a3bfe3cd690fc60424b968d2ad3eb077c6ad243b44764f28b4f633beb80d7e75da2e1a47bcd2921ffec5f8222379d56e8b49674c8e1ccea8918695c5245e8a2941e1d43fd72f283a517975601b3af35a1a55616e1dde5e63f7bcf16fae7103a80497ebaecd22ae928a3ce3338bb0ee319e6697c596ea68697bbe2cadae957a267ca3ada289e30181d6ee9dc467550d2757f288d349248ca545d23390e47b4c5dbc8d258c3af63dc6979ff05ad11d999e016aaaefc699e4f5447643bf5d9ae968bb456197))))
(br 176
(pk 8 24 0x208e875e7f4535b63ad3d92c536efa6308a6f8b664775e2a7236c64a4420729a6a3fbb6e32e36cc6ad1534505a873f87e924f3d885777e14d5d9a5f90e3222eac3a25a2d2b9d5b34a66a2bd27991e7c9d3217f67222569d25ebceac557e4e7b9ae18abcfefe81c66423368d6b71669d5a2d4764e571d5df99c3f1f7dcfa667e34837c6cd5f976533dcae62d319e1844bf05a4f51fcfb4476434bc97e213beee03aebf624d3371fae71c69766704253f8b668ef9aead18f4adda2e78b5f2bc1695a579d33fb090e0b78c6974988cf2d)
(br 192
(br 244
(pk 8 28 0x364a69fe568f32e21c9c4505eceacef0771a4f64f37e1bd2ca62a25d45a87e630c4b188694b3bc548c9549ec1ebe106f6f23cdf92c1c412b48abc035f3ab156ae9138360759c5129918447d2efaaa03efeedce52e3dfd1fc6e8325be531abc6d1ed98d246523d999c57e0f7fc28795f4b8ebee8666bf68a2705a7793f2c68bdb2ce477d1b8977b0f9c8f0a7fa792c4fd151d8439a4ce0b4ead5c5f410f89af70788abd5fabde45419efeaceb3239ebc665aac6246d29a2a75bf58fdef613943135bfe47a3b14d1fc1ea25fdba6833ab2357ba6949397fa28ce65a191a0d2efa1dc3083e66dcff0b432cb3357a8631a78f28505aae256587c6e0dabdd32b84caaff348fa955eef1ec532ff48697180cc8e0d90aae756e92aa4a59d)
(pk 8 32 0x7cbdade34a891f9f2d418ccda8637b57c281d675f948633f8faf6c60fe630a296b908a25a81df474f6af394c8927afc42523fb99f0f173d077756e98f96fca511df4547985fef8c169d6f8b0db57948def95eff23a535ef24727be2f450ed35c765679b66ab70fae875f8be86fa1dab4ff6510a9d5aea24eadd3e311ef61a41dc8f5ba893dabdd348e4f1d905a6705fd9e6a7b0a29d59447b0ecce633c3dabd7e1457ba1c66bf318ccfc33a781e2fcaab3b2c420774bc5fb8c2af7c5dae356dc764e0abf26905a793129aedb1be518dfd91e3aef07e52f16db038ca1be507710afd44bfb3ab3ac1d8d253019c5eb518c7e698ed3d57))
(pk 8 31 0x75562fe0c16bfb6e242627565fab78c0199c168e9de873455f668f96fdc64f31157c594ccb550be3b7e85351579ba6cd2ab6ca56e62fee2d02d0c4d2be852789cd352d7bdfdbcd6e7e42b45ecad45a19ad45a66beb7b2de87316756bf10f0c54be5310ebffd6758f28f5dd5e96e58cef154d20fd5e4f29b8cbfdb6681d5a14cf65f4775b94c5a756b79c43fa36146119c1f414ba18aa4bccf2fa0c91e5e97e3e799fa0bd843df9e50cbbc960898b4bf756748d6a0f90a412257bda2d3a418796149a84f527ecc640e8d5ba0ceac67fee678690362af6dfad063499be997ee0b56e070a66f0e98ade66f77d6d8a6666793d3d66884ead5c569393f6d)))))
(br 186
(pk 9 29 0x1399c1577240369f4b47ecd1b07833c5af6bf2249af2ee083e934e490b24a32345d82ce4da8b4848dacf96572363b51edd4e353a7a03ba94d2d78529e2d24c7656b536cfb1682d05c60b0c1ad882cd41b53b9f2ec0b0618de4652270f8eb8cabfc27d99a8ca189ffa10b4dd26702bbe4cf0a0290a7d76a69b8ccd4eab7a7a4e1d56c6cae3a2c6bbb84a269ade673bcab2436abc659abbaf5448427e36f7119c2d6b8438589d16950cf2cd69c28a8b82c1e46ebd6bbd89ebd582d34d7766b440b4152380a9e2364e34e7bfe6d8eaf62f25a2d1b80b256bb34e9a7e2a9694c0585a2a9ab1c54d5d38ffbb7293d7729a0566f18320d9ca3f8e95c53ff639b6f61a99c7ea68143b2d12599ba2d5394e562397623cb29d4d250dcf6cc32c40e56978761821bb36e9fe8c7a4ad7d3f14d158b496cee5c337b16bfd35058fc37538fdd437d6935eee22e23dea0f952729d5aada5ae9e0217b5de7a478dcc6dc4872b693c578c4396f513bc6f6252d09cb082c46b6fe9992c166acba7510772781bf8cfa5353a3454c60ed16acf9e9ca14cfe0e8779681d5564e8d70a890e0ee6b339ea748ea3ce914d3e19ddffe1d5a22a4e86ad1fa5a56d39d677a9a1505f7)
(br 198
(br 194
(pk 9 26 0xd61c7fc8d1e5f399b28b46e6f50e1afd2357de5f5c47bff9f658bb10fd3cb346e5f45aa2461b97cefbb9c47046abb1d2217d46485eff2a01e8f8d02b9d0088f6a9289a806ec874f4443ee48b4215dfba09c8e8bf97ec976ff971e5ee534751692c3e65912dc8445a22f282511d2ed7c2cbb96817ec8363bb97193f0d328fd46888c297108ce6a2a9e1788516a0b2cbb46330c29d57b976a25db85e2cf72f858aa30990489f7108c9c955a94d0296157b3d018e7b76a34e7091705569ffbeb8dee1476e9b449c2e51effe871c3765354e6e4b887f77093475133841ddea289a63e0e8cc327a5c3af511732da637beb87e48bb1f157453ddb2cb578bbf75f5f8fefdd969278b0b07f9c974b07c7e445f088f90f047bb6476190cbee43f0587e3e924f35b3c43130fafc42b776a7a3c5dae053779ad)
(pk 9 25 0xdb3f0890ed13a95ea476d9c99adc618c2bb0439a7e0a2b4de5d5a0a86b7a75ca2eb3c635ae144fe6780bb89e7aabbbf591ee119d3d3d0c8fc575feab45739c8ddb88a7bb21ff3cc398f8fd76dbf7394ba4859b8a193d1aff2a3a75b4bf5dba51694f96d119dc291ca405dc4f77d9e93d47851a76aff80ab72474f525c28c29848e0bee925ebe539ee39a703e1dd773c59440b6dd3eb687fa25171e50e313f28c8ef4cf4f054f5a2e47c766a1f8aa924be884c971bd5e1f0d74f4f513529a75a48e4f5daa8fd7724e6b9f1924e887eea25e9351aa940a0b1307e9ed67fc6fd3a4fbefe635035cebfd1a8dfdbf0ab2aa8b98d4058b5e7ce0ea7a30ea37d69ac163a8d74b9c8ce6bb5fa8979a1c97748e9cc971bbe816b4734f02fcc97cb7391beb10efaa3b91cca9e63f35748a9127))
(br 112
(br 184
(pk 8 19 0xdc338380eaf326214bd5dbc035632de646e2995f6c3bc74dbdacb086dddb58c34fb9e4ea0db44a2374f4e9a940ed1a0a5877a7cc5cd20b0395cfc1187662615d2517b0ef1bade691f95d8b9eada2e125238765eaef2b88b944f2d10b561312e9ba28749eab43b3678ced0ccdc2d1ec67ab2188bbc861e3f718eff739894aeaf2a9e49f7d08c91f82cc76c0b55eed0781cd97b9cede19dec3d83b99c69fae87)
(br 172
(pk 6 16 0x9666226923417d1f81c82943a71fecd553adfe44f7e4bd18b9a72c348efb765a348524e30ee3bd4d)
(br 182
(pk 6 15 0x99e28b648f1d7fccf4ab383b33ccc45e48dcc70ec42a9c6f33fde289e78ce36a2160e595ac46583c87857bffab)
(br 194
(pk 7 20 0x99e11e7582d1fe7a99e73e9eafc6f078fe8d312d5c7618d2db087999e1dc53463356969b2b7298527abca4b4873ca472bc6f35bc9d624c618fa69d658784298760f32390b2d3554aeb822d94cf319e96a89ca06fdeb4cd1e6b5a2949b20c61dfbb5487ff10a1d99c33191ced6a7a2a48ed50ca1ecf)
(pk 9 32 0x8ec329f1b674c1bd9404ccd5c75fc76258a52bbc5632995ce568ad13bdb61999fef0a68ecfcd23eb0cb85aa4394d67179991e4fb47a689f922dd48a6bc8f1799b172bc28ae769994d85371b6ef27da2e0ed25238faf7516a92ccc1e9d70772b8bda28ce0ecefff1fe834efa6671611d3c045e74c769d705eaa8a28d3e25d14e9371fa167a1de9e8c6f7a3b0ec6cee5a2f29a14b7534b79d768a664767e37213dc06663f394ac62f2bc84cc7e7ba58fdf4e2c1b6d92a75d6e969e434bbf563b0181d35ca601c86fcac657322b9b8af0a1d99e1092c47b40cc7629a9f46489f1a7de2b8ef9e8fc42d1752169aa1a55d062129aff1f94b12dc55884675b9b2e73c59ea62f3d6a91e15ea1cd2f31d98fa25ba7ac48635768bab43d8ca695c3b2ddf23fa678a81caa5731216a4ba6923933db6460f4f816c694bfda827ca73d191babd3568568a7d6969b733cc895b94e9eb44d34fad2dad05325bed63314942f687bca60b56e3749310a74f58e890e64f52923bed6327d25dff28742d251a7cb)))))
(br 125
(br 175
(pk 7 31 0xe699e338f28727cf527bfc16b1df78c872b8dce56d889e4ccd6758e68f6a9e2c3486783ca74b58b8c599dd2d55b8fe5e55505a7a96e9f0d29f1d9ec21f8efc477c6c498be88738ecccfae877f9ecaa4e337dd170ff5535b37d3adde2abe91c3234948ceb0790f5a0595)
(pk 9 38 0xff513a9d62693ecd708cec5898c42324b17867e52794e764674b56e4f9987b31b2c962693e4a4f5a18ff5991c8f59e0dec4a1cb5d5470ffdec63a8f57a2e0fbcb3447abb2feb87b7ab29aaf1781c8f3c9892c8c42cb3706f793163391bfc9e4f9d64795caad57d61b2f26b231351b3a831ff88cf41eb3c99e87e33fd3d0f6a2ea4675955facf523dc7fd58b3cf75abca19c6f03ef6cb29ad1478bd513416bd58f28f21df16072a87ab99e3391fc619ca63130d2d058760268729ab429b30abfd5a88661b2f442b8cd6954a682d6e33a5a7291f5e9c61dad2559e6cafc4f9b91e1dc059d432a088ce4fa67bdb8c9e3deb5c9f7b5bd7a33ad3d4eb050dc1d9b243b2c26212b9acfd63883b99e299a4faad25b6ca6a18ddde7c9fe5599e7c94cad7b111f589963e220fb9bc93ae42109ed8badc14223d5d6a5844a8cc16d51a7343a8592a9d7e373d81d96d5108af1853573f03eccea1b9095d066286fabf74b1c663b))
(br 121
(pk 9 28 0xe34763e4425378eb4ae059f8dd61029fe532332c0a3f4fa011090f5a3f1793dfac693c8143f8ec53076374f58e62c8da24e259902c9674922beb72c0e27257b0a613908fcd46588926e210bce64a62dc634997fff2623168c469e6d913a8274f5edc6778d22f1b54d033f1fc9caf647f184a6a014cf3e49d11d8e52b3b6c6452c5a80592794f4692a919ea750dc948e1413a5a24274f7fc5e29a59246e3491a1464374a74cb178a40a466d6abb4c4d4fce34b40a7bd4d0b666895ef621da8cba47b3a3991088167963b51ba88cdde3321d96298cba524740a42071e6de2621c9274a8376a9268d3c305e197b556387b07f782c3aa4db57248879f330f2f6e353462217180d009b2534cc166d06d438280e029bbbc338ae69d10430ac753c761b50081cfc10e89995cef18d33c5376dafd)
(pk 9 29 0x35e4aeb8d227c7d4e36d1db67e49321d13666ddd72941ade13f24856e0f07e361d5f99bd910d23d999cc5ea7abc1dc4e8d83c1f3385256b1ecde0e918d09f3f29ded7e53a5078435fce3a596f93310a9c66b73f2cf758270653a922c71bd2608bf25055b8c98b538cdec73b78f66174b2caa1ce1608ad3725a9e7a1d6b7241359bd0549718591838b9cd63d42d250a1a50bb6d13eb93a3621ce66b3ad0adbad36d3ce31a43cad0f9aceb3bc6925a4db96ea77b2496f06fc8b1c8da8db6aea2a078061a8181c578c9f23ce52f0160b1c09b6cc8bd65b936db2734f41b2b46f4e39316d9a4e31b807b7f4417d5fb5312f95cec91c9e4f8145ecc6a357da73f00654313fa7335125306f041e2a6b3a2b588c4d393e820187bd94e75108aa157e0501da90a756e8e186243b59ef8b6a91e348b794ddedb12dd70bd7b35ff))))))))
(br 102
(br 174
(br 172
(pk 9 28 0xa44ea269eff51e46f624ef0feceaf6c55a76af3668c4144aa5f57e0725ebc3e385542ff0bcafefd6831692e5482522a746a59e82be1f6cf5f0989a270f949c91afef51a91abf8730e55fac26cb90db8a6906ddfdb0e86a997df53c58f6368843c245cf7431af0a5d5329a52698aa4f957eb2dc9c7eab0c3fd5fada2ed152d62e2227a99de791a2cb5d5aef691a2bab1ca5d3e5d43858c0ee3b237f09f304c6877f787435b8de8d586488ba8921d7a9e8717a8c39faec8e9560fbe41e03dea637eb39398ab2ef72a708f5c391b5d4f44b70e823f7b934a51a3a75b3c6a96a36a6150c7e50e389ea92b7698e482aa3136ef22dde4889d8e9fade4554688ce84dcf8730ee479f93f5db8aa6f12d5bb5237f2dc82a9989aefe7bb85a6af4ad2f2bb5fe318707e43f543bfb364bb20b1a1d5455f33d5a8954ca693eb71288dfd35cc3bd4bf9d65)
(br 188
(br 60
(pk 7 25 0xd3653a887826cb9ccc2a13469946f11a1d67a7ae733c38f54a6672db46f768e21336465050e7560f73c91a6e7675328a9395eb11c8a8f92e273f25c69b36da6c9ea2739fb92ef2277e630f7f7b9ea6c8a89d35c1e9275b44ef315daf9044a3efd6f31f80cbb65237b87ec6dc2392b617de427699cbcdd2a99a89fe73adfadb49184c8732fd)
(pk 9 24 0x3f1de6562950aaeb67afe33f31955b4c3a5c6484a88f6c838e27ce26b2a9043e7e3110a8b8c56c6527c65c39c88b319a5c69c32dbc9f243728cf9a1c221f192098f873c9eabf9ae18ceda6dd928b9b6438c9d590859f0c7ec3b3b5d88732ccc3adb51c84724d70cf323612181f4f9fafe4a2bb648146f08939a67ab0ef3624272379827da70e2a1f39fd61b84a1546830c3245872bd653ea56d698ccca79bf8cc7d0e3a3ea87213d78c3aa7d7c751d61b9d91996dc1945a624bb354cdb6a35215bc325c9cf52ffd0c9a90cb7976243da51a3a4be3c972a71c5a03d7c8427cb1e44ce610eab04b74a15af0f97f6d28c1f7eb5799e1c1396ceb5fc42d109e5175b4d30a97db6b47a699b6cc3f1bd441da457cc69be8e246c563c260f0424666e51c51d73acb6bb0af3b3d482be17b618621c9ca3d79cc3e9f0d32acaab))
(pk 9 33 0x11b11b866611cbb453e5db2fc90caa1ef757847778a0fb15d439436a637d0f2df97f5d124ff5472257e6a5d419d5bebe543f32494cfd6c397f8643820579b54b89ac3f8e2db14a8e332f6d369c7f271e8a13195fdee1124ba8bb54edf942c6ba1f57908378614d7514d2e29ecc535c8a691194a97c32374f9aaa44ffbc4377db90a352b91497b9f6197c75668b55f7e355d46e850fbea72b6d4d74babdf444e553352f9095e57ba929ac4f1f10dd60be85489c8a6a93ea10dba0be8a9c88995a96e42a9abe2dcff56ec6a4fafcbff37b9d43f29a48abe8ba426aa79611ac9e14e1bea9ab721f452b8f96ec0ec9113f2ef33d4ab68cb59acc6ced9e63e27fddf33e29badab721fd3153fea29aa993cf56ab457d183eb1bda57f1a8a69fe8b0a4f2ea48a8ea872febe09bd5abc6eb25c64ba05128eabe2ffd0990e15657584a9eb77d34cbfee271970e0feccf0ff506ceac643eaf4540ee7d05ce3f32a1c75d6d1630cb0a1eb3dab7621f695babcbb2d3d57f3c93cbfc64d)))
(br 186
(br 110
(pk 2 1 0x29b61)
(br 172
(pk 8 29 0x269cbe4492eaaceb8e24d54ceaccaf7b71c393e492a21f4461c9b3d1cffab49de7d6fe0f89da6569134efb09f51449e6b8ed61c0efc6f16085e2f713d92a9f844e378b7bcd37e471e10d32e22aaa6f2c2387fc87c39f34e1128ed05cefa71c3385ea7f9dea734d1bd2e43ee27fb8decca21c8aac20a18dfc24b1f8a975da434bb697688a8a9f8d35c4e2acf7ffa9eece1a98563b27cef3a71829c62aff338869dc451a2130ea72bc64f854140cc7ea77aac387e316327da277ee2134ef19c54754974d43ae8e343ffcb40527a3d42a924243e1c4b7ff6c6585a661e75c5ffe69c924d1ff873aa49d386ef8ecf)
(br 188
(pk 8 22 0x4f8b7b4e1865c8aa7ac3b7118ed4753d312b3f8df44175330fbe9ca489d9486bfa7a5761cef3f063c718df2db1d87c69ae2d99a8b93d4f8932e4e1c475c904a8533aa08faf0ef643fa15139cb293427b08d32a9100d93619c6d4e3c38a8cc9cef34d61117a80f8751e29d6779509f0e56d312b08578d5603ce72e6b15323a0944c4a7a61d1961f73d57f3bc3271e1cca73417d7b987bf9de87ff0cede9231886cd2463e3110c6546e3af921e28ff66ca4946fd04d43dd9d72d)
(br 98
(pk 6 26 0xcd5cceb79872f0bc0dd2ed03b21c5fc619cc8c2749b4dbed719e3cc4af273ea2bb28f83e438dd6735179de4ba3cb27a1f4b5cc333146b64b09dac1fe731dda559195fec2a0bdc53)
(br 175
(pk 7 24 0x32c28c8da559eacae7d6f77c974ce28bbe46d0fbb42e938c282756866761dee32a68bb339eae134ca43eed7cb6c6c3bdc6328f180775562a3b1399caefa9fcc488edf5c3b174d7395b8945c1635beee178c65b49a6af6e24351700dcca58b2d21952ed1af662485271d4c489fdc51718d258afab451ae12b89d94975dba5a2c513bdceac881dd8a72945df53f9d68706363be55eb09441fc64d)
(br 113
(pk 7 20 0x19c4b4855465cecefe2e36bb715da365d0cd4d7b2fed65afb676878ac2833b3768cbe4b8acf1685da36587e95da76c5b0a8ec532b92c338aa026b14c1588671d6c52a7b1d13a2d0ce7b4a4b1d67e625ea021537eadc4af0a3dd9e339681b157b8cafd673d9b80ac4b8c7c75c1)
(br 125
(pk 6 17 0x1ec0aad2e1232d7e30fe5a8ebabd0161976c487e4b4ef92b0b44a23aba25c9e6b8ba7b1fb712995e54ab3d53d)
(br 100
(pk 5 12 0x32afe7519aead7051baec8ca4260fbf509b8c366ee43f0a6242b61)
(br 52
(pk 7 20 0x85051455cecf5629beabb719accf0c3e274118721bea5d25aec054ae333856bcaa738500dae5d6170987269873f15e8b65ca2efa87dcefa29a3505ec61c158533a184cb64b2bb9d4d3d5f43e82b0b844d65)
(br 208
(pk 6 20 0x437d4cf0ab3d5a4e4c4b0ee13953ae9686f1db8c660a1d26861f8ded1d8c8150c7e8b52d1b4b7f219ca60cc2974f61f45afab844d39535cc60294d3ab14df557)
(br 252
(pk 7 27 0x59e428439e5496d998c62995cdd95a2513bd448542b2e21524bb33a8c6c74387c533ab0335350f2e29b0d8ee9729ead121714a2a2e028891caf65d13e7e28b976b480515854b6d714db0b844762bb29f57b338f6630b68e5534765a2e0ec65a245315c145721f6908e14f70c659690aba4bbbeec42a8bbea7798796974c8eb0b4467713693d50cca053ab12087bbb5c7e11251759e4d)
(pk 9 33 0x71e1ce3bb179ac260d9487dce66863db17d0b6b17328ecbde0ed536d27d76c6d17066f6edfa98cf7c5aa662af2738e3b02865537711edca5789c0aba63c97fa30ee67719251947c9657b335b9c5e16f0e8c61ebcaec77d40e52322f0f951dabf534da5788b8a8b6895878b42f1d3345b0cbb5fed837a8bdfc71a9aba30e745e9206d45c0dbeb01955c62a74fe44fbeaaec705338178ca6d056e26ebb5aecb32ebd448675d969169480c65db25dec535ca7e2a8c44babc86c61554a506f6dc4e30514d372ee5a3dba82c7c62687d70ee3055fbb438c37c867524b939b9c6aa7b39ba47d5eed7212ec265301431805672dc39f8335ee945a829dca426541eeecce32cb02a5a3ac1c70e21398a08e6d77b1fb9d2d0fc430cea1a70a26afe3dd7a0e1cc3e3a341093956509c65bbc51870529aae87))))))))))))
(br 198
(br 172
(pk 9 27 0x219df701ccf7c9949629821d0a877972de0ec10ee442fa972267a5a3a447c420f8ca3b05ce468b5ee3f2fa5c6b964186fa2090abdf6d708a5d390de494cabfbb4f16524d2f9a66cbe87cb7fbab488b845f22edc4bfb71b3c5f3784d34cadb2d0e975feabb08262ad9e03baa8e9b88eca325f0896af83e09b8feb5124f5744a5fffd56108f81dd9610ddb557e3f230f88ba897d79225d243ba1c3f4056ba67a8e8d1bc3e5c474aa4389a5f56d0714f41d87d2e7ab9c9a5f512ff2ad442f8771a8f95b4ae1f8c861f087ccf34673085c8897f5f0fcbe01dfd7642117efef530e5fbb17ca4f290de4e7c92f8bdfac965d45aaf5da5a59fab6d8db65344926bf5f1add679faefe6e245cca4979b092e1ae4b398f29487d67ba88d56109ca9d04f71f369c39532c5f72e79949525cec1ef720aade68b5b600e1fd0f92ce829fac7fac2ab7eb2e273ca9d5f5265c9aed37997cfaf24bb9e8710e79721f1e5fac3efaca09a559eb2e5f329a6112e449b89cc89a26727)
(br 212
(pk 6 24 0x153292ffebb7988f1a2d4d74cf476c51f593bf580327d161cb62995cc5bb3bd0e71c33eafbc232cf45dc361cff652f03e8b78efce13f90dc3aa5f)
(br 188
(br 52
(pk 7 23 0x2163b0f0469f4ac2130d60b28e81516904a9a361cd37f8172c23b6436c907cc4e6db9c451b76994849505a91b7a511bcf23a11f3359cc7c4a42062717cc2bb40452053745afd6439458f23098bfe61f328efd17796b3be8ca2d3f3ea2d5b0e64ad52c3ea5271163d5e6b659ccf53fd187618af212a0597)
(pk 9 28 0x5f4f7ea61e67bde5b58576321e2c848084709bdc8c3edb114325a2d6a96c2a5fbb298971340c21cb0a9d738bd03099ca5db6fd6bf9897f92a4bea1b2874fc6a26b643e0e2b7c3f7194512165e1c1f10912fecb5f1a6cb7d01adf184d36cfd960a2f9e2cc4b9eb732865308848fcdfe6d269b51a72e23d2492da2d156587c724b953e9fa4a8eb09296d9496510fa87269cb15ef184556e69d9e3cfb8f37d657bb127a8884d212fbfc9c39e30a9e2fea222aa09aa2d86fa187cc4213602365ea1350ca61f63bfaf81dca2e7938060a2ec433ae3897d7f3d4ef6ec89cca2272c3bcd892bdb08adbef0ced8743adce3516da8938d7c640a185a65d958474ef5fe679c67aa7abfa8934cefb3c25adbe88567ffb9122f918be32d7fdd67bb4ca5352eff73909962a43c10847c46445f8621febdef311be9f80363934032a46a24f50facf79bfdaaf792cb6532bd145f29955b544bfcbf772d))
(pk 8 23 0x5586bf73c97b806e43e2ee1c052261d9499eaf5a976c48424e571ef8728b95cab3bd8a794b933c89a6275fd169f9871122bd16feabfcb4cb271fade4aebfccf12d72aec4e4b227784e0a4b5270e5db124cf55acf53432feb391271cb5c26bb88cadb7bbea1b0e577ca922d99442dbfa976ba3cee26e2c49acd7248c8ab0faa4b4ba7bb6c53113f2ede469a9ac52ef5499ec4933c9c1f5595f451d34f37678b7ca1125177d535cef6e2627fc05f3))))
(br 172
(pk 9 31 0x737d4128b9e22f6e0a7d27c8cf22f150fa0b9e663f4f54eda49a23b26f08a3fe43fd629ca987ff3d5b4989110bedd563cb282bcf439fad4d6a80f66aab141038fe1abce6ff59dee7baf83635663790d18e7f4fef0e523912e52e7f666b1259c59cb0ef64e218c361ce64af71c5561f843b15f8fd96b5d87145291ff6529739224100c2ab1404ce9e18f2ca9717c89c21d967ed8ce72adfe16d2e83bc39fe6c974a47ef761c72f207951102b850ff22a8aa447ca7417d7f9c87c6a4487fad2ef709aa274d747e7a967af9ee51c38aad14af8ec2da7d643f09096e7d7215fba666cb6d23f1e496cb63d4709a5a75156762fcf46f02bf5b9e73d5673dee97ff15544bf2e80f0eed3bc6351539135a213317eb1aa88de2f359d525fe4a077144fd6abb797642aff9c44f956742affdace791732d71155d4b7a4956885592877488cb8c5f2c714f4ccc54732e48e8fc5e4b7392aa6ca2a997e8ff27c8755e1cff51dce2a223a5349673255ba4b9ed15f27)
(br 188
(br 78
(pk 1 0 0x3f)
(br 104
(pk 7 19 0x585aa5266391f1846a1f7fa4aa8fc38a512b11cf396c1f07d9bffdc2a2a8f899ccff6b1f57f9f53f9759e80a7bf4ff01cdc7e4fa58e7a59ca49ac26fd2528af83e147558faa9484d6ed573cbe1fc897ab54a8d91)
(pk 9 31 0x3e50cbdfd331f94c9aff313592def3fc967a89e8436e7b335f312594db4bc8c4c76434fb446a5f3125abf9e28b9e14dcf868c92e7feb0c7e2c3daa9aed2d5c5055af84e096dee62543e2f8273d72317693922e0a3e8bc97b7fa0a1c2df3d51c95247ec52990618dcd5617eb651ccb88727a1e559adfeb087ecf03c3e0c7cf5f36533c94f51ead0e5159e441ca5bea6af7365f53ae62c784e7ac520929c8cb1e8d51d8a1315310f91079f287fcff8b59e97358c594764517535648bf33c3fb721a1dd609beec784caaaf4117dd65b250aaabfa0cf05591412dbea36bee71551c2637da4797514648f2415f3acd6494afa493b5f51b35af9e4ab510ff5618630ccd5e822ffd7a87c3646f79654b8f2cb63d8e071bc2682864a4652661bdd61f17f55c8ca973325a37678f214619352e73dd6b3ccbfac46faf7ff0d9030063884e195eb91b9ab51258ceb13496191f37a93fe39378d9463caac7eb63d471f9b20603c39725c3e72444a1f7f8dfee15e7a1f8c4f8870fb2cc5058b9ab7cab71636aa8911759eff2ad5e2a5fe31578b87)))
(br 100
(pk 9 27 0x422692f3c99e6aa9885da268971d86ae67d478d948dbb4a5c741e6559fc60d5f1b31351d83c06bf0a4943a3421f8db493cca3f052de6b8fac28c87cf5600ae9edaaf1994536e5be295ce79d1df5e39eb772be529b5311dd4c3c9e43e8a4b415faab69ea5857cf16b762b47dc4cfe9a7d6bc9ed13bc5321def7b18b70298bed24b407f52363e7d4ebb45fbd8ced7a8e57d43cf164cf8ee15ee4393c53d170ea4b430991afc0e52622f11ccf09a0a2373088f96f5f0a2990e9f06585faadcdb5bbdea995ec2585dec521d892147b9fa14aa230f9557ed2439c60a217ebf162178dca21d7553b5c1fcf754152fadd5b5c6516289f3501bea5d2403652e8dc63ebcaadc22743a819aa1add5e5d193bd2554079d6b24918cb044c2a8d8f91b112594d03b8c58cf535aeba48a8cd7fb65d0dc290a3323704caf75787c85134f967f18ca5b437bb3b35632d1cb3dea8d194b18ca13fd62fe8b54a33d0a20a9e3e54f90e513bc9e75495bb8ca667)
(br 92
(pk 9 30 0x25216d35ec715029c65ed172392731236966b739d471f4d249f364db03333d96f3d8a55ebe5c723e252357b9cab68c10730a5773a366ada2cbf4e13a8afb80f2c60e26662d4d66d9b994f6da614db321b83cab0515017de1857142a977b94c868561dde3870e731a0cf9e53615aada409c36a057c81fea3252368fab9db9f2a99c2b1f0e1636521b0f24c3eb68075ef184273b0f2a21aab15b2299f53f236239761daa9f0cae48df57ed5364a5ccc38f84b2475491c43d8a73f73eb5f2d09c02b6d5454ae2709b7a9dc534f904543daa257b7bb1489893c81e25963127e58a29ed80f97432a8fc9a2372e6d21e88e7691ece33db3391bdda52c49c6c3fb92e46e1a34a5eef231354bd05cf13a5c9601fd6d27d76b29d4424b9b479f721e38f78b6f215f7a4c3999558f35b693a9747e36b6df421f71f106142ac2a4bb442bf65af042d565aeb87ca5ca34eac5231fb69730c59652ed335f8849637857ba091057b2a1dbc0ccec26c7237bba4458a1f2b6b95e1302a8d74a96ba614c8eda5258a5bc39de4f96f821f39b1e06e4b9098b2c67cb6da43f37e1d8a8d1a11cb9504ca642b12e7384f2973bc53fa4bb64e3f7ff)
(br 228
(pk 6 23 0x2dc6b1dbb5f554c08efab5394ce33c73dea7e523baf5bccae7987ff18f03292abf0389ad14a696b8066c8e8b183b72b0e394dc4d0dcc61bd878c6767ecb4cf)
(br 222
(pk 7 27 0x9cdcf5767bfcca524b0a2845ce995fa9533738888cbfb6d9cd7e055630ed6b974cecb1f864c5f4cd5e2efd4aecb7b0ce5af48954d047e7f6baf959657f8b07cb5e098a678bccc86ca535963f0e53381533decaf870339561cdc0ae7ade3f7d63b1f6a6c480b610956c42bf11c17d133f0eb5c4ee4f5653445cf5bcbecb1fa1ac2053b2584c60dccfa2b45cef)
(br 220
(pk 7 18 0x1c60f8fba6052df8bb6827cb31d63996db72f676814dc1e658880acc3e5237bb4fc719f9b466fa3f10b2dda65f18c678987cc5ce734123ff1fff54cf2eb9d7eed4763741719cdd2475e31ddacbb79cca46b622246e91781e3e576d7e82b396c5e1f3331733953f940a32a93b4fffa876476fafc58a4c2e90f17c6a68e3af65ba4a43ef8b4cf628c20513ace66f787)
(br 236
(pk 6 16 0xaae36bb4a0c6eed0f2e28365b83b0e5d17d480eebc6e757e7f908555c2e8184f7e37434133202d4ec6e12f29df53)
(br 28
(pk 8 20 0x2bf4d3b9b2e9109d45709ebdb6ff2eb1e1b1ceb69b497ca98ec5c3b84332fa65b4c5f691513bb7abf8e3ffa6765c22f287663fd36965128a44a4bec3b8d5c28a23497d359b24b2e6d9f5da61be2cb707c43d37ca052ed4c3ea6e9f32b1d6ee18edc97db6ff3a9b2de8de3376e1ccac7579aca3fd198865c4a6da7d5c1f30e83462a971792cd6af23775cd9f93eac72ba3be12364a3225c3c3a448711c909ccca55b7a757f662253797c13920fa038a6b08f38c75ffa4939153173b07c30e210fd73b086de739703)
(br 268
(pk 8 27 0xe3c38870e57398cc7dd282e77dff1fef6ca863fea6b73da7c270ec2ee1df912110dd7efa35f6c220daf84f52913e2d5d011794d6a0714a9235c3e466d0bab70323749cdf45e62ef97ea1b69127fb52b96ea995dc6fa92fa661c3bc79fed61115d7cf66253465c67d76f69067c2101c154ca6a025f0d711b117878ae10d226bc57a7dfefa975de3111dd9ec723bdb6a49fa97553288ba7b71fc98727c4e516f41b46cd900ebceae95f0e25d0ec227b11f3b407141f2594d252ebfddf75c5f1c6d48b9df4ae35ff198bdda924b5b93e220597177ea267b50297dc6c6795335267fc5bd8f66aff0ecfa9fd96cedaf5aa4be9caa67b51dffb4842db13beaca18ed9face211b7861127d0ddeaa01abc26cd2376b0e808c89cc3d224a40d9163ba47b1eedd8e3e318629a5e7795)
(pk 8 26 0x42fedf2534aefd692379eac0e2f94dc709fb47293eef4b98e72f9404aeca1391b1aeded276c939ddefaaf0dee52e7f6caaa1df1d95dea353b5b69f0d7c38aea43907ff1f3bca80988c89df16f6018ef4f9ecf55bcac6624b3bc3e2f3d6dd2e0a028f6b71a95c577b43559d8c28a8ec7abbd7403253d4cd0544a678153d2f2b844e534f5652077f9ecba1d96783ccaff0f9ec77c055e74d5c1d94d370a6cf2b974cca683b3b215ebcd45729b044e291387462f369526d21d8a6bbcdb32359103ba4c38f95))))))))))))))
(br 96
(br 174
(br 172
(pk 8 20 0x21ce4e884aa6cadc551d07ade5c3f3145acb5b0fe1c73ce2d85a019a4e6fa0d203fca5cd6d5c4bd910b2c21310983d169de5500ccd01232f79c93cfe98725c85d4761886f346834929313bdf43e21fecca029d4d16f46f4bb17482d32884a455a1cc3a310f5e109d0f952ee68a9a8ecead8bbde6885a5d23ce6fab729c8734bcce7c75f46f359cdc93810a1c5eb93458b1e52af0f89cfad979)
(pk 9 31 0xacb8ccc3ad91ef30fd39e469359cdf43a899d50e8cef358ccd2325de583d16bccf22ac87232ab71194ed7ebde5dc2855945f0cc38faab59e34994130ec91543cbbcc8f275dc7d03bcce687153bcf236fe9cc9d77f70d654438acbbe83b3e9979c2bef2e9f7cc7ab3485614a434b0ebb54d3d46bbadc1421cce19e46bf46beebb8ef85290be5c36986875dc630f96df5ef42a329cd333c9e00335fa7323d8a6c83ccb769e857bc476d4e6371554d251b23cca8507bdea257f57a055be1bccba218ab22eb757b763a43653990f8de74e4346eb14e15db79a2d109776100edc6b6cc3099cc74312a6a78cbce335b93845fdc73b3abdd8fbc13b2adebcb72da90f89ed1135772e96e8db9d5ec2bcfe848f0cab5ba31e89454cd8771854cbf523cf3c2014d4a6a7a158773bcc21477e7180abb14f2ece5ae16d87153a33cbdeb745a35af398e86a5beee48eabdc231bdeb7c387cb7fa21abc75f4f16f99f70833eed776d2a71e9872a39bac75aee9e2185abaf319dfb9))
(br 110
(pk 8 24 0xe89cd20cf2ac4f1d8a63f15135fe0280e7e689de54cde629bfc7a2e81d890cf6b867570a8f23d75614c0b414ba7f1fe6a67174b63d09ac7270ceae7999e016ec62597ea14ceac138f58a3499dbb23b277ee21381f359ca34af1da0abdcefa4789c54cabfa67bea67bb81d5d14c5dd6dbb0515773287f2d189756b5ca2e2d9519414f2fabcd4d0267d2e9c9399120ed0df2139d628f53ae057d55ebd9f5d5e8caeaf8c630674cf68b9e2cf63d689d58a9e5f5e1)
(br 180
(pk 9 31 0x9ec116d4e053382caec50f951d73c134ec6527493c9defaea24d91a57e6b289cccdf48caf317d4f45e9b2210ab5d745aa30a2affd6789a2a4eaf528aa790f628a3253b8927b3ab1527253bceb8403311293d857d1d3512a2d09a88c7fc9d252d650cb0a004a77f69ddc2657bb9d8eaee0f1bf4809b312b1e3ffd1affd5e33cb31492770b1518535b49e5fea9b2ca223b08e36d56bae9dc4e9a7156513390a5dc794eff62042c48515ec9ede5716fcd7bc74cc7e96aecba0ecef59e09cdcf75e2f29835c290b5efd14c5a41ee1720fd530290945cca7b7f9765533c273a96ba42c57b9f5d785059c85e7ea77b989079adfe7f94519deaf5c269148f6cdccaf3abebae5c723a9a324ca6b11b10d3169ec5e916b9267ddb33443cb5edc0a7765128b9a69c3f798d942a3658ccdc66a74a8b56e5d8ec9262144d273312eb7d4b5e6cd0fe5e98e55b84169475d1253d7a7bf717435cdb6af317a7be7ca71ab562607b9f397984ce92e3ce1589eca2e8ec5345a465d66a08ea9cac306528a3af0abb862ee194c861eff2181a9c01c19eabc3e27e7)
(br 192
(br 117
(pk 8 24 0x19fa6a1ba1cba3f1524e58366c887c38eb6dce7b10e8c5344a46214cf3abc8efa6b08576366a32ccb5cf6c4759f6d7391517a3c759b654baf940b649a8eb15e33d91e79f71a22efb9a31b7bceacef4386aa2eb21419f1d71aa143c6bce1790eca215a2d5563a86992853132a3c6d3c6db03a3ae758eb1dda68a32a288c4cfeaf667214b5d8730e671ca1c3ccc13e765ac2470475989134e3f7b7187f70d8e362a393bdcfb09940679539b730e1e10e89a272c483a8cd2155879c2c8eda235688aa6c8d2a3cf5d4e392f786bf57563a7d1d60f39f599e2341b79de35727d73ea31a36133bce67a32cb2a31417907ff79f38ec22318f694c9e9a28f7ba7)
(br 100
(pk 5 22 0x82524147b9f11eea6d274e4aa487deea99acba349de46fa7328b9d7e42b3)
(br 125
(pk 6 21 0x2d7ea2da56b8e8d21d79e34a1c43df9b4bc58ce4eaf449faf2a98f254fa3a5154d3d57af67d4769e8ced170aa6c391709cf6fa779e6cf1ed8909c553d313fe2fccf8e5a21d1e73)
(pk 9 40 0x361f1cd5958f6598ac2e9392ae7cd91c4cc8c65429c9b2873fcca1671d38baeb64e2995d8a79123b455e842ca21ce76914caeb762b84eaff3bcf3241cc2963079d5b15b4a7a65059de79b3cd61c82e08fc1e927792cf274a2349cc723e09e483761ccb253d71d78cb9fab24cee5c5c262c01a1cbbfe49753fe3ae493299a894e74ff3f08572ccd919938eb1ecfd5a3aea9a3215cc33a9c873647e4a2f1d02b8cdb17e1ce6b60e9a263c290e5765af709ca770bd29ac8ca8af428bcc677aa64bb704e8712b29884c75d23495ce6ff0f970d4e7ad8e7e1ffdc2d1364a2da518de8d0792c2716ffdac664396d873a8152aa621e095c3e73558ffc3a14c4f255944e661d6f9c077233372572d8e996fc2eb884a76a37149d638d5e49c2709dad78a5da21234914caea73c90fff2e8db9fe8515bb840b6521d4e32fd72a6ef3fc48e4e1362c909df5d3d29a778d2132371ad924ecba0b9d8911b8425493fd189ca2736615ccea714c8df5dc6faa8e92af7eaa72e163bf30eb65af3d2148726874a887e703b61c712ba5c53312da9dc6d17659989df4fac4b2bd80aafac105cf4ff85311395653592944f2779891a41f728f))))
(pk 8 23 0x219180705e673496da1b2b2e9c86c4987bb9051ee70fbdc7fb6d67bd91780d3d29a4ee709f4577469752dfa6d9fce7dc86a8c8b4bce47317e58e9a739fab61054d13e1efdc21ab0e4e922f16ca95c7f7b98772bf14d86671169d23f15337fcc7b450e4ee39725c462f5b3fd283b8e83a4e553d074a8288d92ca231d3545a7f8700acb0483e624fb8f9cc523bf4b78c4a1c0ae78e987410f91e55e6fa737232f39e4d120e6c30b)))))
(br 174
(br 122
(pk 8 31 0x227db75f13eeb4f88a5d1d8d22c6f92abe572a18eb82c5738a8729b8fc4e6a1d9f29a8d27d6071f9b3b485dbad5cfea980274aa6bac8f5d8a60bcd1dcf4a271458f6918c697bc2b535be8a2ef69638855e6af30b4d327bc70ac393c1d63a633d2ee725152ddb8f469076da4eac5318cd36882d7d5c64f5fc8f99e438214dcb1fd73eb98ea68a67563f957447d439fadc46cebf5f145347a1d62889d7248f35639c8d83dd67568aee2b04c42a5e977d5786e66e53e3957b8707a1b54d335d705afa91e0f7d761cd58d2624ae33990ebe20baefe7d7cc13f6eaf4e502aa60b5b4a3634c283df36daaf6ecb4571b0e47afed1b093e5a4b92d25bf52a3f2f9c7876d9ab144e47adc3d2793416a7)
(br 104
(pk 4 12 0x2ee5c43f45e3492abde68b4cd536d23d15)
(br 72
(pk 7 30 0x22f942dc163d82fa34923b6d1b2a8e99945c7a1a42d39114f5f53c598974d68a535af8fa42628c5ff73ea8f4b96e7577f0d3c63bf0e628a35461c858e247f538c44894c6f36da71e390dcaf7858cfe571d4d72bdd54397e3e51ebea4647a161e281fa7dba4bcc6e72a022983b6d231bdea982d7d5c63f91e25bc6875ff45)
(br 88
(pk 7 20 0x66eb079e48a3466470a3124f95682f3069b70f53eeb1d6821e0f6bd45af33dff2c28c64792454692b6a9d0e199f428ef75256abade647679e417bad3e183375c2bcc633acf4660bcd70eb9a9e691d4e94534e18694651746e883d2682f4f5b)
(br 80
(pk 7 28 0x14e8577a75cd58b1afcf234a35f1699ec38cecf2368b1f0a1d4662af0987cd6e714c033647f4a29b1a7313fbb2a72a887213e513ebe5171631a44ffbd6ee33df4eeb5dc8f96829fdeeb77a35a25fdb123a9d6e4f8eb4513e8d7723ce6b636d575a4d167a4b42c29dcbdc267377b6cc55e1f12b312ad8ccfe46d15c6972153e4d09f77d84d6d4f)
(br 87
(pk 7 30 0x35b5f23a85392a90e5b945d4ff5de621caa7aeb4a29a6bbbde46e9a31b8cf23482c4416e42f5fa95f25546dce22851d77877a9c5216758ea376ebb8217ba2cb17999190e6b4f401bbc4d233594e554393cf269036d1e9af70d2d971af89f2e13cbeef479b696b548f5dca43e3a55390784c72871353d27a35ee31a9c16229f)
(br 84
(pk 8 30 0x114eef357b1e1acb7465bf3af8f4c7df84ccb750793b9c884ba03438fe2a9ceb3d5d96eb099f2aaa2d1e9887f4b744631542d17d071f1e2f5968b506622f4911099195c6399e72233a0f41b6b24a1c11baedc8721860bc4222af0f84ccb755f8e842871bde69f359891a63431cf963900c6d7d4d08db9a55e8b528823143535daf365a2d14ddb21c742f5b4f84c943eaf35816bd4a81081e5520c6cef31bb5f6daa996c5355307988ebec316cfe3afccbbb70987d3ff51ce2a3f988e91884ba0f54e5a2227edd3d2535f4d08dfbce5bb5bc805bf57cb0c77690ab46e19ea2af9c8c55fd7468a949ce8a431d4421eb71d09b6911159703abe3ae19e51a69e331cc72d87a3442551d028cebde63fbeb87)
(br 236
(pk 7 24 0x176f75bb1cab10bdefa5d93646f099acea943a9d07b9c54453d4e339710f04b087e3ac42c7668d8bd6a8d6c4545e0fbb3deba7957a827a9a70c4f8d18c1608726b764f54a82f346bdeb08aadf0e5b)
(pk 9 31 0x29a268349d63c266b46de68b5966282a727c3b23e95649d44287638aad61a47a7ca6b55a2d21d76c97621b714efafac96aa7c8b56ef94e85e54a76df9c3291ab9758a698c168d2d8aa23d00fd2ac6907884aa80434aac8f21c6d0e699ea8b56112d0b6cf13b3e9a4168b5f296df2c72ecb54aae746c9a95771283b12c9129b2ea520cf5ddd6108aa8722491348634889cfcabb8f493ee1cc9314f82f4a17aa951d454de24913a9d007748c86b9d41dfe8daa393ef776a77393ac84f22ac75dc751b2adb8651b4900ffa91c21805246f0d705955ce8da517acb7b8e8a88c69f45539e48e2c73656f398d4314e16746f45a4b5da5350e113abe9a4924921d2a2d1bd99f7cc05f392d43dfc15f0ab0c54d67d3a5b059e4f534d5f2e250a7baf5ea2d57a36188e8bc7f323c36afb869f34f4ada3960a5dd63ab123aa7d61087a71bc19eb09ad05c8eaab1c8588726aee41e73d4f23aca8447bb482109fd1787d044a745e9c8de6b7383c75934f20f635168ebaf0eb1bd475f4f84d7a8214a92f739334169aee7df31057ca9051683c9f5dde6c787c54266bd52358923c634f)))))))))
(br 172
(pk 6 19 0x21a0d5e2f3ca3403826b150154be86972130151a9f09f2ee1dc1b1840366b4c8de7b717faf84ca484ab31229ab3d3ae37a2d317d7fcf43e97)
(br 84
(br 180
(br 112
(pk 8 26 0x2bcee36c5414d199e0610a30de32a635f2c74cf2ab9e6b491573d790524e8a44255399ac755e578841553cb00d889d8ce6b2bf6ca2d14cf46d2863ccf02b9d819ab2d051b23869d700e3b208bdf4c7cc28a1b6ec27532b9e031a294cbf473d794d08b5c132db214de74f90f9d90dcfe66e24fbcd18aa62b38dc8ef1e67887e6af3acc032a9e4969cf17a08d27503739080ec0cc9b265ccf2b8e71c1cf910928eb44fb008c5b2b719991574c5a74811c4266d35536e28d145df5aed6e5d5bc658ef61afe58e236bc5e8d9e4ea4a2aa86d7d7365a2d332898908a29e8dede91be56e34abd1b00ff71d28b6748d98bcd169549f3c88dd8c7577469127)
(pk 9 29 0x11c6dddc300b0d44876e29aff72069862a9172aeda278b2899c358662af4f87bc6786cc26b71d0fa31190e0a5c6f5b83baff143b1d80f6da55b948ead9965b7bc44d6af411bc3e525451def1459aec615b87c265246ff7581853f0da246b79aa0a7ae92eaed1d9e2c764cff5c2397b12edb25cd2c703b9daee255533811517f9ff3d154a079fabfdef33ea9a25febdb803cba56587d8e66f609771975787dbd4954f9ebf2bca275cf855ccf27527ce49d1a21b32a81de633844698b4eb334f9e725a24a52bb03c1075eda7e34d11cd0cd53ea690c9f052193f33c7593e764b3c83b4cf48b41ebb9b2132abcc9f622f0069f1d2a09d7be83545a956ff5caafa2b2e1c53d01bea356e5786e94d442a4af3a1d1f798ce1b9235ec330eb1bd247e954d3db9dadd16b9f3acb93e25e93e9d399551aaf01dd9692e7cf64a2adc68bc6f7c8b199b92ee3a3ee727075cf8a1f1bcc4aaaf7d4b9a2e53d2bcabc916894aee71d0acba34e7cec99d5323771332f2abd4cf39b455ba0ff9ce0afbda28b5b61de966ee2f9476482a6aed1a7b7c5a7bcf65))
(br 220
(pk 7 21 0x1ddef14e99099bb89f596cdc5ab07f1c667f7dfab8c1ef8d168fd5f87629d6d12c63a1d6bbd17fed221dc6e6119ec8475f58ac78d15e54f629acc7e463dc30a9792c723e719d7f67a111ee5cc3c3511963b0a83f6e26642cae33eb63828bb063bb3145a4b57f1e1ca993885a221f715d)
(pk 9 27 0x17687c3b90e8c3b502918efd44f9a8ebe40eda4a6929acdbdc5c667087e35d1d716c30d54d51722d5fdecbf25d1ff88f1402cbb7a37b153d18df21f2dbeb8b4afcea3a4eaf25938e2d4ae3b22bff9875518d8ec51bc74f613b17d70f816817e84f24ce4361dfe8727d943d96f6a577f8924a3790e6703ace5565b1cf78718cef07efdc9442db5466b00eec3b95bdd24b2e8de7599cef289d62c6838c87ea6b628c6f9391c6619f8fae770c8d5e277fa343fce00cdb45a75c36d2bb8dae133a5c1375739f5ff085ec748713b2cd6af0b78dcbcbb6a4782131cb4e1dcfb6cea43d78eb078dee7d1ae721dfe4780d563180aae7fa5ce9256f434f99d96ca1f2a3354c1dce5364758a2d80a6a8b5c23abfbde3195d98d5b8cd74ad6d236c54f91b7ce581e7e28b58cefc965d8fa343512e340a671d07ece66db6512bd8aa6ac513ace439ac8ca910bfb94ad6d27c0318596558d358749c7589e4b9c1bc34612939104e3aca865475ae8ca867ee30ca4ef632a776f49f231bd2e38954ae77a1c65ff73)))
(pk 8 25 0x511d1890bcd14b0c26eb0e8770d3053d189699e42f3a93dac333f5380c4f370fba53de719912ef857704b253caae627b843e34bddd222e7bdfe6118d21b911d9569482746f6390442e44b5e1a4bc4b3d6ecacf7d73a344ef1a37078bd45a66fa91c45c2663ad8516ba4e934b711ca7a512c31785dfa3484dcd74b4c9de494c34ddc82af4373a2d085886e214693ec745ae7fa39b6ce827e88eb535759ba4148d7df75f0fde67325c50d15f8ed773c95435c375ba58a9ea34a2fae76a237e93eda5d27d4f099b23a6b490a65ff763c7b94dd62fb9ff0d36b628dd4e8d9b24a0f7f9cc448674e5d32e1c8bf041ee73aa3b2127bb6492f1bc46c1c73588a5cd44aa469898a58e29a0ccf1eebec4db1d3929099ad6d8aff0f95))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4.result
