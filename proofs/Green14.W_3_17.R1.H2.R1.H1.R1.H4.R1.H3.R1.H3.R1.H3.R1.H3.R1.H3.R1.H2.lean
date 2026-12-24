import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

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

private def cellTable : Nat := 0x4001a2000ce7a9e980030c00180f3bcc7a1e5800324002acf1bc5000cb80071c00092001e6779dd3beee4003a60004700018800099d875e001fc759d53b2ea1da74cedba5000513a2e81e073cf0b9c791cd8006b400128e5b95000af392e440031a001f1000fa800131c470ce2b85000fb800779c06fce0b7d000eb80086c00414ddb75000f7372dc4003b0dbb6d0001f36ada1bc6ccdeb64719b1800549b06bce3b5d00053800379ac6ae0016b000f08001a1a869e001b2699a5800259a468cd4b446a9a135ad01cc67e000fd0007333ace40033e00098669998003299865ccdb2d000d580015c0006e00024649918008199063e0022d0011231ac64004460000c62989316c4400420c3b0d0000e8000618460cc2b0500039302c018e5fcc9afc6517d80022c000f8bdaf45f1798004d1785de0018b000ad2eaba1765cccaae5000aa8003a1705be00143000868004c96c5acb6ad45b9698005e4002c8b3acd0004980075400082001e8589612c6b040036cafabc5915d8003695c56cb2ab45a1592e2ac19e55e00079000542aaaa4001f2001a4549512a6a84001f60013c5394d29ea64003460019a5294980068400096000350010480002c00454a1a8451141800864000409fa7c5013d28a9e1464ee001f3000152729c13a4de0005e4d93528e9a4002e099a64521318002ac0029497a5c4c12d29696400122001a84a9298002692849e0012f000dc8000b40042a0020448921246904003d48fa3c4911d8001711c46c92a35000762328c12645e00071000d822a8a4002c489a25000422228840014887a1d000c28001d40036885a15000882128410c41c86a0c4590525682400246000b840901800311003fe00139000771fa7e4001c600077000e7800700f83dc7c9ec3e8f51f67a0fe3ce0015d0005f1e27840034e0011e3b8ed8005b8ec3ae0007b001008007b0e839e00221001091ca72400418719c4398e18000cc00072000230000280005c000206d9b4370d91ba6c0de35c6f9ac380d5800720d434e0006e348d11d2684001c06799c3a8cd1de660f232c81994558c98004dc002f86398d000dd8005b0c430e00176308c118a6040037e001cd000e2800148bc2ec5e9742f8b9800618b82de001722d8b517e5a4000ca0006c2c8b1800648b02be000890003515a560ae2ae001742a8a9800524001e05394d0004f800438a428e00140288a114a500a827c5993d000c08005189c26e001bd000ce1324c4003044b92c2689580027400330499250005a1224809423e001f90001d80006c0044e00216228891164408c21c4690d0002d10a42400088419050001480083c004043f8fc2007d8001607c1ee001dd000178000540000c3b8ed000090ea3a400438398e41e0710f23807a1bc408dd0003380070c0009c358d5000f20d23406c19c368cd000c80ca3240011a000e4188610c63040027e001241785d8003305c16c2f8b42385913a2c40015e0018e15855800284001e4298a41505180058400216001cb000218001404c12e001d01284909a2440035c2388c1384509e2205010e00087000580822040011e001880f83d07e1e40016600081000f1800180380de000540d8350721a03a0ce000d60c831076180420be000c7000ca05a164001760007e0a8298004602809c1584d0005b8005f82408c12845000b48005ec001060003d0000f80000c0001e00008068190360c40043c0b82c0701503a0a4003fc09825000ed022084003f6000620380d01e0601e02c0f81408009800534001780380c020050420202e00c2b80432001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10000010000300200000000000000000000000000000, 0x42169c21c04000000000000000000000000000000) ∧
    ClosedState 279 (0x200000010000300200000000000000000000000000000, 0x10042169421c04000000000000000000000000000000) ∧
    ClosedState 279 (0x4000000010000300200000000000000000000000000000, 0x210042169421c04000000000000000000000000000000) ∧
    ClosedState 279 (0x80000000010000300200000000000000000000000000000, 0x4210042169421c04000000000000000000000000000000) ∧
    ClosedState 279 (0x1000000000014000300200000000000000000000000000000, 0x84210042169421c04000000000000000000000000000000) :=
⟨(br 135
(br 134
(br 156
(pk 7 24 0xee2fff1ba3cbe575ae2a5e9fcde4f85d760bbb93c0eea118497d101f3bff9de57c57effce2e76c48aa967a893d2646971128919140a3c2f5f045bd76931d7ec557e360dab8ae25ffa8e2802ea2f072b0ebfcc554a886cab48259dfa53)
(pk 9 32 0x27b24742efd49aa5b17ad7e1254bf372c4a6a52d45a5ce16062ac961569173aa2ae61d5e6228f0db796bfe2fbf4b15093d4a71239a496737f92494d6e01bff08b9d582169bdb12f4aec99e372786e0646ce5fbfcd6070b8bca68272cfe5ebcc568a1fb456915374b55941038dcd3fb185c798b656ad9722f6dab217afc379ec51f5859bc2e0f86da49f5ffe97e697ca73007cf8eb4bf7789e965927b2cbf6127e31ac03fd636c4d24b3bc75720e1d40ca667d9238e86c7651fd33fcd7c1d4dc0dfac5ff16950125a97c6cd6ff372e98eea177e81c7604e71fb9e4d97bcc02ea063d378a9453d9ccd2c891d0b83ebf396124ea0349bf8d5bf30fd212042c65f03a6c2ef5c53a2fd974e59fcbd450a2f8d56b58e66beb1ba888fe554a6520c584b83ce28370fb2970e203b38a06e078a72e3c5103411731566a45faca094dfb32cbf73152dc8ff3378de961744cd66e125f34b0e9b1b1d4bcbf1797cec25c12b073bfa2ee0e83f07f446fd41508d6061b071cc8d9c1d7711839b69329848574a58b1a37288b6a98ddfbccfe828a4a2f9bced54b257e372fc6ceeb2bb49bf4e64f57))
(br 146
(br 155
(br 133
(pk 9 32 0x3ea58fc2b2ebf2e90cb4d3e76c43dafaf78f65d21b1a361d8eb9512942a76b92e90def63125b83699c3683dd5e731418911f6a3f2bbe1dfec1f3bf8db51edb139bd6464b69b56fd953dacb0ec1c3b5a92e03c6d60ca2240ecf64876aa84b3aa4c9bf19c26e42bebc66fa58f60abe9f874ece628732ea8ae8b4d8b65ba8ae43b075f8ab2d4b5ef631edf5fa83b3fc2823bd45de89b1cba369ce921b7a9adfe16fbc6d3f29db6d14557d65d7a50bc270e28cb8bce65ac385c36a54213b708175bb55c8899ae883e46c9615cef8977bdb54116e8b2c551b6b4beda90dea1b32d72ce7ec870c7a2b5eb5cbd54beb9925cacea2e75cb3d7f362d7b49767c8435d10702f1ecba0e119cebd42e3b50cc30845d84c9e52d46cf68ed28fbf29b6daa68318bd57eb4cb4b1b555311f5a62158f9940e90a0ea8bf33b7dde76b1cc3db57fae523e2d9f8518ea4fac68ba92bb7aa3eb94ed2f2ac8f46dbf3d56ec1b9d8e3a6599c2a7e39ad43ab2c19962adf2672e9d9ce5e9341325212c58ca7dfb35996735b47ecf0a2d36a14bec6779ad1354bd77c8ad11cdaa610ebada358507076e65164851702eb45ecf155296e0794718fa861b7f9b6768925)
(pk 9 32 0x430213ddf2885ec9bf2fcbf3d74b9e5cd5bf594fb1cdb649e42bb4c3a729be04df9b30e3686c4a4c6feab9ffca2ce1f824e1f5947ca2c32e4a0b525e7d548edaa0acbd73d2d4325d8d74bf2d4baf8a2430ab964a4dfe67013aa61df52a7561e93d9e46e18fdb52b14f4c70ce839be07b1dea15f5c4a5ddf82a26cf54b9c5569772c029edfb3d726db0e1b028ae94bf64b3c9446e65b8e7366749848e584b190f070ade4070f65d95fe03e7aff4984941b5607023965a434d9e5ea5f5b407d5b186cdb6b69814a9feed3d8bf73add4984816fbde075dd9e81c073690b6d48d93be4b8927d3c9f5aa4c2a4b8dfb0b5aab570f5bae73f37d2c4f3b411bed566da5d76c75ac9757910b3c04caa573959926b679dea9096ab514bb869339fa8070f4a991f25fb4bf65738abde01a527a4cf64b9be8b4f85f6ead75797d9e15931edea257939d6e91deaa5328a91b62e19e42497eb573abc5bc3ca0c9d72ea6eb3cbe05318c62abe8b396eaf5069bbbe6faa7fcbc2f097ad73444425f5aec1be5248fbfb0f52c141f5797488428385414f636d7fea5f828b41cfc8616a5e12e30bc1d16790935b2709883d7873da2a498702368ea57810a109b62f17))
(br 173
(pk 7 27 0x77005a4a37c8fc6def15e1e0796e253d387bbcc9be563d4fe36c22b1be56ef4a1dc6f6e6a9f5a6c90521ad41b020775a9f488ac058d748d9b63d83e37479d0fe08e75c474f0a2aa93b51e0af739f44a07a08951264ec3d9681dbea2773ea098974bd)
(br 151
(pk 6 23 0x4c829b9288d142136ced74919cb4cb8686079dc975f1ea4cb51e095260ac71510e1189acaa66425bb4b80f3725c4576d64b9ad7c8b77748d904be1ddf96af423ce2f)
(br 165
(br 140
(pk 8 21 0xf4e746c94bea8fd4af51cb12bff19abf21fdd725ddd54aed9e57e90d5e0fbf0ff0e635b87e0a375d91f6a26495cc12a5c2b0e737c8dca53f5dbf874a31be349b3dfe991f94afe540a324a0b30f2fff61585a94053df57c81e7f89585a95098877ec7ebf2bef1831fbe5be41f226545a5cbec72b91d769ba249e51ed15239fbe4da88e7f852c17d6b6a3d63b87e37bc7e2d0a4b52ef8141cf91fc1)
(br 133
(pk 8 21 0x6f98c4a7337c4825aa562c7d6537cdf121505d24337aeec931af8eed5648a6bf6425155ff39fe26f3c53bf0a0a7a7d7c96e6fe35f9e47e8c0f42b1a3b945ba627f3dbe546790e33d4efcf2c3be494bf1288cdaf97f14d9ea95f8fa0ac63dc9415f1fe47c0e16e361dfb3bd04b56ab1dc3ddcd51fa94f698c2ae479073de3f773247ed561ce60a7b4947cd29620afe0f4fd4c8b8215d31244a50abe87f369fb1c5ae30fe09ef64afd8ee97ed3e72cc3ce142fb5b0b72648a9f5a1d16d36710b0870a37977cdf0781c7fbeb1c7ed570f5cb7dfb4103bb9d)
(pk 9 32 0x39c740eafb3ae547c6d73a5c6faf97a99378348faa5924d958889b53cf31cbb1d646d0d685ef1b65e8b1099aa7c9edf63caf0d4892fdd39c5e9d76f54c5ca9a317d439217ac44ba990d75c74f6fcdf17e5f4a0f24f0e24c3aa65e078ddac4b92eb11d3d49b6e1ea1a8f81fd235a5dfe4b21aeba09f5f205a6d4dd39ed344d8c544adb853ff33b1c446e7a1b83cc607ef97fcc4be357e3747aa593c3039fc1b58cc96b22c3bf67d1ea10a7c6a5881ddc5ca5fe7887e66fc4cc937a87d2a67925dd25e2b70cc97761c0e7f43c07d4cbf3d359cccb698aa2607b0ef96589e4ce932877c9e7fbb00b3c5e20d2ef9126d4da86e74e6232b253bd0433c55e77f294dda674fce74b549ac5fc913e56e93cb867fbb0fd68477e55360056dbf6d4b494f2079de4b5304a7a4732a2d8e4bfab243f9b634b5fb415492c6e2b264f0fed31fbde6dcfaec489fe75284b24f94e5b0efd8b5730e95a6d05164b278aea86e5e50ffd204ef32ce9d51b5524ff0f49b8612c38571d36f327e30ac254fb1ac3a6d528b3bc55aa7e39e30e97c1f4b8127bb93ec60e1cc25262b2e6ae398fef26f24a5bb1562db5124810ec132bf62bdf57)))
(pk 9 32 0x18cda5e887329f4ee43c0544552eb96dd847a221d33e9828089282bd71fcaac048af3b02643cdb426e1b96b23d2d698947b1d4253172aa3132d65098a8fcf69cb0a0d5caa2276bcc5aba76d5129969b1e88b1a02bf31d116a98af190bd3bfd8bd6524c2295eb2e19d9cd098c4b4457af8adcb9717caf4203a31aad8cbd32c8af32afac98c3684b8cc7cf5a86ab2515cf6fb6e79358f65cc762157179476a66abb93a3a513df0954816a12dd724b7ec9ebf3999c56223f12dd8744267e12b2e19db19feb4564bab81372815d94f4cc6d33965a2b50b7c6204d8ebb12ed453c25e094bfc74b99dfe72c57373a1ca0a8427747ac8f592da84b0aecf322863557d1604cbd50b6ea96394c4a431759cf60e8d357024b9592f85b5156a97aecbd3e8297487ce1d894339d6359d34b82b1d425373ef40944712a6554ec0b721da12d72da67d2d4571d5eb1dce3d29cf8246e572d1282b1809990967d7e2b9bb19da85ef3eb96db8f457114363a3ca7ea5f8dd84868f3b828488c1)))))
(br 114
(br 155
(pk 8 27 0xe6b505634b94cbfa2575f45944ec5f3697e96931743ba24312c60ecfca98f1cc6bf25bd72bb6a7685ce63f5b56cc97e065fcd947d184cd490d7deb8da17289f4cb8e0e29454b79909ff5d964b25e56267d62b639109e9af4cf39920373ba82d610563afce817190c0f3263219691875deb83f76b6dc34d9e453752647e4b1b2645c75bb0f6565944c75f24b35923f440e17038215905178ee75d97ea69f025f8ba1d97e8d0c6d52a2c447b2ef5c5d21ffa4c2b58bba75247dcb056475a060ee5d108b47f765d8d8e5b6c1b824265fab31841ada3b0a9f5903d4902d29943b93410ae383bc736637cb14360fa6d64866564ad76396a8a0b498fce1fb98e6c60e399f4548e9f635b8d2a64602bb67)
(br 158
(pk 7 27 0x93178c56de5c0736927ab2895afd7497ee9329f628488cbc6264b79117d8aa62d71965d58caade9948ef7915e8b3b575dd1590ca0dfe658f62fd09cb37b09d0ad321d5a95ca646c50e530f3813098259086760905cb1a8a91809969317b1b15ff76412fac9b8eac55db0bba2e18c4b25bd21a7c2eba0acce29bcb129b9c8c6e7d3a80aed9c67f3)
(br 140
(pk 7 28 0xfd5d64c7016c7ce88be59a0b459e4de232f118dcab0e2acbf5292e55fccb17e6eb733e6d1e73c62d447cfebcbf151a969e81edabdfce6312071afe72bb1cfc1bebc7b23d935ec77636055a95fd87634a214a6731fc0d3277c6bb038fc2b67142e7d)
(br 164
(pk 8 37 0xd5e34890580e8d3e6bc6bb29a4c77bf8ef1208f8dc9f035b4b70d5ffe158b7a9767e3ccffc42d7b567b1558ebb4fa09d68b6bf6a1d4b19c0b4595645bda338168583a0656417f8b65ab50f682ae2b8760eab208fe572b7a84fec67afdfed782cfe4b1103bc42032d456143d8b83d82c372acce3f590b8bdab3da5ab5e8e3ab1c1b157da0d9edb73acba9f219d56af6d4142ac1b05a1682217e21c61aa371b7f96ef30190f19bc7afed5f1f92c23e7b564975483e1da2564beacb506cc79f47208b8bb16fa15689cb678bc50e120bf5416771eb5e0f75eba2217d2659c2b01dda08de8eaeba8fa8233ad7ef1c2f71e7)
(pk 9 34 0x3df3e8ca08f64321e74009de76f2c4b54dd01ad1ce6da4d3ea13db8b566722177416a3f5a9f35a854a073a2f6d576842670d6cb56ba2df516be945046ee58b40315c1153fbfc5b26bb1b94c5c5d6ad54158ef3b25c335b8273ae94c09bba41bb039bcfad5e1754bb5e8f238898e2b110e551f0269725a6cd2ee809ccff2c95b5b2437bb2dc827553165d53e7e2ec8f66942407672c88f1f321ec1d9905e0b1554819ce3d2e1717f9ea66bc1e27f3d8eb4aa23f3cfc430f54fa49967168d5b5498bdbd1e99cfaea2fcf45b0b9552edbac9686f3e227961c5ee933dd84b99121fbb87e0a037f8dd84aad60162fcf016751ad080bc19dcaa57ce3a993cea93fba48cee932d47eac171f71dbc6c05475f001c4cfa4c3a56769779ca2e5a863d920ddd88f2f70d375ef50cb8978f178eb439746a9bae196b8e6f7a8b55f3556837055c15256f7d9298dce2c916a24ce7b23e08136382ffb2168b15cab5e41222bb2bfc4fd280a3814578403bbc563)))))
(br 118
(br 155
(pk 7 24 0x13ceab5e65d693c878ec7ef781ecd45b7cebab17f18760987a442e4fe98e8bc4f5f8a256ed8c6d3290f169ecd5d49f40989ed35a8e601d30763917eb2a7fc5bce7f99784c61ad418d6aa7781d36c2b1f63afd68e9f526ff13f3c281916f780c9247af586c2e2f3ff4ec8bf3a4f0d8fdab82278f627ead6e2f85f5a5fa7b9c04bd4af592ec7c6593d2687f045f7957)
(br 173
(pk 7 17 0x2af38ee367cb6f28968194714a1279ed1e0d9d2e8bb07bba4425d47a8cf89ee2b222cbcdb03cec5afa4f974eebd31584a3ea3926482e7d8e1aee6262781ad03e6d3feec2f4556d905fdd6380bb46f279a606bb2b66984fd3c902cec5afa1fcd578417ceea0f5dd7517adb135dca122a92366c1)
(br 125
(pk 7 20 0x3f529ff42a94b85aeb44ed2311309d58e5e51287562f43356cd8f27da63a22de3aa08df9ae587a4d1d5bd52c22acf51bf1d47a2f0ee9714e76783ed31b06c5eae2d08675d59cb1a80b2d3ec5529ab17a3d8a54ef0dbd4aec3be06f34d393678552d8ad8adab9549cc2d2f564aae59eb6df95d8504047b7fc0c031154a3c8ce6df69a88bd261b7fe3)
(br 113
(pk 7 21 0x3637d5cbcb127987b1a225d02c3aea2b8bceaa93965d2f9b6f974215017ce06739d58bab3563a5e88b7836739d82c60bdacc7031b5bd1adcb3e806366f0fd5c5b8a379d03c6fabfa857180505acb3cb56b6acdeea6acae9a2d11839a1f95c14db03deaa932c9a72d8d8b4a6ad0b32bbada975bd7a9f40f38af8d4ea04ce5965aace92e23423af3962573b)
(pk 9 27 0xb45af505eb65c6a639ad964ecb65c6abe3fcf8a32e72c7b32c6aa11e8fcd6868f1c77ac28c3b6f118be1d81ec917eacfa2b69f9744dbd37b3f4c6de3484067517c324fe0fad1682f340996a03751117d7a67f38bd66b9d2e2d8ed422d5fb21de121364e985b2ea551f110265ab86f56173b4d199f1666b9caa7a4265f8f633a009b65a8134599f7e776fac8f4de07699d632301c127d8d9a1b4be754f8450f7aecf3fcd45ebd37a0a4203c50221e73ab86d597db5a16b0e8efeeb8643d16c6d347add5a5a9a6061dd0e08e5dce756b2d409b4c6b43c0850b08fb274f61f96a6583e7382dab2f9be9435f3b7d8ac7046c593a6501150d8eceee7154cf593a76b183ed3f2f7acda73515f17dcb06dd3779eac676fe3bc1f030edcf1339e4269ef4de0f4fd8f8a6997d667cd3596b0f705924f5728935a6c69b03c5f51a24d61258a9963f7fb62bae899af5682d374b14e75725cda03e33fda60f464f379dc06cfa9)))))
(br 102
(br 158
(pk 8 27 0x1843d823fecd4716cfc044fa254eac279fe487bb9172976bd2d47d92fb48af3fc9ecb71132be24a2c9c66313d9ed5a3bedb1f099ff2a5af29b3586fcd6026aceb9237893f3fdab5f94c2f084bcad56c667b2dde613567e6afff9c32f194c742ec690cbe0bd7c758d2d58a229ba437aaa5834d93d2c264be5195516d8f3c9efb54966d137b86756ad9c096bcaf5ae5544fd19012648332db56bd9a4363672a79b566ec93e6229ba42cfa2d81c464db7f8ca3964485a6e96a2da42de88764cc8258ade67df8e5eacbd5098c8d0c4362b1af8965e1567d421ed7c99c521844e87b6598e108d6bd4717c4b17a8e5e9e6d5ab931cb378b82e4b1d75058ef6699b7e3af3b56fd0b80c108e9ba827d3962dae98a2a6716cbd0f6cb2390dc5ce73d0d9)
(pk 9 30 0x478a65ec733cce3f31e643d4f3fba40e36668ea5d33e64c84ccfed63c74d6973b5445f422989378c73759143910ba8b4eab24f509cb5d265ab50bd7513965d23cdde62fc23df9ae2510be644f396062aba97e8644201b8842d54ea2f2870069e02bfc22a99d32363966b0167bfcfff473b14898e5331e67f467fe847cf33fa64c73adf9bcf267e31c4fd095a6f1eda4bfe71e86ce89662b8bd7799bc6a7e86f9d6a1bf34cd3b1e396e7509bc368f6d4cbb273bf53e086e2d4f091ef629f283a6d32a272cc5058dc3c8d847f19fb7e7bd3d1eb565ce6104cca5ac11696c143c14b3f482b734cd7bc5b2fcebd5fec66590c6e05a849ee273b789e541b2f0b46e5cfa6231d0467e69d3b51e224feac243797378d6e7f32aad39ca68423d4ba7cde5f79a18770b14cd3123acb1af4ff4c9cb1e8f6769965d52910809fce2fd1fa09de0585532ce154d7ab091d651ec517))
(br 154
(pk 8 28 0x6312f3088f98f0b1bcec4809da46545b83a0b241352bf73b1c3f0119ab58e3d96af5413ac66f0ff140e538f5d85bfa9e2ec763d8cfd820e547a09377cee15e191f525f35f9a971b3551ef56335e05c306d7c7fc51d9b97e1787ebd715127bf58ee747aeec854bb4f5494d26e72d5046e0607f3ef5ce6075aea2223e240f39af9739dbe3def412f4e236aa4b564bba4f5db866df14be69d3)
(pk 9 32 0x309345fff23b9cffd58dcce6784e982547d409c5298e93eea2f1139627e2cdc4767c6289f87eea515081e46c517ead8ccf767f80b35894fafc6e3a175d9d43f14a7faf379aceec9d58252ea91111f99ff76771d1783e735f97a4dc63587f752fb1404c5c7f2c63f97e6e728b88bed5b3d53d26adf29dc11ff62e48a5375ddf94592fdb86bb3e8e9fcc56f121f97e982e5f930bc6ec949b3c24beff111a9dc2e6f2edd475c69e739acf79dd3e6907f77a6bfa55116d9aa4817643f1d689ac04ba3f9429e0b13ddde6b21ec496714a57349b1fa976025be8e317935a6931f97a71670fc0589510fd1a7c7462cba7cfa777385e759212096fd30bd8a932fb57ea2f9cb5cb25453f8c1d0e7eabaf9129b6493443b4d3ec3a858d6f5b137b56c56714714ba079cb175f80938cbd672b0e6573bf67f0bb34bda63f4f990162f312a511ca7edab9ce66b6bd52f966583f329b7f85c3fc5257cf8b60254b5415970dab299cb2790d84ea07fd)))))))
(br 133
(br 155
(br 146
(br 156
(br 126
(pk 7 28 0x2305ecea592078ed161d7283ecf74be54a11c7ba49497963f906d6b6312f108ab0d8ab25136633165991a2153b3f68db107dd239bd7a5770ab493f6b774b3c0f61677f8846cd4af94b2d751670952164b3ddd179188303deb0d99c97362f8e84acb03c36a77885dea9709154224b9ed89f6b3be516b68384a12bb910bd6c96c53646c63a551f59d627ae2593)
(br 134
(pk 8 24 0x6d455d499684c1f7488e95dcb5ce4b9d8855f225e27798c256e1b7fff91d09296155a7f8b977f97303f444bbf118b75a7792c57ba2d72d664b070fa0ece5499bd47a3ad896ef903e418daa2bf338f966ef1feef212883cff1239839296e8e91a6e95425a57da23c2c7112cf8fa3d1df599612bbc97127cf88b56e3354b0b2af792ceb5b4b104c5fec524ea5cbec97cb0dd549d6fb5166b58f83e1249256d7ade26753)
(pk 9 37 0x7fe32aa8730f7cb2a596c381e588dafdada9b3bca62a56da53f3fd18aa1addc74a6557d7cb7ac77ff9bd123db64a92d67a366294f6b70271f0f0259b3b91bf6657398ea5998d6d61cbca7b4a32ff2a155b9493accae728c9c5fb5b7879abcfdbfc8cff3f2dc570b14e775b7fcb70bbd063b82aca8f69fe3f108f19c8ee3f2dc2dc5e3aa90b9ed46125ce1b319b598e4153be35a58936a6631d3e56163e95f97ec524b77f8eb0b66efb7419e345996a4bbdc8a52f8faaacf788496fc220f425a710e12e961cbe395fb1b9d72f68fcaafa2f0bbd516b696e65ed47745bfdcc3b55232e14bbd59bd6758e8e5e25a1cbe94b7ec2d16b68475cfc3b94d9ada7b4253af54596bc4e6b75a8cc538984b0e397cb6d4924cb7ad6d5c9cc8cf6b39fe13261fb3bded7d7c9cc1cd0e2d3e42ab517fe672aa4d45f52c78954f8546af7d04b394ae65b81c2e5aae7de0452c8bc2779f99c61a91d25077fd620bbcd2ec6f7fcac84a46f90954bdefa533b)))
(br 153
(br 119
(pk 7 25 0x5f22e89ad4917ea70b8431c1815680b4463b12aaa4674a492c2dd2a91f877cdaa3ced4a518978eba7a264b3ada4a0832f29ae8adc6667f94840f31dc8157e2f3b552557c96f87343b09de7915655459e60a3a6751f17836bf8d4e33b29fbf7ef945ef2eb096a7d413dab96163d81ef52a9196ef9091faffc4dfff183a4985de075f7cfa7b4cef5bfcf5554b)
(pk 9 27 0x7b4e2dbb66db7a075f944e87b9e1d2b61ee33b8e4c644a8429ba43ce2c926dbba95e2b6ed0b69f635f077e65ca91b0e8f44ab97fac76e7b97b0bc4ff2afa5b8adae4e62df5441bd47e3df53446d03c3b95f13feda6aac4963e71ef84ab519b38b50737cb11edea7d3bc4a653b8ed66cf157eef236bb72fc11e39e146b28fe4867f31f4a3eec747c3d9cd6af5bc57eff1625d0ac73a51f6211071ed4b25d2f64919b196a7333a0828b659f5639c8f70adf2ab2814debc8ff098c14ee053abf2a2d2abd6dbd485563393ca26b2a51e77ac21e96978ce74a9f92a4fc6d19fb056db71aea5bd2ec79572a56a87efd9efbfb10ef56d93440af7686ca9275cdae9243fe7fa58c9dff17a8e67bcf35adabd443fab6c6674fd17b8fced0a05789c9febf6f96af518af0a7bb1b09ca33abcaa6dfdca518928fca4b3944b52d94414ed7fae5ebef25f18cac7339efb57fac96ef8930619f56c130919b885b3f049efbe84deb49233f5257bda37fddccc704a4e10771849ce946dec9f53e9b2aa263a524dae96c4b15b494c636e5aeee3095973b24ca7da91dff7743))
(br 165
(br 126
(pk 8 26 0x488314920d8c5f21b07e24658ef88fd609a537c3ee967847ef6f8f6e96aa933607c1e7ac240b3677a92db8496ab3ccd8703cb11ed9c4b08a39319d168983ec967adab29f7ec56a454e30ff6ea487e635af7a2c888e9447be6aac43f437746731d1ea6834af2d3317b093951311649623983c1f4d843d57760cc1f885acea4139e725933daccb16e7ec90b9667c2b4afb4ba3d44ddd5b475d23ba1a420fa4c0f2502b7daa6754894a98bd583b9e46b688cfc674b01fab0507)
(br 114
(pk 8 28 0x4d9fe82c3497483aeb6937276ddfb3560f189d34a2acb749b1b24241ed0db52cf3d135b4106bf92e75d72992862dd834e530f3555243a495336152dfe49b3bcfc437cf49ce592d218e53e87c666b7c83867f2b28b6483e5241dfe3f1d737735620cfb4aba5fb1881eff36ddd3997efcaac1aeb9e45520c673a9bad5ae52fbd6cc6d5486e877ed1f6c9d68b26cfcffe926eda639896dc931c99ac254ca54d85)
(br 102
(pk 8 26 0x227ac3ccdaa9cb0610624b55b7057872ce2b6111c8c511f447d1d04c38dce33b91ed0af324d637439e91ed18f34e3f73783e1e15b0f8725ac3c33addf12d26c95326cb404d2dd21258326fc47bc7247d8e7e567b067e5c8aac23f2c4f116a37e5114b67891622589c38974a03e8c47dd1eb0ee96797de37e258f229aaf0f1ec3f9b63975b7297d45b7fab168cb552e5cf4dd16b3f0611cdb6ecfda873eb3c70e4d9ec55bf295ab61dd21f0e4aa175fb6bea678929fbcf107)
(pk 8 25 0x91f07d9e2baa9b0b1f08fac7f8c5a5e2ad2bb87e0e49ff6315907d9936633f156c47d7284907f8f5432b3156954ee730f49c863aee168ab7773b2c0ffe08e5495c6ee6aff8efc3c5ae160fcae39ebf781c2b2732ae56e930ee2f956842138d555b1def64be48e0832fe303dab2a657ef7c075d6d49c8f8dab21bf62af5df98c55a507f8e6cb50fc4b8798efd261fef9941fbefec722acb40f84d549deb5296ae66f998aa4c55bd67b52739b38b53fdbe6d81e0733995c3df5aa96061efbaa5b91996d6d858f8c093f3b94c8df293afd998e95162accefd99497045b9f90df29b74a2c8b7b474d5e1e15f12d1ab72558564e0f8cdcc8bc2eec2c3f4b03ca6671738c1f6781efdbe52725b0838bcb26bff5))))
(br 171
(br 151
(pk 5 12 0x1dac32e5a7d49bfd54d51da154c4a6d81c5b59)
(br 119
(pk 7 26 0xa2c91dbd41f3333bfcff614b7ed26156fd45ea5a32e1416d4d62fc836a974d6f117b6a96842a73b56429aa0f49d7e2d974ae21ceb2d63ac9d3c83e93549ac256d7f94b2eda8c4b69f9b6a73b52125)
(pk 9 29 0x5131c284bfdcebad7128412dfdcb92e7edf5b4ce8982bfd64f2c60ad64badc395e65ba63312f61c551ae92961790b898d60e6d462552d1fb7aee3c8bd8e8f8251fb581dbed56790516d136d9ebb698599cec2dd97f9108789e90c73195549fba43c5b6303edb04ef488f7c65e6aab1555bcc0eb97b99c7e2a77a27ec2947f7c554b19e49bea4a4e88f98f1dd2ff3a6492ca215642de3aa1c7e53108edc3b1274ff9beee7fbcbcfc4830d625e24b842078c721ef2155dc31250c7241f03cce0710d2cc64ecc673c673e6c6da16e303b19258ed07fe5d6463fbb6fe23fde7ba36a4a4bbbaa3eb243d8c48d7e295e36825daa4e2d955ea21f8c2f31f1af0a0bb83e426f5b92959d9231bba0ff85517a4eee894b2264b6219b5bed2d5d207a289ada75bc47b4fc77f70c52c2d7dffa71dd040edb06e845acdb6c49609ff1b461ff0f81e7ae784a8610db7e3e75212909a5c87bbae907c665b7f906a90e90e842188e55910d5c0fbf0a49284b4ab5c773f3c56eb23bfa8edeefb4f712a95052707c77fb5cb62123fc24ff0e67a903c3f4b053c77cbaed)))
(br 180
(br 72
(pk 8 27 0x722ebd16acb953678968d4a1585aa550ed6cee61cf5db702ae90e8887528baf5d2c0f6667a8cd8cfff1249b1fe20d4febb6a21d728261eeff276efc6650e3d0e5549f5f26b4dbfc559963b8f28541088ce42addc0434a0558fdf896588ab1510e2f3bbe46563a531eb61c9da165d03d5446132652a42b6962fdba45585b06079db294832c689466cf9d59454d264d86f2df850295618bfc54173c7cd1157f89049d92825e0ffc720a33fdaa5457e7715615750fe2128ef12853ff0b1db98246174a4a84210f361abefc3d187e3128519919deee11ff05cec2a4bf13f)
(br 83
(pk 7 19 0x1f292487a70ece84ab50f7194e8853e16d41910cf63c3c9254ac92aa7ce338944b7b7458cc664b1cae4b51560a7555b2212ebc93611a75556b14210742df85449fe47eee0aed1fe0a12bf67291910ccf5da9f78f984614bc313fe4ef91fa0b19e49f9736f163ba9)
(br 61
(pk 8 24 0x9bb52cd216728873c81c14299d7e5015375ee731f9de1e1214c32aab34312886ee21dda29dca76caaeebddea73a703c39edcbc2220cf24fa1ed4769e244f4a871544b75d625245592deb96a05769f585bdd52b401fc54557561e63b73aeaa73090ea1d5780f20ce75e9c2a9db5d08553f2151db1bdc14729b10e07aeb9da5316bcba4eed5bcc66484a94494a5d5bdc5e5882a4cf51092d4a3148572158d520f8419633607b11f1df63e258922d658ed3cc49526dab9302a6ffc218d641ae52c4a745d290a4c6b1221ca5ff6aced5b49478910719bfc0ff20a8939198e9f24a7e52c431a95b41f6c5ce2a7e7fc6b12b903a9ddc84278eadee2f10b533dfe48621785b6a7b821dfeaf)
(br 204
(pk 9 30 0x5131ad4cb2d70f2b241f0a5fa4c26c7ca5d55d258581546da16a1751f257d2941082a5992d2bb924be598ee4632a1e6e9425aab3b9c414fc0a092a63162147a042131a0d1605465ccd0605f17cb5b4ab1458766a8751d76aad526589e59bb1f3bafd859f4e40e1da05b5d72be5263f3e943a2c0e9a0cb5b532d2c0a2bbe3b934182109648d646541f26833adb92c4b0704ac5ab11fc80864c76a72828f36b6491a4d36a55b4070a8b2da0a934581f1b87943844861745a4e881566af663f03a2d6d74b6209a525f73566fac40ef15f9996ed49ee8ca6b9079f246bf54ae4f74b512a44a542502cb8fcfa50e5bbce07fda0e8b63d2fd18bc2936079287a7e53b54cdff931d499276aa57212e162a4b4dd6496adf2f1389f9a1edd31ed50b0e81488ab3b058a5918896a5a0f9961420ce1e8d0b5294df20420789550e7eea45292bb88eda05bf459738c4b2a1532dd2c3a6d7eb91dc2c2505072493dfe5c9ca511dfb0e239b02f894aeef96299abdf249278b2c9b051f4a92c50e9ca6dd8c858eafc14247247270392e766b67edfff)
(pk 7 24 0x36f2e3bf68b5ed93ae1df104a77abc0f151dabaf732ce74b9e877e49ba721296c3a4393745f4e3eddbb5b739c4b57578b6daa4e21d4a5af1237fd488e7cf91c3cf7a74e52c4c7f204c43a2e6e9dc8b560f65df2f26ddc5adb55a10b87bbadf335f8abc15ea7aa39ba3a5a2da953e7d2e9e5271704ac69cae1e7d1512e7d2d4947e7b20eb6653b667b53a4877a9745b43)))))
(br 169
(pk 7 22 0x1b7a2715eb9555aa5ae1ec70c545756ba307554eb31f36fd26a83c66235bf8a5c2aad44447e2976dde423df02d15cac45be1c312311ef83a6c7bc75ad8ed6c3ab54f83e2ab4b9b75a25770728e4f3eb82a917751f19ce422f22ab4d81d727771c5b70fa91b795edf748f5dd1628b6fbcbb4d570f49dfef582862ba51b90287c0e53125362ed53)
(br 185
(pk 9 26 0x2d66ced7f99cf1df03af47c3884ae2ffe4b15c82bc5be4579e9be768dd2e5531bff38319f1d2e37d6a7d1502dc8dac749dac46f5c4a530abdf60d375c578a5537cf481bca8f7cb14bb1d2715757bd63688d9d262519f065374adc1068dbebf7741c447d4a769368db71577cce78e0caebae775be2af4af6dc7b6729744a7a237974d5797e4dbc83c15f149c7e2c5da9763bb85a9149afcba0af12b9629bcf37c8c56cd6cf64a5d275caabc3391557b3ca646cc9396ac74b8eddc25930fd27e27abe4467e0e31e7c2b6cd2e070b44df052f28daff19f54cc4755e6dced2ed1f1f4a8d567dd066dfe45dcf1ff276b319571daee49d55e3b6ff880bba0ccee4f15c95cad9720a471ec76f7128f40778b333b1949d6a3c855ba229abcbef4f5dfe670508ef886c42a3e3d0ababb71551c0f0addae769e211c657422f249d6249e26233b39)
(pk 9 33 0x3e45543362c396266d6251f8c455fe0f8ab7f2ee25783ff2ed9b6c9057758749cd827a42295eee9b6e92b67c8b51e857abd0c76eddeb23ba7c40f03e11f17cd48edcf30ef149983df23b6ea63b67a1ad271533a182adaedcbd11d5e8618dbad0e442aadb6e5b1eb9550c431bab941f15b78b7aa28cee83d1bd66dbf9b24f393bba4dbe2ad1339ebcb917d26c120be7ea79853b688bd5e2ed2216dcf1a93d6620794b9e21d13fd1df83d220f91d7e5a9d6f11acfd6d3397e140fafffce1fbe28b5b3b8f50db7632f12df5c22b755425f54991855b1870fa426b76ddd7e07b6f394764b87a25317a8639e8999d26b5cb4c928f1c97116f62c2fc8b6edf26c1f53679ddda4bd49d392449a9f6c3da2112b66d91cf93e7ae7c9176cdb299620a431376d67387f578a7ea467a5064b8f5eaf16d497227d5515517b7790880967df7fbc445da6f688ed169f3e4a6b95d27f9299c1424762a9103ddb6de5c8d9eba07387829e25aeeeed33a881ecf25c7acf6dd69181fb94baf539))))))))
(br 134
(br 174
(pk 9 33 0x337122bc8d45f69a5859adb2cb56996e8b3391cb5ee12251d3859a49f1d1a494777ca34d2516ccf7d5583ef96658e2ce3499e94559b22c753e25d31a70e44fc444cb767bf2a2dc42d174a7591d7e67b743248d9e13eeb92a9b2167ca616467276afc062acce252396a14a26707196617a6b418ad96bbb44615aa34dab652fcb128ab2396e83fe1a40e0794e8c173aea93e52ab3d99248d37e5fcf84a548e0ee9c5882cdde1de4a2bb104acc925496c4ab2d74609f9623f101fd3ff2e541390abd651922bcba0dcfb6a073da8991d9c6677b93e54a67031eb389ea099559924be584a929b3ad1647789e20667119a4eef12aa5f72d72319dca23b38942949699a47444e9345040bee1571187928f10a16ef095ee0654b78ef15670a8959a3b67fd56be80f96b9cbbafc3b87c9477ee86d7684a83f419e833fedaf9612bbca615125a87372f103e0e055b3a5d17b0e9f113157d16cdf2daf788e56da27c818cd54239cafc5428b5238291fbe1)
(br 156
(pk 8 28 0x3b63aeaf3b6aa5f8b8ee8db56bc11f6d6d06ea5f2caad0448d9aa54ec51997dae230889739e9fb391832a7712492452b37b4c2be549558a7b5b52d4b741f58225f717aced03cb1093b752f92df3c3be7bf65495730758472d7bd6c523714b0a96fe23eafdaf6f1a59f723328df83817bf1f7e572b74ee461f32c0f8ee0f9cd697d6bbd736ce22d2f53a5c5f3926c8dbca917119e9d5eb72e5f15fbe4ed96e77fc1f6a4de2aa330b125b17c8ecf9f16bccb629503fb8793a2246dabd762b5eb9738741cc56f2d1eb3ccb67)
(pk 9 30 0x3892ef76bca9c707c0e4728aeb09cd7c5ba98242866569c67e261639c96253fc9bc8c2537a9deb7cbed98e31c25857cde44f135f6d212c4a6f90483c12ce2f9d69f03cf2f1298adaea6c5b83a2c42d1ad018b6edc6d03c5f796bc711c6dadb8ec830967d8e666b2c51646edbe45d3dcf0958ca579dcf2457bba33f36d57cdb78a7debb7a1730bb412ce6f2a32fb6537c9748c0686049dd6aa5f3fe5bacf16adc7661ff5ca2c8e089b2a1ca32a8cd6e2305092ce0310c44941f31c7d5a5a97c1f01955dc54f6e9ccf5898ff21c957fc45b312ae5f2492037fc110427b78466a6363dca3ee17bcbb77cb3bd920b9ca9572053681cbb97d3ecda4153bb3a73ed821d96b3865d179a420fb25729b5d06d664da353b0667249736c461e150a24846169215d50e28b77947115399767d50e75b24761ba17a267250a9aea4693ba0ff853b4bfd4a5a92c956b91a095572d899ca777f902aee4682ff66b759ea52833acceb97cb5eb71dc0ca78a412d1de720781c06cf7880f45fe769c5aa6fbf)))
(br 126
(br 153
(br 112
(pk 5 22 0x37ce7f6b0b32deb5292d36589a592711abc7b63417481e5a9de0acf)
(pk 9 27 0x1833c8ed3d319ad6475464f28b106ed99286735a7686ed116c84de330f56d39f2b762bd6e659778fd9269249179c54a1b4a9534436db43743b1377185ad25b256228efbe762e91dac1ae50dd44c6d4dd6497745e1b1c9625f5383c5aa874b985f999614599d0d90cde4922f0dd0bea4a9db8b739134caef7752916e6516712e729633078aa323caa3e3f756c4621edea5872a7623390c92517bd2a534b6ae85ab6b696bc4c924ea374b0ed88fee50eecf06638e83df23e707be21e285b523651549340f5f3e69cde0e7c9c45103aabd832fb33aa70d99c9254b9e16949c2c88fbab6d88f2fcac7a2369ed13948635e3d349ae8e2e3292970a9196b8c6d39538925da44c8d9eb137851527d1eb1a2d2118b3f130d8836c420cca74de187bbfe4f9629b4deb4cde3f6c41c21b15ef92dd72b6290b5855e637bbb487ca559a4cb65992d4a4a3b5521da5a77399d1cd4b163346b2de7777a1d53838e4556345894e6ed9dd2a1dd363ac90f3b54a6f692a9a26bced33894e2f56f54e4398def76ced28edd4e7310e8b1ccb8463d74b0e7d2ad11c9daa75d1746c5a16ab519798c735a2f0ab5af99a7c9d1ea5ccdda96d62131adaed0ead4ca3896a8d045b650cdae789))
(br 174
(br 83
(pk 7 24 0x3da55bb8eff2a933adaa508305a25b8eef92c4ce07974b70d896c526f11dce4672974da5f070ee8b2dd98a99d4acb057c5f2067c8692395e759e56d73aec530f5aeeec1ba536a26d9da7e19c74b1de9b61291d9a33b8ed162d5aa940658954f79e836db1e71407f32200c8e3854ee24c5088597163832887cf12d62d487406722c5dbdb)
(br 55
(pk 8 26 0xba8c675a9d41698dac1947141f1d929a4395af026f541614584ab53de63275ebb0aa9eb179e8cf14f78eb14b107c56cf5fe59a4761cface44a3eee9f255040f556cf95d69e4846b5628b52234ef4395db0e953acc1c5bd7791e4444d5abe47b6dcfa838e649b7393381e12db07439587221b44ba5b178b259ad6c7b3acf26da1081ec75f31db761a90ab7866f128e695047d6e809e16396a82861af7cc9771a59d04699316ac5d2a903847c5831dd7c0f0cf9224124a367897dd207aa40cc2c60fd635919751745996e909354a524a81ed883e9b198cddd6d1d9d6153ac76c653677d15281e6f2528850cc15ad7d87227e203f3)
(br 69
(pk 7 24 0x76c07c0e8d365e146469659799cb12e9f5dba254af88c1edea4ca976952ed893cdb6f964926c9096f3b6cd95e65b258ea3ef317d163251b94c7ce50ee467d75c227afbd1281fdd1dbb958ef22b65cade571dcf2a3ec73bd2667053ccae0b45da49e0c76bb6ba392f9d)
(pk 9 25 0xa1ddc3ff33da7684915675adaf94584b0b1983e5f748ab5b4eb113b4bca36be42537f681f83e8d545d65b1df69ceb9d7f2079dd833257c46cc36bb45fa21abd16b69884cc4ef87eef08ebbd4cd9c66d211e1667348ab4d1e60f81e9f66c95abceb09156472519c6747264b99e9e4f8b5a2cdeb6a8fa4c158a4663979e2363b4de740a76919be5c7aea448867686c75eb39152ed458f547ddd1579e436c518b2eebde876ad1fa2c9345e29e2de1be2fe42349849fbabcd225018d2ef5b41cb164ba6bacf9a3e2d5b1191caf79df8e4466df5119d480c8d9c62b2495f25579d5b4f9933e59c2275893162cf9467c89706510a0981f3cf7d13458b6a27858b6a54a6fbeb87a2c89bece099308b78935aa38a09f59e2066285b7422112f4fbba096f6f4ec1dadaee1addd9b0e393480dbe0a9328a7f14757ca2eaf10dda3b0dd0511788e4123f465f5d26d44a24a51976ccb33b0b4984901e995))))
(br 188
(pk 8 22 0x155f2210aeadac41bd6773368888518541e2bb383633569176db179962973b73deb8864af913e5e76dae051516adce2472bb7cb526ad723759ab231ded2714d95c4a07962b5cdef951931742dd0e570f4daf5f1929cf69b19a935a57358ce9f6e1b5c4f917e0c3fd78ae4d5bae1e036876bc54674feb0dfe64d8235eb74daee514153b257c6d41c7e0b9f8a3bc7b3e91c36f52b81e431a496c8174423c8a8d9ea0f6aced8b054be1751f79ad412baca9ce247459daa2b5db737919d)
(br 195
(pk 8 26 0x8dbff6e2a4289b2422aa19c6cda93317a54e32891ef335a1f2d7b7a2c9093e58a792bd39fb447c367e51de57460945aa950a87785f267019d04a883c12c539a4ccc54aaf5539deb27d1dfade21d11cbcaebe1921b46cce91339b6f34bba47ab25103e2b2481e4bb176e6f5e41f01c77e45ac263928af9e25f0dbba674e7c86def61d4575dd23d398ad81cf2273c1b2a99c5abeb5f563c7096aabc756b84be59eed)
(pk 8 31 0x28fad168e56134b6ed78eb7a251b22c48e545e63dc640999d2e0ebf7b5e4486232d6caaf30b8134b9947b55e10d9963e39555e174706c1e1de1e3cd16448b1736cfca5bb8c99585af219168e1b54e28fa7586c74d489a72a41766447cdb79b194ba9d6eb147a3a129ddf95eb88f87b0b08c9917e2d780f4c5a43768ed1974d2ea73ac7486cd6f24dbe0a3d379daa3ab04b1526ae1d30bb5ab3b01d953c9d32bcdeb887178451c0f20ced07da755f90e9de8dab2dd5b4ca04deaf3178ec8ceda9197643a11553c7cced596bd5297ed8762ef7853a5c896ab5263b1785d67142fcba26457813329f4395db0b91bde6dcda76a1874791221efab81abce83143b15eb6eb3cbed590c11f6bced23915e253e56a838403caed2a8bd08552b75be7d34c43b14b57bf098719598b71)))))
(br 114
(br 115
(pk 8 26 0x1497ed9ffb739bd3fa6f97ac09f3ca3a6a9739f694c6b42d7a38cd5e3598f4ca80ed389904c2c571a73f6f69042703a9f54c6622b91c7549b2cca9151daf79bd9a742b1654bbc8228b5d4be46b4337b31a58db1758c45bdb4417109e9cd37b4662fb5b9c628b5b75423b3b2245132c1c70ef34adcfbfe590adffbf6062ddcc1737aca09d984c9d32d5cee1ec758fa8b62a71b4a7a487cd30c4742a25b167b14cfff4d83e52fc85a8d5e6f3eafad03e0f8d8ea71f5ed3fc66c3cd245b356e52bfcab31b109a7db19a768f98f6a62fecfb4fb8ec3048213d9048efff3b3f)
(br 119
(pk 9 37 0x19241abf090cfaa4bd64b39a8b55994925af2eafd65ab5396ed505bfdaccca7faf296aa76499c221fb5375133325b25aa3b7e54388851603499dff69ad92ba10c3ed58ea4d447f8609375847d2ad1e6c77ae52fdfad7199fb5e69af28bf9f41a9fb4826d2d5ab5397e65c90cc6ec8cd1d211eb671b549459f42ea93bcc7f3133d66f2dc6e8cd8f62041baf1db441bf030d30482d597c55addb15b75482960d99b193ec5a2b2a7573598e4c54c12fad751d71abcef2383f0fb36a92cb73587ed5aabd6c19a74eb293ffa52fc4ddfc1fd8c3c69947e0987b5ea7443fe6b6492ce65b97f443d4e521967d621e0c5bb3a4f9c5fcd8c59b632fff9d836ff2fb1841679bf10e387b612abd60dff25f54913c6aaf3cbd6cdaf1f964be5f99f192496ff697fb12d75fea86ed28ef5a90ada6aff9ac96730189cde8270ade333bfe943ffd8c74754e6e71e7052c76c71219e097c6d3344deb49ada7320e4851834ad21da704f64fb7f652a38edd5965879c73d2aca26932587c0620d28fd374e69309ff2d1db1c28c6f5b1d65a6ccd6b686e92d84e6031da4c9241e02e35939bb612ee841e39c43f13827fd2103d360331)
(br 151
(pk 5 24 0x362a759cdfe5afd9f305214dd4d8360f20d3bd736d2e675d6982bba6f2f8eddb)
(br 107
(pk 8 24 0x18cb573b4cce418fd6b86c3a874a51f939b1a4d16e722b6a925aa73da6a99d6da9319d98fe4a87e636656ca4ff8a92afd9ed45acbe505a6e767a42ff0dadc5f3983ca2b10ab78378e6dc5f2afdbfd6d53aca426f0ebfd9a8b7ecbe7ec87b737c11383f163e7f4b8cb7593259cf5c1867a55d638e60f02e7953fe3b1ebc63e9fa2ca886f92c5528b7f96eb6b54aeb23bcd0fd04cf4e1c58df58e5a5bb34ae3b39d11bd8e73052e9e444862bfb6906d3f0c7b55f2b8ee881e6f7cac9886f13ad7678f38c863107)
(br 75
(pk 5 15 0x18e17ea71a0b3d985d2e5d0d8e8f4375dbdbdf8a3290acb54966b73b79ccb14980c1f)
(br 109
(pk 5 15 0x2763afdd25a8ed8c62e7775a6793799d9ea7)
(br 158
(pk 5 12 0x7c9745e176782a4233e6c89fe69df950fd7d640631)
(pk 9 32 0x1065b5a46d4580d9ef3bf35b62e704504e2430ba923b4a6f593b4f94f6841dfaa4b47ec72a66cf34857e1759b5c676d565ce8987e91f9b7980c4ecc627da35bed60c6d3eb9f4ca936019534d394a9b63c997e33d2adca51fb252ce64d9040cd3aa151e706a465c732cd35b8397559241e720d386af4718ff82fc1bf238ab66be427358c5e6c72d4d99e11c94d9e4cb628ab7c9af1a26157c856fc86f5ac9059483fb44cd65a5398bcc559969b77b55b133d9ced4ba9deb2f9967163bcc890c632fb3a9d9ed332d8e32d6e107f685c55c4cc78a7dad28f28ca5f6369b6a4732d8ed56b33d7ed5a90a9d3075c272ed2b15f265b6ad58b0ab52568c2cc2d6e4ffbe95c3d8eb5c24afc3e339608eb4d6b9f42ebf3cbcccd430eaf9056a7d8ffb1a4b70869f6d5ab8c41a2df2d644f3def5242e6de9c21afa1376def539d7eca854be33e35707ba5086a4bd42ebf3dc12db23187ced5484e792d1d3eb55b1d65aa9b7c95dfb7bc47a7316620df95de66b6396e2a5a9b6c455b552ca509f9ce63098ac6d6632189e0a7cc6be3bd685391665f5d72d472943d13d90878d8af26141588cfcc67e710cc42d1))))))))
(br 102
(pk 9 27 0x122f2a3392d4e27686d3c89dde56785ba204f44492d7093fe3a4e5847b7e511cd927c5b642e3d0d92c0980caaff530aa8afc3e60dbc63ff8f48af6103f7e5a99d2ea2715ae6fd587cab4f5ccaff5cb84e2c7a23d10f0ae50f7558e17538887b7e1bed8742d1dfefa2270bdae613f0365d533884e884a251f786c27cf07b139dece3bdceb2ed9954e3f21622298dbd71deb5d7967d4a2bf26e9fb3dea65827393ff9cce84c5afebfbd8e716a8265f1de5890c5a8c5cd1f65bc58e3bd4c23b50fc432f8f688559c9a4c4279df8d2f94a623ff0836708cbe69a267cf0e545e7872891f8b319996cf113381e3318f3c6a77edcef7b1d6b9948c4b79fe713b52e5f019ef53d598c9e6cf76cdb0d8c668956f19a47228b19432f90b2c9e89c71249e9378478c92d4c516781c738cba4db2f9bcc654ed71efa243379b5c7026f53da3bcfd67f61cff83f9b7ca31d15cbfcdec7c39b103c582612c99d2ea2cf5ae17115d4712ebe4b87e2497466719ca9116d0845f2c6fcc582f1104ea98a6ed0b896676f5917f56e73b)
(br 170
(pk 6 25 0x7130b4fb684dabed86ce247594f90c274980c5e79458b7b530fbd8e2d7d33954e6d78de76df)
(br 98
(pk 9 30 0x13443115936a04c7d1162969c544efd33fcb59667ed8cbb1f09236a7bfd8ff3da7e76e78e39a7fe3b5446f17cb3c275ca8875dc77694d19e9a67f781397f346ae6d1f2dc0f5299406026f6b0b4fd4c2234d3397dea77ae98a1b63abc108ce431f30627ea57ad53e6b5cc5d32973c3f125aa34b2d8316f1361cc56b7710cbfb51eba9ff3fe6c0613606c38361d71e913b56baa446866962b4ce47ac779f96ea569bb8d6f34db240f62a32e88e8f8ee1d73276af1a304699a6d2a3eda86cb9f1829a23df0db9abcd6432e8c5ea20c3496ed32f917ac273f7fb62cf28ae75608bdbec2f1080c1c18a42a57da4d5ae5bc14d8fcf20781c79a25f2317b7c721f17c9b3e11a942496eb5e0bed4f8fc9acf8c7ce306c2e5be9bc42124f9d520b4d854cbe9f1d31b38e457a2552d76aef907f6b37e062c73917ce9db8ccef9539518a1f74d10bd734e6e98bfb0f7832e9aadfb5a7efabc3aff031dac65a6f63974622ad961eccbf30fde7ab04ca3b9fe74c645be5ac715fcdab4d317deda95584562c22672f57ae0fb15f22fdae070ab38f7198efd4ec75947)
(pk 8 32 0x3a862d975ea74ded56f4389f9158fae4d31dfff18b6f525f0be42f0f9a744f963774ae3966b38dfdb1dfe5992976588e2e1f87718496bd85f2dabb675bd7049785ccb5ca8b57c4b5c738a6362ae9db1c3f5ba8b5a147ffced3430b5fc66752a2f7d7e0fd9a7d16d164736d84248a7cf23d3797d929b76dfe170d96edf6396c99a669df819fef15d7498ce3f6f1c52cf1033e6fca9ed96e0f8f4ee097cd14585e72c72e9e4272196b7dda06f5f4e78a2dea5d238b623ab))))))))
(br 151
(br 161
(pk 9 28 0x2e8f11eb7a6b4f89abaaa29fbf09cee588baa6537caaa9113cb6adb8f64d396fa59d78e5a7cbadef51bd269536f1eed96ec7388ba7a4509fdc07a155709cb6a9c4ca7d37b5ef5b9309144d13aebba5444ddb90b73cd8144df7243cef54706f2afb70bd64730f39d64d0ab96b20f23cba079cdaa670181ce24b1cf84c2aa149e7881e216e5975375cede453b3fc89bfae49e44f7ce226a390b5129e2833788facbfe516b03c769af7135bcf75b93c8b0444dfe6f54ae5e72988a0f2503df77abfc0f16e9a22a9b37d60c28a7ae7eaf22154bdc3d07b1a9ba07c180ad5f16354ae92eb5ef703d3e438e91ea4ce5a3c2b8aff66bfaa5aa073581ff68cdf710e778b6d7a0b9d924d1fb39ef0ab3f93d78aa58d37bb68f32888b6525740edf0199c0a3d7acce36aa5aa03499d77222e4937ea15d79a5f24d02a99aa7e07855f5544f99c274992e26736487fcdc4d92695cbf2a92380d8d1742a3c0e3f251b)
(pk 9 33 0xa057a96a2b5e477bb1cde6fe6ac99cbd1bcec8fd306f145d9f635443b37c37d242f89cf8e5a1b7ed3d6f1660ddf877ee5f8ee897f2e510db38379d95577a43b9f2f4c20f3ba7bcfe98b5044e47e287605e7b208857aa92de935af4f9681e5e8e5c15091d8ad33d25f351815c21b4db4dee675ca94d69f3f934897fd207d48145445b952b7cce472f59ac68ed8a3d37bdc555d774f2c537b963f7a8b66d8f51ea16f9690ccd8ef10ef4c42c6c2706f347a85b20d9eeba8a34f157a8c69a39fed89ac2977fa6cf71fb093d1e46db9bd74e7e90b7bd137d4f7456fb1c61457a995161123f77c8d883ceb41b3d055493e8fdf2f52168adbcf9eb64bd0ba3f7f9bcef1478fbe684d3c79d47d21235ae4f74b7ac54ba6cef4e4c26a8cb9140bbebe0163dea5551f6f40f1f89cbe110aadf2d399fd19e583e7610f59a6c220be211de8b5343d2d8265459afb25f03c6c5fcd1bf140a673b16e9a987a7c9fe4d525f3e5bc0f113b2eeb347adead77fb4ced4bb14e23b515325))
(br 159
(br 119
(pk 7 30 0x20a5d3e5ab0ac85c8e79c9ccea70a1a4fe4c3bc2d2815cc272dcc29e2581907fd160164f9fe3649948ec74149cceb2175392831c6833627fcd65981fb4f4b34b067f5399c2f487a4af36f31c2e27b1a353dc8de25d3127f369a4d5c2fb3498c4ce3b2ba68250b79b3fd3585db3fe3e091d6d5937ba69c590a624f15c5c259f6684a0b2718e620b8c6ca7df)
(br 161
(br 115
(pk 8 29 0x2e93d27b1f18e78ada922af44c276ab2475b2b0fb8fcb73bc44365a9c48ea52dd16a791d84e327127a4ab94911c2b6ec9c272d422bd1c50b13d5c55949c27b447a536950faa3dedd52b0b553672deb04f5dbcd531666384e5a96ba54a473bdaa5b95c769a33d9888adb549a823bd884af769b086cde3135b556d6484e062397a82c683ef926b54271f8384da4ada279a5f68a9bd8ed6f5612d42b7af1f9de33a56aef9eedf18ada5ab629b635ead7b0924b3c4a3f0396e4715e947693b55cc42cbd0396a15576484e3d84abad78c5aa4d4163b34763f6fd109a5435c9d9b56e4d3ff)
(pk 8 35 0x50079e91f150af4934aa57a4e0a26c7b620f894f4f712e12f8e835b4e6fe672863fb1da4ef7cf0c4a99c7218e1156cf9406ba052b66782f6e0c574fc077e50627b8c84d9b42c8f44d04a498ada124961d82cef39c85520ba9f4d7f1fb19f9095f3745210957424b899e006bb9eaaf157be5b0695e8981662a93685b3bca2620323e387e2b91ccdfd275b8b44e54ff83b39854980f1a2eba5bc0a339b154fba49aa93984fbce785b491116d75528f2dbd3ee41ff1b19ecc2a8f3b6a96e9389abd3884f724f82a2d93850aa3be49bff03952cc7e3630b37c80daf4d9897a151b4ec49dee547e66899c41f6791d7c1566aea29e0bf853cde7b8f5feb93bcdedba896afe3311a53dcdfaf37ac95949bfdf2476dd449abddf))
(br 113
(pk 7 24 0x33d1b1a08fccaff051faa572760fdcb66954af2ddfe4b0da696b1c7a6780c7a4b33c875496ea2621dab844624a05574ed9a255f141894d24b7c8c67c2511fb8ecae8f4ba88f6c869f77f86c4a2e0bdc22d4f3bd4a8d520f96ec94169be44a037f85cbea2699393ededf)
(br 103
(pk 7 24 0x288cc76151cddce5c9d8dbe8f668f4b2ba6d8b709646c6682c13141c6c284cb5d25b98dcb21b1dbd1e9bc15f5988c3ee3d268c4ee6f5e837443f1c78ce9224e9f3bd30fecbfe5c3306d5b8aedfddd21b42ae4b5cedfe2e8c4a5f)
(br 114
(pk 5 24 0xba8a9213bbbe5059b35fec6485b18edb163414573154a42074fa6de66f)
(br 207
(pk 8 31 0x517455a654ba23912d40b1fae5eaee6fcf82b1a938b80a2f1e13b18a3ef9a19e6c124ffe15c5e423dd7a1b1f81d3ec69cc0b3395c173cf749cf47b84eeeff6f82d93783be31edeacc970a5a67ff8f4bd6685d65be90a7cc4338a995058760dbd529ded88e5a6694d10455a69f4677c204c9725b625732ad49bb930c9c0b217c814fde631379d81718b183d48469b5aec7216717fb0ed88fd216348e3699d726960c1f1c8502a5ca81cee23f92b8f7a4065f)
(pk 9 30 0xdb3516fbfc77b2615e85ae9eff07e4e67268fc8e2587b26e6fb8477c6f073ce5785b8d7489850cd7a692d239de82c7153963f0399dbe4d1ee898c773d6d71b5b31e110ea516ea8eeef6bce28b32b1a5e92cba44c4612e65c970a8f33bcd7a3d91c9a073098b7e927b975ea82737fb547ec648985513bc63e42eca32ca4eae378858511a4ef712c299c77f318910380cecf701bba2b844f75acd2e033bce608ecccb4f37cad2572ee4b02f7dd3d98ad1149698aa2ddcdf2701cbd3f6a8ba93850fc0ea20a767ba4e3b8f1dffc5c1c93ddc66d30de6d1d727776162a89a31ae47e4209e7a24f491db1b1a143f072ba578e51897ff03bba2603e917ad3152dc0b7bb1a84cba731f934ff3cdff9a25f0a7994ba449388fdd46c99c7bb3258380c61c6142d3d396d6d16716bcbaa3e656349621cc69b40e623fc89de3d9cb634960a8f513299c0a9a84c15e125497989a0e316f406ee9d95f3d522ea8b0b635520adf66af80b57b2f2709f4465f49d99436b2f316a6233076fa328918b82e2488c463bff03bba125456406df09c3631f90678d18eccec702a681ccab2f3018c424e789746ae5f9f)))))))
(br 171
(br 161
(br 115
(pk 9 23 0xf4bd49c9a31aed573965cebc93b788a6f5a7ba3b1c790eb652db696d5d613e8abcb6b789f4f0d974f764b62252b643d098489edecf6b25ee3ae21e67c26c7b2328baed571749a620f25ceeb7888fc9e7604707fbdb45d5e935af3e866dff719b7cab1a7b91018449fa9250ba878d84535ac6bc213daf7a6793dbe3f1c51cbd6d47acd09feeaf6466fb9e2cc5ab699e84ec91d725b51584bd2ce393c1e22fe10f426ba6b72e72ddd1f67cec621d9e44389f2ede5dd3666f22d334aab5b54f7b221d9a357dd5cb2ef24e4533251ac0c9a2a2a89c4dd2a2552a4e47b68c43ebf889db1e93c3c5e8ec7de1e7890eeeb3445570aff9c3c943dc710f2af3baed49cc76f3dc4e7488ebd5f2d64fa036f8d654ef396475ba129d825791eb6222b68ecfe039388a12be8ec2593bda04b27455a49f5e2d5e9be2f5989c4f6f26b1d0b)
(pk 9 31 0x1553e0fac8f73f473dd6887668b67b82bdc7e77b628ab974bc4e2475517e10a93e485131b3bd6527eed883c3ffbbfc8ec25a956a4615a47d79ee7b8bc96c7026cd5b4b53bd73beff11429d3345545d5088aa7443b345b3c91d26d7af44f05b7f2a3fc9b78ba498cc2a8a3642cb52d5ae72d3c8ed88e9c64e7b93d131e276fb951cea5b13349cbd571f584b4de07b5ed53131c2a5bb1af74525b626923a4e156f3892b243f0bc551b0aa4b4c2507b55af7b87f69bdc43b0b1c5b6699a4e3649c830fe360f24ecd252a7b8c45e938951c453a7107fee938e9c40eae5ee78622533c2b54bda216b7c795d1b04e2a8d5557d01eb46c5a978fa6203cb68a0552a164fb88f71b0fc2888bce231470fdbe47d7854f75a66315708a36ff3e88bee139c4c7472507fc70395ceff71e8aebab92167bad4550a13b4d844aff189d01e7b9d34b1c8e795e8c699cef336c5ceb81e3f0b6e6138fe4a15a52dc37eede24c20eb1d267685df6d5ead33ca4ed795c0f597f9bc4aa66b6ee9956af026d0e5703c255d21eda96a9ba3dac8babd5167bd4748e2f0755c9e72d14fa71299d867bfae8ec50e42cb45d2a2d222b62eb7aa415cdc76991c274d))
(br 158
(pk 0 0 0x0)
(br 145
(pk 8 27 0x2b8bd9ae5fdee2af07f5517a85144572d058d1e04f4daa0a67638f549ce9944ac76dc2567938f6b68fcc7043aae8f0943a7efeb90471988258293b798f3dbe12ff8d799ca8f631b27c6cf2f4179a1fce8977a2b84a62361b72b27157540f16c5e3be316b099fb12c16fa89058c4a62bc3752174a8b6207a137f32bba5ea2845c62d8bc5527339bc28af64593f128abf672cc6bd6bd1e6f411dd312128bd33229f456d7f3ec70563417bacbc44e43)
(br 156
(pk 5 17 0x4e1fdf7878954a848afc9e363cd95aec65ea4ca68a72d2e4d)
(br 120
(pk 5 8 0x5a82fe3329ab99ce94d7e9305c94b97a47)
(br 90
(pk 8 26 0x639d6354a716bc482974cade9e5e24f0bb8c83579fa4cce4b788f627c48cfb7630eb6e457e8f3247beeb5b169f64fdf34f2653e96bd76a651ea4dfdeec396ec65f95ad8ea108fe7dc73dca1c7df616094b5fa298d26bf32927ee93a7812b57ec97b9f58cfe141ff196a2a94865fa7b25adb35aa2d994c424fb73c93daa12917767c77c902cbabf32ae4175e366dd1c2dd6bc4aa5bd789c4ba793ac9feec693874c4caae6304572fd9ad8749d92367d1fd52b6b1a939da3dbbb7abf45511153c3bbe6538b5e47c22b8258d3a710527b09e65c2b8917995849e0a5d3caf46311cd3ddfcca0a971d6f)
(br 80
(pk 6 19 0x3e83d853a532341c4ccb5b4d629ed7197f933ca33f96026c74b0748cf29b6f968a393adea65258878203c9c31936bd9a363b99cb88abd)
(br 119
(pk 7 24 0x626f97a09bef507cc4c93a033499f1a42656384b6f9be4bbf456161469571158608475e6abe8d8df1d411bfd81b0b64314704b8dbc31078276603f8cce4f5bac7389bd04979a18af527)
(pk 9 33 0x19e596307494d26259a56397a650c574254b10f7c49b72f3f7040f146a4d67d1fa283ba2876cafd5cce667d63b3553bd0515d3c13e2c27937813ee64a2813f704e310fc4cf7f6107cd2037f88b277736b85807048591c96632c89381361ce6ff776aa2b0b221d435f83ecc450a64c4c132108b7911b443b5b617aafd13072473c96908bd426516c7b3bc3322a7dbf8c09a42fda85aa2d90ce9960f91d65af311aaf76490b013fea4bd5ee8a229891083eeeb35f92c887b913f25e38efbd486a43ee309d1ec2ccb07d7e6734bfd2125b7f3477637b99a255cfb4cb5b564ba67e0c8b1d4974992d2219d2ce34decd773f8740cce3ad64e61d450ef8dfb399f4fecd2259d795d048e7e898ff210e8383e4b075fc2afc940287c67f929cd1587c933b5e03349ef9a0722db92c7e0a0751497be7312e352131b9e313791c778209572a64ed67b86e8075fddfcebc5927bd4a4e6b3783c31929fbc5ee939be4cb2314992d9a939dd9e9e3636e51f1438f6d799496627d334e85a553b47a714f2bb9f4967af19289051160b093cf20397)))))))))
(br 175
(br 145
(pk 7 25 0x54a0f38b6f11ea858e8b112f4fef5219cb612eb18240edf4db1d424339666ce07fa6e9ff5f8b63fde32bf1b9d164b854164b45aea8425ed81e826599cec0b644122b23d1545a7cce3619d3ed54596a7d6bc3d0592bd4f5825eb9de2a1088d93567340586305be4499bc5439af52196b086e4e02b1bb6766596eb2664ff88c7c1bb947a33c9c0f46f7)
(br 174
(pk 5 18 0x33bdc0f7896ac927ba78165d1b0fd4c14b41b8276a5c75a63b)
(br 177
(pk 7 25 0x1112710b35be7554f02c4a3d624cdbe7df7076252a66f777024ecfae749fed127ee93adc153b1f79cb527b5c3dc1168fd047b73ff8b47b73bed418f0f63f4f16c9d55b13c599fc939ead702cb713af044a8f7bbed03d394699d9b7f73e82608297327c18052a9e691f9cc0f03b6266091b26b7d9e9c1b73e399a6abf3d6c73a66a3)
(pk 9 30 0x484a7a8bafc1722c0b2a472726968311ad1d6657d209f6c8ba56c138589fdd2cdb48b9f05c564fee5c81e7edf2554f9315290a6caaf581e9f6625532e44f827f24fee4d616bcd7b2c0b1f954858942b067ac79521262363282f271510e2d9f49849da8f3ee99057a2abda6c733b7de20af52d16ec9d4b83dfb9db343d937ce9a5363ff70380de24f1387b33259e411f0262d9557444124b02622779542b1df5fe7ba68ba9fc23de9ba5baaa27fd75ba2763827b3ee21c3af24996da6ff5a1565a5509daa073496a09caa442a976c2b492e9adea0ba08dbbb0bfcce0a4a0fa249655038fd36937ab0a3cb564a0bc567dcf74f69ebc0a858df3bfb9742f295b69ad26f13fb5e5a22293ef8485bfc9abd09b054c6b2ebfc42f258d038d614f93684647cfe9315b01c4fff3f8c7dd295f52b5c2b1e335393d38138914eb7776fafde2c734e091829a6532345a4c4486bf4ba78f4675d0941649c5cfe4d50f38f12a0947ef7ee8932ced7399c96196699fbdca8b69e532e9d8fa2a6be4e535fbfd1e55cd))))
(br 158
(pk 0 0 0x0)
(br 177
(pk 4 13 0xe8daca895ced5ae35388bc469ee1ec763)
(br 165
(pk 9 31 0x1ea8a13c1f03e4554fdc111409fa9651c453ac70b8bf4593853a4635231d156e5c82ce74102f095c4d8c445e7e963998488a152726ec1252a5340f88a24f374aac21b5e487b9ce83ee1e8c271c3c5cba9e11fbb8793e261148b878e890e88f879a93f831833ab920a2a924fc72921c8b93421fdb2d420ce4452aa7bbbb7117fc3689dcec7a90e8228fd65ab2f74f9c3fb6ff1a9395084238e0f84ea9c9770d54657c69e4b701aebb24d29b337c9be7e4d6705cf78b461e763b585199fbd633bf4596e550fd5c4fd323833b9e6d751ec72509fcef57ad3e3a8b2dc8e73ea95cc425c6634982c2213d69e4ef5091c7b14297eaa51d21b1cfcfe31fd49b23c66573b7d7ecc55a712ff633cff0824fedf44c74c76b1834bf153852974c3503c31fd50b7a873a61e44fe5ea91f5d766bf45a4d6d7ad923f0ffa66d1e5298829ac24951463824fb8c949a4fcd0e914bf67330ba9cb77eda6226cce65d4992c068f64829288a264ea62af73d)
(pk 8 35 0x534bb4d3ed79a7ce4b1549c15eeb2c6aa40ed775fa291828bace3939d349783ceee9e48ced2d479d673bb995656d358749abf3e8148a67026072a95c244ab6f3ae8960abd02a9585af258e49a666222b9cae4b5b4ca0a4d18ef68896ff16c9a033cc95832dc2577611ccf88a558cdb9e807ee417399c06f57b807c698857e677fada0360ce9db3d39e424b5ca6c9a0ebb9f77c0598e69e6df150b42a3cb71c8af391f88736af38abdd053c532f4313875a6613f0e92a4ed7bd5aa75acd39849b26798ffa7e732c960778bb6715fb1d1e0a4f6fa09b6b231236a8abdcbacd226993504aef7152350b349ec6fe17)))))))))
(br 136
(br 151
(pk 9 32 0x458bf8a9f36de28f4581e8cd322673b0452d17267ba98022b3bb97ab0b7ac894e2235a119dcda8fb7a7bd391c1535ae45b7f8ee9cb59237e986e5e69a311c988cfa5d536682256ea1faf4a7d521f382f156d48672d425f3e888af0a282f9cb21cba9ced4dbc444edeebf499c44a7523914284fbde5a92d4a2b450a850f6eb6ad38f115d3a5c9ed65a22d96bd9a0fcaf9ce7030569cfe0a5a229b928fe7fb566cea4f5329c02a725059303f8ff9c946d534b9acb2861387f26c77cb114ad9a5882a313f4c02de235f8897e4a2b018fad26503ce602c236e3f92e680ce647279552fb8d8fa9f119cced7e8b1ff34bd3c725642be729f09e28a5112e55ce8cb5484b1349cf64dea725119cc1cc2a7030fc8a3bb93097a7b4066b1db54471daa88ff86fc5615a23d3770ac7ba9deb335f5eac2557c8db9c8aa22db930ba94ee61faf5fc936906d0c5e4f591d83ff72d29a9c04d6a539acb0e29449e45613bc0455d2079dcd26f591399c66fbb9c36b2a509cbd0306dee3bbf1159aa735e7e3b370479bcec6e073e773a918767e7361112d2f74c3ed0a3c7a5d2184e1b016166857cea7ffbb)
(br 159
(br 158
(pk 8 27 0x318f72297018471bb6e21fcdd0ba4e8b3df4c858098f2fa6d04b532ac90d374c6ef0abdd2c43551b7a72e094fb9647d394c2ede1745d1ca7f547e34d258a953742e9f0121647b7806ee31c7b55c580764b25b1ddacf7530fcee77d38175d4710b7b9789f0bc5ba9163f3ab5ea709159bf4c47651dd0323096329fadd8432fa6ebba551acba7d4e1716d3614a23788fdb38bfc291e2d9c5bd23e31bd1fa62e91318ac9ceda4fea0300ddcd512cfd4cbb1ec147cedfa4a65dba8a6ba67c587eee0303fbf980adb27b24b0b1a988fa3dfb396f32d4ca7366b48fec6c58f54b6bc8c87fef0d27ec6a9ce58d5dea502cd9af6f25cbd374d7bd40a44962da163bd165de336c962d8bd960511e3073d754127fff35e22a702d11b94c0cbb7731)
(br 134
(pk 8 36 0x1723c2ede712a9f1ffba7327b5456ff1bf4cf7fd8566c1725165bddc7737bac17278522c2e442a45fbf986a776329761c9e3d2ad7a0b7b5496d88ad1339b248c2a159e153711178ea7485f311cdd113cef723bbcc0c25239bcee031b216595da9b184a2cb78296bde6bfdca8546c83fb1bee4eeb88f725770b94cb9035d91f346ab8b1286cca5abfce1b7955aad3216c6834a515291c5a3677c23f9c51ec2f539b0b5aeb9338084a8e823b81828ff44a61ba7)
(br 126
(pk 9 33 0x3b6226937a7ca0d2ef31ef2ab425e1e23659fe55abdc3cbfaf329c4e1eeb0d2060846de657986dde04bb8953ea2bb458df245a1b7ad4a2d994e265850e7768e2a9d62e8ba2abbb098b76c9e56b04b893cb64775db29648ffca84c8b519f2ec13177b7472ecbb2f36ea4bb1b0aaee9245849dd2ea4b78126dc91708c8e6ddddeb171136c248c2c5dd436656ab1edaf2c9949536f3632b53cc24fe251fa983d9bde671774464eb1aa6ea3daafd65a1b632657f94b53d69247ed7a091f1d8c6d87cba470ba926b770ababe592354793c6e390472a7e361240e5a9bcf68092ac9771feec361ca377996c2c1e9d6ec8b6f6493d2c3bacb7d10546e6c1b22ca25b4a9fbfb1916b7649169e072b0df543bcaac8dc369f4db5592070308e8d4424779ec2e683ad1d36fe21d4a391781cbe5d090068e73092d584d6077737d384b09252988b4b05c968b3da7e61efe092b6b5c2b85996d522dcc4bad42916a2a50ba9cd6c95aed5770562da42b4922c2e46bb53b25de051fcd93c125a460e1567788ad7053e502d128e1623072eddc8b690958e0ab51a694a2e671c60e34e7e0761646a20563e36494c2549348a716a5029b93daa65c131)
(pk 8 34 0x51479ac19a407046e1b7da7f0963863fb0aa532955ea41b29f0f65ab2de03146142409add1abdeb047b3bc1c4eab753615681379bd47bc752a7cfd1637951bddca6144313d36f192cc73669cd14c0c12ee16a4bc7ac9d62de6b7bf65556799bc54eec976c27199a17f19c47b2e12316d5ef4f8e50fd6a59fd90b104d46ecf33bde9f8b3d8ef4af50a224a5034d81cd26764e33ac31776ab227ab28147d608fa37fa6ceecf4fcbbbb8c547da147e1b373daf1080e459534b3cef7a9dcb7259ed12033554c1abcfd6b55bf665c7119592b4c0392e1168de4a04036129a39647e9f52dd8027701a926b298c568b8a49df043120bb92955a602bb15a7))))
(br 163
(br 115
(pk 8 34 0x6fbb2b5280c2e5ab3ce67696efe3f1569ba711dfe215c604cd21f9d9fb5a8fe2ec2a509eb5eec0cbca3be421db2fdc2bb91cc36d3615cb58a1bb2d7fcc7aa1db342e031f8778cb53fd7f76c2a39205695bd8d2dc1f7ecb1511832ae690afc3beb0aeaae4d2fb4fe030eb2780eefdc2bcf9383b1d2d5d82acae683e22397276987f8c731761f75cbfcb5dac49843b74d858e138fcba6f2a3dbd69cf738b19fb2b2d095e82dfdd8ef52d4ca75a94d2b242d16ef35b1b25721a64ec23da9ce2cb1695c11a672c270ab7ada0bacb342763fbbfc4a849b33e4ea34e24f8d6aa842e58b3d46260aa7c2e24cf1cb834ea17f1a5659a3d96a9d8d51294ff24d50300dee64d1bf04e3250ed0fe8e128ad476ed4a2865bad75cb54de5e9cc7603e7)
(br 145
(pk 7 22 0x78a2fdda6f95094c44063fff9178c5ab8b5402c772433b08e3804b582635e99c3b0a04e1734615d5097a035aebf63bdc239e06f2ab5cb2f4e27b5fb0188bfeec7f65987d61b3ff19fff26361530e94f564e49c712af91ec2763bde1d5a82b54058ca20f52bdc949fe7)
(pk 9 32 0x31ca132b1d650b22bcf5397167a9d6f6f42a2e1ff161ca9baf78f6570b3d26532d42a24f65bcc7f7512ab4d847e30964ad44a8b9673c1d1b9b1ef0be38adfc0af19324ea6c6cd5a2d0bc13bb4e5e9c449d8c93e9a09b63b37856daf0615b37a7d4f75c789fb0f28a9cff37b0f8b4844bc3f81218064e241230f7f178aa5afc1249f4d8d16a282690dfa676bf4999f1a32cff2b67ae544cefdac4437fd29a6539503121669745e6d86c863d32b1d64b4a85cb53997ac2227f4101a783f02a6355bfba41f09ddd3e5021b2e9bc444bc68ef61e9b1de57f68bde24f388e2595a0fdcb2d5932c9e7b218cbd309ff63fe6a4e3b539adc31bb96a16985ddd5d7110f50c5ec68044e3f8d93ca81506d6badfb7fbf0eb1bcb4fdfcd64f28b9b48b4bd0b8b4ff08256454569b34afc76a7a531b082ea702a538b4c9ea635844fd361b32c56f581e59731cfc493a9f08fe3f6928c846941f3c53e4c0de352115b499ad858dc6da59f2aebb24bba2f528081fbdd87fb231b8c7ff72a176138a9c9401957ad054a1fc982aa207bfc9e3d7f16b2c4ac2aba158d84f7fafcae6c2ba56d48b5a996512524e247f278184b0493a9e12f42baa3be7)))
(br 145
(pk 8 43 0xe549c7b4f97abe0a0351f5c96a672ea5c15d78f6b6e31565d2d4db2518a2ce2157735f3e1ed3eb4f6ae4968f6797a631298cc4e25e9621425ff1209358fcefe21e9b86f35ea2fd9334bc8e4317d1404639dc8a5fddce2fe1093b9d72c27a7398804b5eac748faeba264623c7b3e4b7746dbf00bfbb667636f4447f5d03d143f9fe784b043f3ff887feeb236a2e18480d825a4973564ef52a7cbd0173b0b787a754c2e60892380bdc8ae71790dcb0d74d76063699766bfd36b25ebc463e21ddd64921b792eba6dbde69cfa8fb7aed99cf66498b49ccb739c48ebf7a92fee7be7914c65e37d09d85f1fb7ac22ab946277178f41d229a54adeaf92a7c490d9ef95da5c36376980dee27)
(br 169
(pk 5 21 0x61637750a2bd59af70f2eec6078dde2b5362dbb111d69a4e3b2991ce586d16e7)
(br 170
(pk 5 16 0x6bcad8e506de3b4e59ffb6cd6a8de3b3d87aba2dbde476d542c21b)
(br 158
(pk 5 14 0x37856fd34d9c48ef51caa85ebb9ffa6c65b7238e7b63f98bde2da851e53)
(br 173
(pk 6 31 0xc6897fcadee7eee4b3999dbc542b9a7bd24cdbf1be7c2b0780727b0e4b484d6c9498dfdc6c55b901105d2791b80fbdd9c46f030ad3836144e3e911891671c2939fca64539647)
(pk 9 39 0x565b8ba2489425cf2a12b4a8953e242c250701954369f9427412d61fff97a54eabb8074a4bedd734e5a0e87ea70fcf6bebf10e8b5542037c9a572ff772165a9c516472f5273979a637246e93116ec5387ea7072299b7e790da4e2b78bfd166b64bbae4fef95081e72e081ec8a7e12b2933380dfef903d276a894f54c3dd4cbd01a4e2b128873b8b75dd42b970d8d64909c8ff94bf74b767c0e77574734e8bc20e1ef2c71ebbbd4a6bea17bc8591d1ec2b92d4bd411dd8514884a459b18d3ab6be5aa8b4db257e931b9acf2ff01ae54a8f61017886c578c470a1fccb3bca6d89cc7aa2bf274bbe56eb6a7b54a3d90b019451c723f03ae5ef6bc27012d4bd25a6d1e2ba7d31dd3c0f7343f278b6691e96a94cadaa09c4bdf732ddd726739bfde293318096ab3f5f9964f77329cfdcbd52bc4e2868f3c92cd6020ac24569a335eff7b81eac8dfdde2c922b7d1195296abb4132c0e9b0f6732d4aa6b7f8fc82743db96c2d33dc4b2777a70ff2742c93a58ef5329d7a098b2796b1b78396c28f115ba5df70fd14569ce2095a3ead5ef09719eea70a53ea9ee86238d85f1b4f4597a534131)))))))))
(br 140
(br 155
(br 171
(br 121
(pk 7 19 0x8c9edf11917888cc551d8ec2d18b50ce1eee1131f0cddc25c3f3616a9da092572d4f1e7ee2aef2163b45fb5c60831213b1d852cc606ff1fe418dbb6c23fe76bb8cd3cb5d2c6dabc1072cfd3dfe033b19e5709dc36123b3bf)
(br 115
(pk 9 29 0x7f8fa64e4a95454939891abd7ec732db13ff54efc61fa3852e37795496c4487fa32a265b54d6c75a98b4eb24af12798ccf3f2ddad8f67d7fb1c12ad047ccedc66aaf6a4331b6efa79453182f3efed2ee1a298f14df23e1c339b6a8a7d31d11ed37494e5bc4b7087df31f6958eb25ab75ad9ed51f7782d8bcf27b4b73e8f6daad4aeca5298e2f4b9df8ce5a39527da70fd8a72d3d98a53f3d756e4ff0c6db61227695d8a6f3c98e5cca3db327b5f04457f84baa7610719f84eff5fae4e593d4ad231b55981831f6baa7598eb9de7d789a4ae42c5b6bc8e6f62bd71ef813d123b545ec77fa69e22292b254937b1c9a3c98409d24d0e8e6f0da65e1e3c9ecfa82ccedb4827df0255b8f8a10d8a09a78de74778bc7734ed9a43a7b2832d70f30fa84b4a5277c3de29eb75827d784b6d0cd6f888ecb27e3f7)
(pk 8 31 0x63119493af0bc6228533013f53b447bf259de2a5e2321f7daf143b34fa5182115ee8fb6775e6a251c3999a45486243cc2acdf96c2f3cf1e28df14d3e43d5c6ae513dd98fc66aea76f1142fc25a4d23b5ec70964a9cd22bfe6bd87931cb057ba785e37dfba214549e061ea5e5a3dbb6c73da0ab52fcaeed9965b88d1c536d8f78c6c6fcdb22845055a91e7ca93690fccc64536df4a297d78ae96a77b849284b12df8a914d2760b77c4463efd13b4bd3caff410537d2c8617fa8b64d611edaf3e9be2a75995645b21bb63d935af5735ec2470ffdda4472579)))
(br 226
(br 153
(pk 7 27 0x7ce316d849e8a178d974fa178bb15af3796ec5b1c55e65d6f4eb76d3eb49ed79f5eb19b8612de452d407093a168ba2c5b8c6ff51785f8e379d3e77c7c9b4bcb8311b2ddca904a5ddba25170c4390f76ee56497aec65a93dbd60cca3db5e2d4d2df8acf2a46fdc0625f6e1169cab45c36c6452d47e4d6bd845b3e9c86f3a45a759)
(br 159
(pk 8 30 0x3bbbacc674584970d82b4b7fdc0a9627956c19ebb7b554eff0198ecc89b63f216ff6873addd6b6656106af222ad8450e65019b626ffb62d568797187856bd4e4b388f610ba3e0aff27a4ddd3cc1d4eb422f9231b1bd5c38646d21244aee953bbadf515d823df1c5b7ab0bfc5c4f8b6170736cecf32a111978c36c90b9746af6ab5e571db62ff15051dcfc064a7b8b7198c898e2c5ba99ee4a7bbbb08ec5b7fb3dea5e2ea0d9)
(br 165
(pk 7 30 0x114452d3966df174ab49b643ccfdb96ec7788cfba4b459d6456d4f17301cfcf1e917a6d26279184963bec1fbb5e4115573d6062ba0962c21726b5efb6fcbf259689fee4d7480cd2573d68c23f6a6c7da73be17777546d45e68cad0774b24bca4b08bbcb1234db54062d8519e8c94c92a6f9)
(br 192
(pk 6 22 0x39e188947ce872dff33792cca179527cb58e5dcf66fb80d7e7aec25d2d4725f5e3cc14db0191cbb8df439d52bb6a4f3dc5d64f7a7)
(br 169
(pk 7 23 0x38e4b17bc74b7dcf7822394542149a7d74da8f7075da92c4b44554bb4073b116fc5aae2dce514c394949f36f525aee1f8a7849a75969b6eeb878eb1ced3577fd7c73e71387e3bded6cdb27f6e2d994255a972b92e769327fd70b872452b8edbe5aba6f8510e534684c07a759)
(pk 9 33 0x319c3773dc66c2ed8ecae0a4b12f0ce1b1084b6d3287ffe2a330316d7edea7590e8b54fb5b639c49e65662a252291cbf21cc7b73b4c644221db76a9da6a9dbbb09ddbe4b53987b620adebf6a9418cfdc439c48a256dc8f2ed56b2441d6f6d9ee03aede4b6872d7f71d9c65c8e57283328aa9d346dc8af459dac2c9594b98d3eeec72b8a94cea9d6836d7fb7f93da133b7b522dad9c4ca3a2dbdea72d61c54fabf05173dc6d969c57ee1e5a9c3f54554e3b639da976d4895d099c8b531faef12992fdd3bb8e2290e1260dbc9a0fadeff2919418748b33ac96d6cc28a6dafd166538b1c667797823b9c8ee6d96ece510edb91dad9957ec722f0f319ec4bbbacd5b6c43971a10b1c54ae395a04e31c8b62522138b1c8a8fe56ab2bbc68f8465ef8767a136d53eb3e612a9c54ae6dac91cb75e2fc89c379841d101b7cb57eb28e62115788c9da2b603bdfe5924dbbc7ba84c9e7bd39194cdb5d))))))
(br 83
(br 237
(pk 7 24 0x1d571d0e52f25154981f187a14227e1df1fb97e43a1302f394fe35d6bc227ca2aa4f3ea03175f30493edbcd642fc5028b6098eee7b9c815169c62b315055122a788cf20f495eef96c47e8a333a9378bcc9654df9ee0e7be29345414062710f7749ed50e786279e89e065719a35288a5e22df9367e63c57489407f91b)
(br 248
(pk 9 35 0xb28ac66b0d8f424a4d8732c8d364f616e62f5ba42c45617acb53e894292c0727a3827ccef64bc425611eb8d658a72d6af7bf543a07774ed2e8772289c450ccd76dcb0d8c1a2bc55b6e9f2e9e450f8cf59cb6d54e16b8ddc658da38361f1dfd4c563731da071dff787dc452f3dd858d72f58bc4a1422e127acd28152d9815ee7631436cd8c8ab97adf2a51eb54ba4b822296919de4f410391c9603b3ff0cd09b5592dfe8a30a28509c8236f1095fff26ab991c7611b339d964df9fb0eec2cca0ce282c92583e567ef6873badf702a162f538ecc2ef7fb484f20b568e354bed2591c76f520d3ac818f59eb4512e33963ba78ecb73bcd24b595718d8a335ab24cb2eb0b230da4de2a509f71e95daa1edfa9d727ba596eff1d84e2f4d31950b1f5ca29de7d0abf58f545d57cb32cb73896b8cf58f54e5a1b82691ccc19a4ed3891c74f5c6793b98f62c2f35ae6b6e5b31cb4b35b11cd26d872595f708a33d54139aff18ec96ae152d0339)
(br 259
(pk 9 30 0x3cdf2c2397c36295c66464ab20ee901c3e3968a0389c4354bc9da2e95e9cf71cb4f07c54ed3ce1d4a30a2978fc430e9cb62b48bc548c834e4504366252279151faca9c5e2ac8d1cf3588e5a7a968845632d5c310c8b30198c498e109077ab24636f14c65e4f538448b8433471c6f3663bf772ddc5723bc58736cf4224f66acb96432d454b146df7f310c4e62a5ae406ff0ec1539cdf2571b68a3e54e8e4a0ea5094f413a30441cb576c9a2a95e9f3b5447b872c978ff191c3096290d72464b20ff80c9af93988c945e415707748fc7a36234f9da3a72c7ea9119f27a0d9797458d1593888ae5aa48b26fc3f0c290a7a88e5bbfb872dded706de47e2f6a98cee72d5c3d82cc3f3b10599eeee12796bc763f691a45e3b0dba441950869e8c237e3de3a4327fba9c9ad78bd723b2b8387a1b178ecae435f9ee8d2cc930b3ff10718184f664b66a9ccab5dfed79e47e4d16d845e2a2739)
(pk 9 30 0x1b7183ea566d562a4dfe7b928ec3b04962a0ac25d22a9c3ac6ce56d58a0e1d1398a5e31bb91584274982a083e8ceea78dbcf8e598fa8f84e5711c264f390fa5770f43d65dd7a9347607278a82aabc8e03410edc6750c3963313a192c54f769788e583919752bc7e472d10c0fdd0507c72c27632f16e280cff82a708b776343d3c03fb9a476653e69ca5c239606477bd9ca13f0e108c5c7632e8e5a79e62729da4f7c3ba4439b23788a8bc960a827a174bc7a3a22c92c851ca0df81da2ff5939839ef4e7bd15872c53619ac83a1a94c9bf4af061f707669b6a934e62af17f82a4c37519da1397e453d3e4fc2dbf1d9354ec25e39613bdd3c450e98d0c8d92691cb4f1cb7353b37dc7e34ff84312f12d48daa21e9e76bf114bc064f92c755ce43bae597786f7944f45e3fc5c64451c3279cfbba5e295e3f150fd5c5abdd2c079b0e5eed26d7ba6a81b5e2501c8a154a22896fc07f91b))))
(br 72
(br 237
(pk 8 27 0x1fbe57e76aa4ba5f81d4962465d6c45eda91077187be67b0fdbc45f566018d9099460850728a076d4c25e6f308d91c96c7ff1d87254c29e3ba08b8175e0db04153452e12bd38bf58aa447dd299d67953974de4f8db5e471d85c064a41b21293479ac4746d35b540f07db16d496cd4ec9398294c9e2a70c5fdc7ba9ddcb11db25d29b6c544960af34fbfc588185c5715266f4ff2317a881f6e84cf1331f8a96af23eb0bfd8ce4a6c503d76b17dc0ec29e631e851981dbc45a71daa5b203ebc0627)
(br 248
(pk 8 30 0x319f47a1ca03c17cb1565bb54e6f54999647090ba72d9b7e6f4f59538fa238edb3c745b10bdde829b7cfb91a09de72cebc6e1a4ca6f164849daa7216c2a57cacb54e6d234a58c64a54f73b09e0e7b54ad51e91ccae189564f5455701fbfff1ab4447ee9a045431f541b311f708897457914ce57aeb57a9da77b3c62957e21dc3db527bc42e77a2e13188afbfe11c531dc833453c8f4df8dee2ada1e0814391f1b36909782f51ee357033c677b8fb95cb74d7730e4d1e90b3ad64ca4739677bd4f681c273e96e69156731d85d31b96cc54669e21ed441f78d9b513fb8cf3463826581c438bce59a4e63bc2330aa2ff9eac2963ebde3b7bea897c6d570d4e1759319d3963b25ab9c81c42c112e33bd7211d5329f48ef9672d6496a709dfe3b1503)
(pk 9 29 0x11a2be4a64a032ebc4762285bf115c4c6ae5b92c8ed79a4de16a5766bfcb732daf3491cf4769e173457e930d8ff1bfcdf04249a63797b823a33f2680c275f85143c66f39644d6e3df186d18d22438e32f6136bea13906cbc57ecc5bff9ccb222d79b6033da2dcfc170f8ece6bf2528dc85afba592ef525ab8380ef7238bc8a3da7074fa6f230927aabfdcb55c8884a3d90b5f87b12338276dc46708483aab91f5145af88bf198ccdcb0948aae0fb2e335ae307ccaa76ab48f5c60f818c68a65ff18c496a6593d4eff412bebc0f6cfdd643d8ead42472f5ec92bbd4ef0ba9cf764a9c2e9e8e3323a090b2bbc5725bafdeaa74d035a3678dd207094fde2107d72031564d097fc82ef789a5afc2ee095148ea7096bdee02a29c4248ea77ba79513c77bdecc9abf6a80c72d5dfe2d4093f1eb8fd6acd1ced1567788af3b485b86deb6abf711ea8bef199155c45d5c610d6a691f9967790b3ad4e38911e8ec2eb2ff3291608f72a42d64b55c9e54e1b2bebcff094b1fe453c9945efd9cb66471d87e570845c62739)))
(br 112
(pk 5 22 0xe49e5a0b8dfb459de63c47cb52b924b1e0b092dfe2f09d4e72cc64b833068e3b)
(br 61
(pk 9 28 0x3683b56aa3e84d4e75fec72d37bbbccc33e0ad3e294f5279a998cb1bf2fcbf11f15962979be5893f7e363c8ee443684ce4bf3b6f3c66b32e88b1114f0145e793b8f2cc55fe1e92a29bfeea92c8d8f2f9073df143bc853c70fdc666d0266b5fae5bcf13dd3ce445a71385f2616a783bea8ee5078d992c3d0a78894bce1ecb3193c1c2f12ff04824148e2f665fdcaa709f24f2a27829b6ed8141c6d14c270f05c704f10942777a702b1a68823ba68b54574e33ea6c0e4b188fa2ff9a4453b39028b6c7f7c6d598a8ec8eff2b7c365abd43a09a9c1396bc9a4eda8337914a62a936c44e4f3d06a507d0476da91ce62d7ae87ef1789e1789f34155b8a2c7c55e69b3983e82cd6d3acd38c279f41332e11dc5534df332785028e58ea6c96733bc8a2928af3992db5138ef845bfab31dd3403b3690ed38e5b14bc1254f7efb88b732d843e4da0ab3af2a76291cdecd6b9cb07cf307771794d264b1525f7eaf)
(pk 7 32 0x1bea2d8be59962b5daa5738a94760fada7aa2bb9eeef1dcc513d39bfd24d99dc865b359529de3b229aea4d22c5aa72331a7e7fcff33bf1989709fe966c455a8a9dd27796e6909d84764b03a69be5409dac28f7a20f01c6cd88272c5367903cd6f96c5142f2856fd11d95c395eeb2a693)))))))
(br 159
(br 126
(br 115
(pk 8 30 0x52568cf11668b66f79b86c75a778b51b0b36bc765ea2c525758e77bf87e6907292c7648b84937a227352bd68265a2cbd07eec59b1f51379961723359831a97d44cb6d5eb2ea6e9c4ca16e778f7fb821559565ae8bb27bf34de1e88a836126e8b82692cc2d7678e1396aa5668cc4a6871229752be4ef2e98ecab6bcc2ec695b1ef22cd4b9de17199f9cbd5354bb72dcf6e66a925e96ac752b551623c94f19b969b44dd28ddb1f9cdf6b358715b095241f0922ac478d31c765e81d96b6a942b6239776c76cd5b58d39bbc977f0259e87034a6ee3bace2a4b35997ab69ceec663497c7fe6d78441dbd76d6d6354a4f09b5c97eee30cc1b59d8fb5e0fa6c7669e1ea50b5995b6a84996525ce9cb5cb1f65a9c25d233f9635fe53daf96fb54ab69ccd20fb55163f249df)
(br 109
(pk 7 24 0xc7b7a2b731e34482647cc6d263c1865e343ca635f28252498eeb826e504a27a44f9b7b7cf08b3c2bc662f2d76d90e5167f0c3f11adcd26d0b45e9f3bdfcce9c66248df124ba4866fe63a2df20ca75258cd62719f4e9e02bf1c7ee917)
(br 103
(pk 9 28 0x3559e97d4a4b328a1c4d2d96a3b0b85b5e85ee25ae2f5654ebbd0ebd156717ad6ad96e5a9edf783e3cbbc157e53b7cb04f496b8aa7977af5287b4ef2f9a59c119efd24f78b5a1ca828b5a1dde7bf1c77af28ed1ea5fb433a4b1904c1b8ab7d68f66f2785d1e1e8530f30636b3cd0c1bc8f4de6d92c5e545b1e3f168a9c574cfc716ebcc3d4a4a4786d4e36c2a762f5d4f84b5abe67af45e9696c7a25125162d66b4397af3548bcdb16c3d8a8ba8f5b2e5ba449243bd6e3a942f478b6e276f5e412d66956c4baf45c15a48bdde59f02b1e7b3b0e2f5b196bd8ea52595669294e124166b3639f2e4c4a4dd175b9eb9e5a1ce9c70ae69dbcf8b3ed23f3c9badb1697a95830466ec5b1c3b2d442f580f2910ba4f48f17857a47acf3dabdbbdb99e268296ed21db0f0ffed12dcc3ddf0b78ba516e0ccf6387f1e4a3f2b1cbd4ccd2d0516ceb16bc8f63ce3b438ecf7ad408ad27b438729bceb7acf3ef2d587abc4be696a223b5f0f5e3b316e6b7c160844f28f710b62225a50cdc6957bd522f28c976d2a4b43857cd8e5a9ed5ee3)
(pk 7 18 0x14455aaa541233196e96ab75a25d7ab21755796c5d8fb5d112f96271a7ca9b0bcdb4615a49d3f688cda1b53c24b0b414923ed5bada7334a2d4c5062abe14d41a598d871c4f945592c171af34dbe41aca89a23edc698847b47b86f37cbda1753947242d178bdf7e168cc9124fc9b3551b3))))
(br 100
(pk 6 23 0x53634fd4a3d9961214a0cca9759538dd765bbfd167bd7a35564fca0d16175394cb541570557a8b492249da8b2a7f798faf2728d4a6da96bea2d4b)
(br 90
(pk 6 23 0xcd74cbb19947b7aa94ef45b5eae094b9dbde1da794a3bbb6389f3ba71d24ac727a9c6af5b855dc8225593d9bf996b263d505)
(pk 9 37 0x47851479c53e375d889f996558fe7693c649ffbdec73da1561536175381d858ef4a4a095fce6a57cb4b348a2b40c9a631ef31b4e6872b0eccdb634660e1abddcf94248140cf688b389b61b4d97d5203c74a119c2c0aef18ddc0693658ef2dd78b5061e8d92138dd2a76356ba6cf5d10a8b524cf6961670f6594e0e777ec961f0ef7f03a490fe094d37bb06932d7275b5b47aa48973167f0923143b24d6659a4ab7edeb4de68dd9b1a3fe3946496d0e349ec0e3359a9cefa234a98cf0b1341b338d2b5e7e679d8a70a1ef9bac929b1e8150b52996ccee03258ec8e118c6377f370c1d763b246e675ccb3f3d74a66d3bf6a485589263073298e71da99a7f3dadc3be6b0996c2d523be380c6e0753b19524d2531dffc101c1103ae8d8361479ff1801dde32360fb667d12ef6a4b9ecca63370384a9cf7b19dd6b3616d794c769e67d90ee762d90c6a9ba3d32a9406f96693bc9e5ba09683578dc6a4f6340677e3c7458f6d92685d5c089444e360c5ec389b36a4a3d64c7575483e17669f632a71b9442972a64b094ecd3aa309fe09345b20838b724b56388c85c5ed7b1bdebd))))
(br 145
(pk 9 37 0x143f6fafd8d053aa90b44a357ab5edf359962a3dc6b748b553ebe10e668a3719ad7bdfb1522d56bd65c37ca5cdecd458a67a9b0adf80c530904b7b54969b5f929ea254596cf8d99a8e1fd17c405235da5dbe7145b5e77b0b32dab057ef11e94d3eb22f23d11fd7a0fdbe1fd7f189638be36bb4b90c16bbf8d4d040916dadbf6a96d59ad52332afaed3ecc5f153d85f5eebc2f5aacf415f0d94d342a06ae22b9601bc6f7aec74cd14f6be4ef25b34cb2182a5f7d7e2f1388676d15aadf2ba88b27bd6b79b62f2dcae4561138a999cbe7016086c1c2211cd09d653e5eb1d831eb1a720838c41c613afcb55ad57ab5e1da2b56d8d092fb734cd5723b1d7c1f5915d14575e8aecb1655e941ef342712bbc1289111f9f47b3ebb4b9afe76118d5dcb770460a63e7911bb7a10d4e7d16390dd99adc333cf46c0e7714c5aa17ae6d9da3d9c5af348b67d7bdb7636f59e4423570cbb8e116f1be5c97828b03d4be544bd789cb1d5dfb8c6de8f0e551f25b7ab976dce974f9cb09153b)
(br 161
(pk 8 22 0x29515ed278aa2b0fa9239c3c8a5580f7684adf16c475ae38bb374e916e94239e9ecc658efa0a8f5e4ba9fee0da578365d3d0a2d387a29d06cba0a1eadd7bfb5412bfab83d7e53dcbd8e232477f9c84a063f9d8763e57edf2ad0f68e3cbbdd2691f8e8ab5288faf114ec6627f70ec756a421210fb8b63921e3b1f9dafa54a851494b57265bc4d2036fadd396d793d8e1fa3a163ddfcf74fc26bd5c6909dfe5ba6bb9fe3377094ec571ebd5aa9ba72ca9aa2700d68cf7c3cbdefe410ead770952d1e5253c5a439836926ecd8f250e2d44dad61665b1d8cc1d9bee1dd108efebe76f)
(pk 9 31 0x6347b0c64192a1370d654a5edfaf85ead2f0bc4a967153459679df24f08f5ebed35894394eff72349b3ddb512a18d5a14bf2df716af4cae192c9af56139ca81e3ac65f6f0df2f53693dc5ef23556ac6171bc277c9aae05bce173bd8443b78bcbacf0dd7c9617e8ab97a0929ea6f96658abd40c0b9b84b3027ad7ac964d6fe72f8bfc4c6632d649eec77e6b7d2dab0e6fa59e59ea25146399ede29317eae745724978ef5dd27bb6be27fa9bdc2f7b9d143df3564bd22be5e20a1d1b7afbebb4f8945ebf0b9ea6cb2f71aaa4a5971155c5e6f3c8a2252edbae99a7ae199a129f4678c488f1cbd12e2f4bc4a13649de7d450255ce825f72f45e461d5722e786d5995c497a659dfdd31b7b09e57c36f9a3a9f32b1ccb38a950d65cee1b097a57bb19b769e2f5ee4429ba2eee0865ec2717bdaf3e8f51684c43cd0d9a5f224129ef16f42ee70bd14e40959437397a0a394792c8a1b07)))))
(br 134
(br 145
(br 126
(br 155
(pk 8 27 0xab57282bf660ce5367af1a288ae59fb32ea84574c6fde39452c60e89518ec6cce58bffb0f5a317ff6659cd9b6254041f5b81e231cf1b1974b0b52454040f2e92d36f1cf114a4e3678a96ee907c7647f22fa2ce5bde75b5e557a9cc66f5fb60a5196ab32975a44df8b38b70bc51933ff6be9721a2c7d33d360f92deba2ff78ef1088bdafdacc6aa31f5cb671c467494b92c87845ad2219868ae8f1cf0a11b3deb8e9d472d0cb59e331fe41c112fe3b1b78c6cc63469f63273a2f92882b4a6cba672580b55e298c1ca32fd97c69633f7868bed03d983e22ec4ceb69fb7301f549f1ba49222f439562ba43ebed7eddc55f2b719ae98e6c964a67886c7e2f79248bc0f3b818dbb313eee86973a9745e22c381e0f92d366f5480eeca6a5)
(pk 8 28 0x1d02fe3bfafcdc34acbfa8dd8deaf475dc6f6ef18f1c6b5877e5d52ea91cb464547bb60defe73179d2eb3ccaf9358f45f4333a2d8e971dab8028c056baca8e1e52bfb6111e94ef4d8fe97763adc4772ff74223f9f1e4795b2d77361606f1e6b3b9759d11a4e49bac2f186ec19d91ece251458da4e6d501031f2ba46e030a19acfec668b01f5b5e70f492b758f1cb7c504566c3a6c9644d2a4adadbb1a673980c15d2079747a6b459bceaf11de5c6c3a9199e3614026e66f96c717b54b7354e60b7e0df89660976746f4e92b198a7330929d86e435753))
(br 114
(pk 8 35 0xcc43319dfd4847f8da58febb64b4d96ed6a11af340e63d8b1a12637f3d65fe146613ad4265da8bf46530935bde232de669a9fab461fdf522f1c118d192ab649239da5ba1fe8ee24e6d89d456c77bf85626a105a2ff2881af8112199b3ebe75b317dfa736491a974558d7bdbd42031a6ed6d7f94d17528f2fc0663755299585fe468b3716e51fdc52fdcb0d806617acef2497fc13b3fc6e551576d1fce2d0e91b35ca771b6fdd2a57da65945ac1f0527c1c7d2a8bc207fe56d17ffc775b8b112d88246c1ba3530a77fea513d6fa75bfd6d39bed6a8ab621b45e30281f9c3b7fa86f7a130935a3cbeff82c68a69f9b17dcb022868e84fe8a6c57e72c6e3b2c58a6b0967)
(br 102
(pk 8 31 0x549daeecfa2849b6690e57ff4ceff591ba3c307db775aa46bd2e91c451e589659b18d213fb8a3144e3412e5858fef8b9c5e7e9d86cc5637fba944241c4f9d48bde6d8f51e691db1a67788dc8d8a2e9d51e4509266f16366af43672f3cfd7f8b255aa255258b9ccd1ede3f58e883e6737818a28de2a93386cbd1b80efd4211907a8baa125d27f7a756699ade0ddca5e8ead719fea89a403c63b11f1403b267fed4c0e44e28cc8ebebf396457f)
(pk 9 42 0x78eab14ee535dafc17ed77ca947d63b5b07d4a8a7c9e88ae5984bd0f11645d53ca08ee4065ba2debfd7dacd5bd51d684451b3f5bc126e06c0d4c32c24a6bb7cb479a4b763addf5b371599ff185ba307cdb1b55ae8c1ca865d9f635da2d1307d8766f91df1568cfe59f6a7dd5ce8f05f6366b57a2f08c1f1782f1ead5da26f5d160dcef95bb0ef16b07c891df156d22ead98a1f026f17cb3917b487ebbadc22d1b52827d0de2d56f91d2f8dc63e9763bea6eb0e2f2f59bdec2ce5a28ec0be5e6b777c81ec3be5bc5eb8dd135d96e0fb35717f1a4b4d85e19c5e8f5db1ceeb714bb33ba86c1f1da6c08c50e5dcfdab8b7e58d2aa8b16ec73e9cb5dbe83229d6621f8d8d1d69476fe3879f4868e84c2227f048dd986d9ae71da5d4ac633feb7866fe3b0da3c8cc21b77bf15ca38a3a9b808eec47cfa7695c491436bf338b74bfc3d16d6dfe57cb0d9419f4bd338a0c0a84de01c7b1fb2788485133adc55ea84fe3b5963d78ae3a51fd15d1477430497b08046c577f635f8ef423b66944e7d47f3f5dc2dd99c86d8a46f55b476e6547cb55991c968f02632ca863976dde25a995163a827f43d150988b3e377397a616f17baf59ff))))
(br 155
(br 121
(br 126
(pk 9 32 0x2892c15e9e453b4fa175ae779212a51f12137ae6d1af0609c38baf859dc27a391325d1a7d448af7707c12c65e03e2f47de55b8ef2117f0616ec6ef871185785be7838be617aedd2c12ff6a25b91518fde383ff6b1b0f7cb06d6b736612f459290b060e255dd6ef1664b07c76e9038922c42215bb09548af1038ec435f46c1ad73a04a9f3de25d259874f7481dd42a3d6d7fb73aea8764962659fbd51065bad763779455dd4475f684b32eba4960f81e9201db766d52e877c4eac6c52593deb159b01d8c33d9a3157486ebe9d67683e58ad76ab145bf8b487accb1566d53aced69add4954a89a497b1114614717bd436b6a6e994fa9661efb42f61654a38a62dae3ee33d6e6092c7d3e9223a6c9f2112d7c3acde0ca2d214039a552c59b05630317deb60c060b891cfd70f7245bba8adb0b525d29b61c41a8aeb962d881cd20f)
(br 107
(pk 5 16 0x1a45fd32590ed73d7c57edeac217179531ea82a8a159b5e58fad3999c0f)
(br 154
(pk 3 4 0x1d233b92daf)
(pk 9 31 0x25d099ad9ab5cba753b45e673c90cbe052aa96285d9e5b81eb934bc4ee230707ad6c8f1a2cb54266dbf63eb5b16cca8b553b5b511497473d6eef7a2db5c275115aa8b611b3189d722c25b954be8b72cd58248fa791cf222bf5a0d6bd43689b19de2ac6b0f8696b0a678387a77f131d438e8d3fe3464a9cb15455bf0a5ffda5c8ae78effb1dc5c854531a2bf086bfdadcd51f7d65bad51846690afb4d5775888d0661fb583150b373e7ac54144f5a22bd7c77a3ef5c5ea2d885f15982d4f46cf2dd72079dddb789cf5e18592d50e3d73f2e9e228d88b9e3bf0f0556bcf96df85e3ba1f524122b298a9717b62b5d5265b19d56a615f0bc4f4fb965ae227d3d47debb620fafcb5fe47db3b427dc8b89fd193af88ee742f06dddebbc87a772f8e8ab32cd2bf6313ee52d07d8af1a25483b33bccfa6230a96889cfe9b36c57e23ff2b1cb6332daaccafb40a5b8552430b46c4f3bdeb0eb330b7dc617af814b70944aee439737098b93985d3f1472cbfd577136734f6799997fb030888a2f0bcaaa95b545eb97c2a79e43d1593615878149e82e9c50add726f066910b3a8e8ccfa3d1d7bf4c4fb86971166e91dc277b5e037702bd1c78ff83c72cee4fd5a7))))
(br 115
(br 126
(br 112
(pk 2 1 0x634f)
(br 98
(pk 8 22 0x1b092436c59e368862f678eafaec36fcb5889bc5b8daa26dc6d3cdbe28fa3eb49394ef4d060723a08ab1c5878bcf6996ef2e31c42fd13ee38fb8cf9455b0878ea4f13696bdca450e8bce586c7dc6cf5b82f5ba788a4f1edc6368bcab1f48a05184f13ee210db1de4e5b1b6e4f17ac40e7ef0eb5d448af348f6fc80b5ba9eb3bce5b158df2d924341ea996c1994543a396750da7cc19d1b4652aa8cbc4270fc514671f7446b8849ca8b2834d068af5b8e67ed87bdad8c4c648865f115ed7cb3471c50b8fa7af791c475cc922a8c88f76d67c9dfd8ab1bbcb492a4cf10f621dfd9132a226fa8d6e9b7c98ff2cb57ea8ab32ca325d8136b49077f7aaca3ea63b2fda6790c09f9ffb0bd7c2481e927788aff92936b9f38db111596d6163dd2f9d1ac09fb8b2abe58a91e1)
(pk 8 23 0x573deb35a2cae457c81389ed1186d5240adb4a153b1dbf79bce836c5ea317b760c2b491bd4a7550efb47622a32508b6d5d8056e61e713dbe21ebeb6d4b40b465e27b5fb44df68971cbb1245888345ad72dc4378957c81f11c722bcf68ecd3fb5d461779156d2a6b0aadd9e7d30f1564a15a23b16e8c357aabc4a32124f6bedc6398570bf6cb1685f3691bc41f2afd8d79e124eac50e646e21b63914eae1e61ed564aa4ea84191a6ddb525eb07095fb6a94654a232ad236e908dab41a311adc0847d9b60c249d5494f)))
(br 154
(pk 5 13 0x9e452aaedeba2d69ac4502a539b5e7ecac1f)
(br 156
(pk 9 28 0xac2a5b962732fad72332deb197e261328affb78fa9e23714586d724f8859d1eb55b6a8237b293e8af2e56a1d1e96a792a8d9056afa26160c13185f74389d7710e5ba9f62c3ac58b55a2e13f44ebfc09994e28b27bd58b3743abe3b66b7fbe4f588ba9fdafd3dcb3ab14b51f94f4f2a23a1d6f07d34fac55cbc6630db2c22ed43db1661585688105ced113886c9fce1d015adab6ec9284d872a7868420dafafc1b6d954098367ad8bd70b9c45fc6768da07668a1cb3b4f25ab144401a25fc2369964fa29853f8d985daf1d2d2f199497ca28cc884558e7a89bdd2379960e06dad92e903f6c3a6b20cfdbed038833adce65a94df72690b766a2b688b62de894ebbb1d4cc04cfa2541b5adf2d7bd444374e62f3ac0e89adb523f6756b1b53c07348ed4560d52379dff0e2cc669f8b4e3c8b41ffba8da3a42dc3cbea962b624f6dd8c8c257e1f)
(br 114
(pk 8 31 0xc34e5b21a9cea229d23638378d8d845b7abc8871eb1f8663c264fedca953bb42286ce90dbd3da9722bc89fb9bafb516ccd2c539633c3ad631f7da9bac76496e23daa9d99a4c7aa53bb4a38abe3e96e7145a9ca8f30463823abb445fe57ecf41b43941b5576172aa9dea2a72dbc73d781d1ad169d9a26b6aa4eb4583d11854ea2b545f5b996cdb73acf94f05ceb43195621a31d7bd14eb5aec73b476826f34ff8bbff2abd4b58c86c5230f84f8aa74c9515caf92dd2feb4545bed667adbd6d7f83e72cd37e2fb14e5ec453beac7c9b2f8bd4f440c17d8eee9da72cd2fb4759b3c47527564a1e758ed16b683e5aff413989)
(pk 9 33 0x363afa7115b14ed3793ebef12e554f419f6cdd749a4e58ab7ac6d45628cd3d1653b78e5af9459d719a728b71ba697dab6b5e33bf748ec6332c7d5ba5cde5f91569a598b5cb13fc5af4662ec421eb7120ad6fcb0adcca89e0e3bdb51539a795099cb6281337a9cd25bea3a97c089bbeb2a8ecb5d14559a5af3d0676969869ffc3896ed2b35a8b75ba5ba8af566ad94a33c67685c77449ba55be5913659a1f5e1ad3caa57495426d7924a6e99604c87bd76af7da22d39ea5ae6788134bfdaacca23e72d75431afdfede8b0d97d099ed6d4b598eea6d457f2e6d9da172186d9e5f38b9c565a9f047fb0d387c2fb31859b620ffadfe477dae701538183eb09b62f5439c48e65b3452dc61d49512ddb162b0952394eef30b2c2a8af55a6104c5ad21252954559bdf419e833496e87984d26f4ddf596a0f81d0407fb)))))
(br 118
(pk 8 25 0x6f2883bc4b407892e6ff3fd45833bdb1a51bd9630ea21792b1b59a60e69fda60e0992909fba53a418b7c82f251e954f954af1279ed25afd8d180ffecc4fb9288108b4754711ad3c86fa0deb5cbe5996a917b32fcf87cab5bcf41915e3b13d737ed88082f5fbd70d9b69e8dd254278e93ebec5a251a9095cd835cbed6c4eb5b5aad789ff2f106ffc9b07a70bc8d5c665f2bb9cb53690bf65f9292c6bd89ccc34e61a530a2bdfe02f103)
(br 109
(pk 9 32 0x788519036c41f5bafb719f3eeb5c8a17b4c866c6fcbe477385dfb53d11a745ef2390df2f7c272deaa221f6bbe4ded7b0a9ee5832d2dcbfd537bfb3ad50eb68ecc6ce1aee7c5ef23bdd3cf77c81357fc6b22ad7679525e664a1bd3c9b675391db1017bd84aef77f89642121cbf13dd6d1dae54eb5ea4d65701807f27b9a7f20433c6de69df806c6fdb9cdfaa7c83e67539285e458b8ec452e3a7537d134d8ccc07fe19e79ee8e0f9d69f10fbae17d395c75035b5aae75c9bdf261ebf1da6d44ce9e0f16a27c8a5e3af5db1218130217bcb4db252dd04631172c693332d441bc636972b979e49211ff69e6c4cce8b51467e8c90db116e3328e5fae4bbcb6a386e58eaaadc652dc8bfd978e1b321e15b7dc0becd9fee55fd9ea55654173b1eaae4659eb90d6ea2f58bd8e04256373357fc3d6fac711dea9665b544bfb49e17a2fbb1a68339b9d72ce6392e72cf75f697f93d85bc436adf8de026751278d39ed89cdfebfd300804bce24f37aba313d8323b3c20e9d75dd227fb9a4c345c326de4debf16ff8485)
(br 107
(pk 0 0 0x0)
(br 104
(pk 5 15 0xde1707cead503e060a65bc4be791e96e1eb25f2d528a5f8115)
(br 94
(pk 5 15 0xbfa7531b1566b6bd8ac26597c8af7150ad35133)
(br 114
(pk 8 31 0x330b73ad366671eb55ebbf5b52ea619fe5bdfb34caa425d94ea403078d3c6f10b55995ceedb1cba22f5bf690aec55cc636f15219cb33610d83e8db108f4d8d6baec558a225e33cf1bc2996198f54df27345359a62aa31be088b5e11f770a6cd65a451bf195497c2675ae5bac455834dbe4d674f9a3ecf2e9a63a976696ef52e99ccb426d79acb4bc1dd3750dfb707dfb774ed4d81e5b92d04ba2f5d76aa9897c6fdaed925ef23889150deb99e2fd8984b4b7151eb1cba453590c5c158b45ee511d379d74e5f0b101a7cea1732c1f6bcbacf0d90d52c53965297b4bf6e7612d19ca9451445d53592db17b97fa4cf2f8bd4ebb79)
(pk 8 31 0x12d9cef2d4377ef939c97e2fd83ef96a502985679ed616a525b381dc94a572a0ef8b2c37ad5b836574507be20a65d113f147ac222f052d52e9e5a8c06f96779eb3efd364b78bed09f8e89bcea6b660bf3d3a9bfd6cc5a2275378ab3599617098de40ea06d5678e082f4f5f09b6b5b475210bdd4de169c788a95d9cb58a2f332f91a9da4512daa392a925ced13199b5833a93e2e6d86c1f3d6a62f4f1d349de492fb59fa63797588f9195c4fa2506492c24567b5467035382b980ad5349e97c86c554ba4dea2c6737ca94e22ff7)))))))))
(br 159
(br 125
(pk 9 32 0x1d5b675b5d9acdd236f395aac5a563a6d76f096ea2e295831791ed734893dcf4b94eb5d47854f2b5da65afd34e0eb6bb0e387fb8bdd3cf3dfe42aba2f69236deea0d9b6363e16fffaf16b952df51a6cee4ffc636ea444d72a48ab28369aa1cf73f7a65d75bfd99bd52217d2b68edaf7ab1a6d3cff37c9bf83bdfcea1766e97f85644db3fcec8f845be343fba91cdb774eb34a3c7ab915b0bb98697dacf633a9bccb5488e69574d96bfb24e6064dd1b92852941b0985682eb257dd72feff33018b762f54d83e530229fac36f4c53b31dd1b52ecd0f235ca782b6bda74e577ab6e7561f79c3cb54ebd638b76f31c3e3789010181163b8795a6ca7cad7885de57da8b667507c5b949712f5af2b8d316e907c76b685ed91254092a046d6d72a8ed4e4fa53d60d95d561be9c2e0f96db5f0843665ee48b94da0f93d194ac38cdb85dccb1f03f777)
(br 119
(pk 4 10 0x5e9c65c34a38f5385c6ac38bc9e75)
(br 115
(pk 9 25 0x3305adbb5e3ddf958f495d15bd6ccbae585fe1ef85375172e69158f5dd3df08bd8745b1e5d6bfda6bd30e249fe0661071c2bd21905680c8e2536f87b1cba6a3f8496ad57f8975d69af56e8cee58e6de3070f975e8bdef12bbb850b0565deec79a0d0f496501775dbf763b9615117eeb2e182689620943017741256d870188dfe5cb72d0edcb7fb4dbca2ee8f72de88936deac276f4c5b9c83e3bad69e735c89ec28b29344b225726f1d95b2c9117bb108b1c098e062b3f84473fe2e0cf4d94524aaf55d2aa87194446633116534d254a73f76ab10b3dd3c7623843fe12b308ac08224f43c7ad5601c2fca1793ccc0caaf6f7fd389efdd27dd9bd7c3c06d5348ca4a3acabb670fc715ada8b29ffc75a32c9129dc3d06e447dbb342cfbbad047224eeada7796a82471295d1612ff63a1612e31b31c173597ddd2a5b9d6b934dbc9e9082edb1845c24ef129b79243c6112b91d97b182e560b8d89e0637ff8ba177f3ddcb75)
(pk 8 28 0x2c85c665705d6b4c96c672cc6ea54a7bf99a448f4b8144caa6c3b597bcdb013bd8d6f5c80708da908adb7a0ddbe5ce6d88deccaa26ff112b3587392cf0ae6a2326672cba631197fcb9b606e15f77fb7bdf2e5a12c1548761195e91def30b6fb65b83e1bd44e32e8b1ebdfa67bde5fc657ae38368ae5ec86f3d36da672c8e37a480a37fb96e0f8df1efe354d811fe8f8fef72f318bce43dde855b2f488b91b4e46d18294acab1a0a8f28a7ae51ffa47fff011fcabc56dbc8e2f1cd38b68503))))
(br 95
(pk 0 0 0x0)
(br 163
(br 170
(pk 6 18 0x13d040cee12f5a940a13c9f44acfe54a7252c4a6035a2877ace22984c1c2309fca682437ed4406b7e59056e6759)
(br 125
(br 156
(pk 8 27 0xa12d623e1b092c9589ed2497cb6356d515caa63487ce6f581edbae49672c55fe1bd135966ff54389716337e516be0cbc677e33b94a2659c4fabf631b6556b1a26fffde2d5fbbd9efe2dac967928a85ae4191162de7f5cac6db82f162fe2cda08adf7a72c1b4ee0cc2cfa70eb590849f6b4f44d993e3a6b13fdc6c667ad374bd1ba339a0ccb7bec8e59a4b457fc253b0945392917b87c6939e35dc5a7b5f6b0b748a57f2ac6996cf4986b66933fad72dc6e82c91fddee9a26352d7e32ffc5b9f592ff151dadac69cc941f2b)
(pk 8 31 0x7480ad44cf41bc4ef348ed4a6b07d2654a612ff0d9dd7e031565a915e82259840cee694dd63b18ed9ecd32caa2a72c834e4a29c9e221bb78750c2acb2c4a6a2bf415ab70c272d4282b5db767ef43a45dc76a770c1f748fa84d137481ea167b6e22c6c2c056b83f364b44d9ebf36c5e5ab1cbd66170115584eba44bb69969ba4271622431db1bf94e0f8ec4a6b116930e6b6344a0f8fa758970d9e36631f70a9837474869f67a26691294deb07c36c68ede26e5af26678ce9cb6bfa782f1e4737f3ac2cdf841f52afdeb5b4b701749a476c76689e2f4431a96fec602250dd3c0fdc12872f6a4316a83771d7fb5afee7bbfa4c66062b0dd4eb70affa8d9))
(br 119
(pk 4 6 0x5ad32ab0b1d8c4f17)
(br 113
(pk 5 14 0x9e36e94da94feff2b12849cb17ce8ff4e036f)
(br 83
(pk 7 27 0x45dd279741f0769f8455249652f83b5e56e227ba783ec683b24396cf545bdc9a327377572d2612fb1a2b44660661034e03e3e93ccb3e587cf6e9968375b54bf4e2b63b5affe0385e6b4213969f22166fcabf30e31f71c1ef8d639f7d15590c5e5e9cb34d9584481f0d53c5e72d2135847ddb67b8dbb993e237)
(pk 9 26 0x3e42b6e92ddd039a536de03a6ff63974d38b0565d0545cbd2ebf6779a4272474e6c76f16e8ff8e2b2a9b2ebfd130ae4b331b4406b45a092a7f0a0cc6caea8c7124a2fc6ca0caad35aea57758550e3b5b4b730aea27ee4d9bdaa0d857b895ac2d012ba71a4367f3ea42a3edee3389a639a08afacd35a0fb551a0cd3b20aa79c80c8d07ee51fb4611d3793fddd31c975aac75e9a6c22a2dffd8d026f1767a6155ba0b358e3a5bb447677b54d269929eb51c21de318fbab2b916cbebd13c615938bd6cc89a58ce41f095fb03faa0615039264841e99cc72f72c53e7f6de2617d98bf3e173961b6331e98eeb7ff839674ab55aac3604c2e2d5e962656131e99cce4a2045a72c36c39476ac6857e4a0c1f17dcc1b171cf4c2a678c12add8df23ba50eb1c1b175281294742e72c05070fb891697cef3ddf2de9a5729b44c86cd92d5639081b7259878cf97a368efe46b07ca49b5fe9e546935b781cfe34d6917da6164bbc6f2e962c2ff07d8d3f97c9438e4c8f845a6589cb8986f396b75435adcbec2a507d8d039a44406026f3ffb8b46b66c2697fa2721a777))))))
(br 121
(pk 4 11 0x27b1a67bfb0b6e3ac648e2f051eb0b)
(br 175
(pk 8 25 0x27c3315a7a3c464c3dfcf1f5b06d53489ffe1b13c3bdfcac42fedd3bb3586e7c3a44b52f43fd936a0b3155fa63a5bff8fe661d07fe77bdf094913d44bb9f663aaaf57770be1dbdf3e69635fd44dcce7b985dc0cf10a54aec77ff35b252bdb72e8cc6c069333b1a3705478e59217f648ed26c699ca9281df72fbba421b699496b01bfd26671ba3c1408779f1a477250192d6bbfdaaf70547d4838ee3b9fdfe071bae47abbd33380c14ba2547f38173fac8e8d65d95aaf613dccdeb3e5bcb443baa2cb32e928e5895725d070a83c06ee671b82a3cad8251d93e3b761d0ba6cac2a05840e6a8aab718f8ec565f5d1ac75a6bbee9a631f11912a0975aae92dc2e03eb9a6f739bf80caaf1d32c5587fddcce3705479cb2af16e5f6153)
(pk 8 34 0xed094fa8af1117a888bb53fd4b2555ec212e349efd83ca95a2abd7542df3d3eba0cdfef352363b69fa97e533f6211557dc75c4f1fc2f4ff716958fe06c681c65256986bd310e975ba557a88b5596eebcb48eb276bc843cbd396f297687026d5627dd7423cbb4aa223b7d2a4458d1adcc6c27db44a660719b5e128547c2abe915fc7f5d634062af61e1f0f0e5b3152d6c27f251d86966b6950142ddd8cb6e535f1d7c81cdef52fec92a23d050abf08eb6e535f0ee87bde47396e19163207f147986ecd39b))))))))
(br 145
(br 155
(br 126
(br 115
(br 112
(pk 5 16 0x6c4abed44dd286272ac54a5de1daa90bc4273bcfacf106a9)
(br 83
(pk 8 22 0x144c5432a1d09b8b1fbcb3767bd15f242136983591af15f2f9650e59138b5d633f49459470e63462c549398899dea4be915db156e515439fba4b06c3ac9cb3bd16437da30643fdfbca4e13f2886ea55865e326bf6b273309509d76f9693b61d13b0827c62c46dde9394439f16316c398dbd4fa2c54275dbbad25f76b3528cddd115b48cb116a32ed7c651d8b541f0ca471caea5151f91408be43a9)
(pk 9 26 0x629b5f2755bbf69f38b548a0e63b5c7577ba5135ab67ae5b9de31f2188316e2dd677d133bdebc7389ebbd6253ea280428ae69f4608baa6d3bd6ba7cfa8998eb5138226d2a01153b5fb1d9a56d3bcb53f2894eb441e9b70e2dc13fec9cae962dd98c43bb31ac58a46c3a7d6ad9de25699f43e6f9be6aa284e6d10601bb52934544a77ec41af1ef843f97cb398109d1a0c13eaa68360cbef59a49ca5de29344a20e47c7cb96d51f383732fa1361fc4576301128a9def11df767e12813928376884969788ab07ce6a5153c692975d936a435a191776b5c7e4e5484e62b629350ec67785486d690827bbf90d7f38710cde945af6eb352637c9af1409c6d7cb2728e88feb63f92cd488328c85754558fc255b80fda0110c4eb5c8a3f6fb141ca97c8ea2f7aeeebb67ae2d3ec52c47688bfe2594e50109da4219d396eeb7a2f0db16358d6ef76ca316396ab0e44c6be4e5387d903ec45562b090c271b4c73b627485b12dc558abe2f458aac2349522fbc2a911fe1ef7a2cf69c802bef7a5ce59c47a2f3bcb745c211aa691689cb70ac5b1df21572c13938876e7b4efa90519a93e9ed2a4ab1c8fb44cb78b4bed04e89adc7d7ac09ebe11a7e45f63efb638d1b3)))
(br 112
(pk 7 26 0x37d76e66df915b484f96f4d9f5dd292f1a23b7481ed88833bc6ba90387b9f831ddcf6905718518c2917bf2e218ece2c536def2439ebb03c459ca930639777be674843d732c4a96f1cdb620dd27c83ccfd881eeb897a909d765e45b0ba5)
(br 109
(pk 8 25 0x2f8bf5272d8e8b698b7c6451ac67d88976f4376a6eb9de2c7d85c5ea45638cda4f5dab1e798f07441b69b9ff23e50c4e09d9e43751db13b18e8ada5df290b7866d2b69def799e142204a33654a6d6dc6f5cdb1b5be6748714c509cea3a36889798ccc19dae6db248e54420d7c36dd7c6d8a7d3e65413bdaf63928866d7aa2c253a0789cead8dab70c76bd4b46472a29f21cbb486d92a5872a2c21ef1e784a6613a88104a03ff609d9b3c76c2d2bca3319afa29f68be2731da4edbe98b75c3d9b59e2bb2b3936f90874575c7dee9559995fb13ae8a19a2a2cd2961b7a4453363810fdc4432d736a7db12497c81e4b749298467fb5e50fc058ece8e112f8e455e84cdb275d8a62bdc3219bc27df16856cea6c36e3a88ceeb9538cdb89c45d897a3)
(br 83
(pk 5 13 0x115e213b39e2e678cd814fcd2716399aed52f9)
(br 188
(pk 7 23 0xc5697499ddd236d47a2f7af0cf97696427179a4374ed4fa2667c38279b16b6a5d33a6c5e1ba0f218e59c8d21f314ed7a85eb4d2c2d0473572390c6772e8873e216a0b5e057f7cf5928f1628fdeb027b0049ba8cbe4924429b5119723e11b06b744d215d9965f5e5788be02e6118153331a469f901485e29bbe6f809faa4ef1ecfaf5e3)
(br 100
(pk 9 38 0x1f225cf48ea52daa6aa4b95050ad87ce6331c3f95d4dd757910962ee915db6c45ea5fb4218dd1cb622707abe52984e7bf22ac15d5b17a6c09f3d25f17ccd16022f23a6e8eb62436ddada7d099b65f229b06ad87b75ce26517d5c4704d16a54508e73db7da3ba6d0dd970c2d7d6b6ad88a925d21a41fc2d7947da725f1383b7297ddb6a92d36de8c44d98a9a462b33ed432d523e62dae536b1a57cfb5248096b90d185ea544def3797c2f6913804cdcc6645b56c46138dda2298592a47272b0915131cbde96a65f9349fb9b0a87ddd26ed72dd9a7ddb5b5d2b56d23e5ae9f5945a92d50137d1c186abde694da996345b12581e222b672cbe36a42396138e59eb6a82431551c455b924bb622d2b5e2df5629a519bc5e52a0fb38e5919bfc4f928a991c86697a8886dc4e69f928a9b59fb396537ab9983306a6678c35aab0e8b3a91087c518b5b4d65317e103fb10436b44f06b22f6312d4fc4c6048b1eb62b222c87f275810a9509811ad6aedb7a34913e4ad9f2b107cda0dbf9594fad7179627553e90e6e5bc43f4329b3844a64e521a1330b29ef404e63987cf9e915b33a7dddc5bb)
(pk 7 26 0x36c5dda7d45aa457cb66f586eacada21bbdd2484a9f20f04acea67ade25e509df68aa3268161c96a53c4fd52229c56b8c775c7b44462711fc5dd115b61507d9c39c1827a504ea633978960faa454da0aad73929b4853ed1d7c56d6288a5d13358daa94dbe47eb7)))))))
(br 146
(br 154
(pk 7 20 0xf54f8b6bb73995eba2d8e1276a5c7a0ec958dce9772cba7c9aa0e5118ee5a3017c8f49402c6ee4fe1c02c666b10571f893febb70bb8cb5590ee5c3db96c76796e6514acd9e05ce9b25a19b51fa08ede2ce010953319c86a9d63e31526efbc85a134108f18ab9d64ca828bda98d7dfbdf)
(br 119
(pk 8 31 0x1b42703c63ed6f11ae889591dada9f61cce283df3c476b2140944ebfcf58951999ea0a0f4499b1d72975caf10f68804ee3d50b40a19a6250044f45fbf787ec65a9f2eaeba5c76a18f4432569b6c1da7f852d5211928287c6ab4cf44bf26f8bd0996ad77bdfb7a895a6a99b37c05df42744ce330f92d528e31a5d6e9feeb2359433c7194fb4dbd34f0e4423b6130944ee1bab6232c5db5954bc509b86eea7c962dd509db6b94138b6f7bd5d5edb9c57827d565cb858c6df74868b5976cc78e743a1ca7b5ef1d91db5638f4c2b91de987b8c0be2d5590082b1ad2f0273a84da61d9f0dd07c87bf)
(br 98
(pk 9 25 0x3b44e76f081d1360cdb36e723e51b9623ff07a8d543b2e515d3b64267688736c1f3a23f139607ffc2a15d5b7407d8719c82546ce3f2fc2a194a3ee31f28c0a5f4c7d0ea1886ca76f1d8ce5974ed5f1cb196dd10e5ced2ebe4fac7a911354d17f82f3b83e4a2a69406fdef39635954623078e5be3da0e7bc073c4623a2588db7ae97a93b4ba72c5e2d22cf7fea944fcbf2fe8853541407c67c89b3df2d5639acebbaa472fdedaa08e46dddf19aaf9df0959ca90734fc46ffca1307c2a7742675453e7b407d333dba1cb3ba471b544bfe7c8d64448a38c1f25b09ad0536a53f28bfc2858e37cef42a5053787b632ea91cdb0e97bd77c85b72def0fab5238bce2d0ed51e99601dabdeaa612a28e38ed8ebe996458430911caf15ab5b1f55718efdf13775504e4435f97e442812a1aa9cb84d1a1e10c2888090f17a0d9)
(pk 7 32 0x584d137ac395a62a5f45b18862718d0fb63ab37e5b887766b1a33aa07a95ccba1d155cb4719c088c72d9d9ed36363a26bb3d5c97e19c96c6735cb556ddbd4ae52e9394fcbbf110cbef1679adbd1d4bbb88ba92f02b9d2ec75d81081e2bbe218e70b7e473e8ed4a2f3b97e7ef534674cd55b9100f9f2320b380b3db1073b65f632e890f5e2bff9))))
(br 114
(br 156
(pk 8 26 0x23bf633a6dc10e87bc6557d00b9617e2747847d28df9e8bfc7bd7a81252d15b71c598cfab411df92c260b883dd288c0a3827e7199504417a1f52cdb107ddc039df19d66fc51981cc55b5dca9bf1bd1b9fe43189efcea6b3ac8ca5713b6e6a90e9f8dbe33d6297e756f04fce09cbd4c119cea6a9eddf8de279f3b64fd12983e2a2f3a81c24ee767c94cf7b964717968767d76d2f8c6f826b10f12c5bb16bdf8fc0f2dc661f0925b62659affc6f0dad8aec0f363f25fd1259c4ff659f27762bd66ee0c227d2ecefed054fb8ceb2d2598ffd54d8af944081c662703)
(pk 9 40 0x630d27b82e95b5ce3b4f6892dcde21e55827a53ac969b0278204760f966cd3af197d84e3043743e1fdd8cc0ce607a7c6b2943aee6545b14775f01dbd992c7e331eda4663b9dd43c465ef3a33b5d8a3aea4672e7507f04f7b4b78bce58f71952f9768de9be090b6bcb4e275a2db1222f99ab98d05248b72fa957443bb0277edac7a2f2ba2ce61babb03239879c479f1dd11d4cc06a66300d8cc18382712466dc173ada3b4f852895ca2d53dacc065460c0fbba94a64925d09daf03cbe1246d89bcb783fe09c23c6cd162ef6f4bab958feb22104ebe3f226974458bacead8a6c0f11bb80c160cb728b98e6ae037c88dfb25a6d52a636aedfe617f89720daf2be36c45e3d31ba887761f5b4e75e2c473e513b0ce7d1c12f0a19bf9c46e5df80729fdaf52383e90adad897c1af13c13d968be5a7d9f00b797e543899536971eb9d8f7e66ae09f14a2a68c2a13b9c4851435f6c5762a734db14276ac4c3bb7622ed3b67))
(br 154
(pk 7 21 0x788a874ee8aaf952ee3d396712692c4b9cd5631f9ed2d5071c5d1cdae78dd84d67bf289be1d4ddf838dfb7ad8ea9119cbc47e3d0be8c7e768e8f5dcbf9f458c672e594acecc5ba7e663b56a3b37bb67a910996f59d6769747b3397cb57152a0aeec8c2cccfc9a671c8380ab3772e9c92ddd3796abf2f94d76826703)
(br 178
(pk 4 6 0x22b2d300bb9a60eff3b)
(pk 9 36 0x231c877e16ddddf5cb4bae1ae5be6590b6f455ecd3b5b73ebe4f9512f9dd713b4cb70cc2973b4b76edf3a26e9fe39eb8b289ff7e3934a94cb16b8485913fd16eb8c071eceeb945b7d8f8a1cfec3b09876f1efb3c4184e396294197c9ca84ca2eef17edb52d548ab1b47e36a44ffc5129a083289df55cebb7cbaa5c603bd79e11bb5faa1df69ebff2d0308f7cc61f61531a5ef6f8c3efa69ebc2f12fd196e23a57fb799cc63e40b48a1dfe04ce762d2874e4c3cedbe6fcfd8f6ee3ea5c74b4870e877d78b3196bae98418022545ad36df52936c76b8cd192499ada97c4ba3ed8b718a67e69bf3182776c8674457447e208e8df96b1405539e5116aa936d4ad6f10311aa45b7e695c974c5cf14cde5ad60ea981996374c51121b3d4a46f16bc04066fff1b621e1112de70b04399f1547254343bd44e22662a7d2d16cd22f1e9cb19ae83e5f7f85b21eacf4467d3007a6436f2ef0ad763629648962516b32c1f41038079ea50bf2b45db4dd1f8da909deb907ccb3596a826f33f0b1851cb634673aa7fcc6ff5483ecf73a0974e224c2178169b1a9878a881956a98cfcd7bbd374b532d2e82ee1cbf11f9181c256b92cd5ff393b))))))
(br 119
(br 146
(pk 9 34 0x37d8eb9679be7e6636f5d7627c6d870befd3666f5d9f2e4b86c3e6ab769ee4497a15925c4bfe78d117e6e76a8b7b84c2f73a5e8df970aed825051bb0a6eaeb9d29667bad9240a44cc8cfac725f7c9f89bc46d1e5eacbb6a23a8633d44144a7a4a5a9b5d76fbd7238bc6bc2129e84ba669c4d728c25f446a1ed085faae7d761eb4c887be88f50fb6b2511e82be59e0fa6ca3be76a8444e8041e1b86c3d2ff107aed8da5c2fd32f56474463c8f16a139ecaa4b2f5beafce089daeeb7a84c6a0443b3cb1789983e8f7cbf60940ea85881258576cbd12037eeb7cdf5882bfd364b9a8da85877ae7690cf51ea28b6997aed9e27718971b4d3da8897f0c10e3a7e84c4a2304574217ae6d9953eed97aa947ac8883e474db18f44ba193e4565db548dae83de374272eed995be8f5911e3a273e67a7c8bc46dc35aefe3b)
(br 158
(pk 8 35 0x18a70f3df2c1bd73b50c8e8b7aa3fdc6aa133f181e2d7c44a54d17fb54065d8107c47cf8d48e21de26e2bd9176faf5389cd1603a602c78870e71e7e3751dea8f87134c96ec6ec5378d56486ea0977ab2d3269cce2628523f1b55fe243a8d494120402865d31856a9c56496473a23a851e43174e978ea5d20e104e28bdaaf9623d9219abee44253b77fce3b77e1340e287f767167)
(br 174
(pk 5 13 0x6b2522251ca120ad784e1b172d21b8f1d78b7c8e3d)
(pk 9 34 0x4a12a1ae544c0092c7f4bfd9e128959e778b860279c4ee1ad4d9fc02bd2ebd41c6c96a0fbd9fcef1478b62f39c4b86c5139741f2a9fdea1445421f4fe828f18fbe4d6b2b9336f7fbc59e7bc48cd7ae1bba6d8bf4c57628bdbf3ebbabb6397542433d314b58eff7ed6ba89f5af459a6cda49a16c5eede102ad61e70edba5bbfc1f338bc6a3d30a1954552d7177536692e9fd42c51feecc245ea4d6f5a6ea0f55d1c2c853a9ebb78b6972af395d16a17a8c3ceb443c71b90574447a4762aedfe5b9377c0dcd6f7aa42b7cb79f27eca0a2dbd4bb6e479106eb2228275853a99b7a8bbf07ddd20e39098969886bac5378f4ae363ed5a669767bb607a3c37c2a18fb1674b78d8ea5b443a8d96c6fa18d54a8f71508bc6637d334c86356799cb55ccf472948e6fb55988ecf0252b886d778cea47f01c726d9cdf2b62a73c28db529bed227174bf146fab9d5aaa100ad3bcfa7a0df8fb8ffe71dbe71b774e269029797a5d05a1421e0bd5a6f9f7b86ee8bcea692e89c838e1e93faaae33c50339cc50b5adfe140a6b10e742d7525317d5e2d7c117a848e1b1eac95cc56fcd))))
(br 159
(br 158
(pk 8 25 0x27c9fd32a240996a5d144d224fca30467d1671ffb65885ebf906479fed728b58a254a3d225e78da6b464b806c99d055cb927c499cb12d4db2ba3ce497013fbb82a229f7f012508854b3dfc968b1286df7a34fcb9d51e3535974ce39f70a8fd048f41575ca6cef25aa42d7cf3a974ef5ca2690ea5db4791713233bbffb99cd7763f9d424b2ba45975ef3ede2ecfc369ba7d5239ff3dcceb2b5ce20a0e152d29f52fb8946a5d6a9adb15cb062273013381dfe0a7703)
(pk 9 30 0x1207b21cb918b6c75710cda221c7dd6eb1cde70d7ab719008672e6e573bc254bc3cba0aa3013bcb52b975a6a2127ef5054df5e1db37228f6433f192d4ef37d91e82bd1e5d0951524290b6dc717545bfc122ac14d6073be30220a3bcbb7a113733ad6fadd7facb5ef51dd373426892f54b163304d8e02111dec673fdc3312a2de17cf6c6773a9280caf043f04786155ba8ae7bc1634f7a5092a935a62f45b191dd6eeae5fc7a0f7ddeac2d3616b9636dd196bf6d683e7323f71077ab419ec7595b33e94b700ebec83def4e5a2c5e4311fa0c1199fb91d162fb2d790f438bd97216557ab08474db76377572ee3b974eab6ae4d6ff7ab08f4cec6020f8187eef25896ec749c3ca5d32d730f39a958d0a1c1396bef638e316cf01a27ad9c38d27b6634e9e1ededdfb8fcdcd346f5b2b977401370a37e92022485bfdb79f))
(br 163
(pk 8 37 0x19895ce69964ce390db097e7df2cb12d3317b9a2f4ff678cc62ab709c238e2c89f9cd3f9121df889f716871fc09857af9338132a895dd09d8fdc1de9943dd634555e96acd2d3fd7cce1cb82392d4ce5550bc4bd4858d358dc55feee853787686c70cf72c43a958d2f5fc5e22d3509551604cce6f35bba5d2dcefee2ee131cba4a4269f138c2b22730c1e73ab26d97a2f328b68b3bc8859cadbb6af5c6aa12eb08832c5dd634960f99cb5413b076fe1d38ac9098ecfb965a8b5dff08e5be9728dfc4cf5ebba69e34b5bfee1c4fae5b1917a849a86157e384e2ee31fbd341121fd9e687af8c7eccba84d42c2db72abd5bea5258a8090d8488ee4a2185aa1e1e7bb)
(br 187
(pk 7 33 0x1ca8afdbfd7a2563a2d6444fbdb1c9b672deb895f80d1ecf788bc16a253109f5e2c6c2c5e8c45228f1b80cdebee73a0bd3abe5fe3cd1a6cf47ee7746c57588af3ef92ccb9bf764305)
(br 171
(pk 9 31 0xbf948bf90f1ed1e768d5ea6b1727cb4267e566aa6b396c6744742b28a1151897b66f05d2b63ffec9a256ab7db71dd1bf9f94ca42ce2db9cb2d5aa2534d1b7c9acc436b1bd7fc68ef8ce8729dda937ab819eaa84465be3f9b5d250b2b0b4643c7b2ba28d844225a9948799b6e42c8e3db43b1974fa8b8e15ceedfa3138282b92b09d21e1b052f608632d46ce5b0b468243c7b511dd7a1395c1305ac77f1a8773f053a4b2d4cff56bc9a373795e0b1a2a28c11a8ee752144cae5a96eb6bfca2d603250e8de7f341a5fc8a476ab30548fb1a6f549ad8fe26702ad7822dba5ab55edda73ea5329357a07c5abfd95717a445ebe83f238c5e96b1978b2fedb96ac6758e18cf79a2202d33b74ae18bc9417a44fce5974b58e25470459bdb1fc3ead7761749a67d4ac6b5e47591b094bd636f2c852e46de798f1a8f378947ed9adc054627094d3fedf0448d9bb95c8a02a56f6089)
(pk 8 32 0x2b84e2d9553e5dfba6e98e5715d199d919fceb52696b188c8a8425c2415e84645d81318d37f8f6a9aca9d8467b65d31c10ef248549b52c73bbfe63070a85332dc275dfcaa5ebde21d3e9ba3560f3469df076e59759ace635682aae7696f6421cd3f79eb64fa5e8bddf2d02f0cba23c967c03766160757637744ede5d9783a257ac12b8aa7d64b43a9f6123e707c72a97ba84d6221d3b451bef53eb088b05497c8d4aa72ddc455ab94c39e42daf45a3d9a4518dc158c0f789748e11e76f406571b)))))))
(br 151
(br 180
(br 126
(pk 8 39 0x2ab4667cb11faed8d27b196b128299b244fd0faed8ba4feb740793db1051f99894ef7497a5e6f7c49f3d0ff8c96cdffb4df0e5545625053bce6667f10ea15d91089ccecc9a9a71df1e4339664df94c2da164b5b5ba5a9944a3627a6ca6de9cb6488b62730510ef15116c772601c0bc5e40272d185b766ff57b2526a2f11147bd73b4ba552f4e5c597c3d7df32b8621cbaeeb62072fa8fb396dd219cb6f4ef3b82865e1e50e3b02d48fc6fb5bcaece60166f50d80f532312a4c972ac5829bc77c1e2c7d7518fce203c58e4554f05198e4a1c143d8fbb8108cc9455e23932ffd)
(br 114
(pk 7 18 0x1584e97738a9cefd18ac45834dd09d36971940b3498a615feff8a6461b0a82046cc8c1514594e84dea7dfc5f82d13b1991838ff773f8b6222eb967e5648cb042bfd3fcbc3d53a7)
(pk 9 30 0xb54c4fbe46debc4447b16ccb5da8402534fd389ba77f26ffcf1299d81c2270fa7770a64bdf32c7b038ec57fa00bf54cb5777e1ec3dbeaecee35cfb9c8c44cb779be771ec57447ebd065a3d996c973896bd6d5e20751d75d9dc2b3b14aeffe248c180cf8dad88efb6ef85b4f32b6b4e0bda71e9ccefdfe7247fc402a53b8adffaa416ffdfc9f8b2f8ee764627cbe4dd1df9300326a17f92efaa96d5763ba73b90d16de9e4894e3b390ec3f281a7fd2846c5ea8df952d47a8123739c4248ffa17abf4452c216048cf7041b0bc55f95261f94ed63592858bc9e5d1bca83be15a91569542bf0ad87bfa12d54b9b6a84f32e70f6b09d6b926c6888f404fe3750ad36d05b5155754dfe2f29be7e5a4aa5ce9f5fcd8ec6fa869ca6bd23c363b78bf4e5a30bf533fcba09cb16c76be2d415d7538084e11eb65a805556d16f7cfe53cd81e8850bdfe6b6873e98305047da1ccb412d4ba3f3f8eebf4a1514d4e14b616c5e5a995f27d9ba39ca8fd3ebd0bcac3ca87d62b2f4275d995180b3)))
(br 158
(pk 6 26 0x2a911ca2daac0f5ffbb5b2d572651eee5fa89b72d1c25f794a65153996a506bf4990cbc6b9f3f8e5b6c72df5645b4797a5353a849777)
(br 165
(br 126
(br 222
(pk 8 26 0x333fb1bc3daa4b05484ce5ab194db7c556d0bc6dedd8c811fc944f789fd8ca42794dd3817bfa3339ac9e015a01df12b26ec7f9f17c4a2487b7e89fb74db249baef16124dca5a11d51edfd9fb16bb11929f691895fc66337ff583c6f8fc0aa446c93daa95b4ceb752c1f278f66f83ccccaf54dbd67bd465fb12a987ebb333965dfda46d5118f5764a5f16807a325396f11f81bf09f3e138f51e27e9c7beeb24a3ffa097f50cf7eb67beec8e5a8b5ff29ef5a14ff76eadb4918f1311f4bc54efd4d99cc75f93)
(pk 8 29 0x459eb8787b4efd5d36c5e792f987a14f8c67d5fb078ebaad8fe4a6dd0d1e529940f470da0225930924fbf69212df8f51fbf83dbf9d6d564b23a2f1d7e01257edfaa61de022987cf6255ba8f21ea9c3c457a856af5ba3d5d3d494459acf6a15abc8af5b56ea6ec2643023e8f2e7bd3ea12e91043fac8af1ce2c9bbef5a87e2345dd92daadf32a9ce6492333f93dd5e65f58c75e927ac1e0f4fff66dd17fa7aa6e4ca17aa8f887639d0663a85e831ea6b3d5baeaf32bbaa3eb57bb646c7e1e22fa3e942bb757c5b86e97897dfa7a94e9c53aada4c862e90d6ae1ea0c930e51b7d36a4afdcb2e560d6af18e0ffb52ea70527a4c9fe918ca327fe807c458fe0c4a8af18c91e18bf02f13f00856c7c467eee4992ffa7acfaf8d567e8b7edfe52d5ea4313e84f4eaf6872d444d0faad17adad))
(br 114
(pk 7 28 0x1ea368086ea26ee5bb253e9b3da7c4423db5087bee9d660d697efcc997668b056cffc7c9b6eb8fdbf0a509bba44fb3078bf8d3fcd199f1bd38454e8b6d4b505551367b2a88805cb74a2c8dfc1ed39189c078f49b7e88d7efcbf36b24275328f8b2ccaae954810b1b77871137f29c98ee3ba956d4f9edd2c683e3719fc8ef4e5aa4cfe7305124662fa307)
(pk 9 36 0xd197bc6b6a61fd4dce733d0a2fdbe176a2a7a9c88bf7e397f64861ffd5cb29d2efa638e5660be4bf3f97deb298ba5f053f6a80b3009aaccb550653b5b6b29c673e0e1fbb8d6932345a7caabf03ccb6a959e21561d3e3d634969b0136faabf2f8e4a607f551f1569cda83cbb426f9bf4e731f94e7ebb39b0e6b7881d3642cb13daa491996bfda81ef9150abb8107a034fa1c2a85b57804f50aef14c2981daea8dad3ff8d199f1eb0e589552e37968461e84ac2a3f7fa2646cc59daa7d7c00d38fe15543d9f1790ca75dbc9136d9e2ba2b70c9fa10083c2a3f66179fcaabf8c8b135afc01a7119595ab6bf1bca54a72b5abdb50afa9831566758559e5d53e9aaa0fabcc19ef7ea9cfda1c3f6a95457856551723dc1b865d343afbfcf546149ca1582bdbad89f09cfea658c585f461254e0275bfc7b5aad)))
(pk 9 42 0x37c054f638940701caaa74bb24e6a29b52a9227be5477c3f37d559c5277c4901c97dc2b42cff07804fb7e0ab35061291c2d91e9c44cdfe46b2c70ae5fe8a76f8daa4b972663bb8bb1e35893f11db4e0593f15945a5d522ab648f6397fa133dfe44a4595afd73fa39d1697fd4f0eaf6bfd7fb247b6627b6cf7e1972be7f22d1b96774790f2ead37c0e0adbb558872eb5b3b58e4f07d7f3e11894abb51b5b1396b752ed6ced3ac5b539b6ff5947a2dce16abec3bd71117d559ca6dae4879fdceb4f79316ab28f4588895cea0c865e1e9baec0f66b634a0ce7be3a7ddaab40f1cbfc4a073c8adbc69c6e7754b7a9716e3a2d641b92a194f262ee7ccde2d55921b9c4a372f2fe3c9f0a17a32f89c08ebe2d8d6b4cbee5e0a8f16f38f67d53bd6223d4d894d884f7ea611ed4a5bf10b0a5a803b963dfdf76326da5dad9da8b1ba4d3e533f8ad1e139dfd453bba7cdb1ed7e932990c6e3d47b9ce77bd6455e5a919c53e8f219552ef73acdb70c438bd16b4fa22bd04a53ddb7cf6fd112997a5f82a1))))
(br 155
(br 121
(br 126
(pk 8 23 0x1188c7cacd6e3b04ad7c689b0bf6cddc0da2e1b77c3bed0eeb7c187733a29e2dceec1c84094785815e092a36a5ba43d65a35aab54559ae507d6bbbd245966473611218a83e15598aa3516a9d16243d88c29623511e9fb4727cdada3bc4949c389f8302706a2526eb88919de54288caa2dd9b065608d2de2baed8b0ee60f0bc2f46120f92c9e2b03daafb5835b41c1dc4b7ca793eb5a2c74ed21aa8e833987b830374860ddeafc19e515e0951fb46aa2bce5a3319cb21a8b069bbb1048251b27a48b3b4769d00fc22f6d509bde8b3d396430d91df)
(pk 9 25 0x5ca327b9d2ecf5481c773e2b097edef7a88c72d9c24d62dc919c835487a44f209d09979858e6cc99703851524615ef32c76f12dc0e4f45b3cfa07a39dcdf3558c7ace6b679531e981d73c42b08efeb02edc45786cd52acca72def3d6db31bda73b3a302b186b0a05c7729e26c30f0eba33c853d6d5c67d2dd859cb3d9722e5193c2e973baa9ed2f0e89e1647c971dcf6e3472d7d6d44386c2e2f2d450e9e5426ff0263eb9665955fbd32c7f7c6b091d2326ddc2ae898e924fadcc65ebf0ab30ffe14c7be3da0b64a98db51b7eb04c19cb231eb72c36f160c36a55bbafd05e3aa233b891d03bfdbe3be12ae33d6c1afc56d2e5ae27306544760fc4c38929375c09469b4bb0f0a4d98d191d2e2ace0d8ee9a1e512fd18bd23e7af4c7b73dbe56cc238aa7aa425b1698d8852f5d774b8626c8b6e2dae4568b3c2f1e84bc81e771ef76ccfa604c5b7a974aac2fa2d17bd754f5834e06af43549186dd5355542acc6655e33dad5682e7328f6fd92c5663f557))
(br 115
(br 126
(br 174
(pk 7 19 0x1ebbc88822f5b94f422be1b1189ced0bea423ddd8bc53e758ed160fbed3da6fb2d4ab6bd6249bef1231d3c76ff24b8a1c5a27433464ef0ac4ced4dbd6665195b43db0f0aefb09528434a7e2d77ad9a94369e1d54a2c271d86c8c5efb4f9123bcfd6d32c9ea56fb99b47a227697c0ebb5984bc61e86898ed3e5190f74d491d1ac55130daa48d9855b2c6db062f2377958549a50db6d25)
(pk 9 25 0x53844f4b58e35cb86c5f0d836f20d855e1e5a25c2445bef3d75f51119f0dd529d677848ad480420797f91f2f22e0f42e22c2d61bd305daa6d86d837ace713a48dfa48546fed3ba13cf4b6bcd244e292a3e1721e71e1e3f7aef963bd4ed09c7a57b2524ed160d8885d190c071574ce62a43c3609f7cd3f131d7cd6caa8b226ffc8e203847bde50c7c95456d137a968abb6f7b3218daa3e3f6fb258e972f83eed3a3c97c36a37aec211251cd3c525624f638da8991b629f7bd99c3c4e5e6a88c2ed8bc5be0350e0bcb91d6b950e7e612f06c888e713eaa8227da875f04495da2afc83697430abd45fb2442b5debbe4e2553b48e112fe9a5c2521ef54b8bf088b9776df6a44597ad0aaedb0b06430db32ba2cb5179d06c86d8a89da2f1ea132a5991c75eb93de2557cb7cb7de1e5eabe0fb0ea2224f5aef97ae36e5ced0bb7cb5c3c70ed1207332f8e950fc3d8e21c5fa90261ef6c866f88d9bc9f2a93ca2ceb23092781c2e9705f0e231bf78248cbc4fb7))
(br 154
(pk 8 30 0x1fb2b219da12b6955eb7bd0476ef28495f90b156a488c09db46fdc3c85a794e2f79d6b2a94f8ad6d651ece6529f98e0e118d891d8668cb17ae2f2a85ced4beab03aea0c2f0ac6d683dad79c54016dd495faa46c36efc7b6d3068587aeb1697a9ced1daced49428c9ff881b3f414f0954a638a8123b6a7970c460e28cb9189178553c0f696dd16ced63a5deaccee8bc87c3f18c67e66f7804c69e5485a0bf62bdf)
(br 161
(pk 7 19 0x154b47a3af5dc3410d9109c293f26f4dab4741e81550b669aaeb6128b875da33f5c022b529f3a6667589c69fc85c5b0389424be7b015ca94face5d309c1f0ef8a8adafb5beb10e9f7fd046b67fabc9ebbe42dd4b4381310edea0bfd55e0e815517e1149d32d4f)
(br 98
(br 217
(pk 8 21 0xc22b3da026589b2d18dba911fa9da970abff1163ac8559d7c8865b01cf64a76c550ed15488704f09a1ae530af8765c44c23f1d2d93c3ae0945bf514beaf68d5eff2a0091929b70eb8a8893cbc3e9fa387a27b5ac8bc3d220af87a7ce8f23c9df9d31547d3db1c553d10dda97306748e15f911fae15b5c5e4f11f78a936abe7ae749e3d46e1a5c3a3bd0c8cf5db6dab86d60e8f51c4c070aa31d1eff8866dcf488d6ed1b577576f7b395eb3e31f6b6c72d4c337479db9aa9e3eb6ceeb1c74b53d1b0dba64b88d3db5116397e3)
(pk 9 25 0x3f658bd72dced02746bf0b8870dbe40bbcb1f0c79769db5fd31fb47aa1d2dcfc4fe52f92b1cb4fa2d8fec99257e1d7118eb6c3ee9b1a5ea4171d8981ca7ab21b3d45d2e76a78b94eb189e7a1e8b84f1fa3d53b52ef9de83d549293d858d0cd505ec8f436eca18ec8f8d65b8ad93d49548177d1d4623da8cb8f298d46564a8b77accb61cfa69896954934c1c05aa69e31195ff3069b2a7c4863d70f3de24e53ca89dab94b547df27cb0b291c54be67be57eedd4bbc5512e994a15557bd3c7e3da2a895ad3621df837ef2fdb72a2ff4c867458aa754d3f90e9ffec12be9def78ada76435a787f2e3a2279070f5eabe718559fb658fb4a9fca61eff7ac2aea42ac0be494256327fa8447bb73543bebbf309542afdeda9b67b4c3eaca5f8bd1c2e5fa922f633e9db3a524098ebce98fa63a2172167b54a7e36ca51b67a109845cda97b9caa39f))
(pk 7 19 0x75e2b2b692e7687b4cf26dc5ccf05fe41cbf05c1d1856a50903bd4aaf7a0ae58c43d834db0b4c0e044e150ba7b577c04558ed527781de254afb866fa3110945c25ed82ef5f4c612534cadbe5f012f318065c3be3ea178f3db2e45c05ce436f4752e3beec039e279f)))))
(br 109
(pk 9 22 0x255976d2e22239f19fbc66147e2da77dd36362cd3e571e44b3333a312f3cc2b20447e203cb77cec41f1e472cdac6b28b1d2227919e4461d76584b47521c3cb70db1b6fc346f161c1f213f93ff73dd4f361f9d9be151c27dcae587ada7dbaa8c249249559efdb7c0f2da7588ff0d23e7901e8e9b1879139d7cf07c334707d2ec64defa78afdc67a38507eec68dceb9659be2207a7c67affbba404f23ad8e0cdf23013310613ad063a22d5f10fefc9b7b845ac02fa6509cf2e73bcb73307d9ec19289e44d9851b5cf12bfc7e731cbd88744e331b0bb9c467b5caff4db65f93edba332cba3af911010f6878cde4ae23308bfb8e58ee0c47a7050ecdd126d3ec6f10da110978d48099fdcc613a1e4fb0b4c74b5177253ef8cd5cfdb9ccc51c73e17056cf08cd8595f2c253b23b4c5063d73ab2c7369ebb966d8a0de49fd190fdbe2e1b5b5229b37f19b71384763ee8c6b27fdcf71ba6a9f8b45c552b3dc8d738476510ad327c56d56388a6e9cd505cf4f2f)
(br 169
(br 161
(pk 4 5 0x295bef1299be531dc2a9)
(br 118
(pk 7 22 0x1de508827a5330ac47d6d6fa35dae68b6237e8f8884cecd8da279bf441e057bfaca29b5ca2c6d03cefa913c6d42d12dbf1ee9eb90573ea977267b93d5c931ad9e993ffe73828836c536c72d2dc34e8b6af79688f9ff6d888cfc04b73988d62b2cdfe5725)
(br 191
(pk 7 17 0xd8e32a9ef47deb3dc2a13362a3e0af54919e5dd5f1f8dacf129474c366b636df1fb32feeceefb8873197697468ca35f08d9bdcce72d8361c0f2795b2fe55dd48b102790299b4fc67c0356d63dd5a0db15a93)
(pk 9 26 0x18518833b47e84c46272f2b4c2f2cfb1ea4f68cf188c6d642a92a8ab98d68c28cce3d5ca5c7ec6c7459ccf6b4ced2dcf19c09ce0fff9b7f125c1b2fb0cf895f2e276989f613a8beaf30bb446b4589db3634d4670e528dd6c49730cff388db151f3687a36ed40376a616c74ecd570f18242a8eb81e124aed8bf6469b532b8ab239747485e37398e14e673a37ee898cae84dfba531829cd3def18fa46ce58a217098d96050ceb905a20f9965f3b4ae91f5de303fef9f04e3b70be5a940f32c3672d2cc72920786cbe51138d61381e0f8ff0ec6251313e7c74519b6b629b3196d5191fb559c4f2991f3ae13d9d96295adb76c47647ca227cd96e7952808fdb1bb0070e45bb472d7db11d07cda2f8bf837885df680b62369e4b161cce5112e7ee2789f444f65b622789597f94519084093763e7bbb58ea56661db1529cc61d4d834b7cb2c41f03c174f04f440a5f354e78def5dcf99df97630e6d8837bc24cccb03c2feec60f82b58ce579b27e4ce6bf7f95df))))
(br 187
(br 97
(pk 8 30 0x53bb648a962d50aef92c0f1115d3d7251730b77c9e561289ef59f20792a094e2612a2106ce5ddb546d64b33de19a7be94d760fa0b7ec8075ce85cc9138aa174f10dcb31a382ec3da66abdab928fee8366759a696332b6f96e73463bcae5339f882ae9bde72d98b6572d088aad6d9d2bd5c3c94b4249edc6527e5b0e0e577a5c77bac37453b68127195cef2a29adca5735c866333bcb1239fc7be52a58f989f8b387e51bb1b5aa577bdbeb94b11103c8c3f7b4e6b9258b12bfb42943a8e8be43be92f5b3ada4a5b8fd724bcf023369621f396d8b5509a47dd22a078fcb75d8a76d14dda7ce79cd924a1ba63b945b94f866491025ca256148f85c53309d0f9794460f748fcee90c374465d92df78ff92e4f9effdae5e2c3a9bd444cce585)
(pk 9 29 0x14abb0b6332dd6d72caec71b4b5188fc5d2794b85cdb3b4f12313984b46d7207923ff226fe48cef0136d830d81e5882c9983ff15cd5a3871efb142610f46612af76eb845b67908cb849852ea6362a6ed14daa234e5d729a88836c7a46d1366d9f8ac994917289f284a09b60a177894f0e235c94c63eeea4c6cf71b78d048581e63533df0814c7ee7be16385d4f45623062db8367f9056177417467cb32daf94244e7bc15aa09fdd09d2ef82d409e7d692f06881f6def81393ecf7caeb2cf768a3be72e1319928249edfe867f845fe75b71b5872349e987cbbe527b68b090b90d8eb9df1edbd2e9bd63284c858f6e58b63395428249f842f7d0f13eaa8b2d58edeaef18a54e597a231a2d0996aaa3f219b67683ee7328f64424b572981f16b3d394ef71b0fca21668330fac057e103f3da69ef5))
(pk 0 0 0x0))))))
(br 158
(pk 5 11 0xae1113e9f9cd927e550824a789ffb387aa25)
(br 177
(pk 2 1 0x7911)
(br 191
(pk 7 23 0x1be7b92e9f18fbbaee3d0f59436473bafabe6fcda09db1b4b8c7cfa3d21e768aac0752e325349af99f36f5d9caf20df3876ec0f57dfe9bdf4176cd64731b9253ea11581f0855f72d611e975262f19bff4c779ba827ad1309583736f7b9d769e63b0c7b8639)
(br 156
(pk 6 31 0x1ea84772521650959da2a9fc965095bea89c3d7ac64792f01eff2a8083b0973b7a749919b62137f233a53147cedf97f6b85e1b3e94ec827975f7ae5a47947f360df3be42ebb)
(br 166
(pk 7 31 0xcf5f548f28d1eda8dd26530be43cf5533f3d063d83e84c4363526374783e0781dea4af91b0eebecb328be532bae85932bb89c480ebbba892c9ec6df47afeec3343c64f31bdf23eb97a89df25d3d9e455b1adab1cca8b35bb88c1b43258d55d3643d1e39f58df5f0a1d0903a3f9c57172f542218eb9cca797cb8790f2f412141f9e496ed89c4aa6dbbd71e5754384bb617f)
(br 107
(pk 7 39 0x548da7c5711cb4d6552ebca945b1eb25b133097fddc96b91ff7c9fa2c65b76a81c7f4e6d836866dc86f966b4612e1b36d8fb7f7039c45b3ed913ef243592f27d7a11fb8506f18df155edd9235479b6433c9df0af9b7390e45e2e0da5f763879b79c1bf914e5e1b4f13f8d7bdbd76cbd74a9cc3ceb2079f435bb10d5c8ec19e47a7f45bfd8753)
(br 153
(pk 8 34 0xd45e7954802f71b386353ad55fa94aa1dd6dea572ee5d92472fb5bd4badb7eee9e456df7f9c3db9ea9e4fad1d51011717ecc75da06c7eaaed9e4bada837c3c87e10770afd7a7b9ef3ebf2f15c55ea95f30e34377050bcdd268f05f7ec670f0b3c1b6553ac2232ff6492e9a83f2eb577d8e5ab220d832f5f064cbafdf8bf3aa57ab6ac2b28b1b16f39925e5c30eaebbb1e1aa7c941b0ca377e0a7961775165ebde7dde85e0f0beeddb61d4c230f15a90e5d6ab7745e04cf24f6d4fabe43d3e5e96b0bb69083776c6ee7a2b838791e73d92ff777ae30bbbb477971df86171dd7475b773aedf2f7a6d1e39a7)
(pk 8 29 0x2f54393f8c8774bce91db143d2127dda7d70d9e2515443e7c09bfddb16d8e4f8211697bbbf8abcc2f71bdd89ee3b569de365a44cda2d97ae91db8414fc0f7f3d73a6dfef5c1781e7b262fea8954c44cf15ae66a67fe7986e415fcdf0798e4ad50e95739bef7bb5087e5fc683736418d5f758853051bb3977cba07bd44a9b5d8aa3dce6b2c53f446fbf8bc1c010af92c362f5afee3f7bc772b49bfccf5e9bfaa1794c1e17dc986885ddf0a61071dfd41e8b6befae716336bb4f1743666070af08abcfa0dfda4fb582bfdb149b19516dca7521b7e43f2da03aa42d9f7f1fb246d7729af8effe529ccd666c95d8a8effe9b2832514e4c7f3af92a6882abe143f89f7f33775f15a3def4da8a4fd42a836b59ebea221d36f515a4d3dcef239)))))))))))))))),
(br 143
(br 102
(br 164
(br 126
(pk 8 28 0x13c2b4b0967aeb88cbdcf157a9b7d78ab1cbde3d3bc3dc6fe259de3db688cd4ea632b1eb8a8dd929b7890e3c4656b42bfd124b5a688e9b6f06f63a396b5efe67111a8d8962f5132a061c918aee4bae4623a7bc4c3bf8858dacbd48f37bd5af7e97d36b2db5c9d77ccf1bceb6f8e574ed592d33fc4bd1e97ceb7e0f4a9e2b5b54dadaa16bc55988b5b5525d26592cef3a8e48e7f01c1)
(br 121
(pk 7 22 0xbd31ac6277ec6a132cbd334623b9218889afe5ec9abe2f915e579c1af39ce7a4749d52691110e032e99f99ce7a96a5a9cd2c624f3750ad916b9c19168324721f2744c4564be13fa11b194734bd49ac7be4d9ce3547044d67)
(pk 9 28 0x9b66413ec9f235f48fbf9d48f15b0bc6f7913bf355b1d90fefb5e84ac63bf55b56f633efd722484a41bf310d5bc1891a797197aacb1987969d4e2f7db43d799e6be7544dac18bce0905ada4f5ae496b5cb115bf313ec2b6b0e731bf15a311af35ea842b7391b3e798ae9273bdede094b45ef3e7a42c70d8ad3ea49bc0c74a0e7ba879ad3169054ac06b926b3c47c44b126e5ba4b2c9b97f72590332cd62b27285cebfdf07f3f4d9fb5a2ed4996c6042bd962f18f3cc8d2f60bf4549a6f6f80cd68e1fef67579882bdb59d5367f5932cac6ba919efe5f5961e412d4726cc44bdf07e62d215ac5270c48d03b945a823ff389527018abc69c0332cbd33150daf608d2def1594a9c443d5a3fc78f61246d2a88f5b7fce6911a5a8e4791b0423cda0ef8d78f51a506f788d1ead411b5bfea3fb9cbdc66fa4ef7ac99a84aac65fb9caff42f6dd0ab15aab19a57b3fb7dd47135f04c42fc0c6222472fcf79c03938b59837ea5fe33497fbe7512cead66a9e33c0dbe46bdb1bf54e336f0d97e4a4d1567)))
(br 159
(br 166
(pk 7 19 0x8dfc725ee10abd368d1b80c6a234be372f4b5ff1e2d1bb1bab0f9e67b8849e4221d5f7f0ecaf5496443b5b21f1f117a4cf750e718138da4b31fe6148df0bd4b40572675493ddb6f97aee90e3a235f9709e7af7311e6625f47cc89e12a9a70668a43bdd4ea927bba3a751b)
(br 174
(pk 7 28 0x4623bd61c7229f77748e791b99d528993cf71279b3c6e4f0bb1cf3d27bb48dea6bf8fe3635057ef1e3fbcc7a4f750e4757a2957a8d3f48e2f43d03e6353aa4e9f1291a1b6b0fcfeb5791a3afd3599c72e1f7b0ffee1b7991dea7794a57be1ee649931)
(pk 9 31 0x813d54bd60c97c67ea394501b5b3a8f35a034d8e27adb0727a5a296b603093a9d143af6690f452013a2876b675019a64e228ad1aff2788a46e38cce31e4f86d9e5fd786bc72527bb896a2bd58e28701af669fd1f6693a929ee3ddf24f32310a9643d5f2b4b996a9328c47500ecc9c233901ff1c4dc5bb653c3ab0f171664f3238932b71cf77eb7de6ed91264564a0d97d663c7e9e8969d4a092f9ee7f3d1558d4649ecd8fe0987b3e7989efe2df71e8dca4f313cf43d8f1a97d137fe1c9fee83beee21723e9cf76b05c7a0cbba550f7f4d7d39c8bae7a9096eebd2e9bdf4529ef63ab4e127ca523125f2d3cc080ca72a9b4cb1c9e149b7f30e44b88bf7b1b7f323532c94da9e3c6a2691a529b93d1eea1c97cea3a5d78f938e24574ef92733d35a462bd26ddd12d2bc04f25f3d484debf8728d8736c794af1717cd42f57e3dfe5394e9a6d9d12c8e4e2fa344d53cc94ec933aa46e171d10e63e7bf46c464a112f585bdea9338e4deb88951e3d1df347)))
(br 155
(pk 9 30 0x2b1cd3b56018b4ad547d2afbc9b0253ef837a72fab6a7fdc8d42134e23d5a1099c06d8bc5422aad7649dee944e6c45eadefbfd9e028e1e827cda3bec9c7ba3e1d7b1288b7e00569eaf6255fd929c5fc2b2a112b0e938b859b942ba79b6484975c7a6b593492d429edf52af616a7df942939f9efab1299dd43347015484955fe296bc7b514394d67921939ab76ccc9a90b3daf22af8957e7543c234776c2e02bdbdeff639dabf6ac5693aa48adb0888b27232d5faa44a3f33a84563a9d7bd2e3ad9f314e29d5889f59e6da4e11cebd5b5ec93310e22a90934bd6cf2d49cdbf7591b3cdfe2b5f91b56756f3dcb43d1cb7d3e6701b21718eea52bdafd421cc9c4a4554888c48e6fc61497c5d755390e4f4f31c9e63d1578959f443d7e9e13cf67c5a96cc9f1cf49e2cb308aa72025f6c5bef174bcc0ced8b40c4f16af94b7c0355d5845c6553ccbe3d290a53c29115ba8e2781815fab2580b7cc73ed62289e4da29e80e84f5b562d7d6c405d243c2439124cb6f9be2b5ae8996265b578ca7d5225f88db4e0fedd49c25ef53a84cac69f6fe7)
(br 161
(pk 9 36 0x39899264bb36d61b62621d3e9e7f3bcd5ae5661e5653f3c7fb696ad8aae50648ac6456021246dff26c059e99b9063e0ca0ae56dd3e3d632f2747f3ed27159f8ff4f015b48a1fead32b31e13efe5eaed48aa6e019e901ae9a4568f399999c043c122b1cb4794777665866c6d26f8f90d2e2bcf26ea441595d54b09691caafe44f246e4b99399ded5ada6adad923ff4856424f2dc89f8589e0614be987836a7c9c73026908fdb3c9f7dc03649b3fa6608557fa91b99c5d41bd82a059e57e2361ae6cfea90a9e9c8eb4fb24d6ff338fc6ea56f39cfea9595f11c023644dfc085ce39593dd7a3f26608dc4a695ec487a6588363244cfc6e5f788e47443d092bc1e9cec2e990b5ad75b4d2b93572e21cf69cd3c973a35c147809bcb912e25494d9cdab34daefe22ac92cd22bb133b246f73a3cf7025e8e9a4ce71591ad144f82417ff10ffd2f12b08e6f64aa99de2deafef8543d6acb7dd05d4df239a456cf17cb5c4b3c7a9b19b3e2623af4d2fe23ff8fe04696f19ed67f1f8a4673aff1ccc9ee5eba83ff3f8ae46bb74ce21c7a753c5d637d5a685a9e5ede220a65eb3d2abc7bca27efa7c766cba126f2faa46e2531)
(br 171
(pk 6 25 0x378eaf565859fee149a64e124f237563a656385d8c88726bfc458564ac55df128c48d52ed8b79db16bc468e04c8a97)
(br 165
(br 163
(pk 6 22 0x4fb36d335cbee6f16cf9ef1594a26ff27dde4b2c8b7dcfc7a9ed84ded0e5b0482ca1b90e2d5516b38fa30dfad39c9c14fbc78abab18d1a4a679d)
(br 107
(pk 6 18 0xb958713da4623ca33a6135d70578477cff323f81175e4246f7219e2bec88bc63c972d4791575fcc61dfd7b27ef495e4f7b82bc459c1fe1dbd9237)
(br 99
(pk 8 28 0xb9152aa7b25213489e0629015ceac753e4d6349c264479d2730d94f5258d1315998ecd984b3abc9216bcbdec682550148443999342937cd6cf4840475e487cd852568a3313c540f7a3d7ce553ed2734b189f32df1a80a08cd163c036700d65fe3a99bf20988cede0197e9e47bde4f0f78d0415e2b32670c5bc6fe9043e121e2b1d36c526497921b1a3d691e8e5d7de8036e91eafdc73952fcc6a46f115caa5d203373a51ec6124f386f84a945796dcba67774dfe644cb94f290b24a3de79ef5b5655197722a5179c67fbc1186683485eb543bf69b4f7f)
(pk 9 27 0xfc110c6fc06652299ee93cbfc7846e213ba37574658f747d2b3ab2fc1763acb1a7c44671e3ddfc1e5157564b1a8c574d603a9356ce7b9b91a26f9c038f41357ad85c9f9722b3c90b3e579cc44b201bdfa5fc8f1a9ad8d6998c3bf918355d6ac5d5533bd64bbf67969ae269e230defd6259738c9f763336787f8f01cd8aa0315b5ae8e9ab226380eabc5efa78f99c6237b9410bcf208d67b3349dbebd8c71afda1ccfa91291d3eba58918dccf4b8dd7b117933f99ee669399d052e172d113acf27ff99ef6d13af8446b1018977921e799a9b6a93398af6aec8e97f3e3121c61d3c96df3e9e504ced58a58ce9d19e732ceb4f935ea411749cfca14b578e251369edf451d04acb7f346447053e791df733ec82e453f5d1188e18a7cffce22b2171d1fbccf2ba1d675f91a55b1188ce9bf2d4f3c9ac464391a37463f4b3c44f2bf8f3f6b10cf1d5d76c62b28f2a47c56c8dab1ae7cce67c4d2171f9b1925c7d5443c2133d3e55e74dd72cbc9218fb9664476f))))
(pk 8 28 0x46db4d68d10e7f649df653659f13cb6f45eef8de8df3c34654b673cc3cad7e79cf93fdcb31e4791ade378de8dc72cb3971093ce42357b3bc04f2d4385bd3b4aa8f798e5942a241ffdc9666bd4d1ad8cb4b28d338dc5c8f598987ffe17b76ad5f9d13d8592f109635c9fcfb33259a4469b8085c747ef71c4febf2f7cc6939938e27799968dfb256170ecd99eca79df97a392ca79ef89a3c4bff37c118e0315809ac15e89a7c2e3ac9469fc941e51b7e0bd6377b91cfeb93386ff8e15e832226f3ac22a37bbd5d5e6711edadac72a96d2aa126a5f5631)))))))
(br 151
(br 146
(pk 8 26 0x4741156f8368782d66c23f1b8d853e2f58d4727f6fd9638f4290a8a7f4ff0da68cf54edc11fa958466331b791375fce7f9d6b2df1eb0b1d2e25991ce4ce11b4bb1c7a35ce2aa195ed76daa7f812aa95ea253ff08df25ef75e6f4f2f780895eac72b1e832de94190f9daf02671478e2aa76de40285b1dea374b9579af82168f65d6fff955d74e1cf7d1e793e96c31d2e8e3676c3ad54fb75797584d74792cdb1a9e48f7cf15a612d89455eb757fee1b502f77e954ce36232759746a226f15f9fdfe3a0cf7027b452971b3ddbfd201fd4716cf5d9388f62cf1238eb2a8adef1ecbad79cf7e842e91e15e8cd8e4baf7427ff3b08dcfdbf3fa64bd5f)
(br 126
(pk 8 38 0x18046de3ea9e024d7500eda8f00caccc9bb5c7ae556bc4c2ba871f7f424ef8fdb119df9e2ef38aa4b5c36fec98b1e91644b759403d7a5c234e250360678835c6cf2e97dad635c5ad76c489dfa3d8435eda1aeba0db3df19d346ffefc83752251d6fe279fb8e7938a3ced613d31c8a384f331cae436d3c6c4af93fe11e8b67d26ad22c03158d8099d527123b6245bf894c7f926ada3d114be984b3391c061aa79e37e5fba8954a3697549fc7af9825b5724d2d157add15a3d362d8f585f6b1d2efd1ffe54ed36f0870ab0f2d751cb45b38fe15a0ddd5ae718b4af194f41bd319ff5184f63a39dab5c7b1510fa136c7a356b62b479c5726fa6afcde7f6bc55e755ba639dea9129fdf45b415f1bc8fa73a9166b3c96889c4dff182bd)
(pk 9 29 0x73ff97c6fe7bf3ac52ee9c5fe5d2ffded5319d79a57b2cbf69cbf3397d7b82a14c80c945f4f0de295ed646f8299256980d84b58e37278d9cf726169f89fe1b013381e5d9b13f7c5f2eaf4ff6f93d4e5ea3ce2c7157505282611fb85d62c75d34bbb6b4e2fb43ef09bffcfd3d6f4eb3f6c86b5ab2fa5d3f57cb2c3420f4ca976d58609cda6c77e9c4be0c955428c175e305af46bd0aac97a834e23a508bc25f0ad3b439cdaad79d6555eef869a7804dedd00e578873daf5b544621c6cfede88fb65f17ce204c4b02c2d5ff2e83fa72f4062903cb75e1e97c94d323013cb1aef5b54b714bfd541b35dc85bfbcf59f4e2d52fd83255b473fe35ef4045a7e908be8d726f4dfaf0f70fe8fabd8f6b980cbf64b69af1ca7eaa565af12818d4047e332327f1b8465748ce3166997a38afacb544a35deb01c12ca088cff7f9cac06fdb23e7ff2abde716103d4235af8aa6f53a847a38fbff4ff53be94faf2876a39ff4fa711bc594fbe53babd4eb4d)))
(br 116
(br 126
(br 133
(pk 7 32 0x4e6f5b547e24b44398af7746c47cf2f4deb2690199afdb10efcaa45d737bbaa91b67a31be088b6fcd4d845df1bca9e88fa4be1ea698e2dac8d4f2c525ac9284db161d36769b6d34166a3d52e9678957e4f573180f14cff3)
(br 112
(pk 7 17 0x5f8aec567fcb621766a9dbf76796c58747ae552f33ed6f2a5fafb0b0d8a92a15388dd0ab791dbe6fc599f6d06d6db91d51ebfc2cf314b58b9f3678ef32d05168f2bbaa6d8353b348f13f10e2ebfa74b3ed73f4ea2952aa4374d2cf1bada78e1c34cd8da26bf4f)
(br 100
(pk 8 34 0x2ed1eb9388895cbaf96cd5ae2b66b907c4e96f0d86bb0bf523de26a4b3bae736a53a6fc6e114f58ab2695ae170da946ecdb94b5c36f1389a54a3a172bb15185737f888aedf686e8d504d6768dc2ec57933488fb9d748fae562964f4ae17539f58710e89a78459b539c7f44f5f208906c9a1b1d3cb6aacdecd16d8def3e98335c56ca96e2f46bcdf8937720261d36e65b56235a267ed92f47974e8f37fc86bad0602d54dac7d72bb459e8e65b5f21b4f45fda3e9bc366b349b8687e75cb75c85d67e5b53e9ccbea71d35d286b61d73e2b6e163e754b761638f8b0e6b5c8913efc3deedc66b1d2f542dab438d66a1bf531d9a3a375b4bd7aa59b545b1c11f2e247c4d04b11bafd9ba9165ea09af575aea57eb1478a87f58abe2f9b8be7a23bf11f3)
(pk 8 27 0xd335af97e96d887b044137bb11aeb18e87a2ec19779ab9441129cdb11dbf6297f3d4e176fd52791b04b7e7e4fadca877da7697c03e6ea3aa6b0e2edd4e605a521778a4cb228e71345f996594b2a324d037e68e5f996bd0aace32edf22a4526e99160da2645aecded30dbe5d6fcd665dcada41461766a9fc4756c5f69e2042baeb946e778128cbe4558a4d61c96a76661c8d3c2fdbd028f59f144e6cc759fd09))))
(br 112
(pk 7 23 0xc1b15522f5c57d9a797e65d0492d6f2ede6127d653fc877f45f0bb154efd020169add7bcf637075bb548f4de9b78b376c36338f82b907447821b09203a67b5eb2eb1cf2dfa65a599baf2349ef56fb5527)
(br 134
(pk 7 32 0x1b3b6375b5bd72a265fb9b0ed8b547e02172f9ac4b1b74968b65417d2cde5734b77c975b159399a6043f827996e8d8c2e2499c5296e4f32904a3fbf7ca3cba7144d6d0935ba8bd092c4e4c3a657ea55750a9cbf1cfe89927d7fa6c6369e410d8bd2bf9ae4e8eb3608996ecf54a2d6a3deb6bc7b41576686d64b1bf2353f88ea8d)
(br 146
(pk 8 37 0xfd36efa713b5af0265d1a93e5b3bcb71286bf13a2bef94a9a2fce90e7880b315cf5ea69b288b1d7cd3794584a5ee2a6deff314b543f820226b9ee293cbd78b4c36bfc62f44b420dbf45c41dfa707a257d3b14db126be7db15491bf59e9a1f4ae35fbcd04e42e98723de572994e61703cd6f92791a093ae2443aa444749fbf331b31d5c1e5e35f91887398def8cc9e7a016998af6797db11e998969c6b458e91b185d4e4fe999)
(br 121
(pk 6 29 0x1991e2413f2375aefb4d629a55ab6ead824a491fb629b44d523da679e46778d677974ed54a6cab4d2dc12b58e04e29d71824b5363ffd5f86f05aaf5)
(br 78
(pk 5 13 0x411b8179dedfa46b94d93de2df1f8a97a4d)
(br 111
(pk 5 20 0xf5fe9575669b65e8d4525f2596a2da615bf44c8d1e9937e087e8d)
(br 99
(pk 7 21 0x30f7b2ac65b6ecb77ecdab7753481e8f5db1c2ae6cfbf23268562c2b3601658ea5e9a404e2c2cc1b2c8ce66b23ef9e6c69b66636997c9a3517134b69c5fad2696f9a1f80c134dbe899968b3da6fe330f5b54ef57ac9aef)
(br 154
(pk 8 35 0x48456db8d9ac7426a7134ddd4d6d78ead70df1f36731f2ea964dec40bd5da747a6b1cc9de1be3c487bddbfb64e96bd7d077da6a9232d048dcdf7114ac8056b1cb38a013f4da0aa56bf981db8f7fe4f680a0ae51363dfb1f92cb72c4b552d323663cf4d134d974758c2e7787ffa8202477e1c4b257cc9b9e0eb7ec52a825f81bb035c8c0f35e985718fc2504def63782f4af9aeceabafa62acf6b6a5d2dd05af61cef1d7ea6c9beb075bb16dc1febcdaf47b3506fc7d4b1a60f79aa5cc73fda4203cb6f9ec4d6335bc7d411ed1f65e66e79a0b4d76b28f0bb1d8acd0e60fb5c17f935976f3669baf6c68c2a37333f074374558e4b35a3df5af6297d4e839e17fcc489fcd1d9919be78725)
(pk 8 31 0x17b1f97c36293a8aba5af7cb3dacdbf528fd1e821fa6fbfc6d78f42e38e6911f11e92296283707e4376b0dd1a0da09acea3f237cc79c1459746c2e5f238a5f51eb69499f153c8cc1bbf2ea7315633092047ed89ada47dab2e92c452837ea93591b87209d56d3c8ddaf008ee34848c8d1574e788e37dec497e3ab6a3c7ec397d1374af6752d4fb3c23f9894b3e47e73411eaa4bec52e92c13e611c131e36172fb155254cd0ddfcc99a75a10fb334e4adf2f49a9b))))))))))
(br 165
(br 146
(br 155
(pk 0 0 0x0)
(br 133
(pk 8 27 0x3ffc41f84f88b7df33dfb9b315e89be436bfb5bcc52b923443afcb144df25d0dd67bbc3ff8d499e6a43220926f3d52418449b5d84d75c3c90e7bef98af1aa10847cc879e33e5db9484c1e46427d21ad684b7eded3f5d726e42486e413f27884a33993e0f31b0ef9bfee37f8fbd6c6552ebcfacb326c9d774e793f7e03ca4b7fc5fcb267c5b188896523ec12a8579d753c7592cd30dab423274eb7912fa5ea3dbbac712d367f00ff8ebe8253f210a9067bfeccfa535e4b07826e4f7df3b784f5bb621deaf79cceb6bc4aff292ea0d3860ce99f218963f6db711593a7fd52485fcf1a729fe4f1bf1a8273c475970f5245279635d8f)
(pk 9 28 0x7b8a65d76de8dddd3ac4475fe3daff3d683009769cff1d6614f6d5979549ff8310e7bc58e88affc4d3128d7bee7c96b68131ec9ba76f8adfec60f11deec1c4c793dee92ab1d7f3e9ca42174a5dbd00ffb69d1311120912b18fd4f04220799f4ebf64931ae9ea7a8e57d31896094e249bdebbcc65833c44380894ba526d0f7eafa91ba37f1758d7b1d6749e34ea5296a58cce7ce912cf243362e83464db3df27bf4aa54eba4d91dedfcf715ac91cb1633afa5beff259ce7c7ea5114d93ff2c91b99aa59f7e6f9fc337f909e23770e7f8dc79df2eaf61266a7e3f1e15ac9d64662bd7b6fba5873068f1bcf9e4ba6a6b1fb370aca425c7d877c8876492e8571e223ee2614cd949df11df88d1efe78849f807d939fc430f9f1ec491ffe73a597b7591b3175c49fe130ccfb63acbba02df231b54a433f9b82bd134dafd099750f0bfff6f8d77a8da973fb8f9ac25f7d260d1e359b9e37e039e788dee50ff3e89b196dd8a04d4a474af3e896f58a4ef8b1aa133c5be8d2e259fdb75fa7d214da26df21c9722c62439e8b7ecef15ae4374d6ba2d25f727dee1ffda31f231bae544d7ef1a9f3)))
(br 126
(br 80
(pk 7 18 0x2fde24c8eb43bf5f6b3c0c7e13debbf39a3265967797e756678b79a6828f5b53ec64624035fcd8058f7c78e111f33c59fe3322b3c5adeb30f1f9836f9b8036fccfbccfa5308890d2e899ad325d4db7fcd923a857a5e237bf3c5e752011065d7eb7d328c4cf883740dbc02018f336f898b)
(br 58
(pk 7 23 0x170ad3d9aa7110ea9e3af8c78d78737e640a747eec788a0ef9de21cb4eb1331feaa4bf4de7846ba757ea7cd2c39e5324a11fc5bc76cba7963a25992d44d844452f7a4ec682751235b3c0f1c5b7ad8ccc6a170a914b824ebf4ef5daa59289afc9a4ca34784bdf9b30b7be845a647479e45b4b895bec682665df3)
(br 190
(pk 8 30 0x9b8b4f3522d2cdeb9b1c9aea6f79854c7c3acdc0856659227ac45b9b68d527a99ae89e1a95031648fed7f0a9eafeef38f854eb53a8fb7a43d2e46bb114276568528e5486ea702fb4ff2bc3a9ba6cbac911426fb552438eac935998dc43fac23e9251e532740274ba96e31c9e5ba5b588dfd871ad359224a923789eb75898e6b27da89a6d98fe9d7011ab8f86e8f38b11dfce65a064db1d8d2ef521edbb7a744f2eb18adace93fa30ea197e026e2e9190c944344cbf5d1dbb3ed308b1665d249b27335b1d215297eb237253ccbbfb5fc7f9b1fd3c7f899bd3aea072bd5fd2bdc7cea2af30dd1ab54d60dd029a3ad164314ac96ec39d44e7806dffd)
(pk 9 26 0x12e6ce6fe58b5555e4de491d4fdeb09524dee1c4a0677c6a3c73c0c046f73fccde2e9d4de58df8df9227bcd32bfe91d2b203f13a8fc4f666f12a6441df131e23e6c41b7daf77482bae97e99e24dec9a70ebbf1991654b4ea52fda7d9ef2db7443b439942af5817f31c11fc493cee998eb7ea3ef8b4ac316588d3eb6bbcee8729965afd093a8ad32d0e4a1532a2dbe0612a2c9a47bd455168e2b01e98248b24f05ef3ed99be0601811f74a2396d7595208eb4701f58bf4fbcdd6c380c24fefd3a9286bb34395ef49d64fb7ac0175c16ab2c560cb026669758abde675c56dfc61280d36f13f93ccc75dba7dbd4472a15c6df15e870aab779ec03249c363e67a3daac91a8231fe26fb30c76a78b7bf4d6751ffcc7fa90d4b693e631e754f0e6547e67adc39f8ef8a48ba51a8bf734f11d999f047333789d254f945336eb3d4f7bcc6a6f1bb986bbe7eefd137e9eaeae9d0e3ac311d4f8a9bd1379df928fe5d1fdcd137e99fac369d2757f336fa42589acf31cf7fc44a67957ebd6c94d810e6fe4dfacf5f145b243ffadf8d4046bbbc3f9bb2449dd19ffb66d5358eeefa799e9a39bbdc7c244de912cc95b))))
(br 134
(pk 8 30 0x1ebf0323372fdbccb44dfa5d524ea3cdb6b72fc951e75b7acf6a9acdc8cb12dcf2cff7df498301afd2c5fba88e3e944ff3c2600e7ccec857728bf37223a46f7f523780d1c25c38ce6cb94dcc848fb0da7e7f951b918ac9f1fdf8f2cc25fa412d7bdeb1516ccdaaea4c8acea7374bff1a7806253cc4bfce6d21a455af4fbec6f67c790448b6643fd52dcc3647db3021cc2be27fa3479df320791e5613e6598cc94ff116f0948da478b3b91bcdce967810e999f7f44f2313a61e2e99bff019eaba6f03c03b90a8112bf46e2ba7)
(br 118
(pk 8 24 0x79bc257515ff3a9358ee77aa42f31534e7d6d7f23d1b5e2db34d3b2df45b19aa3cc0c94fe662a2dbd9a6b119ecf199e664d37dbc54e6a8727288be5ac36d29f207a95eb3367887bf16999862ff627c0775f9c4b35a32ca18b4d3e76bd768b39f1998b4cca8cd3447c45b4e6efd1fd743d83a52375abf19e35b49b4666b1c8db60adbef5e07f2c59e6b9e734d042ecd45b9c8d871179b7dad643f94d38eb4a35bcc75fe7dae536463ec4b6fe91192a954f7b0ebbd1173a34b3fa7e7494e471ebf0dc0c467f079f5059e73ae8fecdfa1f68b157da66f5e1699f54aea14adaa5698137acaa492d635e34f)
(pk 8 24 0xfe43aed8d2bdbd04c7b8fbcc6a0913c9641a2684d8aeea6c4422de78bf89e0f99227525ec439b9efbf1a6fef36ddfeda85c96c67d8d57ef5b55d47acdd6474f6bfdaa04691ea558d4eb3f5ede67d994057412699680f12c6828f376488efc8747b1b8f92cd265e79e787748bb63377518ef6d65fd4874bae34bb4c45526966b78cfc66209997e974d334df6821ba35d8d645d29531c4cbd9a5988c6be7e367a1311774556a3e171b474d6bf2e88769a0cc85ef1c791b3c44f68876d564c46d4dce6bf60c9602cf1121aa79dfa7e4a16a39e23a9fd3c7ef4cddef0117eea22eda3c94fb826acf9d3af157e9740cb95eddd529e5ea7f03cba25064aac76ab5e024d698fe2dc4950193dd34edf)))))
(br 95
(br 164
(pk 9 27 0x19df92cbddf10eff3481ef1bb5ed6456717388f47632549c24374687baf1fea5fa9905615a5a6d498f78897beff1b9a5343749c7ff75f17ca114929acaedf33f30bebf79f3bdcbd820f77d3ec747ac8a423fbdf9d2540f679ee2457710fc264e79f89bf326915ef649cbd95a78924ebff19239eadb30ad65726daa4deff33148dcc3c540f34b3c9bbd9ef7f7649caebdbd44f2b130bfee2938b1a099ecdce5fff8ab34af6b212658fc94d4291a93c5b534e57e7bcc9bc2b59373dcf58327239658d057fe62fd7a57de1de3ed7ac6b97f2393c6aacaefcd22a7556cdfa5df89aab129b0bd2ba877f833d558c7d4942a66a123bfdce93adc2b5ae5e84b85a67dc310ad7ab91512bac82f7158e446a7bcd7ef1136e4d2c2cfb1b907fc2bbd8b6df9debd9fc952c49c6af925b31cbc4ae73958dc3edfcd24abf0fe64994f17ff4253ffb84ad793dfe6211afe696a8dd3587ad)
(br 159
(pk 8 26 0x1b65e935eecab236f0afa6c5f2b0e21315e525e4799f08afe371fbdc8eb44de143cabb1b4623a3fe31e7de4f7e9fef719bdddb48523e4d065b977a6d9f674bb02c21ba7ba6c10b1d3efe4f0eaa8dcf41d5f6326569b098af228be7ac7478febd3c819611e97ec8be1d5ec120bf6f6726125e6cd48f37a7a0e9b6fe5e832436f9d26a9bcf8696337093fbc86ec57804f412cd1f64c3fe250e46e5ec107bbd1c9a87209f7fe80dd392f5c7d778d1fb70d46f5200b7c567a43daf10ec92f514832350ebfb191c5b62398e7b0841d7f9f13f8e2ba90c63cdbaf4db8a4cd3ffabfe63a5fdbe454583887f462573d6c57872f2c6351715cc30527426175488799)
(br 156
(br 170
(pk 9 25 0x36a04defa1bab8b7b94242aff31fd98b74d7ebc471250df0b3cec7c7f332f42ab1f5ca41bc49b523fcd89b724fa796b91d75d63e4b616cb173271295c8e7e3e8e9c2cdf7e5faf44ab5c4fb419367e0261e5f92cdcbf7f33cbefd30b3d74883129fcc3c76949bb1f389589a4f3796ae45767321ccadb52b9fc242b7d2f4574d17c7a5bb1b30ac964709332b97cff3e33fd0fd85b889b63e61e720f5e65baeb958bd7f0a554fa13ce4322e213d8986672251203c87284739ef10f7f47ed28fcaaf597a61e3a7f78cd866728e2b8ae6e047d0e2136efea15f0f47f125f76dc7d362b0a67e3c292a51efe399c8fb377c8abf65d754929eb4f0dd7b7e16bc9ff8c7a1ac9c9f6524ee6506f797e0665143a57a563c8faae5f95a59fdb5330fc4857183fc6c3c6704ef12c7d9b81052bf4bff16eff4c9bcef2f47e8237f584b2b509ad9efd228499bde82c67f0df6a4b7b)
(pk 7 25 0xae02cf799057ab95520c9b73578a7c290876d84b24af5ead6c7bf335b35509db3d05407dd34ed8d65c3abf1cab89a572a8b92bdd2f30150afc8bfabe1c82e7ab42293c6f85e6a94fbc8722ba6917e7ef17a2f4ca3d64bb6d6ccc6a9750af8a1c74d2d8f1e4be3db27e8570719e7760caaaa12b8f679a3afb1b789e3d45cd83941c26f99))
(br 200
(pk 5 15 0x61e76f85daf2abd4879344a3150a6c04def7)
(br 175
(pk 5 14 0x285fd7cbaff6f8262d2ec77bc377bcbd26f3a6d8d3229)
(br 85
(pk 6 25 0x9e13cfc8baf5b48ef33edfa938e533ceae695fbd4fe023ffb82975ee67e82f701f790599ebff004f568027b8457f137d34fda9)
(pk 9 30 0x23c5729398c71e7e47951fc9673796f1117fcc6259c95857c69e0e63ef6c202238a4db738c4d2df057e6694bab87e971d52bccd2bdbf80af8c64fe73eefc3f9cde68f7adbe7bc320279aff39e77e2d87b877a2288778afc54dc79f383d29c67d2a814a3f1f3cf8322ae3bc5be2da2ceb3cb4b9abd433f563822f4bdaf461fe6ae79b48a45ea68bd0293a09f43f3a9720caf1aaf8f4318b16cfd4763857ce1cff8295f1ea84fb84fdc6b41eb7f2a6fcd6a115af68a3f15d2f9cb516971d0a4fe7d49caa759a542f51d3f56808aecb0e96c8e9763b0af9286e152eb0b1cc7e95ae7e9591405bd16d057e78b7afd1bf98f57d1e41350e71bde5efb950e319fc13989465953adee021cfe9fa7bfab08327f6dc545773bf33d68e21afab43b1910e736f9e6fe01938e9573915f6ea173b5ec2be1f48f0dcd475fa6da29a55c9e8b3ca85277986beeff1f9fa72d7b0fac5f5ed909a12df91d5cb4aa022d375097aee80255fbbfadf1b9c8f405fedeb9c4a4516c150af87ac5787afe3dd75e41b9a934aa0cb0bd5ee03ef788b896015a2d479a8622ef7a4e41391539bdc9adf99)))))))
(br 88
(br 186
(pk 9 30 0xfad31ec7e1ec95aaccb7e373e86e04d667928040c3f3d31897fc12083c6d4ff0aa4c75f16f723fbfcd69e15e09887579c1278327781eb95bb9a1fe0bfcef2de6c7147afc3f754fada310955d846b93ce6037fac9f58d1a1f497f431a707f3702a73886e6bb0b32cef094d18de6310937bdef52f8e8fca904b1a78fcd763a2c4aae2bfea9c22dfd7eb5cdd726b5b4cb11617f8166b556542527bcc826ea77e99633d326a583fbb2ec74def30eafa0ab8769cbb22732ef08c4829ebd3c54ebf27bff543153b4ce40cddec77f399776572eac95ca3cfe5729f633e5bc0435fc4dc44335dbf8b85ebac119bc57674c5a913572bf79b1d657c1ba6d39acfd9ac94f30e8e5d47ec6f14af3f6ae9b2c9571f268ff4e5fcf00cebfa26cfeea353eb1a0b0b4c8a99a3d4e5f5f8e53c63ee0927cdc0f756c4a61e734daa1d64d60331cfb73505725ce280f221dc66b15dcc3f257ef99c4127f334781e9b5f9c8061539ff17e7b1bb5404b7329f572042589ccd6ff01b187135cd6551b27)
(br 207
(pk 9 35 0x3a8eae4d6d5604d2e99549de2932b0a3cba2304bfe6cd264c54ebb7e824cf026599b34d69a637334ffdbe2b8196e883a68f593a97cfd6b98dde2fec4cb03ce2cf3cff58446d488d30fbf1d7fe73209d48eeda3dfeb2717d00dd80d4e4a1d7cce41b8e598945b669965f9f9352c2d75ecfc8ff363afc3b8d055d6462227301aec7b611baf4633e99eeacd4ed36f92cbe9b2f4aa33bb4f37c4baa788bd798df378b3bc7925ba42eb5c6efe1b9c976b6a3d64e206ea26a3aa44d1d26e27cded77f6f9ccf96647c518eebb58c6ea5d61820bb6d7f5f31aed8a7433f91d2508e9a6b1da73e536b963b0e8b35afc72a723b180c7f4fe9a0a783b8ca4d390d04eb9e4d98823aca2d8ce53df22abd6cf065d5e6291294e0603fa3f8cf751e974db1a85cb31ef33b6ec7ea71cd3dfa2535a08ea5f749fde2bbdf57f720907187f01f99c97d1eff3f49415148834fe34c892b84b9a1c9eefffb0ae99fec6f7cf00e6c637988b3407fa0f0dee5641fdfa354f27)
(pk 9 30 0x5388f1ed34c809998fe623adcef01a2c2e0c7153c4a1285eed7e63aefb83d2ffb81baff66fb4be3d35e98fb3112bd5be12d39748d822693d76f35f91a0784ea837afb154edf358c7dcba3d6106b9b1da70b9bd1c178b5f81e1254278c406175b7dc05e6d36aafc5b5945fe9760dd7b1e9bcbd0ba85651e4fd3611c8b67d66c753bf4aad5268aba87d7554bc4dea75c8b6027e8dd4e2d950bb1565048d167dfce4e19eeaf127dd97d874d8e58a93e99cc044a20d729759ad532c2f62541a3d8eb6bd76a91cfc25e95cad70551eb95d2726e1bfb86e0615ff5d9e352049283cf19b043e997dea2a756166e7f99f235a92bf216654b8887db28f411b9ed32b1d2e23eb85d926ff72e97c24a0d9ad52381fbe13dd5274699abb430dd34334ba507071add2a934fa5eb5454c43f4fb14bb752f904becd7ab1ce27512128be6e8d03c5efcd7e07f89e6063ab4ccd3c6f9b0be8ff3992ed345d9bcd6559a8b0b97d049bbe04fb276a3cbbbeea7cdf90d8a5f3c7cd2ecf4c9bfdc0bc1315735)))
(br 74
(br 193
(pk 8 32 0x208f33f045c56b1f704e42a051e01cf4c89b9a6f234499f361be54e41e1644aba096e731197ac12048d612de71e626f62b99edf392b0fc591245628f452b9584ea4b4139678accf24df2347e61e66f5b2c15e6d495c526daca92173eb55048d3170e20c481ecd32cea4b3788a0532a974a6c57f22f624945723405522522996fc297cd327e4ca2b2433f32a2b54ae53727184e682b227dc6f9cbfd842acc044abb2340c3dfe7ee9b63738c576a92ddfe475fa642bbfe20a58c43a7c7ac20791598ac3367ba7cdf22a1c891b52e17ff3fc556ec91fe0fbf199960412ea79f885bf9b78c68224fc14f9fb85495ffdda4e7389603548f4bec3a673dfef30959251e68b723333df265b1c2e753796e990945ffbdc7ef1014dd3)
(br 112
(pk 7 26 0xb773cfe73153cee576b95d42b8a22172ff354e67fe9e733ee0791dceff00fbf44c7edfe13991d05728ab25bdce4798f5faff7885132fae53da7282d5239bd7602cc5fa3c2ecdf75962a0a9ccc0f73c9c2b49c5405e27f65976733303d654ebd996e77e928c48d)
(pk 9 32 0x2da455389aeaf96cd32d9e134ad5cde4738a658c451c4e6ff2bd4457aab96eb2996c247633acd54aca2d98e6bbd781199b259588b1e69df9d57b4c89a720adf6e6269fd9669b7983bb2342bc64718ff857cf5ecd6294cb9d8cde46a9ccfeaf18c127c0dd2b54e9a657b1d5f4befd668fb4ed78c195acaf6ff4cb62c2c94d9ace6317eafce4fd15f3951f6e9914e6046345d5037e32f91aaea766bd4e22ed1ec6ff54b382fe413934efc45d788bcebdb54fc1ae55497da3dae4526f3882a8afa119d78fb32c2cc3dce157dad7adae6ff15c084d35d2c8f637f9f704f3bd9fe0271d51211b723acf64b1de207914b92b5f8fb9b53b54662b1fdc46b9505b9fbfcc965aa04396b1bff64e269c52f6e915db0e5216657a88fc38e5fd94cba475c64b891dbeb8f444122e0bbd62c5fd78ea8b6f198fe0977b11359f4e5de6bf857f4751fd8d874c916ae15cd32a699a7dbb5fa08be5dba997cc5fb239815cbf7c4d631f71835d88a09e97c8d06b952fd6dbb0bac975d1aea731bea4c545ac8e85d048d991141e1fd3aef330f5ba0796ee715af79a7b988b7a701e5f6c48e6f548fc62a77bfe88d31f9b14ea07bf4bebd8925)))
(br 114
(pk 7 29 0x5f47b1a922930f2c4ea47f99f66f6a8ca2ab715b9c45fd3f52df215b9d277cbf4b16adf97f522be483f99ff0a8fe13ce6fd31d445f3153583c738935bfc0f82633104fb9fe063e7dd837fa7db162bf48a659ac96f3bb0ae7a27c1fe67d32b09e4022af92c5d4c76f3cf14869754883e62437955f0a9f56406a92ddfc6f3340f9cbf3137)
(br 118
(pk 8 34 0x162bd69bfd070a9cae6f09b84a4c1badea00dcf56cdc39fd29ed0630bfcbefd2bed5ce232f561e1e6c2652c4faeaa71d7ee0c527db27c5871fe5c1ad5b9b1acae7d86e7f7b0570df8d68d571ae95e61e5e85c859bdc7d9229635ca0b147aff5f8541ecf73bf45ee99627daa48a3a9b35dd8f335bfcdcf3f71d70ae47abdafc5ba56ecfa3a9b2c54e1ffe91ae2325d5b549c9ad9e90bf665bc5eef33dcdd76d534daae27b9f7721bb4c09e2548d030f5727d0dd3888dbf4f1f6e72fae2169b18bdb266bcfdcde4f9be9c8b820187acf2a46ab854cf00d92e21b6976fb7fbcc9a55eea2ed4eea749612cfcfb2f81e5b54e549f153a5dd93e7cc2a8dbae5dbce5c7e5f17f)
(pk 9 35 0x30e627f7c8f4ea909cbdcde315386f1e1be3b0b61d320a8d760d8c75fdb12dc6f9e9a7b43765aec26bfbe47ec381eb688e5767a642474aac81132251a25fe8153f5f3e809137be2b4d8d763d7c9bdfa75f315fc41f9cb58f77fa90ffee5e9ef9e311fce4d6fd5db4d52fb11f24898dee42b9c9d5fab2bb5cb34fb63d50b9f37f0deec8d7ebc6fd360394d5e5e9bdec2f47fe6bb18c10ea7f4797d5212395fab91a9ee77f8e72fbf8e95ccfbb649ad72f1176047f1bf3bd4e2d7806f62ba59f42b813d17fdc5f4d14f99762e2b9c86eb91559d65e9f4d6391d38af74e79a658baa69dfa6ce71fa65ee9e2649a9ba71a9ac8eb25f2a8b68b5fbde173ad8ce2c5ff17cd6f96493dfe4b4db9d7e4d469fffa8a337dd929b03d7e5fc10bb09f42a1be793cfb44d6d35af6c97515c9ebe2bd482be7e23a468c54efd0ae989ecb0dce5fee703004061ff8b19c7cc75fa4d9f435caff9ff131e6c205eafd890fd1a4c8fdee9e010ab7be4f6bf665987b0e9723412cf3eb4c755cfb33c27dde2a911bfe2ba65b15c9f6e730f79bf6c60f0ab8bd406ff27))))))))))
(br 135
(br 114
(br 151
(pk 8 27 0x6f97416f5c7c45ef45f3a848a0c964b37e2e8ac883289d108dfcf20f0bf6787c7d0e5ddb48f9fd8718fb86bae19cdcc383dbdd20d4f6be03cda2fc8483131d32f267601157f9f4eb5b48a0697d26e18fe8a28a290b7d25eeba26059b9bc7f5d459ce560c91e946f2f978be93c50897c0f6b66f50a89e97e629abb83ec89691cce52e774a4c191b015d9f591dfe146fcb47e2b825fca6a8d8a45210f4dcce03c326f2fb30f60340db28b3e88e92332aff5b4f68684c6d162674231f0f636ee97d27fa7c8be35c7afe05c39f2ce91f2c5c354ccb9dc4db50a3cf2f963d035968988816f5148d4056d239d6238d9bdaf2fb145e820616a84ec52518980cce823775)
(br 136
(pk 8 32 0x923bfc74f6a428f64b5b3aa6d7e990a630331c5b35424d8eab217a20b8182f42995a31954590f2d6bc52b75fb32b080a65425f6931c98248a7501c1379f2cd41f30138d65aa6976c978a8f50b242ec3a653675670271a3c7e173ba6cc4fa0916715af229bd3e4b6abf67d01a0ad5fb355c977cb35fb18a851e6f0b81e05f19bdd5fe3f2596e05f1504080cfa79a38ab1b4fe573704f38cf00c9f382b1cd23ef3565c7dc352b243ae1df8466cea3ccff3e3d70c05f26b61d360601d4845c3479ad13089ecc9bcbf054c9bc063a4b311d7a43ae4bb88ace4f845de5c991dea45c6c228145d1e82776a87bc620c578ae703c369b5f8385afd8932855158413ce314da086ceabf2f)
(br 146
(br 145
(pk 7 25 0x91d90cfb4ca7c03322922974786a6e3f8390d524fdd71b01e7a0ddf8d71315a6c1ee29953e2db09ae886373bfd8e7f9922293155c865ea131b14e85eba07732f5617745e0d9481ebf1d22375095dcf04a93585eba3de908d5c457c121e5d17c9da7321b5bd715a6d7e079e542ff0d)
(br 155
(pk 7 26 0xa28b2321e0426b49a92f5e84bc0988cf650868b7062d7d1d9b602e7988cc8cdb21ef56302015b8cc6c2ff3d8e5e5ff7486153b70deaf97ae930957306c59f3389f6d834ae43d47c45eb8aaf5c193387f832f9780a8be4477e0e08d0b15d21b0ae7cbf571d8358cce0715cc407d19b)
(pk 9 32 0x48da880488fcfe362d6597d641aeda5c0d4badc222963a209f99903616cec48fd4a7d76c2d2f6b7ed5d270ba1a179d9f5db16cb71e97d9c235217dfcac7cfaceb2d2f8ad27509c414e6a935ff84cc78db323c5e8ce19d11a8df86d01f3e3f218f513512a434db3ca4cba1376c90aedb1eb546aa918a42c93061edf83c12c1c78109acdc3d6f57ee94ba3c8cba5760ca90d76d4577360aa042acae47cca6cef23337f009a8fe5e27cfc746e148f7300f1f30f7e6795983e9548d9c4121a2188d12dada9c59cba5fe70db7f1728866360d815258c02e639b38056e35fc844ec4794cfe50aba25d01e35cc9b6293ca7e5d2712bf1525e1a1d95d7c9b898445c741c19bec75763723051ff3d52e3ee96ab243a113dbf17845ad36227320e1bab8d85ebb76c6e173b387425d2fa89c6080742127e5de47fc18dcdb548020d7f514bc793e173524c6fc7ca51eaabc44757c6b01e5d265e49d2e36cdd44ce0caa4d6c974aef8633dfe6ccf0ed12f9b63d2db36339392e5e510d2bc5)))
(br 116
(pk 8 26 0x1a512307011b670d1c5e233dfd61c0d1b15334fccd06f996b9456f04c517dd88e4e09387fa760bd9d080ebb7551069cce2ed9756ba426d81ea107358cc52bb74ba8fc07c39fa363a9e8b8245b449d8aa4e66754db796b81e90918a834761b37ba53792597e8e8edcf9e3a9bde69b157e9b5e7258352723d28fd1f41a3afe995654b4475661182679d288b8a46f67f3dec2a4c012772e5ebaed8f2363d11ee19daa2267c3b4edbc61c367d2dddb4789388f5e644e7f906f1c79951f8ef34f566b9d3ebe66c1071731f891e97ec876cdc506cbb36628b9e67c9cc8e078da09a59a3f5ae63c50724d8c767463179bc15ee18f4ba89b5aa59cc8e71d718c7441a76635ba080d6b023abcd98eae7a50ed086a2f7b37)
(br 96
(pk 9 33 0x1048fa8eff2d1b9a428081d322b1b4bc7b8fb865d5106cbc6dc6c5e124d6a561938dabf648071b4d975457e6247dd8b714cf3b06ce9dc93ba85dfa2d02e56bb7549c7a8f4592703b327f5e49c6c8f3a9485a7b0ee8be82d9d9f4cff43f866943b15fac66bf7e9dcfbce738a545af3e9a9af2f0bd9a7ef3d083b2ebd6737daea6b038bf038658ffa66a94ba3c6e127ad1add0ecbcb75ebcd738d54aae739898b3364c5235f9bd42938dd265d5d8bb2bd9324ec6e93a4dd422b26ae71c3e3e7749d85d2351d97bccbb0ed74fa072b877cc365da4e3c48bbe7799d4bb120437238ed47d92a137a4eb5c93df975cebbed944eea9094c9745e085e4b927922bb897e047a742fb7444cc2d6f33938765d47891482a6f2d3b5fb497e6e2d8d61b4ed187608de3a9de10579b8e628ecc2ea14c50718f9a61c501d56a525cc5222d8dd051ebf2eb1cd45a18fbabba791e8f6d1952a0a649245c9381c3a56352b91e27cc064ed64aed7aa48c252e22fa02bced2ebf14a38932f1b8a54a9f590b8eb7a5bbb68f639f5448d7b3104b0fce35f9ec293b9c09b7a3abd9f47b21e6d97f3e17fd5f)
(br 155
(pk 8 25 0x17a3179a414562bbe9db5abf0ac66b37ae36bcfa51f386ea19cf056b43405cf1ba051ec4c67866a434adc9334b456d7bf7766bc9f0381f38b47b6505d7ec82e8e1785f2e9fca89aec3de48ab150bd19c39f1888813739d85e0457324f44b3def5dbb60c97d9b645e63286631253ca8b032ae174f8663b0923a9b1539b24877c36321752d905b578130bf5ee70911017685fdd0bd0f)
(br 101
(pk 8 35 0x1aa3c6cecfb3352b1cb73b5ce8f3e8c5656b963fb14888ea3b50a7f8625876eaa90a27f872e3afcdf9e5130211d42ad133aa42bf1dbe4ed63a4f3e22e3efe3a9e89f07b788f44d2737962908f5ff14667da3ce2c7069bd6bbf62462afc1a76be3787eefcec0b8cbf41bb751e8898cc4313ee3cbf57198ed7c8e7f73d116b9d4266a2a871e855dd834ed2dc525f01b1d1e040ef24d117289462616df83cd6a1461463f34fac65f49c865ed6e7f24f8a66ab80b9b041b020d335d49f7bcdb44dfee3e12355ecea0d3bf3)
(pk 8 29 0xe3b3f8bb3defc93b50a659a2d8f4e98ab733e2615a3334a43b0d6bd162337a2f8c1dba8fe8c0ec957294ae66174f9cd36899ac57760bd4876de509c32d2f8bf2a76656280c1b2e8b4c90f378a41daa4865d3bc87a333092c7668834cbde75a2f8f9dac25e0192f2ee31d97cc79a156f17d94973ac74585d84fa24292bf38093d85f1afc0e95efdb55b0974ca351d17cedcebb379f48976970bb651964d4ca7d2d44ddb4fc792e8e39f37ccc560c7659284ed134d9aeeceb548ccbc2fb1e2afc899bdb03a77c344d16b8857f2bab6a961d3633bb11c938ff38760e39c88ea30bc087620cba6b3356fe6091162b9cd4c50d324babb17825f98a5890c480a248bb69f11dd9bcca031d6485cfa4731))))))))
(br 102
(br 146
(br 155
(pk 8 22 0x46512b484cc7d9ed39d6a4273b34f28f496dc53177cbf317a85b4d06dcf8ce7172859c24bf0da60ccc49842a25f233eefc6f29fe15d28fbb74a2cc8e8f8e243cc5379e18fb86b12885337eb8d74933c87f488d6eef852b7463265e0c546fc8e9b31efa7c2ef5ee82f2f6fb54553fa2b1f5a35cb857491d6339e7d4a28721e7b57e90bd40818cd84ef92e5643ca94d7a9ebe492fd98f69f27c0b6cb24870e61f9cbf3b0daeb850ee7432fd42a2cc5b3d72ff0e5e15ba57cc390f23029b0d7872c77cc1c9eacc38d689cd8489e2e5f6f8e7837498302189f9ebb86225d064d5d1f2f80d09c3223f3e21ec18be886752e76ac8eb941a02ff51bf07)
(br 159
(pk 8 25 0xe548fc6efb6ad92678a4243d14b1cf8d7db13e3d12442920cb3fb30e9a3fa31581a5fc90831727cb121eb68cb5b4a523e0c888e88307a20dafe90a3c247e09073ec1352d58ff876499c6eccc911d19b27c7a7f47b563a60e4c5f130f5db0ba6c56e3ea960dab2fb87d23b7453f942e7f47ae40e2b6b6a6c748c35f2441a20743c418da93df4ba7d8ee3e3edfd871fc890f1a9e79eed893d63d363f82688bd182f522b28f0ccf93648dc9f3a5245ea2bed5af44b37dacdb47b3d6d0b8e944d60ee1a6d26463731)
(pk 9 38 0x3acc64c913b73afc5a31cbd6b32d36a9975f9af95e47189ed21e84daf3ec8ac92ebd15afc3f9115aff8616f98326de3266eb8d61b65c1c474990fe93b17b845e99d34bc0349b26df2f5fa8d08250c11d578b4fb03a89af389da5d12b2765e632625e8b6e75faf81a7b26c1917b9d7ea1516dc4756233588ef40ded85e5214e48f32f8168f50ae50997189e58cdc0c9e9982e8f5c36fa4f562ebecbe02cf22f3095d763068dd2103c14f85cb74a3e092291ec9ade56f40c978c4935571fe719cd716dc844ed65d2c708cf45c23924294d07f228d1ecd52bf26f2417f9e4d553ccf85cccdc0e1bcb9be110456b9c0b7c8dd2c713d9ac8794f17990fd1e0e1b59ec18ab01057a9258b1ba452fea9648dc499e2f939e670de79e4995b1d2e05aa592370ba26d59e6e702d92c741268acf499df0083824fbe900b9fbf37a87fbc37c0415e0747cca5c0133b5f0cfea9748901cc4df0174a3068f21702c569743648dd36bf6afb6360162abee50dd49d2ef267c262b6f8d8f3d2264fe7d9ad43c349d8e898f706e76f4ed1b9c4baa22d8991b826db242e072f9d)))
(br 134
(pk 8 33 0x1d6c9b66f1b238352160cba6b1d7f4cfa903586adadfd9b26cab3f59619fe97a5c7e95665a5a2644d9d8a30eeae18f4d7aec997c742e3388975ce3b1d0bbf4be3d021379f604757eac8e85d7fd2004fb5f6fd8ab148deb9f7fa5c779eb699677a924b484d63ae961d363d0357cbbe606890f38f27acbecccfc2f29c4073cba3d00d7cdec3b242536930bbf45ed213e756b0641a43548d4f24dae97cb1749da22bf2f53c756424de8f07061cfd72fb749de4b63069d73c55210b810a6c8ccb5f8e962037f)
(br 118
(br 136
(pk 6 21 0x66c98ed8a5e8bfd27551cfb95aa16bc529763629bcfaa5289ed047a67e48523674d58f60985b9ac5c724ea403512a2d5117)
(pk 9 33 0x3b3ed107653e7f39b06794b81c446a461d1ba6f35964ba3b2f20b16a41a0392cef110dd4b8ec41b25d5b4152b0ea91e8ea6a2e1d8be2ab43da12c8186eb1d5204d2eee9190f06e8134b8ecbc5a53fa5ad7af6c6974f8ecccbf64084e2d56c64fe4d6b67d4af1a8081c879bd9a1764a09e79cc58f0109265ef248ca20856bcc07fb482754b37a94fb386f326845056add2a9f598be83ce285ad47d6d1727dce3d3a8d8db1656853ce04c8797985d47a32c97d247fa3348fadae750c79f8cf73968833c8d48afc0e972c575ccf2c68a42deb8fbb61706c2e5f509e8f69f019bdd263ba97ecccfa939d2e3b50911f3ed4a91f0b97d47243d0a7198ec9b67d3a81a0e4b1d4ece766993459e6d8c6d6a25d7cf774bce19d820e6d837519df9429763b7c8d7ec95ba556151148682de13dad33c2ebffa0abd26e1b3d9aeae719a35ea78a276290f63351219f5dd5a610339ca42d3b5ffd0fde77494c985abea266bd378558a4f23532cfe9370d425e96b8f9bc89d38a3a79c6c5a3dbfceb21ac8327f1a9e58a9321e0332d8e55509bcbe0d3d17a11e7628bc0997ba2a101c11d6ff3992cfb5c99a4c52ebab))
(br 158
(br 186
(pk 8 23 0x7984506f67993dbd928985c3633e7cff3a937501775bdd0a6ccfbf1a57c6a02dfdab20b1f9b14fef5c890cf373cfb24743bdc4e665b34fe02bd883637532424cede179d57c34ba8b9ce6f4f76c1a17e5cbdd5d10489e0b6ac1aeda6d7ea10718de6ffd6d3d9c0e71798fd7eaa827f93cb38cfe9b5f86c1670ce85f42445b18c746e7ddb24f149717317a44f0371950b9d3e711d5faf8475732679322425c4b497a6cc60da22f78ae25f9b9c3073e9889f7ae9306f0c8d9ec92c4bf67ba84b9ce73a979b60267fd)
(br 170
(pk 6 25 0x4dcc9e6c604c7e8c6e997ae43cf2d9c04fe0cacb6e71328132181de6242304621368d0904e86d3e5ecb25ffa37a647542be17)
(pk 9 25 0x334fd9283e6653dada6bcddb51f4ab56c2da1c0ddf9d45ecd1576fd4415fb564f154b6287e5ed0ebd316c7c5b006ebe33f45fd58fb9ec53abcc5e1ef34f5824c9ae2d8471b39211ed9b64821d6847df332bb65fc10feda7b016541242f06319ec64df9f9ae1ecea83ab7789e53e9527e77b34f62dacff87b2f47e372fb56d564b0f79a1eeca09945b658821b7988c97ac7af2a8d764346779b56fd0964bfc0ea91bafc7e9a50bf4652f1fdd4a15efcc05ff82e750647424ef070b67da0868f3a23a6dae45e238c3f02ca2cb4d81d057a1786f64f3059d4a1fd03df81962bcd6f2b248aad7e6b633cd44ed4af3e97c24674b02e5c9390994bff503bb63a17991d475c6071d6fc65ebd32fd9f0d45e62648559c7e3154bfd8c6ebf4d7117c9eedac7cedc1798978a0d5abd65a1c5bc219d2e02d5978257d8a33a324df40d822aded3e3a175481c36358cbd588b18bc55266d91b3cb15284feb246e7f8dc76fcf506d12ba67a6b08dc1a6f7fafd8fcc5d113acbd7aa846d7cdeb3e65a1376d26e1824ba70c897a093e36171557c17c917f560b47)))
(br 173
(pk 5 16 0x4f36c7a0302dbd01dd544bd64aa402c6dfdfa0d3f51d8a37)
(br 163
(pk 4 6 0xbf66bf6490b2269adfcd)
(pk 9 43 0x12e13c25e49ec923521f1ee3e58af6468998af1879f3d218323682bc4fc192641ccb7a4cbf8297f1793cfcedf4a5c6ced2e85e06359ccccceb6ba5264602cffd0999b151b388bc12ff641799c9f67deff4b6d94c9fbd28f013c8d52e7fa233d489e518f0709e8c465f7e0aad797b3e1fa38ff30bffd106e93b4252602673d3ce487a0d913a33c25c7e6a85658e7c86e3e790144d266e79b799a4f0f4f5cd37b9ce18d91bce3c6f47f74e77960f580cf6ccf690f155ad5e7d6f81c9af52231f616778ef9350813239b66f2d1d72bc5f8cb233799bc50e45ce4b1797bc7c02d1e712246e9516f46e0dc2526e3f9e0132241e28df92e7310062933633acbd1ec8935745080d8cf247e663371e9690d26e186d3234b7b9c0592745d0d844c5db17dfc100a6fc54eada2d8f4197fb0e9ff376c0e6f37b1e937e8bc9f9a97639f46ab2be5f871557bdad91c5eff1625276cf48c43bf10f5fae8d4fe7911c113e4c799924d2ebe413737f3a3cbd62eacb200cabab7f8bcfdb279148fd0c8a64cb1f8f3f467033d1457fab35c61ff57cb1fc92882141378bd14bf46ba136f47aedaa4fe825f37891668af66e3b7cf9ce7310d)))))))
(br 120
(br 146
(br 118
(pk 8 26 0x1c5e01a0c83b0f4607a6c233f7f3ace774af43f62dd9b53ee771f2e97c465ec396efd1a9ad429b6ae78fed586e95eb0ec0f49bbc3b7ec90bc75bbc571b1d7abdf1fc7eb681ae74117a5d76a51ea6cef03d9f42bf64a5846fe657385c36a16ac7dfe9adaab2852d93722ecbc36e70b994ba5f64a954207bf5875fb56a935b30fd427ed48366d62a9474258db30eaf47f172daa15b87b93fe2df3)
(pk 9 36 0x5f0cf7f2d5aeff4f9f8befb60c55bf63564a59de15cbcecf2deac716c57c6e9479e4fa17738f45227df6f91eb1d7e371b1e5949639d96bf462d74b3f1de46b7076fb0d7f2a113125f5617d09ac678bc0f7f06cfdab7ede6778d58d52cc932b97296123535b56f36499e1c0786dab330fd1bfdd2a935b55e6c99b024572f1d3e950bd3b5281e778f446ed8ea9358dd04463a2f5da5cd6f31bb373835fb1a943ab6ab242f444bfd3382b97889945b61637c891e8dd8ec95f837e662bec1a06ba59c0d0785eba0699cf61705eaec533af9f40d2bc150825f26533a7ff4fdd580d9ba09ae47339c4965eafd99760d61cca2f4668f148581e3bfcc6ec952bf4a517a2490cfa82ced5d1df0762f7144a5c74c63b170da6aefbd42ef78eff44b088917aa4766b8573f77852628ba5cd40fd5c4bf8522ba5cf9be4b670fcbdb901b05ab0ff5689fe7d313573623bf07))
(pk 9 38 0x2f8bc6ae276a7cba3af335a6d92bf17dd5db1feec37ff29424c99d87664361fef8be52c717ea51e0df39bef7b30ec69bf03c8d9af59ad4a29c64dbb6de8eb154ac39d5e6692f9aceebf11ef8d4caa982071765d969bcdced7997244ba3f978323aaf86ffe5e50bf9d923fbb81cec378f1499b1c0893753c8f48c440e99238a552e76fb186c5ccd17d1eedaec36ae6b649942e3506b06bf6faa526ff03a582fcb8f56b9d4dcef484193ac07ff01dac7f9314a3c96c7d582fb9d6b6efe1b1eb0e7560cca353bdab0ae7ea26f529d4ec60ce7839e74d5c843b3e26d1b562b6353a9de5f61d213ff3e3c5f6b11d486f0ed7dab1f62fe735972cd9f9dea903cd597c0f0150a352c98413aff7e12676daa84548cccfd7e9bc907677b9ce9ad52d5bfddc3faf8b8ea230bd15db0635c36656af7cd588d7cdec657357ce1b41315ab229f48474ea0e560ffce572b1b8a8b6c71d3adeaf306b14eab73fc738fc02b5fe0e514364afc5b0bb3cea6ad9959cf3edf5291c54074fb9d5cff3d3572612c7fa0bb349666efb25265b86c542fcf3abcdfa29739de12ce1d98b04240e3731))
(br 174
(br 72
(pk 9 44 0x1da04869f2f5ea3a3d9c4db2385d92c39cc6e1ba6436d2bf1bdfd26090767975e6d50aba82ccb3acecf38f0a8197f64b70ed3c36b2ed23a5e8da073da1b0bd3d9803b3b2620d267341d288396448d4debb3a86c05923487b1b37bba433a808d4dca22e03afd448d9abf9532129e27dc8990baed7e440e62cc225f040759498f4ed01fe8544fe7bd847fc3a37936060b54823fa7f01071ab24153b930a40ecc070182598f13d6eff2b1181ec36a1b2cdf2d8354b24b70dd378a91d723a0d73ada2f748ece6fd237fdf834b35c9b85c0e937fbf536e90311af4ef01d9cef27067dff0cb71b091fefe9f5aed562b0b61ca8257204baa20db25275cb9c860d97825451fe61b596bb548dc9e9346265fc5c120b007ae59939aa49e3152b3c6c6a93b244744ab31412ae9349c9fd200bf9cc0b5c855feef61daa76efc0332b276499fe6c4fff8bff4a2996745)
(br 90
(br 146
(pk 8 26 0x551d1544975722d816a2b2506796c3a6d7e9f1d2f2ff0274646e09df02c7f675f146686179e541a7d681e91935cd43bda988f8edcc2f448dd76c96aac6d61cb7499fce6df4923fbfc249ea97c96ebf33461ff17d49f1eb5566db0e5d39bd474face74fe70d5d72cf0c1cc9ae059246debfc6e1aeccb719b9b0e8f0d72b90ff35486e2f058a4677e37efcc536360d82664ed548dc0b7a97aa23b2e8b8a5660235f9c0497a6c63e6d80a899c1b9f5090f7d26ff0bb9c76f523fd)
(pk 8 30 0x499d968c53d326b648d4ef6f81b05afc0c2ecacd6ea031ae971144dce0da20aeef155269091b9ad8a177648466c6ecf3f9c4160165eed590bd7bfe6fadc7f0d7738f6da82c087300955ea6b8bd8ecd1eac82c1abf3a86dbea1018a4b7f30487a9ffa0dc7945aab47fa127779be592c567825fcb71d3bd523f50d76b74925db6decef8e9fcbbcf156a9a21d2b5ecb2e627df9fa058d8a43549c780b09e7011beeae737019b2730118a32897b467573af45f9a4ddcec93d448ab0dd963abb5fa46a93ba4ce64f593b570bc03a251129706bd1bb2ab247452732dc69373f4ac2ecd33dde0195f9c6284bd55e3c249197acc379d8ccac36e9359dcef938f54c919d9c40597b9dfa5bb556734da4c06df3367))
(br 204
(pk 6 18 0x4f8dd7a3fd14ecf2cb72653c93b89de2bba476b93bcd70ed9ceebd9a417aba2c449e35c6201b938efb343d95c5277927e701510318a8a371d82c1b2b)
(br 216
(pk 8 25 0x1ce0e575fa92292af4a753ba0906f62795bfc3361ee222e28ed9a39c9ca4a4e6735cd20d1888a5f98bf41acd412bef8734f49d04a3762b9b9a4040b3381804fa1beeb4535de6cd738ac6a71115bea1179f5ce6f3ab9bfc1b99c559d45ebd9879d604df2ce257fb4ecd23ac3435e4e0115c56fa8f73a4e1d058dcce690681836759bee605ba41a691d9891d722c453eb9dcc065b88aaecd158060b00dc46292433bf19a7ba40e77af60d7fa88ef2b20811d99c0b2fcc3c7d6745b1f)
(pk 8 27 0x19786e36020db3799e79a0d2f42f4e1eeb3cca4fa8a778359af780dce0395a080ee222add8b49205d64b7e1efd41331b89241cce8b75348492d6d16e7022d9dd7b5f93d65b5389ccec52bfcef1d9cf8799c4f0379a6cee2b3497e492466f272da95af508ddef115f4dff34586e620349c5b0493eb61f5151693b5b1101fe8fa45b22bb886e3bd9e71f5af2b82c6669cd16ba8343e81b7cac6749c8a5fb99be5602c37ce2bb9dc42be96697a49dd41a694f0c402572f73b341a2b02c9e373385cea1bc9c71fd08a0536e73b95dbe296aad7b02c55bcc56ff1b24ebb1b836ae2b02c040c93b4d8f8a4815c805cc1a715949cec16cb25e7596e7d30f6780e04ce2945158160319dc524a83)))))
(br 96
(br 186
(br 134
(pk 7 26 0x3d46961e7544daac3aa5923727bfd50e9b39b3749f2d7ae71d41c762f8ec07f3198911cd8f4d2d613c1c8dce77b5b3ebe5bfc54042592477cb3cd227cd8f4ea67fd06d0966e94d8e9d46c75bf6b159e46a48fc7b0eb74de779991dfb348bc7a2a7cbf8fa69cf3f5d4fd159b64afcb5d926e7991504367517bf408e22b6d4043615f530f3ec99d2bd57)
(br 118
(pk 8 24 0xeba85c14d4b56df0174feaec174674b0f9e70c6cf27e97bce0d9cffb3e0a7342ee73d126e7a12185c753ee967a28be1ba823597b1416ff5d4ee7f3f4e8773c42c779214dd80f7e0bd4d1335ce3d5fd0b3c522a936fa7ff4e75ea0b1414ba8b8d674a2931de49ce3635dd8921566d41c8a16cbde19fbab1e21c36491f7e8abff2c85df4b7979c2f5fdab2a179d6843ad5bbb311b7c7a75748ec0fe67ec1ca8c6b8ea17afc1d6adfe82b2e76df0e8ef245f597731c6bb7cc72aa964c9ab9cebb6f)
(br 166
(pk 6 19 0x1c5e6dea2c751ebb738479a477f50b861793ddcce278385e76df356026e64aeefc4f238dcbe2e93)
(br 164
(pk 7 23 0x3b4cb1572ff3bdaa5096d3cac70db2bbaa648ee2d56df1481def6bc10f3b12bb7bd8e932f3de7a258eff53e247adf1b5726b5ae75106cf0ae54e918899c8e3579ed2dd8fe613ca82266558a23f98906fb6bf19e4bf5762b9c4d65baedfebf3bc0e994f2b5ed5b23d0abcfde02f1c1b3ab14dcce6b8bf1ee7)
(pk 9 27 0x2a6c9da05a2cdeda9ed27bde0254f2cfabf3a81c3617cfede2792efeaed5bcc7fbd81c2f79892fcc4028b0a82254e227fc71570b824cf8e215eed836757f3204ffbb6176481d8727a6d8572315fbb84c8927d1d72388918e8752eaeedb56c903af6bfa2768f17a73c72cb30be03beff6ac0e67fa2ba5de64b8da7c44577eedc7baf2f46ebf39b1ceb7a8d5f160bd5c62991eb197ab5e1bb742f755bdaff17bef6ac6dc0e12162f4e85c5b17a7e97f547b645726ded663fc6d845ffd7d0083baf7a8bd8eae25cd06b7402f68493e8aecc628e2f5446d8bd7e17bfb2536ae18afffc2f7593e089789990bfcc9951d5804d5f6d425068b7f8bded00a8544bd6bc4b5fc22dac9da280da291a85fad5bfd7623c304557d7978ab3785c3ff19a1045127192c8df0c6d37aecec5c9dac80b1d1fe622db406c162f6adfe76936f8c564571d18bb5fa6bf1c3b6f332a7f9151ed56316399b567eebcce1dd90b9f76e0142c3f9daedd4ff013cd5efc1aeae755d889d60599cded585daff7896259de10753e36221700e7657fd154ae5e22b4395edd638fbef019038a0bfae0ea28c75e1d2bb3477783cb6f2f6acf28f1e998a407fd7bcbde7)))))
(br 180
(pk 9 28 0x5da3cbb1b27896ea3befcbb93822f033ab7e85cc5410ed7a3d3eb6a3a476652e7d8042bc6c5eb3097dbc991b275620e2e8720876c55e8f65516cfa675cda05e8462a54f8f47b3efe8cc764b7781b03b57e2133af7ed1944d44cd42a3ae7ca7db9c5ec5389965ea0bd716d2c83fb68711d0523eb6996ef33ae3d8d7125144f8ec559f48c1dcc93c0b4b8e8ab6ac6c6e27d1688f622bf5abe71c57a6f4b26608bd646229d788a0213ba8adb8a1ec6d16511d97abf9f20948476d1737904bc663b7505ebd4b2ec761b412acd5d09ab597111452c1afcee4b37a84be82d58bc1c38d0b1436df67a4c2e9f149d7f47e8e347ffca3a0dd25f687412597a3be725c7477e656233f4fecc2fa174a3c82b2ea18783b9cef23a95d233f31b1f67533351d47ae90d8123f5e3f4eb437e2a48e12971176daf17b9d1e0e23b25226d1bdebd0ec3b22df27)
(br 198
(br 134
(pk 6 19 0xf32297cce350ec25bd1e358bc1ce9bf08f34acfa335ad7e3b3397ff46f1d038d8db9cbe2f1a8a9bd1ec9679e6057e37498be077f17f14ed23da4c53b57)
(br 118
(pk 6 22 0x4fcd2293f26ae1efeba4740496cd2f944a99fe7ce2be2964b616df4470457353789e11773797f2462aca32fbcc6abf37974eec95e88c5249febde2ad4211821b37eac1bbb)
(pk 9 33 0x6c2f1a53d9257016ba17c10beeca13715e7cec4f8dc780bc739cc47163e28bae368b1796c9f50d913f1e8e5dacaf45759388ae5e25b78368ec52f5ce77e68710552bd0b2f76cba311ec6a17d91bcdd92827d5fb9ced7c3b3fa323c1c0a9c4fa3a2436c3a6c220c9c5d29b1ec74fb2732edaf6bb6281d9c3bfd06e54374f499df5601ced321f6574b479e46db706cd5f52e9f09242d8a792836ddbd478d4e2aa3e9117f5625eab3cc4b554fa840fce7391dabf78d5f39787666adab85f977ea7c44131a81def7b42fd0baca877bdab1a855d6cb0eb7a955425d51a539c58be2b952d835d5f1ca1b22f8db2f8b6c52e8f6f5484ec75f20773acaf45e84b3b991e9c5446fa5e2bde9b63bf48ee76715c7646eda7c07fd5db246e3a1ddf876ce7d2ff9d367e8f45edf4ca6cce360da43fdd5ea8447516a17bcaf040257267551b4eb4b7c9cc62b34a5b875a851d8a314f8eac9ae5facbda3f9ab1bf56a82b671c4fbff3932f3092bf1d235b41c4ca596ee71d50bd5660bbd140db9ca97a074147918bcbe3529)))
(br 90
(pk 7 24 0x5715c6c15a32f0106e4e059277797ccd695f88bab24ffa4cb39d49910b973697b0eedb25762f810b932364ccf857f3370da9e4ceac7f2b4d85f42fd2c932749f443a1d2b89770da62278defcfd49945fd72bb753b)
(br 54
(pk 8 23 0x5556677bdaac57667ebe96ec724f160217412387642cae0ed2ccc6d3e03fe8085d145e88afa62855d96ac22bb0542f337904bcee75209599efdb90af34c52162f7ead5b0da2cb90269592b9de753b1fcb741d7f277a0ca51b45625e68085d04c5333a29317559aac764f4b81d5d7e7d01c76b23d00dffe857028b75d0e592faaab44d7267115d84add7e9f4bd3bc8e4b0bef836623bb6ab8d85c5b6acbd2fe08daa1379ab5f1487663a3d5dd60b151e6f6872f8135ecee8b508362e597516d988342ef258528e31668bf1b03c9c1b1d4ed9ab3fa2bb7c2404ebe67b)
(pk 9 30 0x1ab0105e08fa7615a955c3fe2b34572715f7c4b3120856ea59d59046c04837ec77e8b6116dd3b03696577e99dc3f34cd0da372706b7d452f5058e171d8bd4a668e0ae36c1a88dc9e8e35639da2229596697c5e5e98ed41b114ebab629bd8e48fb30eba322e317e824be751d9de1b7ed92dafca2db3449ba9155c68cbf9b8cc5696076240f98ef470f4de9f0dafcd19fd1ff14bd5c99c9c8237799f5ab1d9fb2716c8e9f514c97a06efdfa8adf1886d1737927cd4308a4376cf222b2174f8d876ea2916cccbd06d1c96312cb191d4f9dcea35c53797cc51deac679a5faf7fbe210ec9d42792f99c03e699258b6352f53e47314ec1bbbb8eb96476f5c932bc6493949bcc5171e691f2b75188979a247e08d4bd1ba4ecc27bccec1b1ea2a847517238a52737876be3124f9ba3215bcd777e49aceac072791475bffd0e8ed445b258c42e292f43b757e91cdecd0a64e3af9a1b3ae7b))))))
(br 90
(br 192
(pk 8 32 0x19c2f323a22c38da297c1fd7c0e29a5361c59cbd9a22a79d42fbf9588a17890582f3bd59dc4f2d4c9d40b3b92f937e0d9ab016eaf35f9db34dc79b565f3b3bcb761cfb3a9dd7e7f730feea2f0bbcc36c52d2dcd2293b848dc8b64cd548eaedeb22b14ce99661fccdd5ab0db14295bdecbb6af7cde0b97f9a06317e88cbe12373bd266906eeafa4f0756fe86c5eebcdf7eaa4ccb73bcc4d782c7602c05ba97d836d4bd15b1d1e292dc080516fd1d63ac97ad792fe68aae1d876363f8aecd3ccf27)
(br 204
(br 112
(pk 5 18 0xbf6b573367a3daf3f9a46b9f404bd0691c62d5bfd2667)
(pk 9 35 0x8a2f5446e96671eafcef349ddab02ff0bc216ff4502ca2fe174f8d4d59b9fe9e51bb0defdfb4b1f7b6760b96c62af43642c7a693b93c5b6adaf3eeaac17af4861b16cfbbe7fb7d7e8f63ba84c9dcb86857dffd0ec35ba848f57ef317a5b556295106bf58ee215c67d54b06a7d6af1ea3c52f7e68be0bd1afd3d263feacaedf2dcac13940db54934bf5becd7edaab6bc3b674717a0bc76d797a96057e2b0ef561dafb35fa77e71ac5727025fe05b9de677649d57e112b069d9ce744b338f4445776d55b7d8e93b78d561b0112e976c2e3a07ccae4eabb648fe6ec3a88ea2f27b38cfe638b56ee7625d42756f59aa2775c90d92ed9d8684b011bb5ffe8e289fd6d3b758d7270ed5c3bbf7e8358dcd202899f754d55ffe9c56eada9364ab8348fbe4c97a02375fa4fce1ad3cd5bfafd52bb2b1240881732457b5b3893ced363d7e9d6370bf7cc44773dec2fcfe8d7acc9749a7956e8f5db3fbcc878f67d328897a9f1d5f8dcee690ea5d8e36d59d41a6f01be6d59a576edaa4ed82d363fdfa4c6d28c9dc9e767bc46734e2228b9ef3491d99af2f4c44b17b6d4993cfa77e70dece4593802c62965e9d809dd6d0691dcedf3322bffcd7))
(br 216
(pk 9 42 0xda88a25cdc2576ae760d6acca3a22c70b99c3b4f3b83733b56da9db48da88eb9dff96e33b980477ce0bcd6571d4b0ddfed59aeb2cd0b99de6fda11d42b81667458348e38eb9967645027b1325727849de2ad4945d5599a0d77499c55be5ebd141a7359df0b75ce052c748efd0bb34a42b9d9dc1a08fb56da8ab34b549e3a1d83b5f45ab8e9d4991715f11f25c3552965bb7d659afd5fb9e885b40bfd8a292ba2fbc7592eae750ae5f33bacedcefa0bcec17991166bf57eb2a2676aad492dc52f7b8af61cf452cfea4ac9dc0b6f958623f76e70927e645ef364b567fbb8bb03457e49959d8761ad55b1dbc4b3ad88f988fa2ba29bcea6585c8e5b99dced0eff5ab6d6d7b458bd8a6295b35982ce23ec5687fd2b7bca9733fbfc04026bb5e931d738c42e0d02cce47030b2aefa2fc740cac997300c34ce47378fe46372bb54ed7b18fecb74242e0526371b5fb6ad7e0335de21156357b7cceb56cca22c71d047d653cad518bf41af8eb998aeb23b3c835f59ae76b68b158d581fbc35f556354068af6b6471599dc57bb1f1accc450327)
(pk 9 28 0x11c22815f3785cb73df64fa6646b69d59a3733834d23f9455cecf7a4ffe38804faae0b1efdf2f8ed27fd0492b0ef56bd8ce05818b3fa38e7a42c9499be24032b2311dc9a57b0af56a90d702ffcb2ccdf090d478762baf4dc06af476b93ea296e2f476ce065f6ac73463b6bc037f7fa6474bb2b82c67927ed48059d7719615a7c98ee2403df1b89f7b33805aed2ceb1b99db514b556032ba3c09af2f4c42e7fa4c4499d58ea7c8b1b331cd5c73b2177ea2e23e01158e6cc8a6793a83096b75b53b15a88c42488c9997ac7019b53ea85ef1193997a791eb43a4e8a13caf35fbce2784fbb13d1aba4d72c954999de7315c6c66b737c163bcd2773fa4d9e5f35c24df451b9fa757d1fa561a2f75627b56030dac9943aa0d26da9f46235c6e13ce17a9e37938face4709f45db22bcc1ad58fede4736cd6734c9dcd235c45ff941ac2c48dc6277fb))))
(pk 9 36 0x3b696c51167bf58e29595dbfcff1b39cac1b8b479ce0b1ce416595817ab3563b4101e893e6f52499ab414673091b835c43b62bf552296ac0b7fa380b511d92d52c95dbfdf2c248eef0dda45eef905270dc6d99ab47258c45208fa657ef10b43b3d26a1198dc10b82305f45e979261ac1bf544359baa1d837c9e835ae60c1d4490a3356933f8ddd25f411186b2ce779af42faf53e37093065205a88ee28136a35c4b82658927d061ca9e5156c188d7ae708eac07fd0d605f45e9b438eb8c184812ac6c24bf6e6034f635fda908ab3f41c24ec731b86fceb964a4212125534a37d9bbc05589074b3fb06e77ea6c3bbf0ee64da8d876ef02c4bd0e675c7bff009fe4e038ec938dbf46b9feef6ad05475e1ff56657393fbe2f7989fcf1b0d57cdffd37daba11ce1b463ac18c194fe9fa5e0e517f9fc0b64b577e0ab520ebb64afc6a3d67a0b7cfe1b66568a01cfd73a3d197c3d97a767f76d3e2256123701ffe470b9d4de11869d64e0305e687e767959f46a4749d98332b7f84a7c768af78cd1cde317380cfd2fdfb9f3f6066f938f6d78d9a45fa4dbe9d71a97a5f1db5675829efb2dcce57)))))))
(br 145
(br 155
(br 95
(br 171
(pk 9 31 0x3a5f8b5523594bd4ba0c5b328b46eb1cceb95ce49e86ebcf9a3244770578298cdca65b5c36c4c2d16c2775cca020af110799a36c84842418cebae16d95bd15b9fa4c75088b1098e2d9f2fe841a7d51f2af3467152bc614fb3510734a844450e04c0d02eefb80feb1a32cc63e9f7774d47c07e77a9cc542b0a1b6e4f76bca0cca2a69529f635bbc9c1541c5b6b390acfc6b1a6d60e3bfe05738dd31e4237b45a6022b51f7fdf80eb5d45ce1baf962abd8e47e52df9ee022f52afc0f348e59b3817a26cd699d7eae50f8e781ad6e33dd16955b78662a9c7ba0af090263ad695e774aedea3eaaf28f8d7d237940f057c213bb1e52109064fc849fbf7381cee9dda33bd1dc889ab6715e7d38fe326dedc73ff9992ca50ad6eee122bef9ee6503c8adbb7dfe443974b7d9e14cfa11efdd6f14920c8a3696f526fb48567716efa879d70afeece1d678de52e590a84de0fb1)
(br 121
(pk 7 18 0x1fee749cc79e635aee8cc66af9a22e10fc558a56738af4c2b953be7511ea7cee95b86a5228b62ae2ac99c7d3b0a53e3742815eb23b1c5b2b96bd5a6ee9ce0593e6bec6645310660f8c1409a5cefee3c4b7dc8ac71cc1cd24befbfc29e733876247333bd60b270d)
(br 164
(pk 6 22 0x11239db9d9c085bd189acae5f82b62f5c62b978849dd69f665b7c67663f1496ec749dfec62b)
(br 146
(pk 8 24 0x3df9e8b6dc668611a17b9467c12ae1066d0201e19c4672d8376eb8a4f58499d9eb95e2b37b10994b4d7b6ddeb852ce550736c01f3f9c22aa563d7c6765aea5a91d3bd67a132c486675356c6d19d499f8ca84b728fe99b6e18aac76fc368b774646ea3ca6d8872d1bca027aeebb2486d155e79b7427c308ac49f386aaf5b586d35ec4bc3dc890f31e7d840edb9c578ce556da10bd72f1e9f45290b7a3bdd07b05a26b2e563a8fb98e6203ec4db2e58e67a902a1814064e189d9444ac9ef149b7ce28b8709b62a9a10d)
(pk 9 31 0x75af12829f45ba22d6f2f652e195c25e273b36fb55659ccb6133f193e6fee8df2719d8cfc66041149f9dea7db08cfaac78e3b81dbe2ad92c1452226f610dd23894aa93e2852a17ec925c316d93b955858c25e2df18a4e1aff0e79f17b0a2c7a664a7d9ddfef5db132c7e50869c58e3ba1b8deb6798c0e98bf0b5e131dbfa26f017758a31630a939cf858e577fb4ee518ae76bdbeaeb700883f578ea7f3caa3f1dafc4aff17f85d494a1ba6df39c295cac3ba049f5516e2a4f72814ab666128aa5ac51597d495237402c639ef8281e885e772a319495c8e6d9973c2f3bb6b8a86e82b3d9c2f84c5881308ecf3d271533a7f7a051ed016754ae42a562d5c99f7d645a7d14aa4562af5e38b4d2b5ccaf58e92a4e1a185839a44a8b528ae30680d0a84cde252b69ac99ce6760699dbdf1f7)))))
(br 115
(pk 9 29 0x3174c04ea9f6bdfb6a9de3bcac695717c2f2ecbed27d3573ceacdd20d016c4064fa2cd6d88ebba75f1f7eaf011fbd585b51115835eb9d4e6bb3141a02d233035f8d7e2a928894f96ed3b22387d6633697c99e1bee75650eaed14b3c3bf1aecf7696faa456973df153eb45b110351dfebf28aba18fa4712a424e50915b6317a5caebaef5c1a31fb805eeae19fba3848945f3f7af8a2fbdd2135edccfa94f8a365725c894347e8621ba83811cf072b9872c5f3b721f39b13aa5de212cd3297c1aff739c854d2179b15f3a95cc7e20df73dfa4cd068199e25febf93855066a4863c74df6dd83443b2cf2a4cff70710fba28fc813d7b95c311c88a92b2b955b1015167b8622b11ee0f8a1fa7ccb3bdaa0231ff4b87e7ff89c80403a6ee9e5b0e58aa5fe0d18844e449ef273fcf76b3bc05aa0d253b)
(br 107
(pk 9 26 0x2b8100e7525636f009d83d25d5f1514a2ed1a5620ae0516c8741ace038ecce3d21e715939d14882d4506815cbfc9ad33b4fb348c6e77f816f00e0463e2acf66916a92d52fdfc85f6f9380722934cf45fe1419ed68a3a93bfd8cae6de422fb79d4450783be598144476051d99e239daec888aae7b6dc0707b0ac5fb1d459f6d52b99b1dfe0a3f2fb798b75ce731f1168fbc422e28c7ccf871144a07f90edd6f602868bdaf113eb34eae774b0ea24d1f8157d2702b7a94d203d9153394b620f9e079b1dbb0b317a5ebb0e8a8b0d75723a94b76a9f445051281ea561c76f106b57196225fc9a59a2a6f2f988becd0699caee92c5e2a2b259634502f39dd3b0c7c32053ed724b7fbc454cdce078ceb6bff6feb8779e11332597daa0d313a9c8452d1eb0b34620d78bf7dd1559328c7cf10af5ceae77c9a4ce6fdf)
(br 99
(pk 9 42 0x92032ab59cc3ee026d6c6d32dc0ae6153f03c9a3754d5b46835fca909476266ff0fcace907a91d4fe5db80e6914b061ba9399bfd7e1de9ba9133d0516763b1b34ba5f6fb0676854d6e68b3a99e1f6e3d5fca3a15e16ecf76057e788b66b9d8af748adf2ff5d8fcea4182dc73b3835681e4e526bd76993fee7495b7c046ea3419ff7f2a7f2947626c483dbac8f431fcf0b93b6b753e5b1bb0e7673318d4bfcba3d669adeeb2751065f1c423b09976f5c374abc06819a5d25135ae521275d66a5625b414660ed37f97d1e5594daf6020af1579d5becf2b60cdce5f2d2dea4e9671d6f76e055893ae54d11578f59e9b5ec05be19d483a28ce05578eb5ea3a8778ec99527458eafa47f72136616fb8ad6e9f2b8179c59f72fdce673bd69ee76f97fbd49abd9bf8d140af93d2a484c1cfca973ac9065ba453bccd167b837195c8e5286031c70d1d8eb1663b3916190351fdd728fd84ae109a18c43515a62f2fa7c67cd6f7ba15276f53e9cdaa4bbb16d67f714a4e0a0ddc62b6399857fe1bcb21188b415440e6750afd7c742dd32dcae9382bfc5f3f6b6f0748a1abf94438b69f593bc962b49d165705330659ac6de9bd2d14832bd8347bce5f39)
(br 91
(br 102
(pk 8 24 0x452f4fafcfa7697e523f218eb0829450d1f7ee33ba84734675f318ecd2222d8bc8aa10339abf3e81d4abaf64b27efdd984bde88747cbec6b5c1a113be73dc4566622198c868a22f79735c56ced14844bd876c4459f6699a0db27516af87bd1714d2433a8a88a72bdb34c74acc106cc43975d0445e3d50b7a41a7c23679dac3900d2bd7b6fb357ee71ccb97cc56719e9fe72ea92db8d72b64bb98dd0dae68a53e555e52f93ebf16e7f3bde23839f41a06b11f11528fc967d5f99cc7ce865b54ac64b5f8aacd24b25b10df63387f65de218c57ecc0d19948a86ebd45b3ddac3b61ce47e5f33e2826e781b492fb1df8cf32d3536c3c779c8ab1898d980f6439073490d17b065f6b45174dba181d3e58b3dcea46b1ad1494bf6f)
(pk 9 37 0x4535c7499f5e22da99b9d54d7543acac7d7292481e1aecb2c5f2c2f5399f7be5da5af6391560d78af9df379d59a0d54af6bf258b79f54dffd83acee7459adf419e28bddd6dcaa6f3aad2fb9c4452c23919e98d5e0d258184a036a8078da425b39145265ae4e64d73b54d20365155e06b3974d223dd88e440d39b17e466756f2fefaa4eff71bd00f621291c5b37cfb0f52009b3889cc956bbd5d27da1b554ab269906f926ada3ab93b12cd2c6d32f96ef9528c474eadf595b5aa355af1441af6390d6b7dd7273333f0ce35a1976dfbe3b47944196225020bc179ae6dfdcde7d2fb063acc9a7d80cd24924bd8a5c257b975aca97767c63f7751eed64573b62764b84a876b8b75b474e745672a4b9030d094bf9513677e0a50cc6eae67b810702f00cc7b51af8a04f743115cc6245b1af6d350a5cba022f668b6753e90d988bce60d7b179d406d326fec66f7509755c1c45bf185a6bb339354acda46f714a9623fcf))
(pk 7 24 0xa79c86e1a133a834ae0e73ba4447acd3a864592b012dc502bb907db81a75fd962a501cc4076f1549c1cdbd72cf36ce3a6229bd1c5b1f61a03afcc4867501ec962a52cab9d83fbf691d28bbe6122a2cd65cdd995099bc56223f699be5b8a022511cecef00e79cfdc6fad767af6bf69bfda59afdaa598070d355fe3e834eccd729395ea59a7503))))))
(br 159
(br 125
(pk 9 38 0x10eb5c369d80ddd5cad70af09f4923e8cbd117866e1b6a41b5a50f0fc8ee57f0e85795375c8f90b0658e78ce215ae8c62377306d70f3d523139bbd2bccf238999e0d26d91c5edaf4ad06aada57ae51f816762900a31bd6831fb2f5cca58a26433a168ecbd3bcfbe9751d77afe22c1cf83a48a6e1b9d48e842773ede8871f9ccef66b868f117fdb8b4d22a020af9b33d9cf5c867a6b3a59fb123c2b376c454b15ec7a735d7019ad834daa5b744fe40c5cc06a2a5a3153bd83349835ea0b34ebbe49c3acf9d99445f2a9ff091f374fe7a42455ec06316fbfdb135810a6c55b0dd6dd1360c7a67664da7cd622a934929b769804b74792c526f668c5fb1169a08de57309bc9c3735b31f60b398b74d5a2517a69bd8372a692d3bd7282d37f97b5cb9e44cfc0b0dafb2c42534989bd02dacec359f80a307f2707e76b2ff1130f29cc96fe45a915c463745df121fda4d651f3dc6e9fda643caa4a3093ddde756c4d35b9eb0588ce87f9a1fae57b9d8878300f3c6b0af77)
(br 107
(br 185
(pk 7 22 0x1cb59533b21affc2872b4c1dca2235af8574db11ac6b69ba7fc165d7a2359b9b75701c752f9e47a77038dc8244194f80edb71cf20a4e57970abc099cd3155b8540b1b4bae67109bcaf16816e61d811e9bd938bd24e55e3d39699048e3334de29592f8ae0545fecf0391cca31c7028c43482312f8ec2af93855ffe0d25)
(br 203
(pk 8 25 0x473b18e728e2f6a81daf2345a4e796227642d7b6fb4ccfb52f45e87614f2dcca4f578b5ead56557acca7d99b09e5a42b95103af6d32682949b50249c945731044ecc365a65b897fc6adecfe111fca41274cbc4705a1306eabccf7ed210711f7cdbf74c39c9de50bc89aaf1d7b74babd55e7936d7cef284436d78925fe75c970a85224a5c0e3f1e816bdb7c070bd4b6c955e03e792e36679b9199f523c8bd7c2a37e91c87d8ae7bf8142fd314a135ec4ac2055f2f6b429de9eb99265f6e1b8a46cb25a1b269e829b23d15599cb2db391ba6a8f4bd2d6f7bb4945)
(pk 9 28 0x8a3d631db344a93b24a47c38849d70db196dcd886e531e95e148dd0ccc7d7a1ea578aad0f71f10b637bc43fae33d4a375fcabc7ae7b2f96eff6392d858131a92733cd1fc957214bd771f45052cde48f18f91415e6b5120a3aabcbe5a6760c6abd0b1f7fcf43c450701cc6a46c4c41949c8f5e99e5562f5fcc64fe87895e6202939dc6cbc8233b20d15484012f68aae3684bef28ba4a907ba2285209481bcf667bdb5cd2f62f3b87b5b73c880acffc12d10d15f1c8728b58a2ff21c21fba0d2dccd8e2a33c6d7988222a2ab774ee5890e3774816466735c9cb202373b0db6e775acf22ab4f2a1306514a2142a4a657f88a1a1ad171cda8d6528f70f32832eaf639cc1a098546a73426293292c772d88b658e8262328c4859dc31790d81cfe02d31d9120897348247852458f8da64d66b311446ff2731f0ecf535f64a94f299918aed438d96525b34d38241eaf15c0e523d5159cd342c310d31f0de4ebd378e62a7d919acb26e6322ff1497b662be991e0b27669720a2b6c2da75259c70a504946f0580b5b9ebb3d9cb21a15c2a37b2febdbe596e6702c0edf197fc072936f1603b3557be5eb855bee8a9c3bbad68a0dbd731e3f2e75)))
(br 101
(br 103
(pk 8 25 0xc3fdc8e6f2f45ea22e77aa2b5c29450a4899d6d86d2f33cbef15ecd0d08ec518db75091fcf52835b77599e74daf3eff478bd595f1d6092c3fcd2cd13dd16ff25b28b7bab9691b6041dc9797345bd2323d45a415e67d48e2b797ba0167e306eb6e5c7dbdcf7a52b9b4a2599f3a417544c0333cfdee3a89845544b2718f3d1cec59cf7759a9f512b8757ca3b7660163bf2a8fe7bba4e5330bc8327ee5156c8da32c6dbbe40b26d451dcbbbb9fc30ec893fbd0214af2c5213a8eb131b)
(pk 9 28 0x21c04a3ec578f5eb8d4cfd899c194af53884deeada7d215ae525c321b7af5c6a15b3dee58966945e698db3a0415ac76f3e5b9271db489706527cfc670c6a3d7ae95ee3ef15e6d33f63d20af3cbd1d8c54e215aeeada7c887bbe0b11ba3d7bcfb627d83222720df3e55e1eef4de915cae1af87a1ccfb3e262f2852e1e42cb7b20ddbcb9aedf60d7b0696e06ad1e97d1431379a80abca5b042345b93333c868f378169f2c9667f1d9cc72597a7babb48868e1888b3e4a23cd2bd93e2dcf4597cb88ba324710cd42ad8266f3b3de7be08f4f2c057b33cbd3e5f16e391cb7129125d9e474f8a8347ac7cd04192e8cf53be1b5b218349a4bbba4721835697b666f3872bc70cf6573323c326f4af23a2da59b8cb269638c467633bd88de0d029e85b6923a098e2d91d04624392e0d672f4839a1be5cecee8f52bd47d3e1fca10e95e8676886b8060b9e20dd201a59f28e945a57f96e14b464e4db3a51c1a25d3e0d10618e796e58d1459991dfe5766a4ed2128ef620ec888d631327d7d1e51b572b8f844aea41d286c190f4497ce2177456d2bd275494486ff25bd75ec562534665d27777861e9d4795b11b5c7d133ff3c37f21c41ae1ad21995b71aae58d04713b75))
(br 95
(br 185
(pk 7 22 0x144be3fe399f726f6dcf2053d02dca6f4321eb3819588ccde2be7ec4412c8698efe6f388ab1d1f5c33b2cd9f33d457a358f53f2731d9a93a8bb8418136d814c631fa29f9728945048743114439d8ee0716fb171f15bfc9b1578af055ca899b73e3d06eaf9fc6d39)
(br 53
(pk 6 23 0x2e51f88b1d6832c53269e18b94b722f0c5564bef5fce1d5790f1a972bc9a60bd24b8385d797b9486e933f731d9cbe70cf73c3d2ad841d48e419)
(pk 9 29 0xd8374ef495eca4958fdb712905ad1e336784b49ff293b1115fe7a6716bfb808ac085b125bd584fbdf2d7010d499dfe518f115fed693ae59e5ca561402a93729e99f45bea96dd13129e4feb5e6c5fcbbd013f84b1a0cee6f43d3bb348f90d32aaf3d9bd1b0efbd0cb8faa56b99fe2bcd31c82b1d9ab947aff02a288699df128ed52d6228c59a6f28eecf9382f772abc64d8579e87945112e32f404a207f29d68b2d3c83364b71799f724bf7238ec56ff6986bc6822f4519e8ace39548385504155171678638e673cb069de5cd02c793f27289293ffe59a49493e76289da2c7e6763bdcccafa6c62b8075ec058e256fa64d66f1a835eb4718678e42b90ecd6f7939ea798f28a1e52ccf8549d99b08d44a6f6f96e6357a28f06b1c5693a434924ece514799bd635484b2d663c30b5c6b1e2535d106b86ff15b1a4ee3e90edc667adee63cf7796cae533dfc04f5df3ed85fe0d06ca87e56577ba109f6aaf71f485de541329fc0effb20d74ae563af458dc96ba167bedc4a33cd01cec1d91938af49779737a290abc5f491be5573e1ec7948795527f5f)))
(pk 7 31 0x17a573c889419e59cc1a3b95816d7b1994aaf824106a29aacc7ca2519702622764b99f1f0caee2941015f15cfe3b0300f344b8a5fcfc3bff4f8feff4b9558f4f70695cc676d226b38dea2b1918fadd2d23b5e5e8eddd3cb34ea1d7dd057b238c7c8a22e206af6295f5c8131159dc7c2256ff631e850ee6f5c5997c8a0d157f98810fdda709b7a69637763b6c43f9)))))
(br 163
(br 125
(pk 8 30 0x1b856592f4566e6b06f27123fe7ad3bc7fb9415e250078757a7d373bd4282031f67e1b9f6bf67fb9bdfc6f2b6ee896194d9ac27df6fecf596dc196f5efe24e50ad62253b16b8779ef778af0325563ffae909b9ad3625430264edba6d9e431e5beffb2dee0c4d9da7d9e6a1d8843c3f77da2ab7cb50b7a7968205ac96b9f964085eb40296f14d8ca1a6dd0ceccce6297f2f64ac7a2012c42b6de9f3cb1cef6f59ca20587f3a58b18f5eaf1064dc6ac199c4ae3f9a3c9b7a23577)
(pk 9 32 0x938edfd832c587074c9d686c5ea4e9f3b1c44bf82688299cdc3b5d1fcbd5c9de0761d36d57c9f456f71a99d471c4d055e5e8ac06a26f4da76a8508536fe77ad038d415051333e681266f732aeb829b86ccec381d372124e7f9df747f1585afe0b273381d874d90de43b4fbb835dd7ee9f019d4da2cca2f0d8642f1206544082fcd701a7c566d9da5f0c849d2830a492fe1eeb4ee3a842b820ed4414eb1dab9aee8f70cbc96251091fee58ecd0dbb83c8f7f7ad6696f649a037f97c7e373a5569b08d4360a12ccce04ad3bc9f3c0d9bedc37218bd16779fc01962b5ee7f938f70db4351ff7aab62ab63872941994ce350db7a2d8bd27b2377ca0a2d439e1a4fe0a77342aac6eff3fa7c24f767183cf33a26b9406bf9432a276dbf885f31cde4e2d82093b5fb4c12ce70c743203fc927f7512eb786e16c9c93857ab4c939394ac4a3be699c02938ac144a5d33a7cfb3b08679cf06aabcbab5c54f13b272a47c0981ace36a2d7293fb8067e4ee89c33abfba433cba4062b7b906a13adb9fe1da4e6e6751416f6b63))
(br 160
(pk 7 27 0x4a2d18fb9ef273b59e863b7b9cc067f7fafd2149ced43025d959feb77704b2e4385a86c24d6349cbd258af0c2bf10522b4ccede8dc4300406ee316ffb9ee564b17f9c46144a07847ee8a7397c04d6df258a91415e344f737052fe24077746e8269d3339d10c8a7335b1be47b6112b6e6754ae964f44371f0d82975ce45338dc1979)
(br 187
(pk 5 13 0x5f36cee6a3c2ba3772c48a66e31bcbcd39f0efc9e4861b)
(br 171
(pk 9 27 0x168e99bbd23b4cf26561d326d9bd426b3bc0f3e2d3495c2fddd68b73d8e23d32a8b604c6df39c7ceea220d55e91f44cf76b4fa676e745ade59653cdd71bd2281ddd348dea3cd2d35b0e9967d491334d41a51e21c8ee737ad509e4ca779ac0f3e01cd3a6443214afcd2058e51e14ce06e15bba881334ab914eae414ce35328c4f2a9e1a108abc226687b3b957a96b89b6e3f27290d5bc6de4e5b025cd22c2b2a5328b7fe1aae9278f24e5a36ac994327d195e404027f0391a28eea2ef4e7155ba1ca0cb7a5ea38419d07f129cc767d6568fe8c4516d1ede91e193e9e76e66b48fe0e774d43fd4e780eba20ce76f571277f16d93388a8d1edb895fec20a3510e653cb1f860ebfcd26da26f55ba7979a462518975bd0147915a67932c11209094e93bc9c9a6f15927231ba893504556fe57cd239152bcca238495d074c625e2308a8d5c56f7698830ef3a0afcfe0e707026c75c9a5fd9a6515799c14ee78ae5e2d790127f9ade37f1)
(pk 9 28 0x1c802efd057bbb2a4fce67f35945198307592ee7d924c92a32e3e9274146443f3900ffc1fc1023ea68c68d053e551d253b3b407331c8a99728f3b868db717e76b476aea4ec74f86c5eae7bd8d1e9803a6ce51bb329d68b1d6f9ce0e739b8a5c33b45dabc17f9a4ba1b8aaec258f19e37bc829a15ffcd0ae4d12b54967332b0b331043f3a7d05272f569051e363ad271aae54585af3386a675cb0a58b73152b7cca5a7d08c817a9ccbd059be1b1baa4f2cba6698a88bc5404fa5e9465ce7333968508325d3e46d89b1bd8d4519e9112c58708e0c7963fa25edcdcf1e10674d7a43321789416091e2a25ff0545d7f3f5d84a6f520fe647dbfb9c6e35d13fef663517969f0d77392a3c2a15a3760fd548706dcce72d2f154fae1a08899584b4bd5480a3cfe734bd30060b18b63d32ff93804e69f2d49c1c1ad4a5197f9fb9cf9a255165d16b345b5ca8a2dce967d81ce65e9ce348bd6895e465163d941933ebc63edcc08ba6b258d71a7fc41a3ce616d6850582bded322ad8c7918dae73581c759cedbdbd)))))))
(br 133
(br 151
(br 161
(br 99
(pk 8 25 0x13466032737596ae5ad840d933bc63c9953881aba06c11d6935e86de4ea5bfdc5ef381e7f8692a6b216bdbf6d780d72072eb7803ff16f09db7bc79c46f4f135264b019cdfb5cb086896a4a8816717382be6c03079dac8761764ca86d36df3ad64df1ba82c71579de0d913996e8f33026f9acff1b00a09f64c93a9035d60377d740f088ecbdc21dfacf7611ad55eb548ef5e61411da6cbd3f30fa805be73b94526c1a2ae76173cd9d6c922af6b65e9740e4d1156e8687b53ffc4d8238d926c8a4f153b12bd68abd84124324d7f816fcad67f855ad659875efb98084767593d36664d74dc8445de96c523ea258acb7c6b26b06fca6fba4831ba74c98cb4d8a8ab60c0cbeb7d1e05b6220dd2f76f0d783516c5724797a48e06ac46b22df168aa28873c883db85)
(pk 8 22 0x9ad0e3d9c40f09342dfe179c4d8205b22d0ca6f0888b64d26dfdd2d8987fc4fb20789b04f4eb0a47f15e903c8593489fcaabdce1a389f5ce8f1347e5b115579d814154d591681535678f91dacfe661dc98f442f7c14b19026f783536140a5a0c8a1c6ba2ac8ef9c1cc340e454991c7adf336b61db81f445ca7a13cfeedae9ac55e4b2d0648e07f4b79ce7d11065ea6603e0ada933c8b67fb15262d9adfbb1d1edb974f2227a02613c8b6758348e1589fc89a43ac8d8545bff808fc0e0a83626ff7f292b10578ba6d6dcde44c1e4a238941a4841e5c8189acc5d0a268388ad67fef822bbefc319915ce6b5949a6c3633071fba5eeffa9))
(br 75
(pk 4 9 0x1a028b0396ee7639e5be41615d)
(br 114
(pk 5 12 0x9b2ea081279e8bf8fbb26937809cdd20a3f)
(br 98
(pk 5 16 0x39c6cce973ca8489341bed97bd3065bebae39c9b040e3f47b1c191527b7e8b15ee6f)
(br 113
(br 146
(pk 7 27 0xd5be243b06e18552994fa0d70df739e6c0a5b11af4a4d17a98e4784c316f9187e72e9117b5203575bef9670470a47d72a426b33a6cb5db3f2ab6c64d6f951f3d00d148abd8cf6ceb16db770cbb8eb75f23f1ebd51623c7c5d06be546c80a557cc30402a97f82bd5728fdc374cb9db1aec65b71fbe565044536673b)
(pk 9 39 0x35f891b1960f9dd2dba926f0a652f40358faf2d1e852a8fc9af53891cca5e88737f6ce7279d65e9a47e5b9960a5dc7dc31e57c5b45b4d8aa97ca883f5d1348f2dbdc6ad7a2caaf7bd4e2476b60342d7b0def71fa16f54b511bdf6192e9cc8c1fbdc1a04dbccb7a934e2a3f722d7bd578bd32a8aabcbb84239f4abbfc41ff8bfcf10d02b2c50349b041cfc4492ea42f952a6c8c09bde259966727be4dbce0877ae31f35f6c6a8b594138b14b13fb8fbe4ba674b86fc1c7b86a5235ae9b0afb9100d2f45b7af6d1e52688b9d683516297415e55c348fa942a8d75cb14856ba5c8793c0d029b02f19036e50107e2c395524ef70d23e58af6c55974a94326b049a24f39a42f928cd9ef72466789947dce0d524ce5ae8d369762851720b67d2a5ed4829ccbae92c5215ae156b278adaebaabdc333a5df29b6f51db84f25dfde28f3e9539cfa974d5f3b))
(pk 7 26 0x1584aa8bce3b7aae4ce2c6fce74d479cf6baa4b74b910f4ce7e78b78047654b9d36283575c4b8ef9c9a2d89832c75caa47ed35ae7f1eb15be0730a2d139c762160d3d5860ae8a4d25b8fd8ea91bc9a14f3b3967fc2a6d0ef862e4edfc2aaeb1d2da6c5e928f8133e83225f4835be1b628a47ac7f7))))))
(br 97
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 159
(br 161
(pk 8 30 0x74b3ca83af3fdccf0a82b23b7f9e59dd63da0ce6931b2f4c71544d7d7b517f5c8327133d85949ff1c9d5eff6bc163342ca4dc95c56d4465710ff1bcf3f3e7fc527301b5e253497a827f1f8ec70dd783774c2f0e7b62b915b2ba889239bfc1c1575add3ece62b6c2d131d80cfeee934366f010af17a57c77727ca20c9bd36d71adf26fdf0ec15db28c1311adf23d5245fdf2dd3ac76e91fbfddc6bdbcbd3891cf3270498267a0832bd99d26d7927737f8fc6327a141ec1b901c2bc6d0f77c763649c14bd23a4cbe9f2a53ede52679882486e92d2744d7877d7ba46d05a65e937270dbee42c0eae9e1831e8dbfb8f887278c4fca6f8f)
(br 114
(pk 5 18 0x38fd1363057fbb67f11478830da42e93373c7a49cf9bca28f31)
(br 98
(pk 8 25 0x1850709358e170f719473417472f4882e195d733e5c27e7c9cdb15b1cc45848e10611b5d4429b29b46235b8cbfecf06af9171b0445d471927638211fba0e68c3cca62ee1865c7a95edf1c83217466d1adbc4f633786d9a279bd2bc7ec190f25ae5362a8f0dc9c63211642e93a331af587512898b7d214799e260c4ca779708daa492cfec47c558e5e910b91c97939bc282e82c66d9bc36e3e93d481749f086cde319f0c4366769a3d05273f97a9f5167ab94403ad2f4048e2b7846d48513057f8c4fe575f)
(pk 9 33 0x708e8859701b7c8ec77c8463bb8fedc5c8f0a3f36c366f48443a6c909d82f7270cd28c7e20cfb258ee8a422b6b96fb8f82b060e4b864cfcd01fb8eee3e6b870c2a31fc9c0d0d92724eeedf0d927c68c144396609ebe69bc62359da57a7802369718ac99d9eae068083284d9a57268833683b2301b1dde2649c0a02c79add1458c7ce206838c58e5c3195e1b37b8f9dc7705ff1b51836ae03e90c22e8ea46df7c046d485137f828c44f3b2baf84f467bcb9c49a6737b1dfe279be4e0328c4cc3be23312fb3e7c7a05d949e93ac98c471709e8ceddcb38e67cf97a0a53d1e1b5905f1d274d9279fc223cd1e804e0a7df2774b98986a43cb5af910e384c71766b1b7c363d2f88ddc548b8695203043ccb9b4cfff1ae698e41ac70bdc806c788a92a91cad7465f4fc9cde577f00ca96686c1b035c99fdccf0223c50e3db190f16d7297bc310e95e71594b836cdf73f06ffca304cd3d0b3363b01bfc046ce186a57c9c230fe76362f43424b1a08f73c190a3f8b8763d28864c5be2788b3b1b4bacab8cf90af8a97f6f93))))
(br 160
(br 169
(pk 1 0 0x65)
(br 195
(pk 7 23 0x1efee54ece6b973bfd64cb1d4dbf9ac2e3ddfd0c42dbfdd65feaaf1dd0cf76b16f1e37f6c1916f2e173de4c831fce46921d108abe21ddb1ce13392e6517f1cbd06564c71729d0c8e2ff3a78769a16e4a53a1876ce3694f260c8e49a89a89159ff226a363)
(pk 9 37 0x549bcffb225b74856bae544c96cf24ebebd8c5720ee926adde22876b68f6f9f4bd1c7dac56d130754a6db174bb9fd72aaf70f216e18da696dc2d7fcf15784325b2049d6f49fb813ee7270cbf445a506651492c0f5287462de36bf69b67ae526031cbfde2df268af38939d0945a71a84766a3daa5ae749d525f5c97adecec604af3ebc515ce652d386743a46495fb51c9c554eebe8fa766bde6704ac409a703dd2ff788da95ee732fe5db633b0ee0339a94cee74b9bc5f259db346f9382a1267f7432d78f17f4e9dc306c5d8d3c7b836e3fe22b6908874dae5a71ee3ad8b7b9c4aca0915130e9bfeefe3b49e257390f70c248b9e0195549def0da6cd645a7c18b10db38fe721da2ed85d8c29ee3b460fa4a02be4b10be72386c55e73f1f51f76c1b34832b224e73117e5c773a051704712938a4fa4d05a74316af42199e75722daa4249774dbc4df1b7cb6ed62af1be4e9c5f0dd9126debd148191d17f71cebeaadb4c9a936fb6ef12797b4403d6a280f1d6e76f49cbd59218ea6d524d67236379)))
(br 165
(pk 9 41 0x1295d05adbe12ffae49a3f7b9fc1951d069d72e745aca7dc3c108aaa99b3ddce8c46040cfddadf3d5eb2390112009477395d049d73efb69b5c9638c8a4ee9da77cac93c07067be389e6a0896f6c773cb12ced3dac9a078da2a819720e49dccef3ff55be1ad55980f19bfc8f27f588eb72e5fc7d2a7b64a48f8515b0ed3e4712bd69d7484939e64c7d5d0cd3dfe9310e4b834e03d18ab1e11c624e4e473cb268a4fe25cd16d74a4fabfdc0b6d32d2a6db0e073b8b5e5a3ced04f1f719e699b8c550a2aa313e553b69c9dbe2427aac591e0da9ec6034d81d3e5d02d1e76f73516ef747b181653c9c08f7a73191c724e1511a59de256341524b761c2ddcbb6938551f9a076f89334d94e7a7ba3d4e665dc76708cd612f344a6c0f6f8773e661da7cf22ab55781ddd76dbf4e3d4f04a4e3c138e76c943245855e2df4f13d991d9a23928f40f0956ec702cc5bc8acf)
(br 116
(pk 6 30 0x3e491f00f4b9096ef73347a7b78d7bee1a4d75c05835ae3dc7625be7301a4e67f222544f4312caedf89819331b73c0e5883de79b1bcadb62b23aa24d)
(br 171
(pk 9 25 0xf76f1559a2d95cf2e94840f771bf6e1dbdcff2bb0a8865bc64e571fbdc1c93acbbc939d9ced7a8adceeb7ba42de3bb877b70498936a47b897390f065272b9e5743b379e46d6dcad8effe713b1e5bc8b61fad6695c660f44d26154d17b72a23b8e2b57215f0622b903cba763bbbd26b5c6dcf0eadc3b7742a3b5d6795d9a71db83ad2711e8a5496b695ea2d0e04c0f5cb348f8e1d845c79c69df174040f3896eff39a8aa52712ae41dfcb5cf7cf3c9acf2c52e71768ae58c9cee2135b14bbf9477c8e447f2d8ad8877f80b3112a4e14169210af73cbfef8c4768a0578b54962cbbb49bca97f2439eb5d441491c2815e5a6d570fe70deaa77e937c1e05679d273779382d3bb9ffd2673895ae15cf21e710aa3a8ae40e457baf607aa9db343b839a476ae0528a28fa7647314f)
(pk 9 30 0x5e877caf7ba08a49e4af575ab90e9ee9eff0704da0ce7017bf48824778adca93b49c437774c69058c32707013bced9f825f912ee1d988d27a14ae92724f37d21593257ec479629412c526312e883f11b7fc5d03dae0a097fe0a6aaa521092737c818a4a877272dc55057cd8359d95078ff2aee23c1524cc82e70709b0578dab5d212e81f9c2bca78f14f76cf2d89f4ef1b5366913ddccd265bad71d03fb936f73b8eef70231c719828f712935aea93bcb77f99b9c4a0349c04a834892a0293dcc7b787e09624ec3d9b63b351e793981e253323b62bd9502c2a061df70da0af703d7b4d9de6693f896e020741db9046960cad10ef23caa9b32ddb549d3fe7676ccb12db4253d2a5a40acd272ab95e21f5b14da423ab40ed74a8761dd250477fdbc57c70d363e9090f2b974447a9eee0ec9e54b733411d63a6ce245b915b2a4da17449decd49c1537261f5df1303bf88e0380712d8a6e42de2d057f3a26a2078da7795dfe45df2a47ff76f8f5ce5744c56d040545210396e9acf)))))))))
(br 136
(br 151
(pk 8 31 0x6a31f6bdeb9fd45f2972a8f2eb791d47cce04ce244362514b0b1c3b06f373b7f813338fc15d3292e9178488fb930aa4e6c933b8dc979c0d9149a2803a6bd0df15be15f72f9d49b0f421d1c6ce25d513b6499acacf29be70a83c2bff16c9b5103c7ff3be92815d66fb781b47129756d38fb9cebd175360a1b32cef63b86f578d90438b6e77b953b3a9ce2f7dcf73b3dd1c3b036f8bdff7a9ce4a6107b242aeac777a7)
(br 159
(br 115
(pk 9 33 0x630b4ed16690ea76e229dc47a759e5b56bdea8e22f78d4019db2b08b9a71b2a0d8d4b6081c9e23e384ac7641dd39587f3fc06dea71f889534bd68376538945c125da9caca4123bcaacc41de24fd362976ceb5d9bc36d89a44a8b639ac7a95a70eec8fe9e731c6099e62076aab8ef0d9d6f545acef8765ba9587748c4475daab7da7e6f2c4d6655ae7d81c4824ef9e5b258e63972cf3bd8462650fdf615749289048ee48ff4e64b49ae3fa6c13831a77eec74ef855be2577b5062a73f3ffac3b039fcef699adb561e35a785d89254ac2e4e962f9379d9942aef2ddfb63aec564f3fb98fe128fdaaeb597ac56c2e355c93d8735b25be3616bdd99584dee186d2e6597caa9dbef588877f217065aac38d585ae4d6a2c903f704b6474ff171595c25a715b3fcec65731d3fe3b5af9215b5aebb15fec6b4f1f6ff032c7ceb1b06b951bcd24a2adfb5386ce6572780cefc2c13b130a437327)
(br 107
(pk 8 35 0x3a568c73ed37fa0a4e63021ddc8f51e29399958e307271d9d24fdb7a8774ede1dabb6af78a56b5eb92c5fb0ba959a0b8ff1b4c8e017d9833fff8d25e1bced94153ba71d6080573ee53b99659a0277a9d047fbf762b9c82ab5cdfee633b178decab947bfd9e8214e91da2845b1bd59254e73e294132a3d8ef7351691c6a2d2af47bfd2e2f45aeca28a1da734a4e6fc27b9bcb77f8bce645c398c3b0ab4995492587bee295c8bc5a69df13e0d139a42bb36d1e31dbf0e41ff22988297bcef3485179bc653b7ec8e8b00b6a47f73dd5cb901b6bd6d3070c527417bc5ec380828520e45250f4c6cd016f8ea9d72822f6f228dedb1ca3c0e6567)
(br 111
(pk 8 33 0x366505611e9e46a0bb6dc354a26591d96e9b259ad4a82d549cf22f339173c91f0baabd52898dbcf1a9b8551ebff6c62668f5bc3b33b7cecca8b6bc8679179b6f523babccea48a44793ddb09768a74aec5c75c38baeeb921ac4c1b392ecf4229bb4c56f7055c9a4cac961c70dce28b6f96e68c40f3e678df761703b190c87a9f33eec881dbfdd8d5be07378c58ccb82ebe318bd1)
(br 171
(pk 5 17 0x1fc14a914441938941b7a9099c7fdf1a969b66f91c5d9207)
(br 163
(pk 7 25 0x1ebe90da89de1676ed224e1b43f72caba7dc32ee6d45fcbbc2b73dfe6512828b906dd77602f53280c5ea53982bfcec289d8a4dd9a6d82a6dbede35338b3be1961cdf6b1ffe45d9bbe5be0abae0c9acce3561d4a2ec9)
(pk 9 33 0x386053727bd6e4b0e4f7a43d899fe77bec43022edff63ec6c2b96931ef81cdb9f398c7218a5540e5d9d255a77fa2d8eb27a1ebfc09d38311c4537ce21399be8421edddca2eddf75fe45dc8fec400807feecc1dc81eae832af70d526e39e936fb614cb8898d911b11c81fa4e83615875ae9b1cc7e639af7592a280b4d84f4561d8260cdd710ae69c45529710ee1b35feb26d8d85527398acca25fd8cd17655fb5cd8f88e0dc7d3e97095726e02573299b2770d84472ba2ad61c693ac00abb1967dc6ca8d2db61ca320aa2bdf0ae6421de06459b0eb00777c3b1f06df670f438aac8ab92ee7c454e76109b6dd243ad076b94e1d452d44d871d9b68f0a27e6c1f3c1b1d038b88a4f8c4b1388c195c7592285ae76b2548b4adf0945a8b849f3a4f8e9e9b8b161c05c352452971b8d4376fc9362a737a7a358985a6e53a2dc86fe4ae4ce256c4ecd93e1638cc4e2453980d729ba929c3a6f9e0f77c39a70c4dc894e45679f9beb97f0381406256fb6e3a2e1b95d1))))))
(br 163
(br 115
(pk 8 25 0x3dc5d1fce8fef127dd9d9045f9de7818bbbf789cf54f7096900d9f270de76cf3affc0a819db29ee93e3b08cf3b1b1fd7e093f173e49e825db9bc545fb2bbddacf914a3f45b35eb67dd75fca9e0cbc4f2c73bc3f123a69c918584fb9eecb6495d7a3586d7277b277c219ef277fbec52cd557b24dda9544f2f9c1877213c5ac73b94ed2f877242e64a78de6a563f946ed8e5ea2d046b64b4a4e6aff85595b09be43778bbf77f89b23dc5d3f018b6a11d5c994ec3b55774f26f14b3504f75e8e7271c74d8eff6fb0d38b39e6693ec6d2240f7f2826f126a1b05d7d92a725)
(br 114
(pk 3 3 0x335fd4e17)
(br 125
(pk 9 34 0xd21df271dbfc97e2575280f676f53ec481539454e5451c1a94b73580fb9cc13fe8678ef80cc1959be2930f9b077831b37efc0f3085edd7885a6c65197edbec28f7f8fd42292108b9b66f018aebd32d72b457a7004e675a6d68d23f1eba7dca7ff01c9c9395da704779fed2c3c28af5a52747a6d72f580a582db3ee3d1b3d53671378a254e2d23bc6b86daab7dbee51949806e471939274b3dd8794ffe57019d8f73bd9a5ebad05a6fd92c760d9f9f6ff615c972077e0a8540ad69b7d054ef56517ec1fed8ca32b91ef3b2a37b2b08a4c2b21dfb86e2e7be8b35425f819bc435e9452d68c1ad669e95bf9aa7fcdb2572bf7daf5635295dee778b5dfdcc7dd1037e3be7f9477da47ff5b3c7bad125f81ac48b5ba5a2a031a709ee2ee3e7be683aecfb8dbfc7e650fc6f5baf55cb571855685c36cf591799406573b16ac80c372716a4e655295c2e3f39af4f77fc14f02bf896e9b4f21a9c6b957ecef39bd4caa5019625eafc9682df67)
(pk 8 29 0x1d0bb1876b96116d8e0aa799d92b944f079e443be4b1218f74fa78b667648bc8679b9028ec323486f3fe26494ad0d609eeb4867916de290b3c52f501a7b1dbe020c98efe3aae36618b2ea88ae1d5a24c76fa4ec1a942544e2b28b2bc981d8d93caa2950be5681333a89c504058cae8b49e6c12be7d873993efe4fb28da1d90813064ecd3c701bd4565536c914b0a0a4dbede0b8eaf43b0e85cd1bc3b69a7))))
(pk 8 32 0x791ce527791d85ee820d9293631c94e20e2396287837ce0c889d3dce555e1e4363d9de7d01e08a4715ebe5b9c723fc9c7114fab1d0c2523bbad32c585eb9fc5472791c5948e3201de27301c9c1e128c72ae19e4ba36ae7b8fdce7d7a9740f154759f92e8607ac847d45b2abb15be4eccf5d88b0a084856e1e367aeedb8fe147f698ffb6f5b54522db3406eec276c94bab92831896e825eb7cd79277bb2dd8edbbf39fe0e12e3825be045d3baed8eae094d78955d9ae703895c97a82316fb0a4ef74dedc3f3f8adb1c6b257b877924ebaec52361d9a7ce1b2b2e43b12290386d4a5ea08ad362518856f055a452e75dc787c956f67))))
(br 134
(br 155
(br 115
(br 126
(pk 8 27 0x1ac32cf1acbb3eaa58c8ee7859ac6d69ef14d88b1dea364d9d3d6a4b0e4e5691f51b3032ae0ab18ead636463bf1c2f0c89116472d7a8e88c832cfed19accea5aaa3491af8ef1a55f621523e91e38ca4952f955db279d8e21a32c3d3d5228c8b761eb9466365973e26f1d4daa1d984b6234b1fabe5aa758d7071878ab7881c61f84b73331d1cc195c36a57302348084a55e2b927868191978cd2c76c5eb2f83576cf03)
(pk 9 29 0x37869996bfdd21b738a477bede278b9ccd7265bd6560ad96a5151f64a6630ec3da4692ab33c55636337ade21125156c4cb0af185d17dd199a40e122a25b5cb6bb473b91a48d18a4d25f679f665b99fe5441b5b296fc58f8857871a7f63583ae4ff4fb31f4660f4e388b9fe2aa5459ebbe9a5eab912f48aaa7114f8dd49b71dadeeba62d03ea82ba36683572b6b9c55f6711ac67e999ebe0425521e571068c5b83306f5e1ccf2b919156cc5af589219bf636e732cae2a23a578a6dcc664d9f6d34676b0ffe0ad2919d88b3a8bc73290217cb5b4767affd4e2d45d09bd36687e77ce9b5e658398ce60cb0b32bd6d7b9c1aa70a4897dfb1595c5f2a3b3b754071f655bf66b8b4a52a35deb539a6a72b91c6bb5eb9070dbacc62329f506c47a673bf4f1fbc2d493acfaf5bd4ccd5c6f93b57e4e514818a71b3891daf7a8d31b661a598ab2193c41b5bc63bc3673ea8f67116cd37d5a10f4fff951a49e5a0dfd85b8a4869f1e90f668b62f23b31562320d3acd56b6d317b9c1ae273467ac36d375199cc555c573b3900ee7d36b643d16f59f68abeae4ed348b5d4d35f6bc1a778b6d52381))
(br 121
(br 111
(pk 9 36 0x31d9aea4dbea47d6d6b2c7fed0dd26cd75ae61ea42e431d67c6d5d778afc878ea3ead068b736e47d92d72897ee8c4b1215ad8434b2b09772c1afc43e7d75cb70bb5b67c4c2b8b1692d5c0d25d28520a67bec5f5af725afd4e030b9d5cc67a33062a5ba95ac65d3668ea7d39995aaf5b3df2ccb2dd4a45f791cae23679cdf680d6a2d98cc9b330a61dd4065269c543e173a5984d74ad3ff34cb5af632abd5eb5f92cae0f33ceeb32a8aaeaf9f27f0e332f34ffcee851f45c5b11d0cf77fba99266563dd155c7e0f67ccc2ebf155a5c8e7d1cd5c5eb4b92a998daa50327c4190c5e64f0c89873df830211bcaa903c3dc95f8d6cf5723795bd775b60af05d5c55697178b6190f43d64f74c99f7da0434e7f98ee4aea49fecccf2a4d853f60f19bdd4e56d7e124e51b53ae36238d63336e783575c065d79b61cbaf3e30f1726e9c0d751cc7f830cf3cea5e1fab81e0e23815cc7e1fd28750a06f111fde078ea545605ff00c8efc1ad33b)
(pk 9 35 0x7da0d4fb06695ae14a28fc473a4962f62b5b290d8ab093fe2c5d5efaa976d2e8b4fa57b5b065a7dd6c4866b78a0af0bb345ecc22a5dc81a174f832c52192fdc3688e1cf5852fa2f6b6d61c4c3d18b6c6c18323986bd63b2b0d78c7ddf8ce6cd22ac29e915548ef3cff4dbd7a7041b30d3ee2f1994a7c6bc67fea8b7b93d4109d67ba59d26b4db19f9a68a1559959fe1a1fb9a30830a4dfcb2e69c1ca933570885f20ca41a4b3497e15e573ba8e4e510fa40c2581841911c415b5b73b5424ba4a5a61761df60306441ffa9c1e3fd9ee76699ad34b0286810a3118578322322f70ba9c06069f45e348188d2c3ea30a06d180d4a867fe2a9c03f702d242eb1227873d3a4a9037aaeb8bc7a22a770da6c552b38962a3f0ab4b06733340ec1fb897f2c66f758ad71a72422a5bec66ad7f706fec2e3ecf58bdeea485ebeff339cd1853e2175b9ee2dcfc2eb5d5c2b79ec383666f5c2ec3994b15ae7d9ac52d311ff8b769749de633f292760efdd5ccf4a1f7fe0f120ebfd9e69e9529727663bf5ae6b75))
(br 109
(pk 9 37 0xe19bca87296b60d6b8da35df2d6f2b5ea92dcce8b158527e125135b5f2f59af7326cc2c2ffafccdc34f15273055bfb26c8309b4f6b7bafdb13df3c1ad3d520f179539e1733e26de8eb3d30bccec2255f0837cbc4db749d572b0602d53e5bc49fe27b339808947ef92b8d7ee3a8a0de1a9ed8ba43ac65fb749146df91aeeb8531321e20d52e18df837391e9c67fc8499daa3b66b9dfb2f93cd333b7828fdee448625a6c56f73a889b5a23ec2c6d8ea1be20426774936f590dc360c56062237bdfe445f786f223e0d2f9153da622e66169828961ae722d381df8baba487b4c4456e1b0601b9e78b6a9fc5a40f387b129c086d01829f2d68108ad96ecf22df8eac2c066f7743fa903d9ebf51f2f22c3637cf90d9a078bc78b5a26eaf7228879e3a6967722a83b12d99fafa85ebb62bf11d14359157c9ef5aff0b1825679e1286808de1bfd70dacda326d975c5f9ed6774ab631f39c5f423597cdb0422217d1f15763a619f753e3efa9a55c9f670ce5fc710c6d2d2fa79eba28be4a3a27e33349f5fcf094bfbd09f9ed88ab6042a11b58c7461e4b2537bd6c21a3babe2f022578ecda442f31d1db70bdebe12b9bd3e229d1d8778ccf1be1fba3)
(pk 9 34 0x37b246b7d389f69d936ce3a978496168b7cb5b1eef58e6526c348e65b55767d8bc71dbbd5163b0dbe52c1ba5399de5f03db13304b67461eff9a33a63f16e332f1ed3327cbceb45a2968eca53f3983695399620aee90c3f52bd52c365ace1d828181aee82a10a8f86ceeb336d8750be8362e052599b4c5a76019bd9dd53cefbf1fec9111adfe7aa49ded8afce606667daa441915ee2a5f698fcb7cf11b4817a4278518c1ade0a52c8e1b110ef9cb4ce37bbdf336e931d4816fcbf3383c7503dd2a9348eacf4e06bb0eca8574cf7732dcbe4519cfcc3b334c9ffe47e20fc8cdea770c962f6703699efc6d9a759ad8a3b258cecf3597a9dc33a877ee9e5f5701fae59effc5a6465f020fc8a35deb1560ceb36a970ced2d012dc461da925bb25ef3296bc53f4c1ea7df8bf751e81efdb3cd6a496e6d1d552cf23e917e77872b98374b158752a1370c7e5721ae404d3bf26d188b18b67d1b1fef5d18461b5a227ed15eb1b452bf3f6c4040f2f3a57c4df4d388a27ba9da2938aa536a72f9bd983b5a06779585b59dbc8a3686c76659ccd23389f6721b7b7a8db10b53673230dfc99d52cf238bcfc46d622b3055397dee032509))))
(br 159
(br 115
(pk 9 29 0x88f3a6691e4e841d3b0663156ee93d6b8d42ea7359c87549692b491566d9966f196091c2eb41ca3db844d7fc2baf33c37e3a494945e9bab62ac6b8d8fe3ec75fe8cac234f1d32fa82e4614946cd3c56fa0c1d66c9b911bfe11d61bc38c6720d1ab0bbacf4b85d4ee9d88746b393ec5582fdd5aec282d6cb5d7ac2c392a6f120ab235a292f9f2712345b627f09d3150e7f6c3b99654ea48ac652add24a3304875ace49e6f13eed9e2b3f895d4389d638326f1ec1b174bb3d7612d7ab84f1b34b62256781861ef50ee332d059ebb12b30186b84de572c95bbc7d8a9bc56760d9a41ad791cef230205692b966678ea7f4d06d5756c6655dd987245568d204cf732ef6e5db1b1d16f59d4759236112d3a8b8d66a112e5bb06b1d2bc748797c72cd1539a32ec8fa4661b128e8d45b80ba415eb5cfb6b1164be4cf732311ad739123f8c189733b0ad8f2eb34ad73aae70e0d9cc76fd9c55cc3b34e2c745bd73a8d4bd749fc662e3b2ba78fe6903f7)
(br 103
(br 125
(pk 9 29 0xbc05967d847575c444624f7c1b7a7b8a9128e3c4615f4ae75e11a3c466f9e6f0bf0c12f795e30a34dae4e91be79e806d3823dcccf74e74bbc69f53dcffd306e333cff12a0c9e678e96ba30f4833f3fd1f7287ecf898254915834694d8a84a7ddd5aee18358336c5e3ee939e235726cea27ef23cca171d4131b3cddd4096f1f600ad73da279e6f4dba8ea741d6fee91e8e1d4653bc8016901e7a26132623451a7d3720133d7a5e3373d6bbba171a4488f7dbddf6f488e8adb0ac5e589bcea3effd4e47331fbf67301a6f0854e97d8bd364675631d6937a996cae444db1d79a2bb79e96b9540572bb6654bb1c2e9f70d5245111e8069c066132a7c067506d3d01b0a6e9f3ddeb47bb5eb93dcea06a7179973c752d551d7fc57021fb78ea9e678dfa63afbae54e154f09e93b)
(pk 8 27 0x5349dba92dc727127ac915683049d1063d13c1a9373ae6e49fc95323ed8b0e7be78d33689951130812e186af42b3a3d24d9e8f43cb31649910db0d70d647a238e0567c8f87a0d1582124c4b12395884197aeb0addb47a6c7ade17ceb1d36cf110169364733e3ad6bb3d988e43cd23d1ee962bd7ac88a0bd4e25a39cd0aad3e0d08f0d294f8fc486e5e096d96e2aba4ebde67ad31cbae7444bd5f4507ebd1eab86e3f051cb3c8ef7179c4ec5eba59f8d183a7a6da47dd28b630fd1ede9088e4c479e37cd81b9a1d779a44b3b17dd2cf11259a42bf9654077211ede5aed29b4846d6151f6f58744c159e55d4498517334b47693a7))
(pk 8 35 0x45168ce95eacbbad88fd7211f9c22b33b34b4760a9b2b8831eb87bb1c231f151064b7c95ddd219d5385ce59e235b9362306e9f63a43cae2b4dcf88cd4e53f95dd76c679e49c7883358354e3674ddb0617ba9bc060727ac18352ee1a262b1b0b97c39753a5b61cb31780d753706c493e2262bc1951f631b90d2e9370c4197c36cf74a326e423aa9dbc9bbb3259d3c46f90b7121a935ae8f5ca6c4195cdecf6901517391b019de909a4df8701)))
(br 95
(pk 0 0 0x0)
(br 163
(br 115
(pk 8 32 0x917a7332b32b8ab3eb54cf03395caf96c180854acdb635af58e64a071fb5c834fa9080838a8d6729f6dd130e474488364e98fb325a469128bc10e60eb9153bcba5e8359235e36582a4345bfda67db3cb4e4d43c90ce44a031b3c57c01d6e9b7871f939bfcf158e100761eabcad8373ebf5ae9080fbae69d3a79a60bb7a3a367794e4a5eb0b6ec77626d874f018324360cfe7fdd9a40e3a778480894eccf020c5d9afb516cccb5ca5b9bd83065211df93f99f4e5c9d6762f0d8b59f3653f88361a1da7886f13e9b6e3e0c86d9a4926f1ae0d635aec7458e8ed6d44d870ba6c1ccf27818b704e380ce653e7815f83b4d84377b3d6598aad1de4a121b358d56b80d7e3f86c76bf5ae9b018d45ad3bd06d3db7bbf7)
(br 109
(pk 6 22 0x53a6c3b4f03c178989ee21b3394e752c4ac61a53e0def3302fe2db0fe1ad20bcf8fc245ebf)
(br 107
(pk 6 19 0x69590ec09cc37cd2f6ec695d9d0dc1e4f8b7bbe90dcdf84bb7b868e4bb1c8ec5c6a4f1fc299c666964b0829f6f72c46d87)
(br 121
(pk 6 19 0xa51b83415e4e515b1064326cefc9f6295097a791b9f2195ae9b03d9e7bd39a4ef06d9ca8f73b7f06e266b)
(pk 9 25 0xbf1b8085d26f73bc14d21b81b0ef94d871b94d9bd76c6d35f8686e378daece666f7272bfcef05349503753b4864a763f486e47d39d8d37ecd1b43f1b97a743773123ed229ddfe21cda596398fdf6b954ab92593e1fcd9e3725cdca25ff8192f01809d91f7e3339ac42bd20799406523ebf7d97e6d5c80fe90ed2c56ce75d0cdeec4d06963703cae5e87654061fbbcca67130aeb41ee97fac8d2195ca332b258a9d26e349fbed168a92ce604d3151ff1f2e60dd8ce2625635b87fb49536fee89b082b658e6514a95a671252dc340dc56767b4659a56d3f168ee4210d6e3999ef9a1db283f5a6582478dfa4cd1fbbcf7b943bdd24b4874654a73337be9dd8f75c9f666a53dcab4890c7977837d23d744a1de103c3f9b749da65a70a75a3ec099dd8d3ee0792cbac6255b924e78307875ae3f933bdd24bf75f8e39e2533156175ca15fc0d1f26f678adb4d37937ece167095cec2a15165a4af159fe7c3def49f06b5806bfb06352d4f99cac9827ced5c37666f7bdf854cf8306a4d214d8d87fa7cf13e2e0d3785b7e7f332166f2bf1f0364253e7818553b06bd6f76a9acb71ab24e6661bbb4f)))))
(pk 9 28 0x789e4353e1596baa40f5c9de5b9686e7a55bc8e1e8353ea5c19fe172caf21a471eb7a5a1b9da4cae9f69210cdbf81a2e434ece43f86818078d2192ebf9de03158ed539e2957cb734808ac8ee180c882b5286748f407f26726c7912bdc734f5f1170d3e0e11c1c6c5af12e8f437761e2b11d14bd6f561557b9c50e0d2f46954f74ae7fd30adde5b43eddadf73060223257019d82bd37ba42695c8081ef12e8341c02483929cd9be5af5c9fdb1788080771a496e6937be719789cc0477bfaec075df71c46d4756e7fc64e6fb748e24739acf0f00954fe73291d8360612ff977ea8678999fba4a422183a6dd27881ca4c90383c1dbec559efe9e2d1884b59e334f83ae6a56d15b358e62a7da787f795b40f39bc52135bbc39a7b4cec74f7022a7fc76ee91648f401de595bd2d11170d63b6f4eb4ba133b5947593c31e24217fa92a642976481d8cb7993b15f13cfe3f81ba4ad065ce0d2e8b5fee1bd6fa7bbfcebd50c2d1d66f144dadb09eb4ce5dc07015fd7693f15282bd49118f)))))
(br 163
(pk 0 0 0x0)
(br 146
(br 151
(br 155
(br 111
(pk 8 23 0x235a6563a5d845b293ac55bda2cc9ff0b491f0a8bf5c8e43150daf6d6359799c5ab91521ebf219185e197ad98c395c9967d5be5b45b3f24d7c7fef8347dc23db6a43deb10f611f835e6e4c0f37edd33b25fedaa8b55544b834299832c903d72f933a8bd7ef0213de0d2b02fa986f607a71c4ecc2673286b834192f2ae4476725f0ef99a8984ac5e3ed18ebc737e2c653b0ed7c4727ee30f2e5f7fa890b0646baf6bf6499b1c7eed9ebd901e3ca1edd745875b59cdfe2daca1310e35b3275cba5f064cebf2f1634ef5a1)
(br 99
(pk 9 29 0x2e41daa7d1faa48c5592395fa8f9b17f832a3ed5015939b248cacb118eb215f2c9a7d06547c7ec9df30e05395c8a81d7ebd9720407ef9b135c0da23f053ce9afb01301ad78ef583239f38f658b24da06f7431f052c46ca24d23b9c296b433fc7e2a1585218553584ec39d34a64c4d677a942508501951f5adb9348fb11fbd5dd499dae7615f0b44dedf397c5f2f2dc0b361b7d40b457b1ae7aea8099d9814268539ef810a6ce21cac4fa3ac96475a2695bd4ffc211d3f95aa2dae4cc7e2938a6ce6867d272810bfdeb6c5ac258acd77a96833ec29ed7cc98b1499be87a6dea04344421159d62ac92b53667335ca42042296d47b7a815ecb683d38eb35b277d458e5d334736d6e9f5d5b230139b088e44465e06959c5ea3b12cd8af83266b9616f476329788a9c1c6b038ed53869b606b8bd4bec22f230a38b7e2c22a7156c79301435268b3391ca4a3ec2eea4cdb117a90c31f071bf7)
(pk 9 33 0xf7a9d2ec7649fe650d2c4ac070237b4effdf7ad4af53acce53a5d85b114aa4ef5c8aacec77a9cdeb38fb89ad6eb6738aa4e69b155cbd58e7b4eff716c458455e7149f658bfe26038b64b61c86c73aca7038b6b74f69de737fa6d87473f01c94a1bf134ffa76673968fec8537b3de293ac7b5bca842f563b0b0eb2073d49acc6c077ba9405922a42cce7590d64ed167fc98d6c9156a96987035d6f538968516f579beef1d655e64a5cb5dd615f178efe71ecdf06a9edd3ec6499dcfbe779f8ed5232455bda1bf056b6c9beb2cc33c260d291ae2c2f8adfa9deb9cd164a295be24c98f71ea9c1a35c5b5b497a55961399de2a14ce9347940847b7a8940ae49335e24decbf078deec572d191d74e91f76d16733583d10342d61050d28e394ae40a36597d1442fac76112f1622f64d0837ee0ad72b102068bc947e1edce128116db16636944e766a1673fef61282af86d93072663f369f6d536d7ea481ea2b2e719c2ef85e7d867b13ac4a06b0f1d9cd64da028b76c443b7ee439b6079ac36f0da32b2668b11f5c4be71426df50da883a3)))
(br 161
(br 99
(pk 8 30 0x4840f134dbf1f257b8f958980e44d36abc21c4c0f3687b86aeaf58e01d3488dc10ce7fcb721e5e8ff1ea2c181c73b9a9226ff089d9622de11fe9a2b3399809cc3bf51eba3ced697a3f0adce5e809cf09bd2dc0496a2e712e26792a6c4fe0781c4bb951a930883588579219174a2f901069072671f7f81db708f89a1f263f29d2d8906d55cb250683039fc3249c10332148f8e60fdf30603c85ac5b038dd52397ad261a7d3dabdbfc0f3f9de662b012f40baa71398fa440ab44d3b7a8fd05d63f857fc56071ac858296ef8ff7f909e4f70649abd8089bfeeb612c4df74c987fde8088b1cb4fa79398340f723f83c6c258ecb90a2b492260f3f8eb290a79cccc24d3ec147edfff035ebb58a4bf82bc85855e523901038bad6791b9b)
(pk 9 28 0x1978fa3f95c3c56269089b898da90bb6a3f72b6eb794f2a15578435d737bc7db7278dc1be97f3f29c7c52c718fade551f50aabdb75d1063686ecd97575d1e5268ac3746d3f2883632c189f7280c99acf426c35b150a42aaf1b8e626b10d7d21884abcb4360c9340ed51cbd78980aabe47c073f8ff3656c7921e391581deb90e74dae15c9177860195b535ea7f92bf923f6f2a6d1e53fc1c76795579ac43975922b60f08f16f8fbfd6f2a840f1d89526ba1cc966fe189b9c0f3889547cf42269adf6dc729747b9d749b1b4846e31f5bcab940f70dfc2abc871312ae8dc769337c6c8732456c09e4557994d6e751f5ca1b615bcaba0e0f534afe401efe3d5ec17fc72588ac040e15b58ba3fc9b154279011c8ad9ae6c39c90f40e2ab1c90e01efeeb5c9133b22268341cdfccdf4b7106d5039e4eb0789a7e337ae63e03c4a2b6d1d614c19b90879c7fe96488607dc80e8f3999b9c36393cb25b1e3e12bfc87175ac9b47a5db793134aea42adf169345d2b05727be5a0eda2498425e729028ec0ebd968969233135be25ef2828ee6c0f0ac15d65ed92025b77db7339ac859bd2a079be9a051492819370ff36df14c986d1))
(pk 9 25 0xbc7ccaf155a429b5cae3ec52ecb8f426ae8fc149d771f6f451f6213d01184b1464af3d2eb26886fdb3397a6d8ba46d79fc6e4d459d60bbe03c36080fe91752ec50c82214a3095450f11f6c46ff04975eba41917969579ca20caf81a29508834853cdf0aadeb464d17954b4197b8af88f91efe2df66039e25d2900fe1ac4b5ce3d1c329351e7dd1914264727ba4878d81a3d4bd7f2d3f86a0bf69086fc5f2fb1f894b12dc2a0572825edb08ffa42f417a44a658fd847a73115caf92dcac3094a31f8496ddf3440d4123023ce56371552948d70533a68447e512a5eb59ce2f5765c5e8287ae954b24ce95e7927a5cbdd1358094cd81a2d6130e327d7395445b75e947147e2f2686f7c06714250d36c2f82154d557af80a1a237f0d2b3bcd65bb244a67398fe047e08736dc7fb636790331606cd8c2365e2fe28569e26c6c88572ef90ac545e676488d1f793)))
(br 181
(pk 9 36 0x5ed182834462f636dcbd0652e0d4877cdf6d86ca352ff00bd66c6ecbd0f64d212d548dec9937760d5af9e5d9d99f2efe233fbddaf6545bf623779b61b2b969e93ae06821010f0cbd33832a94bf1f1528d2136c3bbb0d829b8a3be37b9e665ebd63f639394b176d52237637c19470e10e3fbd73d3901ad8969e8eccea90dd70d6b810a425eb06c38e592370652ea3f270c1c71f1e83d7f3eddb46972c6ed876499d4536251f82bfc7207067a4e1814556dd6371b7ec1be9008947e37158882976ebb6837a6393bad7ff9e99c19038871d8d7bd4f27abacaa363794bd76dbea222aaf0643d95e0737c8702bce4528e5ddee9c3d37e4dfb0db62cf31c954e3b0514bfc70d1a57b8f838dd52c3988dba328bf82bd83106eeb246ac381cdb67af8a9909de546b5d923fdc837c7db10211eb4e294d2f54423a32237d520da68edfd55e5f71f25e0c9097d470e114841ced86452a6cb81490e7baddfe5e935874bf6c975a23674846a1b03868378c095ffb77b2f60776ddd1eb24db5386d8c6e620c65cbc23f72b82bd68353b24622f60c1961cc38dc983b1681068a97e51b5eca9736f8fcd8a31686f188d9bfdd89c55fa7cbaf1)
(br 155
(br 121
(br 111
(pk 8 22 0x55038c6b38a03979f4a5e7275c62cc29a77dac18cc320386936b9035ce8dccc95fbd4a8c67b51dec30f6a92d84628d87ff14fee1773835854a2b63064577dea557d6f8bc6ae3576bc464eb2a5cd366fa5b0819bd836becc28cacee85f4cc38addd23218cd2d379e2e7c52e570f44b7c5e6fcd91fb8fad534d2ffc730b838d8465ec48bdcc5b3e8adfe7637c43f9c438d6674e074711d685364f7d943d7e6dbfcaa1b77421d2d7297f58ab8e774972d038fb7ca61e8586d1b60deac396db21edf887f3e11fe4727d969cb6289573bba21e364fefe3144556b23421757b078a58f0cf59545c1b2a9d91e52eb8aec7d7ec3a8a5c7a2d9ee7dafdfe3d16db615bda1b54e512b61d6889ef83869448d3614b59ee1903999785)
(br 95
(pk 8 25 0x513e896f7cf2be9bd6c6470d8daf77a9dd120ac962bb6629d0bb301dcc6667ff8c4aef727293592a909052ac0efd74a735f82b15e204c5ee72a15e3815fe04c2ee7fb5be28a5a579c47b2d308972bfdcdf576abd5ef16c0adf15c62b91c5ccf7d0bd8cc647665b8b6173e95cc95ecad28ccfac7a619a59f40e710bff8a215fe766dc0aa54be714ba60a576f9d62acad54d537f1824a92c64d173850da5e5ed95a6ce30f048ac29c90da50e70e922db9387aa14a3eb73b4c7d969514429eca2e66718868cfe76a8b4ce2db4c55eaff5519cd5e2acf687d8569bd4974ab91dbd6df2b8c5ef6d)
(br 107
(pk 8 19 0x33cbc0e134ec1de7b980ecca71b48d486de90a83b3681ea7d72c4358b854da51c90a3bab1df1fe1dd28c6a40f6f8f70e0681a2d9d96e35ef95c259db6c47779f4c652bc762911635a02869e8db1ef38db1b6b5950ca23bb23b117ae06b2a1e35dc81bbe25bbd16d3147185dbe6506a386595eb45295570fbdf7aa2dfea714889cd720e36deb978b2a215fe4b77516a702e49ee2870cdb52e93a706bd8c9436129275c447a2be28bc6c43c96a967)
(pk 9 30 0x66f73df7da6a526992562a37dadd6f5259eee662868d667437ac2b670ca4e63d83243c8f098680f4e2242d842dd910fc661f9c97317625e26835eb1794a8ac47df03ad70a4bce67766c9b67152d7873bd3942191c75f683223dd6333b9c5f1e5152470d21ec242d658dce332f29c5ee7220c90616f0d525d7748684f2454cfb62ee85d650997487ea31ec56d6117b0eb20d3ecb53e7a3314ecee185ce90cc775df6acb9ca5b68872e33868bd6214a9cf1520d0b7e1562b2455227aa192c6de7caec506b259cfaf7af633dfb3d7276338bf0a64ae77d624d1539b3c228b7741ab231a919cae765c8c41c0aa9543834f69cecd9e54bba0e10f7cae173e560d4ecf03ad029d9061b4bc2ba7e23ba8666e74f8150f44c2a0d1342d48bca73d3ba9ca2b625989abbe259dff9be107fe0d75ac6f536dc369ba5fb1dac4e61e3476e971b5923aa567a9dbece0f))))
(br 169
(br 111
(pk 9 23 0xe7458a1d781cfc36f79ce5250ab8eaf731aef593eceee9ab9ef78ec8f8c467392ddd23a2ccebe9bed7e9620cceba92d57ec55994367d91a89ac9fdf2a0d8ed1643d72ff2ff1ac413efb39a2fc42675dbe3f22c6c35f5ef595843d296e95c27f88cd6bf45bba56335763338fc55beb42325e88ed64ac4392e0e285fefb5a03a1e4fa5dac46a1c6106a103c2129598cd13bf0a33d69184394add2bb199c67a2123b5ee4c0ef0e46d60754a8f8079f9b27eebade51ac7a8b638361086e969bf1325d9c466bee84a4c57dca901c97e1b1d3e0af4dbd661e8bba3d6b0ae4c2449ad462d6712f3e03d0dec9f43c9f570457c9bbb2bc52042c1b869721c3f60c2bf17f80ee64d949b707849728cc1fac12ae2a677b45281c8ec607b5b7c8d8e0c99d47d9fae7b9be6b5945b0a4d6e96d1bb)
(br 95
(pk 8 28 0x3aab68425ae5086e6c0e9f6dcaddd637388946f63d3ba419b64fb9d55ac0ab5c06fc0beb66e933d421be186d8aad7f75c456bd497e512dc057b15fa5e33e37467bef5cbf10f0af16f81debb381ba0ddcfa3ea481e8f29adeb78bd754dc848d6a95174b86b1386427d220c8b70fba5702178af679dd5f1e8899f8c86c05a3f422ab2c4da0da0ef5c458c9b63d0dd70f62749166d4d945d3cef793)
(pk 9 31 0xe512e6fe5cfb2586eb3c0b4a43dfe3686d6b3d735f89470ebb2840f423145a26b5c0f5d8aaefc281cacbb3a92883ce6c1a2636aecd7b10ae1ca23103a5bfc31127740eff459d66b43c079f49910532e9f679b78a14aedfe4b0c715e3d20eca3f42629890f7ae0d36c1e6c3198b9d72f7a85e2140fbe3146d6c5e2df0718c853bd8af5bc55244155aed1e53be8cf98a7693f72a4665b8356b8620298935439e0edf5da4e89441e04b45925ff5276426c93e2f59db08416b5d17f86eaed263b2e73c090778a4c769f22bf0200e9b67a5c834fafc8bba03d48d8b4df510a297fa94cc239e257b9be0476079ce25d2c5588cac70d8f43307284ec8887ac58456f60e677d114b52d65b4973b2fe5b252ac4cca56bcf5246791bf0abb0ec1eb91b46bdf077e326ff1372e43dc35fbba842079f66db6ef5db17b9358701e6d07162365626e7c52bf1ea85130531695be6fc997fe266ce19838fc26ad6bc0576a51ee28a8277d7b5fbc5264fa5dce07bc57ece0ab7d6bbabe5f8b714ec12366fac4ed57)))
(br 187
(br 107
(pk 5 15 0x2bba77efb1bd7c516d3a4d16172318d18217c80859c665223d3)
(br 97
(pk 8 29 0x2790c32cf5285c7eb939af65b8b623256f8ed10a554295ce9853f22942b3a2c589eadf05177f88ec82e1961db145d082d4f7db62ee90c05d2cf5ca3f60cce25368a23ed421402ce7ca841311f6f9c767c43c8c67df017f81494b7180bcaf219b6c19dadb9db0bcff39ce09ac9c7f0872bd4e235ce63acc5a626d49ad57edd2711fb3d65e22325570140accab44aedf3b4ceef0a46f8ad8e7db16496bceaf296abdeb24ce4431b3fca945257335945dd9923e8ac4af917219ffcecf78b4c55117db084555e7455188dd0569f160a8e62e9e02cf1d12ab8fb1b462c2552be0c5733bb1b)
(pk 9 25 0xd6456d00da70a79c551b0ab6b4c7e9e49fc89f8a35f4926ef06ceaec6573ac9cdef0d973bd4f95c747302668c3116e31a7ad1b1691328fbc223e92eedd33199186fe45b09a84ed0cff2eeb147ca9e7493d0d75d76c9499df4eb227b198d5f9cf1235096e5259c621bbe13f7dfe02670787b53c15573f2dc67b942b730106d988c944fff11fa466ef3b41ba7bd82a8b6575b572d569ac8fcad3cef06b15d202670d69e0a9339d9d183674f1078cf8f3cde8142b7cbcbce672ba2d6bd58cdf4d10b2511894058e4c03486b77fc4de99279fa40acc125de1ecd8a6b1910d53bccacea53ed87359c463be6fe4ae5643dbd6c6cf142b15415ea02cf21607ad0c598940a44c59306eb38153ce9bb37e869c6346c38b975ccc7ef10699d4a46b709ab43a4ba6035d9d6d3b9dee02b258b185da6c561c4a93f9004cecde2698ba9c1a4fbdd1)))
(br 205
(pk 8 27 0xc569b625d4f8de5468360ea5db106aaf02e76d1c47a6b699555ea1a93386862bd876760c6d8d2114b4d722d8f6575f8c47661e5174f995a32c3b15678654e7b9c20ddd70ccf2e023ade8462ee708daf6eb2971d19e3aceb94bdb47dd315cfa7b32a47c9d7175cceb9213f7466b67afd2fc334cca87a84466703cbaecc7565729773cf98b87315ebe2af3a4db97e57bb662bc0f50a7ddd70c32164360b9e15e199181f214bb4c14fa4d99caad3c775d7225f3d11f33c340afe71065fb4d8c146662f713f75e42f100afb04d2ee77f99a263f259cd8da32d603c671324978e1c5c9081ac54d8323de1c6beea7fd74f)
(pk 8 24 0x61668d7c59463b2689fa6f918df82f8a0b8917c7e31570a25b5fc198ad3f785b2e714668dbe3e98a85ee57c62260d7b1b1b77d1d5ec5b6111a7210856bcfb84fb2ab540b8cc50290a1303c7b5ee13a6611991398d9fe7303d453c368aa368ca71f786f64bdf9085841431a3f64bdacfae1f4bae05193c7107af6118127ae7e4622e06fdd9ca418edd21194525536b8484f5edb8aa3bd33bbea6118b8805cc5fc7467bb4f1804323dd7ce7be3ba967d99a130640f7ae3b51188cf1a7896a91b7dff77a8074e9cf791008042488c9e963b1afee737fb4c46fbc509f3e50db152d87213f905c325e51f74932fdca39e222dbde7b58d7eff3bd3412a22f29de89ac7c366bcf39998547)))))
(br 97
(pk 0 0 0x0)
(br 159
(br 103
(br 165
(br 109
(pk 5 14 0x4d60c7405bec7a71c3cf9736c2e1d20d7b17834a74f)
(br 107
(pk 6 21 0x484e62f07b4f21596f476899f64b49a139f2a60cdc376d9526df6c170d1f77295e1b7e42fdf23063f9e43cdef6f0e39)
(pk 9 34 0x5582998dab95d8dcff02b3e5e6e171b7a457334da361c5c423b70d66eccc44666d1d4d87518164c9b70c765d727bc0a543956e97aa38a5a64de10fe092c2affd2ec71d8154a9715272c98559b92e6d26d11fa73df0f9e31f1951f32955b73a8b2c49ef9749373e7a04236bb6970f48764917857860bdc36497af3d68325bab63696290810dd84d306157769bf799911f70d64b6bf2828ef3d6f2bb62ef3cabc4fd3a6d163b053be422f10e8785ce1a3bae153dd4e2adebcf234d9cdfeb93341a91877cae7a4cf7c29e7cf4458770d523795e0eb1cab769b15c6d6bcaadb962e97adf295edf157babe9cdec9918dc45873de5e757eab18446ccb4f51621d76f76354acb1d870b8894bb60aabaf3f4e3a84c5e53f57a4d2bc6e21c76a976c2fdd29d085d5b60d213991813155c93e23ef5961ddb0baa7871314eff2a7333231161ce4669721e5576c2edb1c3790d03d5dda0c5e374af756cda4b6f86f6f29b63915785c8cb14f9d2084cfa905e43ba55222fca1e86a4c398dc2add233a48da6bbd414a73a6de7835bf830eaff715e7be4cc1405be462f41069f9476b28b63a5d266dbb617bae74e1d36fb)))
(pk 9 25 0x91e4b2258e3d678bd5f21682c65366f42e44826da1e8c3d9316d3a5c825c99ef85c7211d6d3a5ce852bd9b63a0e1d3b36d7c878899526370dce81c372917cad0497a208af8245d8c6675192e336dd28cd5cc925f5e9bd1d2d36e6c4f9d1547b2d15b558aa621c2ff3ecf4bd15597e9c12c72a86d3a7226db6769a0264d632f985b72f58c5c379711c9a9f86328dc469363e13bc761258dbe221559b4c720cc3365a26cb81cbc971b65f1760c9e2f9b86f9e0bd149a6c4bd13a1e45f8636dc339178523db3d26909b67a1a228c872f6bc2ea7412a5bfef1ecd7d24b29d71e4acf7a9ce92a51b2cf8c7c132bc2fee93e2933ef3c316c4c461a27d195277896d88d4ef58fd4a068f2f9b24753fb879a777a928233d18ad99e8f7467785daf4157199494663ab8577c5f8c679e9b67416df62f3bbb))
(br 125
(pk 5 13 0x1195106c1b62f9398fcc64db6e5e3bbe25499993e0224932b)
(br 91
(br 185
(pk 7 18 0x3d778afa7269eb3c2af9fee88a7d926b2ab1ac5c2ab7910f1927c0857261b985af2d3c85230d12a5c06cbb1ccc4d5b1178af6c54edebd73d743d8c83893a74f968ec5578337abe3c8f5b1219794be35d4e971da4cceeedec0731)
(pk 9 27 0x4d92bc8cf4bd119788fbca6f85785e179c864a0ca74da4f19134eced8e52bcaaf170d208358ed50170f1dbde670937b2921c85c358311deca0cef292df6700ddfa4a94ce2da2cae77a69bf8c8ec13ef3d89a0c88d4e5b43293595ecbe4986a5cc20692124970927e4c44bd94a7f799905946e5baf6673ed9e9346b9035cc1706bd4a88c1afca00d1739e1906250e5688c0b04d4375ecbc04ae520689a8d26377bc191d8493c8bc2fdf2b0a48b84ae482d61258cbba4fcd8bf08521a099702d3861e242bc1c93119eb97a10b7a231c8b9741a5ced8df7f0820cddbd0d017b5d49556d92487b1932bd795e5890f28bd9edea4f86ee80d1703bc96444f4465ec1aeea09a9558c3865db775c3148f414d6976781920c04ae795ecdf93129553edd8c0c8a489538380e12948bcbe1babae31ded49122de95520d049ebb69364a3119b829d216978f78f7c528bb7a972f726292f73e1143c5ae072c5268c1a247aedbba03bc80fc353edc1b86407091077b0af31))
(pk 9 30 0xab3c0e9c95d55e5e8325cef80a8f99c9a9b9f6499a3188830968ec6792193c09a2cca729f639b61c8da33dcdd6422059e34e6c746e563ee4c6f8ae6e9c3a02666dab8c49f1b979e8179f36dbe2f067729063af7934db0d773d21d0ba3aa4a9bae39460e0e9eb9c9e86b060e4f41b17c388e13c6d44ce60d7ca9f7c6752c91b1559b661ef603af7d20f36b83a31b9d34a0382106e5f23e0899f4e36ede0c46deba573211210cf741b3d15324fb31b33bc528e33a54623736a96eb901db6df9534b72a0bb09eda6648643db419bff2269b8556f5db6fcf8d49f4d6518519103b0e36c0af3761c7ae9230390f1b27e9c61ed86cbd0579db1711539db0c81e47c17748683ba51b9e46d60cb12d399f6c2076fba7ba7237c1d4e6f4352136c546e04731ad2ecf0774a4260f7a91f7747aed93d4e2a37311206dc5ce6d8b868f095cbd61ddd17a5ccaa7071b62f12c9678eb4bb1c85acb8fb7ad7994b5db065263764b3c3407c19d25412623a3d5f))))
(pk 7 20 0x1e9d6ff1bad4d7f52af62b62da7a563fae8afce386a22abdb9cce07db4769fb93fc9f4d52ae455446ec935a4cfca5d7927c44c0e3b642a50c8ad8ddff7c7f3c89135844d611d83c254243cbabd9124c0f5ecaac068493ccce6b907a918c851d968aad2e573a31))))))
(br 155
(br 126
(br 90
(pk 6 20 0xc5218dbd70e52d45836c58a25f26b69e17868669f87289be72d2931282587485b139b24db0a056f1e2140d4f7cbd62554a4d9f36778964d3b)
(br 121
(pk 7 25 0x1c4bd761c867ea911d96d8b543f6c58764f888fb50f58978a8a3beca72d36d2bdadac9f54a3d2f80e379e3860f23e23083075288eb71ea68cdcf63097722cb6da03b28a2c3a3a94ec0700e8e8da4633b73318191dd238d1d833e8f4d2b3be3341cd36b88e63df61668ed620d75a1a00e36a7663d5297c07a263b34be1bdf0f75b19be8e21a3b4f)
(pk 9 24 0xd0e2d234736ce611710353c0988e652ebd4cc2ec5179eac84af5afb7141a737ae31a1df6c63a5d7a90b5932c28defa6323c5826f87caf7aef10adcd0e2191139a2c24cd4fbd0bcc6c55a1c4be2dbd3869ed792cdb832c77aa3b098c4f5a239a334452176c9f8dbc612f65168b98c243f461796dc85e4a7d92cec47a7048bc5a124b0ab26c42ec6d78e9748665a84eb21edebd6f936c954e1a068cc459a52c22553e78db1b614ccdefa0e239483b7dad8f4c6e276b1cdfe1bd584fa6c69c4f38b29c353b798a2e2d74fe32f08e35f1deabe1977c71690d08f8d65ad9f42e38d3b865f639eade2f185efb5b54ae5aa7d30f216cf7ed448c35686962a7b18bcb73edf68947d77b98b93191b48382fc687b54fb33dccbed6c35c349e76ee6313d844a6146df6b6228b3ecf12f074d8c7367aa522d2c47c71b)))
(pk 9 33 0x1642bd95acd06ba43f2bbe9d2392a3cba9f12c58ae191b25fe930950f7c848247ebfa500e6d7b2fc7eff2bbb97f873c5967d3b05a31568fd5d8f8ec9e8c55716beadc7d76c5b628e5640312956f96e5fa6b283bbf0932d7b6f96eff63b7861cecded55a43d4a2a91629eabe7a80c878b7fb10f0d3ec2de132af67736dbe3d593ea78bf4991bfccd7b6f953ec394d2fd94e67d691fe2536d64a88b7c879dd663d1b13c6d8194fb1cdb2f1cd916d9a1b23834de4d3e888ec1c11efde29363bfc574f6faf85f57390ec6c693d0e71ac8e60faf001a789f6f23bf178fa1a0673d690f1ed4a760bb8ac80e559b63e9ebc424713b4559f4ef1561de26f27dedbe142f028191b1c4abd834a37e667d1bd6ef91eb7c0e962782f63facb42ff5156bd9a47ad671839359b5e26af92ca42d2891cb4de3f35e1a5d25071e8a86c9ad516f49a41ba505a7))
(br 97
(pk 0 0 0x0)
(br 121
(pk 5 22 0x1d9d2db31f9f94419de368a8dc24858ed1fee1df39ef36db81e5d0d81c9657)
(br 159
(br 126
(pk 8 26 0x5e1d3d70c5e829f63d459cd72a4a6c479223126f1d1bcad116a8fc88c6c469611d1259f612ccc6178960cc79eee8da908cadb0a4e84a461a516f5ac6f86ed467b2e38de0947d21a73f8611b58872f5dd1da2d3e2e3868dbe9ea707289985d7c289bc499a2d8f7df2a9156cf70c5536690ba4f0e1f91704fb156a5119230fb3f6f8b6da9954a4632c8f1a2dc5eb28824fc94cf4111a9c9e83c331fc75c556d0e651962c0b62fc3638ead745a8f96eeb2093d1675b376a292ca1e56b1994ab60d23edfbb66412a8fc63df278a59ecd32f0b6d49abd3d6759b66f5d97d832dddd32a9f868b3e56122e099f47d9acc3f67a6976fb0b71e3adaef118e1ee2cc124aa53bdcddc43150ed22a73a21b37)
(pk 9 32 0x5a3a6fa25ee3e0b8fb0b336a587485720d63857f91e823312e1a7c2e0e0501ea820e17a9541a7936c290e9f28f0c24be4d9eb54375edbd3c9bf932576c2ee6499e03179bd2f4414be3532a4d1ebb1dbbc770181c77f0d76a71bab89b4f27c241cae65be45aeea48ddf609335b4a31ef92f9de376a95d340e3071828dd9d286a5a378b126c967a6c756a95657a01e081d71a2031aeb516737a95c9a3f5db1dfec3be52c3878c0ec27d9eb3f7a994f5bd9442b328d4b5eb697a371d81a968c3b146ca6cef8cbdaf99e8c8f1be385e373b8c3b27185f8663073f7faec033b81dfe5ad50d176ff3ba7250a24a9b37b06353b82fc36d71aed8e0d3871e937fbd65f279f641a71b99eca4b26adc23638de7e4f1d7edb154ae689943613c06afd29b7f806cd4e0a513b092a0ad9ba9c574f05eb4b554a778f5361753b24e674faa0ab82834665a74ca474482ee07df))
(pk 8 29 0x1d9afc65c3dea3d14a198e3b7ade2d7bbdbe4f269a58ce78f21a3b6f469bb6397c5f9f2e886cf3d10f3c9117ddfeea51fe77aa0e2864f43cf3ce1de3b4357052b47b041c50d1c21fb9dbd40f21629590ed5c9a3d114161e1885f4bbb6e1b25a3c1423a088e4a0ea52ec821a767ba0b49ee1911c075a5240e7651506f57ad4a823dc9ca734769771042841a5f488e1dfbaf8c90966b6e73f7df052c421da3f39af00e8ef58fd27eee90ee881e294173b6e1b6fada4b20859b09e8e5061b1d935055c4147a7dea472b9a576c7bd9bb786faba7bdca855668a5bc0b04e2f5238deae3685d9e7703))))))))))))),
(br 159
(br 146
(br 171
(br 145
(pk 8 30 0x19edf55a08b67970d847b06575d7b6789f22ce715e4428426546ee8fecf42132bba14222d2f13949e908e7c3e17839747a8f2f60e2101dfc63e5e4f8de8a0b7a17c791e274849f469b17708f7a7a3ff74c690f35e652f30b5a4ff747ca2d2b662101e7dfb3283ee26331e7ecf73c47ec47a7723c4eee9fc557b73ac382ab9f16ca943dbd2b975dd18d2304112f7936fd211c187e330afd99ccaa2d326a38e20a462233829d6eeb7b45b1679e93e4ff4decdf1fd1c79d2ee1127f6e670f85e220e246dc8eeda30b4887b63af15efe23e3223a1e63decc64ff9e76c6746c6893b62499f8421d0f85b07194878325ae1bba556c3)
(br 135
(pk 8 22 0x3fad1588c98241ddd30c5a75872ebb6de80e2e19f7cee838073a5e027f19cfec19c58865dea712e9e408487a88728ce2beea934a01c8cbb7878f169fd872ebb6ee8e85ddc2d0e5a4b19dc5e4bae80b2f8474f48e7483e6f8533bfccd4404460e232210e34ad91e8e03bb85f876505eee7f072c9b7ac6bba3b9d0bc1d872ebb6470b9d98e7c310ef48fc38729df861bf2f26f50564a7f562d4fb248c6d53)
(br 151
(pk 6 19 0x14919ef96bd5b721e792e81cfec91e82974ab845a9e9943de1819d6daaf57b9be553e3d86ef20738cbbb68f)
(br 140
(pk 7 25 0x29bfb55b879ad8e13cb9885dd67b246e93484394ba0c45b73d1d86549a92232b7b6f935eee97f98c2921eeb06499884f4a71e0b77c323d6dc5fca1922972f37c612f7f76caac2ad525a08da2ada4c5b1ebfc0a537ca2ddf1afa5fb4fb6e4baf6ca510cb24e82f3b6c4cadf0bc3e461777)
(br 115
(pk 7 20 0x3a65dfed6cc385ad1941c973b3fc8c4eeeaa1c6165eee9c505273faaab185a33d3ae1a5cf3fefb455e225d3ac013997454c2cf3c55ed621ec426162d994e85e473b05f9e5d328b63d3ca23e7ec487b1fe1f5b8c9fb32b7ccc2544271ebd6d50ef62fca37e9256e9c61c7785b860fe480e465a7f6dc27179d78e0fdef4741c7662146975578abd23e2db0eee8adb241f2d0917)
(pk 9 25 0x4f9b72b6f414e5d4e61889e88ce3e7a1eedd1ab6499fcd89fd194cbcc33a3ed8843b3e1e96e1f7c460cf0c9f1edec0c8195af26323c8bf0b4c1c8e2d02814ac4487b06f54116ca674634763c55643d05fd3e1ca1788868fb7ac7411ed8cb0eb57b24b4f6e2de185a77083f855d791741ba33a237f0e52d3109e98425836ddfe463ad3071eb1e8e9a4781c3d39b5b16ddd3f290f417a88b6ec2cb59e534f9d06ddf2d31b26eeb0b016322a82cf2f23af6ce0bc46415051ef561c1c5fcd68276948f3db06229a5d239cdaa4b015ecec2683fbe052881d35af157ba9d9e4f896d49e5e0e9f616941ae0cfec4fd1c6ef84a08ab6ad7979e5fe61edc6fa7d640fcbb3c24bf082f2310f3c975b741c261ef81032a61ca2e83613a36b6e84212556076b68271484c32216f5db53a5d1efe17e1c0cf0c21ec39fc1f5d1d1340983e031e026cec18bcf49f2980f1ea71b5db1ea3955f7b65))))))
(br 169
(br 115
(pk 9 32 0x1685c1a3ad8a9536cf7bd2e0f8ed871ae1b1679887def70f0b8321146e906896153995fb37f7de62d86ea6d9ed8fec3bd2bdb19ed5c80bfca256d872309ca827d66394efcbaf08cfeeca714f877c6a23ab30ea7230ec376edab7fbf8d665b1a9b399419ed7ad8dfe722a94f8545be1247e22c69e32dfe12572737cb27b0a8b1c9c5ac2a711eadfb7ac1a3b27959454a61c64f3284fcf6c472a254b99b6fb0e63d530cb849845d4ecc159f8382b62e2a03418ab6c65877ecca231e598fd05fb70f1585d44ea946ba5c4625d2289dd39be0e9a01f6b1701c1895b70c1fdf46c3973fb00fbe1a398dd30ef68df150145985e1132e6f88b0e1ba6b8988dfc0fa79eb3da24e76e5aa4d42163b0e970bb30888c5c72339b27b0e970c87f23e62783ea48a53603d209650fe8c9f762311b2eac731f9d86b0f9fc0e3ba7f7)
(br 107
(pk 9 30 0xc47eb51b1b5e23c20ca47ccc6ec18d4a4d12688ff60f99c763a77ca693aa4ccce0a0fa8b288d8544440b0e0b838c7c6b127c32e3518f8f452f5a4d1e227eca8624b9e968a99774bd7e3e189ae931ac5c54cb9845cfbb208bc9bf2e595c8392e4658e52b580e63fc3c2944623f238aa6855b61f5e610be33d75308dd952331563a203b995ddd14864daa4c0a0a343ba702872b62e7223004f28f09ed4b8d47667039442939636161dfb28838eccec18d71ba6847b7d794e7c1fb0bec058ef61f8171b7c23ef33318380ea5336a92cfb3ca3c6ec71da6855be66bd80a2601c8b5a2c6e013b01cb51de30e997db8ec6ebca03aba3d542ab35a2d8e82794637dac5507016725c02768f3ed3f646dc2b5eca0a565499f27d94a78423d553ed7cb8a585767a117756f9984e9bb038e62ac38fd23ea2d561697064c42331616c2a74bb558706719195767cbbe12415e531377081f182ebb0d5246f9b81f7)
(br 151
(pk 6 21 0x1bf76064795ee7c5376bd8fd3644236f49454c37ce527eabc5646944d453e190c7207c25aa711)
(br 187
(pk 9 32 0xdd840ddadf0e8f837654260eb2efcf976abc7da1db55bcaaad872af69b3307c72a22af21c10ee9373f8accca6c9243c72a2868f466fcb9d29e4fff8e1b2c99be2b3f157d711a7f5e511f2a321b6a4694d3e6a1d28a7c2ee7d35272d443a3cdc1bcfff947de526828c8ddb8c67de10ed79aa5c9e44e3f4e1ef4675e6dbb1c3af5d8c8776e359f6f84ddfa70e913db9127cc41884cafe7527931fde6b91067ca37678df1bf9f48748cd5fb3cf0ed8a9875c3c9ae3e436dc340d4f1f2888776e519746851bfc3cf78bb46bae0514f6fb17742721ef9ef3911e8d36971d02ad59555260abbe149a8d3869e1356a2d88b8f91abbc6cf068d57b6707f3161596378fb54722b6c47ea761d6d399ad8cbf6664f33bfd4455e3f851128a34a2cff30a68d931c7d8dbb3594cccbb44214c214783e4f4da891a39157bcd1ad)
(br 91
(pk 9 33 0x1f6933a5fb373f99e147e7efdcb97ed192ec426febd27413a09c3b9f9ca1ca6728623cfece9c41a976d45c5ed04e88f7cfe1d93278e439594499d2908cdc55b59334bb3c9a1d3149d8e6210ec98a70aa4daa4ce93a49988a455b37cfda69b81a3f02a69993f3daf0d5884171c8ea4f08d531a924d94327ec66939fd19be3b261be56ced5782b67626a99b0e8751b1d2e63c9926766fa4d9d2754e32298752fe62938af756dd5eda8ad557b1cb1b098272221c4d09d0c2e9310c674d638843e68d64dc6a6d40713ac955e6ca3a49a174983eaa08453498ecd9be6514c6e175e0abbed7f981c196785c55266b81afbe66c71da993c6a0c81d26173f1cd2e3532832c76a996b23f03b7cc407230dd95e6df1ab1f0cf82b46063ffb170701149884fed7b3d1a29bdeda8eccef7188491aba52ed781cb45303fec15e79edc1914c29fee5c832921a6dc622e230b93d04b52e20c1a532908ba453f303a7cab627d1c98fdefa37860e984c67c63e619b09f3e3174b3c321cb38fe765a188387f31bd9b1f3237184d2ab64d6783edb9d21c0e3b35d38df5ca9a6cb49aa95ec562a731f9993c1f2352787)
(pk 9 29 0x29af670d8421e764d70fcccac1b1bf8a61f1099b9d1a81051190ea907c3f9f156cf684e9727ffc15ebae66c1a9c0b263a45a56ec31221fc99772e2ad8ece18535e63859f0c5e6c24687d4efe3a4fb7f7fa4cfca82d57ed4c5df988c8a4c02a6e1ec23507c771846fe2a356c54a1de0c2b370654e53336a83f189795b11baa9ed7fb19ac46e0c298dfda6e7846febb1942b4653111a91ea72d4e8323fdef3c43c34e970c47ccc6b99841599ac47b11fd1a0fc4c1aeed728c2e5d9d1a8a9f65e51ae9707f7c5a2ec4d7ba33715398a57b07d8ccd5222939f6701933fcc546abdb7db10bbf7c33a6ef0e2d067486c2fdb18d5d224d8f3d1809aca66533846f6df5383f365d76f8fe9a0fa6ce4464bef9fc0d935385c44722b4f034ff054d336108ce82bcc63e4fe970d2ec391aa707))))))
(br 166
(br 120
(pk 8 23 0x1ecd48ef5cee8f70d17e63d37a468b7bcfb7ae07258692e5233a19e62586a2c52a66d4c48fbb029d8147a1ee3d2647a5aed9e39039dd94791a8890cd56520d5da83056ff3dd39be773fa2c8c0d5322de83283038ec52221dddae831da84ef30387b351f8eca0f4385d2b9f637392352e1cf981c66eebb15a4d162353f514acaff6ab02fa8acc64a4a67f194cddc2bbb23834ee9e9d08c777dada6ebcc522b11b7ffc11f3fdfc7d81bfe0e3f11b301350651f7faec8d63588f979474fb4dd653fc09f7410e722b3b3be1)
(pk 9 32 0x470a017de258330c8c8eb74c3a587ece01d5635a2ee4026ee1f98a401f30730bfd86af32b174e405f39b0872940e467f1c853a478ebf604dc31c8872381d948f66d5af60d77c3b7f0d41c35291c865beffc02cca26fbf8e5eb06b439e84d9ebecff0d52bd6393fbcdc3196f95a1d18960752bcd6af1ed925dd591dbd6d0ffb3fc966b1da4c6e7f1f81c03bec226a8c8dd58a625d4dac6e9b0d586174d7cc769337de6441203fe29e792e0e79a4dfc6b177574e76d1a1e83d46534ba6eb5bc65d251fd91acf038fbf33a113d13a9d375dd14835ad9e52eb94977f7f84ba4125561eaf2843a359e21f981c7609850350a7a053ef7ccc6e1dff279ff9ee19877f0ea34460e234ec09cf5fb7aca2fb748df561eb574e33df7e65606918ad88fccfee18f4f958713ff7271988c5666292e8cf6a97538fdf77bc264928f8929888a7541f81478accdb5748f4cadf33dd82870a075ecc4308f5db668b6a808d763a5c3b1e890ee4876ec626ae9cdbab9f996df09293b6a2977))
(br 151
(pk 6 17 0x25cfb1e9f62b2e292ed19c70bd51e47ebcdf2931e8db25d92ea6460c868c9975243c9170d50e0ce106bb9546af7)
(br 173
(br 115
(pk 8 27 0x5d09e56c43aabc1214b3951b5bfcd4fdb7f6e233dcf6ae5e5fe3f26b623f7ee1f634561d6dd8c53aa0e21cfeb686ac695b791d6dc1cab4350f9794aeaaf7ed65ff68311f56c3513daf0e15b0e52d7bb7d55e8b18b0eff0a626e91fb182bc3749f92437ae3ed60e938ac54fe663f15786eb24bfc9e0ca265bdd09e0e090fc8435119e4adbba0f86a3bfb09e8dfef95c7d87c9155e6a6b2e9f293475c7c5bdd390ac3c956cba1f7ed884124f7f8a8e4ae7f959d9be37cd4ccb5f289e39555ef79aa0e03fec1ba47b736e1bc31749af78e4c42c944cc2774e387871e4520fe4933bb)
(br 107
(pk 8 18 0xa421c391aef81c358cdf9f3bac42c6c7985e4b4c69ae6f951dbde3ac43a3cd48f1ac04dd66ba4d16ff0d49d743a77c351c31c1f0811e5c7c43a7c5565a3b77479621157f210b24a42c388cb5b16def1ec8e3580e9a43699fc3739423838085e5c2d56fe14d49643407ee8dcce3b2d134bae0e5ac66a07744d74648f11c1c0f86bba02352d33a26c311dad1a16a311816adec174b71a292341a792f2bf63ff4c781faaf0ed74187b31f0ef24a7defbb)
(pk 9 26 0x69c8d4277a8c46183862394f0ea35761fdd2dfbb056f46a4d0683f04256ccea481c7467235760d7fa75c731edb846a3c8f1a0386a9d4aaaf5ed26664ffd8f2f2528cfca90a5d272e8fc07a47b2b8b6232e1bde472a4c576ee934237916c8e2aaaf4baed276dc9afe46cf8626fa793526d8b258d31a7f8f7cb3957787074d4547adecc42a378f0aa8fbe1a892038d48c8108e44693c20f66a6dde58526430d0d4e1e0f9240c4e91a2af5ec1a6a042842c92e1e035bffb0e52340e3b8f1558e7ba7b9dd06fed2715333f63b4749a94fd95a9c6fc78c5ebb711c35ccd4a56f2486a04613f15bd9fb4f1cae80e61352903585dd5ed9cafe1aaf78c790fbdf350d708d6374680ec2677bea4df931e54afe1d4719271af15e4f55799a5c548e939fd7435bd8a903864c67c3588cef9fdd215bd89a720dc38f7a30c57424a92391876999f6efd8685549bd88d8ce8305aba20cd5db59389fc73842db0e529fe1d1)))
(br 174
(br 145
(pk 9 31 0x2e8f28f0efba0135548904f49bfc300a1805b161bfccca21d89370f218f9aef87cc6cd854f791e774aa2e183ee930c6e437f1cccc546eff30ca411c6ad024d67a9aae9c83b07c4bfccef61fc3b038d11bb28aebb1aed96b2490f3c986352990d9e3e5e1a30c7c09bd9968b7f91072e0dee020e0e90b9eba2dbb1c98c83bfc5d535ec6e46c19d15596a2af6f5ea0cb5e6ae3eb26394a10b24b5b2b96bba23790d7b690824ecc1e78257471f3c9744cb98c8e87c3a7914dd86a1caf71cf48f2861ebfbc6ac2c87934886bbe5ae3e4303bfd44bae967a5c53c3175db5d99e1ddc2ecdc77315ec5a271ce3c251a5c6fdd8cef6026212987cf5d8e3d8b60f84547eef6e230885183ec3094594cd45a8f5d1ebb5b14a34f28abc207cdea3a201f5a240fefe1c1b1124688fef4ccc35b59edb8d473757b8f96a797ae59ed81333f7823df1cb50e6f91b0e66baea2a629bdeeb11b3d466cc39ccc43c813ac8d1ec421466371aa3d440ebedce83e5736f8e55126b0e6f4edbd74d8dcc3f7a3c283e3a2a72ff3d)
(br 153
(pk 7 33 0x6fb54d64d2d527157c80bfc15bd48552eadba487cf93d85dd4b87b92cf064373918ca3774994c07613b6ee241a9c9dca43bb1a3a7967ba425b74776091ec78227a535d93d9e122967)
(br 181
(pk 7 17 0x150e35bc6ad0938fedd858ba2836dd18ee911f3123428b6a475fcf5dad941a4c3d46b8612ce2e9a9c31884f5524629635871bd1024bb8d149d9be634c4cc041c748f534e6ed44b47ac3b86672e8ebfc729b499fc04cc0f7b)
(pk 9 27 0x234524d14d746b31cc7b66fb1e4da6d6ca3ea23408dcc30c4c702af394298b0e0204c4696ae98e5d673b9eb5b2bb6e0ee44c4d41eddcec521adee5c08ef41f45969edd8975d5d86aee3b3ac8dada1813ea7223f9632233d26a5dadbfd26f51bba4c3299749b6b6469767c0266ff74b0ed7a5c637b0e429a806794234f5fc10f393b9ab24f227bf9487735188dc35df294e4ffdb07f9a90d3ca55dc057b71f3faecef08ee23149858666c19beeeff01355ec1c6fbde232c92e8bac31129a4cdf311766c7bf7c0b3cd43943297d71980dedc7ca2972991a1ae1d833e50d44b8ff6ced8ec132e66e3e4b83974aeeebb0c8617f9ab7d8d756c146e9e5aaf0e7ba7f7482d2a9fde67debb19775eadefbc3caf73e30fbab2deeb66b64643391bc93f85b55bd03bd55cf57bd165aa8fb5eee9fcf5392b98caa9d622ba1a92e353ff0b9f6212f6773fbba392d8443b91b7f0b49cc3c65b73382ba4c423bf746e1be34fe9f31f06a529cfbc63e23223deaf6fca3cdd98c877c65e5769f76ddd2b8df8f83dad5adb0814ce547bd16b3e055db1a37115569897235ec63efb2110aefdfb711bb9e9d))))
(br 193
(pk 0 0 0x0)
(br 195
(pk 8 32 0x28b43cbaf62d8acf229459c4eb3879edeb9eb5e5060e87d76ee6f53d5230ce4bb1eedc443130d874f8a40841dea461c4f4caf56bd374a0c5b1cb7a07111386f850fb61cd8691916623d5edea3ecca8d11ff636fea32e36ee3c97239d8c312ec37f14cc41902e15d9764476073c90c72ed9dc53c300a8a6c977f5ecee58fffbf6df0f497a3e47283065ea9f1b4d7a9891682b3199deec330bc31c91f5261012d6f9eaa64b8217ae29618b40b2745bfdc37ed7b3b91052747b5ec44d6530f625fe761c4e8a5be02791f84586f5c8ee183f9d926bde67)
(br 116
(pk 4 9 0xcf3adabd5c3498093c257b)
(br 191
(pk 8 29 0x48a456bdb86a2777cf99aac1c7bf53de75ad9c45b37b1e03ebc125313b7c0a7d42989e677bb1e87b11b7abb3ac64a6d337a775062923fb8eef3431c3c1cde9484f84070ee8d18d1f60c3df31dfabc3d61fb63cdec5078c9d6f5459dbd790c235847af33e5244e1e9c83f9b61d7b79b24b191c9f958487aa75b2ef8676d4d6852f30a6f69f478f62d9dd900e3abdd91ec6203bba5d874f84ec64765a3926b0bcd8fb7)
(br 109
(pk 5 15 0x46d9fdb7c1aff39e7bb8c4277a8efc7d7221e8d84619c8b243c7bba75c3)
(br 200
(pk 9 35 0x6f8f216e7d9e13851d273840bfe67cbb4c0d5a51fd80af58f2d1237a84cfecf5db06f78ce8bd52e75dcff239dd91189779ef9d6dbb6a3dbddeba4e87292fefd9ed23852cfbcf7d54795c1a8b16d722d02e130ed4f7612a23dda945a1a2dbec47fe33d32ab5e04cf4df02956a54d1ea9a960fe79e164986126113a30e9e66f76619710f063a7cf86213f309fd70a4ecd31ebd4f5bb8f3cc09387e6bca0d233d6a950f1ab62d8a5ea477bd1ec90b6408f696834ee936393d2e125e51dadaa87337f849798ce946b91faab97ac977b07f5d90f3d4d875dc373bf6c66cf9f1c886243bebd90f7dca89872c32791a316bcaa0d6a9e8487aa5237bdaa5506bbb1f7c11a46fe1ddf279dc24d5f329bd7b2c71cd11beefdd039672d95ede6247f1edb57faf67a5b1e1f)
(pk 9 30 0x4fa5dc371f21b1967290f6b621d76773d3d9e49f03404f6fcddbd56f78f631973de1e0690ee1843a836b609cf39710f55e933cc27bb03ded88771f065aac27e1e57530f42775ad458a45ae1fa821e79cfb5b5a7f03eee9b5d8872990c8deb9e84e8b14bd77a525db4685b3d7f523c78f23b69770c3455613bcc12f23d8329f5daf677deebc0f88fcd1fa61db0270a43dee2ada80b87495a38fae10fad8f64be326186dbb25d4cf57b283c247aec247b3b024c3334b9c47b156f8323f1ec792e31f7010ab7a6fdaf663552ed987766bcec729f2d3b93e2761dbd91543d05be755e2d8f479ad52a6eb55c26715ef5daf619f7a8a48e029eef4bbdb9ef6f44744e41ecf63ec985443430bde3df9cf9d80b42bce32bb2ef5e2b61bcfb4db77a887b198f0ff1ebd9d817f7648711872b5bd2ef062d9b79b0b0870e5e5c7deb9547a4df78ecbb235106b0b2d71f8fe90f3bb3d5988ff6ff2ef6e23cf324eec8f585bb9afee9d)))))))))))))
(br 134
(br 116
(pk 8 30 0x33d1e531ed92a2c725bd6064921efd4aa6f092b5c277ba42a545918fc542fad7bd4a3dacb5e82387eb889c35f07ce6658b5d4b90a11952f4102024bcde8f1496734abf7374ca669419946a9ba751785ede8215f74b28865ad1e85033dc5acd2b8e1527fd62cf70d029951fcc1b818ae30a9d4f6e98535923a0b37cc2ec61c3462ac6855cadef945cc814a0deb25bd4752145a94d2f723637cb4c7e132611a5bdcaaf55297d8d11a3b180c2482ea7112f995132a4cb9969d46e129e3cc24a9ed32cbaf5a95fb4d93c063957)
(br 102
(br 145
(pk 8 29 0x26e809dacfeb4377d8b43e0d02a4962a90a8dc2afe7cbee15c38619bb62533f88834dee78d43775668a52c593ed7f5a3f95691a42a52cc3f60c521fa5b1834f95871fda5fb2c4cd520fbfc8c483a75f79b0bd6754479d41aa65d14d9b625f30d367f0333c6b897fb61642d8c7f1b954d93edeaebb1a3db1a333a259a2cd3a9e834dd7b8a4f947da358cfe061eb0c2521234d83e33c2dfe2a3f35e5174ad7f8a8fcbc7f0d17f1ae26f445eb8f4746e6f66955f41aab61ca296dcca3dacd5932a42a31e357fa398d1fc74e164b2a1acae355276f0e35be51a56224a93719911fc831fee5b13a66c13442f9e5aade8d71acd7bd64b10699a89b1224746720fec9ef70f463d88dc465936cd864708e8d439ee962a0d01a8f0b2f93edeff99)
(pk 9 31 0x309269b1d45ecd4da5bd6b964fb8d4340d11fb996cd2d47b479c9ee858885ecc395a1c8bd7c3ddc4353ca9ba8fb27bb3d9a1509c6d2259ba9c7e1492f32d1b0eb2a73485d1e0e8bcdd2d3ab28292d1732efec681a967f9d66a34dd479d587349567b91a383a11d77f9f1163456c2a4b39b0b61c34473744b617a93ff63f8366d83335fb690abdc7e8f593497d4e2206a585e645f5a1998d0b2d1d12dfd1ecd469ba35cab35e8f445f0a84fee11bfd92d4dd3aa9c7eb90212c3ae5a8d8cd22f9b47e9b23b067bdae171ae733361ca21723a97f7f875f74c8f4a0d833296ab2f78bfc305ea48f266b648fea64cdc8d44b548d5d2536484a8a79469c6ede11fdc52063f82f034f8f65d01258dc8f4761d9b9e510d30b3a592a23b791eea479a837cf513acc3484e6c935a7c47b2499d2327ea41f15c69666c5d7662b8dfe8d))
(br 95
(br 186
(pk 9 30 0x145961f744f2c979ba4ab542b6c6ae56465dd7029b434185e242b5259855f28cce6722b1507dd5b7f0839374a6dde56343419464a6c26b33095cb54727b5f69f83595413ec83fb1567b4e27323aefa0df2c2c6ed501198a8ab3dad538b28cb937dab969008a9cccdfb5ae935ca1a0fdc74bfb346a5d37a5c27991459a9282b5cf7027f07c560d689ff4c6672b97705465d17f0a9b9cdf258bed010ad24a2d25335865bfcc8d67200bffb8044825dc54ae5fc562b66b7ca6405ee28d25dd998d7b8ab7b477145d254e9cd8e931c802fe3d512b0acfca6fb1a6eef715e17aab1dd840fa93aab1965597945d5129beca3f69ed084e92effb1df545f66b19bee42b3ecf60939292ca15cda3c4de165732a3ccb4cb9bdd769e3edd323452c27ca2f3c42fb1f9492a01749bd3646b58df323ef0bff03bfb5258d2b056fe32d3c7ac68e46efb4c9e21ff3f7f68cdfed21c9f6f68be7f5707f87bca34be5184fd327734db43f1583efda92b69dc6ea32730ff547f34adaef29f2bfd7604fdfb9870b63a87)
(br 207
(pk 9 33 0x6343ccace5065c347986d6df266c2f5ca6bb1d4b8d4441a6ff37bc5ecd59410a87ecb336bcfb0ad112c3504ae5647144b5d98acf10d28c6ebee42fc252ab9f984e443c5ecd756d724b7d062d7693f2491163b1a479e9af550fde8307c1a7a974c2de0d66aec1f63994a4f3393995056ffc30427e8d4b8fb1f1bf92e351d0d7198ffcfe0f80a0aeddc123d03e820d2a8087a6ea92f9be3cc6474978f069ad47c1976c6f443d22379abe41d096c4f6835d2e1be5fe6aee7c9ce98fe1e8e25e02c2da637638d709f295c3d17b7848f96942b54e34153fc65aed21fdd8be8f262d709d9bcd1e11ff4f9bd5261a4e642f8486aba2aca63a2f4daed98038d0ebed36cf156fe1a4aa594718fb0d27ce427034a6f30fceb3472bb15b38b0b8f18e0df347b1966bf6bb38b18e513679b8fee632c54e699b90fe5455b18e84e475db0b93f7)
(br 214
(pk 7 21 0x7a8caf2139ec3f01d0e04e462c79d5b202769b243143fb93771cc2f582611ca0b8794191ad0e858cc52f55d13c5df75254cb22c8bcb57be166d57131dea8e27975f0b9855ee1b76c71eca6470684e5d33278ccac7a990dac2ee0afa9d19d242a66eb6f208d23fb2473996aae151c9c404242afe7745a0e98f52b9a3cc74c7d31edbdc31155)
(pk 9 34 0x30b1c8ea495ccc1da2a4b86ee0fa3dead3199a572f54b9751e7bb99fb49215d3411063cd9a3c8d23a7c6f9e4790f2ad9ee1a1e76bfbddbf8d367523330e64156dfcbebb931ee0a68cccb84e4747835d29b4f184ebcd1ef709ce435eeb70df23d4be991a991791cfb149a76bff98e4f39bfd2ea94f8b569987fce5aad78ce648b7d857d46696652088979858d04c6753ec6ba41bee20bb81089e58d7492c75eed3413f47974524adbf67dad7158ab7f92dea9ff3055df34ae7ba383347b5e6901977f8fcae47b958d756ca24397552ded3c62231f7c8876491194bb558323a793495c96fd994ba75a3c8e6f17b341a157bae51567ca5aa091ddd6b891f2f721e652ba3ceb23b34c2969ec30de7ea66369891fe97c9c9f6cf2b91c3df7299b8568d0ad493794c2bc6651d2ba3c8d66b1a0d1bbdc8e1269019335))))
(br 88
(pk 9 28 0x22ee6b4c8359ffe2f47aa53e5d39817d3a70fb066f4980c35ccf935b41f54ba47ec458cea5d95665aa875b5dcfdcd946585ae4bb730680c97ee3301a98ff77679a9a6c327c8fbb3b89034096b1973df2d0406a732daa7db258e35d6d06b62ef4474b3cf569968cc4a3d525aefb67dd8b5dd6a1df6bfb0b49ae4d37adeea669b0c2b446a6e049f37675749279e095dbad4e756eda2f19aece9524db3c5f776bbf986a2353f02ad83ffe25f2170e57bb0e15a7548748b35363730d3e3f19819c8043a2a04fe2f9f33529f9452ca5a874586e396b16a830ff5413eb3f63f458a5aac72a5517d9f22ff791e6337350fcff048f990e5dc1a416ab3fa95720615682ca1c835d6bf8a58e33651d544b40c1ab9678d4376b1fddd6df70eddd9d4ba3ad15a0a81da9418075e2870489c2ba1d1ea50687f8c7f7bb18340ec8feb6b1cfd9bb541a5a29097305435dd6f5ad70209c2c9615a54c824d46b3904d13b8ae06c6b9329cfd437fff3)
(pk 8 25 0x37f3fb4fbb95256d484245e3e5235f2b2a7029b4c9949eff019dda617dd9c4f687faa5ce30fd85b24e2d54d93cfb0904ddfb87e03235367727ab94e77293feb91f9e637021faed72c935a64e24ff70efff36a23fa3477391e605eea2393bb35fb1254469ee2f02018f06a4cc776ce28fd31e60664e623448e49e2349fd311ddffc69a34efea69a95ea930b92d1e66137638bdc7f4f06819ee0267aa3ab09869f1c907cc249b7ca0ff807ee990499647771dc6e9e6a019ef1fc7f2612c6a2371ff1ac2ce6d501a3470ed06c68092e75537c974c35d760c27cc031ffce6cc2b9398a875d3bf80d85a8b6212ee30cf71272539fc06c2d3e663f49a3ca617995a1f)))))
(br 145
(br 158
(br 126
(pk 7 27 0x47f0c860a3a9f10786d5291a9bc5ea3e6b44c72054e23f7f059f51218d4d7d251031bc07723f82651f90eba91c193380b9e679912e8ddcc63be7838a28f3aada22fe0a6f54ae83ab1fbb53)
(pk 9 29 0xc6637535f6452ee91c4aec866f0fcbcf5d746fed9db1788ac9cdf2f5c8d1ab1bfc8c5b44dc6988bf8d47b31ade5d07efe5d5a0d764fe88766c6f4b1ddccf7e6cb8cd178a472b26f3e56a8d5b12d125da31bffe3cd39904bf8a9b56bb1a8f5cb3ce64376ccf3ab62431f6fedbbb7761fc48bd2ed89cddba3e09e970cb2133e29a347ff963aa3c9a635a732385f3ee190ce1f6ceda998d46bfcdccf0dcbdbd2ebfa3def23a0b629b35be456c1fbb1161646b2c122d2ad346169fb4d9eee175d224cb1fbb647f0c8d3e533bd102b6408f9f9bd368bc49964d230c810475dcf23630711e04392e8903aed9c1ba99dccf7f1c81c0c009fc7ac9c329b2cb31e52c9fc44a88c55f282b645f3e0646f1b92489752e66446469d458892982adfdb66b38aa1bfaa386ffe064447c4b8fa3dc3390c7dc31ae143823ea3eba754dd5cb4399642c9a525c404e78ebbabaa3eb60852c8f61f79e4d820a67f489b3e1be687eb9c66f22c130de6fa63fc787f2346f2ea3e04dbd47a26f91141a913e7e47ddae8179bddba87eb95d8649f392b))
(br 126
(br 109
(pk 6 23 0xb5f3d84d2139d62f6fbf674478d9d92cc59842b6306a3018c7dc7cce5d970fe5a832f933b56c9ae2cd1a91751ddd0bea2020cd92d42ae424b1c4f9fe164b)
(br 193
(pk 6 22 0xe3850474eb4598ddf1043e5d37f1fc8c463cf15a36199e066708d871e2a2b6fb1a2915b371d40d523ac26233918f8c35d4ca3dbde90ad11c4347caee6367cde47)
(br 115
(pk 7 22 0x1d7ac08345b3e500e371f1c5d67da319656633f1f2808e4a8c4231163525fbb21245d97ceb648655635d446697064d66f89c863cbaa88ad9d5aee88f0b2ef6e03f778e3373024ad15b09d8760d44bf72593590c1f6797fa47f03)
(br 143
(pk 8 26 0x1a402b22b3de04254f411f78c565745a0304e1b1c5823b27bbe2d670dd2c8f4d99d989b2590deb852316d16c75499d1ef941990147b9eeda3c0c2ec102b8b1ccd94f783ec71303e07d74cfe95a0def1691237f07aed8a51674f0d52c733c6ee9e5c7c067f4caeb8ea5c476e35f651ced90f11595a43da62db6e9099a8f9c57888fe887f66df7c22556672273263332ad8bac421d23c642256cede1cc65ac99149ac0c2352be169ea2663876ca329cf85d158f5ebaec72df3a2d7f63b18dd837cb395b775)
(pk 9 28 0x1d3dc745d3646654974b27f0b2e5e3e4727f1c66de2e53dbb4651b911c840b5202cf8e8b9544f4bb9fdf6dd738d2cfc916ce2d3fb183e0a3d63f782fa204fb0d7c68da0f9beeb118511b8944e55200ddbf9d257649f4b194868e591e8afe421a7c74f78f9b8e913776b33e2d5d8f6227bbe0f9345afb496b907c271b85338eb024fa38276604f3fc7d4c5337c189ea8b2c7e8cce17b3150f52c53470b77fe43d2b4c94565fe263321c1145fd648ef9358f532bae899be1f4d936ce5d766c6ae8140cc60137aa23770c694baa4ba0f917f4c8fe06e922e3dc7c030deecf456ec86ece0b4f5fb148adb0f64473e1ea9b06693de8e8214bdec3b063d6659a201990e81b0b2585cf1991d8cb7a6dc3f98a3331e8a4ce474c912c998f45eee92cb409b6eb93a0640d1ebe0ce54dc3b76530ab050107ccecf15b328375)))))
(br 154
(pk 9 29 0x1a6b46ebdb18a9e1fef7acd2d501813b7661e91c5e6f426396d5763a63e1bdebd887b48f47e5773438fc11f1221fab6532c75a1ba885e43d3ec64deb4722dd3f54798ca4e9db9640ca84645f0916bfe33d7f780c8eaa1c5ef1eb6a036991ca80941a959caf57ae8fde81a67c370f9f650646bb1c4fb66535b6414a7e8ec95b1c5b2aa3d042a73be30c39b3d8fea5baac1c7f413d45dbb976cf7f5a0321650764aa07298354dc8d6d9299540fbffb1bf05ea961aa6e35c129f30cfcd6b4e64628a3bd8c399019888f2656b0c37cfc06123961a835d94c6ede91c5ea22fb7ebc12074268f6f5db4b94c0631f51378c3371ea7c8e6a36ebe1e8cd8d7d9dd323925af62f63ad36feb1c7439b7a534d540601df1f7af7ab5462ca2d2f87ed37ae13a3d4b64036f23d55eb03b7d448e2f00f5ece698e9370e8c5fd1e666f17ad338bfbe651866afd9dc020e47414d)
(br 118
(pk 8 20 0x2a528525a307df2ff335f62366294df7c37d30199e334fd6a3c7d85069d40dd317e9466ba2feddfc04d2e2f54b86d31691820cd1b4ce9d4baf5c5e97079f2f80dfe735d770c6b9988d05dd47c4c0ea97c974eadb9c837b2a533478cf7c06dbbf6ff71f413a976eda6fe0a73116ea7221a3169eb7c75dbbb641cd0e47718720625c14e6b11525a08589ea7d8d41433a9b952073fa2c8db74fa26cc3ef3c5b38b7c3a8cbdb31bb063d5f0b13d3ec745f7f44c085be1d03598f2c814a81599d2968b69d2b0c662d33b2072c5dc1f704eb231eb0d1319e301aa5fe1e9b8cddd3e6f1744463e6f8f35)
(pk 8 28 0x7e314792dbeb49ab909deadf1a63c4784ea2b7ed23216661402e7ad4d0eb306221afbe46156ead7ac3a03e793763d34f61c5684e5299cd13421e275a61add18ed58e1887b335c450ef79ef66847cf7cdd33bd72495d233ac6e31f71f0d19e310b84d0e0e9bc47decec89b7600c259a17fc7f8e9ed76655ba75918fbb28e1f6b62c3d97c6b9c35ac27de986607ffc7e7b4727d91c28274cce8b26d2861850141c6e294cb7a7aef8356e8c7346b1d1ca6a2d76ff59d5028bab5166709da6c75dbfd449af50226b4d8e13aed8301994cb6177)))))
(br 135
(br 118
(pk 9 26 0x8f669fb5a3b46d89dc0e33825a99a05333ece62f46f5d961c074497c71195b0e9b49f1dc97f91eb326619080b1ec35d86fb20331e3c5c821705d7c87b8f947869f37bfea43d83b2f1d5d276c96dff325dc6614c3b0c2fb0c1cc242debb6e773a9559cac96f4ff5bc312e54c3d1f03944a1c3b8d7af9a2fb86de1d4df6c5f4b8eb6e7761c5eed9668986ee919e5bd17168bc766f54b2526bb1eddb03c136e073a8bc523a177fa4d766218f3f0071eb2516c3306eacf5149c13ba5c2e034fb5ec66a27dd47dc782ffb19838eb047f732f88f7a47d482ffe2d3d2a40c17f79bc4776c911c98ea9351351f67f37a883e54838a9d8b5df4c7daa4b17c843d187ddd4844576591e92ebe3dba5af69c7852b3c360c9351f1eba572a3cfc2af1eb781eeca3c22e97d2792822cc99792e3b06552a3eeeb62898bdb7a2353b8930cba8715966a88325897592359751f6729877a90a26db9bddb3a99b273fab)
(pk 9 28 0x258533c7efdfa8f46ece3d4932deb6a87aef71e471e9dcde99cd19bec11c7faed46533cea27a667a6534d601c98b57b310c3cf26b4d6be38ff76698e810d4fb515248ecd0d17b0123068f4d526bbc23b66d48ecfd5494c90b6877bc1a7132d16d5b22d5d80b09785a5e1fd870bb8b19d5325364d110f3abb88c274d5205ed89960c758d23ac951782c980a65ddb5ed7c8e878240847ab6b2c1a6c5ffe3b8fcd44bbf9b8372b7638876ee086ac637525eb85ceabb1d1784b38e259ff33839d8971e63d50e7d93ebe4b3f2b1cea3b0ddbc1ffecbc8f17b1ae5699f9583513a9bdcdfd9230e641aefe3b634eabb63b19bcca37931a825dca25ab235f7c02351bea80ca4826891c75aac6a52588e6cea1d2f26aa4045a060cb7c6e353b9bd991e3a1265a943f9563b1a335b241512eed5298c3df01aec6aa9e9318fd91aa5864d18a8c78385a528dc240fa6036fb0d76a22f6a8c49a3b82ae11ba536c3a6e81ced44053ec2db9e4de3744c8e2f3b9d47a224bd9638351fab))
(br 140
(br 126
(br 218
(pk 7 27 0x1ef0a735656af388e65ec76872a827b42e9260b2e7103bf8ff8e5db99764180a7b9e186b5b770c76071867ec95d8d2e6b90ab1b445230cde3d2cfb44e09350d2176e9a0d85adb0e5a0fbed1d81df23f6aad658d37505fc55b3403bdacd5cc5892092dc2c1a6334bb80ecb)
(br 115
(pk 7 20 0x4e1fb54275b2f85aa8b62ac58cb7d85bb56c65d24bb3a334cbbb1a892196e25f4584f922ec3ff6ef870d68cd5b727dbeddf5240ef59aded013aef0b069196dc6da99568918589115164bd6d55d9859da6dfb045ad45a41f35cc2f3c3f7f11b98cb4d)
(br 92
(pk 5 10 0x18d3ed8daa6f857da3b16d10b6cb1961f1fb7f69)
(br 50
(pk 8 25 0x36a148b1a171bb1c2fe95d976fe1561a51e1e51b5df093870ff5563edf281f3342a2e0985d247bc7e5ee1be4ba6f9e85c6ac2d9e6d0fdbf36157fb148c7178a46a13a4225364f610ee78883ad037414dd2f7ae0f9441a9bc2cca07cda5dbfef8a4defd984fe36a424f70cd6cf0745dabc7482ad4d30b3b33cc36faa40e13832bb7c9ad724dd4586fdf67aecbac714388c9e43a7b551f70449be0aa637aeca78302b3d8ec6ae441d104662d8eb69480ee930df2cd299ad72651aa89f69a66a8aec5e170d5252ccb)
(pk 9 27 0xabe46619a552bb6d5845b16cb8471ecd1196b6794daed84f62fe872ecbc0422f478a45c3d178a71cfd86a585e17a2ca85c7419aafabcb56872da8fc616a15af632d8b7345a520d9ba2d74b3ac1f0516c6ab8b7ecca2d9d60b374f68d71242d7ca2db35464092f459945065a558d5ec212ca85d794b50b61ade85bb21abf19763a2ac497112ecd2a1af6b9ed1b5fba4850e8b0ff35a1d498266a92172936d0fed5b0ffe5fbc63d1631947dd18b12f34bb5a7ca5f23c5c6925ad707d458e35cf94b4be32c284978ba8fc38b1f5c98c2ac9e8e3466c094b12cf4345a2318f194fb48190d15ba251c38a3e7dad3d86ea383023e0a4704db96d9a74af850f362ed18dd2f0b31c125e2485e9b6b636babc1acd0bfbc1ee161b9962fbb057aede288743ab6d10a7e574a7ca4912f8da9085ede2587289b82f4789bb03ff237e4945a4c31873654e927c15655210aa2f924912c3e2412c34db0ebb12da44b8b0b94c4bb69f291bfef854090b1e8b5d9bc4b3f3b08c1bbe66f7413ef45851bae46249f8d525837c8a5360bd49a59e1245c82d14d05c13893f07)))))
(br 115
(pk 0 0 0x0)
(br 176
(pk 7 31 0x1560f8bdfd1ec64521fa33da4f1e83a516dc3da1c7f7361db52f78d492a9b17b2ad20d7f56306a3c1f399a45a2496beaac559f28b5c46ea528323df06fdff5d50a819eb162d27b2d323db5ec207)
(br 206
(pk 2 2 0x7ff4b)
(br 78
(pk 7 26 0x5ece6df16dfe0315fe5889978c7b47851e9bcf22f511a4497b4b6b666fbcf6a920fc2e30fc97fe57398177c82b966bec2ba647a7eff047ceb1155334aadf632b81ad13d8e2c2a12df32d9baf17d32cd37a6c06bdfa8145e6e054d)
(pk 9 29 0x1a4691c3d55ea0f917761fe389e5f1764addf1ba942d7f291d2c3bfb24ab06eb7f61a57cf6b287cb5f0b96b1dfd189e2925e57ad6d7f51370356da5b1528d70d71b9ed52919fdec5525fd452c2cd27593347ccb4d8f6864a372bb648d388f9d82d7577f61c7b3acfccb4db7c6ee617a648841a658def37e69363f5db24246ffe2d2f9fe5384572645f37091d1ead7bc992f28e1c5fa53e5948ff8d0e911d6967cb1fcec56df26b678488ae5eb258a4f6a34d8d4cb7fa683b1d5f5c8323fddb098635649cc23fe658180e6f179f622b91abc2e372abd4994d156138370faac1c3fbd98dcd17875fcde34ec5921ecd841d1269199a43ff66162f669bc75ffa1cd0ecd4b1f651fcdb93357b12447cb81ca3e2572c92a9bd9a7647985b869e2e70d47deb8c01ffb755c1651fe6ab7d84966af7076a37897fb372e5b14da8ada4b7abf6c2bdb19541f0301afb378e92e9b649bc75ed68723478493292d9bbeb43f2653cb9c6556681c0761b7c5b1bb2cc2d926926e4c4f031d1b848a1ca85))))))
(br 133
(br 164
(pk 4 11 0x76c87f72f87b4e7723ced3e5330c4427)
(br 160
(pk 6 23 0x631ad877d1b2d72293284f5d0a02e92c819d2fe6711a58ff5251931767fb90b2d4594cc2c3)
(br 180
(pk 8 27 0x1db2badb3c87a6c9a223b8525d36e5e59bae1e027491717f24459e1dd38459e7a07cf2291e90b379981f713d4f647759026bd8d40af71edef3b826f92d169f1485cbc0a42a5ed5aab3fdc6aa91f2fbc8b9326b43af6e25f236ab64a26229bab75ef19245cbe6d49a08d729d3fdda1cf742c6b05cf026bda929fc70ecde071aec753808a97c02ee6693388f421e16c8bcf2dfff0f2691751aa4799f268b9c34367888352a4d6b6765f25cf446df8c1da5876b5fb484e29b5cb1a2dbea60d45242cf5d2dbb0e4b3296a9d04be1703b0c02b3b227)
(pk 9 30 0x155d6f9fd441f038f5a6b22b6674edb90d131ab1852663f6988de5fed6dea3516c5cf5332f05cf64702d9cca998b8f564e22edb4dbc58bbaac03c92163d949351c3468e1489c73178f52e7f5f11e307abb1300cefdc0329d9c114eca3de9d695572a57ab4c5592f78be7653c1238b4bdb7631ae7876a72228b0e2ea71787a0cb86471e009dc108c5c6ba75129a929fc70effc2711f7526deb1970c524b1efb9e4ee5319d5c97543d107e7f5f0ad1338b8f23df7bfc44d445ce42bc7fa91feb829c7db0ee2e3b3517d1c03042a82795aef78ed1e177fd387f82c6177fe38cc4eba3399d4a683ff49cc9bee17592468b29832edc78ee95231aa2ddbd6c64c7c99d93f8c4736c384d3b073c91f644fdf09ea7f76317e5cd6ee3e7dc17466b5482a7ca6c6cc933d6f))))
(br 126
(pk 8 25 0x3a349c856b282fa0cd21a4e8d5043acf7ceb13d2da1d165a7acf18c9caf8827706cd0e4e9df17044f6175931a565f0d718bfa1cf5fa5d43ab34e094711cd23d1ae23edd8c6ac2ceb1e0b72123e5c52c2ed875c7b28fb6f96b0a6d8c9d7bc5f4708f1e9ba725ccf3af20ec7ba9f279170cf7c7a6a4791d75c7f3a74ba9946ac1891d48b8f373d2fae456ccb634b92f95615ae1ca5061ae685cbafb70b4ec4c3da71a5d47134d9a5a8f353af486f8317d1eca2e918ea39ca68d6c9032267bc053aac7d72c2d077e6ce913e90dd319d5ad52150f9bf6b91e8c6ec76793d9c1ee3196260cbd7590f76e9f7bc44862d7522603113a9d0e9063c52cf2d0f88f01b0b2d14b3e6cc6eace1e8ee111f651c237f6fbde0fe686e237f17bb)
(pk 9 30 0x1a747f7d9343474e6c920811681839410d669c42a7cb2eac6235f12e940acc3a4652853f19b4fde47919b8cca5462e0526ef9583f1d412ba7035a466ce06a3daf69b861719e31d5340341cf01b8c44ce11df1b9d6cd021299e9be240d6b08cf9a8710d650f947a072f9fd8d3e33f92aa327cbe07110125ef8cec80aba5f60caa22b2b45b6d0e5ac392a2fa6a2c223880f04456482b4ca8b259c935a6cf0920af9d0ae9c149a9e40e8b1722d6433cd4acb424062683994e8dcd2eb84237f07a3afe171b9d5be56652799eecce50deec7ea736e746726cca9a7afbc9ba71953d077c2a31d29c5aa9a294db1c9e72478e4ad874e939064ba023d17682c77f3744ce62b66727ad19c070b0a99b4c0c37331dbd89a6faedef46372b37cc69ca08b4ca54d43541278e43ace5abdb4cca1f19e741d5c17534e8d47b0729aca0d47))))))))
(br 153
(br 151
(pk 9 44 0x2f7717c2a8cbe536346ed6db515d19672bba8b4ba7d69da2fa1bd60a82eab057a2ca67690ce263ae0793f7e17f881ff65d97cdb4fafc7207149c44922ddf08b62d6bcd47784d7288be47b4797402a34f9754e14f6def7ed6be5af2a819144bc2fc3bef7bc592debb62d22430be6c8f14d3987e5f661f58a25e02622c34e2d8f2f9530897c2731147ef9c4526f97bd6f94dc99b74f976ec2da77716f9c7a25de5f30482fa29d845ac90a47ce5f044aaaa3c7a7588e7cc2a67d16d173239d1a081d321afc224d3ebfc2db97fd25e17eb6158f3c41339c89d6ed8b7de431aa28fba27b516822defa6c2b6deec46c916c05feb697d05dc9ba82bf21673b8a7c6a8f6ab3ac528b16d747a35e5a714da29ddfe8f1e8ad8452758b74e22be9f98576a7f502f3b94f09993f7684c521febcbbd56ddea0a2dbdec976d15f23d8890cba3d479f54f64f1416f12fcea77bc5b613886816b9df7cdf4bd139b620b6eecc0fbb2f1fbe57e07052ea2bb62af6f4eb1ed9293111e9f51e826ff70bc0fdbe35c2bf03ddb18f9de8a7cdb78b5444bef97aa2bdc85a3c7a711ecba7bb79f41615ba8772f17caf3499d3)
(br 163
(pk 9 34 0x356ed8dced37bbfc7e0cf6d2aa2fda781d67e706cd8d20b1a4a60d933f6a224099f39938cb3df34cac3be663ec1260ccf15637ca2671399f66e6719c886ffb3c6fcc60b4d844e56bfe4e1b84884c054dbe0cadadb90c24f2091119d4f9ce77324e78bcada223fc2115f04b7d856e9e53e0b0897ad0fffc5178b06b56b8fc82a65d2fb7ec8b649f1905ce5f1a8fc865d390a0a8494641ab939b092d36cd5afdb9dd203636fddbd5a6339682b7c34ef82b3f7f307ef51ed9ef1398b67d8ada2caaf965899b4df2ff630102dca3c72df2199dee241c4de169bdc78cdb1ab54a3d035a5045b7666df7a9ee269c5db7d6ab82a0be20d499b8bce2737f9e69f32c96ff90999f6b51e82d37b8e57ea54d816b91b493e486f7630727a22ec55dd5ca947a0d6dfa69c45be072b0f62b4d007ee0777)
(br 119
(br 175
(pk 8 31 0x13f5fe631f7bc3112f12192d32670a3390e651af4c9379d41bd5841af92e954672ebb622c203015f34ac8e70186bf9a65d25d00af852a888437e3e5eb217dd9cecd8569fb16f9974fb2faedea4d617c954f61fb9dd2d0e04cf25f10ef5269e65f0b042d014c97c59cfa60169ab8baf71753984b47e908495c439741f91821fd28fb0785e9e4786b1bdcf323172f3be67ce721caa3f2e8db7e5f8b8b4aa123f01d300e9c022f698feecbf27)
(pk 9 36 0x2fcc4df4641dfa8bcdaf32c6a5e3d994e27d1d5d97e9a2373336c81e21d9e126f8685c07dc6bf9d9ccda65713e79df6341dbf339b60a6511ed4ed02610633a32f11bc81eed97e36cc69726ec3a5f7cbd833e95cce192ff7abeee819e93ddaf0bcdb9f7ab1be584b7cc6dc28b6293eba4751f64788dfc6b6d3e8f2f37c0bb621ce207a2c5b1ed9ca3a79149f5bd7bddd5db0bcc88dad1798e865a23af384dbd7a8a4db67ac9ab4d142fc2afbdef75923f34526622677741a1779aea9c0a316305b0a1be6a7d0a8605797f89bd205fd99f381e6fb9d8d156fd9f565e24f6a8c55c4fed443974523f3e8e935bd594626e69c7fcc1ad3991d3ee0697d86899d9a79cc80b4d4ed21324ff999a9dbe14cb14b09579cd2d33ec0c33a68e9e45ebb1bb7cfb0f1f56700b9c2f99be1aae824cc808bf08485ebe26514bff3774f2a70ba3ed72c8c69150fb6cd459e51e2ef99f67b02819e7f253935a46b62f14974ca8a5747c2679ad69bde087688955ea5af71f8b78f9e73eeeafc527d3495cbf237ed836344393c1a998238ff8c854a2fd3ec2551ff1fc606e68497d0c799f973aae3e937ae97112f00eec2ea703d1f27))
(br 115
(br 183
(pk 9 34 0x417da2f12d89a5929953a2c549ebf2281f9564f481d5c05914cb5f81344c5ea7cf3dc0ce6c24d0bc8a05e6ff0c46bce6fd2875849e03e6a9c9965178d4839e4573b33ccbf5383959ce572b9b7b745bde791a8a5047a897d2d1ece65d7fb18ccfa4d7cb1cca9fe7209d0bd13389cc0b41bf168ef882ad47540b52ae4cb11d7329cd92f9df3d42f5a56512abd4085f85146183642f1bc5df27d1df70cc06097c2f2e73ac9f4f2ee8d45b04672ea97b8f59245fe63c96bba43c7a35149f6c65fb7abdcde2f3e80bc284d65f2d7a653c3e537cf75ab22e3532bdfaa29524d2ff613ec9af94b988621a0a8ac7ea9899858ac179a8c4f0b718495246a3697bf673edc7dde8e88b05fe23b231a3059bc631d1b40665715e2e13d15e2a56f4248eb5ef5329bd8452b27dbf6228901bfcc4f7769ee1a2a56e6b06a7bb)
(pk 9 33 0x662b5906b345e9f188ea266952808f592330bc7da9ea42ef5c1de6898c47ac966fb857162e57d2167b247aa501e9017763cc7fe9b258d6f9cc5b017ba2a5d7c5fd57aef92e88a022f5da5e0a6445311562c1acd462f92f2e8347db5cd15a920b44caaafd75d9c517ee1d658fbc215f99eee6037f835324c8134a9da62abcc5ecc2f4507dd3afbcad334de228ba5cd2f5ce2bb06a2f185ed306a9fde229a445465d06b3576177bca9322f4f9a833070485060e2e8a4f4c9bd7c45cf7aef917c3f075d649334e9708ae6b41f9c5857cb4aaedef1a8bc63ce1588a156f874ac6f2a33ecccfdf2d830118d15eb61d8d03c5405963cc48ab9c2e73a2093315ead8171d46b68082609f1d126d8a4cb6c456bf7ed6b99f9edc2e82d3a50cce90f0180e78b7252e03cc932b2d2233136e18cb97862f216a2d39e6726f82ce718a79bdef57))
(br 111
(pk 8 24 0x228052f45417bef81588467d50ae4e49f6e1782c6b07127a561168325e2d3d03b5519ce230502cfdf4d20511bc88b0b6a0788cf5323915f34ca697b9885b7ae2f1682c4676f7e08357ec6310a5a175db7cdf3f35435ad9947b157ec098b684cfb25be5a655e716ab80e155bb65a7333b8f82b1a9c0644f1e70f1c903f3cf80a545cbf5ca6e289f80eeca32625994b4ae7bc1739542ec3834484425837f99b246e0ca9dce9961d8d01afc9c24f4aedac97e7af146c3b1a07118b81ba8c5a2e377897a9c15be0d2b6f)
(br 175
(pk 8 30 0x2ab0cbef3e932683731bb7997862554a2f81190ac6f96a9c6f9935ef17f39cecd32594cc12974c5d988684cf9bd62d955a7ce4d39c83e6557ca2cafbe0749b39db610703d49222d2f398329f2497f99c0b3ec0585152a80eaec663532ffe71b9ce7383a64994f9acbc5b042fc2c61f82fccc23f1573d286a0723d044664b74c5133819301c3479811f836ee4e17816377c9546a969792d1665047c4653205be4fbe649f4c7b0afea17ad02da1d162d3da4d77042a157215df6163269270d18b492715c6e7b9f65eff0547b0a7da6b5aa4d151eccdce2e19cc82bded31b96d2ab41aeba94d229510695c9ae7a7)
(pk 9 27 0x73b6c8cca108abd9258ca131e832ee809951ee9038bcd22b61f67d4a3dadd22b4d1e6db182ab82eea8b5bb6d34514815a436e272736f6d226508b077a228aff89caded919c55e03d4bfcca5bce0539bdd3a33874295b335ce190bcf47ab4e7d5fcca273bdc7244c4df178e4629a2d3cf9c0716f3a29dda769815ce45822d17a6585fb85b08a2b4d272dde9e6ca1f80ab9ee668bc285cae3ab6a4d4a3132a69272085690ae2f49ad7cb39935522d93808afbd53b4c0bee54117ccbcba173e8dff7cd53b4c4513eb40b3f7ad4e07a94fad332a8ab8e40ae61db45698e85c1d05345a311cf39e62aa7635918b49f6b9cfad378af0fd540f7baca4d4b27dbe34020f7ceab8c41664e70714b0a08627a15a908978ad9350c453c5269f4b97854720b9a05650bb4dfe668269c9cfa31b276ff39477a6734dce8f0b816f7070865e04d27bb9d44e8228a2280e9603aba4d538d5b5a62934998aa69ea73b34771b08d50a34b3ad549fb059ab7288ba6029c99bbe66be5338f473571141ccc82c2d24f953f1275a2ddbb18abc6d0651e3d613297f9a3)))))))
(br 135
(br 151
(pk 9 33 0x8fe724d7b018be559955268ce7c9026711ad88450f2e588be066d526fb05ea2bef514a7f5e56754ce68bf84612b3535f4232c5e7f026f8bc06de36d0d0417e6a5c5f978d46d1f90b017fb25b75cae1a7d26b5840f1e9bd1e442a9316a4c925c36ddbd413ab083214def59f602a10d17b3f03f5a7adc9c49615679a466faa962f9548eb26e903cb97f4f8fbc23d89f7fe76bc5ade74ff9598436ec7d8be662a223aa8afd2e6b3788ad6bd641a66a19b605a842bd40f37047f38f4ed97332d32cf2c902622f79266abb36c6f0d6124dd5b5412b50a2c6fa64169a383f1fd32bd856d57d16046be1454465d3231f45a39bc5a6a76a085fafcb978be8276e99130abb732dba6c6a232625d6868baea00a927d0ce879a752b76154dd42822ac9888eb76010d0aabf7e10192f2f8712d32811f2aa25d27b7a7d8f6be43113e8d41a6f45cb84b5f17be509a0979547c0f514f90dda4be111b4c5f4204ca26f17dd94235752b3b05abef517f6a779718f9eaed1aa2c932f0beec447a06e173843f5828f45)
(br 145
(br 163
(pk 8 28 0x7722f0c9c0992cde05cd16c5f7e0241c706bfc5483ce39d695882b41615fa96437b93b0e3ce5ad087105aa81c1da09bd65275af503b7c558e37cfb38762b0ef3d3405050615c4baaa33dce14e6df6119a68565405275ab2758e2f039957c0ce9815c1664b2fb9daadbb34ce2d955162a03f05640641372cb3a2d68cf5f03d16f9613fd09343983e0e3733ba74d861bd5317d969e3)
(br 171
(pk 9 26 0xcc678e9961add5ae73bbd60580dbe2d11a8f986e7829381614717d8667e036d4f27332f4c7380d6bb7d649b9ac7670fffc820e78f556bdea3dcd0cccf9a7dc170ce97e0ea949f7a14b4f191c5a49c29506b3ab4db6f5c35080e5b3e806076f59cde790e523cf893e69be140b2324f8c548e671202094784707a111fb6c68a0d6295907cce3f0a93e697b461fff8b679639fc558c8edf01229b899159dc0eff739bcf212d792d5564e2ca295cedf0bc523d52af67f056b5f6b62d56f988586e73e809d0db7e8f3f153b80c1f951b6395c7dbd548fe07ed8b67deb126d59412618aacafb066eedf0103c52b456de8d6cabf4d1b6156ab0b01333ae3e147a4cd6f6c3a4c9daa2a57f217bd198492ccb3ebf3ec55d31681e78c332d7b39ac8adbd7adbe0369b9f18aa1f934c349c054406bdad093ec83a60e501e33757)
(pk 8 31 0x2284d4525a85aad54888b729bd09bd73e817f6f91f9d877d41a5d012230922299d15b45379782608f21a035a218437110d15db3b337a9759c8ec215c7e5e53631a816de8c7d44baed90cc64506ca7c76c08af4c512ae1bfd3e6693b1cdc3f37f39a6c305e273445ad2c9be8aa6ff44c9733a34840b1578f888fddb1b986dea7c740d431ab0b4df25d3d12eb564c3484ba82351176dbd4fa846ed38f)))
(br 143
(br 163
(pk 8 31 0x2f6159a67bcead7414d8342ed60421fa851e5f7d8d7aa4d2c41c7db2984b40d8dbe370e60e509d6174f2abedd137218f0aadc785d42bd8359eb771a36b6e6e03c4ccd822db2144f16856f9f63a547f03a6ca5a15f8dc90b3c2ebb0dd7cc78eb31fb73739f4ca7d9ed5d99996a50129b54543b9e036f93592c637570adc577ebb8faabc50eee835b74fb1cf2415d6492ee109765749d8e6e1ba1edf2109e93c0de4f84cb5b414fe052b2bb3940e1d5d6a8a90f442459a68b831e4d2a86e9fcd0749e1504d7ce7da2d0a039fd7e8b6faca4e9e899af18ba157ad1a6635686ea10c794d840f9f44d4a3d64922110ee3ec951f5935af8fb58d3e8d726ae41c547a373f8c9d3415d93d8e588adecd30d01f1906943bcedf20af8b87c3f1532d8d7b208567)
(pk 9 34 0x127379add24f59157187e8a8b3c8346a0ef5df2a15062a07b3c7af7b54baf56dc4612b23d9c5ef49c6ec6278041c9a93996a91b8cdfd8d5ec062b37e997c5cbda64de030903b865d4fb54beb4d32a5bd3200717d3ed8897e3c07797bc6f350ee101b7c8a5d6ac11150c024c97d270691e7a2eb23ac680c9ad50fdbc86375ed36df6708abae1b5e8f412d3391d9e142fcbf634ac3f291fcdc0b7b5a6719dbd7c6f33bb476c62b608de86f7b6e99cd01f3b6990aa1f2b1541d0996b826a1398a57c6a6717d962fdec93b792ce28b6123c173d2fc105fd705fe45fb23386e991c5f2af38569a5d6a90c5a15944b9fb1aa4238f4137278bf8f379c57aab6cd3ca2d3e99ed9d2db0ff1e826d93c6e7984c4643b395eb87e6f3a768ff4227a1b4c0604fdaaa5099965d7a9680a836f9357b6b6769bcdb5f19a19f61194ca2d3ebdb7c62b22ff393c3ab4736d8490e5239ce52bf3f1ead336df245013a7d019f6df6ac1052671e241c03e4f0380b5fa66d81f5d32c098a4e634c0e5ab25be9914ed6d738af90d6505421c46ebfaaf5df207c9a269bada07c081c06b5943bef01cd5b757))
(br 169
(br 186
(br 154
(pk 8 26 0x1fb1da3f3349ef80cca2ed9e8a22fec65a31f87f2671fc39d20655ea0fd26bedb9d576c721e698e8aed8d4d8ab5b4e646cf47aa43f932abf3b857f6bd80cc40e9f8be8a54ec3f1aa8afdefbd4ee650182d04592a9e37d767b4cb61c757e4f3345525260307d6eb55995fb25a98bb2ef3c866b6aa2a88467a932fef889ddb30ff34ee5d977456d47890cb04d1d5498c4558ed4c3b040534415f27aa58edb80872848383f2b74b55a0afc9ed53b80c0f27)
(pk 9 29 0xea4f10e7770d52cf219e4de2a279125d7c47640b84ac7573c9926c7064ea032726893afb5ee19e47b1e49d64752f80df816df26bfd4cb2b74dbc647bfc9e24151f90dc7ceb9a4fbb0ea023f4c9c40e66df5ae4d5d8652e22ce450f79830cb87268ac21e8a53d5215b2c859dd7e10b2ba22644ea82834593020561db88d262b6b2ff2789b85fb7bd16cd01a98db433aaed8cde1a15b7c8624e7e357aeeeba8db22310ac5c0587d32790ae2dad857845f4d1d79c01c9d9d8c8a7450874db3ac890b0efa856520d479daf5f3484fde8b21823239b763377328476e6f3cb8633113d18b08085e09444d02ff378c424451ca26ebccad5699590688ace730275544ce7327bd564560dc64c8eb5b237ec38eb6551c7348afc234f2b1450f4361c936f1bc5c67bb3a950085665dcc11b60936cd6d7c896e88f0c42d6e9c46bc6e1e5246d21c524b88c262f8adb6bf1ff395eb864993510f5fa998c8a31db932ed1b6a2f5d0850c2e096f0560c8bba87123047122b43a642505dd1c735fed7a5d8ce853b))
(pk 9 39 0x9fb7b2ea3d71f54848b8ea5c44daa280a036fb08f718ac160b93c875d8cc57d46b4d155dafd91b5ea109e760b832654514c2f37407294a29dbc3c6b472d43b6bcfc6d58ced9627eab1e99b9d2743478c3b6a016e52e7f9f849da8a279514ed5ed85e3032043a56aa29004fc56c6d5685856c8fded59622cdd355934eebd80bba2205a39aafd4ec22e1c8c1d84cd275f0aa3f14b5516a1235f8ed4f319d596dcea3fa19d876f94062afec3bf50eceb766322816234df78534ba29964f14ac816ca1e90c74d426af83ab9870fda59152c16be6f0328eb96bdc3c54eced49a85361516072680dbeaa2f810bbd576c7478157b70d6af7bce2993793516072780dbf8ccb33591ea4ece076a6b8a6e90b6d4ec5c848c5be4d4b150a072990c57dba2c8ee77bc42d2fea2fb31afdac9f3426ed4ae35328eb0aab66782610162e0ba2bd5651e934bb5feb85a92cb5e2d8e02fb6a9c51ee703e5410f854a2a9a0a945fda5c528ff5c288daa534782ebcca29a5cec18ee7daa1fee099c344b8d7a2b0e22530fdfd4432075ece9da9d80973dd3a81454acb511dae8f0768d42d6c7adab7ca68fcd6399a4e821df5076759e13))
(br 173
(br 134
(pk 7 29 0xc681eb9019cc2b820e0d3ec06b1c1c08c2d363636eb82161cf95ac3f908aa3c34cfc1c1ad53ed87018a94ccd3cbaffe350068f07f1a492909f64b3317eeb808fc54281f1fc98fb7f13eed921441a140fe33f81bfccc547ea1371558c0ed3671fc063fa4c5592731f80853d03e020133a27d411cc1ffd8d587018da909fddc662b61415097cfe55a5)
(pk 9 30 0x168b58e3d4f774ba35ef65a8735b8ccb38a4cfe6d8342b7c3b0702a698d7601b2c1a4d03b38b62c67f50e2c6773b0586b5a3b820de89969099cba02731fbfc0e7f4149bd63cc6b9d313c0e0563bdbe45fdf3f89eeec2ff663f80c6701ad0df4cbd9a9b67387c4f774799b7ca9842b8c5b45d90fc0e03b9caac6358e6f78da2b60310e3d1a855adf4f0d684046b820fd3c07a63b82cfe03fd207ff144ee03bc8f5be03a7b25acb92aa116d4ab41887756c9abe01c7da92eec96b07d683756c41b7df2a53f8d477413ecbeb901106a49fef6cc7bd65fb3b83bfdbe5ec2972767ca0d5293f8d02c6d1b6bafd2084c680e7ebae898a8163d02d286eae501a10b7a02ff3303c41be42783bb9fe428f2e4965a2fb58fc36f1ca40a190268b3a7254a47f39f20844f352e59276050d9307e6745267fbb2b))
(br 109
(pk 0 0 0x0)
(br 185
(pk 9 27 0x56bb5a5eece13e984a4de11fbd36d557c63e106c2f7eb63d1f50c32fde47a4eabfe15bc87e5b0a02c9cd6f55996793885358b6f7f3b7ceebd8f517aa07e56b45f93950157ed6d77ce3502d947b5409a2cbf040a0565a68bf3de56bd90574ee0db0b071a70f0349c545f36c717ae53672aed171e194fad0370a57d3f1eb4eef7aa8b4cf82bb3349dac5db23dcd104a372e76fb86375af5809f60b07e592a665ab5b5ec96736a9dc051e031b9064eb4fb02d5cc23cbdef92f8b6576ad9478be545aaa935945549c6685823d596faec9ace2fd7b158abfc290caef79951693b0d08572aa539bd6653ed846e66338fdc15ad6d843e1999d1ed6d423715cd0a03ea5d910aabd6e80bba3d0561f01154599d697dea5550e99049320d16b68bc91feecee5d9b9adff84d5adeb215e98be54335c4fd640ab3446af5774f5442f5c5b76d30c8d65a1bc5e12f671673b)
(pk 9 27 0x2a0b8f9b6775c9fc6fddd90144181426d3595ecd4cb284a9fcecbbaaf2ec1337104ecac3f93eec06df4f8297c6f266f57653cd13e156a16bfe93e9639762d0262da2cee573b2690c1dad38e1258dc320aa0984b4095c9f761d853c8f53e510c9bcbe5ab1cdb43c0a059c41901b7d26ce106ed099c4ae77669d8ad3eb26ff5c01b1b4deac96faf6e3e770645b350515bfd98190026f5292d44e26e7b45b268b54c567f0af5e7dd20590c5b76825537abe6d55f9c141b4d938c9f27ace115a84d40fc17ecbe0515c9977d2338645f0255183bf27d4d6d45a09749fa16aac061ba7c3750ef5050f0dd85b614efcfc9fd30d7f62fc7e15fe2b69aec32670dc07f2550de4d69fcef2737a2e8ce5d93be4ab8c0a5649eece7653ec7e29a68caae823ac2a97f2702cfedf379b86e8fc93e34849b3e8b31dd816080605b7e4c66dd9582a1f0addada0c8564e6537b1abad07a1bc9daadadcfa2d0456575dd0bd47f37adbd9411ffa419d38f))))))))
(br 156
(br 143
(br 186
(pk 9 29 0x26535db638b876ed055c049e8981c01f14619b7896789a7ac23af98d7ce3ae30e93d3a9b8d6665ed1b0ec6e707213cf1d41e378de6e438d5583b3de75260c0c2b675b9c0672234f0c3e6eac927b0e82bb7387cac1f299c0e3d80a6d99968f50ba848f5db15616326c58672f3f9b6ea942676889843e030950a652e4f0ae4667096f8f9f2ec74f307db778b09da9b019c576072b03e1703823ec91ea5c04870f5188e85a1c178b0f6f3c63aa7d9004d45af65d474342ee2e08aebb170b6abfc90f50c7a7c3cc7ae57b611e9da21d526b0e8bb7976828c9fe739fb6159106a583aeac776c527111093ad1e4b330b8aeed8873981ccc074d0933b1c45bc3de703d734e231d2792b1e676784b1d32ed8e536c60f9c49e073e6088f6f788876793c241f0bf3c9c1d4dc7a6ae7235ba7592ced4cbb648fd09cf1e8bd580a79cf46a995fbba3a03f0c5c0f45b3c24138536653c6ec1a5baf243c45653ef345)
(br 87
(pk 7 28 0x339ed8cdfeebd80c4df9626cc94f9e33cd82f7ec91371c2b7263c9c9e4502e753780d1ece1a26995b5c20680c0585838079c3f625d2bf1b81e0083f88bb194f9f5274661479d4aee78207e8c1c24835eb1ae4b013f80d3ea73aa424d335281e4f152b0ea741a070970d3e3715587c575ed9e9f3315dd96e9a565059e0d239195dce3d4784917cc0d2aa84ebab)
(br 96
(pk 8 36 0x99462e4770daf7a809a4eb45ac92ced4ba26a11167a7d1e0246fe6ae93b9d7c8f6349d98ce1f36c7883e11e2ce0717caceb4d23ee5362835085d16c7478499c9eb949dd41195a3c1cce9b8203fe6174591cf557411bc779d9e4f350d6ec8f0bb9c6a029b00f9a2854029b4e10e1ae5ecacccae6d8e4074f5f61d3211a2a6afc4d35050e8cf59e5eee4332b01d7d83117af84394cafd8c2eceb215bcd72c39d6bf33bde8b52b0c119b48f1071b83e7f4159679a4088b4e9b057e6ea239382f77b705f8f4b95ada553ab0aca85ef5c91cf680a2d37ab)
(pk 9 29 0xe7228d715a689a0e0adeecbe673fbd364719bddbc3483bdf8c472727aece7030aeaa358cc69f7bb231e848ba653605f6ea13b6c9f45719bfae58ebea736e8e0f8553e9d4aeb97f4d1bcfa9b539d49a561d7dc8f08376509823a86737afaaa5c00d9d7d5c5745b28be6545ed56427cc3d0d0dbaf9ed6d4cb5cbde2fb79cde2124f4146a701f38545f460d9389e663ed7fe223990959450bf67b363a2fcc8ce6b926a4e4b24e1a0ffb049bc9e8f26835ce6a0bb865f05741757f79835ce89b3c3abeca1cefedb8be2ec6aaf79cd183740c33f5d3c460d2f890ae2bb79e5c363554592c5babe8aa749d049a0d27b38e7032beb2ca6db08cec75da1376a2d8c5fdb88e6433aa91c56e7032798ccbbdf3e199c336ce91a5cf28f378df2710e1745aa9d5ef3992d84242b0d268395ddbf370c75bb6a0deb93f1e35b391d6d59459b7c621c24f2f7a5c65173cd07088b750d08e9b4e3acd8e932badd80fce7391efa74cfa5ccec60d26aed32f79e4251ed47527a262a07a65c32ec0de6bf03848eb9cde67236bcd6d70e70265643dc3148f40e22694d9c5727591d5576797bd65163550b0834ebab))))
(br 146
(pk 7 35 0x66aafe04d8ea93c81f2235c05457e7e124d6cf0eb28d6b271331e51b86571ea7cca4fc78901e3bb2d38ff074f1e7081ddb8dfcc3f9d6576d085874ca4dbd27dae971ed0fd4e35de2f755634548d340380ae51db32a3e6a14bada4d36d7e931d6729af80f8ce7177bc3baa9dbe46af5cb5760d)
(br 145
(pk 8 30 0x5d8567f0ff76de22a933918bb351ef1968d402eae97bd769f4dd6f0ac589285c408ddea4426f15a135499cfe46768ea86c9d99b1dce0deaafe7567b1af8bfdb1dce75f6d4b5e4294703ea37ec87a84ed76f9cce655f6d5ebb3cc62adb8d734b1def328d44be5765aae4266f6d58eed9e5ebfb815e71daec48adee22cf8f38f8095c574b3b5099e5db5db86b2fd99cb9761a0526da84eebf35a5def3f33f3b3d76e1969d5ef04e716bb9e809bdceab5d9ea15da2ce2c74ba3cf2e72b9cecc7a0d53)
(br 154
(pk 7 27 0x5d9a56eb1c1baa271508eecfee9ed283691f8acbb0fc9c3b95419398fe4e69de80f959bc7e7df7838c9c5c6f2b24e9e49e858e49e08d36450eb74a17d5383cbb9b0a9abd5d449dbc041d8c662a0faf927e717f2753338ef324d23)
(br 166
(pk 6 26 0x2d0f65fa2eecc6bc9c678469f7a9249df633a55ec06670acfc93dc82e043ac2937bc066f33fb92dd4bb3b23238349ae7)
(pk 9 43 0x2b03c9c3fd95a458fff8a8eaec7a02b4e94f6c58e3f7725835bc1f338ece205cecdefb4039fe554572fdbbbc4de4b1faee4ea55ec06077e46583b3d7eb947a42058fe4e22931bb258c081f944ad6977fe153593bed5292c760ff480ecc2d7fd8a8de96fe7d3f7da0f937ef2ee940f5b5726b649f2ee51651bcd46f7305c163b83a7d1177f93fff98ce4cf3f60fdd9ad924b58b1a638136eda8697e5c87fd20205b78feb11fc89f39ec6a88d4726e6783c9d85a4ce05c544bff1b8fcce2c8bb78cf3e3be78ee464e691d81b2633bb4f0dc06c9c05acddb494e3a0e259d8ee66de06b3fbba834b18791add9ddbc695dac7cff9327ad7171a41e7bd77d23baf80f842aa5332581cbe8f1f87cf90d0359e4e3b5ca9dd4491c01ff7ee29238ec49b3a4ef7a6dfe07238fcb45a7d3dc1ddc8f7f91c554b03c439969b2d4dd02c0ef73b6f9904d8fe4e65ba6ed85bddd47a670191c04be995324e0f85f938399c24cf9c08f21d8f26a55cae1a5e65760794c1a2b516f612f8dd423d332eddceab3ab07df38f4caf709ede935bdb5d9f5eaf92a91cee2ac2794599a841ab28cf5c5f3b4d))))))
(br 171
(br 151
(pk 7 33 0xaad7a3c7d8acdedebfd375447b7b80c6edeeaf157b24d6deaca8813971865adab5e7694805c7a99cf2639e5db52a9e88dc4e7664b9d81f9a2d9e45aca0aac3cd7d410ccaa04ce64f467694ceb10e472d49ac8b7ea1dbdc7edf52bb9add086f6fcb9785561bab08973b9912e77822da3d425345)
(br 145
(br 154
(br 143
(pk 8 23 0x1aa4d453edfb14acaa5ea2a5ecac1c25fb47afc96155ad84edc3beafda28240b3c07662a358ad346df1b7dead239989eb64fc4533650181f189b80f043f0106ef1232a030fc0ebc45b94394b95d6fda4e66655939b39aa66a580823e310dbf960ee342b6d80fa44636fe5f74232d2d6c033d3788dcca8aa7f0aa1ec181c52cb3288a38b6c04cc35d9c7a6f34a691e1d3f509b6073293402cf320afb704370adad77f153b68a3d399ad64db5088baa317dad)
(pk 9 30 0x49d8cfc0f258e749ce2c6d53fd79277dafcd2028c54ccd65d2689b9ea96d43940331fbd49c8780f6f23c5e6e909dd3229398860cbf2bfa2603038fb462af33f0b11b5a0866ee723f985b3a215db82b1e3b959164e228866ec1b7c52a2826ddf927228fecd04d6c747c2b49c9682de75698cb4cd2735a8aa7c4ce26a4e663e950dbe3553db6736e1f5cac6150d2ffdb6ab37a4ebd94409981ced8f62603b98547ece6f43eb43dac65a2a73b36f808730ebd11fcab66df37b66adca228383e76d9d188cf231a1923de4ce42c0f6be7cbadb955b635e8a5e6783ff52ad6ce27dae53331a2f5ec04eeb869f7f33c8d7bd56c547c512ac66644668ce359e0792d9d6854316356a68db98e331839d12228ba6649cadbebf1892cedbc43fbee7ceefda2ad7ac269189249019a56bafc57aa6765))
(br 146
(pk 0 0 0x0)
(br 163
(pk 7 24 0x44741d49d54795a2f0105b0a7952ae935eac62486bf638cf6f736085a6e7da94ac37f7198f7cf4149d7ea38d639e5fe38a18565ec6dbf89cf4215b79770b75d0a7d9ab7555b16d8cad7095f8dc395b7028464552b011ed68e274d5a163204cb6b4b6c39bed7cb44cfe566612cf1c8634ad6b0dcb6e90b7d6e83942ca5ba5bce7be3aca0b1b0c5a3312f777)
(pk 9 26 0x33ccf7f35b7abf08cd67edebf663888bd6b5461ef81e562df50ad8edf115a7e9901bd61bd337f0518ad7d8b7542f169d6f58d25bd6d503a64061f35bfe080edba0b7adf4d1687e6f2bc6158b4e22b3301935be76b0cdc1588e0b0c098bdbdf10ac8c160f706881f01caadf1e9746e05af63933d7b6fa5852316ebdea2dc6c7120933cc31b8cf7f30c8a8568c3d56d4a1f5235bac77fb482a47b66759ed1ae995b462bf593f30bd5358f53e334d635aee1f828c337cdd6bfcd6127751349539d9c6347254662d1f95597f0fd2c3d8392480a66e77f03c963fdc8e5874c9aed716bad153f855fb71ca1fcaf887d121ca4b048535c7d84666fe3d5a56634b5ce9d64b03d445646110af1596a9b80c2a46ee76c543fad22a26b31a242488fc5aa03bb87feaf592c070a03cf09f2ad68f44c6e2261996d881c8c1406b5d65e2ce32daf54b18cddcd60331a6e0a5d33bc77b27))))
(br 143
(br 154
(pk 8 26 0x3f6b3a522aa901ae93d9e9388a9676d7283ce61d658e76bacbd61caf6bf1371b343abf3d36de28c4df56d4634025d3899f1a0ef8566d99c2bc6a680cc7b549ccc6fedfd41c03a6add5903df418db83aafec4d63df065873aedd9ec2c06bda08dd6bafdaa466d93db519c1da411e3e71ca17299d54cfd5196ccd229117d455349ebf1fdf64cf39cce21256bb6aca36e0e2a29415f93d6b99db57d0d53f0773a09daa70ce7fbe33a68dd64cade1ccfcc40dc31013f2a34b3417f25afc06670389a4f460de3ed7023e078c5af2eaa5ad8f5bcbf3fb06033481c9e9901730f64e1d69a8203337881ebf6493c60d34fe6e560db2b1578d64a2ad)
(pk 8 33 0x3aa68e39aa1556c5b0176db6c65060f88c6b656b79e3cf7173b53236e5c174cb58ebbe1567d944d50be8bdad6f176c8119f74d5fb7c43b19026a13a39c634fd34ad32bf3980cca02df5907239140f8db95af614e2509d2791cc65145d229c49e2dcc8b4a13bce228ac1c2db36c9eed57edbe0fa71acdedf2daeac72789bdb0ed9634f91b48aa3a29135eeea453e9bc43941b1a7c8cdbc208f01a5dc33b47b332288721ea1506db82664efb9b65aedb191cde35e691b398d11e3d6162af35acb0e21cd20f91a5c2ea138bb6cd5a36ce4a9f53203039cea77bbd406076533c9c4b11ebf0c8dbdbb0b32c5b1e9e83f737a64d26204ba598fbe6823e506287336f647389f447ce2b632070266735914052710e76a642e651d7ac1))
(br 140
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 170
(pk 8 30 0x26e853fc060addc7f6dd328a03e9357190a4294c7fa283c0ade3ab5728fe9903c8e15bb9bc3d3a9a13d745a0caaf6035a4cb7927b95281f262a8791d36c9e392a8f196842b5063ec06b903c45856af555a65ae5750fea7378e5db3301b5ebd91d7e2d790a4b527993b952794ed73b8eb1945238a454ea6da3cde3ba4e1f4f8b5f66b02b324ea0c72bf5294cfc2b0745b4dd37ba6669db716b6d4a07af6035ffec6323d2b1fafd7b7f92ccc17345a0b0166c515329f050700e9aae0051203555ecaf3202073ad394d9a93816f16700c9576ce24f2e8ba859bcca2983c632b7fc6b3f159d45ddb8b4ed381616c8aa0c07d3598aa655701f02c0f4f859adaef8939581d26225326809982e30ec1)
(br 119
(pk 6 32 0x26bdc26eef809c5977c5eb5c4d3f63509a6ea84e9beba14df5723875f4b6bca2bfc0f1743e69019d69c0b5936d9a3b5fb19bd0527)
(br 115
(pk 9 29 0xca3d49a7199017ee2b1abc370f1590f16cbada8229af27100a387603ee3d450890cdeff3ed98297f9c664cb054caaa8b841d8a99557f67b7dd42edb1deaa56aaf67d80ae5426471fbfda4fd833fd9cd6dcff793d38cb6b94f9a6182148ff3d115510c9e6dbf665bddd493b3032561e9fe8bdb05e08471927cd07d9e9d73c56cdb0bb1a7d04e6fe6a82c05a9c48ea0e50b35db6321ee18a5849a2a02994b9d8bb520caff0664e45194d7ee789f8abc2bb2bdb5b115358cd3888169f6136d05e4e9039e5323b4f9b6c682deb40a89a269fa29d9c474a28763a55689ecce92b16c9e9c93f6ce97da7c7f0936d3e4c9d8e80d7e3fa787c45071542aad093e8ae9c8a2e6f0fc16c6ae0393f6e1d3dc2af74516e914ae035af5b2a94fb04a69ee0e7b915987ef702f50194521e11d63b270a93584765622e3d383b996f6336d3e5382db72f)
(pk 9 32 0xc75aaa2d3f7758daa5d328c7c9e6b649cd4ac254cca0cce22b20726b785c175bc9e04d9a2dacb7b322784acef89e0f60c4fe9309cb3c4d0776c9971014ba21d9a072d99269d1c4dec7670464ca74b443bb6a115b219e4552e81ea507d8ca6eb5b1d3e8875080a7a5b019651fe94d6f2d50f48a6af601ceccaa46f4f53c4d67451e53269337fb0b1fcd33754a6ddf493a2679384d05114ebd445c2fdbfaf6d5148e40e05959d69c7f132ca788ead6aa68e4ce938d2de15ba8b4161d0727b1ab842c7b22db85dbd51f70d214214b81e6211559940e7d21e57238e9c5544d5d991ca3cdb02cedb5071f577127b1c18c82da0c5b5c42653ac73b5fc0f7bbf626838db84bc40efd829af7ced63e15499c07a7a29ee2b34809d80f7e50eea83b2d4f7fb7857273ad39b6612282db52f02b0c1)))))))))
(br 180
(br 163
(br 134
(br 115
(pk 5 17 0x58f95013f9f544e6b940ebf788040c0ffec0f893df181ff58fb7f8e5079cbf67b3)
(br 175
(pk 5 16 0x292885654dd76737f94efcbb63f98e1f9b0d68166c443f95a71fd99e6964841d4a0d)
(pk 9 31 0xb5762b5247c950d249018c30115953a6eb8721f3fefd4901ad25841d438541ef97d855f38cb5fd603f77ee1583ef96e196ab2820302dee3fddc84baeccbb3a56adaf59cccd212a95615278b79c0b417b81a0632cab2599dc80a5577427da88688be596a8205bdc0dd6d50e5a3ec1af70265bd6157345bfc55994f10f5fd75deb25849cdff7666248f73506dca0ad76b4558167e29c171add94cc311775692cbbbae2e850ad08ba1a25969948582b9cc3a870080d994e0d1b84a2d2615175dc845de0d8d5f8f5dd0286bdc0d618c33f32999d0b4d65407f26d005dd8dc1f41169f95bd60af73980b079212d788197750e15be504b9eeb99fec145737653388ffa4062b5083eb41af5cccbc279ad284982d0833ce908e465008511a730d6415f3bfc7b38bbaf73c4a9d0bf5b37a0d648eac803e759619a8c38b3c6ecce6c220553485f2db9958e82bb15bf63f02cbb2180c141a07cac61df886ca2f373e41f390a6821f03eb5cfdee7d0e851ca888b1cdee35299e1a1dbb7f7f80b2e8a7454afd92dfef916816f91fbf81f8227cc1ff982bba8b63b18963a1a32c5c4fff333f6240f07)))
(br 169
(pk 5 11 0x3cf9d677c7ef3f705da5ab12e9c0e2a4d63)
(br 145
(pk 8 29 0xb2433788b1cd6ce5199642a98a6ba3c83f767bbb81449ee2987e2cf7aef6e04c713dcd71825ce0e2d551b6535dd089666e75d866f97d806b5fb7ac66cb5ec04f5cdc099ebc12b3decf4d0cece305a5665421632ce5639cb1aa872078b1c4db9bb6c0a3f029b86edb2a114fb1e842cad11f5c3735774d6c763204d16055d1b7b702f0c5dbae63205c69ebad36c55674590b8c5a0a720e85a11ebb7cd4faee998ea8707eec30dc2b64098b2f237ecfbddbe5dd6f53e371c82fbd8cb316db83768486ccc76d3ddbeb682dc8c3fb45d03a89ddac6192d1643cdb6f4ccb177505429f1feec6e43cf27f1c1aff096906f37bb1d7c90ca6772ec49efb25c9c82488b609d8e75a0b)
(br 158
(pk 0 0 0x0)
(br 102
(pk 7 25 0x38ae889cd94221cccaa55ebb19c4b529cfa08ba393bce4d6183dfecaad76339ae44b715cbbe9ba3f2d6780d7e058fecfdc17de8542ea71f8eafd93649f6f0682d0fae532c9eda8872a85cb583472b6dd37a858ce71d9f2cfb93e7e150ad9115c9ce7e823537ef86a19aebc4b4ea6b0cad26ff)
(br 166
(pk 5 17 0x1ee0133dff7b439a82ebecef3af6596f0ffd6059ef132cbb9cf4e15d09ef2632ef5fe4d)
(br 174
(pk 6 13 0x22bb37962a12d46ec30f666de889c46b1a9b717298e23d96a551fdb586fa0c87b7a6da423d8fecb481d27ee0166a4de7)
(br 94
(pk 7 33 0x1afbba5adad77ae5a8a4b5ad64fe3ec35df375fb0cdecf00f240fa9848f7bb14c16c76f848b865ead6e869dcdf4d0dd42ca6fef5260a95d381c60df6499f81c6e4de73dd4e50a9f56c95fb37f9ee05a9ccaa2bf29848dc0fe0b5a3f2b2990d4e4d33bb3bbfc1a7416b0dab63bfb0b3580d26b681cee0d69)
(pk 9 26 0xa4eac1f026071fb0c78b0dab0388a8a26776f90f357421506b7d92c69fd44ee1f0c3a16d8b5f7cee3f03a8d90eef41d7fbb3a64c3d81d767125b258edf33513bb56dea4e9df61d0aafd86b9399dd44a61f6acd496033307fd5ac93586898b26a8586ad592c1a776b37ce83f0f82626cdd38bec618df1d14ecae4efef513537c76856d259bfab1ef3a09b486bbd06ab3dad5e294dd351d2d37934febf619c5795266ac4b058ed381fdce77ca9d4277343aef57fe1b856ca853e65039bc7fbbbd81d5a567beadd269055ae9d4a43cdb6f4969303bfd541a80cead76756fde712dd38a876ebff70fb42f418573741a6534394ec844e9ee52c36f45ba7ba69ab0b21ede8ab484aa21c865de9172eeb0c287dd3756586290aeab655d583e6574b7a791d6d9bc1a9baecfede88a4c51ffa0cbbe3ede8ee9e510add9f2997e454527ee2ab13d74de3aff6fad3574a26839de2c5a6f87dbf8b1c4565a7db2358adcfb8b594696f2e5354e1593ca45abd2db56b60332def4dd616291582c61e35fe07ef60d01f65bb9bf4a0dd69954e5a817ce0717)))))))))
(pk 9 33 0x36e8be2020f8e4076dd8e5a8e899458b7bce2ba2e3c45d0cf137416196a88b4ed9e9f0efdc441132cdb2a27fb94d3e2d550ec2ccb1dbeb27bc43ae51ecadbd76713ca891542387a2bdd32934b9434576f781e5b075670c7c8bac80a8aeb7af78e8ecb5044822d08c33f4cbde0cbb6f5caa9f0929a19e8f3ce02af3561fbc8a7966798e71802b4f1d59787f9775704deee093102c7cbe836360d8653511cbdd047a2f3b91c9c3f3324c756b808359edb969964b027ee3b94c533bad331193877436f9681dee1f24c179c5a5614a4e6f0512fdc160b9f70a6973cc9dc483f2dd5a04c25277ca85db3d1dc870bd41887aeb864f113eb7a051d82390b81cd68a1bf26b5d76c73f6863b83c1a7d7ca2887ef6f504555d0e2821664822b2216f39e8ee21be41abbff155b4ff423ba0fb9ef06bfd762f03d44ee6682deb3ab2c8de356547e5a1207d9149bee26fc100f1d149c5925ebdbbce5993fbc3a9a0ad9357be4573bba71a13566f5576d86154badeeda0b8f885a6e80c879f6ee4d158eaec86157874253593ba7))
(br 163
(br 120
(pk 6 24 0x1bdf26e170566e6a5361d8d4d91615b682bf9431319f88de241c85e73df7cb6b485d5adf57618c3072ef7aa20dcdef75af13b37d9dfe93)
(br 145
(pk 8 22 0xf7bb29bfdbea56a84808b6b49bd00896870f6193b32c03354ec166f435eadf5a45b30179a3adb643299d8761f0abc8f4b50fe4e2838b0fd98192f009680c9d953dd99aaf7643b0ffbd1b6ecac3b0a676b4e2ff14aa7275edbe3f9581cab5e2ff71f3fe90dd6536a538a85be2b165efbd93824161435ade700f1d8d7b76f89739741f50b3ce47bad71f3c9bc8b6f96a89a94e2bd9a86a0d7dc5363ef5bd6c835f7c2daa6f87a6e7f7da1aedcf735b32b1682b7ca6cf39b394d22837cfb9acfecb056b5b73c46bee6f3f3dcf7350d4abc12d63ada4f10c834de2d2adba1aaeb6fef029c3da40a720d1ad0b9d861f856a1678ece5bef707)
(pk 8 21 0xac0fce370fc0aec0b00ec32b835beb4bb1bac8ac0ecc092559c2b6d812586d21fc666b196cfbeb914867737e1f8b42ed2f59ec1b766685db6f903fb8d516bd8a586bb73a4c86dbbde224f9581cdb7fb78df1499d86551867da89c7b3c27b0c491e6e179f592c85c354275b7aff499b614b5c297ecef5b6a2b2a5a551f81ea1144ac721cb597ffe0780c4920b5293e931567e70362c1a9536efe7ae3d423f15655616d23fb319a88b6fce6f100da424697f24d45eeb97ad85a92433993c6a0fbfca8aeec06f383c9c690499c727f05e7458721af7016f9556e8ac0e57332f0d666072ec9ffe34e48ff9e5d97c9dea3f0fe0b2b00bf7337bc48095ddc154f604ee0feec27ddaa5195ba57053b)))
(pk 8 29 0x829fbfdbe8f331ebde2ab5cd2072f3a5dcba37974888a1f158e42e7888e3cde1239359da339519b8c5e6436f4452f3bf3aca4e05bdc8b11bdcba31f4581e3cd215f78ec0f1ea89dc0bcd0cd18ac527f3b4b54f3dd16ce1196a29039a4e71ab6a158627a9829e77ca65b55064d015122d9c0a8b8c56586990394c85a2dbd5133c78ec5e777b868013b3d745115dc2a14e2971a9adc787732662b7b8f7c33ca843f2836b62b1559379eb8f8f7314c99d64352714f9cba4f6685d68479a33c78a5c31d2d9f)))))))),
(br 114
(br 140
(br 165
(br 135
(pk 8 32 0x18dcec70e83757b5596a2bad71b558f6fdb331949f6c69ccca43052afce8b0d73309231ba7d4a2adfb3bcfb32a2c87ea11feb9d685cc39cf0835147c9b8557d8d39a136aae57900f5ca46fe44c722eb63068a7903f32145a8e18e243ec39cdaa3f9997d26c1dcac698e262d50c7f9b0dc2ba413331e47afcf7bfbe5b1ef661d960547a582a55b546ba94d674a990d262ff1850108b86a5e6f61c7f9923d2c161d02d87111f2f39cdaacbfd6c7f758a4ae11f57e85d160547ad0248f1e96c75d9af2dbdb34fcf90ddf26f0691c6b9de66bb479cefcff991797d873f9ac5536fd03)
(pk 9 32 0x1eef34a2718e98e5ea76b6f783514c63a9363ab916967bd4eeb04510a9cb4194fc7823eb2d47a30b8fdc9a3806949751e225078cfb16c7d9eca7c2552d23d8f98ea74304a9c1a4617258500fa7997f31a64ae46c2c15bc2779b542dc5fc6999fc49ac0f17fcc541f234dbdef9011f53ad3e357e35dfac9b357578b60d6682e28cf554e4b459977b0b7c6228923b060af723fd0fc128a73648dc8d1ef3e714e53fbb18fb73a2e94e75b94ffe9b30e7e0ff15ef1b9d644757bad09a2c522d835fb66bdc4654e6312742fb5f4e229b4fcc92dfc75789627154ac68ddd2c99339b0b2658a450a478dd181f1f8dd9a0d61647f2d509dfb9e314d7634c74bb0b3ac27798bcef064da62adc866f03c8ee702d385cd6ff4998fddf2d552b0ec90584f87c47f48e5b9cc52e764816377bb1a6fbf0dc0b3982b9cdec2daa658193618cda77bddfb3ecc5932582a94fc31f3e64243e46174bbfb9c0f267e44bf3649ccf7b18be6d08e7eeb774141f0bbdd2ebb60efc4b3726f1a3fe65368b7397c8e73628188abffd53))
(br 102
(pk 9 36 0x59c57ab1d425f1ecc5615a23d7855fbc46a603e9931a22e1ca5a27e7bcbca5a352f9de65a951b24a2c92d6d48b364db0f28b993785e2a84679fdb40d3718d79c77fe3175c20cdd3ec3a6f140c4d837180fcc96592f6c3e739c4697df8c35f9145c634a65a351d3cc49191a932197b6178a9b28e1c2adfc2f8c7cbaf0ddc417b217ec3796962fcd0c35f25b140d5a9932bdede18d6974ed4b8e9e58f6a159234f2c732af96a9b4c9fd8361378fdf44b17450f3ada7ca936347ec77f5f37bfd36c5a70752e5130b379f2896a9927718b62fe394441b0f119f28b6a535b3488eb371c63c35d68270e38fef153217539f6037fafcfa4b058f36136f18e205a5c24db79b8693487d677ac9159266735b7187be8e3d78fb5a5ed92fdb2c55b063251bccdb60dc34848a931b9fe29463c060ee2b78061a06bea6d324b0bafd4e2702acf276e12f14bef210d96167bde4459b2fd87bfce6b6a8719458d92509ada76a8486f516def95e3c8bb7a01e4ab9945a25eb45a060d3e94734a2c29b25c4bd52121b14d7e6d79bc96a7fd)
(br 95
(pk 9 35 0x2184e3d9963502ce764de17314c5d5f796b35e65ab6c32299baf571e79bce11a77e70d314fcc5c230c1a8e2f6d507ddd76a3e934f8ab1beb1b8cdfdf297c506a55e698ab4f5c78279cc5433d6a617a5d42551a97cb56d32daac6a341a7986effc5153bccb4db985f116397916fc79afb798a1f2e2a92773579e655b55fe0b0b87e05a4df2c66891f99a4e8a3c6e271640bf5be4ae665a77219cdcebf068544e17711ddeb5f83e8b0b8cbff7cb1bb9d9a53234f5868668afe05b0f1ce8f3f9b90c376f3e9e45ff37bc3f3fe29de6665b0f1965fe1eb36a29ad26bdb5b4b978b65a1dcbca37f9e6f6683422fad792c8ffa235fa6ae287e277b4771b49671330419e4cab22beb25a3ca69331a7d83e6353aecf7f319b7145f7d239458c34772fa958d0692fcc7f9b5f85dea0b6fd926b6b6d7afa858ce24763acb1a797bcca431ab0bccdea56199e61e0d07ff47773f7)
(br 170
(pk 6 15 0x618c3f33faf9dc5e3e869ed0f8c3779bc3cbed381f30e943e8fef2bea14790c8ea52b94199a8d38ebdef61)
(br 81
(pk 8 33 0x5e2d9f77acf72f2bb1c884aa473154e2db2477ffe8ed618fe9930d7b16d64ed5095c8e2f53babf34618b98c8abe112f8bf8af59fb848ec7f331a3d2e3a171f910bd68d14a329b6297a8b6f3478eabbfd7cfd47639c4fdf7b1ebc2baf88f4ab2f69642c95744c5bdaed6a942ff78740ca6618575aaee9cbb7edf92c0b1bb1c2e27971e68b75eff7bea86eb22df70ba9c73457f92d4a1a7985eae15f5e3bbcb2b889f8ab67cbf361d3e469de20ce20973c6cd30c67aa534c87f2622ffa6c96031be298c340963aec44a78c96cd3aced4999987ee17d9238c317351864532a7d26f5c2e4b36c063702ced38ad23aed8ebf5716d08894c43bb68b66a3dfa0930f19fb8417f731fcdef7d)
(pk 8 28 0x18a8a1453693f72be2afc62f4bfd7ea29f4c88bb8276f3dc5c2f09ff4572f889bfcc15fbabeb2bd9bc06fd618ae74ebd1a0ef8a2f47a7cb502fdf082bee1386ad3342f16225e67305ecc8612f9117cdfffa6f0fcef7fa9ad068dcfe1dea23bb33a455fcd70921c5ded502c24fec3c53f591f261ab98fe6ebd9763fbbc0f146161fdeceb30f069bc448d399dafd5ac3c662812fb35cc37e99817ee572d4de75bd40662b98a2ae05ea8ddfe7b496b4138bbdeca092cfe835e637113345c178f3f9d2a67ea3584defa5916477bfe29dd7e19fbfe80d32f3315866aab98d17bf4a67f170fd1ab7f67b9fdea6596e4b1ff35aa8f14af6995101bfdafa7335ee0d02ceec21af4e468effd4718acd648ebfa5))))))
(br 135
(br 165
(br 146
(br 154
(pk 7 22 0x1e709b4679f9edb75cb6fcbe2f485921d5da47c0f3694c47d22d434c88c0f7ca7d3290b25c3fd27f0e61d32d6239b44c999327dcee903e8c5f7adf63ad6e7adafda98fd47d3f11b33df04b5fc66ee3b8cce1e39f065ea534c8d7fa368ffd210713235d89)
(br 174
(pk 7 18 0xfafea48feb70a4bcff8f3c8ab19cdb0ec186792352fb0643cfebf1ad8739897774b1a5f8de8436f981402d60b3a5e6a64f866d6040fff8884cc5bffada3b92908cff4c99b0240bfd4c2fe4df8257e14f909930cfe455fc0212bf8f99)
(pk 9 30 0x1fe4d323531d77f94869f3dad5e4927acfe2b4c9af7daabd4243119f7a79415ebd7ef96b57a795ef5a85209a4e2f1aeda8dabde3ecac4640b3b9269f6b3d8dab363ae4fa49016bf530a73efd1fe4dff32ca7bc99de8a51e5f3de747d8267970f17e38442fb7d01665682b0bfb2fc02a6772d54229ad3f3ba0907f3faf7d9af3ecc856cb1fcddf2c023f9582b3022fb675c675e64cdfe3c9d1ed8a557f94aab19d76358732df2cef2707f32bf5d8dc2bff0555cca6ceec6aec6ed61d0674d7850dedac3ca7ac994fa4c0b7fed54c35efb4c8dca6a101330a50bed298a3a534cbf5c349cfaa1f51ad3ea13344cf97fe7749daf159f48cfd33c70dca4fdf55da19870ef49763a7364df91b1af514fccf3125f84bb926fe232853326c39fceeff05867e6bf37d19c2638ac5ceb458a3f8487a3d8e333a17cca2cf57597c2b432646a059277d3ca99fa93a1087a2d1ec3dfa86ecf798d7950aed8e2f0407807a35350a2693359dc37170d)))
(br 155
(pk 6 17 0x19a26bf19ce841adc07f756d35ba47e1d6344ccf8e6ad1a4c05c6e9459ac5e24961d6ac0c3f2360d7e3a2d90c2e2f632b80dd2562dff)
(br 164
(pk 7 23 0xfe4b03e5586f42e95fb1a6f2fd4cfb02948ccd5e239b3497e4c9aebb3f11eb55c292b977af7b45573afd8595d1e7d9a4bfaa06ead270fbe7069de66fb4742e6b5d9a5362ae90304bb82f9febd1e0f954b493571d359bc2e03632b08ec6bf1bff9fc7789856da634601b9f5e635a92cbf232b39d8ce8cf262ab5ff69ce464648f7588fe7d5600df4fb0a2dfd91e5aae0b)
(pk 9 31 0x2c57183eff3331c0b7f198a6b78202cc9ff991b67fcc910560bc381ade632fa0bb8a671f3f94c6e1275bde4704fc37bb0fe4e2ec1b5ec2bf0fd063c03c0b8d028949c5cde82636ec960d23106c18bde69b47b395dab008b6ebc160322bc9b5a9cd9247890df099a8424e90ca26227794d1666471ef323ef6733b9f807ef08c17aa50b1cbefa938790f85028a9fb5bf3ae11f3ff6ada0147a32f96e2fe48da8bbf0f6091bad4f7a3c6bafff184e91e8cd61749c117c3f016ff26029f80b9f63afd18eee62fab84609045c1ee0b360c065623e2cf236afd92971b8b645b301eac06526a69964a8fb8fa5c2e22eaf2f80b6b416ac2b20c6a4fae835a4cbd60a05b3806668b508dc04ae9f47886898d45acf85c66446aefd3e0f639ecf7cb87b2d8e66b2dd035a71f4b85d9246665b8886f75d4cd5f48bcd7b384dd8035f29bcc1bdf9f3fe2b6f5134846bc93b86e5403171d25f6f41fbf7fa33fd6e237f3d7260b28515e1fe37d5113f84a4d36c9233bcb7e1edaad1ad999c2dd5de69b3bb98ea1749a264612e961d367f4c8ac2988f92497c0b2de3e7))))
(br 159
(br 146
(pk 8 27 0x2eb9a8932bd7478e8fc9747d92c9b962c3bf67325f24b2564b97bf6891e0a53e140990f442eaf16de6d7808d4befb0bf2fab1fd440b8235bb8fe51a51f63a8dab61c466a6b0e9acbca3e6fd8aa6c35776618c9d7f3cb4bb5e2fa3d68dac39b624dfcbc7f2b1946ec69abf67ae6c30c74be05fb4df98e63f775713e3d9b6f32f82d1e3f7edaaccad5a6d9c3d76dcf2ecb8fb566d9dc5b2d1a8257cce7b17aedfa1a7483a478cca5706bf69ff35b5fa8997d26b282ff53)
(pk 9 31 0x16ec60a24c8bb6121436edd27195dca31e37f4b1a74dbc4c939098749b580b5303f76c913ae3adb1eb7f4f995051992eda7e6451ed868757c0a992987e8d76937ae7960d45cb8445749cbadb20eb1e9702cb7b25f498da417f041e343e572d799b80805a64538c8f7a8fd7b3dbf6d5633652f68e1af362db1d760d4592de6d79680b391e0d2f9b6fd9980d04fdb1a999d326f35e0d47355a4e77018acd7a3829dcd1dc2a44c5e77b24a6bde37ae4bf6c46db23a2c2b270dc0c75bb0abb814aec8530a034f924b6e5ba2c8f324bad7980fbc152d013394e8a6d760d44df2461258a4c93faedebb6ff36c2f6495a5ff48f11dfc0df32c8dd5cea2d2b1f6699391ec1962e9230f66ec69249b6bb299ad920d09820361861e4828dd3eb68c367232bbfcb42526059a80a97b3ab))
(br 171
(pk 8 29 0x132eea4c86b405a26aff3bc5722a579951b34bd8e7d2387fa2539399a027d23a4e0ac73f0bc899d05211bb9c0ded8afbd6485c3f80b19ba3cdb1fa374b24b448fd9016f48ea1970a7355cbdd28aea6693bc3f2d0a298ff421a23d18d60853509b99ff856d62b8ddbc06591fe5d9a7ecd5137f82cc8f30d6761861ac8c3c6aed7b7ac73ea0a4cfec2e749c2e778299ce944b2636fd4dc7c53e72fc5ec078d50bcd085fec181e7f3741619651ef30c9459c5e3ac91fd9202733487e1903dfe2a671bc994286ea25f9cb2294999d23e6f28a848eb434fa76e26456f4ea83ab)
(br 174
(br 155
(pk 8 33 0xf58832fdeb824349ceb2c53ee744d6e85c1a030a9702ada2594923341bb4845b920f585669df6665764925503df2c97cb60c1a5a24510ba7f6e0c8bd8373835135b97b2a06b981483eb5f9ccac34b302b6a4c2184a7e88ad1805a305d43d890b319e4a260f9d732c1a6ce6091ae3a909cd920d0a09022265b810b0697249484a732bb39942f2a485cd2033e4cdb42b267523677f8ce82c2737a82473d2a0a6c55b39fde1d6764a265a0273a214f5d6c3afa4f8870518f29f3eadc2f5745)
(pk 8 30 0x1d15a2f782be449cd925966de90c6993b35fe22479b8c36702dfedc3e938322ac866e0166f9a8b288e69b0ab4538210cde260d523e0a661fff3fc6f926485fa43736a4c02849a38736dac03cdd130b8ad92ff3f829add2c309fbf0fb251e5d49ca5a2eeba50555e36a4c59a27d02d2749a99ad9aed05c0b2f0094bcf423305cdce9826b49bfc5ea1bb03ddf9986b06c85cb720815b4c3499fdfed202ed6058fb429397716b344bb16f1ae9299869334a6d9dd42c82d11730d7e5fe0ce6e19da8f7fa4c77e72ca1a5c5e674c889fc7425de1cc5ecede07d9a05f981f451157e177981622b0f7a889683eff0519c149dbd338dd9a61a3))
(br 183
(pk 8 34 0x20b34ae477fac8a52151f06a7dda4dd0a5c0fe48d57646c685c9f45b0ac9679c4546c2bb2dcd2033adadfe88c56bb10f0477b06d6e7e84c928e17ad524fd228b8a4a164afca609450d114a1b2ae350ad7f2f448be180cddc78411ffea852e8f99064aa0d338d406e1b0c2f208bb788dfcbf164b5466645525053e28724ef026e939a7cbfe760caa673b7f404c9bdb6e4ba7ca688da9086a4706c4c5268cc88ffcfd4ba6d832c56d068da02ff4857e9f032edce9f014101e34fe6fd582e17b7ac82c25c35079cfaa120a3a4e27e8a29daee94d8e570b9b8c3f304bb82878fddb0f38a4ae5f968f6035dd939dacbbc706bc7c1901638bcac375915c9c6b0a29febfcee7f75)
(br 175
(pk 3 2 0xdd6943ab)
(br 145
(pk 4 12 0xe7e747834228ab5eaa176cc349c748e67)
(br 178
(pk 6 26 0xd5bfd8e619341e683e6d85ff4cee1b0643d1e026549cf222b2b45ad5868dc0b3b4aef51a9ef3a77)
(br 186
(pk 9 26 0x5e1739c56533ee6b0689a429376d05bd648cd2f6bdcef5c1f06dda7cc3034dc06706e1b25fe66994f90f6ab1edbd3b40b1bb562a6a00fdaa17fb87dba77b5b4987b796d56f53518783388bf8b418f23f34bb1580db447f3978563d87b17b21b8bcc3014150a3d5cbb30c35d4738ddd414c36723d2e172baa964196f42f93230920b0cdb4cbb69747e11fef689959aea43deb9b6aaf1d6841976d3e76a5c2e1de2afd96e937f9cd6d0575bf948c25af70cc31e679388b7f9794ceb591bbd5bd76d3e6185d142b49dab41011ab0911de79336694496797aeed80b34326d85c065de5632d1ba41a065834fa85d4442f972fc3e5fa0964adad9b676a4cebab356aa6716e16f64326760c41a92759c4d24b01bfdab03f7ef52a8fd9a83325fac9f4569f6f5db36ced16c7b7ed2e465557fd)
(pk 8 29 0x2c9667e5e8a920319c10ad6c96bb7f964745e56738cb17fad2e8cbf15919f2a7db75d810f28a19104281523e8a7e1d37b2e4465415d91a7c475e0569132f2a1d58caaa5f97f45ce2f6b60c95425ffef115f4ff0d27c164ffa8f0873de49c7e741b640bfadb814bcfaa1284ab1e597eb49cfab75164ebba933faecfa6183e553c855758f068b6a14b915af11233713e3a909addb11094b91f39151e0b))))))))))
(br 134
(br 165
(pk 8 39 0xf5a7057fac6be78e94f92b95a633e9ffcf7733fe84c94e50ba7cfd3ff14254a693efe4226cdf2b9477166cc387771781e21af9fede3f0afa51ef33392c10619c864184ec72ea136b6eadb86106b712e9083ff3987733f9a4fe812eebe057f44a5839bbfeb35d38a2fe1c7effcdbcc0f04b7a3e643d63af37aa284ecd219bcbecc7e128c6fc68449975bbac2ccc107fa466715b0ea179a2bdd8d479befc7d6870ebf7dc96f34799c9f7bb1b7eea267153e4334bcc0f0bbd66f1f92deac69d41664afdee0602e4c6e0efe844d1706691f8da179923fa592cf634c2e77edda420783415e1da71b8453739bf6909a40ff30dc1660c4932d67da0d60d321bf9bf59ea75b40c259981e69f37ea329d8a756364cbea67e8485)
(br 116
(pk 8 37 0x7566a08b64706b9c0f2d69bf635df277d12dc7acef7cb156a57ab6a5b8d74871b3c2efa23730aeb61589ada796a88da63ab691c869617ec4f90ed121b35ce9f6792c8cfca24375fd2f8541637e340df32bec69d5bd50bf7348e43f3306a25d4585cd6cf638b6475906b0ec69688a3d9ae76a9ccea4b02dfb484be07bcd4ccd738ebe60d0a3196dfd5ca13df82750a3484d6f3519b5384b6f53bcc1227371e637a0a582d4ab2cf30d4e45398fc1afd4de280b93)
(br 102
(pk 7 30 0x2adef649ac7e05a3649ac6e5560d26e2c2f092d422d91cff6f3e8c5f3cd0fb7f0d34bf4fd9917ffacd3797f9c2f0179a665373835fa99125911a29ad9235fecd85c3f61936ea2997c0b0319f8a6f09c1a75a7)
(br 95
(pk 9 38 0x5d72f4fa13026c976dbd16c8e431ec8342cca1e70681ade69b9e5c4b9bd06ffde73ad2ad17b88245698be88919e2b73bb9565cbfe2a9ffe9faa635593f8dec325c6a931129968bceebe19f9bdf34cd3357d769f2d508c3e745888e3648a931d51179b896c60b034cad38f198a63d99445845ea48db8697c6a6b333a0e95f5843fd79e15c7857cc7f3f1a33eb31a188a7cb44d1398799aa5a3cca470fe961af796b18a2eee21afa80b0eb3f5aed9e0ce8fac0b3fd939bacc6cd698fc6a5a733082de7f41986288bdfeeef306fe94af58bcef543a42516b17f9d75d9fb9ef547a6c5161efb156c6849aa56b68fe7e3f82c7d9b9ef06ad83563e7d8a5ee8f1b9fca85267fe73450dbbf92cbe15653acf01a3afe75b1b3d159a695dbd7278a0e9648b8a34af924897f8accd360d5f87bfd62f6dddb4f9ade65562d106b3425fe3ffd12627dcc58f096567d9b8d6e627)
(br 88
(pk 9 34 0x1b5398dbbbd92f96732fadc4b9d75f9b75331e7969f6cfbf66483e89fb36619f6b4cfc5ffda27151d4ef6d267cc5f5fc786f3b4e337e84e751fbccc31529b3fdc1531fda7d6984e243b210a8bb3d4e0b1c42e6192d4efe3edbf3f8694550e05ddc155282c0f7abf6769867d7e8b53fca0bcd31bf487b0613c11202d33ef0afba9fd69b0485bbe5ddaaa76984f447e3bcd98d216982c0f61e219fa67d39daf502cea1716fa6ee2af7798b6ca0a9ec34f5d882701fa6961dff6e6d60cfc50e98aca2acfa434c85c4fad927acd4b466f73efab62d306bb950efebf2998662bd5bc274d8fec965ea7328aca5ce6d885ced77634de75bcc74cb3df14242747dd99ebb6485ca661907f4de13a3c1a734854a9b799f2adad88a6fd799fcc35b6fc0c6284b7b3c0b09ceabb9301602ca73ab9be5bbac8c3e0986a50192c5576f3ff)
(pk 8 29 0xebb90d0df39a3af398aeb0168a768bd8d2898acf06336f115cd7289288b92cc59b019937e53107085c8b769318a0b413f0acc856c30ae98993ac5ec9a26f69a0acb1a2b01b3d7e27077c5379d42e07962c6897cbf4995dffa6c435d8ab1a8f1bdfa4cbf532fc2a6bb0c777b8dc0c0d6c3c83006c74596bf1dd620183cb2a661be59b4dcefb4a4fb9f6acbd5fb58f9878ab649accb7d96e1f6c3c6bb9da690b1a07893d7624c950837984ed8b15212982c03b6950eb2bb3f49bbcc50187ede58986c694dce51bf0feda44c4b9ad0a9bc6d738ab7ec719b3329fd47761eff01986fe0d))))))
(br 136
(br 145
(pk 7 30 0x61752647b50e30a7ce360dc7bb697334bceb0be2c37c50506e138dfb17a130e9486cee7d9f41b3e9de7d1eff14efc53e74ca84e28a668a25265638abdfe7592c19349f474499c36754ca7c4e611b638a496f516e7c193896bbaeda8b180ced3ea2cce7597cea0a13a18ee7d95bdccd62a38365f01e982b8c06670d98d4c119d31790ccfce0a5d7b8ac276f)
(br 115
(pk 8 25 0x172f90d8d07ced1d48b14cf64e6874aa88177597649c5728ab1622e5a476930910fa27cd6982abe6fe927d043e6dce907fc6f990e9bca365bd528f622c2f78fb650bf65a7144874f9629f764a2d617116aec41a5958cea84fa174cbf8f9c9bf3fc2fd87af82e123ebdf2feb06b47b65fdca66cf9eb6f7f89dc307c75910abfbd519fe7f2b8ad04b722cfcfa0c98a742ed51f4caff6a86c746b89cffbf4fa85145a1b31a1f075d2ef93f90c125e5769ba4de467de70b7ff7abd60c8880cc510c6c1587d7cf979a411affefe2ddacb106c1e90867ff8da940690fc98a03c900d070b12e5762769d4c96f512cb1c273bd6d48454d6c952837fe09d8904fda41bd5a7)
(pk 8 31 0x3794e4b238fbfe97158dac829694dfd7ca71581b1af3995db7a80a31139f0837a3a61388fdc6776828c28d92ff53969c4152ea22d97d14c975a2c6491e1239d6cd45b4cbf6d336ceace73ac61ee35e9caaba08bc2291f3c6ed5b1ab28994ecd013497d671d85a899cd61b9c4c2cf63856ad1e456ab0b3ac57298d8acc3c2b9a7d92ca2d22f9f8bcbfe2286c44759a6d4605517ca659e53538df24ff03c5037cecd458b66f09ce7c2f50550bdd64d2472ba0b1d9ec63a2f9304e6be9c0bfdd21aefafd9de5a8b2d45e35611691bd4b725fb82b198cfa7fcd69b7813d98229dfd8d9b213d60f47b9c6f9903547e2a9f0a2b0e5312288a89c362e539467cd6cd2ba2cba171d62bdddd75)))
(br 133
(br 145
(pk 7 34 0xbd84bac381e776dcce8a5b8fd13309d509d6bf4fbe516ff34bd4522d186535f9f3bde763019dc7e691a7fc774c5889c29b59d684dc3148fceeff431a82fc6de7ea38263c4be330daf1482a3f143ec7e689b6345259a4e60a1148895fb868f1150d8ab94ee3639d8d8e0aa21b3f79a1cf9a41913c8bca28a1113890edf83e4362af857078fd8af951f7)
(br 115
(pk 8 28 0xd515398cfe47e2dcfdf72095ec85c5a5482c54bb358e17c6091163974860cc5b49a506c95da6c22db19f6e68bcbe7ebedc57ecf2270e6517dad3fab13f490b4cf8e6fdb55b7b698a09a3133f58a048985d5b659a4573b1b6e177f1b72dced774f2c2ed8870bb35729136e90b37e4b12b9d7498a0617d4e456aa0ad20e9ff8fe2f9fc5fd36311f15b734a0ff88badb0e57616a2d898a043e3a5eefaa4b14d6de18f063f1ac45debcb2486c380dddf96298feecd3f860f9d859ca02867591cfec503d491da734cf93e906d6d4e9b44c5b628bd05873f9119f4eff17b6ee90e9b42a17e783e4587648b8869de4c74e521a857c527f4af3e5390cbe75bba1d5d111727d8cbe22de361050d8a27379491b35)
(br 155
(br 70
(br 151
(pk 6 16 0x6dd4ffe5f8d96e5b4abdc5bafd147ff3ac453fc9141e22a9d865fa1bb60d96ce761a210fa1b26f)
(br 126
(pk 4 12 0x962493024361629860fbde650db6203)
(br 116
(pk 8 32 0x1651da62ad494d9879ed32d983aed53ad3ef964b0210275082b9ced1d5fd13accb2c436d325c4c6d02f4945a453779bc19b54ef838d8ac328820e8acc4d2e759de5b99ed21764fc9ce5460e89f9f32114d4e0de9b9c6d14e260f29259660466227f2c1f2dcb1bf6a9d663693c8aaae7a8114d867ca492299ae3313914779f8da90fda7cb4dcf6d18b4454de07b3e4c69d1243f24338994c62731db48ee71628a09d2c37c995288d72dc8bf68d2450789)
(pk 9 32 0x29b14534bb14eb2385317242f45164b0ce89e4e97e86b6853c3132da0ac558859a3ef6f58a598261ebd9f5211f6938c6785e91514714b15b9bc69df96e5732c96c34980c299142b15a6f965bb5bff03ecdeb5caa4a42d882ba486030496588cb2e41572ca0e28da31e7b0c556d4992e61ff9045c2ee13eada0316c2e2ad3a737b48cb1157eca6b44c6d3bc96e94980cde5883c82a75b5266f2dc2e3e807cea716cae47499bc2ec5656c7e4044f2532cf3856b6f92dc55b49e3a2f96b68abfc9651a731e9890bc51dbc11aed36b64b7fafc595fe357150ad3853a28a7e18e0edc5b615b5fe03524596322a7e885258326304be609dec195585fe8b259950c7d6f6b67936ea3e8b25b5b3ca7d6d7f8da5bb4cde5e2714e240fa28548a04a793114280c962289c45b9445cf14f4c0fdf88a22e3220907ffccf63c51b))))
(br 90
(pk 7 26 0x62a9d845ecf69012cea4c98d3667cb675385da4bca4185dce43524caf927287e8926674b04db46707cb78999a35b39b39874276230b483cc529c4810492cd2dee912c041769b4a26c312cd3fe3ecd6ff4d9dea48ab04adc13aa00fce79a47bfe46be344dd20797b66f71b3e436e769987ab31bdc96065b489a8cf9d63a0db1e69866307b09bc2e73bf)
(pk 9 32 0xf957e7d9de20c1f2c5eed59215b9a5b538906768899f6c3df4b2cb083c2c35c1eb6a9258ba4a481f67bf15da4571d487d461eff1ae5bbace92dd75d64cb5b4fc660435c07d9b0f2a99cae333f0835b80afcffb68b7524aaef29fd7e43f1d77ea4faca71fb582affc7ef722b997f93363621f4174b34cea716fab618ff824711dcdee573dd6ec52a86be360c3566b9fc84ce48fdecf9e726f245702fdc98c66abd658ba5f2f96fa779758e28caa9f3491b56d35b24e6d6d7ed58087dfb30dee061f28106df5fb3bc41b098da44882fac901f1b2abe5ada36b0df9fe7e7ac0cffd52fff602f706c49869611d9d8d2bcb719abb5b2cbc936ef7eca70f8079d9ae9178058c418d8d2b1187b12581fbf4980dfe3f1162e7829648ae76125fd6e93541ef92184d96ecea482b316f9ec545b0e3014838b365bbddaa43fd92cfb1642b542e537334c86c56799e1408c50af596e5307cfc0a02e2910bb349245b8da6436c5f25b83ed67cb14b7931eb8da44da2ead7e1344318b608e853c8bc0a436339bbda633fcd1669a4cf3f2586dd26f01bfd7e27)))
(pk 8 34 0xf790fafa842e8b37bfb5424cbe76ddeec63a24c1e63e79cdfe739d74af60361cd6c9115f2a8f5f8d9ee1b3519ee71d1fa5c6a6b106beae048d83e86588e70922a4db71d2a1bf91ee36c6d211cc3a7630ba3c8ae717d5d7ee92c4cd9c1473a9cba4747828dbb6970ae9b62c91fc1ebf2f8bec3d58d3ff1d18c45e76673258d94e5b39d0d7e1da4b0e24f9d5c4be9319f86701a74737a986aca8ed3d13fc0f8a6446cde0a5885c6f125e2b8eb9d848e4b61cdea2a145bb697179acd5e9c139c6384bea2cb52d4790c1f04f3bfd7e3658be58739d4dab3568e47ab94f446f2fb0d073444f1cbaa561c45ad9e5162f47ba58cdf8a3e99a5762a895138a7d36a88be46b96e0aa121afcded6d872b8eb1d9))))
(br 143
(br 145
(pk 9 33 0x4e2be57e769f4540f3bcbf7523c64fb4daf3eb19f2d68b27d0c668c1a351d61f9c6375c68b4a4963369af81068bfa5bd09851661bf7ec23bf5f1fa5c8662fefb8be66bf7f918ebeed213af7e0d50849a5fe5345814a697283117fa2c538d3f1e32a3d8d2dd15af2e9da75962431bdf8d5d2537c848fdeef562b1def2d4ba7d5c115f4b8e8be07fba85ce0a63fd0086bfd3e8e18eaa63a3994d2f5d32e8cd6b55af05628494c529f50a5d16fd218359c768057d63ef56162bb3a2ceb057eb788d16f57ca7cae8f23bf4d25333e68573143e07fdcb6fca3d166f372fd4accf92fb159ac6bbcbfff0dc2bf41faf99a2a4b16c7b58f962a54f9952ec28f629ba2dce73b1850eb9d14359bfb9ce8673b3434f7fd46563a8ea66b542432b9bc141afd34d9c0d45479ce3a3f5099af85f078cdd41acd1fb554a43479adf2c51ac4c19abeae7d9b80b153e668091d9daa543b3508fb0a07ff41a8c3396e74d6cd7ea2d3e2d69b798dd466e3460d137b02b351e5f3bcd2bf03)
(br 125
(pk 8 23 0x82af7f8daf45ada9f1f6a65a5929adb9a478e836266b01b3c59c615f19a94d6d6874587d8b39b25b75b45c9f6d80cd6ee8eba80341e07e3dc3c77e06eac75182e3aa521e9f5ca6b7c91a3cccded59f80fe303c743563752dffc3ac666af62b1d1737fa8637537a5deecd3b4ef349971aff22b5742669bd0c410f9b6e76dcb760cea3aeaff46680d848a2247595af5def6dcce6b21ec394cef76cd23aff33c5)
(br 155
(pk 6 18 0x25caa59c2a71abc2ea5ffa92eb4c26f6691dce69a1198ba5e085ccb1f96e25c2f7ee770d5c3a975314dda9f159acdef750e33dc0bfe0612c5)
(br 112
(pk 5 17 0x1ce8b3fa42bd9b9fd6d7fa2f56a73ea3c2e69331d21b14ef05)
(pk 9 28 0x2840b3d059a79373574e173ab5592c635259644913bf2d065a75633e9626ae84a6451f45d4ffe69c58ea74d32d061f53a42d501616c939b49d2d67553bfcd6a558f85c6bbdedab5e1ae1750a287daa2fbe9fe525dede07ce97ed22df71def5478ac5ecd43f8ca70b6ea5f50b0b22a2dffab1ce5abf9a174754a47610fb546a6f631594e2bd5ba48a1a546aef6458bf66834966e6b634258cab7b38ae60dbdab4305017412d4fa5d16b2de6e0f82974fade86f39e9acf39d28616f3c788243c6bcec96abfcb52ec72e828fe8f057bafce91fbf4b8ae291739f1c6550be9ceb5b737359a6cc573f5f39cd663053f3a2bb5e291d637bc5f352d0e9bf5721ec3d04141a6b50a7d14592906b8ea16fc215afd1e553c97beda5c7dace9a7ce7663f1a66b0517ab0b22dafbd45f9d05c65fa3968bb428b0bb7b3c8a8f670bf3a0d6fe5c7e6632bf9690d4231f4cdd16508bb0ac7dbdbd6ad9e4507cc78ff703f636f1fccf9d7ca137be8cd7f1e6912ef6589ad3e73ab9046a6f2b8b835e36f2bb3854fac612173ffbe6a3033828b2ce30ea28dc9675a336d9a4729bfa7caef733b06a71ab0e75c5)))))
(br 146
(br 151
(pk 8 23 0x47a3d55fcba7692e6af53a71544555f39fb606d0a2c3f86d930a841b762d91704b3fa412345b9c5b36b658aed97d0cf244c1bfd3f5168237316cae546235887fd219ddbf646c5a225ff41e0346c1b66fd5a0fc6ccc1aedf38cddb21a4276a0a5dfc39e1f72f959ce05c2d5649e5faa27598b045ba73fd7e610dafd997deea716c4e39e9d04b13321a5cf2a2eda2c1a2d9854e0dc52eec937d21a9983ca747d0846cd6504db2dcaa8b2c5ebbb6e916c1a76a5d4ffa0d9659a9d1e2d89cb2bf7b)
(br 155
(br 115
(pk 8 29 0x1d752ac7ccf659ed6a85cfbeb6675bed19aa82fea0fa3065832dce663592a98c5e242ef5699f5cea134efcd39f5a235f868a1eaf156797cbd5362b02704525eb66368241ad3617a96fba7ceb678d739b065bada39c3f7e04a217ad3143e7e5f99ada2a07dcc2f659b73f0be1370d833b5fb5705eb42e9f00a37cf48e73287c4439b59d6b5d3fe7f81f5b4e426c1a9c106257e46ff3ace7f7a2cc92aa86138e863f8c5e74a9c5c11aba1f741385ee530bbaa7e19b77bbe488ccc20f8fd6d3ac6da1a2c773dfe2fc51b)
(br 104
(pk 6 18 0x1ed6ab4c3e5a1d1b524aa7985247cac1a23cf2ffa47cb535e514c322f2a9415c31135b3e5d9212a7)
(br 124
(pk 7 20 0x3e15a2a15d8758aa87cf39e8519b635cb9131398c5c5ffa8d9cd981731b3d16286f861d6783dd215efc13c4c15c6752e1551173ad1633b26b5b447c3f903ea4bb4e708f9c1966571ff999e5ba668cbc46629448311010a3616ce769f62b3596f260bdf6083467e7303c367ab3d9890821f15bde7d7aa84f2e7a24309c2e1ba7)
(pk 9 29 0x28faa20428c462458cd936eb6c42f3a1786a2d6d1dbf3431d774a22e31f460c91379a5cb164b7a3aa617f0d0998543729da34d19105897a9e0c46a53ed830179b620f3d6d3339defa1785e8d36078134266d9da73d09f73c11b0fe75733c861a19a37a87b6708985a2d8b2536079f5f2c0708fafb25d8ccaa629ab9ed8208a6c54fb2aa2c5b3d99584b5c33b5834f8bc4f7e6dcb4e6d8b259e792ba422a9b49998485c8cfc5360c075f24ce3f2496c58abba2124db59473cbf0fa4defd2168918dfbbf33b1425926b5309c7e930bb3d6e15c33e73ad9da62d9cf648349329a72e11c1c2223a510d7984f7e730962a4d4ff203518dae76c592edb7a04c7b4b8d74e76b078486539189d6d36f4215a690aec0b262d0788c745e825709efcd3172ffe4f9f32b11e50ae538f28cc54fb30f461f012dd4a2130ba928ee519ca3a9b48f90f106f90ff56cc647c30649bae8deaae91f4588368c84ecf21ea170d92db0ce7c63e44577e3a4ac29f326a7091b))))
(br 97
(pk 6 28 0x1a65a57399de66a16a828da0c9bd10c321bcb8c7d871b34ce9a6c3d116c1b698ee376c2f22b940f036ec27f32faca085d9ec9)
(br 159
(br 115
(pk 8 25 0xcb04c6f708ffe17da53db46db116cbb2f45ac8cd194e1f33c272361db75f08c8a9d9ef53996e041a07ca71b5b5ada2d658700fbbf8bfe679d105166a566f79d68b32b5b6bdeea3e84d362f41f59c45b39a307c89a85e666b5774805440d4659291781f2317910af9a082716d936c5e7ec383fe907d8357088d81f293ee07d5d87bb3cc36358998c4744b13deca2659577306cf30de309ca25e4359426235f2a1c372ecc5a611ba72c8f2f1b0e827323ff122306c65c2b2c65136c5fc7db9ea3db1bcc546b82bce3ef30e0d9ba52e3cb0f86567fe3321f920dd3822f501426297bc1f2be7962a22d83564bee63de29426ccd363c741068446dd20f9a9d)
(pk 9 29 0xe953198dc5b21cfb620f83612373e31a33a2da2c9fc719d976c9f5331c6636e17ca63c8433c732a955cf5cb91e3abefe093379a5c6ac74437823a7cc272e9e62422f32993af1ec910d4b2e1b64c5c43e6be8b04d904978e956c29b3c551bdd2eff18fe62a128b02a2c90d07b46597f3cc5435aad795c0dbe6d51fbfd2604ce6125a9f64a3c67484fbcef4179629998a9ff0e09049544c138cb259ea2352f9de82b2b77ecc62d13761eb3a0a7da2d656d517f06e4c1f1133bf1d728728132d6f4b5485fb67bd67346233f014a6a2febca6b74aec6aff64cd8cd44bedbbf6351baec660fbdc6e4d998106d5c666af30cfccaebe2fe49fe1a648759d14656638bc55ef057a9686d9c18c6ccea2ed891acbdfb5da3d6df31d288d4c7e663c72d16cc2225e16cac37e946093cd8e8caebe3314b0e1b8203633b0f668d4974b1a0af4b8a66c2da2c6a5c5e54330ed2a6f09d69316c36ad4b45e7daae35c252efe11ddb1d2e4fb2bde5f09235ec836f618329bd6057caf99b2dcaec6bf6442bd848d8fe54bb022f338b65f51a7))
(pk 9 36 0x2f8ee5ba260fb35f199539aec7e0d4b8dd169f7aebae5886e12774b8fcfb63444367115398cfdd5d9782762098f0489c6677bd8e769a3dee5770d75c5ea11d5f2c68be41b8daf6c613aeceb4597c1a87e62308cfabe2226c8beb23b0526798886ffd365d9e6be560db18ada69f7bc7587338a45e2e7f1e407d843f3ac0466fff94db1a9f1b4331bfb5b4ff0c841912c4d3068b6c76103d8d4db62820289bf9c33aee06b1d3e0c8e888a54ac282e72f4780fafd13d67586b81f0fafb52bfbdd7b1dc08daf836771dfd6559fff22e9ddeb7f9d6f91273b0bbc7fa1b989f13fb4d8c70f97a3c07cd7a2543bc6cae2db1a2f2f8dc7ea228cd84b3dbd5b407ff87c054c7f8db9ca7ef1f4b404d63fbfc74eb39834a9f285d3e8f7ec57b719e12c2db85c6e8f17ada869b09eeccf4e0091bf35314a840b5e717bd8d8efdac85d04561385)))))
(pk 8 29 0x237398c3a63bdb7a44773561cd8e9bfc6fce7970c5ebe0167121d8f31ac5f2a101a7c86970bc9f45a88c7c6d4840dcfa271e63a3e69869a785dbe71a8fa86699d30ba9a54c2d235fe9828bf9aa121b086c276f10c0df3a98e834deafb196a386fc622572ebd542433291d8e3a776147dd98c8ca677c50dceed32b01f1b4bf4635c7e77804bce71213bfc06c53a83f66b69f2af6e914d441f12ff3bc078c665ab1dbd7bdfb4fadd3e85a7b753186ae5231f995a45ff394cef00fdaf5db151f5b5bd628bd213ac271ae751d39c4b38b4af4c1447cd2bfe8cc337517a8b4b4c8c35b171b0b6202e907ddc3a96b3433295c8e6f339d60df7))))))))
(br 134
(br 116
(br 112
(pk 8 28 0x13636649eca67d634e74f498be6f19cfb130b5f3f52cf5b480bf96286f62e309e888ffb26c098662b349bc6fd31b58ef1ae4f66b62b9a24b34be51a73335659e1cd978c271c9b99e13acf9814d5796c95145be46e124d2735cbf6506f36164b0d19646d2855b917415ebbcfd6492619ccd2037e357c4e6373579c1a4683c0a17dca9d8a1386c7b3ed476ab36aca23567f62340a0b0b52a2fd40a44d6dfd31dc8dc4fd506dccaa788115fccf1f90de95b10defcb2c3f7)
(br 113
(pk 5 17 0x176f6282808db063a53f38ddd2c6bc427069d48d51)
(br 133
(pk 8 35 0xc7ce69b48e9c4ed0517e323a266b4fa2c1be72b82f4b451145408a38d217ed134f8bf3564c62e17e78ed431c382232f03c148a7695c36899ad3e8b5913a3de6088d654f24320d65ce172e8081e975f1144b13b19544bcd6785d1eb139c47a6079fb8c4614e44836477c9698cfd873495d642e82cd03da66f2dcbea631c16697d1ef32bb0d4e0d85ce7465ac3b198613a78960a61bf5e6c7720de8f19146b96e2acf3581ef96687ea62941512b98676aca9da6f313c4f367e91cd6028f2fb4cae828b5929bcc4636cdc53f5e613be5729866fbf)
(pk 9 34 0xb5bdd3348356e9cc74a855d62dd897e8d729f29644e94f276e9b345591c96825f9d2b919f94a6f50a1fe8de6efd9968f1fa63533bd6475e25b7e17eeff10aa7d12b9accb7516fbb54a637bf25b6207a09196994ef32d9a577b9bcd6fdb54d23a4306979ce67ae7f428170544c7279fd1937fe29b34bdcae373aa42cf3589c075cb12385dbd67b0ffafda4207be4c34f8939d7cfd6347b8fbe4f79ef143d4eaf8be5b64866191ca6fd179afe70e695e25750bdcdfe646815c53156d950bc43abe430bf2bdeb9cd4a799d50b0cc59b0bd14fab918ad5f309d161a09ff46f4685c0dd3413cf9c08a63f0b7f469fe91d168f112eb1b1a3acfa53f496d78e8091969dea63af899fee13bcc44d4d4960d8709c09ae52c48d36fd0b7e5f6291a2f8937a3770cbe0d6b1c82ede363abf475f1a708b6fb2716bcc54703ccd4f788b5d57213f34a54a0ae2e3008ba8504360babafcfa18c4954125809195c7b37b5fce62d39e2a60b))))
(br 165
(br 159
(pk 9 30 0x759a39192d3ecd2b816031f8c2ca7475cb195ddc729ec3b1a230685458796745645e627f43ae4ca23853ad16c73229e6c572675077dc7b019f20b1149a64aed367e394e2b01aabdb7635d809d516c71d8f1dc725e47b0ae45ec6c706aedee751d010579816a629a26cf159d2ea01e68e4dc18d1e7599cdd67b850ebec052ebb2b94d26243dddcaecd055c8abdc7c1a9f6141178e4248f19557a5cea8b63a19049f2b468c97bb1c4475dcb711915b4cd24b7a972e62f16eff4645bfd8c5e1b4acb946574da7905a6eb0569e467e7b8fc094c3afdc489e239b61c24a6cf0a0513e0a9cfb7c94c040bee0646fe8f2d8eb75722aff052a8fdea5ae3ea74b888f62b1d0c3b34f0e54e9767be7fdee6b154973c9b62242c56cc6aeaf77065a9f4c25dc8ef702157ff99eaf73a158e4dc4f3f1ade38e90f77486fd61d923da9ca4b8fa7b3d2e6b4212342e10e82c473bab87e9b820d072bb1d111ccab669f2dc772f749ee557ad3e4f9b63439f3051b8163fc6238f06e6b4582f9a26fd648eb1a9c9e66a62393451fe4fa74fba4a61fddb864684a2d8e93236f)
(br 186
(br 155
(pk 8 24 0xd368758f9f5dd7e46ae4aa3c76abf1791d095c86ff66a2c2eccaa56d377611aef103ca4cdafca65773349de3edfe044f22eab18b7231ad9950abacbf33dfe43235d53267ab954054e7594cd27e046fd3d8fd41ecfa84f0622adcae469d4a64f411213f3c0536b1f31fa8eefb7489ffb03c4f2a21607bed464eb9a4a60c8ffdc533e8085ecb7ba9cd2142e53fc5aa733bcd275b193615045ea71f7fc7dfc8151abb3301030c2e7f15381e45214b866ff4b80deef5f795489e302d3a09d63ee2d3c5896c2461e7302fdaf74627b0e58832bf470b92e5e4339)
(pk 9 25 0x7bc6e0665ba8a91a00fed153597408376b2b44cbbb68568c3ebeffcbe1102c05e6ee798900c5726115f84cc8fb09234c90ce446e99fef719bfd3c75013e82c05c84469f98d371dc8d122c49e937c8325f6347ef71bc4cc65d5300ceec68fc0f78be4252643378adc3bb1937264bbb1a433909eeab696d298a90cfb92ff5d9befc93237d4bf1cae44e2e79b0826da666b17a26ff4d91a4c8e13a65ee059bc281ba379c8e82e18e400f9d1a7d679558702c729e5f7b95e5ceb0232b719d24eb018de5ff71574c6f42ddd1e27cd806147e3717ce403530ae4e9c034c93c54a73927d7eee9317cad76150bc2913053f0946e687dc6f3478bc258d498dc8e08fd57fddceff3ccfd760588dbf07f3211f353a98a6bf27bfc3f2a664bb0f234cb02f08e74695cac17a984aec0b4595c55fe2b39bec66772b9acfb53a674c68cae48d09daa054961d134db191d72975e2433985d4e29a797c0b0a3945))
(br 195
(pk 8 30 0x5288ee79903df282c6639b019a40456bf11b1b9d16971d0b8bd4a72570115a280cc7054e17906f920df94ff467afa9c5e2a12394bbe6578bf8d0adbca763771deece75391bfc0414167e89c0cf9942173acb506849951666397ea095cf2c75d4473358e0d748b6172ba653d058c39433480a578bd1ebb02de6c69bc991be9ddc9b935f85afe835d47704ffa74bf53f7)
(br 204
(pk 9 35 0x452ace47b67851bc391321514cb158cb931ec8afc29627df814dc29515f4ca971d7bca896eb0286bd45b6695d161dc57fb299bd7efd0b87b458263e86e981423a6d20ad7c2e99379a4ae8b1aebf06adc0a45058dae1d7b547c914560dceece95267cb58ce3fd66f1ae0582e3199eb32e13785c1445468dd1e393a97cd5c716c05e9ff8c279bba2bd5a65b91c0b021cbc9d4d62d84b3d9a0d5f857c888145c6ec696e056f478257c13e6054691377343d2b54d28b066fa42d6af635367ca47613bd85fac993b8e67c6b8ab348dc098473214df8cd537a9eec75058c68f378b6cd6145b32b08f4d4e993785c77658b6477e9321576058111a04d5ee517296e197c3aff4e4fd0905c389653a711cb68b7a8738c27fe88a57b0e43106532acfd027eb480af545a9d8c9f331ec69fa4fbf3f5d28d08d78a6e7cbe47e6287f4ac08a448df52ebfa6bb13293537982c4f23b7839c64b0102cbea13eba8727550a9c960a2d9bda6468b84f7bd8ca91e8eb9cd23c0caf85d8d379d48d44c473735e5622f99af3a82d5cfc0af19ec0a05fda38152c55b54c7f2c332b499f48f162382dea5703)
(br 96
(pk 9 28 0x1051a297d6d2bb1afe646e97528a84e5fa3412d2358b985ceb951e13bcd8cd20336739c846cf8164f8bba8eae72291a27ccbde2c99ff11b7619f32574ba2d2c5b5280b342761c24bee75d91a2b2649815f363979a2c2ebf631b4c6ea5616aa5414b8ab1f0afc2e028b11668b6e704b864f0a235c82bc9ca759c8c227dcaffa12c72c68ac4929a3d774e7e9fe31baa79c8bc8a8f26c833f4486f7e3aab8aebe6935bdd8d013dc161e7f42e9f7cafe64176f0492fd3bccf33cfe5e28b499329e21cbe690cd4f994622a9e6c4ffd532e51b91817a5e62211fd2fa26ff333784a36ab66693c7b092385ca769b78dfee431369e177ea98df8d11afd7f9394debb679def7bf0896c5fa379c7eccb48257c469b9726f0588c8d0a21b1a7aa78dd7ef95c9cbcc8f7391a2345c15d613)
(pk 9 38 0x318daee9d7abb5229f4858eb571158ee515ec7c8e6ab3199ec9ca124fba322c8eb8ab0c707559a7d23fabfcac222c8b63eb961635dfa361df2d1e5f665b8dd4b8dee03635366ac59aa82653eb09c9ab8ea706b3403e72bed4960efee470409ee0b157eb15f5e1cfaaf52bb08099ed5cc4145fbb0b09234fa452dc0b2349bd4e7fb0838444ca5abbad7bd47b49ae48d1797d1e0d0b8fdc28bb50d7faff4f8bcde5f478ab0b8eb3458caaecd23bec16e84ddff4ae1261c194d267ea79d4753736bfb1d4e9bc0b1ce98ee03778f7da9fe3702d4e57668b64323b5ed501fcb483bfeb1c4472792190b1ba4ceaf78bf6a17478e7cecd16ca7d7a2c06283c6577a9bcbe567b93cf716dc28a3ee31fbd2c716c44fb0b8354ac38bc05365f34ff8bfe68f3d51bb51b9ee72617bfecc656017b82cf97febc66ffd34985fdab4dd4577cb79526daf3bcf9404558343ede646b5b7af9ceb6397dfb5c96a058f60d017aa285))))))
(br 102
(br 135
(pk 8 31 0x3141a8d9a9f4d9a5fb1f8d739b0eff446d7fae4a2c5530be85212fdd592932fd86170fc97fa0ff451572ff0dd1b5134859a7530d92930bbf5963a820e8bf8fd986295a2bf06b78e76133592d288bf34fb7ee947bfc6d485130949986350976d5c99910a3ce6ff48526ea5f3785d3c5f6b0ea6ad9259147ec9155c83475ff7efd88b14a2be46128985cdd47f56d349f602c6a42b916cdad5b6c4fec2c71137bccef6297c6b0ab44c6baac91c44de9ec73bd8a694857202d8a9936c331a899b99a741bba8bc35f15d2c38ea2e3ab0cfe9b8f06e9e0292466b1d8ce2ea3a1bd923b06592f2dbfa9b3befc1bf391c2efd0d0dcb7fc3492f1a6f9303)
(br 145
(pk 9 29 0xc30d3f4e20d5f8e8271ba8f7fd4ba18ea5afda22fb191004497932bf1ba99fe995f9f844c274163557c553284dea058fcb5851edcb536cf1b88a5c38ad58bc48e391d10e5d218d58dea556ab1ab25cabe05a2829395fa8406f12317bf53e53cd33424a71e6697dbc0fdb77512972299e45fd0486872ba7ebc90cde273546139179bdaf1259c647073d2d504bf6664769cd0e8680bff12e2514c1a88b33e723f0a5248348af7c69476237a8811069b5c8a3643a68d93791c0255ff3e8f2f857f60d0ae68fc1d9f35e9fcd4795fe723ed9ac6446f7ca14bc845b95d2fda8fb896cc7a80b1b34e9bd2f368c021b91d163334d9e5873e5cf0cf1b0b62651ed3e3f4217bcfb219bdfe45679ee5ffa592c988719a4bf32076c8d4e58d9a66658fdfe59cf259640834c6eac328ae474cffd030b48b64454612377bb0b5c81364bcd24b3a8e9bdfacd53c5)
(br 95
(pk 8 28 0x9cc226708f6a15f9f447d6615a6f16c8e7da143e3e708b9d7f9e430e4270d19557f4c684ebe09c09fc61e3917dc7d8af51f7137baf0e3fb6d98ec4247c2023f8e51fc8a7cb20d9709c638cb3f84bc715066b66a59f7965693f859666422bf8e58ea2639a96e30745ef74b96e1218348e1c8c6733e430691d2e2add1fd0b51157dbd4b83708f602294c8890c8e6161a58fefd47e685f3adf8a0f6f72d37821d47d1e6dbddc4be7ac088d9169c67c4bad99165c58e992dc65947c566afcfa0b)
(pk 9 29 0xc29666616f5145de705ffb9f2fcfdaaf513d688a2e3ae28bf9a66bac33bf1d00fdc7e3722807ce7e9154c6a5f634d27f4cb140bc663069f5bd263a4f751fb3cca354bb1c6b4ba88d46b0d1de723b351311cb46a4404c68a3ccc9cf1e0d74f47a8a92450114a263a27a1616f391154340869cf106e341f96b0dfc1864f633da2df3bad90443fa9767b5e20c8ab2023ad6667ebc88a659a5e6323fa8a7fd73afcfe61b7a792c7291f1fbb689b248e992299e4fa711d866db346a8f63422fe9d3a9fac96f18765213dc8a6f027fc512dce6f939b0e49f539be88fa9f172b4fd4b3367816996b31ffb1c2f4533c89fb929e8f3f45c6e00e881684cba374785c7e74bec6a4d64244e0968f397ae7ed1e739dbd7e2fe6a927e8913cde5f669789e20c866597fce1c8ed12597d8d755931b49fa044fbabc86370b80a9d9a3549ad67acb1a5f138a48e2c2ff6293922808694e1cbf61a53fbb358cde457f02c09973dceb3496659bd3ef78099a859db5a89998ff4e9911144e41a2dcd3780fe98f3c8a61e295))))
(br 95
(br 186
(pk 8 31 0x2cbf40455278a35f539afcfe2bbb91a9769a845b0aea1fd29a4c2b8c8d2e8dde6bb0642a8a5e62c79f4c539a5c5fa876187eb28e543c102a2b3f616991ddf6577b99bf5abeb9a1511c21fb4c2ffd2f832f5ddb1a9f542827ab0dbc010af4c025ffa05bccbe8fe70bfe61ba4c0b1c9fcf7772ce14f87da2d2445c78a24de6bf66d96322a3c27993d7616181397b15bc973be98b2dffe61239bcae654ba7dcc3be6c12f2214ca85bd4585fd5e23277b540425ea433ace62d95d8c4f7d0e4fc4f6f20df99fe29f0fffc8e6784f9bfa04febfc56499ff386a931b95de6cd27afdaafd46b0f)
(br 207
(pk 9 29 0x1f2fb50b1145bb67d349b62d9f9f38c742fd531b4de63a390d39d1c17a7b798fd40df705ed5cf7fc10db0d430cbc204a155fd59186be8f17c56fd3f684879a3dd7d5c0d0a734ff82d37c889fb3e16d14191d79a3d64093f1cafa4c2fbb1b89c34dfdfecd7e974bd7e0d3f7190c05f261bcc6e8d02b00e991c47733ac622afa26238e4fcdc89cd946eb86f9e228acd2394dd90af34cd32379453631f4fbde059bc43d1a91f28f486e9d66d85e6e412251393a67b8776008a8fcaa713a69bdc8e61663f2b88851a2b640d5f39b358e3c2332fefd072965842a35f76d4de9979965a6825e3cb7ca63e3114728f5e34137fe87b378a59e5715bf7d4ede32cd661167dd875cddc43c75329f1a9d3e6c31fa72c2577998e7e22bf8720b3799a6f1387d81d7020b6a8e4075f1cdecd133b9627fa251637302b8d14e65723a424925bb370b35475ee1a478068a3423767bc9893f46a613af3638348e1c8728a05e34c85e0e70bc6eb0e4fe7e6331e30915e5af89f1ba8d0bcfb3727dbc3f7ca59bbffc5)
(br 214
(pk 8 26 0x3d6cf34a2dfe02455ca7330e9b5e7d238b63d7a117a08e544ba43e71d299fa8d593dd5c138aefe7e3791be61a5fe27d53f5e6c310f34aa02c756c7e759db25735f9a1e4e95c5705c10cd418f6cd3cb2a8a9bca4f361da98ec2665607f64eb5e42c8e35669bd05eb02daa610299289727ecca54ff525f4c36a0932a877f2ab34f34ca38e4ee0fdfe4c82b38429d3354ac9e87947f6793d840b79a98e261f59d7490d584d36f73c5)
(pk 9 31 0x179530fc88a3ee895cb28ae2f32d4878134c95cd3a2cc2285984164cfe9a62f2937a2c4784e3a7b4ee469a5fefb5dc117f5e1bcafa661915071c65a392619b5b6c5f271c20593deb452dd4f15a7646ebb14816d79bc9e395f96665fe8b0f704fa2d91c86a17984e5d84c23e17330be4ac379ecbefd9c5fa138bd421a2f98accf53dbe4d357458b647552cb175441fd09c2fbb50b4c4b4c8a51675a0bd5857e5d2788a85bc867d7cb6acf33d862d83209d7cc52fa29763bb309ec863e2b7aa896450d115aafd9a59e5f2dc2706be57e66fdf3f7143faf32e95d1e5f6af38cd04e57058f6455c8acfd36a17f834046f0106bcfdc6f2f330169e0e44ef30173bdf0856619a4040bd31befc09ce4569b5cf88bf2f469e7f209c5f32534999aee116ded791d8cbaf73a1729d5259bb88e924759060137336e59e730e6a5372b3dc55a6d57859ee1a6337ff94c66997abdd860115a64c73f330abb91dfe226fc2337a9944584ee9e08e3413ec96637301158fc5f61d33ddea8e159b83466c3219e716209d612f00a082c33c73e5700a9a298d1a0de768b3deb2341af709348dc058d93c535))))
(br 88
(br 207
(pk 9 37 0x178e96a296abd7ea9b5c8d5af5397c0b79e282cfa22174fac91ce207a6d4e6191a3d715fd42436aae7345b19ba87f2ac381e7532d365ad53ede66b67a655c378913a088dbf1c88ffa79f8875eb770dc6f7f02d6af0167f3a8dd7f4437d55ba2f04e72823b56d37aecb7f40f4d9eb469217e9e78abb2d775ce318587bd53da4732f186ff5986fd53e286efe065391af1299bd04be13bd605c98f9bb1b8e5e646b3c2bfa1555332cd3b5e4725ff9eb73314b21fe9d6b1d859dabf16de275bb3e81e824685cc35090c3abe9b0fc6fe6fd3bae408796710323868fd1776d8cbe3f6284e61a3cde25a94546bff9fbe2a7298ed6383265594f85ca621ede5f1ae7795cc3258c3759f40f0834688d7f0cf14c3390a8fc08b7678d7259d67f1f9da2f753986f1dfd139b18f12ffc49448d5cc986fc53aa9c16234968271459f4271fdd4c3373fc54ee1ba6003b24b637f511f9cccd16351dc50b976546f5f4c98d7fe68206e9965dc771ad98e41aa729b3ff40d7e89cc6c3f7)
(br 193
(pk 8 27 0x5d8cd4580dfe4487e63ad78bede9323854e2f701a6d4a8b23a4dff8a79a9ae68848080d1613bc57eff6ab77526bb3ac522d9ecca62b1fa8f35f570771564278223a2d643499049d5df4c6375111d74d1a2ce9b1a095c2702d9a992f1dcc546bc4ea229b7bb3d929316ca61ec35e6475db1e385f41593edd587258a7ee3f1c8166f7a95d322341ba62e19e315cab3dfe712390d3259bf3785cc70475d34d8061ac3)
(pk 9 28 0x9f28345b4ecbf4b2de597534ca42e592fa2d1f04f7935c8cc8f82bf46874abaf3cc4e76a84a71ccea4cc5530ba2d040f216bf01fa86fd37d16c62fba2d4243398f615021a5d90cbb6f3980cc37fa2cfa175f9daa14266289cd3fd1f55457f31daea62ebc1700fdc345bf903b4e8f7994dd6a27d49986177ebc4ed5fbd51c2bbcc275f06aedfa752348b412394daf30dfa5d81ae48d0684e2ae9e60d7e91a770978bfd17aa15eec6776ff15c63709298090d8a759cdd4ed3358b1e632f4c85fff1464fafe8f5c8ee553e936a8dc7ef129d38ae2abb3ec1e629274e022a993b4fa031ccd82e2f6376f4c1bbfe9d76f5cdb4ca8516170902d7ec6de02e07896f3a89cc6c318a25323a81e04c5035f8be03f10dfdc22c30c67ebf7bae4d7b6a2c618ea7ef76666bb9cfcc2cc9b24a66b3f1b85cd366736a856fceeff6301a34658e47d9988cfdaf51f606a2ef29464d3b91dd7603fd8cbb68fc389c99bfca87e2bee46fead)))
(br 186
(br 74
(pk 9 33 0x164e215735c8a74795fa82f96b93da2ac5bbec4462d391cae82b92abad215db332daaee3afed1d60b11a67eac2c33775d98645543bf42afd7c99f45f6395c996d52b07db0bf5ea22174faeccb15b3355148d637773bed5cb0f17cc39235414796e22cf1d6ed3235feae5aaf3631c4fca7f539d4da613f8861bf999d67309efc2f15455065de9c442e62a34271dac329bcc20d6d5c9d6c3fae70a61fd3865cc2afed1a97cbb3aefe267aada771deca0b4d72e76a98798678b5810a43f9f47612ba081ef70abb9bdfa2ad8c475cfdd354397948d16692fefb446466fd413daf75d9bc6f7f3badc69f6d1ebb2340949d57cb1245bbec1c599f4277ab0fbb252163235a6f103d8785b952340f3bbd4a32d53ed86da334fdfa46a64ee5902caa27aab739137e9dd760246915cc485d8248130c6d6b44cf339226fe7e59468fefb4d9dc44dfcac0f3cd4c5be304d2477736a8fe7779acfb8249dee45dbfdf9ae635399462d3b7bc4fa0784e05b0b9c1715a34a7992986bcdc98e7c6c290a9cfe5fdd9aca661a4ccb072f7fd30d767f3785c5e6b4994d040b2ffcc86fb2fb148d3303)
(pk 9 30 0x3fc7e378bd9a540332547e46a4d8d3fefcee6b9fe2b130b775bda3b8d7d50de6b9dc162891a06ec1f8ae6ba35d5b44cca05a657677a873fc2a6bb1a4729b9d471857f607f32f9654a6c69795fb3fd46709762f9bdfa61bc544a996bf1565b9dcc2d3daaf108fdfb49bec2a1f7f59e457edce3b83cd7148dd4584e43f2c7df6fd7cb1b8ab616a496efd8fe8d3ba2693d5587dffb3d13094846e9330ddbf6c3c2af9602fdb24cb511fec3cfca6939b03ba7e165d82d9a575f96ea2543f46b5563723a4dc4468c502a71b90b632357e4f30cab35fa393bbf7ea11bfee733dfc451f7ff763ffa9ce6f69f89ce46c99fe270cb22b9ffcaea22bfa16f766e565dbf4ee51961187d25fb3da5438ff546ba6d26c671f7308b71f9d451125403eec646d93d62cbbe738b3532fd4d854e4572b3bf98c37385cc34e7130f32ca6d514d1a3fbec3f930ae6c22beeec65bb92677f77edc80b7b88f7e5ce31f6cb2fd3cbb597f499fabf013fa0be83499f59a431bb1f3bfc8d03))
(pk 8 26 0x3359bc576f31c5545d2340b17239142ebaaf9f304e733533ce134c9bc6366c22acd298740df6adb8a61590b96a4695455ce470209d78cfc529816f7590b80fa98dce8202f737b0c3b8eb778c30f0bec5509a65af7a9befc15c52355cf19331f99d4eb498923b259e450e405af379179c86171d4bc139a5331dd862d101129679cc976cd057246afcfc0904e6b1a9f789d5ee5721f98bd6482deb95fb253627186c52357e9bd3)))))))
(br 146
(br 159
(br 174
(br 102
(br 136
(pk 7 22 0x13cfa358d2d1ed9e24132e4bae9f29470e51235872ea5ca88304f9a426dae46718eb2733113be61f251e04688dd728c23e6720fe5d3efe188d8473e313c86c72f36fae406833e5649d)
(pk 9 26 0x14af733d86d530e75a9a4207ef954697879e4b43d9f2fda7bdc88ce8a823fab29730e59f3122ac904465fba39b2ebb0c74478c855b86479f0fd369e7e962138352f07c44758ca965ce64f8912e5335d4d5bc38ce228c4761f24c9d6ca87c22922492593647ecbb249cc54fd121f8c5fe51380708ef4d0d7c9010a3e3d1df3a4f94b1619b6c1a3c360fa47d446218a7c48c38998344c366d119d6c45912f74f8da20f0e90874c351c930e8d278aa6591097e4f7f1a29048bd215ca6d9e4629234626f4db38fae918eb6e46a5791ce3ae6f405492791c6c28cb98a6c22112365d76c313a6b64be1d4c22de847ee229b796b6539324f864ba7d3fde236fb0cb2d6d2e3b1efe4125f0e1b278bf97def23e58f26c5561bd749295871e4ab2a0db1d1d98ce6f4b53ef30456976794f3c3c3c1d73cbc3ec9bda5295ee74df4d8eba5faa51b5dd3f8db6e3530ef36dd1e61f7528d51c3e5a489f221a21d79fd11b998c978d47caf7f30fd43cb6c7b91bdf34f949e6ba2a8d46b1afac9a04d8e5d1f29d10fc64f61e692f31bbd58e3631c6f5b1546a671d59df28bf49e1b43e908ab629b634fec930f0fef39))
(br 116
(pk 8 33 0x666a827c498991d1e4691bac05ef3cb2ed10eb5b5767368c952987e6b68cfb875aa5e026b8e4a2f752996b1f230e5359835ca8e7ee82d508f8726c68957be61e0dfa8db1ec3657059fa41059b6572986d763f7bfad7b25ca25e6b458d4db6340b0da7996e97e8a4492a63578f6c96c4cd1ea4add413bc35c0a95d61ef2a47749628f1c83e5b53cefdf23ae0afe9768855344f516494f6a11f7d6d6354a65d4391a3af559e46d330f7adea15bdcd813be0aefd193)
(br 165
(pk 9 27 0x466f8902cdf9b26d3c2b1e64902cf03e4f770fd83093bbbc18891b816523863747ab8a5349b3b84816dfff062df011215293bf9805e6cf008937e6c9e5ba3d76935304878eb8ef0e5579f11c7275d72114d0a5649573749855b2c9a77a6c465cb527cae74cf4b93d0f25ffca58b2c446a6fe391b79ec97cbbaec1f4216fa8f8d444c3cf8c4a49ddbe8c6e8f119bd396ff994c351b8efeacf3a03e6bcd9bd21e3a7e7c83efd23bd8350d48bba7c6e0fa3c5e9b6f8111a6df235ce60f8fc3f31f0a91ae5c347dd876424798e622460dcc9e5589d737226a65ca0f8de5c0f9195562358855ff80bf87e759184475fd2edab7c9b2ac6e9acc66463a291108e8e7162be39e5fc0fc99179247fe198e445e3c95ca6d6c15ec907e6d1e3700871ac9749629b0e5390aa797614b5b2b968a9af6b604c887df2e53232692ecc39228f19a4e6c4ffd4eb8f7a2147a6c9e37b9089a8f591bf99bed0229f992e0d6cfde4752a26fd45b1c97332d35c73492a87796124e1f63e4d1fef8047e47639dcdfd6c9e67844bbf8c4a6463a7ade5ad95c7fc9222372780f2cd9351e1bf9b7c72ebf7)
(br 95
(pk 9 29 0xe67b4fe289fdcef64dd438b5962c53cbbe0e5a51e5fb8c7bd94a5ecfdbee6f7db8b695550a855fb9ac62cf49a6dbe55779efa616edbfbbd4526a893dabda6d2669bf96d2ac9020c4d4773a469ee2be66b6b75fe5634b71896ae54a4fdf3cf6a3980bacf3d300b7ff43f550fc4fef14ab5ff3554c3acc3f4d169ccb9f31caf66587e9ec201f53558599aa67b513c6a621cf4d4ad5370e5340b7fb0f30b1470b6a95cf95994a62bd94ac2315c9b60f890dfdc1ca7ce39519ae51565ba6887af6a22a2ad96e7e3ba7a4c110977ff30b27cd912d5ee5721e8b596492998646975faeada6cdb1d17bf29858f315278dce67b5ab85bcb1df3ca617ee2ace431b854af7390e4e9b69b9f30b1cd7b33ddc9eb2437ea4c3a27a2573ce323b8ea4c2774804deec397f70f71f00fbf80a88dce8ccc57b088a1cd43bfa1d390e44e07cace95dc04a6f574b1a9b1f8dd7bf335b70cf22a827b549748ab634b75da4c6e9b2ba6fbc2340b08054ccb1e5953bce60929189fc9e393b82cff02d271feb)
(pk 9 31 0x6b227ac495c13be67be40995e268b4f8251a6fb0d6d1883a6ba9827d457016a82cd6ce7fe39c982a2516075fdc053e3a46a6c12cc9e17b3bd43c21ff3fce526df0f2ccd877d36ff4999ca8d148748d9f17bce5235ee7778849e9b31730ee7e67ea1f1464cc663f9ee3dbb8a4d6c2cae55264f1bb985408013d919b1f007eda877f8540b238925d964d71cff77c25c5eefdf1b6cdfaff4681ef0f9d06eaf3fa6d7b32c3fc2cd505bcb7358f989ad88cdcac9f816395ec9e3749a5dfe5a808af3e157f80b59621e595a2530aa88ae3f4fbacb529ef8ef39fb85f7bbbceb2eac7cc439cb94ae5adf0f0eb114f81f6a8b69e536d6af4f8de5cd75bad55ae5fe8b550d477f3d31e67e5cb31d60403a6ff61e37e5c456af513f9878db474f2bfc62d6c529f45a68f2c35cc5be1242adf54390b1ec6b8492eae597b509fbe3f1d60452535c97636dee2f02dc3e5d443da9967b6daae53e7ba69760f8164f5c9fcba43c973dad4d712e5f75ae4c43f8b7ff487237048c7cc528f1afaad)))))
(br 166
(br 120
(pk 8 24 0x1ebdf49e0f6ad0e5f52a2c4647b6359ea2711f6df68745bfd26e964ae425458d1ba31f66595d44c3def1ece27e638ff84a28cc2f959e6aded188fc6eff0a6d46b9fefe8b0d199b7d0e0bea0e563b6baa6137ceb1d4e8b7bc29437491ddc66d582428a643d52b8c452f53518e159c21f847f0ad0ef57bc6e7121b1c5ec380acaf5c6a2af76c5ed57bc6ec71e4e9499ca7df3d60a296a8eb1a677bdc3cdb7a9eca78f055ba4bf6796c47dea7dd13562ce4c246fd498e9871dfb30fa88d8f2fa886aae8b2b)
(br 116
(pk 5 14 0x7faa77efebcccd5bd994040b2f9ab468345257)
(br 180
(pk 9 23 0x36bab24d7b1d1b74a94966d77cdfff2dd37f5608faf7260513026291dd98b525ff89b0267ea3ecc453b2394793ec35f7ff61f726b2ff1565612f6af5ac8c57212bd9eb258ad44ee3acc4901d7634c427b778522b6ad4ee232cc3c2403eb30d76d58c4db80b7d491492d99c40115bd6fbc70058fb77a84edfb2009ecea30e23aa6a7d0e0a66aa20d7ebed9e06b7df2bb7f0e959c54e158ffd6bd8ef3d8c75e3f94fbe89877f48d06e43d929e424b9be439ac8d1ba98a248fbfa9848a5fa618ac6eb94652443888d544e4df59c9233e9dabff0768bfc161fdf630650e5f70fdeb5e3531d763babc523d92104c6eff310568d9e47299fcbe15bd7fac39b531165ff8615a346ea2cc3563b3dfa93138504e931d072b6a01935ba3a053902bbdf631d7b205f55ec1b0082a37eb7d98cf2348d2efb71198cc08068af6d7facbd8294829efb259e967f3891887949e51e3d8fb66bd80ff81d7dac9439444ef95ba77b6a0b5d9dc156deb7fbfa9235632bb32dfb26ef6773165)
(pk 8 24 0x9b297f5be15a34ee4b98875ea7b04faa1bffa9dfc62971fc160937b459947f3928efc78a6a21a01e532e78348597d8844b90b6dca61385c387f530109d2ed56b9188f67f9f6023dafbf7b533c23597d7de29029ac1b6328ceeff06b7c3f317ed1686050742a99785314f5e6b3315b7cee377635e4d9edbe442f5b546de59b704e7f0b646da2d4e53a1aceac32813672bdeb92348f4516575ec36ff10e6c72290a4bc04cca266eec735))))
(br 169
(br 180
(pk 8 29 0x1af37e4d9536a208f9e5fa29216397f9f2816145646310eb7dfacd2bc0453a5c271ae42dd5e05b29bf26616cc7b90b38af74816eaf7eb2bfc3e7e9880fcb948ca938f12fbe0591a99ee0a43c438156e8dc9a46d790b74edc31733a19fe8a40bf5d6a6deec666bd95ebcf80d75aa7f7c0f9a1dc7f595fe3fcaaabd9d398c45465d7bbc42c523a61604b3e5dfa02fb6b64d37c05accb3e6f8cc14ddfaa61fe5d3e3bee05311b36efd3baf6bb6f8aec8ca4f2ad4d0ee27ca2b5ec38b298809cc3cb6b636719f35bff2ace392e63cf9a88594ce671195fa1b7bb0ea2bb5ecdf77c989342ce6717579994d63e5ab5e2b1af3ca791e4dc53ff09cb75fad36b632d3935ee2b6bca4a3e796b642c6bbf6c9ee8c08f98ad)
(pk 9 31 0xb4ca51f0273774cc6b8d5aad6d6b591bdeeaf189b5758062db71fab4a4196dd4f2babdad8d411f4593d6bdea5d314def45910505d650e56994c52f7a797dd9e224b815020a268fa4c8d42633c4988ac0ae3e71f3c913acf7cbb31b98cdd863d5e535a3de5c620adbbcc8d5f34fd763d90c67cdf431ef553df6e7451f977e9d6d6d162963a7deb97c797b71d2d87bfebcc8d19988cb4b653e55158130d8eb1c6ab933a5d0b062b4972ee4c6a316aa58975a248b519cc97d37ac2b69bad3e6989aff2aa9d0eb6aad757a3def6ddeb975aac09bfc62354f8eb88a6445adab6e75b4cbab96ab18a9456f5889c53f162921828b6b50f73a3bcac85ab81321e69995d625dba25d5e7daad72a516ea93e44c72934e2c6aff0516f5e479af31fddb73cb0d74c84c6cce710ae2c0a62ff216742b5a12b232bddeb8e69305bdf315ec0bfe2171629158ee6ab42ba632e38daa9b1ceb459dc57af0ac1517665c6521363229cbad6bc5343dad8132166745926527592e7576f5c0b658ffa1a15d267f2e9dc972b975d6e95a269d1be9abb531d6d35bbb716948ca50eff1b7fd84c858c4145ba7))
(br 171
(br 151
(pk 5 14 0x974be116ddb23a47d13499741a5792efea66fd909c8d)
(br 145
(pk 7 16 0x59075c88e82b336da6d7917ac26aafc22d8db199a9111ff8c4f61a808adaf7ca6118b7ee447670491888af1ca50504c1d73ad613acb8f8173c13f6c0851bbae944fdc3382d137020c0a3748566e127bef81d70214211be3409b0c61825de3110b0a08f6f6ebaee1bdf0e3f6673ad791cb4b2c357)
(pk 9 31 0x6df0b4d7b76dea470d58eb97a80ac85d73a8fdf24c6a8c27c21c4e9cd7202b21a15f7e5ced8e950177c1623d38e2148e0420ddf478dd7267336993413fbbd485b5e02ca0699ef6268e5a230af744ef1ec9a66d57b95d64c4319df232694c8e0d47d130c6a22b43a37ff67ecd6443260ac92138571f450842b9dc642ebef9a83e899f951e935314c10ba4dea10810d38453c5af94c395e2d908336aa988a3cab3be909ad92e97f9be25dd1b4c3498ad1a510573509f7d9e2b6352661bfc6e7521c1829ba77e5d9ebdb6e1889c9e76cd454a29a20c35468ac44c3c39eedb1af298c49357599763bd52bc745ae98ae9a3f2fb87518ba0c533a1d0fedc0f8b408adef4e38812622ec9cbbd4cc21f8450e74de9f6c72221e5b0878eef6c89e8996a61bdd2bc0244cd21235a1d61db8a68e1882c314af499969c6db0ec4215fc01e1e7f8046bf77ec73d5616247f42c0b354043e5904ec4abc6de4984d7cb9130b24ad6918f7e1e7409d184edc5912e9c381269b33d84785db6991cb7dc6b7eedb70cff9730e1f42102dd2313577)))
(br 165
(br 78
(pk 3 4 0x1d2b8a4a6a7)
(br 178
(pk 9 30 0x6107947f091497f67cf99e6d2313efea66fcd83fdffd27ef631a53a733996c72d594d38b1fce9a67d9dc878a9cdfe57f3020d79fa3e74eb79a5994535a464dfe8762cdb5530f6d5ea3506857d61ae987e357314c74e6da9563ece4a57b41537ff5eccfaf1fa04357e39879474eb7bc7e436877ec248a8c7cf6b319c555a689ffd3ad36a70e71a3a29ce5cd2620c9fd5a57a92c39271e0246b3c1d664d9130ae78f9535ed26f095571080b7ccfe9a77f11b7d4c9b6b29c16f30a6ad3e1ebfb73ccf462adf29fa4f591893d76d278cce62aa727b7e26fe33a2c158d0abcf648751ba4049f3603ca3a027363974db6bc6a1d467ae2c9ec3bb89e2314e2daf7f61c923eda1dbe08fbded7b558ca8858568d6575b5c351f231d110ef92c9e9f275cce0a0153fd06e469b64a2161ceb1dcd41a725db1d3ea72d268ac98539ff3f7)
(br 214
(pk 0 0 0x0)
(br 154
(pk 6 17 0x2d298a49ad3337a8a40a2c85bd4862eb81531575e6fbe526999885fd7b52976f571f2b31f0ef3)
(br 194
(pk 2 2 0x5a6f7)
(br 188
(pk 8 27 0x282b28700be5815f61273d181359de65799dcabc29853a3bc04fb093fe50e874db9f1f726f966873bd924db10ffe51f66b9b5124f34f8acd67765fadaf5aaaab152795dd23333ba530a9f159e58f2f6a6db5b551b75504c9ba1cef32be833c88722bcf2daadad90b5556143a7e79454c75c09ef402d2cc45a868d70a13034a42b7b41de337dcf2b6a4fd38c49a97c2433adeb338d4c75c099af188a409a5c861a7b5a1fdcbb29c525ab7db7930571f009d3d665698ab6a1df70164e925267cf7c393fe633057b8da124f73afb02c10e1421df6d37a9a6ef798dc7e6d9548c9f01233bd99587f67bcc6e12054c737a8db08f8134f2954aab13ef72b4af6323902dbe536728ab43ebf087bf98499f775a63a01776bdac36deb85af70f14a1984c477b5eeb3d87ae179999ac867b4eb3d8a4637b)
(br 206
(pk 8 35 0x7d93e9e61ffc24668cff930db39778fb35c29df69708fa92220cfd6fb44ca1da1dfc898261ca4c43c4ffd1ba5d373e053a1151f4d55798aa4b15694177c223f8ae9c1619bec66debf4747f46143f5f6d0feb9334c1310b4ba9ffcc2d34a49b6b0395eacdaf6d5dc0b765532d492d3cb6ae96870264f36d92974da9cac9fc393e6e9302a694e96ff2c425fa2d3fd9bbbcc776bcf19efe9b799f94a50599a99ab0659d7d88bfc0b4efedf5ca3ef4ca76b61c7f1267b329ca7367afcc3f775dc667d828aff4083ec7dbc816c388d2dfc09911f6b6ff0a65b8fb0b5249af33112c46e3e7dae4247e656353604034a679ae678260481c2de639bb8e6ef199de2482b7d805954900efb564d223e14b69cfb87d948d768721e04dfe799fd4c7b010b986e1)
(br 126
(pk 7 26 0x3da4dfc632ec92594c6adf0265c9b3e7965a02611f10daf791192fbe287e3e0fe568fcf1f624a6d5b8f809efd399fe63fbbc225a72298e7f401a51c8d4c42d7b29af22bc44f2dbe35328e48cccee10130a1c0bb92e3af58299d493bc86f33b8b4099444a4eb687)
(pk 9 27 0xb449816f94937e9c02467c23132f605a7a502ff814dad3fe8233e8c7f81398e4f1d76fa26a511add4b66398069ce81325cdb1127d2e3f2d047d9bd46e5ba589d51f0f687821cf63249439127ce4eeff25c23ef51da729c42d9a5958cd7b3ba9c0b499f3ab1d27b7dac3d87ae7817f6f8e3e052d924f4d816fd53056deb7c0ad0ba4b879d5fb702e7c5592c5a9753daa94a73a43cd73438fbf92332c6e3f2795b4384bcc979e1c9fffc9b533baf6df0754cd45ed2dac0a3f6f816352a18ebd394e0b026027f41bcc0baacd6055302ed44bbd9dc9fdf0491495aa9c34baf611556f4775b25c375e01387b8fb5edf02e9c0aa67935b664d1c7e94b4f2fb0040f2ad310dabc499439ae1ece80adeb86796d0e4d2872dd03eaca01695fefebd98e107d92e04cacd3a71518ed42baf010fe9dedf1f85b2e64d394da1cf253ef823e529f60987db4c093c9a66ca0e50bfd18a593e093fb30cdfe5c6e6b1f6a63f9542a734e298125fcca73fca50ed0eda96b24a6460d7eef8507b22bd8acf27da5c3ed4faf36a090af3d19355a58a6b1292f33e0125d924f21409806f677159af4b32ef49325b258709fd0ad981444c4d7028f6973b84464eb9e5)))))))))
(br 193
(pk 0 0 0x0)
(br 156
(pk 6 17 0x66ff1a1ceb28dc394db6491f8e7b4679c58751deb87b9711848a99adb223298a53639279fc8d268afde01672d5af)
(br 176
(br 126
(pk 8 27 0x5984f7707bbb7f798e5be5d2ee3cdf430f61a11e05e7eb6546289fc084a5c9e3f6f8491afd27bcca1765d8cb1c52711d3cfde6612c1bf4619e7fa0dcf08fcdfa2bf586181307beca799c81acffd9ec3bb723dbea53116c8e143afd68761dd21d13aed36f34b89f61f9a92c76f90b2eb439e6a62db6e149e93093ceec71650291118e776fe233125c34cf37c29b4f6884651f839f311e461586c94bb6e36ecd2eee3f9888e4c24f6ef1cd47c21c0439471db8e4521583524d6d941a6df6a15bc75ccccf287c20107e02246e9f18aee5c73df293db37d8576f3011b5108075b1df6e4704e61a162376cac723b7fa61e0c36e92499b5b7687230d02a9ad)
(pk 9 23 0x138e1bcd3e7b3dad5f514b6a77bd65630e09f3394f91df6861aabfcd6874c48d1e6277c465609cf29862fe1db29847df6c93299c78a6cf970a70c2b5af2cff15869dba5532ba5c560599b7d8c8737d99a5c0ba49d3765d8da46f5ddb52bf43e510d37dfdb73ba3c74520404eb4f62d67ab1688f46f5bf4e9f34d9dc0b7c7db885a566b8a1c2affda1c297782bd5d28b594ff6fb3d8ed6c13bccd6cf2b49e509dff3e291d0276d2e5593ed6deac71d6af43808fbec745277b4536df30d8ed59bea6e23ca8b43b5b3594c3def8163a13d28fb1d14958db0873db56878e1fa1dbe7781630e9f3d81049a3e1edf63ef25943a53db92e13b56b75b72873fd833f9fe5646b30a0e82cc70874fdb09e5bf5871b474f7e39eb92d524f5632dd9867b0e956517bd8e611edeaf302d530d28499f00c5802b51c393bb7d8599ef3fa94c4013f99b7ce61251edbed56eab95))
(pk 8 33 0x7b83e7b9dc6188729b3d3edb9c554eb563733ef94c4425b16f4884cc375ef3596aeaf679be04df931d02d7b3dddc7e61e710287f76dd26d8ef99c0b5ec7e1f39dd87dad05b747f0e94c9612ed87bf196575b74192bffca051ca1d5aaaadd7ec09888977679612f7f56328e59daacf69dd35b500a6c17d429336442f714c084ef8fb11393d58dd36677627815fc9f49ba4052bd93abc699cad66f8154a4f74b3cd737443585395ecd782c01df04f57999ad45eb67af61f3a7fc2988739b3ccc29d210995df08c3d85b539bd4bbd79f6a510b4424d2594428ee0bd5ef588840a43398902e49ddb13915f3c6abd7b6e7932add6d58e0a4d7aa4d9e1237fdf44059d7bfd)))))))))
(br 186
(br 165
(br 155
(br 180
(pk 7 26 0x35d36bf678f64f95ad5e2f0a61e3c9c814a439a710b6d598ab32235de2a3ec535553ebcee1540e555d78a5924b595e4cbc81e50895ffe5552b4b3fdcca14214af6f53e0425083c2b55056175e2a9501ef3a1ca72d5bd1cafd325333d6c4cfc9dc563f5fbfcaa5f89c5479b74a10a03cbc0811f154b5022b3b805cd2e397d0f214c45881e4ff7)
(pk 9 30 0x9ececf78bba39819900bba2697004bf4d4e4ce0c04ab979dfa446caf4d8c3a7a7dbd53b4c324269779265a7f242ca63ba18fa554b91a5364b864367b06037e152991b76d58f272f51cc0cfb91985b39963f268f2f5677bfc577b43e95bf6ab343b31f74cf7f5264796e6f26bc1f5503e2a7d8fc08aaca5f855ddee53094981f767b89ee6728e1e59d7beb5796a5fa6add7a8abaacbfff329136ab155ba4d5fbd7de390a012212c0c8511399dc6bb0b284ad6af3ebcb16a23a636c57ad8cc2ac296e61e3ecac190117e074c0a9a02e873caec730253ef07b0658ebb5b2d414563ce876528f9ac0b26225fce5f8ceec8cdf2f3b9e46abac3e1af363ace4758c3de5b2c0c919dc72ef18794855ff94279ae464232462ff73864f1f8a48e0f85132315abcceff28f6334dda96a232f770d92547c89be3f057b8e48e759f446452358c4bfdfc47cce3babb985729829f810cddcf1670915d6a8b1deed26220bea13ddc8e991cb861ae5e226608a7e578f62970c2aae3))
(br 135
(pk 9 30 0x6355c215ea6284c879ac0aa64b2fc167714a846fc58147855be35dbd339961c579164b54c3c12b17965fa98a5adb0a3c19993e9dd45a7dd62b14c73d549aeceb6b62ae14f292cfade8dd1e2b3350ad45a8ad5c0a025f508dd768f6a9f8d190a7d7ab28465e4f64afdbd1b8ad1fa6612166d8626ba7c6e6747ebc8f43239be615313efc6ed314d7dab1ad99d3e627890fddd7717dfcbb431e591c3ad566ccb58f93424be3acbdfb21b5e3f2587f4bc262049c602d7647179d6bf2a23e98fbfb17d7e7e49b0f0bcac7f096673579716a3adf2c92783e67be0c91bcb2ab6b8ce1ea102bb19b98efeae90294899b95fc554b7ec6e1ba68c7324d311af1a189f8cf4c562e4b92ea6775f9fc621a15634dccc3c0a7940ab5268fc0f28144487a7d2c7b5f479d550a5c14c262e330788eec6e5f8965aff988196a99f5e052b25cf791218dd76170a5dcbe316b13296f3017aabf5324c0f00a9b5e2b333dad5268159584626b852508dc9a05bccef51f6d588f97c372a6d4cf54ff9e53ebe599de5e3e7)
(br 151
(pk 8 35 0x13c057b29bcb9f47bc5c7c2a45aac77eb638f93e0f4b80bcea6f2c858323ec14a453fff785635d94d79a835c5472125ff4e53bc40b0a4d3eaa8f27da36c0a8f90f3e8d5e59ceca7bcfad5d6c9f8f7b95518b744f1c3d1d62146e4ca35d93e0ab748591ebcd79493fba0c56aa6625f3852e610e7327f5e3d94ccc9a14e8fae50ae1cb8059435ce6eaf2162b7d7be10dd354c45769305615ecfbce73b2cf8150b3f8f6139af6121665991e755bdc792164422b32d38d7bcb613f84f8c909d1f1e596a8e2390e8f39defd6c5235da8cbea0114e17de017d2332816eb09fa48da02e3e29a73c96a971ef4910e2af71f1aa659229e94312647a74788ef2aaac862d7abd13230d06aa6be097be668f7fafcca0ad501e6f3ec91b5e2991a91d08198b)
(pk 9 38 0x3879d62935e8e9911d548c6a2f06afc6872ba32966b03d5cd7aabfc7e53edfe169c7d1737f548341b3c09e37b1e4acff770ca55a704bc9d60d73a1b0e18cbedfde2bc88547c3157359d61703c1f0c70e34930580bab9953f8f8abca7738adaaf71579113c257b33e4c04f38c993fddc2326438c7339221ecf0903cfa6fd1f3713e851ebf1786be646be1e5a3954db7a91afce7999f0da1b4feecfd91827cc05f33e83522129097d1e3f07df67f82d924f9b8fb9302fec02cec7ce0dc7fceb727f4c9a51f7fb30dc67478d39c49306c61b5c602099f9903d8d44c89997d1e4fc8592189b9cf261f73224bff7c793558dc7bd002d3a3e45fd763264c7d9b33e641f5ba9088b4cce26d2c1f4d336a937fe7f83d72bba71ed1ae01d32b816a14fb545ec6eb2263edfc45ef61508bd3ec7ee17932c646fc1fbf88faa9803dd2196799e4b5ca9bf9bff26d9fe246ac66f82d7b15afc47fd81f9f0974f36c38e4a77717c5c0f97aee5c17913cbfc39abbfcf2c62237498be5e469e58be5ef47aecc62ed34f89c79a5b18ad7661e736985c278b))))
(br 161
(br 151
(pk 6 34 0x60d0b9f0a078dc11f6bd5559f44b7f555ba8e66239cb741817dc7419879c4e6dae1007caf5556e3e655ba138872e9da3d94c5271c2d79866472d6cb661ff5eddb3cbde7b5aa2b1579d643)
(pk 9 48 0x2dbf94d7c5f0faec5616f065d5d2d9f49abe0220df2c6a1314b6e76b394452e6107aec5f4737d4e4c5f1508f926479b0836bd47c452e7d3f2a429903fed01949b39536171924c995321c55e2f94e842fa9f6d1e0b6fb3da737ec7e2a03e65ee514d02cd9365622bb2f1c9be2f8bdb7c2d53ea84f2c69ed31a560237d7c48e5f2d607cc9679af7a2f44ccddc996705ea622de8870cb6e88a5d8ca8479deaf8beee32a3bb63bfabbc5f37dfad6d555add4b835f2796e83511195d9c4464ceaf7f478abc72777aaa88e15a7954ef9f0b62e3fdedef0934d7f6355c04bb9ff7a86508b60221caa5f30cc985f4f25717c3408fc78bf7b1fc5c86c30adaa30af97a3d32731c82a6cc37eff89a15bdcf69cc0454d66193d5daa3f3382bac7f1c9de669b1dffa398493b9c487ff9adc98bdbebf53cfd670b1025e73a4d4c4986c7934fd2b1dc5f4c1eafb37cfdf58d5103faa2f087aa4f613fbb84b4711632667306fb8eef7fd81ac2db8510c1f051c3d75fc4afa6c723efebde6217d3e75bba88e5366747aedfa27))
(br 160
(pk 8 31 0x289495485afcb52f1aa3576f11b849fce709746853facb9cbd4c4265fe659653b88d2a616185e02fb0b6e7389ec2afa3cd4d0f0291bab06dcbb5e42f5630cd4fe771fd1a592697b7af35f07df6cabab79b7aa125cbe3c5f7e8bc5f17a9a186b4b1ae0a2d9fc6ede99486676870ae4d1fee05e14f94cb592f9dd49479f5fe8d3112fab3cb32aed264bdbadeb5e5a91a4d2a8c51efd4708e85ad99c6707d7e37093f8123454fa3510eed853e6c2b2739ec87954464e2474794f4ce91599c4645b6bca6436ac544dd5478c4c38b)
(br 151
(pk 5 21 0x1e70b67de1b765c97edaedaa06534db21919d6b243dee21caa8b1aa851e47)
(br 178
(pk 5 16 0x13587e60599c2ef14993dbebb18a7ceeae51fd6105)
(br 170
(pk 9 36 0x6d42f2fe651ad7aca7cfa4af2652c9a3f6b67d24cd6079585b35c043d8bc8af1c3ca7de61e35cb56bcca6bcfbaac7fbcbdfb52647689d6f4c25d0b6cc38a8564bd35f8b846fa72dffd35b49a7d65db3505e047b3c816f4448596af78495db191ecff976ffe8d399b1f6bc9a0a4cbcb1f82e7973e55568785e439b6bd8d45b6a91905d0c2f13f7e58fcc8464d7beb57835c2d137cfc3f02594ca874c731fbefe90f073a6538c02fe986042a0b32ff2784b0b7be150b02ebc1dffa35dbe7f7d8b64d1d5e5b0a5601e5d0e07816d78d76b643c7bda8dcdb5ec6b840ab731590b6fb54effd34d98e6f2d63e399f934c66b9b543748d5dc2300b3c3f94ee12042631dd9fc8859485b9f3e48fc47bcf6db19ada1935b03eee7db5e2b508a40f2e9804d5df07826131cd0ff46a6704a346fe66fa85e6519933bded302e324fe446a37ec24896fa05661f71ea93ec30280ff8ed43213b23502cfea624c5e3c625f)
(br 180
(pk 7 25 0x5360e8f85a1197dd63e931ad9e5acc80aff49aca16a6231f810fdee2359410947c8d0c8522719564d76612735c8fc11f5fb6aff1aed6d64ee62188adbe3b542df01469dd9e4f97fd1b97cbc53bb47b7aeda7cc311)
(br 145
(pk 6 26 0x34c48ce8b9746a26460acf2163109d2e154ceb5945e325c899c1113a6fd82784ce1ebbfa5f2f1da35a9b1be24b9b9f5213f6ec5369c7b7a63edbe435618be869f)
(br 183
(pk 5 15 0xb23176de2fd572e9f516bb2fab8ae627d9fc1f053393576b29930dfa2e9f)
(br 119
(pk 6 43 0x3d71a910b1a76b394ba43d09add216a16d4f2daac6b35dadef99d72662da4dfeb2f793cab214ca6aebc6e0657cfb6997bdcfa618fa7e9ae046f92ccdbd76c151b1e05a7dea7f11)
(pk 9 40 0x2b24cbcf69a7fb3cb0be2dead560d702d795d7e3dbd5fb2a3115ec9b68d04bb9f6d57b8284e5d00bc46f8502bde62a1df0aa302b32b814ebd51fe36bc4658fb87e964c91a3357027d9aad7a137b8288a6ae5aacc6521af9e1cf1a79be46eb628f93f1b3d2f7e133471b86d6daad7259df2789c3cb1e59518b878d8c9c835ac7193c022eee005d60a4d14a2ce78c29b9118bf88eb399c5b56ab2d496fb42372d7e988cae565e636182a049e35c56712afc8560a61be49e46cf07ccef71eff7fa4988d1736e7b7eddb216d6dead566db55ee0ad796af12e84f1e3f91ab2062352a9e55c4978388ba5cfeaeff35b3c9aee7bc9827f5056ab115f004fd4984ebf97592f007f74c0b00bf9c4fd3f74c0b3fb241f2b3f429fbee2362c6e6db7a4c9134e3c5a988efdb30deaca7e83e77934ce931b889fc25333e06d9c4badb9e58c90f13af83ee3ede99cb5328ef2eed9da8f4da65ebbd4fe46aba7df431849fd216078a4fe8b5fae4c6624bb331d90ba348ce2737ec56f11b93cee223f3559dee7d84f7676c11a97112ee34213893d098a4cad78fb03fa2b02dee43cbcfe6192dea5b)))))))))))
(br 96
(br 165
(br 135
(br 156
(pk 7 19 0x7f572b0daef648dd8d12c886f7e2b950afb52d46ecc4fdfcba2c2e1b58d17a5cbe1712f08fbce6715bf74a39cac27de9b284cddc9f1973204375fba532c949846febf7b4f5c69ddfb00f297954ac04ce74129353)
(br 231
(pk 6 22 0x2a85d2e31f0a7d3d6095c7d8f3d4aa7d2be39dc1be34ae7d7ea5c0904ac4fbda55268ad24888aa573a007d51ca8aecb25c74457c5e3cb0d7c7e731d0754827b)
(br 204
(pk 8 28 0xfb4c947f863721e476492192e8af3cb0125e84eb08a98032e0e527c242a4db508813f4d66be125c8c805cbbac6eb502bf486c2dbe626d5af29aec192167965e11c28ac7b3a058f08e14447b0161cee61991588ca84eb5f2653e31f780233fdc22b7d1340a35811d7cb23498aabc22fd5560a7be15d6316bc66578e1d17324fa86b80953f4f2dc32fbabd6e8f62f1d5705439b4ce96777a80a39f45716d5)
(pk 9 26 0x962fb06533fca191a99d1e2f0c75b14c72ebcfa14e6421ef38c9f53e04d7f8429ebd7ece501334cbdeeb0b9323fa65f6ff35e623cafd3405fbc83be771ed2a1fe0b319959ab4b8b5a116a5ec2c5f7d0af1c5ad1d70d7e7057fb044708f34ca7c85bca840823a0bcb648136a99d71a8c56e8aebdadab85f6a35b50ed415ed7f444c274111dc31e7ebe5339ed23dde23229fbdeac739d5ceb2f85cf612ff4f5cb85c27f309d02a87fc442e054d0ef4b0c5ff9c1e5d0bee09dc993eb30975a85020b814ccef4223ea062154299115a81e51556173acfa43879f53d8eafa17ecee21c2e7f49add116b63a66ff2b0562876f9dd3266223a1710ef2dad80bff54e74ba0add6a808e94332225b934eb2f015e48e3c9d119189d6732dc9a2b337a8f78e0a6eb474c8bdfe3110e3db9c99676b6f682e4708bcb6b62b3efbc0ca08578e7d27d1def1de7b757998f6facbe026bf5b57e1e0ebaada390d423d85cfa024d8b))))
(br 155
(pk 9 33 0x570af42c6d631d775b73c8afbd07c9b7d9427ce1d3e962263313c69c67d508f36a661431194dc307debf730eccef26ce74f7a90cef63298526c53937a936ce2b64828112ef1c215fc91992a64fcd909f388e859ed14c0bd46750ded044b418bd58ae7c98972ce53011137dde0f993d244c5e22b94c262e91d0a27b98a7777e7c91339a78b97b25828bc8c77df93ca7fe2791be73c4f12279989eae4da326c4e33cf04e170e9b69c64a3ee8ae04557a8553ca7d794e245bb315a18c34e44df01f777031554bd5be4b709d9ebf9f5ba5d37caaf262bcdb3adbec20ebbc59ee1a5a6d7e4fd08f2f696e13ebc5aeb635e2b85f45519a3e383ccf9552fd42580aa911edaa3eceff711d72a5295194f4c5329dbd1ae46f7c274097ed2e2c7ba5b5b3e8b816a15ff429704d6cbcdf5edee5333010570f18cebb55fb413bdee669b01770bb75dcc2d58e35d1d3ef703edfc63317387833c3297d63a1d2f3d5cd5c6ac20c8c9998294a24ff4e56f9abaad846e4f9e93b947c6e8bc2f8799)
(br 151
(pk 8 28 0xa8972e471f5e27cdafdfebb2313fafa5126ff55556d7e779514e5ce642f08f2036e8d7a3a6805ed27caccdef6a9ef3dea6bf6b67588fb8022b3ced5af3d9af7bc9a7d849efbcb54cd7ea7ce298f3b73ac533da4d4733218a723e29dd714e5c446ff4b9ccc446eff124a773b356e269b14efc287f75a6456b9479c711f524c990c97ee9975f1af3cb54faa62b114c99c127cdf4761d7e5f298d532460cd0926067c53e3db72915e6ff49ef92370d4cfaf21b8fae44397295547b118b)
(br 119
(pk 8 23 0xa55f80a2c0a678d423257c4bf135a2d1374a0ef8c7995712daf5382b3c1f7abdccd2e8b471b93475e36e5af7a9e40fa6a7dfef710ef789aae2f02988967910e2f828b0c7181f66fe2bb7c1405879cd7e98cc441f78a337c8244cef47617f7c83f767ec4b12fa4ce91f996357e2f69933aae763337ba3e6c8991ee95579ae7d925f218fef4df220f8038f323fc0e79bedecd86e4311bf4265d184dd23e314d879e9ff17b18835c42f96f4cc4424badf5d79727c027bd61c18bc6fe24b8dc37e75fa95afd3f3)
(pk 8 37 0x616bc49a71e6095c741b9d8e06d1244c769854da63a1623851e7dc9a21c3686dcf770c58eb935fa87fd78feb5013e9ddbf869ccfa15f13f8cfc9ee3be98ba2c0b25b7c5602d373b7abd813033132b9f5fe930dc1f6f441b3c6d44cae241b73c881921dfc2e7735aed3ef9dbb0e412f1fc63242e9ca828995fdf0ae3482e7d527cad169e04cc8c4eef94fbde8b27d5c4e113a4d7320f845fd920c90f50b9c6f8c3f8bcee241f635164ce49ad2ee77c8dd7615e0c6fed32bcc83efd8feaa93013393214579e4ce4af61733cddc7d23e899ac273a0108baec6e0cb08c5169f114ca319eb907dfe3c4c9118832f75085fa6574848ef14b8271be69b17cfe4773a2d8d50a7de6bbbf)))))
(br 151
(pk 6 29 0x56de7ccc5b1597c55eb75fe21deb85b3fe0cb888179ceb231f6c8fd4fe130d0bc8bfeabf7bd163f6851a412ff6cfd2fb6c2b25d7cd4c22fb0954194fafdf44e23b5e2b09e3cbbf7)
(br 116
(pk 7 26 0x1324caf8c3698b90d7628e994cc3f34d9fb7e34e9d3c69ebcbd3d4526020af12335bdcf9993f449343a0deeb579f77d8d37dce51bf3e872b1adea990c8e7380aba3cbef5c6bb7aa3c8e23204ef64671639de664b056f95c5e8b6bc9ae76ab8269fbc18733a65f468ae46847ccd4fd31cf91b558328b2b8d4db1d7bde627)
(pk 9 38 0x63aca2d8cfe3a09c5d3e4773a641576a1db94c3ff394d9cab9478bcaaa17aa6cba834e37a0b61d4bde9557dfe76dbd10eff1d618a7423ecbd75cf2461453829b5facb19df08db17e98d339d5c6ec750a658721bc57d9ebb7c94d2eb3e635fa68d04d82bf27addc2229f593ac5e287510bcd716a623ed55db1d156fc458e1db290855ec2f2aac7b0bc08a9f435c0501a51cddebf2f63816794ed1d3e872e30bd5c0a028e3197ebd099e6db0560a4d76cf385be468cd10afe0edc5d42679613f1f39e65c5a8c476e3f7132158fd428c10a41bf749dcaa9779a18dbd30085f8c4e34c15ad95cfac3b7c19015fcc89e84cbc2717074a655c22f3ac2e794dd3fe8432f0489c859863abf29bdc054fef1854231216bf2e90c9ecf358dd769f7bb194cbc631d6f9fb0f863b76790fcc9966c72648a5dfe09c64ffbf04d13b846244e514f499bea638bcb04e572e97af863a34bfde09cee998231ac3170535))))
(br 87
(br 165
(br 78
(pk 8 29 0x61e03eee26e0dea07efc728985694a5bdaec0bf58ac12ceb91b9ea5dfacee396606283eb46bd48c9f6df046a6c72375f8cd4f18c5afda97eef0c5551eb68e8a64657b159f66b80fbbb9c666e058acdaef88d7dab82bfa46bc46e554b19bbbd5e205848eeae5b8c54ac68df199c75af2e8ad1ebd8e532fd9f6e61dc1f7daf50659e5333ada12e91bb1a058e5be23273c6994f29c4d573edd5b44d4a9f0b8bffde75d8163d9cc9e554309a29efaf6ff092e8099fa4664cce68f6346e5fa64ee1202469b74807beffa34bf03eeeefc63902c86eb11aa70d20bfdcfab)
(br 156
(pk 7 20 0xf88b084a2ceef79543c82695e0fafc452e3d8eebfc20453bb958fac274790acca260fafc5c7733d29970995402fe3f95bcc374c7338f3f6fc022e1177008904e0c467fa53f6c9370492d9d1a339b52b153b9cd875e06d12f107dd20526b92699d4a376bd8d3fefd4ca5739bdbf7746a158bb0b1a393fa653c27)
(br 115
(pk 8 30 0xa89907f196e1f7a99be5a9c9e5b889322dfd5f2c9e63cfc2d4abf51f27d34ca13953d50ff40ab6fb514a9dc3cb5757fe81f020784e35170550dde08d98eb7d16553298d1d0859eff27a8f85c2721feb2c61dadbe0166433f62dbd1dc7199fedf26a9404a8243ee923a343926c260a71b1dce7b75e6bcac0f93c44748d2399d70927b4cb3bdf6a958d32ae5ce84c6a05b5edf21c111d07f615868359ae46ed5fee1e730084718d70550dacef70f7aada3a157329c87119ac75e479aad911f61de6468162bf5bf7844d5d)
(pk 9 30 0xa1829b556c43bcd32391ae373f849fe374697e7fbd896aa7fa7f7c35c57af0aa2795ed5f6a4d7b287fc741be86b8488c728f74a6d4a12bf513dccc18dc9f8c39637781f7b4bf673f475ef93c2e63e18a54e2374c790d8472d592c312b90c2e3a474799a4c6f7b26ffc26ef78cb76f9eb674792dab615390daf1fb8daf732da25ff5ab1b9b42ea72b83ee93194659cd732987f7b50f5a35866462571c93d1ea72392dfb3290dab6bf9c1a544699e132646b86dc6d7ba4b71046ec6e16583e7799cf6a13530b74615b598366c66acaea5648a8d761c3e778d5d2b3993dd5c86bf49abc6bd477bfb3cff931f6bf7f8e85c8cd6312bb1b1ab94dc3a7f1bb0e6721b259e6ae4dbf1e24ff46e67632b9fccfc4d5cd8cce46661412b1527dfc1a57a73fc7f66244b539d3faa667b7fcd343315b1bfd369a95ef523d4ce6f34c8163e98e64a8e4fe124f5d01f2aff02d2608fd7338cc7ea03e77b0f8d1a7ad99bf8d7981fbf3a48b7feadfcf567067bf859202ffcb70b99d0c737aaeb3cc18fb8d4d098672a970dd799fc481))))
(pk 9 31 0x1425695fb7637bd763a46b7cfaf72ebd4868225c1f02c2dbf38ce2e61a5d32e88d43af6f972958ceaa4d39d0c4ce18215f56a933ee515fa6416ec2223a07d67aca9cd18cfd2339c3efdde7f8d751279cd964d39ccfaa970d7df7be3fd3f9a71e30f3bd42e7b99ff5069c1fc08ac59df53897f5cc3112e94250feed404efff49c100542b769cccef235c889947b7a9e4a9fa5199e7157dc7f8174e5bc2d5d588c3301411d67fd3997fa6a747bd4ca46bdcfeae0e434ca2db9c8e43c0b512ba6d26df5da137ae76b5ef5412eb090cd473b7c4f66317bfea47cfde3e0c9fb3e12bb7ec44ed4b86fd087d044f7ba310e8b16caa5d6503eae53f497e33d3173f42aca3adba0b56648d772ec6ac14c849945b23fd138c62302d7f39f626c119f54ff468cec329ceacbdc46ae610d478d40b531ef07c967d84b86396f8d5195ca6d57b935ea372351e03ea1e765f3))
(br 78
(br 174
(br 213
(pk 7 23 0x6f8884e435de5caf4c828f64faa1ca56e81305f2bdd641c767306e70ab6e72dfde933ea090c42864e76fb6e730b8bc09858f2d9ef66dc50e58b5b55fd2b851ffd4215dbb6de8dc9a22c75fbd4afb7f30c505dd1e35)
(br 222
(pk 9 29 0x5dbb89d3ec7dbb9c8d0ed1f60edc287e76b67964d30b16a17abc9d71e5a21fd0797fa469751aed8e6181e3709235cdb3eaabd430d19dde617350bee7459878a4b16b6f50bcc8296eff222f399876b749fe1f509ffb708bc6fc5523df1ce8c03be143599a8f91c190483e2622357162192fd36a7fa1c9ddbe7d4da680fbb8830640b1c82cbaec6e14d18f2f7dfe62178a2c537d61fccfd1dc883e734795c99e91888f7d760c841f9a7cf5bd54cdf1c8502eb1c389192d62aafd98e4c398ba5360a05a6499531bada731577d3cdf0509f1a2b80a3c8c9b6b60332623fbe6fa68dc377f9dd6e4afc6824987a3d327702b3ae5b826097eb270e333d605cc4607d4c146eead9cd8764df8f2c12444736c6a5cdf4f3bafcbc0a551adccb7298d700fac163cb2686befdda346c41468f61d8ee96788eeb9be9b532f84e7ef88dc240282138d51e7d2fd10f64d3999b9cfa3761e6f5da7ebd53c4682c477b634c367)
(pk 8 30 0x2a93ca57155ec75be734602078d71b8d4be672f02bfa5b428dc052ff31ecfaaa232734585e57bd475c115787b7a029cbd4ae4d5db7ca63511961cff29214a6572dc55b7d9baf7d216b6672ddd5eff03cda1506d46ef9193d71e17fd5eeb11a4668eb814a49b65843c29e4eb3937c1614c28103e6e264f3eb138723eb8733eaaa156675cf2dc3ccb1d06d6cccc3dea3367bd8753202dea5d871545c46b2d7b5f08d5fb3c0412be573e5556b6376388d8b3e8abeac3b7af1f31eb0288f7c0b4685d9e13aa9878d71566cdf677a8abc4257b1ca871a635cc6c1b01ffbce05b84ef5f5aab7d19878d739b8791a82de866aa08ceb552359af62afffac55b69fa3697c5bb332cae042bbe61e7e82e8d35c13e6c6a84e636ee6dc1ca6ac3)))
(pk 9 38 0x39d05e52e61bf5fe5389556eb5bd7a84df4857e05a64bca37fa9730c5ea27581705adbd62937c1b4939e3d4e55d7ad5e419e520959af7101daa130b8d5ebcd5f3986f302c048332be2f9af1b7e809069c2e7b26fd439660b8e89c28bea709c52e7ed94ee72d95d167d049dd1e1711a3937ddd8d5d94c446e3b8b94214da91939c574ed5614eb62363c1a29eaceb023ce8267da9bea68f6adf439033cf8e36b1f1636299d15dda6adce73d38ea3c2eba6acf6237cc0d1af3b88cf39b53bdaf0a128b4790c1a36673b41b5d1bbcd4e5e15b0c5b06cee1786f5e711ec97d591ec379af81ee5c8ddb638e868b1a70d5865317f56fd1c994ceaa093bfa82221a31dd7d165feae0a3caa3b96c4e9a04eee31ddc5e2979a2d323661bd4a6fd6ac0d8f33f70ee314cb9c8d6acf7f317afd908b4316d345ef51d02773a68bacbdfd7))
(br 195
(br 42
(pk 9 27 0x4c9bebd8a49ac939e31c8d8d4ee33bcd86238392fc62dacb9de6a3fa3cd4d0ce233a340ded5cfab0e45f16c86f3f70d0bed5a69c4ef1eccdcf4e1191cbec6ad36080dd59d677bdce2ff5916dce2f9edaf2b11705644e2875612ff36b64ca16dafe70d4bc0df737dab3ed39fa0d53b9b1e113cbbe2875ea77ef9c2e0a6fd559930d851c5aa19cf6ebccc29a31343b9dc46dcbd1a2aa9c6a975091aedeaca7158e4d7f3ff8c2e26f75e471896cdebcd9e356acca471885fddc4754d7e9dfca7a2177e9ab1b234526f685e663959ed0bcb63ef9c232866bcc5fe390d31d42294f28b77f5ce17869b7847d9898e5a8d9ed02dfe30ef42e66c77f986656ea39ce7217b1d4e57b5155422d94e867b1545b026ff529c5d606d91fd8ca5d8d06ff4fde7c65389cfd12fbe7923453c67b74392ffb10e139998439dadc9be3938b3cf6a698c8c994d599dd6633d8c6085)
(br 60
(pk 9 34 0x5a8bc11f6f57bfd6872d48dab71069a1d1c6a670b89a0502b8d391d7c38a9c29958e2db56675545bde1551c6c73e1069ef1b5ed17eb10f74181b4d23be8eef68a6fd3390c8e7709334c9862fd385c0d18add31c28ac5e651b36bef45fb8388b7ce5aaf67eaabd60f85e8c8e5fc2350be8e393baf6796e721869eece1557d35ef459b52578547bcdad8162f1d2f94c56e71bff28f5f38eb1c8e8f3e97c30af84bf5098c42d399c6af785cc71d1b1e5c5b987df716ccabd8fa0aaa8b3f7de3a6d5dcf76191a5416d7c2afa435ece6eb089e385b713e9de2af30d83e9902d7b3339af9ec02c2bccc36ad16c7538b63a53234b515fa80af7fd7ad92c97c4e30dfaf790c8d2788eda8d88e5f5a8adceae1a1fb611bee84d59ae10d9942b08c96b933a497dea2b0a9a14f7ccedd37d5c779359c6d7439c5eb64c26ace4c32f91a3bcac0b2795cefeb188178d853bbda3bc365f3daf621c59ef75c1)
(pk 9 34 0xc3a6665ea29d59d60ca5c438197f1884fe7a11ec0aaa0d39e3d763a8b03ced93daf3b555b06450a5c196385d5a9caa35c25393cb61c8902a645c4fb2268ca5b4b85deaedb0e7d5923b19416ac1b5529c340f338d54246be1374f2627e491aed9e3a1718e34154c2f2022db2bde4d0a1c45b0abea16352bc6a5ef30f255a735f42b2f533a0bdec3050c1179426657fa5f3f98636a57bcf0a3def1a99c0a59c2290d1d0ba341b30def231aa6de22f79bf55c230d9be1c86c5f32e18323107c0fe7a8a10887b7d1a970a2ab7d3d760d8e5f446a37b06f5bfd37d340b634fe8f2f9fa1b5702f98366a95f8c30edfc6296d4faed802732362e387a3e38374265fd512edfd1e2b61069fb4e2ed18a4be2f63c6824b66323bd54e5f57591fd86f3f71fb84363ac6a3cae2dac9ab5f138be1d1b77)))
(br 60
(br 166
(pk 6 20 0x8667ef99026a16fb248ff4eb0a8f1782b335ed16f784a67f5f65d9a91ece1320f749d0e2f309d26fe853ad16bdfac138b9dcd5b0cc26257)
(br 153
(pk 6 14 0x2bc27d7aaa9d771b7bce66745a3c5e17d3185551e2f0ba2cafb508d7c5ec6b7d1e437a8b6c38eb20deac7685)
(br 192
(pk 5 22 0x668eb7526542fe9decb52994f1e329d21b562b7d6393e15542aa3a6bc427b45b6159)
(br 231
(pk 7 30 0x11679172341f4c8b6768f60a27ad7f53ca3608fbde3a05b5b3b5eb88add0a531ecae7d11ca77e996177bcd76d74cfd2b11ca7ee3ef994ee2112d81a15d32f34e2c093b8d4ae8e174fa2d8e3e86a1aa933642ad0e3df38c71b13ea15553a39c4f765459da2d9cccdceb3ab)
(br 170
(pk 5 27 0x3567b50b7db71563a794d5ad45ed6c1f5ef091bd6f7fe8ea3c6a0d3e85ca567268b657)
(br 190
(pk 6 28 0x86cc6c0f299cef6aad50e06ef6c24335c5558beca6dcab0d5ea5125727eed435c34da95b7c10e4b1b1d5ba7791a95f6f7aa992a733d588e9a711e6abee173da7359)
(br 176
(pk 3 3 0x6dff7ddab)
(br 184
(pk 6 26 0x6561fd3b986f326add2bafcbe9f1d5a8968cf7dd063dbfca2bb88ac0a1a08f9320bf0a935d832e1fee121bdcbf6e2f9a9ee0dd585d55ef)
(pk 9 35 0x394747b75ecae371ed7fa611f563536c1f1d0d69af986058d5bad0d3ebb18a6c72770ba657b335082ffab744b91f7c43bd635db5331578dc1ab903d77b7a71d02c620f8becabf3b918c3355ef09a6cef335656186be9918a7c85add614689e9737dd610e93f109678dccde6bf3f4e4fd468e311d0b88ea75f2795b56529851599d724211f07d763d88add196264875d74b9336e92e9b9f12c55a4299311d0a1d2add0629eb64994b3e6f90e46993f4c4df4bbf72493e3d80afb5a8e8c4a65f90b5b024df4b4c8ebce4209395f8f975b053c70ac91b576a7bae2d6949f1d9716a555cf2975c252ea74cdbbfe507226ce518e8108c42491a129903ff4be536fb30a611bf0a1205377cb15567783e6fb2c5474966b9dd7b33af84dae98d895e7d94dc35d8a9946c7b113b5efef1e7eeaeaa7e852bdc3d68d1b06edd2197c288779e112e9cc76536a1a5bb4d6a16e8c4fdbf10f84725f3bb4d6a055ba990ba35ec5a9583472aa9a69a733ac6a670aa9f1ba4d76125ab43aab621d8e0d5d7c2a74b96e732695cbe671ab88abde5e2a91c2b1b8b)))))))))
(br 126
(pk 6 27 0x5b4ca661ca13b1a4f5f9fcee311ecebc7ef5dbd4faa72ba848e8f34ceebe633529cb631fef985e5fc20d13e8fab)
(br 151
(pk 6 21 0x24c992293f1a742670f759be48667f44dd3c794e6b73f8ebf0a07817d46c0a5b01708daf503c8d5f9ae1149b5e56a28b3e849d3aec6c8ccafd458b6a22b0d1ac4e5f)
(br 118
(pk 5 17 0xd33897a2c52174622bb499fc5264bf526bb469875e8f0685c4d7d7aa2c6c1761bde57)
(pk 9 36 0xfe1ae9a4626d2824ffb0bd4e20b9675c0afa3d4aa877ebde475babdbfc5e2ac199abd475c729bef2beb0b03ecf4da2c9f4a4c9986e8d8d4ddc83975565283e62fb4f7b2c7f07c729b634d7007dffe1aefda871b288d46e559fb7b799ef1c3ff4bf725193f48d3100adca5ff5edf6978fa3335d3c607d4e1a01618fa639ed7b7ebdeff45b28650fa6866469878da6d0e2ac8dde00332bd88d771c9965f1b678cd328f09d7b2f8edc837d24d19a3d3639156297794a62c6bcc9ea38cc3069c4cb84a51cb398c4906d2fd63fe946ef127b0ebcfd3363df07bcb53dfeb88d76b1e64bf9f06446a793244c6527106979efd7a1319d0a43fa5f6348e7f7a807c8bf474cd1a124cb39967ee0d9e21c4df125dfa129967b1d3d8d045193c31fd02132f0cfd11f54267a9b8cd2bcc2f284d2e12721b947c891af9c3147c8d9fe9fcd6c6808165f6f887472fc9397a131c3431f31b03649bfb39708fe8e390746d629b09784bccec689f422938bd479f7d3836996c58cb0e9b78b3d26c976d452ea750c785bad6e651aa23947afc5b7e8b8bec3027cc9351998ce6c668e0d1b011cbcd45422d9ad9e619a85)))))))))))
(br 126
(br 140
(br 159
(br 136
(pk 7 24 0x3ba5af5e316d65f1d77d06a56d504c3cf959a0f89174de46b5875c8b5ac098dd92691c596a563985c1538506a1b3481332c137a9c747b638b6eb08f7cfe42ddcc2b50c3f1a0c596435e8b998e5a2f37bd6b28b2ab3454e61f8565f187f4ec95cbbca2417f216357986dad8a48b6f4f8e8f67117a9cd205651edc761334b61bf356a734b)
(br 115
(pk 7 25 0x1044166f5f867ad96f93ca6d6d6354b8d76368c3ee5183e7d835af1eb44d36a55b51bf67da92a74f748cf7ddd1c479b32d5656d5c93dbe6b9c379f4987b1ada8e28ca4bec77b9ad119f68b65075b3198e552ad5e73c62d866454a658f6858cdc4ca2d5f1d6bc67166327c153904bc5f231aef874bf64b90d691d25a0dde46eb7f)
(pk 9 30 0x14cf47f0db57ca6ddd6346eb6834b71de7e052ac0aca16dccc619ad0a7ca0d3aca8aa2b4aa481dcf3bca7454e0dacc2835a4678518cc3c6d28a98342aec6e66779464fd987b996e75ad5254bf68be418f775762d83474eb1f94ef0dfdf8cf7956396a7b1699b1e796da90c5e5ab5b38bd63a04caa6df1c04f09945b068f69606ece88a92d9acf8b0418f23442c6479d6681e50a0d458d98c6af4585f2b654e45e3917af355b88b65b85417341b42b0f0c3dc44931d28341fa3cf265635df04cd61d6c539f8296e6d4a9878d7329c58ec22d834e6962d17e9d6b2661c5a546ef93328c88c815c47b2dd496b61e53615878715a61e931bd102b1a2a63fac7e55529941aeb3d71652998ef0a0d465ad8f8055ae1671162110fb36354aab8c838316a867eb0c368f0e20a12719d53b1cca2d38869bc2b643a0f5e5941072ae71fda41d5606ae22d9556d0aa71791994fb3786d963ae2c44232de5b9972d56665a9552cc1b1aa2a48da7ca47a306947f0b1196d4745b5932c24999bc379a29c44966f79b2568f35b6af32ccc0a8ce6655fdf)))
(br 153
(pk 8 29 0x19a2ec6b2583678d5fb092e97da12b2c7329cca21c89748b22526730546f32578bddcdff91d31a185ff51e33050b9656bf5f27d27b798d961e4e444540b635f21b49bbc6f2d8df5a334f3c813334b66f97a4c2e652d42f77638e85acd124fc66932cef52af8ef2febc27ad594781669a71fa5e5a9418d43677a3c2ef945a582a9121b3ccac76bcfaf927a2ff5c45f3d82f38a26cf64a9d26bb216372597d69dccb2d434220a23cdbf)
(pk 9 34 0x1b82474afbf9bc13bf4e796bb27a099e5393c7f6695638ea0af8fe86170a6b6e25310bc68b30ffa3f48871a9c3e1fca1c60a2b9ad6db7613ca307d7f01e8ebe156f19852ddbebb7e9b5f79c48d8745b198e094da4b5422a47026f5d7622a76190c5fdf6bc7b38a2ca60fb1d64d223e117c8860c784fa744c86e907de2fd498177c8dab3667b341688be30853cb6f9d623a79da4350ad16beaece2828f5145b28695f05827d3ad5d954cacd0907ccddf0b8eb3b58e779f57c8ddc5f0fd68970b8ab0b5f30f0a2d0f86fef379da2347bf054e475a3b3c861761177d65f6347e3726dbc5ab1f7f11910c59fac6d6c29ad9e64ca68f02d7e3605d331507c7fbe1b37e3fd5916ac58d231c98fd637f19df1c5b66995840b3f90d7666afa3d7e5e06caa659de66f1092437ad9ef9c6c2058e4fa372397cefe60135f4586cd41699214859d7fb8deb3edfb6a80a3db577ce25453efa58b4e57e63773ccbe7db6a174729cfa8246ca35029bc8d76d56385c748e531b0d)))
(br 143
(br 159
(br 102
(pk 8 22 0x11d1ec72ed38a5722af5ba5f17cd47f46971d6bcfdb21d113238d4fe3b379ea51aea4b0e9931e3e094e8f15ef889b7d9ecd1550ba747a653c4b8dd1e669f1114396ae3ef5c8c52f7d91d76fcc4f0ac73fa4747bccaae22cad1d66bae3247156ccb1596a632ef236b6159f410a854e9de35a16478497c3b4382b4d0a9d5d3de5a81314a65c7dc41d7f666f9ef71b21439e5876ffe9689a37441812c5d2f5cbe8f07ddb5cada2d4637634b22a6351958394e42a59713323b108eb7fcc2335b7c5237114fa6e6e3)
(pk 9 29 0x2c97d8d1e1d2b090757f7d9ac723f6e1da701859bb1cad7bdb716d3bd7e9176b5d429e6f7cea66d541348fcbe4f25cdc059e46ce634fe4612f5b3cb4721f31aedeb9b6974164809684b3456c39193ff4973fa3e6441df351f69ebf915998a8d496bf94becf370083ae8c07e60185534ce356aad01539f64781a9532fd4d93fa4ccc647ddbf77cbb460033d88c8d58f7a225f1b593be123936efe7584463f6f99b88fedf1d6ecc6950679efe374dfb26fb380dfa01bf53c61e8da4df135645f019d7592f8c5a3a754db8a65fa33d391e871878573df2c3a6c35ef9ae5bb54fb37d994ac68d4ce3a652dd36b691b49640d87cc462691bf8d47f392ec0d322b7e93c24cfebb1f075fdfaef11c0aaebdf6930f7ac2719be8c11c604ef1d5686f4e1cbf52ebbcd19bbece1aefd3aaec52c396b1b043de78b4ae9b47a08e919592efd4f0d49e47320dd681e1647b7c7432f7c24ef3315874e4ea279ac116da69979a7cc3a7c9abb37ce9e6ea9b088ec79e605eb0d79933e31fb04ce5fa7b9))
(br 156
(pk 7 23 0x1bd8ec6bf3f8d71584a69eb460fbd4154717458df8c7d755529e6c55da86a5ff36ac7c9bb3877aaa3c8e176d565ab4d9fc0c37b6e2ef3f5cf5f0916178204fc88d57f4118ba9c1ffd018d4ce5f4f)
(br 151
(pk 6 17 0x1e60cf8fcba5a432dd7e8ebb1116c7d2aafcfe4d142b67c7d223ec79e45b75236876688eeb334fab7406bb3b4445b23a9d3ede8b)
(br 174
(pk 9 31 0x7d0cff44425ce6954056d590a73338ecb9a58d3f6846ebf3ffbc099fc55eb753eb23a997ae66232f5509cca0c7b38a2f7c6ffedd8ce6f2d3fa699a3ead33afd423d8e9fdda2eddb7da5ab5b45957347b1d5fbd66734808b88c67bb37ab8fd173fadae18a9f4ed2b93c6e13e6e857e555dedc116f458f6b23a0299219da39279a82b9adb828899e3c7f0fc15135fa3136daa5388f673411cc257e7f3ac7111fecaf8970b84b3e61a9b73f0fc542bde5b53442edd4f815f43acfd547f6586a63889c567cfe45d8bab9be351b8328f3e9f3e7161342849fc6e575da2f4649b2eec934bb8981e056b137e4b5094f9e71650fe8553d68769ab1dfa550fc2e1028144d779a4b133cf0dc1ef922cd3be2eb7dfee52c88add216cf4f84a6ced2aa2d1e27dd828dcd6352d6775)
(pk 9 32 0x2cd38e9340e69d6ac89b2e994d93c06bf16c78a72ab4efaec593bc7efa0d9ca5d775eb823e2da85fab7cc2ab2de2d5f1a4ee10769d9c4d171a918465b4689b0ec9509b697634d673595a2b5f8d4ce2dc07950b68cfbbe8f23d1db5056de6e37819be46389bbb7e64f57089fad277a263576c752e04d8e65232dd6fb90b4b221ced50943fa4d0ae9cc3a7a3c55df63ba9be4ffea391e746a3eafe130b785c8c28f3717751e95eed9540985c15ef974a6cf2dae49a126638d399c9e22c7d50f6de9fa8e8f2baede63a1d67508d48f5e27d546a26ad14afde6bb7ae5d233ac2e86057fa975f9b621cbf8403a71aa3cfa1ded85cdebb6873ac233aaf041188c2ef424aa3ec8cb55926f4d638fecc9e2d07ae455e04cc9391a9ac4532bf01b7d04ceb39a8b)))))
(br 136
(br 161
(pk 7 25 0xeb7f3bd04fb76d309c775f1580d262f963eeb3b8083e8f1d674be3bd4cbb4b159f83a6d5d0af4391307bf837c5030eb4701db453b935a4c6c01efe362a025f5cb62c935836eef92a84e0fef8df7f0a41750542be4e6b903cfb5bd04b7316ec047e576984e77890368ec51ae7cba6f30bbd6ea4c7f715c84fab)
(br 164
(pk 8 31 0x10b0fe3c446edfc5064ed499d2276bc5b59508edd98d1e9f50c5976ae01a3812ee9f06b8bbe76a4d421f10cb4c55d508321395803bb4f3154c03218b85a2312eebe12c566ade2161d6f0a5d97a645d2384e5fd58ee5f09ec91b9ad260ad589d6a64b559632168f5094c8e3afa1190f7d9e77add01a7c745a6e2f95a4c63b5f8a15e26f085cba7c0f7888eac42c11f2ed8bbe7d4c85d268e1fd7d5c9f639befecf5f8eadd7ec6ef59f5265763531b)
(pk 9 44 0x3bab5759de7315ad5141388a89e22a28271bb2a83652f5638b69306ee4dfb22e768db1390daac773d82bab14c50bc78aeca08d75dcd6c53b41572c7633fb7a9305dd4a6be057c51b9da822bedb1dea41bb0642f64a6221b2aa858dbc5a9f1ed8a9314a84de5fc209c93378bcc8b53c58eefcc462b85c45e6ee21dd8af7e62948b641c706e5be613a7d765f0278c020adf5a8aea66f498be3642e5c0ff7622123dfc5499daf51a85ec8b26aea05779dc3255f15bc5d15f14ea036137c2a0bc57c753f4c817cc36553ad7832a0ab9e486c61b2abde270255d65c7d42de8dddb49a7c440413b7ae576f7955696a42de27f6129bcdf437c54d682ae29e16778a4aaf563baae4ca39053884be48c86a26f4ca58de1bd31bcc62ebb164ee3a38de3538bd486deb55832994bbde1bf98276525a8435b9027b23af98adb525ad1965b23813b7ab87f759377474eb3eb4e2c15d68b9dada8fc0cae954452e3bafa8486b90045debb558132169782f7b5e532889e2f8d32c51178be60f8542e754f8512eb51693616652d5af7a92cb632e388bb29f2bb5e93218b60cb1974d475c22b9d6986cbdab)))
(br 165
(pk 8 31 0xce69109e404cedead7758d9246cf0b8886166a79e425682ac6c2f33cadb759205cebc645ab157a3d7c47d3b25dd678bc442e5f84c170654ede14f135bac1b0e0fa6c8c5eb6a3d3d9e3f64849627969f37b57aa0ff9e9ba7359dc448c2214778227dcb2452c78a49888490d1f1608ad148871ecca7916d04ae73179bd169f631382f7e085b6f4f8a46d7926fac662c58eeae35090b82e860c82526bf8e3f9c3e9c8642d1e27e28b647234594eded58bd742ebf9d0c7c44fc742725a9454cb556d1b6a737ec5a5ec24eb9e404c6776141275cce2f37c296ba4078a08d1caf8e7d84cc60f0727e2e275d0c04c1223c6cee9151c827d62302138668e03412b96e788dcc86a75d0e9197407c4138458b8d6210619116575641d5fd99)
(br 173
(pk 6 24 0x3378ae9685e7e35c83f38c13099f4ca1f95019042a9c19fd0b747be222fa18869ecd47afcfe6f)
(br 194
(pk 7 34 0x1bfe671c663cd1d335bdef2b9943af151c13c1172dfc6064ffd0e9aa3d646f671dd18bd2ffa8991c22ca3f31cdc77cf5f86e066dee592a17884608fd1389319d0647eedd42976484ef7afde2120341d32cba827671a9fc9e1ba99bd8f3f5f3761978f346ffea846a77afde222df44417eccb6a7529a3c8e657d0e38d8a9759019fc6a8f27c998bab)
(br 145
(br 171
(pk 4 12 0xdeb3c56873b46a7d78b1c1ad33159c3757)
(br 178
(pk 6 19 0x31b7bbe0500d9221b25bef87566887299442bb6377ca66b80b8704c3af1e38159c772dee8d714df9f3b4998f3f5bcc7a6068a6858eaeba5cfaf5371d7e2bf)
(br 154
(pk 6 17 0xee53df638e9de9f3299c863707ca6d653a2c69182773df692990c35dcc5a5ef5c1f37119ccef67bb8d47e03fbfddc500f4d7e59f13f5da7d)
(br 175
(pk 5 14 0x3b72ea24b1ef7daf3b4453ef163b4cfa371d)
(br 181
(pk 5 15 0x14d4429c4fcabf639da7dbe5764378b4c1a65)
(pk 9 35 0xddfa29b9888830dd48fa260caeca745858b38b3e51eeae42d5f6ef8086b3cc637f12cb393e8cb9f506e53292cef150d94c955d663bf1d60e367157f44192d576cf775720d616275a236dd963ed0b5c5a2b1f3158786eed3ed0d7aad775859ec1791be4e6ed9d643df4b3bc2a6289c7ac4edf1599deb8d4962a2f0678c571584cef95ea1571bcb466301cf5f98c00e35147fa0c868c5b2dbafc1917a199e6e524e33e3ecb616a3c69d40d33ae4c5b27ebbccd4c14d6acf1be33333bf6c69942f47e21415fe9654d7659c69732be897fd1e261c539b620d163be36aeff40f096b1793edf95a637d5f8dc0c673ae98c7645603788342bc29744c5b25db72f6345975bb16f6c5b3e5d8d635fcb62994be3775db7ac5b5f913f5947c8a48583f8d64445b068b3be657580ceb8a2a8322d9d4065d572c53199aec5b5a9d69f32954456b88d51aaef7539bed236c47e9f50a5c374722dafd6ba41f069973c7562a7f4c0689cd5dc225a897c2651ec52cfb7471117bdbe76ef576437a99da69f3eebc11119e58176f8a7d78aeca6e19da62e98143718d496753299ce81eec957145b614fafca6df01bc466859b7756f442cd5af3292ce20dc7))))))
(br 155
(pk 9 33 0x629db9e0495336fbc42ad2588de1447d7a0d38e26fe3adc474350904754247026555d1dd5c37e163978460a4ebe28e2aa235727cfc2ed121ef56ea579f5be470ad3174bcde078aa24ef2e02952a81e57093b941a5791da6eb0a8bcde7d2dcd27aefb3816c863e55556cc2f6e6f2e947fde792c5a674658a64c3f6fb4caa1e6885ed8258a776d80cd3378aa47c43a120349fc87af2bedd1490cdb76dad9f53e75acb3d69bd379e487421fbe4cb21b4c924f22a5d76e31448ced106e915790ca2f5671d0551f74b137f145a078cde4b2b8bf340ebb863a9f1d7b5049196d95b4541d6b273a27127e579450c296a9df38a4b31b7b5b2a8b4c39179165681e12f5639f4de4b1d6bc85ef88cce63dfcd209adb7b159423c6b26fdcac38248360cb75541951f02c4cc1b398cda0925f49be124b4da8ac45a0f155dc479a6f2f04e99f206271efc3ab)
(pk 8 26 0x49d9c5064232db24425af3351cfa15314fe07849be59c523bb935db21ad09eb5bfde5aa3e75935bd68702a39c4f204ddb32be88f1e5b86f776289c7f610f8276704f9a052d834e1b79af13f91ce23d975845e66a7e3012df4e46c5d30864d1fb4c9e9b6fbe5ef6de9d3ec76330b0aaee47758a58def1fb1ce6dba89b69fc54999c6aae62be4d68f2e9279a23f89c504bea2d323d58ee03dbeaab357c8e8f612ed39d)))))))))
(br 118
(br 135
(br 170
(br 186
(pk 8 27 0x1d5fa8b7fb340f69b1be5babc54c3c9a35e9ec6be59207852a2c6bcc6d7ea34b0196b58b6227b33fda6466a25ffc344b632dc7ea102308fd3cc326df88c479a7560c1a619766bbf8fe0d6f0052c1a3569af677c131a5f6ad63e58a7cef1ae3abf6894409bd8276cd4977e8693eb22f0151f6c57ed5bff066f0a06dcddc0d80807f4fd069781e0f97dab3788b58d64c2a337edabfd1aeff07cfd8b8d563e5f0ac981608930384c303)
(pk 9 30 0x184297297f0be57563ef58aab556ca46f5759a5706b6ef78d56a17c2b6ef7bcb20a188ac8f61af5f5dd5be5b061b2dc0da79d51ed0ed55906c2f76c5b7bcf595673c20795f2d4a8f2ac7ca4ff3ed98935f57356de23f092704aaacbef2c77ff4fb345b7bd16b342417ebde3a62158f85ceaaad9ec0a8259fd0ba188fccfc2f95630856ae090c099bcae9f174f61b60c45f2cb7592872ddfd234bb1a033b4ef5d8e83f84c3799bc2e8f117c8d5ab2ddabeb9041e6ae1312e7fd5a2daa3a37ac36ad7cef309102b571e6ae13049332c5eb3ec6c61fcb60c3f5b89628af85fd86bd587fd2079bffc77bb835c14fe4c84d85aaa1f94d06c77d091aab643798bd9a5f379cc065d7ac2e84c75820b0fc7f6bc1535aa035903c36542de1379afd265707cccf91e75637f48ab38b1aa2226e64b4631d1e8707cfca2545bd8f8e2b75bd7aedbb56ed98677afc7609fe0f05ddc7d8beae669085d44de657ae61b56fe510324c7bf1c36d56a11aec22aacfcfd030d5fad58aab0bfae615a994b1f71fde99fa2f7c8aab556cde227962911e98ef07a3cd53f8d92ebedbe3))
(br 154
(pk 7 27 0xc32fa098a6ac62bea61e339f2a8d714194fbcc86cd3a8bdc5eb1ae62e4a429703f760fecb987ed625c768bbcb2ca232fe996474aad7b1d426f630bf4c5fc5933b85b440c7549a788c9ffa0a7f576f5a0b4c9af51b)
(br 166
(pk 7 25 0x36c065a775d998b518cdad447fc3a3c5e45b79161a2e71f05f7a223b9a01ac9bc6abb1ecb7148f23ed86bab0ce8a2149b25eb5c9621b0af906994b4046d13e2c0f168168f48b56e1ef4c4b463302ad5faecfb6991be5261b778b2df5fb24099da3d918fd8e5a23856ea2ceb49eaff466b15b71ab32d3b4d6fd0ff23e7d8b8bff2c66b16f9bc06c3)
(pk 9 31 0x15d5fa0b3faba146a9e17dd5de30e3c45ba8f60b06a9e1a11e16c88c16ff36c526f01aed26618d714f5b174ca20b82fe42245949bc85a3cbe66c57c8eb346c639f498bd4235d08b93953ca66aaf76d3e05c947b079a90ba487b5601666eac5e55fe479f93404d77600e4ccd66d59946c0b935af70dbd459b68fa1272bb6bb4f99564046a93461ac9a3f33cd6ac879113e7f4262e1b7756e80ddb47a4dab21fa60ee7f74a43924066b5d8bb7a43c6a433b51eed91a5c44b75ef16d16367b1d7099be6798be87a3c5ed3011aa7f144f5128d90d003bbcd37a7e0ac65f2781b5de6b5602352f9d6b74b176de6c55ab68c9706aea2f9222c5e7c6b6acbef5217260d8bf4ccac2520c73e9344d47d3c6c278dbab1509866a14f3adb15f91a886b0a060dc5bfcef2f218d3a22e699265eb703260d3df23db14b72369ba6c9fe5ca88574868e6c21b49836069721eac2f5103fa1fc6c14f2cbab916ddb616345b565f5db141ade591ac9e7fcd7c90f631574c040a6a23fd02fa7fe3581b064580fa41707dde6982ac40a1a6f61ad))))
(br 165
(pk 8 37 0xb967c9b439757e0201bfbfc3ac9ddbc79c2e6872d8e7012a8329766ada17745afa2d5899a158ef539f4c3081f3bc5dd05c60bc10d59a3da3caaf505466689de63aa187d8ba5cb16684eee1429f8c85aeccb259f6654bb56d37ab5ec2f33e9fe942a8bb787311901b43a1369f3d38e84f973296ac71eca749974ea4bead7b05e700ce8dc5a2e826f5f168160e299a2caefd)
(br 161
(pk 8 30 0x30853301bfc6e1f3ad2103f3e69d9175c44d7d309d0689bb56fbf936fd3108ee0c75589bc3f97d83115a67bbce426c7e7f42c1fe72dc1a376fb6ad3c699e37d51ce858dc0a0d591b8d76f9f70b4d3c74935a67bff4de7496d6b37e435ae507c7b5d1526be5b191b96ed31d28726d0c0bea2face283abee76f9bd5c308eaccd9d7f4ca6f06815f704f950935fa5d479bdffab1de0fb55ea7d3797d8a0b39ddc27)
(br 136
(pk 7 18 0x3efcd45ff3714eea117dd98ade3b5778413be942dbc1314c79b8e2ecff771b83eebce6339ec9d4e9ce5a8b17bd4aad79f58e6f1d653cc9e66b7850a9d47e297eccad0e76a851e7d5c97c5fe7d58a178ba8be6fcd63930d4be3297d3cde2e0dc8f56dabe542f7955af6341179d58a23771dd3)
(br 74
(pk 8 30 0x309cfeb9c4d9851bf99eac2e463a7b59af5092fd6bd8a9a07cab54c2cd156bd72cb1875614d37381fc2f366b5a2c07a082bf7198e94d5ef9a6061fd348c26b3cd1fe7c9769eacf5849551fc8ccb610a19acd17cf0475f333ff4c7aa0e342bbbe6adcff23352962c96bd0516eeba5f2df0ebfe29ce1d2a7d05ff5ead5b7d8d0503391ab7ce9b35bc2d3287d5d8633ce7c5267751)
(br 171
(pk 9 35 0x460f954d4fa058f6d44dc539d946f1ca0bfca4f6106ad0cd1b1ae9278de79466b0c21e8dce65186b599dfcccd37b1ae9328ea941ac5973887e751b93d05e2770f3223afdb1cdecd05af74b1a4f3be2834273d99a596fd5923e37170ccfb614b9a9c4fe7d25f37fde662a08539e3d72275c5d6d337d586f139d3c6685d9bac6f37153b9cf4a1358644e73a79d929335a7098f32a9fd86617bec51d69aeea131fdbc07d86c64e8c30c86e6b86f2e21eed0dd984e1bba9bf921c7cc2edf5a4f789dd5c3f95c149e079f46e33393296d590d39e943f6f37af303c2e57279b6eac30ff4d045ef11f6b3ab3bd08b2b404aa377fb09ff04e73a57636983e06a21b579a3068e9943f01f9b420a79cc2b4dc0fef81f662d033a40d469e6496b792bc9254a73616f9da47ab0345bcf0455d31196abb0c5e13a8bc4eed693)
(br 143
(br 156
(pk 7 22 0x6f16955182eca23bd9da2b9d4d8ebc52db2651152a3cf95877ecfb508e9bfcdaf0ec12788c34b2062788e09bc07fa03e2e6f3cc2e0bdecc6de3558f9fd19da0b818ea3f9ca111b79fa9ef56d504832e031d2aa3df436defe71be0905d4abab)
(pk 9 32 0x330c7fa8ce45d7337576c8cdc9e7ae08755aae6536cf939d5d9a2b9f6ff7cb5a05a531c120ef8ea9afd99ac2f31b8fcba506574f8ab7eda32cf66466ad7955be07be42ffa336170d1a2d764d634fe33f32ddaf528d46e0f8b6b2579739c6ebf329fd04e70a7590b258697e0a37278189fc67d79a2c9e6523f502f053ef3018dccae71aa189f5d9a9da6db1910e46dea79409ac8493c962a53e80c1bab014bb84c30487b5e8b3e96e5501bd4ae7402e37521e826d8eaec1afdbccca46436acaf1e41196f596bfc461f01667502f4b1a11b3196c1b1c1a2da6bf8556edf31a0605371fa87a78fd6783e37278514d29652ee9634db3ab3516d7bcc073e3ac975afd1a93d5f149f6130832f56d59e7d06974eb7fbcc2955af0171a7caabb79ad02fecdeb28da9723e2cf54626f0fe8fd4f6696e65458d58d7ab067683e8f1cd9097fbab39c0c39430e4dc8f57a13186ee19941ad5c16f))
(pk 6 19 0xe4fffd002e7fa577ae987ede1fa5a3018cb6a92d85b43ae54a6e1bba846c5c6724de790c41a84062ffd379dac19d4c69b851651dd83f1ca30187cff8f))))))))
(br 154
(br 98
(br 174
(pk 9 25 0x37c5a2d01808efebc50bf6e7acfe7799704fd3bcc88d2d5f2c7ca32827b4d3bf643f6ceddf4d507697a34d4def9e7176fd34d92aba9fa3a9a411d2f8fde63601acbb69709d8b1e3f41f2fc6c478df3a35eb8fcdef909d8a9e7398ab4c509fe74c537e90dce8f59698bc3b448c5cc536bface1a5fa9e658bdf983e7e026f3aa6cbb2cad7f39cf33f7789b3f4d315077c05d3474dfbe73012d30f7ad7e3f5ed9c4685de64d739bb0c1ae2406bb1b82586f13f9dc1787ff4354f0d5bc274785f5a2f3544e2e628aaf5f41774fc41f5e386a8d23905f4099c31ab15ea1639f347d2ef370ff59879498aeb16c35dfab4148d5e58bca8beaa1ae5f4d18b642e6591a9f4bb25be4f8f1962a3f370c31d63e289ffa7ea685c8fef6917cee1f8ee2f279f7d6bdd913cd54420c9571cb3be8c4f2f83f5f478dfcf9c5abba971d3acaa5f8bbd4547e8f0fc8d5f3f5686edee71b31)
(pk 9 31 0x208369e242ee6f3abf4b7186777e9d4ef7cb1861f01957d06c4f07d05fad57d988f7ea91d15ca09fdd6f8569d0585a7d16a22931299d5c3fdeb746ab58e2d91cbe5ae28df8261b2c826e7eb39aa59a2fdf3007f34471b3bd16f30325e6f1debeb48cab146a825bb9cb532d1a3efac9914d1a750c69c13fa3717c9ea73bc8d770c4d431618e23683e1b29c86f909990bd1a53e2967ccc515fd1b94e6f0db15fc0dbe9bc8d53104c42e7696afd4dbcdde55ecdec31ddd56b9cfcf7854c47d4691c82362d8facb4a0ba9c0f9b8b6c7cd24c9dcab0a6948c270fb327579a8b542711a9ddcfcdf3532c4684e3ff785b32ce53947547f8a1888d123a6b235d8d5aa32c74dc3f773377c2733c14d0c30f9ce8d628fab73389be64cd12644ec702269bc5546b7a3f1bd9c2739fcce729e3c8cb7279dcbe6f1f84e3679a9cde5fb0ceac71bc362f1d63a34aab50d0eea3397ad7d71862e1fc3e55021529c04de361763ac873fc86d2bca0d8efa6b80519ebbd7ae5559654e773786ce24f63e28de4f45afce22f0b84e7523569ce9904ee75a91a35c062ac765861cc8c332a358a5a13c1d3))
(br 94
(br 143
(pk 8 22 0xe729b3cf3319f87edee74cbf4ea1fbf608916d388efc4687dbe3f8dfa69abb3f4474d0ba84867d285d412be15bb37b3cc3da62ff996b0b235fb398b765f53a3c1f5a3f0ebc5f331a354a6988dda9a98f9c6953a68eb5d9bc2e6b6873b54e82753e9359c3f63df1169a46917e750e73afd183fbf2ce2965ffd67497d1ecf63aec7fc5339adbe966e69b9db71a9f69b31ddbf49259e778b72312df5399dccbf1503)
(pk 9 30 0x411791bd5eb39afd767701e31a9948e7d8dc27699bcfd19cdf235f854dcd0e25eb9474d68d7ccc6c7478e855741f5f80de2f96abac090658ebf78a7da63a76f9bb98ac6357edda098b267d0bc5ec82df329d95f3f83f35c5ace5f5fb4c275da3c6e361bcfd429f3b48663530baec5e933f975fbce628ee9b1b7ebb6c71689c77d33f59dcf4e06e9da635d76bf09c2ec66f0a732be031baa94e431a994ed338ed539dca8b6473163da6031b97cde0bf4c367301a9f9cfd3f9defd7613ebc01f8fa76f8bde732c9154fa2ca7436331feb9c6a4dbcd26ce69a3267b66f14f278a3fdfaec271ba69d4035f9f64d1076a777ae69bf9bcc6be2f18794cd7e3935eb27efddb3f2e9a606fde72abd58a5f9fc258e7580caaf51d6522d69a51a0d86b5b79d8ef5cf9f149974771a64757f3d624fb45836aab2153ea4c7b459f6b4176911aca3551a8c1b1bb3c24be03789cea6f5cd2992dd31d44e05c54193b526c64fabb2f9d69f5a03788eb5e533fb9d8c36de0d92675a89975f4e16d9c52c82729f16ecfa5f2185ad96f1f8546da646fa8b38ace0b))
(br 174
(br 170
(pk 6 17 0xd6cc33f27b1c527ade58c3e1e23575ef3b407de6df357aec87e7f0dbbc3f30f4c751f82cf10d819e7eb945321d5d67)
(pk 9 25 0xea2e1b02d8e12e273a9f986379d5a661e39d64d34ceb7fed0c405e3b7f14771213fbdb7ec8360b9a818733ba6526df3b7edfd1fac526aed866f01816ce17bb2fd0db5b16ceb33b7c06e6b47506af6184e753da2ec569b1c064f8c41669d280e37b5a395b76d4e7a1dd5e3f7ac0605d90ea2efd16dba03478d836353a2eac85ffaf15d80cde50ba816ce3ac618cebafd357bccceb94714f59a8c43ed17759345226fead018fe8eb8ab12475809cb26e315a3ac712424e6f58258afd1b3578b5347ac0b357af66b4986af997880d9c0596d1d71eb35786affd1d3da8c7f0d061fc0c05d9169f99c5aeb2c85da47d46638d9458bfa0b8e8d2c3196033cbb202cc5c479d94c8c48d7e987eb7789e629f6dec6b64ed379d5323ab0d1e30cb26204c61ad5f289de061de1ca3a69236873ed9058758e37ea78944058964bc46b649ebb164d43fdbbb66761934dbbb98a869918b64ed0bcd690afa3d264f799351a745e13aaab064db2799d3204cfab749a77219da8f9f11a2f37bb75f9fde243279f4eef3c70776ede187b72dd301ab4a351f64ee3eb39deea0dd3462bd80de293513b8bc0b36e271727d6e8c4c53a367c8b38ab4b2ea61d9d32470c46ff4d7))
(br 190
(pk 8 24 0x19cef1de39b6b32618f6f9bf4ea5ba8db2796d6d92a7669bcea059f80b7100bdf08fad0fcab016aa37fac7b53475d29aa6bdf69f9ccda82cceb2fdf38773ae6a5cde61bf45b4e0b8fd6526be4733bd6c7738e539e2c1b93d86b24b11f9ca773b88eb5a058ab0e5d31779a1b23a3daf2fb3d92171d5397ec31defe2ad268b73818d5618e8eff680c5ff3234f37b4433789c1b0583fa7d37efa846e999bf24c9f8d20b33bcc6933a6bf42ee7074fd2ebb339e5b1c13a694fa6757985dfa366699fd711c8d337d5740dd383f9977379861bf991e5f4688d931866b4990ced09c36655385dd446fe94fa6b4d7)
(pk 9 31 0x6f178deeb0b91ad5fa6428efad32bc53217235ffe9eb1618e38a42d6f5979deda1ced315dc6fcd269d4bdb0dce1dd69347ecd36cc75d0b6748de614eeb35cef62b246e46f35fa3c748ec7310d5df3f8ebc51a86bb2afc6e4697311d18a62ef6399dbc0b64cd726b1c7e62d0ebf3bbcded6980663b3aaab6194e2dd3f5f638bdda268367fce179bde6bffd17cc33bb1d8a672ddfa292d3174ef637c5ebcb20ba1944c70dcfcd769886b4d3e72dd2ad17af2cb14171b752361667058e2fd06ba5d68165e1b2a8e99452f5b1dce0192f23efad6f5fa77a4d3e6fcd73b151e1af8e0d71b3a18b98b40b629debb7ea3c527d9d6f686f7b337d5a666b0c1ff391cd43f8b3d5943f06b8df3a8bf5169a2d03d78251a3408e7f4e53b3a2dfabd8bc3f34c6ce6313b40b0fd86997ea9debb7cce65e711dea9a0deaebc2e39d9a5)))))
(br 166
(br 102
(br 135
(pk 9 34 0x66c918a0bfea851e1ba2f666f1fad77b3f726886fa2b9c19b1c398660d428f9b136cf8d00c03e99300cef022d10b3d735de65b1cc3196b537acef8b48ec1b86c921e3a6d8d4c34797cde1b120c43e6612fe3ab3416479bcc316ba9b809678daf2185cfb7f4063cea2f0ba8486dab5e716731b157c3b831c71c71c23facbf51c6e058a60ed990ba8593fa7ebae31a97c225e7fa262c261ba420275026a11785fd731463fb07714a637189f88e7521c1ef151e36318c477aeb5ef5d8ee2477ec7e2f21e6863ce6f06ceafd339adbe9332d34170d68f3b40bb1f7ec879bc7ecd75b5599a62c18d4c7eac2653b7ceb4d7231fa879eb92d9345ce4339c6cb49ca023537abe7eb0cdec7874dcde30cc61df7a9bf4965aa1750e82efcfd59d599ade90ceb1bb1d1e6f2f88c6237479bcbfce63b0d8a179aac86c47173b7ab0d1eb9a7eb319d93568e5a6517f1c33fea1659c21ebd0fe91097fb630d92fbf58649ac9f6cde73375e334878a4f2d69bc7aff6b34868e0bb335eb53de858f66a8eab59a127186609b34cd5a9638d9758f27176cfacd02c1b61ff5451e6f314f)
(br 120
(pk 7 26 0x187c5663732ca2516799b17186d1b0ffa62c7bc4fe3fdfbc552486f1517be9c33fd2f08792dfffaf161d1e2714dbc4b5f10f2376d8bab3f4d79912e6595e4cd38d72fb560d5fa3d68368f171bd4e3717b5e51fdcd00236a60deacde5f06b347fce03742a6710688b1c759a13b1be94441891795e4eadf)
(br 140
(br 186
(pk 7 22 0x6bf9afd1a84bc52667cc93cde63c18963643ccf3e9da8f634caa13790d85837f7bcfd2f3c8a132d7221c5ef790fc27925d38a67ea7ef8c72e8f1aaf6173ecbf443cd3a3c8599eeb219bc23db5c8f3ef636ab1e7f4c6ff4af4db5e2911cd3365c443be479757c95e51cd3523c97fd0dc5334fe7f895f9de0b)
(pk 9 33 0x31d16fa84364330e24843bd97b466192dbebf242a67e33c182e9ffa350e85d7c1c4718fcf6622971e40613fe267fd2c6e2582ca2019fc8319c7a8f9dedab1bbdcf075261222f2885be1d5f19a10edc361991351de0332f063bc2ad8e2c39e3faf69bb235c74c97e81b338fb1990b7c3e0d70e8fff0f65138cb948cb019b8977782f186a17e5cf2cf7ebbf5e0908b1bf80dbed7bfc0b1a8df24835667db7daf64923e64369e3312bf19d6b93ca1638c84ff4b02dbed7e3e281f11ec717b3f0b9ecfacc46cb3cad5ec680f1b7c960593dfb7b41d7f9867d6bddb59279d67942c330e54bb5597c9e7d8f76ce2b25d3dafd42430cc969730d64a64f76cf2bf14a1342c55590f1c7150608ce38b847bda985e586ef79785c873b6796c65ffeb78cf4792e4ba3c460b30b678a796e2ff19a7944df185c61df98d4cc6be636f17ce2537bc24910b06cf2836df6aa17ec5e43cd0cd65b8868f10bbccf4b02c67b3757a5dfc38bbf5ef1279e42ea1378369c6294598d420ca4f2f198bfe514f5090d7e170c3c06177493d7e6184996c396a97026759e59a71997f46ec2c962e90e05a9c1baa478bcde0de7))
(br 165
(pk 7 24 0x5c169b0933ff47e96cce300bf7fec739693c0b47cc979e42ed3b1d1e22536346e9309634b8ee2fab190c24caee84e758e9fd8e21def3f4bc9e97087173797c678a17c79e51834a7df)
(pk 9 33 0x75632599a651e795396b3447b331bf9d338dcf6c6a325b5e4ce398f2bc6ac39f68194cea43cc25307c8c533def98488739a5ac31c49f4e6fc5186faa11785c4ba787f9f70fac1a33c67223673fc8313f0e1df7b1fe79854fd267810eb6cc6ed04ba8cc5ca66f25f561d10f973796df8a2419698467db80bba7b5491d6b45d65462d90b0e232ea5937e284cc643c47aaf792cb58614afa7e3eea9625ac1bc509b1d4c7ad465f567f9e20f6f2e89f407196a1944463fcffd8f514e5d0f1bd66390191ca78cb4ff95e6de28fa9b3151b788d8a6b0b90c6b1fe31c996c3a4ee667f438b6e7591994042448fe109426f5d83219960eb80dde18b845f452c467e6331b36736efa219199568977223f1fd317566f4793c4e1c734f2a1631c708f62f426617523d988d68891c0d1709d26be12e9daf38b1b344b11ecf3a12e2ffc51bd846aff67e164f29d9a8e612f3b6fa1d5f2d1bc5c1614af5d3621cdb994b8d49b75498ea748cbf84098491fc742e04cd6533790cfdaf3e8777d1ed5069afcd3c8bc53a1e7)))))
(br 133
(br 217
(pk 8 20 0xcd612fa58898bb56ab1cc4270c46c8b3a298e84f64ff4598a7b5f80fe8c53f2322cfad9a23fe93c2745b55ea5f35569fada8d99a61ac9ae364e2b1cfa5d09c748d4ed586c46fa80ac995d6633493c6a5a61a9dab030b497854407ce3f7e46a2f11a7e17ad6acc32f9d64de2e988b50feb197c7f1b0a7ff4e3f9c84e3fe291a29d17aa6862fe91b8d9a463f53934c367)
(pk 9 28 0x1a67b3148dcb8afd3b91a1aa79f81e2592e6ba61ae38d3fd539f661e78a2b5eabe3ec09fe3681feb1d95e219bd163a5f59669dc4ebf33423c531177f4fdd30d75b8cfd2e9fcb5e213a9c1f29b560ba7b2c31b173c8876e5f011a92bf4cf789cca1b6aca29e515abf0f6fb3ba3f6ac1f52ffe134c31a262a34a3fa3ac6c7af14b7fe921d609a2312eb1427048d987fd36658b5de57b0603871df45194c74c33797d4e1386de2842c3b564af12a4afdfefd9f6e732ea8ef9e138be57bf63a6f2fb4c72e72985d4e5aa4b0e35dfe7feac1f0d91abf4d186e76718ec968b45cbe2dcd16f38746c1878592123a4731a729c36469da9a51677884f1e339138f3f46dab329bc33c7f39a6b464c79881e9b3b8186fed94dce1730c86469fa8c77fac4389fab39c6c0f813560213a68eaf279dc8dce3a0fb65d186e275808a1c55e21deb6d437fe143892309d5f2eb5eb1d7391a0f994360221cc3c64a11f8262d26af61203d510f341b09d7c3acd6734e2c771b538fe82e365f3f3e40c727f234711efd617c6d9a9e3e46d8ecd591fb39b72d6198fa60da6e37d))
(br 140
(pk 8 22 0x3ba12e9c4ffd3b94f9f8465f598a8ccd3512c6c13ff4fa2f62e17f96fb53098bb56386d7c7d5ec6ba3ded31437aafb1193ad4435cdaa583621e5ca5e291a9b5a66d10366b8e2b6f617d8672234ee6a7ffacfc063acf2ddd44f27d0b983fd06be2dec30da4e477a870d837b53f3f48c9879fa8b60d763a171bbc40c2f80f11f468fd3f019dc61b3406fdc51e58a6f090bb1c6c8d119b1f1698f8a3f30d9a39389a86b9b7c5c26aa306c8f11d1278d2f20d9be285daa0ddf8a37ffa2216f354f2ee3150b5f10f1791bfde2c1aec6e121b5f9a98a6f6188d9a1b478d4e4fd7df5e306f171b4b0e5f3ecc5cf2d03d7efe51469b78bfc6a65bf47af198b9eff1aeee2fd1afd0f98d4436727d4d)
(pk 9 33 0xd5b52d1d45c8c535d8ebd4b7278d8b5b5cd1131b14dd7189b8a27fe99cbb7e9178cb727996da9d7be177eb448d7b1b9d4b73ec7536e77ac9ed62781a7176e2f50bfe36accedfb26dcfdbf315163acf7fb342e27febecde08dfd178a629cbd76d5ce2e7f48d5a234d4c57ecd97e46a99bf4c376725cc3fadfd58dae1258fec25ba2c8e43dce656acdebbf599dbebac337cc3ef6df29988450e3a8b1ed833bcde2fb3d834f3f40fb0f866fadc469566fd09347537c66ffecca1377d4a0261e4b30c75e1cb76793deb60deaf117b38a7ce1398c6cfb06e8d37eac03affb8dce73aa2d4d84ecf73bf4cf2d2fbde6f09d18fec71b3d5f45a46a6cff8706da639d587fdb96b56d5a247e0ca239353ed4d339f8d20de993dcefdbb6c56699aef50bb81f01f6b5afdb08e49e6993d1ebf0926586e97def2d6960c512d468e5ef5dfda898c33534d17ce70fcd035751439e51ee76fbed7ed1b64ca34dfb8cb27b2d30c36656fb9d7ece33e784e04e75e9eac07b7ffc0cdf338fb9ba7))))
(br 135
(pk 9 28 0x4f33e358f9ebb24d18a65ab669ebacb57fb149ab84c8cca614f6afe8eb263ab0c293521a5c751e1737809457c9a0a52ffbab13cde93269f5ab0d0c3c79a179d564523a5f0b9bd09b56ce669d406a17bd88fb465645e7ffe93c7b21bcb0a5fad5a3c775e6acceb20dfdae97e036ac0db289849ab728f63a175ecbf9708a4de66c266e6acc606295f8d8d7bfb248cd5a86f6c6849866acdc86531d0b8bc757bec80cbf8bd2e61b56ed85e3de64784813388f5f8db6a5350b56eda135f1ab4f0db1d8d3cb2fb59ab3fb33797e2fdef34d58899de6027f4797e897e66c7a69f87fa85d54d92b6a5c24442f172349b064db58eace3aaf93e47dba1748fb0677bfc796be5eff6934bac88818eafe9911ec33105fb64b8d43593d59bc796465f33a5c24c376fcc0da9f3211bf60d1e5314cfde627818065090efcdcc26a0f33ed78f76e8d5ef3bccb1501bd87e8f671e6057e465f914ca6c5e2a01a79ccfe4dc636339453d8cea179d5ad2617d913ffcff16d857e04533ffd14c93d589e93fd799bc84c8d8cde6571f097faf65e01731bdfd644b3e9886ad)
(br 151
(pk 7 29 0x13fef15216b45b111b174d4c30f34e249c429c71756eb1db64d9188ea8195f175da9737893539da5f51998f6dd7e26e68bace30d0d643c54575098051cc8ba8607db6672ff552ecd27fe8b2f3eb87bcf69096ac67094c4380c8789f4e4d3fb559aea279fc6e46b74866f7e89f4ed79f83447db)
(br 140
(pk 8 25 0x23efd1e04cfe84cba79630f19349088360cef1d5ec962b4e27cc86ef34cb6f6af0fcd57c79a50ddc43b74ebe4d437bc616035ed3cfe3f3f63fd3d2afd364b79985fbc6fa7b87b6e9b43788dc6c1f96af8f61bc48ca63fa58dd875fbcf0984f364124bf27b1b0d8332d871a8c3fdbcd269770f1d4261713d4d361ac76dc1ac39da374785c9ad516cc91b0a136323ac6bf29af8d5efa244fd709ebea22eb0c9ab2997bdbc1b2f)
(br 160
(pk 6 25 0x7913ca0f19cd0942063ac316e7943ebbf6f10e44a4d2ea731bf8296b173fd8d346196a186e6fa7a987688a65e6f0e4524ffd33a13)
(br 175
(pk 5 14 0x5bbe4d529cc55e27f3393d323ab293515f)
(br 231
(pk 5 19 0x5eb4f2d8ed52fb1a8f0931d33bcb74a352ae4063d8dbcd66654d45e207dfce2cd3abd7)
(br 143
(pk 8 31 0xdf111363ca67d5bac75f9428f5fb1d6e9ec5a4385c7564f243c532853ccc12738c4f2913c1084776ce23ac76bc67ef23d370bfcf34e2789f4ec689a1f2873dea16d82e4fef8fe5f3953e69846179a9f0192c05856950d7591d29cf790e2a9f21e030bba86b9e63ca767d08ea50e4fb6c20f5fa32009fafdfe4de794c75db47f98c66a7967d02679485db3b4db4ca7d42668b6858c8133cbb71e1f9d0ffcdaf0e537d709fcd5a5d0ff0a18722d76deb90c551efff3539b8066377d7e9b4c90c754faa331c93d198c9935cea22021c92e9c86d55f83f6142ca7e6539438b51736ff433752ea64878134785c4387bd3dada3cbcb869c39433da796a835754cfae21f9a27cfc6a2fad30d9233da4366d08c2b54e6e3aa699afbfb)
(pk 8 34 0x148c66efdf303eada20b5c6713c7568f99b61c95fd7f9fa7ec68dc7eafd8d1d17962fd887f36791a9d90b7cc6d8e020e8e30d9dbfaba2e9aa50e971c9da2ea178d3e6a91083ed8496dc062908df845c4716aa9fe8378e2e957ec0858d1b8fde275670a64f9bb7ac6c9498e46e3c5a94c5c5a0da9d385bafb16dfed567ba56b183ae4707c06c3afd6545eba78368f1cbf7345ba29a5c196321204c5b5d6a9c5e6c799015ed1e21672bf1ae894f84d5c64d1d595ca463f3a8271acd1baf80fa8bdebaa127b190d645e9f4dbd7237f))))))))))))))),
(br 171
(br 159
(br 119
(pk 5 21 0x49d1e5bb0eb918a7d65c363a5c04aefea24709d4e3533bf48d)
(pk 9 31 0x1e609970ee08b6471fc8eee81e3c571fcc64c3b5935934dc3b3525d8625cefb77758e4b89c225b3f51c18cba271e2364d9201ccddd266a6dd658615e08cf6eee17e9b618ad5916d87238b86328e15ebdd38350bd12d4878ecfe6184e97538c5af32aca420cbf45b2bcf904355eccc63b3771ba4ca29a616d9ecc30c366fe5a0d7ba8f039c4ec77fd35e5b0c311931a8d3521ebdcf80b3eee88ca3c8799c4a84d04ee4fd2968dfcc5a92c7662b23395e66fd60ddd3587b736c4c6e7b5ec3268ed2ea2315280e328eda7fb771549d923731afe6344a23378f0ae4cbd94599860595b57539d0b4275716c8e1dc7876098b6dd2cf98b6f6c26dee4bd9dcd4db8d45b08c949f7b1b8eecc9a2895654f38f16b1c75fc5a771abbc573b9d98d3b82cc43cb195146ad8adb0ec71fcecb46a6282470a47855dde6355ba1ae105022f66a3a3b61c1925db62d817a28e4d7ecf80b6736a4fa3ac95cb2eef307c651d58e23f9ad4e13bc827c182488ef4a82374985b0c69f1a195e51cc31dd18ee8d0ed8e7d8b6931b91cc3357747718a9c5c1aa1e6725ba4146ec69fad3073a091b5158dcb55aae3ba0ebd9e58dce88f9b566d))
(br 114
(br 155
(pk 9 33 0xb711d48768b621b48dde8f294262ee6dcb60da8d49ca661aa43e0a808473c2ed88f36462eea20fbba2d8368c48ee590b9f80f48fa2d9e59c36e5d04ecb277d58b224c36aca2d5a31dd5d9e0f6f25738bba4363a0b5eca67289dbd897a2b2b68ec75d2d5a09b69085029dc1f33f9836aeb46d3321e04c43bb677b86a111b8ced5963b08b60a672ceace2236088d679c5b703cb4ee6716ce862a2442bad5938b18eb3d8e676116d05185799264748d7d76cb6cbb8646c310c5da6285185ae7520cb1c82cfe6318eac90cef617d233196c998252ab809135bb4d6d53bf20857388b682791ad9bb9641e7d8eea4a9d88b6d481e7de7952733f7e69ca1dc8477d59f6811cc677e02a251676782e773a69891de4e509b42d55fcc9fd5b628ca93ed9ec32852ec6bf1b46db0c63ec710fee9abed9c45b009d0fd8ebf235150c10fb323b41508ba3479410a0e3567ecf096c40f112393)
(pk 9 35 0x3dd8d3abda65420acdb5290d1edbabb1d840f151e7a77e79dec3b8c9963bf9aa5b3ccfe1ab33ae080f2ec30ae8ddc2e93110e60e227fa7043157809fd8ca89954e74ee36d1ab8dcf2126d65d6eb1c2e22930fec8b677ad1f59c2bd3988aa073b186a60a28a3ccd1a466194c5b61d58540e7f225966b6b1b8c5c2b2730ad4ce155a6513f673cb3a603b5f8e3e9d832219fce83b7d931fd860b32118203a302c5603f6c0dec8ea5d6d1f5f63b3511413fdf8247f3aae15e4c1f6a96a3b39b257e3a35113101cfb1ecc732c73c95c6e3b49c798d479b6993bd09321d5776d42c196e373303d04fa7901530fb7974b1c75830e9a8879e5dc0997f426357e0e635a21eaa509d8db4115b8679091d1f69d7703a4d5c571d91927c7d9d99b1c748d4c6d807b3772ba4c6e536b15c574f8163ac2237e2b956c3988b207cab5fbe9520b2a48301f17c39538d0eab9211d07064352ab0c1261bf8f24401c67d61c7e3694ce6a97ec0f153189939926442c8d5c6279508488d4d92453232c39b71e8d0898c497b370aad52afcdb1e60b867d2bf98a16194cfe5aa3caa8277d58761dbbb4c4654ae1832eda840e226194c62c761a71b))
(br 96
(br 155
(br 113
(pk 4 8 0x63aba246b3c24449a4f23)
(br 119
(pk 5 26 0x12c3ccbe13b4b563b5ac99d7e46998ea08c4b5ad9f436093b990daaef12696e464f)
(pk 9 31 0x2f6c78fc7dc7b30f6c31472a9c5f2d3e2d836f1574150a9c31660b887a9d4242d3e374a7993ef243c88b68da79675633639da7479236ac47e744f30f8474f6c4860676e7178bba82d585c74ec570efc40bb92ca2ce25c63e1753a3a7d4446a7d83660bf75723341bd905642faa7bb6c5b27c85ab85a98646f0de2741d573cb4d85049f47f3289ed1ae3b7b84aa4f2f12391ad5bbc471ee13a35c8dadab548d4b938f6b55423bfdc5b07d4e36f3ed8ab9ee85bb83699bbaf6227be14849a8227ab822bdd13bd0476732b9ad18ef4730d27c63c75646810710b04a691aa5631d6ac8c62140a434848d70f1d635496e15caa5a960fb62a261ec6b69442b5446adc51b9f30db2111a04ce0ebd8a896571da8ebb9d76d48d0132b9a6766d6160dadcce216f30715b387b0c36e33980f64057b12049d86c558599b2447f11f615e0f96ea1635ecc4d5398b615fc4a8ea4211d8887920483bc8774a5af9e03b32e43e02ef324cb56c282a5269d6431d234967791d64a93574429e2ee3bab8462605f33253ec313cc4fd8aa64623b1abe24f18bba95cc61e27a5b386d020ec2acb0ae58daa82f967d2b9dcefcfbf)))
(br 165
(pk 9 31 0x2648e538ebba4d2314c03322b469d8325f8b9de23a65dc76ced0c4697f2e7f159f5b6223dd1daad7e388f1e0d4dac79354af7556df677e1266f65fc123d044e76c55c7410e83969ac53d353a658663499559398e4741f30f6f3b219cbacb5b632619dd87561f4c721eb643d641911992fc9f993524f865f88e1cef230df56938d6e66f66acac3507154daded865f88b6d4e0dac3f30c5271f42234991f6a6dbe135ec718a3b55ee59d58ac36c9c97824c89c26bed27a7265db4ff9846f3db83932f3111581d6866b26d7729de6153123414fdecd782b1d6505eec2938d42747b56f303bbc36a4eaa3bcfac75929a7f4de47750b4d538c974d6472781df43b9da7231ba4d7b6d41976cd6e5c47db8ee3fccc1298c40749a5cd446872b6ede88d97064fe074cdf97edb085cbbc8537f1bb2526a90918c7bcd5c4dd075fb3c047666b2971f48e7964bb8fafe27a1e3a931b8fa8c1accb0c9909e08c91d987c3c048e84025bb5874eeae1d4b82c499ad9ec94f091d1b91988fa312ba684478cc892bf9827189191c0b3c8fb32a63c443e356cfac69d2bc7e3)
(pk 8 39 0x285e66659473e9dc07a24f89d3297d3268c4b47f1fd7bf32b258abddcd2bd867d01efd9e74359711a6e30f1a94a56357e6dedcf212c1e6544376dc39485afc41877f604d53e223b31880e35ddc462711e48c34f0e6ee6349fcd2e0f965865aa3c48fe257b6e61ed7b19d6184813529dcf29aae1271f5273be6c92ca94558679c11adb0d34f331279657e6e3bc46b0e5c6196d5d854193e0146b39049e7f189dc8d2d11a391054988d09d4cc3ab14c6dcbb09dcec1d468b8552ea840ed7b6a76b5b0bbb6762da266b49888991dbb81c44e9e5b72647d2e85d85888873b9d9e4c4243b83e10530cce53a7)))
(br 78
(pk 9 34 0x264788556458e368f2e54de6a38c8fa16ac3ab93db5e4c91c266d5abb24cb1b56772ab0b47ae496d6d68f3ee710ba657b51f21edb98697c64347b565aa13328dc7b3ed42f341169d2659d445630fdca6fa2d8030532da9ccccce076b67d27b1caabd8f2ee01c55a5151576ecc3379a127932ce3e9e5fe552b98f2145195fa9817cf18233bb33c8abcef047c43955e623025342695e3dbead2d5e99f720974fa55338b65ae25936e1757fa7998dddee531bb56618ad34299ab18dddb0538a08b7563ed351e76154b65a7d616733ecca3305b2d6c0b5ed8d1aa3cf347afc0b1b2652cc54e06f184e0783ec6835b22cb9ad16d3224ca8f0f7fd733b04d38028c04d9838052c12f701d9beca719fea78ee52a7df80ef717b648c4cddfc4e94c0fbf5fb33618c3371eeb4ac5f91b34d0ec128cfdf12659be5ada312dc77a235798e816bf0481478dcc3269557)
(br 69
(pk 8 35 0x1688ee45d559a6487b8631f112da195ecb2ca76fe8071a03b98aa6252a7a4d1e351b94c5a8d3f8740ec30995a2a7db4d72c73a61888abfa1bdefcc30c5b23554ac1d5b4a647fabf79b384cb3fda729cc3f9986970384e23d96b63ac68162b3f8d51e1446919f40b634ae77159fc6a8f3b11afdd5b0a08c323462c61399d264f13e0e2dbb6575d75280b32f21ce652f457b01fcff461b0e3466ee7eeac288382fe9d92bc7679a75d061f9ab90f0176ced3ca3c9fc74cb24242704bb94cce93110b82782a7189042b566acec039983dbd21e7704e6d631892f7e7687b8203ab814f282368ba9c3b488270b8523404867749afe644b5fa98ed76f57fbb5)
(br 166
(pk 5 19 0x3b82a669572fb526c284cca040e3b6adfb33b6e2b0f6aba68f64cb0bec0a4d53)
(br 60
(pk 8 28 0x4767332fcd4d646fab91d4797e8d0d7316ac370911f363856c816698388e36b32aad6c99354788fab508b5c4098f34e531d188f6a509c29aaccb2e1723470d968f6536b63a7788d2d328f66aa70d684fa314795ceca534ef6ee01df60ab506c14ac55158b55d3412bd54b4fada9f73236a38e96eb2ed972468395cb53b9fab37b02a69e656138fa79a75d0fb054d11ff4b60ec2a3de62da840a8e571509d4e31295ddeb69b98cc790a6d8d51ef36340b3b96a2b1de1)
(br 51
(pk 9 28 0x7ed95d8c62b94af231a813723e82f99188c141c9905a3c6cb2562380ea2153403fe9359c4d7bbb98c7dfd3b296f676dfbab19476026f2d5e10281dab2d965844e051dd39fa2343147c6a15f8d813064ce4b24932be8fba61df30c4896af1951f1c076187d3a176381604c62650390b111f76227194777d18ad433dabdc0f4e239f5c4351adb3c69a0db6ac67f1888b5b3bae474fa7625942175602b1c6e3c69a3ce2671decc0b3c937d6d59ec675d8cefbd804acc6b93b8c4e261be596e938acfa4b6871a8f6d584ef72d8333a976c71b4c7b03ada2daf62b1d92c9aaeaa4c8fd0a04fa2d88e9a0f836a63d8a6763102b32e462f94561ddce9c271cd5c735ca8c9eece1d82c0a7131ec532d58ac0499bf3196c272bb0f1370b2cfcb1cc04f7576d563eb915ac83eb7155f2cf69de570edcc5602b94b3625711c6d65273bcccd8e315ae402762aac270c37f3ba4c6e4dc68e77e7beac1ebdad)
(pk 7 22 0x1e6aefb19d94c82731299e7b16ac762d8fba719fe8668e4e4f5c91a7763008c31b3309dab0cd1fe86276234f0deda7884ac7b546473b917e577da6fb93225a6b3ab849e4d6310aeffe6932796d9949c02761db3a8888791b26d3805aab773556273cc167beac224ffd1f6ccf315c242261bf99a9c6cf73106d1afd1fcec0b14eaf326729cb693b995)))))))))
(br 165
(br 155
(br 133
(br 178
(pk 7 20 0x759576a79356ba07cf8fb640791deca62997567e4bdeab188bad5e3804c32ca328c455b5e7349deefdc58661f756d2bc67899aac28c6e50f25d0cd29fb22cfe080ebf6dc9fe1f8479213db99c051fca42772aab65caba36ce4aadb6eaa2eba7e45c129b5fbc53e0ca579ef52393b8294cec3f6f59257e0fce837b83bc5ab3394c67e1788a85a1)
(pk 9 35 0x257f6c542ec71438e622ab5ba5d7959c603ad5fb6ab3290b36a7b2ca1ed78040e5d31f0a568b6d5e8b31f4c03c0e9b3c5b6db986468835f94dd3643270f6396eb6631cc5cec3d8ba191ca130b954a74a156861da5896743559f9b725106e1e296bde4297cab5787e9614eb63b7ba94e19560fd8770f79156a55fef4256f4defc9bdd6c0accf2d875f87cf93c4fc1476ab645fed4e39c23e4a6f2f79875ef725b5b36d8e5a552d7560398c94073f6dd4e5a9d6650ce84db1cad5e31f237b8fd8def64aab6ed8f22f64667984ce1aa98c485325096ad74c65402d6d6872ce3b81d84fb2992e266f5c34af3a01c5cece1b6e619691bba3ade8e6fc7916b84c3b75929986d5a9fc4791e7085c128ddd29b56f1930f3874c01773b6250df41ca04c7424315aaf6c75714ab9c617774072202755b329671c7d3a174fdf62370942223db43b561300c598fde3ec04ef271dc3a0472935f81d16fdbdfad81f36eee61bbac6533bb7e129b2e8a7ad80e2ed5829298cdb81dc3cdbe329a13a136abad598fde17f93a4f17710f1267687458a5ef054310cf964aae02a183aee183fa1c2652ba5c1))
(br 121
(pk 8 30 0xc69b07d874f36db75c99ef277f711951115ce6a56ac968bd516e988f6d08e245a2e9a399d8e8196aa188efb18d36d5b33b8b5f623c5d906631d5c66a9d3bd6516f790daf239f64bbd88c7d1db4c8e2e3a22b37e1e6c8ed4e49ce68e5726fec66f711e369838fb7bb18971311d9257d288c4a9c7476144b0504bf5b3268e81d74768b5ecfb820aa8c0ecf4b8f6cda6b68edab676116457a52dd36ccb224aaeeaf607025184f36857d8ccf3831d08c5cb10977226cea7c5)
(br 109
(pk 9 32 0x235900b3cca0ba33ac07dd74214d93544a0f18783094c51631b0c8d16c72d1891318fa533e27dad0849a358bbb8ee0b9f68de2d196a80b0623ee6361309113bc8dbd1f3591c0f8524d2250bc9f719648d7ec1e0a5fb2d22273b60fc843be30927f15dd42607cb8e6234521f1547f924660f11b3bc4f10c809925dc5c475961b6c187ceb8f6774c4b5db0967cedd936a5213b4de5850b25c462e0c8ee45e261b0be6fc0ab927cfc7db0622e63d95c3fbd8556dd08dbd3188cfdc1767614f0736b18bdc7e77967d1caec28988d399e747d894b718ae43169d9096f603d998a14f94f33935ee5529d425711c2bcfc9f03c53aa3df2eb43b01026793e9cd7b1288b6eba0fc632e3b5f81e63e67a7fba20e13a6a8a76b3efb4aaf93bd8a0c8ec144ab214988ea2c7dd6ceeb3db65cfcb1982c11f51c29b578cdf2ae1d6733fdcf72b91a04bf0c51d0452f71dc2054dc6279cdfb2a8fd7ea3e6d934fa3382a71d3b9744fc31db9f155862936c44295d6a816c9ee256abc41e23ad411f77fab)
(pk 9 29 0x2fca8ae1f88eae9e5a2215d5b088f4eee6361e7d9de1cf0928bf4329ac974748ec6294d06cf61caf05277b9345f8d54686972ebe88832f135b0e22c39f37f85ef23b1caa5a3ed9154bbbf9f27f188eae9710d6444e8af36ee31660fa8687a94431d9694a0890b8128fe096b6ec627a7c5d8ad58cc8815ec72e21f4867526af06234f74bc5acc6256dfdc7d50d97710c8e5ab22290a5cba20ca607cdb6c23bba7d36c569ac96bbabf3ec9a257888b5b1f4e97436d729b298a59bdce6c72d595fa185caeb71aa257bcaa9f7d0955dee5a23c69b07c44251db18894c525a4778df974c274a1b21761c088c4616e8c17c93e59e6d6601571185f6e0f8b71ba237588d7283ee188897da1b58e2c93db436d385390f126adb68604242d92413858d367ee7cf1c39871707daddde4548e7eea5628d73558ab91d809569987b08b71d232b987a0b064a59f9661b69e270cefecc62a7b92a9caefdb0e24c54d29de212fb8e62550e0c9a3beb0aaf6250f84654a5734f773ecab0959c1fead852c4f93285ef2aa085))))
(br 135
(br 115
(pk 7 23 0x18719addd2c6a6c295cd6f92113a2df4d723302d59efc19937e0583e64a782ed36353643411db0b060fbe4a5bf5c9584a355084a241ccf7f3242b44d98879d010213fc6296107c0e731da1331d92d7ec79d322cf27e0bbe9db4719d08d40922fd8fc6a474267f6781f3e039d168544ac91caa86334f9907ecd34974fadafdb140e732d5f81fc64f57)
(br 151
(pk 5 27 0x17e734af0265a809fdef459e52e4ac52aa0b249e5a4d1f8281c076b4c90d1e9371f)
(br 107
(pk 8 26 0x15d1e129048c96d3269552bc3e1495398087974948531e554f81efb1e7e425f325d5ca5189f9f23ecfc546207d2ecd1c22574f809b7837f27cd49f6b0b7331987ca48e07ce6140b8333934667e12ab8393ee9531e4fc04ae6df0d2bc545be32cfc8050c228b4b7ecb46b6f2aa63670ed1cb309895e445c017930c3742bc6a60d8e3e7862afd919108a5c78ae8b152aa26e92f2962c2733ec0f7cd491625028fd098ab699132844edfb5931f18d63ef2c920eb8ecae3542620ce6a959748fa87c7c0261596b5cba4fe464b27fe48f552d03d8c6a170711d84533f4f99)
(pk 9 34 0x25ccff3358ccab3e5321e9b27ee54595d8e31fcd1c23375c9698965f619d9652aa2cb41cb9871df23f0a74dfc7c83e6c9622dfc09ac7d4fab88bcf825d89a6e313ec9e0a671fa38c6fe3f93c073ccd36b965794de43fa12c83b59315f09b06c399df231f70c4ac6c23dcf9e58a9b64927a4cd4b2c674bf5090f32844e91e3cf30afe79e79e3e3fc4cc20a61e18171b8fac98c61a3ad7c89fcf252fe3c30d1f9e672591f84e835cf11411fb091d1e0af1065327c8f87f0526c973c04cf1d660567213c70619f8958cab9fb7bae0c337b3f9e4a464f27d1cc7c3a4b898678b638ed1395e02df8081f9208a7df2460f8f2ce61c771f54e7c9cc932224f170e9f452471aaa4ef36d926b4bbb602bb27a4c977918f48cf7933cb7cc5a6a70d54a18f0dea7efc773ff619e7a0f1f3ce269b4ca182201179f39934147ec530d1307))))
(br 151
(pk 9 24 0x1b576bf26aee3b580f9f35e0cf6c3f75805cdb1993387a32ee085407f78b02a5d2bcccf2433a4e40e9a22d7714209fc598b4f134736c76e7ca6e1a4cd433ae910888df28f42199b78f882a73f35934f75a2b5ec0516463ac8bb836ded322b339de027d8a4147d45f8aff548b3e91928025df17ca9576467d6bccb1e2b3e80f353f81c86f94bcf87dda9e51e475d14e097e2a0cadd632071591db535948664a2edddca1fc940fef04afb47c58b4044b3214fa42847d2339be3e60deb01328fb2be215808fc146e934b8cdf653c518d255fa5d323944c56534d81c733f05a130e7f239f46a00afd98a93d167fbb74962ef647d9fb198ad2695e89bed27e5df61119bb9f94f6a2967dbd499dd4fa1c534d35eef1dfdc3faad82877463bdd813054af3f8f26e61a64a6a749928a6dbf1f14df239e923dfb12b8f9e5c3156a527c1edb9dcb58b3bca77119f88c9415e8b3eca693c5c2789f52e4d19575c303cee8b55)
(br 143
(br 107
(pk 8 26 0x33948dc88c99c6477d1bb0894b54e52f26343c4b2de94fb48dfc5bd901c2bcb25bb0b1bb06d6d8718de4896bde4725a9f865ec15edb3ed35cb81f70d649e6a3b7de54329c1f1ba9415e7fc684b9959649998ca46e22a78f0f37290c6aaaf149f42e0fb8f9b47f533548c1e0fb9f479f4e646fe1f91f8e259903cb38c25292658c52b37b2659c538bf32648e4ce3bde7bfccd64331f0b8f932fb330fbd3647b1fc8e4370cfb9f015e974e45e16639a95014446bbd6fe2a589f6a56b629b6d870dd0a7171e8990c2e7d1f7e6a7358d452d5334d)
(br 99
(pk 8 21 0x23f1e12bbda0b3c8e63534520a53ea83bd6539b9368f268aa082b4d9c075ec8e66371b4a62bf207a75ec8679617cbd6375db5454a69f7bf4807bd81f830fc3acc23c78fb67dc07bda7c475319fc80e79297f07eff7e23cad724d1563b7af714d9cc2146fe6332a87f7e3fa9a7cba078a5b609e8f239fa5832d50fe6c63cf5a051f9512c73bdb1a7da6fd611ca82aabdc9bc1bcc3f7f00f72b701fe40f99)
(br 166
(pk 7 23 0x1fcfccf1561665fb3c81c99d53562c3f45a5ae9eb67bed8576054df98dc0ace231d76c465aa6b458fcdb2b5ec0f1fde64a18c451ec93ec6d21ae896678f9ef4ca2efc99479e4eba70fb5fcfc4a4f53)
(br 51
(pk 8 24 0x1cca7071e489e30941f3c7fc180fa63f81719f52ec712bf8e68ed53599d77cc66a13533ee431a5dfbd4b9e6765dd63958467c2eb9ae5fb2a8958df2c91d33b549e350785c2912b251e3f387f24745e10fe8d72c6a8585e66b69dec03c23c2aebfb540e8c3ff3387859267b3af6259938699e3e4c8663f5cbba350391d1e238d16c6bb6c90a4ad2e3abda9d766c3f12e7dfb61d849e58b541f2641f52cd93f4e03fc93e4b535d8a68f07cd62aca0c74fa294dbd6356aa680e5612dec07e3e299bb240fe9)
(pk 9 24 0x6133c944c83a3cfc46e6c9150959c07662854e674c81d8f3c1f0a00f9e4b5c99f87a627c2a9d76bd815351c3f23d8cf2f3cf0baf6a1539b80b7ea630b18891efc25f30780ea79b1c30731b3ccc41a95180f36bf2fd646e2b61078893286174f0fcc51fa3caf233f14a4a69913e1456aa7d330a92919327484cdb243b76296c78c590a7e264c933d3f24b8ea9d72732591de60f18714b51d63479c366f72a94d32613f387ad9c36d96b1c885dfcf72c94a7de6536f4b21f053e895132327bf999aa5236e78d42a36e968c6d29ae6647dbd9e656159fc1e11dfccc520a3d9f4b52d8f1e5d6a722c89e6863a10f2383e4f5c81ef95edfc5244d98aacd69f0a82a7cced512b0e7903e646a6a82935e63f07c65283ff713e671994fa971598c1c62948fb8d526b279b63551f64a5ec81e4311f8ce932a6a79b5d)))))
(br 75
(pk 0 0 0x0)
(br 159
(br 115
(pk 7 19 0x306b2c716e862ac0e3a1dc61293411c39aa55956d54d90cab3048119e98ec56699d02de61ac946bd370c9a0e520b8e8491b1dfc01ca59a38f2219d7c3025e51c2e3b4e34c1d73d85cf26d8abbca1dc63cd391c15e7e19bcb1c239b50c0e63971d57)
(br 107
(pk 9 29 0xc663e2bac91cc3d1f614f9d2a61129f34985c2911cc7ced8e828b31d1edd6414a3d57968b1c647a98450c9d711fbd5d0b86f2e4ba42379f11ea96398a5d04ae63471db3f530c7d3e6fe6152ba1314ec8096ed6c6ea7330b90fde5923d18c6f6592cebc868f2ab6a8b0b92cb5a695e4711812b9648f04310de7caf8c93a73b6a75d7918c2aecb098b5b23e268b2abcec794eb8ae15e5361f06fe3c967cc15e84c1927b066334e35b339f76d4e757a191e8cd6c90648f538131f0ed3f2bd161e6ca2c764eb83295ea3fef23c0592a63ce1cdebb665426c19ad92bd832db93d1edb1e657064ab8d848667015393e5dc7d0f12fe66a354280acbe58945c85730959c7fbd84bf218a3d042ea73f23d5cca234700e986215e6a8961534737d9b718fec1c5d1740ca39e5098dfcd26430bb06e3e353687f1fc3e0ebb06cd131bbe46d4af3982bd75dd2c6b0ec915338ef3b11bede632a9cf2ae8b39)
(pk 8 21 0x4780e9fe90ee793cf231461cf0c6e2bf9a5d76932ec36e5d9a5caf7689e30501343118ae6e253999f7945d99ef57b51f7795db4b912ec2bc377d85d791ca5cda0acfbe4fb31e9159cccd7647015578b82ebcaf697312ba8fbb6171b4b5931e58b59f3afe0c3c773c2e4f076b1af11e47cf2188e9f7949f0d1363974295afe9b1d3a4e46d0bd382e29c79312bbff494f04e9470e7e4d6c949976a78f1fc1c635fdd2f94999d729ad9202c381cf375c6a1d9b79caf0ae8f5d4ff1f09f7f2908ccfe69b53b24cd8e8ee3e79c1113c6576fdc79366a1be0d264f53)))
(pk 8 30 0x1fc9ef12387f36f7128d5764d152ba2246574b8178ff99e77e1e6c935bd6324f4584e67331d1163b5b12a273e7d2648b23cf9f46b847bde29f2af988eb4a50588f84fa577ed36f91a9993c4b9e3fa669c459546a5a5723a59f54e244c82e9f7915e1057b3c613f138ae75aa354265d679d7f67929184b1c25224c948276e97774726d8ab083c23519bca2c9a458027ec2748c9e27264163879d2b8261bf2a89a023f471b5795a00928fc6a43d76bf1d4b8ac56c8ffe6ee798a7e22a735c80be18e92d2ebb0fce1e7aec9a2a0a8b2a9b636e7c0ca2dc35a7378a3df2fe53958e592171b918ae246a4f3b)))))))
(br 166
(br 159
(pk 9 25 0x3a153604db3da10ce88deca3ef49cf68b3cc219dcdb3daecb73a3377c2129330dc36ade66a4b874d4da4a3dfe6775dc261a86adbb304c6677d53086e74779728897cd2730decf3676ab290145275fad5bf64f09330526a22460a7cce80ffa7ace435bd875b6d5e17d807290ee651bb6cba05a89d0280afb5da4ed529f3199f87729d586d9ddbd91ed3cca4357d8ecf79d03a2d34da801f326b7ac949b0d10eb1a93ee9867b176ed924db8f63844cd1c2947852fe9708bc8163ff99dc4d070a4d71926513f9d7e886243aef2789ae1b6ad501666df1c3ec7e74cc9ae1a5c1c70c03e71e7792c6d6523ccd8ebd994db129a84a071a9489b8d5c2910cee475db58863be1149d8ebc735726db8ea3e9c70d44ba12f7a5d4e0fbf99ca28d10c3bcf02df223d160dfb4b8eb543f9f9180688511c04d4026e33c28491d9c3501c6054d4df99e6522eeac43fd53)
(br 145
(pk 7 28 0x11b5516f9028163991ac959e0510ea605f112e4bdd18e6574d5c7426792fcf21fdba8607743851c0a9a2194bac75ebadd6f5f27d25a2ccac73ecee79617889ff43af12eb398eecfdb2630870ac30fd5c6e1d3502c79fc248d)
(pk 9 37 0x47ab08d92ed0f51f775c7c3b91eac477b420793ced36db705329fc9a0711bc8efdb4ca4c7414bf60295f44db3e93415b71ba34259e618143248439283b1ed0f1291a1285c4fb32e3e32bb47797132c7a10eddca1bdaab676dda1ef6e1d9732f0d4e111df6f2736e86290147604e67ba1dc53426509774a6eda4ced0579c26d94af5c05720a07e0a0e1f813b87e8c1ca6dec887b296a9725a149e136cedd58e407256dcca534211ed87148e52ea3ef5fb6da8134990cee791db566dbde8bb5c1d83f3b5eccd26c7a1556d27c26d9951c3a771ca2d37f4538932d5084ed4b9f7f7b643c29bacf23b191dbde8b3cae8759cb26a37b445cae142ee5bae4ce510a2997e93053bc9ef1a26db0e573f08bc8046b87eef5c972156e8a41c9a2d73a73fa35c61c34630cdb9b622741c9a0a11d0bc96e814e9cfe8d7551e1d4c9dc8795c27fed39346a36a14a77bd343f776111bc932a633b0c9c775704c5944ef760fde5167d95fe50c1f9d1121f8d1e27)))
(br 151
(pk 6 23 0x1369ec914fb6e077716c9f16ff465ed852db749da63f896a642708a98451a3c227663c774636a5cce553b5e22d9f49afd5d2841e47a357e35)
(br 173
(br 97
(pk 5 22 0x4a4eff45b2971bdc84e84fd3d8dbfe9d0e53592311b61910e7d09c6ebb1aa3c44fe43)
(br 159
(pk 9 33 0x2388f7b33ee8dc25f25b9c816c380e35938b558f27b7bcc78d27d743dc266351a7d80e15ebb3b8ee6d1d0487967b00eee9f3a612dd11ef3b5d238549b8c46fb30d098c6cf80e74ee61a343a5d3693cd47728cfbba5a3b7f18c8edbb878cf4abd883258ad99b70af749ddb66128deca3dd2eba63c77294db82a3470aed4397d847c6931bb54ee506da9f69a71158f27b49c2dad4637921fbced9547b5a11ff59c7467039d80b1dc69e6ad892781f08ef725a49a6984f63095b3a619f3acc25b351982507c65abd6d315548eca22a77058ef4a938b2ccac02bc49abed262237468938dc55a62ea3bde77792d1dbf8c6ccce33a38e8cd340b25b4c253b19c9c772b198160479295ac0e259549c0b63404563a140a4d016ee8d0e91afb1b8128cee37278eba476fedb0394170b0e514d1d8b28d7d8ec78fb3383efd04c7dd9480b3ec962885c69344b3f151fd98c707153328bfdd70fd46c9b71ac4ca25b0d45d6dd28a2c3ff46b33771df54071dc78ba2ed17eaaab3ba8fb5b3bca3e0e4b1ece37b310ed44465ef238e53e03fe9dc6da7)
(pk 7 36 0x9946027edf781797bc9ed6f7a716491577477257ec7e778e6b4768fc4adb096946be99a64c94c9c0fdec5a725a9844ed5fd0051d9cfa614588709e3cba610a3b9d309116c86c60628d0a58c14f6f4def3b6578472aad1ff754a039d59062b4b60640eee7ac044a931f9c75b0a7e4c74243fd3dd3c2d81df4eea2d8c8e3a4af2927e16340b159fc451e7635)))
(br 153
(pk 8 39 0xe1df364936cf27e935763ae1a7ddb0159224d70dc3234aeee35d760c138d388456a2d8e5179065aac7b3edd2652b9c804cc6bf2095d3cd0ca243373cd64720398c798c08ef5925aaa4ba971a86f1e527a0c7eee86a7479c18532e128958cc37315d8a99caf7b49862461496c5575cc74a119b45b1c233ee95ec864b2b9e58d648ac6e93339952ebb4f2c86de3577753e281e635378afcfad3)
(br 189
(pk 7 34 0x70c538c26a39ad16a971f3363895653e0e2af4c918870aed6c87b8625c64f49999c4b725af6bf03b87edcc25b21fe932ee8b0269ba93bdeedb6a315dbcc8d1daf6ab55b5b16c4ab2712252b380e8d319d69a132a9e4ca391aa3cc3)
(br 133
(pk 6 27 0xa75d53a6e9da05b0ec65e6f133092b8f65b01db605713f94eeec769969f4f24f30c6a8f59)
(br 181
(pk 8 29 0x12e62bda6c0e18b31ca578ec76daf31f29b252bce1e1e89b71ddd974153b235dbb693571745dc64e8fe078b2f65ee89b70298aec29dd9d995747f4733c748cca472bb1d7b515df98cc626e188a55297071fc47a20729a345718995447f93b5419152387ea3e60588c087b3b00dd8cb7b186054683804f30aa626c9c304ddd3e28c6972358e8b32b558e9b62691c627145b1c6a506d5665574263d92e538ab42ee28b231027857b79b6e67269694955162d95cfa46a181fab94dfdaa79895c92d3600f9d12c82c7207774eccd2bcb2cf1c83b76477f2d572eeedc0749d1a3126e2846825fc72d56c2465328314db623ae87b3a3fc6ad8620e95e04847cc75c4a04d92764dc50c4a7fb7745b0a7d338d4b48719e8c6a5a593b4af71f1ca89f5e6ee8a74de2bf)
(br 159
(br 184
(pk 7 18 0xae0708a5ddc6e19299d6b752bcd744c325e7cf35d174e4664d08e9495923911ea80fbf8095339ef0a931b9d0634422a3f2e7f1b86d95dac63e64f1202a8ff990f01c72f33a842d7a7ca6572efee30a4f27594d0c568b)
(pk 9 27 0xe61a4e3923021cafcd7b4d99a88e466ee3b9287ff3124bbcc1ca46d817de620c40456c7972182246d0e576aaf7e607297901c38fabb3ddc63e75c4291b630ca5bd3284f9af73e077cd7b2912998ec715742c3a071cb87b70523a147ee1a4c9e256dcccdb2b9e687fa1100ee1911e41b48fe98cbcb08e143d36dea7c11fd1d96934a4797f499fa3bbba736d1c25c7f23e6db96e5a654d9c4ae468c5fa799d69b54cc4b654cdacf8a475a1c728b1595c626764b37b1b647770a495ef08f0dadbba79269e784aa674bae8d45dbb8673e4f15c1d7b3b88c0e09777993f2ee197b376bcc41ccfdba7bcef4a0ead047d374b50393c57bda5daf70d3e8797b6192e26cf94a4cd51652d90725d49cce934af1d893327b5e61a7d92440c7cccc299c4a3f0101ef6bb775ada7ff4151c8d4e6c2ccc04a44b9aaeddd7b10f5abdad9d2f6299f1833570dc7cba43db7846b2c894af47f28c7cce336180f440a4d5b5d5e95ef79d646394f7ebddb0c4b4d5261acf9e6ae799ca2cbaf24984d9f2b91a93798a44a6c0e771130d762dff5168e1d297cd264d339982a98ed9880be6d7aeca5263a8f2974077e57f949e8981329a2d8ed6c5347749dc769f2bbfe3))
(pk 5 21 0x7ae3f12bdef9774057b23298253b773398c1cdb2d69986792e91a3559)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.result
