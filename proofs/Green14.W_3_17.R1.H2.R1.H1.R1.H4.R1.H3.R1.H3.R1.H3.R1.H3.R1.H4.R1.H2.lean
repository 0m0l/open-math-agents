import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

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

private def cellTable : Nat := 0x10008b8002840034e000a87b9ed3def61f07ae0018d0007b3d2f44002d0f3bcc7a9e580032c001de000c2789e13c6f04001b6000e2779dd3beee1e476e00187000498008840003cebbad0000c3aaea40038ce9ba500106800779d073e001da739cd3a2e61d872cecb95000b9392e44001aa000c4719c538ee240012200198709c1800491c06fe0010b0005337ade1be6ece1b74769b98006ec00344dbb6d000ce8006f9b46ce0003d000fa362d84003c0d7b5c6c9ad36ad6400164d5b55000bb800551a869cd4b4d000ae8001e4003a60005c689a1800181a067cd1b3d0007d33ace1a466e0016b000a0332cc19a65cd2b2d0003a80001c00426001f264991326c8400438c7b1d000f78000898c62cc6b150001a312c440039cc3b0d000e430ac219460e0016e609818005f9805fe000ab0008c2fabe17e5ee0017b0003f8006dc00052001d100008800009745ce0000e5c971800031705be002145b96d2eab61765acbbad45e1698006416859cbcacd0006080060c003e200050589618001a16057cb1abc5915d2caae17a56ccaab46e159800584002d8abaad0009b2aaaa4003260018e5495180061400268a7a9c5414d800524000fa0005700029292a440035ca3a8c52945296a214c50ca9a85000b28001ac002e09fa7c5013d80043c001da00049000ff800024004509ba6c4e1358008040000099a644d131800761304bc9ca5d000f48001892c4ac96a544e9292769413c49e001750005224a9240028491a44499212829040009a0005e4791d8006a11c46e001ac469198001b40009e000370001522a8a11644e001ed0002d2228811243e0006e4390d22e8611842e0008700099212844000ca001d7000fe800054003f60020a40901206801043fc829fd0001880079c003ec7d9f43f0f98001c8f83dc7e9ec418f520e7a10a3ce0015f00073800230f03bc789dc3c8ed80059c0017c759d5000d8800160e839e00080398e5800378e438e000f10003880010c0041e0022b001111ba6e4001ca00004368d91b66c0de35e00020358d5800708d434c6f9a4380d180019c0008c6799c340cd1c26640019065994388c91d2640ec31c8f98c560c580056c001d200152308c118660400316000f90003b17a5e0be2ee001110005d8002b0b82dc5c96c2e8b517e5a40018e000d02c8b18002f40015e0019a2b8ad15e560b02ae0004b00016152544003945394d0002214a5240010851945000be1425040012e0019e2789d800794003b84d935000f18000ec000344b92d0001912a4a09824e0003824891132484001384791c2708d13e460aa22c59915000cb8006f4002c44390c220858004340013e0018020881106400841fe00147000670fa3e07e1ee00189000bc0f23c400112001a1000d98006a8741cc3a8e41d8710ee384002ae000b41b86d8004f86c1ac378d41e8691123440012a000f2198658004786418e000b7000970c23006217e0014b000588003f4003802d8b4170590ba2c40032a001d50005c0aa2a400104298a4158518004885013c2b89c1784d8000fc0005e0022d0010f0922440042e002181184508e2240044821884128410962040003a001f90001307a1e03e0ec1f875000dc0721c4001141b86d0008d06a1a400132000a20c831800154002701785d000da05a160300ac19855000478006902809e0014c0982505212400136000d2088218004f4000f6002110010180005c000240d834070198007a81805c0e82d000e202a0a4000820020900103022084004080781d0001201a0601202c09815000e60120401e01c0f80c080050460204c00c3380431001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10000010000300000000000000000000000000000000, 0x42169421c04210842100000000000000000000000) ∧
    ClosedState 279 (0x200000010000300000040000000000000000000000000, 0x10042169421c04210800000000000000000000000000) :=
⟨(br 114
(br 145
(br 104
(br 136
(pk 8 23 0x46d1bd763051d53f11e76f79b19dea27c4471f9d887d735cfc9df47d6fb0a2aad81c8117935bf13835547e6ead867bee96f74f26ced66303ac440d7d3f1083319d97e7e57f0be8ed668e8a8b1479ee4390d1312ae6022f6fc886fb4486cee656fd148c441a841fb7e6c708bcc3932287f52277586e27131c676ff2cd346724d8dda787e1fa6a12bebf4742f770463d2d5e131631ac9a657f8bd333727b7e27474841a2b730fcc61445654cbdcca4795733beb1c93d217d5475aedf2a95b5)
(br 146
(pk 7 22 0x1dd79ae3f762ae44a7069199d8d56c691e1fe38257e9af8bf8ebe9dc57f1ef8ec578358eb23f5df5f5cedc7673a117e47ff048a2f24a0d11d332139ae79f113b7b906e6ab07cda9602af3f01ba44c4dd9233b5cb36334fd1572200e22451b8ab93133d0eb2d88988bda20d6baa504fdd038c73fd4d930b176c69bc7517aad8c4577a3aa6663b354acb7ed44c45e6795)
(pk 9 26 0xaf9447fae771b5d55b1141b5e2f25c964efa11b1a4dbdceece49bdf1e2be5fd79dd925ea4a22bc12bee66b9af36faaa76adaa4d7936073cd7340a5064782da9beb254af5528b1caf9ce59c7bad6a2f3b15678972fcbcefdddb6f75ee2b9273637f5fa406aadbeb3553b2bcaad4dc11c167438ae8e9665f95f56b981a25cbf3baf375aaa454c9d937ca8bd9a1ae97af89cd73f22b1d54f9b4966abaf1f55f6c4576f756d9ccb643af6ca213955cd6a2f9fc8443c1ff268dedf2fc140acee73d185a7d3b615281a2ae236cd0e057cf9301518af128877c9e6640581cc05b316b4b56d33816f80ef9cb9ec4afb2618a782b9d481a57957af8933b91ac55f30c96df61a2a57d4d830fdce676f73795f37415adf437e79af6a7715475bf1e1627e8715035f397841e7d942448f31c7e6e6c55f8cb9f58c726259271e7e978247eb84b593f49bb097645ffe678c7c254903267e6aac6d115df269a73c403606bebe59839dcafdf2be8cafafc77fe2f588de59c6c2a6faf9c9656c7f5e2363d6635cbdf4b305be6bd335e3d146f7d5ad6eaa8e97e46c62b8bc512a5f11b88f261bb629a6c6363e28a5483476df037fe666faca124d1e5531)))
(br 101
(pk 8 22 0x82348fcd623f4a6bcd8a5b666cecd7d3e55599b34515e9fc68ea91e52639f34e0c8a9b30d0e116b73a4ba7e94a7c24657a116ca71bbec798d1f0459b5ecd5827aa55af116c8b132a5956bdd2e2bf5cca874bbaf1952dd4db3154f929c69e1ae65501174c3aac654bc5710fd61322986cdd1d5ace194e9f2799505864fd28264401d0e5413d88260d186d881b353ac0995589788a9f4d44b948bcaeb7ff)
(br 103
(pk 6 17 0x9a2f3982a08b6a6ab638cf21a16d7eaa4993ec445e79cf2f31d545e8e97e274e93cc5645e7d698e840ad22e92c6faaa527c830eafa63e397)
(br 106
(br 119
(pk 8 22 0xb32752789cd5ad92495392c0d634261b845668c01c8e1bb2908e785333328736676acf70346e59cc4ce7a66f14f39e01f0660c6ed213379e2b58d782c1e12581b1b01aee7ee767d6530ebb198e788b60a233621a599365ae668c466e1ba6e0c396a8db5c26c1a04b3a260df990ab4adbb9af04ab8d3f39667e6cb3c496f95de6156be5809c323157607210349c3b2fd5b4168e8d9e69f9b1b5af9145833cd872d6a99484cd24eab2a5666f09c1478e0d2ed764a52598de2658bb8c199f0e438a44e3737ad4fccbbb1)
(pk 9 31 0x2a411508dd3ccef90e616a99629f09e756ba04d765a946cad7898d873df36538f24d7e43a3f25d93e42988e6e90851429271d1daccd2e7a7b5cb9d48fd6e82512c4d2e768ebf1cede94bf70888b2935fe70e027e2ae4c4875988e370ea9eec5993f9bc476e8dc962eadcf35cff4d7499678c1d4b32dd58b35388b8ce78b69474f3c56a2673c94accc04cf559314de4877ba9f639bc541ebb86377d26227e310daf7695ba419f5674c73c274c5996c497ee906fa94ade5c1fbb22add09f3ad48722b1eba41a4da4b1a2daac289d18a911f276b2c5f254cfbebb53b1cbdcb5c9474d70590610ebd31db77ef174bf29e1da49f59ec4948b6c2b5a3cf9e0a3646ce72753053e63a26d778ea56f1b1afa6f41935355ec4b5a1cbaee30db5ddbe75de06a3a3f4111c265f93c4e45b23623aaa5a477d72ce4cc30e2eb1a989f7684c24e0aab2fea8dd328d8e14113bb8eea64cd7212c50ec9262c768f3e6f75f98f8d2f83))
(br 109
(pk 9 29 0xf9bb0fe0b1c7533bac98a6c146e4cc9c73be8ea9b5532b5ddb083107fd2933966a7a926259a6a1697ea68f762a57e20dfb8ec2803e34c6ce9d68f7f97e9d0779398daa4a7e84d223741ab36383873e834c34995b7faa9572939c1454acce79d5a1aecfaa9870ceab33822888a9ac9f90706557f955f5da28e8da08ae67b85fdca6a5279b9293e93e4da4b376d0e2b938ecced72cc6e2ccaeab6f1ef5516feb2cffd27fd339c14bf5ee7d559660a5f80743893aa0ac189c6eed1b168ff3a94e14b37eeab5946c6e5eed7699d07e17ac3f2127a98dc5b2f77f97ed1d8e59a635b844f268ddd6c73624f8cff4b474119d035262716d5a21b14dd80732b1a0689cd73a8ff45567fb5cb649aa4d1ff0a6bda814ae24d9fac01dcf7f8a4dd66f33b7b81b065254b0c6bca4ff35dd8aed3a2ba8c67678e8b2dd66f35d9c4766be98d662ae422d8dd929889475a934caa7522b8ab9862630e16a587395d8c937642a6ab90626633c1df399e686d69e6377663ab69107d1ff30c619390929638fe9a7a3)
(br 82
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 91
(pk 7 21 0xa76f16ebe7cc775a3a8f96f4ce4c73c9beb9cdef6350e59be5de12769952d73eca49e8732ab4141917effe632cd2f367d57ea8c32614bc2bc743c5da6d554c1502977fa3a2dab55f276c505b3)
(br 133
(pk 7 38 0x15f8109c4d13b5dd6d1767344916c9897b915ef61a6cf982a1c86d635e04cd11262c1bde9b1d4148a13c2d2bbd52ad9035f932bf8d4ba418b7af9747cd621f360cbcde874832cdcf61a752b62d9a0a3aab)
(br 81
(pk 5 13 0x2bff9e2bbb65841b4931ad60c473a56d561b2be5d)
(br 139
(pk 7 26 0x98a749e426f0e6068ce68352d98a9d127d385e4be37d2a628e2b9bcbdd0f292a5867dae027d63eb0bffc5190e42fa6fb740bb67d6339cc698909bc6e6387139db0a3097bebb1d82966d2877d81419320f20c9074a0aeed97becd417bb2368c74dd7efb1)
(pk 9 26 0xdd275dced04ca274742bf20d3fc9b5ddd4bfc504c33ec089c0a6bbbfdc9d9a8dca90694e3a77c26698dba4132a74afa7aac8176c1bbaa4fb3331fb61ef27ec58dafaa83cd3fe96bdd4eaabdeef0d69f4fb5a779709f5f4752ec65d30893c2d2972798c77f52f035a130b5a7914ee835a970685ef5b3a8ee8954816c6bf4e252ed20ccdf91144f9d5de01c55d566182adda28c49d68e661b27ab499d7df25693addef29cba3f776460a54a2a1378c6b4d7d0d82ed7d0f351a35afa8761b46d354082b34af95cc1bb8b5bb8e95faa2d752d216d5f54aef2286c674c4498746c3f9a9535a21bb503467998de437291e215d9fb61ce86eb8083f6966e112943a1b9d13c7e94b0c73cfac6c3309e3528def557ca37a20ec81ea577b2c7e0a0693194d6c4f6891b21b2528c7e9a84c6e68a781a3a8b69be78cff28765939cf233c45b2623c6d6068884c86c3c45b1346c671ce1c236721bad3eb085b63dad1bd1ff1039d6a7586d6a167f457262c76957d86adb1a0e67769262adb0835a28722c0898ab783932f))))))))))))
(br 139
(br 104
(br 118
(pk 7 20 0x126fa324bc1a9c15f5a39d9265716f95de53188cdd99e6b1a73d2cbcefb1d4b35deab32c6beb62f90541ec98d5ce3a059124d3c1614ec06ce98e988eead650886a94e2c605beb212747634cf559512c658518c1dde234c4e7052cda2a72f)
(br 158
(pk 8 23 0x228ec11cf72b8cfd1c1e461105c222a14c4a9aa2a5305438b0c9bbe8422ced8c2831adf58e67dd42bb1aa9bd8d362f32307a4c54ad9b850653c7217d3ce47efcfbe7fcb36e67654e8e83962e78ec8514b2144315e9c320ba94b10fe83c23be531bd0c7885184d27b0c839d908cb454c0382d4c9953543345951d8ae93873f30a9c960a05933cc9c25caedf6333c67e7bd96383c3ffa0542aa2a2773827c7a7f056cced85074991909fbedb133d55bfab)
(pk 9 36 0x3b61876b5bd389d8315cb9c75db2118ef3768987262dbe21b7e3ce7234d6324e9aac372de36ed250dee2ced4ac71b73ccd262a66f3f1622b9ee3bad8deab2c47e2362c4ef348db33b47fd29da5bdc6e0f2627345e4676d8a1d3cb9fce289316cd1d53b4493762b918eb2aed8fdcf8d86f9ee23f9c37a646f62d1cc94e0b131378d9d9189d2c2076c4c36f7235db55c9b7d256fc655b47be70534a47a5834fa16df25acc161401c97fcc37d39262c498b15c1be92624bb135f5f3b7cc360f09851b44df79a1529db35de0a46b18fe4f1a49a7509b12b9262633a5e4408e32b9951e73845dbec15c59d9d5f41fbb4537e4e4226232272c5bdc0382cfcde6eab2ccdee1415c886f0267a0f9ee6c53ec93a112b541744376c2460f47b44f9ab6651333f7f3c628a11781a45077dbe99eeb1e7a9)))
(br 98
(br 96
(pk 8 23 0x7521977a3306553311d3a4d1d4d42aa966957e4d2f9548cf1327a6a21acc3abe596599b8b661662149a8aa52463cec19127dbbb6adb1a524a428b64d6388a5659eb9a4a99a88a56d7dee16398ce81f57158572c49da747ef86ef926a6241c4e4c1ec205681662df47a6ab22a1558a5209fc88c8bf3813588bac260266d3aa854768f5c86940443a92324c15530746c46b155151628fdf01c46eb0752bd91f9a288e9c6e194d3e6b3104c076f733194a66b98cd39a4d22a62f904e3609c7b7ef458b7dd6b98ead279b7b919f39632927)
(pk 9 27 0x322dc3f366a34d6b5f5ce616f92c4864a4864f62b40e91d4b3c710c1a9d02dcd831dcd5f261c6c9b44760a131bb49ce9a81677ac4d481c9afcf6b2784c648d144d6d71fcf4740922ea18eaa834cc8ac68cb479f645933be2c58e9880786fbf2b2c44e75b7c0709f5c452c44d5bcf39f8c98950e6d6d393a46c79cd298a524a508b6aa0ad735ff984ca9db08ae139d61427fad768915ea99b0b1b2649a748a4a4a90fc93a2a44f96f857e73617d05b2498ed0beac964aed113d68b34b903b5d4ed121be91519350ba55aeaa4c426f5616359e11b1dd665f706c31655b1da6257695b837635f5837e68c73d1ce90884edcf8f1da1ae77a02b1a8a336b6930982f1ce702e5aaaea1165255a583197756f7ad2cc635d995a4262ecded35b14652c72cd2ebaeb9bdd29b9855bddae05954c53c2b33056f9f290ab5b19bc9aacd5454adeb93c16fba5038166677994e6d0123ef71bf5cb61d8998ae4cb34ea5258a0486fa1615cbac1b44c6a3631dcccc698857b260ca91a9))
(br 101
(pk 9 23 0x1671e16d0429f42739cf9e140b7a5fd901652e791f1b3e7b27e1f9053113a52738297ed7556916226fe6252c39d2a3ec7b9e6b95051668f658fdafbf13e52f9dc30dd7ae6855058d5297e34fb10282ddbb5d04ada0ca54e95fcce186e55a205620ec4c86533b2c234db87337a9d5b0341505840ad621b8991cacab050767d4ba6554dccafa0b6f0669f4904b61865d0b689629d1336286c3f262d20a59162d95c2f6741e274a1f33793132653350596fa22ec65673cbce1683290dc5b4604caea70bfa5375591af6dceb034e789938de4d55956a705db39ca6140a17d6650dcb6fa4b835dee4e55beca46f1f918f0b332113f0ae2df44c5bf237d821bd50fe7c54ebabc696479bb562c44d8d6cd7a4c4bd2bb4cd43bce6f78d899c6e08881de37a7328bac6602663a2d994e098b9d2315d1f1b3788aa994998aeaba2c64c5d67d167385bd2371ce25ca49c27a73ad1cf9a234958d8ae1e2ad04949fcf9148e0e349393e9ec6461395d35d7057b73cc1e2a6696fb173c0382e9c83cd5022fe335829f6cc827d460fd133109c6c226d90ccf6348db3332b0dc4bc360b63551bd3a6a0fbd87)
(br 103
(pk 8 25 0x4bb4ac464d2752a71a47fc90d92f20cd2cd05f3c960bd895b3e73bb60bdd09f0634aa46444153f9b6eda5c7e82c669dd1678b5e1c37ead7d9f9936dddb23f74ca7889d058c8f3a8b306328f1a56273828eadd4561a7dafea19a3a8b9481fafe2878102b32a418ea2c33293493950d4b82e7d2547e3846ac498b4e99a3709a3d089e94ab4c760e04e7bc56b0cb18eb5654a2be4691116b12b67c55e922a582658939b14a50b78de21a955b4d5)
(br 83
(pk 9 35 0x252436ad9fa0816664d24c88c729c6933739bc66e90fcdc79d544c42f1c2622f06635186fe732707e0b27a3952c68ddd65bad0c682a621ab7e4728be705dcce73624c58d40e5ccea5ccfd561fe9131d760d0929e794a24e95f3b0640e61b343b94a131cc321bd2b674bd60f9e58a0550d0b67593c6c0ac69778b3c4d572b93e7eab498c857edb4583f909cc6d4b4be5a28d8dd830b52a0481db116d2c1124d3124c145b062dbe4a546433f1d3fc514c21697334c3b102b6ccc28d8c6e8e899db045292f761a96e9346e2ca5c708cb9a4dee2c4e4d6b8de748d1db70db160b0a0573953bab724fd4de54e36cd3a05676436468e92413c455b412635a373865696c81c867d837ca36bd73d6e472502a7d268d8dd0258b458e3a96632d2171e023d2be725d69340ad8d55691bb311c3c2433e906d146d832c5f24516c81dcf47426b79584ce52d2c242bd9f73c8d1e2709adc1a87)
(br 109
(br 105
(pk 8 22 0x4f3f5505856358373c262476239e752eedac9f9bcb59156d56387ea465ad03acbb6f9e05b14cc8ccf73a80bf2cd02d5bb6b257043657f9252947c2b5b4bb623bdcca593e64f4111d5957b6ebbd14bb10fdcd64995a5d7bf1d8ecfd3376d55a4cacf7d710328e999ebb1131fdc1644ab9069776ccdad2b707520b2789f029d76d65f99bdc2d029360d4a3726bd5257cacbb60d118ae7c8bc68f)
(br 95
(pk 8 26 0x4b82bb328ae6f1be5c96c62cdda08893d8f4457d0d02a99666f79a664d94b1c6e5eed22589652d6af5cf94966d228853200ba352a52f74cc9a6f94a5dfe3f420702b2e7a3d497306929c6a94ab4b3e2c18dcb65492f292f4cc397a266649687948b69d7d21bba323aa5d969d262fb636fdae1fd2986e79350ec18dda5f246b1fac9fda2d1cd1ccb4b1df7d40eac6fa9763a4cb37aa998d0566ea35fe352d726ca467310d1ba1d0c07eabc6fd31a14e7dccc369d12a674b33e743537ca1f08cbeb344ea4f63966976927)
(br 93
(pk 0 0 0x0)
(br 82
(pk 4 7 0xcd48bac1de8b6d1c4e8f)
(br 78
(pk 5 14 0x1297c64cdd7a2ae61935cf0e60a2aef706a7c25ed96319)
(pk 9 28 0x173529070b7a4b3638571bee80aee4c49ca5f64f270dc4f93fa2c498e0c3ebce677b843f315f09949e999d62ba88dc7544a55e3b48f3a67596ceb271f7464ddbc6952eb4a520c9b8d1baf45739cb305c2007637449de2740d2bf721b3f31cea6a7059330650d2a6677f103f9489f278499e8ed2829760d3a370c3fa94b06a7c73e96d644fea1db74571b931c2de0fc94e349e7f361b629984e30cfdf6e79f3269be4cc69f64c887f527d1fe0c939587e67e39e176c58d194e319026352bbc2fe40395c0ac4f0b3bc21ff58b625785f38d0b6c26e7ce0c4cce741df4b1c261b259b1c5b4a5aeaa6f0a5faa937e116ead8cc6966f539d4cc2574a5d9038cc08d1a90e6d8b06f9df273c78160a5768b1933d89383ab489c64deec2e9c83c9c398d24e9473deb069768e58b9e75d38a1a1ccc33aed9f98eb007c6e10733731b834e8a1aa730a3d8313815b0d97e9d6cd4f337ce93870ae64c2fa9597494e32073e7f910e56fdc24d60d28e286a4a40ea7633f31758d76cbf7cbe75968fb18d8c352822e713a4aa832f7058524df98ee0e052d875eb0289eb61392729fa2346d9fe38f3aa5987e94b9ed8b0659af53aa763473c232c76b))))))
(pk 9 34 0x374dd0fed6249864a6749d4f1155d48dcb5c9bb6873c4a78f2a7e4a921bb6588c9f9966939a97b64bd5530e622f6745ac7f8f0385f2d23808a1a09494d5634495de05ed9053c7347ccea24aef52913d65ea49a5ebf30936508b0519bb2255ef76ba088d3f07eee7f2047e9de119759a91ba4d5b269f9b78ee36478ec4d77b66248dc4e93d11070fd0529f8badd7aa0a168bea2cac9fcec20eeea5f697638b65ee59bd43c6a6ef30a4c437e985862f5bac77d63484b3a9131664a775262d908fd3a06f3c9a1debbeb1b0e5de8795a190e94a56ca27256872119539b9a5bdf28c252f1461621439251b0ef3fc89d6b2b7671822f54a4de7adbb747e824ef59a9138dca92042bacdb5bb941aef03fcba9415b937d4585dc68c6fce33f32b6f91159414d5731f82bf3512bb25c1519b19595c76c25dea7171d09ed89533a5acce63bfddfe22d6bce16838fc4e1d8b41ff763907552f70a4e7329b170c6ede4a42dd4859bcb5a7795cd8aa53aae023799c092956cd0d4f4cdaea6aaab3b30c94cefa87ed8c123c2699776c9493d8e1f8b532d7a43bb5ce8b5bb53adc835963ad1528c474ebf21c474e8f4b)))))))
(br 133
(br 155
(br 105
(pk 7 25 0x81a9205b58d2d7b10920d01df035e2ca7bf32f396445bd2e845d8ae6ab1fb488bcf5ebe426c6a6aee1be041f5cd294835a9147f5e82d1d8d73d3577ed83f333f35e95ffb903a55201ada49ff1252a7174bc483a927915baab694f8785cf66d752986da82b5af4dfd78b69f39cefa21253a1f175ef079a5fbe89a2daa7673)
(br 109
(pk 6 20 0xd109f0e16f276e98d1652deacb5e36f954a6956ca13accc6833157866a7380663e81c9887eabc1c39025d2f52c0d078321ec1c744f93)
(br 113
(pk 7 25 0x39e3f3bad94d6f73291bdf8293133499b9e94eb8c9aff27c913e7826b899f2cf5294ab24c6f61cc314e27098c9630e70c0cc4760df20b452d78d33c5d52af7620f0fcfe64f60733498ca417643361f5cd713116088e70ea40f03d5f1b21eac449888b047ea54b3e54a4f1aecb1b6d4d41127b6a09b80ad773986f924c5294a39947e6bb682f1a6fc9ebc1ec1a94cf73d3577)
(pk 9 28 0xe7ebae62d8b1c1b7bb7eb5ab627418738670d43d498639e5e236dc2e8b1977f8d1337dab65e7cc5d4122167f2e79573e5833c7081a637e858b47a755be76cd1b3e498c391be7898d481afa7ce0d05b42f0d661b69cd11d5282eb5a8515f1b5cc262da442356fa5984d8d5aa6bb121c8707f2929e1ccd57c496f7c84d3a07ec30560ed6135499b84c3a25498687fb0b59fb5d3c9cbc8db62454cd5278b0a06cb6643ac4d7826bb622f22b6673457cce63706be88bea7a845f98fee6019919b3e5b3871f3aeb58d9cf30df4fcd346888a7c10920f05a96d93309666d541b7eb540b1ad1d734a5b3416c552af8e89e228775b9e3f229b3b57c8dc39a3a834a1fb06239353552ad5044ec6af4268e9669620ec4e73f909a522aed1c9af9d5641cda2ea3a2726a5223be5665a9b58d26a79b1068af6d452759e2f21e6a36f3def2743c9da501b7a4b7719))))
(br 151
(pk 9 30 0x414d82b1ab2b77d93eac3621e58953baca661cc442b4e53db957735ab68822ea40d0ba9d53abd8ac989f8ea57bba6ce72cdb13703f7437d9aa5f237d5b0641b28aa8ebd07560c446e1b51444799b9f9aa39fa809f3167726259becbc179530649876886e1becc1e4d658dfd6135bb246f9b7d9b35990489936a26a18446e9e60d6eabc68441eb7279662c5ab69ebb327adcb2b71611055996e874e0fdeac74f366b354760d2e67a7be22843313d560ef6331d58e1e1bc3fdeeb4bb7e22bb950356aa8ed1d237b8ddf6b569f7adc73c7e46b7ea556fded13b915e81bb45f6db643bc162056774eaef7dfbdb43d2909b7c306560b4cb8226d2b522cc187115296f91a1b9fa786df7d31bdd51d43368af426b77ae0c6efb54193ceea525ecc22b691a7e6531626e4695112976646eca1d0c4b156909dfef594543998d3057f8897b3236bc7dfbc9de0a1bfae486eb69157a1d61d3557a946f7726bd427ef02913d69b2c6ed25e92dbf4a5d6cb6e828dcdb6e37fa65c2392df04e6c2797506a3d58f9663a60d8d2a43c4bdf9f)
(br 159
(pk 9 27 0x37f5d3a4c597eb4d64f56f73f4b8755b8792e4720b3b24bd07aa485b34faca0905b47e23d5966167ba2cfd41ff6ab9983c03986d8aa393bdfb99c5e4b590f8888ec1ae6b565366fb07b1a4b2ae0bb8f55aa36223fa46f9b75db36340d2de6df25acbd51d8406879dc6782037ec9c226725a7c54f3596068b6b5475658322b5c5de3ea683bd609945fef1ae0f5941dee53bd5070b5a4d782ce4de3446e6edcab33fbcdf57de9667bd7bf635d5736fbdd20aaddc57c6ceb9b6526cbd6b5f1f6ee6b88b68fc83c15a9ae8a532496657c9c863ac9926ed8f5453bb7cf348d1dcaaf710ec89d8355abe4992704f35b42a43368f36988a3e21d7cb1691383ebdab1b1939486d1f5ac0d548bd0fbc11e4cda2757da41fab6f760d946337be093bdbdd567365fe94e453b8545f64d286df2ccf96217914f7b1a97824e7398603efe78623a995f2975b974b277475834fc081f4569bd3de58af5f2870bd9a6554a3aa8e1e252eb5aaf6ddbea8f6b05f8334b6d7c7bc9d666ff2443a3a1eaf65823ca47e452f21e942aee6d2940384d6a43ec55f5f2bc626108e17acc75fb2d85e4eeb03cf9abe670c5d6811d60c98b)
(br 101
(pk 6 26 0x2ebd439a6aa7234e71f93bcafaacdcdb0dd312df742d6655ac53e61b0f1d445c699ca751d0455f48583)
(br 91
(pk 5 13 0x1b5833f16d16110f2623b9d8d4f87df504845475)
(br 83
(pk 5 23 0xab7e9b758cf3a976b84c5b5aaf5292595645ba4c5046d7d8b24cbd1d1d4853e43)
(pk 9 31 0x2342206be84e379157b9e7ee9f6ed73ee8d7c8adab50450775ad58e457d8bada602ca2781b5f6fdd6da136ba94de4b6cdf62265ab1f6beb517698692df87e45d6da46d7c6d657ab444e36e1648b5e8a6c19f843c9d7def29d63a4b9e105a6ac92c585a30229d7a58e9130de9fae5345139795f0deaf99e9491abd4f1657ead92d7c686527858fdcf52aef259b7489cafecc73a295736c926cdbae57a629a8936773d5627259b427174c5d772acf5274da945b11262a6bbd357d9716e53e79cec90bbae694525b9ccd3ef77549316cd2ec6951b45e8719ccfba2c6bb6e736493dae9740a0eb5af5b339cea2c42ac68b16d26d5bfc48d12f57b33670e6d84383bd4a135de73d77b95277a6a5bd3aa57a77636ad51e41b4497a6b57bc2c7c153ef392698c14f92652d484c967e6a763493b589257ff717422d31f15fc69265e2e926daaf5acb116368270e4e1394e9317d3d705af4dcc33e348f95432be4c63a39cfdcaf770b1ce164423b55d4ac730d77ab7bab702fe40b77125b45edf2630e6a36d3af41cf5f55914a40d09a06a49637a28b7938eb082d0cab2ea7d667a8da49e8a1a1)))))))
(br 136
(br 155
(br 146
(pk 8 18 0x3279d6d560fdb9d4932afee9086ae8661d5dcb765a992b32283107d2e768e1957d622c4d28d39da3ef72afb61cf2f13c9abd5a839f67d4d4a513bacc5bc99354331159e6bde73b2c65db53acab76a0be4d1d76def59214f8fcd666d6356c88b7007330e5497a4c18ac4cb1870668cdd6f72a50d8627d1912b46db0c3d29bb5f10f264e6cd3eb2a7190bba9a1a2261a776cc8d754ad5ab284dd43aa46ec6169989d5b5295285144ad4e4d9329cc85f52da23626239152b369c354d78a76d114ad354cccf56d6eaf2be2fe790919dd4a9fb53f)
(br 153
(pk 7 19 0x49be44d3314a9892da4512af4ee165faad1d2ac7c112c64d190f5a534991cf9144e4fd591426d9a9c81a946a6a4f8bec8932f618d570546d327de683cad1f552583e55c28edb9de5232e1c8aa936af4263faf)
(br 195
(pk 7 19 0xafd99e23a8838f8975f76ce71244b3a90d929eac2d2d4594e14b7d267ba3a27214ccaddcc6e8d8875e9581a07a9486b4afb33e29c8754ce5f9ce0a788dbd28ea7e6a52a3a93f33cd00eaf592284c4ed9bd5353b8bd5f53ee8968756cdd43d9178f177025c68ef56cb5bb499)
(br 202
(pk 8 25 0x54a7d5f36ed4179160e33de7cdee7e45a9949334f9153f83f6627ed4dc879a8379f57e564f70fd5b1b89ea95e0d04f0e4d0356a3768e6d17abe2d2c90abe4b368bd54890e6d4ad5eb5162f035f2e7a255953ca4fb6a1d67f205dd350eb4a373d5b67d73b7e671b62c15d622dd798618532c4e65fd31c4afcc1ef3f9ce11c894fdcd0fc6265d52253719c591a5a8d456fa2b3e68953119019b37e5133d8c353bb74e756c7fd630c0b5f1693e7cfd4af85a46be40d54b6287114d15384a5d11251d409dcbf4f9d64c5ab687cb5a302d6e9d6b607cf82f1a1fbb7560699)
(pk 9 24 0x949d5a417a688b3dd336911c0bd20a23929450ea4e61abfbf0e71ad56511445659f887b9bf3ce56cf939fbfb546c9a73cbcfcdf8a57c9faa45e9f67b86a1de3104d04e1cfc55e56d888e7386a27dee2689c475ab4f587d88d27ceacac6aad6c0bd6def290eb3f10981a5b910f721c656e359f817486a73a88751785f6acf21c8ab711652988f5d256feddbed87d65b12c4bce432626730fee160f992573efb3d4642cea6fe9898a30787e3aab4848d4e6688eeb099bdd31034b15e9864d2f0ef20e6fe4eea7d739b806e8466b43bd5f2b2073b9b19989cad0f7c95a0d258ca273bac90e7e32a63e2575f5933c9a0f2113a188cbc5ae94ca4b7c9197e2757a28f9abf7a0d6a421ac3cb0dd0e848c4947585b10e6162f25b1a2675f1e67e678bc2c869e565f8c8a61de42176a11b268a22a19f21bec4c35792c64862722c2b0cd92aac4afb2ead52eb6d)))))
(br 161
(pk 8 26 0x16a6f94e9fa51d0f909940f54bb6df534facb09b5f25884c884f3dfa69d7c154d3cd7e2fd5f53b18ea2b8e27d0ca497c92d531134bf5957d92a71ff582a86a8a8c935db7bd64757df507533f6228985e8ef36c45aa19fdd1d6137f4c3e9f0ad38db5f2626e555988d956375abd4e13591d43fa606966f936d2955270fac31efc90a5e223f07f8da92375e1faa53cf7a622ae17f840713c9c4d598c37dc7499ec4a6ab4a17c38f9759f94fbf18efd132a1c15f28a1995849370ff741e591be131ba45a9fa788aa9193ba1db14d2a8899eb12cdb40f2dcc64779f90e14a94c5b51d32529fb32d7c28b68daee6fc9c1e07fd9f7a4ca3aa3a54050f9f93)
(br 151
(pk 7 18 0x281adfaa88d37099a6d4a698acaac6e97bd4fddb1baa7be7513131b6e3abb63f5559c729b48f8f89354ce79494ddb131ad8ea6eefc3f3764875aa973aead378c5bb1ca5661a4bfd4b7c7594f)
(br 156
(pk 7 24 0xf52b63cf5cfd2ef7a7d0b24ce7d2f77afd33bde788b194a9ea992491f5b6be7a9d4ab4dae0f9329b5d268c649f9f3cb0894d6efa2f3e2f788f8d6615f93222a0a451f91e915b94f59446e49afcd74d)
(br 153
(pk 7 19 0x1ef21fd13cf9dcda4a4bc27a732d4e23d34d564a7841e29c261413a53b3b24d11d35df03d3fbe9f98cc74c28311def0785a93aa2b756a96fcee4655eba7df4ab9588e4d1fac8f9afa453949dc3ed23ea6e5945ae3f53aa9f614886daaeb98fd5f6bf0bcf5a60f2fdae7756cd33e69dd53acbf7634f)
(br 159
(pk 9 24 0x53b77de0a423ca7e9f7020a5ae7be538d3e6e878cb8463df27d26df3683bc350c4fb451363df5f746b11594517d9ae8a3e38c353eed6b61bf1ef8c8e22fd3e9f1116f76bb7f974cf5213a8c6452922a7f6fbe862514d5972e4988e9bd52eeb6b97b94d5458c9d7c7cc8e53fba453b48ea83bec9a7dbec2f9d8d642f23bd59cafa5254fdbac548db2a7df27db394e8c65ca7e9f656c4d7a670d5f6667d9137d4ead9f17d1e74fe32b4356faeadee069b51b23d58ee56d7dbe46f9098074d49f931141aaf39e9632f74bc936d0eacb1ad5e23997e939aec6ad8bcdb5de8e52eb4d4ee55afad4c654dd27f8964ca237d4fbdca2112393f8c47ddef6acba62365bacda18986d5bf6bb7d4e8a3ea2909b6c8c6859622a67ddf539d49f252fb26ce2336aa43983d6596c2eb11eac4524f5c5ef783cda4e17bfdd27d973f)
(pk 8 26 0xd75681a22fa959f64c36b62f98773d521e7069dc3ed72589222ad6fd7c26156cd5f970db262adfa721da4cf8443cfdc638b5dd56d99b63a9f88ad463e49b816ebd3325cf8d96dee0d48e0fc423ac9a9e365af72beabc22b67564b2cc7071bcd83afa8fc1e773c7de53631bb298ca237fb0af96e83a4c8a7efb37150d4cf7cef7b5fd749a5bdcad9f2b5c9abe425294ed485b55a43ca421e1a90f9f9a4472269650855b37077846e5b28bdf7b980b24751e72577511d989967e1499e6c6521f89d5fd00ef95a253f110fd26a9110fe9c3ebbf1c67fbc958d4adca4fddcec6c929b1f5cadcdbed9c7735c7c5e21f5ebe3719da5845eaf3495bd765ad04c75df31c1a1ffd27aa13a3)))))))
(br 135
(br 118
(pk 9 27 0x4a762068071254cb59141d609956a04b5e38dc0b3602d94bc502a7aa278df49507e0b6b53a1154ccf8af27b2d37a40d217bd2e24a7cb32d9cf0fe0caf193be89f29f76197c9624b73d02a71758d60cee574cddad6c6aef53b747657417d9dd6e6709b4962252429b3badccff5bafb937ca9b061fc21e2c72a16f4b0676b581ae7b087856aaca4dec2fb0993d096282f925d7c56cf8ad94a0966d22db0b15be4264f5b962af01d18155e5acc88f49da9b445725caa2ba5c9e82fb2d65468ad74a3f56abe9c99fd948a5a783b48548a9996c52beecc8b4caa1e4a4d1ab8e3e57c26fa66a9915335294a5b7e69e2a7932be139a95e20707c5b998fcf8bee52c1a05269a8de7cfaaa67658fd8d0fb4892c18ecae4516c26bbd6e5bd3a983ceeaf91e18701199b1b85a2a70367d26cf709b06b7056cc81c8a324b1245486c926a6b22dc4466a7b5c0e968beb192d64d9bb3ec7f5415367dc16bd7cb257196165cb2d987cc98519a3952ca16d)
(br 115
(pk 7 24 0xd1f90350f5faf30c43fc89914afd6a9477c74d84e54d25b0cdfb64dd824d42aef2914ab56da91ae4d7dd7cde9b41111516cafb3915290a85b589febc0ada1a895523aacb74f168a9c923489991ef324f3b84da4c7ad0513b45a396627d7c3cb5a9d08ceaf9bddb68a99629aaef1d45b4da084c45655209d556e1094d5ad7db240d539f)
(br 109
(pk 9 35 0x7a89e2b857f9c7c40e8d84f88ed34329e6587153f382b668da66b302ef87e4737b5e522cc94e8e0721ca9d25988e5b10f53f201597bb668d331fb0b7d8ed232cd1a71ac6334cf9419298615c28cdacc756cc1923a6ca215a494bb1570cbc5834b1660ba384b0ad2d7279d93899bb30a682b06d1c1693b5da494e34476cf6243bec5b416c4f9a9616bad6c8b329e116cdc194b069044e4090e03ca423ef7c90f7a32c1b4759035af54bd09c1f766f0f1c3f4777a2dca494cb97b1b0149c7ecb02b611168e2aec74116da519525488bb6cd045b4f349b86f9482a0a36373263857c3645eb0aa762c1ac8dc6455d4e1978d50a9c2a515c6b658fd1b7646c75325281d99038c5b057c36464fa766eb3ad0b32b9297643d290fbdc77ba4109e5261a9447fe63630e6e0525deb470896c5495c158d083b263636b56bb661f0366a1e352eb7d1925a5da41fd1c4e7bd3d64a85d2f4fa6f4f1750735fe5d81a976cc0a8d64550806e348dbb63aab1be85bdf4a38fdf7c1f87949293f11b19ad8b49de8957f72a1a4b4d61dbe4e55c190e27f9266c1de801f1aa91de0d0f64d8a1af)
(pk 9 27 0x3495f8734dac871cc458d1f4096e12ebe3a89d8d53d2c65e88b62b302e0f7ca7f41f02e8dde690feccad5ad7aecd3f2206ef7737d6b3bbeaef426bb7608854c59917bc3e6fbd75c45d99e26fca5a504b12530ea910fc8b120666c19098f5def4126bf2692cf667dbbcd1a9af9f64f5422114f6b9d9e28c272ab7e0afa59a0d7db44f637ab2dd6aa1fda955147bc4c2a09bfa39294655b598e5c59b19b83eecda641e9abd426d8b6663326e8500e375e2b77d82fbc9e6fadc9ef537cb9569e526faad32d60b5227815ae6541279b61e377a9246fee9bc9c53df0dc4555bf485883d5ad7d2d9a9aa5ef7da096c0a4a77cce4a562d2a94bfd1b17768e24abd4c26a900ea769f90b1a77d6fbec2613e9569eb2e0e68d9298721f7c96cb1bfcfaf5a9dc999109ab5a4296bd1cd2972d9bef109c2694879a5be21bab4ca61bc5add04a056fb1ba6de23f4bb7ca2f5693219e2db66eda5edd331d49ab52dc883da3a52faf7a0a78f886cdedd6cd4ceefa1ccab020f27a109c82c97583c2aa479e96d2a37d05ef35c2a5cd7af8893cf12cd5a2cd2ef50e126a4afb69623c50e4bd3b50d1d7e4a9229e267bbc4b322a2bd961))))
(br 134
(br 115
(pk 9 31 0x633387f2941d506a90ad12c4c75e15f1a78a05a5ea36e39bc6d548da2f328ea0ac69cea657d4e17c93c9495cf924fd2a9f744ca43035fb99deadd124df640ae7d7c31d0cbddc30a29b6a9f99f33c49e4d635915c1fb111d2a3a9f04c6d0f23a15a39510d8d5f4231f4889b87353108d4b4829f720c13669cf5482a36038cd8e85f64c286825f96207954ac431d445a94745455ebc22e126b1ab20fd88df91762ee7d6e828fdef21a9d1d6915d8694a9178343248e3750cd31211de99dbc6228530ceea14196b2ae6377e6379e1d55552cf08b6ede225517955862a670553694acde73d62827eda4767c59cf1163bb6c66f5014ccbc754a46ac3362b6fd96678ab93130d4a30cab62266d12f6d0ae19ade30ceed2cb11a7b459ee456d56d4e5e37416fc2f9499e7e17c74473e2309d783f2f187a414861869efb1115d4e0a06aa5b131cabb6b7e36b3d1d1b43ab3ebd3e2c0b092d1e7abcfc16c991968aaf0fd2b3b84c30d3d179e67827071b41a298506da45d895e33644657a2ca4d21e09fcabe0e618604573f6188735187f41377597c97806ca63a5aca5f94090d1d57aca0a10737e69f117aab25ae27a10993566a421b9a04fcc7edf81a58cfbb)
(br 98
(pk 5 27 0x5885ad15ad8e7707b4b7cfdf60a3a9316599475f22abbd5f555381a154521231141ec3)
(pk 9 32 0x6fc679f997bd9627fc83bd7a83b1d84af099e27c54af96599b54219ddef3a90c3aa79e26e6dac8b05a622785e337c2f1c81595eb7db39482ce7d7e494f08751faddfb9bd84375eec60f6fb26a82e6d1427d37395e25a1cf956a4299543fa0baf8174eb294a3a9f54a95f22fef55f07bb09e769ba65f95ea507aa652afa313c3f9f3b986a51310f36abe2a84763722b1c549aca39f643f94b3ddf2c299b2db11d53676fa7d4257004cba2db311015ef9940be88b540b5fe14fd79d83f52af83c21a9be53e5faa4db5eafa313d088cae3b3691b2e91cf4fbb0fabe0f6fbe51d3b9197ebd117626193f52a5151299f4dd73e9b4a74e4b5ad1d2dcd28621d9156b8772cdeb1b6694a042c55be8aaf98cd184766847762287bb9c433b6b89d31cf22d36910cda03962f941cfcb2df1afcf21bdf4c7eb9a3abbc8c45a93b8aa111726bc1e2b8513dbed70686c45816caa90d074d77d3e21d388b85f27706fcf0569556d39e6635eec1f7c92c4cd8b1e3a15514dca8322c334e94b21ddba29b508ec2ca59dcae6498a6a13154fb2d8486aaf903443af01ce7814842cecef5f5f1f3a396245472b)))
(br 178
(pk 6 17 0x9f3f5f83c6ead2339edcca5ba52c69e69157556eb87e43578eb5b35cb616c7ff4b72a362bfd25bef8cbf62fe5d5f)
(br 146
(br 155
(br 115
(pk 9 30 0x1525891a2c458c09f98426be86a89b4b9ccd4a4d1bf3d073ed6c589b5df485e6d52c4a1b748ee5e4d678958b6a26ea6a7e2ad85ff46e16a6b22b89cd70568eb49871dd0e1ee8e89c57a1982bee9350e8e89fb6a710ca4877d11a8796163a50f3e11d1cafbf309cbdea0f533e2b7ad344cd6d1b608da651b2339e2658a3a21a92a6521189cbcda864d4854d535e1bd07a02af368e636abd7e2d65e1788320757c1e0667e68e97e82a5295b5f2c310606c9523435a6b6956481d033e530df404bc0668da2f910ec9b4afd288e7cbf873f1b5b11b7498604e1ca5ad30d6505b17e63b873ad8dae70bc13579facbf7f51bd2941fa30df50ed8a695a642f2ba28dee16c74a2f579030e2363a52ca4c75b252a57730d911a17c1c3dc79e586aadac9bceee1bf43f2b94a16b25883d522b9350f3e9895f6e82fea9c867d27098daee94861c0a0e78a9c266d54bd4cf3b9789a979b61c8944e399f6c83ca973d4a8757eb4771874e8c4397a9c8e3a43bea3af93ba94ae0796b473eb3)
(pk 9 29 0x36984fdba5bacc75a75ed79f9bf4879ab493557e3a09abf620fbb94e0d2cd486e8a04d8daf124a9b72bfeb4b453533c1e7752ad6bd4329c3e646d5933d963a9312bcfd02a9228b0c95c2b8c83d05f652412711d325e30d3bf357ad2f557d7e6116bc259aa48ad16ea534e2f6341e5ae94f13b8c98dd2fa5f83faf17c741f2729464af5a2be9ca7a5634ee8eab48ae7aa5f4da8c21d78b2750799ea90d47d5f36dba2ba94eecb23691796c6bd31fa130c4213f9d58d4e4779b6d2fad9e8687cce7e1f87c0d53b5e9952b329cc8222c7f0e5296632213f4654d90896c469310f737986ba88e56b098d19085be803c395acf3f32a98fa98bcc4c76254eb8f3598478a381a92ca40f617ca9d5eb121c5d61eb41e4e117d192fd6b1b96259985291f962322daf46eaf8711b1d46c3e579381b359f))
(br 151
(pk 9 36 0x115757d934cfad17a9aa38d6799f33cd33d4ebd21c7d14721b7cee6d0fcdc79d789a8a218ef277531edc9307acb6c5b6649834453a9bde4a463686d816f53a1c2fdf3cd21e7c2fba973149f31bc7df628dbabc59859b8f36a38de8c51233a8958df64fc755784e250ae6d43adc6ef32cb0c2b8ddef0fbecf9b7bb1d3234881f5b10e1373d5e2f53229b611c54b790c5a9bd64cfd250fab6fb1a835b667e13bc5acb7d8d7ab6c95a181a49bb8ea5992adc8d5bcb11a08c5762b225fa886a549f99e876f13515eab598694b9c1f8b4a43a99f4ef57d86f8ce756db32a0ae36c0a9a66a52c48677930677cacbd1986d981fb10f857df1187d81c866db74d461a575a17d3996234bd6e2ebd5be1f2a3683e26cf0fc56b62f3495b32a8a234aeb60888b8d1693234aebc2bb7e7f48a903caab4576fb9e15cee0570e530baf27d19f893a922ca4455e77dc1)
(pk 9 36 0x108a78d2b3ba257ee7e6da668133d7a9fc1ead659bdf25887e1fb6877c704c75f2d6ce5aedc3fcb31f3c1fe33bac4b5ee83cfb85f3264fe443f498a9b88621abe7e14191adf2b84728a52baa1d96bddbe2b87c4ebbccfb7329dcaf910d592dd15e98a7ff7993f4939abd4866d91a6702b3cdc714cfe5c0c4506ba8ae2e83c3e42df4394d0c7e2f7c72bd1a539733c574926872c502df4755ead159f27c37af4acea1447edaa6611bf4b756b1b81a3aa09274ebc3fcb1b45d2a1fbc51d0aa0ef9a49c3f111d4b19f20cb8c77ac9e31629894c28cf9fb47635cf099156e1f6f95d7e5e9350b3d6b55e06b75a2bf6fb1be4a76d7d4745e0f17e2fc8a33b94e567395f5f1e6d74518ede36f1bec3f8952532c9c3f5faca7f56c73dbbea520dfe96c6f10caefb56d333683f498cb76d0784e862c371fb1889dd3f8ae8e87ea930d1297aef11bf356c2ebe2357d1d56b4716c4e948da2e9429d5fc62bc38dac30278e942bbc51d692dfea6207cf9ce63e4bcae0ba718c9de868c473334d685e46a7f0b6c416da6f5957a1d5a77fa8e8576ce0421a39fa726b3)))
(br 115
(pk 8 26 0x670650b295784eb69b37875761ab24e7638571615d34050ef60739c858e01c8d4b962a2d8150cad3f0167c3c1fe59358eadaab06872f36264d53703debc32ddebe1c870a069341e15e7c4340e70c0391887cf39e510b659780396c16c2b0c2370fbf26957528fd6615e6a8137b1d36821394a7d4aaf94a8c2f428e85eee17e885f64b160d0e30df3d0fb110f2c94950375c82579fb2c6f0b59875d73b6d)
(pk 9 28 0xb1d737abe069dc21c1169765a6c5b2042ad70ae5ca42c8d96cafad035f40b94b6cd7a636beb5cce9763034af4356886b107c115f29aa07ab4cd1314ff2df6115df5f3ab4fcd55666a1464d5372c849afacc433a8ce5b2191a3fb70b536facb25a9cdb55635f6ad81a569b956bea659e921c4316d05540adb10c073775c05b755c655af2b5afa4a907e720e89ae8eb7d297d551b9f98ae9726b1b281a4a4ea635992f5fb5861aaafbeeb6cb15729cb6c93b90699b5d8d2b34db18ce63f6b9f55f47535688229594a5c1eafef9be6db27614a7bbc7515f29aa2b93409d7c7eaa6fb321cda374636aaab5f6c630624962c6aafb16eebf058ad0a61598fdae2ebe4af16d04d8cd47ed787764d6952e2b9f6438b5f95aaf4b1da12bf7c872a17f5a1e15cb34663483b15793581c039862a42460f439f))))))))))
(br 126
(br 106
(br 118
(br 141
(pk 6 19 0x37c22a5d52b837239faedada1ceed89be2caac677110d47563b5cce3e3e8f83fbe7e050315b3f3260e082f08648e0b6f2b616835f)
(pk 9 24 0x3bd5c8c2f87228502efc0a6476750d47bc020b546501d8e531ee3e2e726decdfbde9894f5c179dd5f3ed675b3da89badee7b1dc39dd1b3f24c7e41d0eecee422f22e58ec8e4122a6c59b12627d612d6eed9e0c3a85b4c518890ec1bd94c453ab9cc188e9c296b57cdf0243b5c8aa643f6b9e2628601997a599654a74d915ec76443ab9cd7af8ec5d0b4bbe5352285d5c451d94069c15330ac0a6a5e7723594263414999525855142df615b59dc444684b161df184de224523191d4ed8d92989ece756c8ee423871dbb8ec5d22588c85b16c69be977d962f78bc29bf1b3d8182d89899c3229df621542dee501ad9059a3b9740996e360abbc08cf2491b5017b04cfcd16c5bdc491f9c9dc03a581a21288892fe41f09be58c548bcf0fdf11dcd8c13b1f91cfab72ab3439931112cc5b214facbb4ec70c649f76cb70d769e282d716d6e8c21b7552cc14f6821cc87638dd396b3e48e9d351511bb7281d5da2147576cdefa7b22a1d1d76b1d2e9aaca045476e54c67995573f06052311b911bb5503ab))
(br 111
(pk 9 26 0x1d8ec8d0b75a27b14e3cec13d1195ec29a3fcc469b328d8641ffd8f3ca6ab2c622d74daa978e19508e3d1b215563450ba2c0b3f033eaaa3d4c9d2f631911150b930c9376b6b9e2ee35dbdcce174f6205e179e3a91b3f00ea80393162a230b4b2a85a288d4f625ac0bb5c9a05dc0add11e14fb1c7547eb8932f3c4156fba3a8fc85196bafaabd4165d0bf1a6ae0346d4db1177e839f0b5f9e428daa0ec821d5cbd3e20f840daf0211b3e9623d1119ce3abf776df5ae008fe0881d5d5449532adac654e9476834d4968a7d35e4c65ddd8d5c85556403aa0db363897cf3bd33c4c6a3611fb502907fa4c40ad5065be353fb50d2104c06cb22d5124c22c056afd39675c4531b644968b0d85a9fdf77496483462e8c9ddc8c24ea3ad9ed26fe68d985dc2d5f17b620359877ad95428765e6382bb9cc087b8149b975d5f4e58e179663917590272772047b80daf9184f0cc3bacd5b0f387b8fc8ceeafb1a9b2e76735f8a6a15ec598a7af85553b157389bd5c8687757e046a205661eeb9818ec05766de13a80342aa879f62b9a5d8e3fd5cd5c7b9ab80e16034bc17b0dcea43ce3fbf11ba22c6161f689dc5757c332b6353081a127)
(br 153
(br 136
(pk 7 18 0x53e7a6c3dc2df415beab1393e13bb00f960911c9a3632636355b771dd966265cb33d07639316e9ecef85be234d526df0a438bd5cc256e1c2ea870c9d405f27b6ea4ce6a362f0b6fea4d155132b68ad7)
(pk 9 26 0x319bc98aa98c7b9f6f6008fb2f99b627d825031cff4e79abc08255685f33548f127ffab141cc354738563775f474789e5185958bb0191cf825644968b199ce9703363a3ad9b7bb745e7709b7e3d6e26237bed3e1f9b9a7890daa520c2f79fcd1f6c603483d5d644c480a6b7ab8762425d10f225ef37a3025f66347a3d5d62169b7ac9876fa6f3da5d182b0a6c2d6555be8a1f195262c59726aa4d67c8b5b4d8bc771f09addd8b1461e755c69739c66b2cad8f380db160746d5b753579f89e6077b287ba1c5e143598479d7e05f273e4814120951d2064c8dbe6891b7e7d960ab74ba6eb673b03ef732c1eeece70d77e26ebe54914ca875cf5724ddca901da0cdf0330a4e7ca74fa37b0922f6f91bc93e3b93164e6b90f5b16c3f4c6aea93b9a2775ae1c447c1bddc5b114ccc7b100ee7aa64d31018071d5900cd5df1289f9b332588be9f9b6552b72284c1f9a9dc4fbe6352677475ae6fdd08a32368ea05076eb451eb277763851c99aadace69f2465559095eaa730a6ce6d884f525d77ec663bcd4fab5e5b5c5b3ea5c8965dd7eac932a8f99))
(br 174
(br 55
(pk 8 32 0x770a1313f46998baad8955a3a3a9140624c4e0c77f79f2436998bad06a76fb7b888bd3ef9ac8df12549f9d76e327594838f8ab1db8f0651df7ca4ea812aa095db8cc63e0f848252ebe45e3a892474c8239c4c7824b660e6c1f17e1016a7c4e17681285a9fcb15353a7d18fd8d208ba602eeab0fbb2acc7839724c409b69fd0e3f93d5d8cb5a3d18ca2f3aa6c1f87f6b776a4781a9c3f3c364776e47e331dc7c095373527fb49fa642637907eac55be976f049577cee3ab0bb4dee232829ce973d802c6109d58d96dee654d4dfaac667385069b388c6e18398ce5f065503054bb4cadd58149bdf6ce6617475461d5bc792d8258c89db9)
(br 62
(pk 9 32 0x77d5d0e73a77f73db0130c99b68f18c49cd6cd92771e58d856e1706450071320a4a22b0a426674c4060fe09140733180da80babb0645018045e0046f9dcf2dfbd533c62fc180c77b547addf302bab91f5215506c2c69dd6ed8ad613438f81f82776117b74db63a5ddab75330d571209d4c663456f717b74755af580b8d944460c2cd8d8cde591ea25337c4a4a0940bb96c535598f41926f216e4ab50ffacdb47c15b88b087d36de0bc4b0a0e453b9cedd4b9bc6f3db75311313a9d78ca7b23bd5a3a61df1ba255614998f25d0555ac951466dc8de8f39cceb773c5ec1b190f6554c25df5f40b18ba6ebc504bbddcfccf3448c6e172ab308dec07b412c272ab5aa6a610326266bb48a67597cd39371d23cee3e07f09d412095160c45354feb5309fb190fa2f955cfbb)
(br 143
(pk 7 22 0x478d17481c6f2d98263a4cdf310bb04f68ec68bb2625b8058e26be016be45474dfb1235ee0922b07556457e9d1e8ed585d3b919c52e8ed302952985060a46c6ef9331bbb1c199cca8e8a91b7cf2b25b3062ab2c6c20a58a4a66be55f3b9b00cecf9b1aac88dea6ab3b125a2f9d7799ab28e9b142b56f91898e1b572d7cf174eea22f)
(br 69
(pk 8 19 0x82411bf0598b3466cd93fe33590a27c4d51dd4dc4832e2e752ddaf8a9c4ee59ce9955f982e33136ee9f66877d1d368ea320aa9c6d6334c6d48fe319d5f9aeec1fdea76333c8ef36248bbcf07169c4abc19268d2e7be3d6b28fee3dabe2af1ad9b0abfba5e716cf28f49a6ddb4bfa9ea33f18f9e3329b3926fcd84c7ef289c4ea2ae99311d51e46222d87d85ea9b6f0fcc99dcdeb2649c7824b58f7a9b62fc249c7466d91f3cfb19c38c333c688fc2478304aef5561af95f3467eacee614fd69566a76c7cafc0bb)
(pk 8 27 0x233e0a1fb5688ab397b9622ab71da623b1f1dd5a7da20573819c782d8391e813296ade8e8aa0eaba602d5a0718cef2053c8ef0d7d8e4dcb956933a96ac7aa56cde2d93160cd5d3e76ed6d12b53373c858d26703833577cbb9334623c67c8f776637915f49bb53550a4778cc1ca3ad4c1bca7c8ccd5014ce089183306f9c48264ddaad2ea67ef5437be14dbd55b37bbaf9e43ec9155111847aa6b60096246f9dd8b619df2705c3087472733029563b1a9d2e41df1ecb589499dad6ac465349c7cd9cf14e3defd5cecb53f30d4a1c7c53328fb19d849db834950f5463bbb09f36ebca288e74123c94ebe9f6f87f1b0bb564d8db816a9be542b6b37b7b8eae22f)))))
(br 181
(pk 8 28 0x299e68e21e38e7c463e3f128e4eab8d9568f2e9bec76e0ba4ec1bcd11a469df78714d55a0355a3d149de7891846e32eb664907d1e2c47f214829b1d5f42d6f6b0fce2de1e6d591a2433da5ac8d368746df216e43cd37b6673a0bb7831cb88fcf10ba65dcd89b171378c614f351e83bb8e3b339ddb1cb67bef53c4844e3f76bc8793a996147298908fd4d6b235956c64bc126ffd5937bec066fc14da746c7199388c6a05236ed11c66f4d8153bc1f9fd6ee2389ce383078ddb04a98bde26d6236f785cb08829f2e6ac827e1deb624355580c4e4635a9df78c5b04af78ba9b0f9b6f5789f21f2374fb30e3b3206c9b1edbbc5cc717712847104857398c12e4701138fde49b3de266a175f)
(br 188
(br 69
(pk 8 30 0x551da064cceb5bec4e8746a9aad1e4b150ec499d02ed92e7cfa3e3205aef18a2f5359d68f9b3a9e55f0c80d5712a8b024eafa588a8596c16d361681cb077b1b744e66912b54e6a3ed557ced262dbdec0455ad30c1c122b77576c45a4c1cc1946b4ad30880e59cf7946996adf0d301175677eedf03e471ff5cf7db1aaabe55274d4c18b5319eacaa75025122b775713de2a0954c5b0538cec2cc9cb7efa49966af754d53eeb630b2288f3a1de234a693e79c55fdf9f6ab32c9cdfda9c53aafee83e467757dbf07c27af9e4545d233bd9cd8c2dba71870a23411ac7e8ba83a742904b751262e853bfee57c899c83e3533b62451dd5ad3625efd0e6e99028b26e257b)
(pk 9 31 0x7e684ab61d4bb3eb776232272772ab1ebe1d63c434c2e8b05bca4c0ef659cead2c4c96b361635f07eb4473e1672d06a60a509855f03119749f7911b0c98ec5d55b192c70d1e0c8fc683ec31b27c1fafb09e4872e90e891ec2ee143a992c22e8757757dd875933c90e3e3b738c8e66c2dcef3eb7e7395b12226f638eacb768e66cc1a98ba6555c43209ed6b53df1b2acca1dcf3bab47ce424c738e0ca96b4cc711f0a8f73cbbc0d73eac2ee8849c8efda5509d563e43be6fecc3b2ea3029c55ab103ec04ca76b61741f99e3bc3e6a1dcf683ad9dde67bd8c75b53ed8dfcce43509211ba7577bf1572e361beb676c779e6dfbf9ad7249b162b6143e1ee6fd595a3563bd97d6050faeaad556ae87192eacb54a6ed424e1bd954ab5b759099756c63212b5c71c3308908346da22a870d54d56c66f638547c1f3baac68c85ad7263574391963262eb3137ad62a46ead360fbb86ac76fa9859c96c9305556f919c5ce0926fde235cb7c5b11c5465da6f9cd526dbcc62c464e39df37945))
(br 98
(pk 0 0 0x0)
(br 195
(br 90
(pk 8 25 0x65261e71a8d3a275339c751e7188df9b6602b4b558bab2ed2109151bcf2d5dda2a73ad6c63a96bab20ad61664263562701a1d96d9918fd8d4c149317f485dc2a7913acad4245d79a0502c9cd8f336c2c5b05634da6ab2d10976091750e67193b139cbb486a855a3ce7d3c132b7c91d4a292addd6dfa0ab6dd4c4ab877d9261433858e5dff4cc465e69268fc69f7642c5a356c25121aa231d66cec53dd0b2c9d49c5a8b7d639e6ad56d644e6f5ac0aabaa769bcb1f)
(pk 8 40 0x31d6d84df5f551407572c6b6799fcf25356cd559ee98a3aa76fd1b531bcbddf2d996c6fcad8925bad31672beec424426e5bdd362be988b08b9c644c63c63130423b073e3cda88f4c464e7614d95bd1307564c42afad51b175058df3a3a79478accc0b6f9a62149e2c6dee13023d6d31b54d898c9908cf4ce757d18a68c88cc6022d564c847c2625ee2a248d4c6faf85b7ba6d554596391de0b7bad4ec6446cf904b60988e3e07e09d8b672751cb7bad6ad584f9d5db1a9b553cabe16062b44aa9cb7b98085b2c9c8db3117535634cc52784b777237d6d1298ada998d596a5b391e691bc88d3b8918d1f4391d38f9e7d27fe209aa550ffc84ef9c722577826090927f4dda616d99e40daf85))
(pk 8 21 0x2d76af533962052c518d63b16322a1cedec60a1f88eaee20b7d5803770573f1a54ce83dd8c751911a8f44386b2a9b53c5ea674e8cb1a58d52a90aacddfadd6385ad6c2d1b5932d7197f1a83479cd24c15b17704eeeec13b8667a580eb8dc3ab3d94564ed1e71e78cef6c4435cf41d8ce277233bc68f8c38f81493c65ad50de8cc865c446c6b6677721f93bc9da54ef9dc70d62d98c953543bbb0f7389c87e2f9c0cb5b9a73d18cd7998670f83)))))))))
(br 100
(br 159
(br 120
(pk 8 26 0x4b85d8f7f8b2f55338577ce22f6675648356f7422643d5cefecc0e7bef57f8ad92ac57185d09655538c5b5b893188a5d0affa5dbbf42bbb6c41ae6c24338b5c8e5c5074b8e7fcf5a93db74dd3223cba2c2eb9ced7a1e157fb62f2559f2ba6a8f1f9edae9b0b53adce4262e8bc8a09427127ffca9793fccace1185e28d83c7626be16ccd61569142ede92cf2afb1a71770b62b857ff079d768ac2b8253345e4562e8cd1917766004fc2de49d7be6afaeafa33d58cec2d2303c5d2317b9357133fccaae5604c1ed8aa57ac69ec2d560fc5ff867163f358ceca32d7c6708cd469b04e3551593)
(br 180
(pk 9 32 0x1538d6baa9e2dee671ad3e2bb313b094987bc911668168b515992192cb67852d71115ccbb53b33fce23f7d1b7ee7622fcd734319e4e9421fee4fe1eb27cd06f3ad95b09334e253b9c621d317b99600add2528aa2b211ad5ad76339f9e808773ec69675b1bb9d6a753af93e0f7f89272459987d7a8cf56fde77c2eb6b99c863c9319b53b4b8aeb98a9c58c255f2f3fc7547888c83cfddeaafa98e022ca5976b95f673b0ce33b85535617f8ea57092e85175bfc55c85b664b4ba7c9fdf3babef227f433eef7339e54edf8eaeb11569875c735b38ad425ef30bb196cd2ea6c6998ab7c93af90d9236d764bacfb855f49d59ae219ee05355babe3d55b72faa028d962670985ef888e39665d5a4c66565ad8d19295524b3350cb7c619958875f057128f5ab2dd72664b8a3)
(br 96
(pk 7 22 0x38af7ac8c5753df27df396d5b4d49a84e56d8ab4bd452f5dc958791b2acadb16484c26beb204fe83c5b0d6572f7fdae9f11a771e464ccf3aac988a5e91ccc5b57f08eb15d921e5446af9388db33b4d42d1b11b0dde84c541e53d7d2c6fd58eac6327616635188dc92f65f4ab2af9c4e125d24c555b79)
(br 204
(br 95
(pk 7 25 0x3b49bad3f9ae24399ec1e2ba7dfe162a3365b84df77cdfd99520f4f99c256f2e35866c9a41e32f520cddf7da9565df33af8fcd9fc694ca217c994f665bd7c6b6315d0c6690d9277094fee446bc8cef14ee4eedd572b15bdd63322983ef5fe130971)
(pk 9 29 0x15b2aebe2dbadf4f6958cf3e794985eff2b857b57bc157f95d2eafaa88e797227caaad5f2133878f22c6715c85d8ecff2bad51e15dc8c8f30b4bdccd548c85a3ce33e55d92f44c544b2f4ae863346cc59db199ba1aa33931b372ff41d651e9f5a9ec77279267c945b509af51e4251519a56f9ce40f33945929a9ca3d0ce221d92598c2df4e54ccd2a5ae7c7b3feb64d45bbe27ea0d2b59392c412a4c58878ad588e2acec46d6dea23ad6a0cb630cc37524f9c90e6a4b1947b269f74f7bc821fcf4eada669583c0d10c4c43bbcc9932f5c4a755a59e6be288275fab4a2f75556c12966738ea95acaaccec6afbe97b6a15dc8c8ff7da6b272974303d2b25b66b52a21bd63cafbb3c974057d0d1db4533e316e4c0d479ed4674a3ceaa714bbe72599aa71abc997ac8867cf252ef8c74a75cf950ab91d97448cefaafad554e5077bd9232765bb74576599c2d3da3cbdca232863e9d88fbb3e7d359c415d355bacbb6eb76df3dad448862cb7091039f9ee8c33e69b5ee54a6666ffab67704e361efdeb70933e348f2f0b133893f30b2b9bddba8d3ed58f6cb0915dae7bde66b552662dbed7e4c9333bce1))
(br 60
(br 228
(pk 7 23 0xaff65bdf7b5309a35cc49258a9fe5d4cc1e479795bc6d70913ff3a668155a3db3591744917bb35dc42bb93b95413128db7c8c96b35f20e0050a04fa573b8a8570f259bdded1b5584b242fd74ced43b4cdf6245996ca2fa16a6b503476860b5376ffc5afdc6c2f6c45756c263da363335ffef05bc2a67e60685cd46683eae4c167757de4df388bc8d572b)
(pk 9 33 0x14cba193fd0d6a8c2c4938a0584df72239582a865e7716a553edf479c5543ca56fd593e4af7e661ca9a1d7c9f1264aa47600baca261475199af5b35d0f09d78d30d7c2f4615e66a663ab264fc0a7dd613334a28db5d8f24e449236035c324fac3c83a35326c5bf9c12fb7ce935322f3981e0ef03caf33180b7d851cc6a58d7c9b22867264b2a24c3d4b540f959ce695a36f9dd6455a92d034e635ae799851d4ddc1215eb611fb75b1ab26724d4507549271b2303496589796a99beebe152e94ca7fe2d5deb8599217964095c8f2e9aec0ee50fc04025fb08bf726b9b633661b435a485246136b88980be72374e9593e6fbe64fb0c772b005f79246d333ee4cb62e9a4b5d405732cc5d2c5365e64a58932dd7c7215cb5b1aa2d776dec2bf39b0388e0e6b9affeb36596b0f03ddabe8604dd40fd732ddc8c93af9d7350255d7e732c89965b25b7ed47b87757c5f262ad72bf8c2dea72462eb7d2b4fbc933152be573b8861e780e35b103476b50957db16834cc9f2baa8bf095b75899ae3a8e72b9c85b19d84b47593c974a6933ca7d2b24ebed88fcc3da0d335ccc654eef9a4b9f64c5564f209df10cae159f25d572bbaa1))
(pk 9 26 0x218affe7137e3d5615c9d5f2bfaae23d0d19be8f67191331395cd8aa42d35cb9f15f2f54da80f9f393dad51e249dc8c5ea9123089ca222d72f0af1b6c54cd766a7db33cd5326df5b944459a95ab4ee7cd1954ae6d0699a80ad526af9193357f2ff3499be7130862bad55a5ed99bf5b5584f26129f192c3cb2a0af6b10fbc1e739b37683b74219d6cc3aefa611c89af8e7d461abead95f95bb9be15c3e7cdeec9a92d9263242f25e8f30b6cd57d7adffd802919b0cc8dff30a4c0f6a3b8faa3be4215cbc1e64e076591b76eb0bebe12792e93e0b093b393b95cf27fa135e8ccf35a8ba46ebefcd098caa709ae30d81cee0f3cc271b6fabe99ae64e658bd1b49116b4cb03f8d481fc50fe70f3e0741ed6c66bd4cc998982665fce84ff54b62cb5a9ee4665ce5615212673ebd4aeb42f92d011ff26436fb5c851e6cd276a49e12d624fbb99b10ae275f3c92b327f3a92673e16d6a45bd16a65eb8520a0fadf36488e5e648bd6e1327cc47be2b))))))
(br 155
(br 153
(pk 8 28 0x26436dd15f097b0e4b4f2f69c5d6cd732dd18578e88c8b4cbdaa279241e4f83ccd556484d5b1628d86acc22d15b9f6e902c049cb74fc7829079189295569f614388eaa4b7f89c1e16a3c248aadccc594313a3cbc4311099a8b22ba7827fec90b55535959dc4f5ed7c286ac9345e7d67bb6476058ac79c45404c6469ce6f529dc58a3121257a464d09b24ee2f1a94a1337a6cfb2bc6c54180d2f99a3613336e61e76499a1a93996130e234d7ad56dab9c303edc24d5ccf2f2949aa6bd618a51246fbaf8dea51385b255f7d9862491bb8b712a5236b9949a22bba1c8752d68578d8f74f93)
(br 135
(pk 7 25 0x8132d624b46c57631d67d070ba3ae7d0d98ddd21bd16242819fd1e42ad41d558d353cd0292cf90da562badcfc41e7c9f47eeb393e0fe7f7585548a2ba56b7323eaf55b32cfdae95a3b98fa577f84cb14d5555b328fc67665ebfc651eb9b747ec1f6c9ab0a3ddc2f656fb43a9e9554b1175ab8ca3d8d1fb0764421e214f97a3f469583d863a15df9a838fd84ee475f)
(br 177
(pk 8 30 0x1954b74c31027e456420562e83cb2ff7894a2d0ca590719468607aa9f79cc224337310caea625d396b8ebb5b313bed55158aeaab9bfc9a27d499a7ed981f02d24320d451cca234ce254c4b92902463f75bcc469fc645a09273d409a9c281fb3e098c986055212491f4fac20f8143338ae5e5505a645b537fa9c575aca546d717caceb0b4645d873ed02ee52952303f6d5ae73004494699c49f67c09c9178267c3c33ad70825f34cdeb3fa1c677727c9c9fc2db3a30b1abe5fda56409145b4fa185f4c9fd02ed85ecc64a676dce21b468c90ffe4c76e3633c4709a7dbac93cd529e64bb857fa7ff0d13d3e939994ec94608ecfeb13cee4b7d27f24caebb532d6afa35267831196e2c8eb38caaae64b1241ee4c937c94ff232f057cbfbbd)
(br 174
(pk 9 31 0x187d4f99db2a527856b56d283edd834ac9fd67fc5e52a324e3a49a7f7712bc38d295129df196e4e75c39506ff5cdd643c99dc5ec688ad6b5bd22337882becfa55cd1db7232dccd22892b9a36602b286fdc2bb6d8c4e1a96f0ec9319fd396aeb9f24196f269f8fdd27c27db8fc354f88a6d8c8e949f27658bb4c5e90c1e771e717b1b6ec622ed29a3175ea2760c8f739d73e95b3843b74fe2776c2f5aabec1af45b22958b47776c2832363392be1283def3753f8fd8dbf4fd01759bad5c2d301636533d6c64c79fbd418f3a6aa62e8459c907fea7126448ddacf95bc69fe2d680c99e27e499bb355cc5ded8dd8f1798dffc197a4246a616d7c81612f63cf358d21b223166b62533c1e79a614267139c85a811189b2642c19cc767f05a8149cadbd54c2003842d3c5921aa3aad9f30bcfabb79955276eef04a610936b5df5f9310cfe53fbc93aad98e73afe79f2c9ce73e49eea3ab7175ef670af8c3673ee7555ba049f8f475da2f2156c3cc2e4b739c93672c45e8c932c473962f37ce39ebef799ddc6757e989)
(pk 8 25 0x3b6798598775d68663326f7683c0f2bb668e81e244f13c294ff7f589f779c32f315c73a6aa866fbc59bdf199667d49d6245abeb18584fef021bdd3ccc9483ab4ce2baa83ccdad9339aa9cf907374c93c7de7539bd1d092f13ebe1964d678c3ba166707a7ae68665bccdb63235684a3a6f60edc1339f67a36249cfce6139ed55b10bcd4ddb17ac9163ceb47bb821dbb3c8aad3cc435b64cacc24688d2b90dfe61842d5733ab6cb2687bf6d0e495dceda2aca78ad89a4abab2c9a870f75ad011e6b5eb03dd3e5622d6ae62b7db27b34519ad53d8d5b65be9e6b9ab6be22d50cfc2431e6cd56c8ae736835cd525e52d304d5266a393)))))
(br 161
(br 141
(pk 6 17 0x19257c56dfec2ade67cb14eed2b99f1cbdc609c7bacc772395e9d42b5495913fcb7c2af892aaa975a3d4cfcafb087ee7067ee9abaccea73e1527)
(br 153
(pk 7 19 0xbdfddeafb3fe3c4eee3b8effebbed66399078b1b73fc4e863783c891e5d0cd07b790d357d4989e7c6fc2052df3e8d2e962c94fe6d99299fabeff89c20c1e53c64fdf127f5bf16cf69aa7dbe5bbea59bf0ec2958895c958884ea9e4a75f)
(pk 9 29 0x47990920f2dfb44592fa2bb7d8ef55a4264d50a9786666793df8331fd876d3cce110c9cee1258444b742210f438572a770cbc9850c6697ff884353fca8bc2d6f94d0d926740b1aacac2242c711ddac95a934f22f0bc5b4799c8d6cdfe23f4b7eb08a196e9e119289dc82b8aa1ffd2b0b7f51e2f5b99c6fa6c62733555d72607a56326052b439dcff5532dba95909ec2e8d7ffef08e752afd008848620c43788013de6485da004664cdd2356e9ac77e7855f09e2f75b96e95a7ab4269a81e640258baf0b069757c55c8b70033e93c28ef11aaaf7beadfb613dcb3a9984ff5b84c8a4b17bb51d3cb060154753153bb7d271e214fa4f198c3c5cb1a98bd73297fcc34347857062b8c29992d3d92eb9f3b8e604c18c878e6a93e42df3b93e42b7c299daab4324317cd44f537f8c8ae588deeeb4f9f4cd5a7760d55bf668e54adf89f972b0c355c2ff93f51851a31b81ccd1e79f4f09a6a8f2588a4b79327fe0c856e21722f7c913e9e425ee675bb27ac9fa8e958728a32958ae22b6f775bccad33c6b2f0643f19d6934ac52569e6447faf727f0d50cb09caaa7ed4aa95ef82ba149b2c975f6f3f)))
(br 163
(br 101
(pk 8 28 0x15b2f446a5f39bc25ae58d593724686e34b0dec792d70d58e5ee2d4d89cbd7ffd3fcfdb318cfc3fa943075fa432cc4e6f6ba6d3322a88bdf56f75acd4613f2cce26f091397ac881274fefb0eb5687095338b91147393831c37919e7994e6a6f95826b4a3a83d8d72227e7f89175961749ce71cb89bd56845f79dca66d7097ce95d7c25aa5cb388dc0ad55b50110d8b4b1096cc73526b90e28e2a1b3e1be7ce5fefa437b2a4867299a59e4a8540b5077ce86c96a746ca2fb564357cce738a27e136e12cadff9ce71595b88be90dbdd6a40b36f4ce5590d84b16cdc89c249f84e54add01092888b832f666f9ccc656307931b2b75f13)
(pk 9 33 0x1f52b4d552d9bfc243ffa131d5fb945ef39daea51909c276f1c987f651427f9dbdcfa219f962ff154acbc5ae1ed3ec4426cd03d2b421638c65ef4db2cb5fa095fe272cde4219597455e37cf833180d64c8486fffa1311438bb8533336f4ff15710fdf59d4e0aeb96a1950d0e83e163953aeab2a43c25b3c93388552e29a8113ae4b5ef42f7d7131c6dc64c9378eb830fdd15b363084bd52d06f33f6c4de27110952bb454f150143b0663ff875bd05e7ec189c24e2353f75ea80eb9f45f4c09422a810fc4ed743633c56b0f11486d7438ab289de798feaeb637895c0986a5feb5a6a1342a6651af1b430cef42437ce1e0c97d010cd09a7f2a8de0c958619fa18caadbdce2a62b4a4afb545c87f992cb96933357a6743e1194d58e7c3912066a55a914497d1ca1966cb4d49fbd13a59332b63c5c9fbebece72cc932cc497b846f7abf9c4f5f))
(pk 9 33 0x95fd6c56e650783bffdc34db5baacc3569e6be719b3e7dbbd7ab31669f2b909f499de9cedd1d698575bf69f4a81ebd153cb917a5b3fe7d3507a595b6592d3ebd7b166863ffe9788664ab0960cdb32a4d8efa6023ce7b17a9b2d9c931d5be7964908bdf4a624876a393f63139c4712f446e73242df5b8e7e887fc2af212dcf3e3fd2cadb97d7aadddab24d3ca7c71f9c856ac6451a8b6f7a5615cbd56c25debd65c9711958572f256842bfd97ac3727bde4de273b5fee2b54fb19d43ac985724c9f2ea9dea794ac5e15c5d4fb7bbd56a2f339dcf295879ce64ffbd09bff6e7fef90e58ee15e7c2356ede462c95bb7df1ebbe338e0f3b99644cdabbd27d344645638c8af2612bab17ffa4fe895af7fdce499385755e33cacc4bb3ca2424b5ab2d8d26a4d1ea63253ff439b0eef563b752eb35e9b6c97ce4b39211799d6ec63f1f58d3645ce435a89c9eeb12d96e35f0237a2ac191aa4f7915833ab25d6e42d2cd26166cd559edf3b2d92eb768a90b063a8b6de272dde4ff9f1abcd934b3435a93c132cf18b339af89b59b2d8315c4e7976a7c86c2095ffcdacd57beaf8ea2a6764bad6a4f16fb6123fd7)))))
(br 98
(br 115
(br 136
(pk 8 23 0x39eb526903814cbdecf11531ad558ed63cef52ccf6016a79e9b197c8c368d55511e710dacce7e3d6c1669a4ec30f940e4e7b1ac652b39a01e1c5b95b63110bcf1d5ea871664eab330ab5b5988ad5d6a91a846ad79e9b7c99a8c5ac9d7521b22ab610393c390f330d4a9227ca355cb0670ad6451110d11d334ac12c6faf55487b80e54a34c443bb7d3d918a8288b9c163cccd535f0289cf6b567ba6670df2463869b26d5b513dbac79e920561aaad79e2a79e7508ad63539c95d7fec61b9e679313c4a9a0254a1b2a51e8304da943309f2ece7c921b7bd8c775b2a59a227b30a62614082bdec664278710cb5fb548aafb419528d2b3f)
(br 118
(pk 6 18 0xdef93b8b7dff57c1796c1898b249ec1abeecce2a634fcff8713cc8442df4ea43bfdce15d6b0a15d844535d7187579b55)
(br 94
(pk 8 28 0x1667616625af28e09f90d4d74c4c21e2ccae160698635cb354ca3a7a6829f983d8d3b892fa9aa7980889315518d2d7e4449a4361cce69a3fce46784f1758c3cb56cade62b9b3dc039f894756c54574dff04d764c4b3059471fa30a9843d021cc98812be82ff8c85e0c6515fec6be0e6607ef9d776777d15c2cca204cd61a78cdeb4cc549fdcc01c89a2b31660d3068c35012aaa3a2bf9a59835faf78edcec705233e4ea14489866f7d0d54d8e9a9349eb27cd2b81458efaf9e4e0ae753f35312cd549985bd)
(br 52
(br 202
(pk 8 20 0x22debadabde2ccec496b5b2eb0e379e702d436158fab9539ee1a8f3379f479bb051112f527852a21db7eb82ba80b1f570a445f486daed14c47c90daa4b54f4d5bd0e7e1db7e0c0a1cc3e61475bbd1866b571211aec48ceaeb586a228dc08619f853578f357f91afcf0b4d55465038ed3cbbd19f6f40fc1aa7098e7c911682563b75f4456457055de245d586a76385a6ab3186ce60ea0c0a61994dec77d2a60735735ab6c19f977a30a83ea43535cb30ae1481cca70c2df49eefb5d49ead86bcf27)
(pk 9 27 0xa78b9aceed9866b8a565d8573f7bc48a8a24287fb530cac0718fb2bbd86b164d5affe19c2dcd0a58c54b33cc577d61a35c2bb502fa359e270d734d4de16cb1db0c9c6027999daaeba858734fdf2d79abe8aa795fc7059909c677366c6bd6def219662a7b30d7d0b53d50ae39a7eb986aff33918a8529880a3f3e2e69f36d4faaf824cbd75cc750d4867d3f078cf0eecd7f78862cd71677519eab28adbb5495c469ae5753b19ff8873f3e27cdaaef7aa3b2cf35d409566c75a8d6ff7d4f21cc9f25473eb67ccf6c661ae6bd190b5a933fb23035310acda682bacc64edbb0485478a8580bff3613613db51d7267658c56dd994146e85635963aea570b0ad527054301adf3d652539c9d4e9a8f3a1d1e7c4356709fdd8ec48ebae1abfc5753035f4642c3b15eb69b548521646b3154d077f9a739343547b1f9e7e68a82d48eaafbe859ece7cd81a66e0c3b13b012107b2cbddef1bea8c9ec2cfc60237bea0ef782aab4475639ed5f35d9d8eb6148a8fd312a4d721a04f883c57d5cc22c9accc6aeec496429f2552331fda91))
(br 64
(br 140
(pk 7 20 0x3b919b275c8eacc470254f7a8ef1a9d8e09497758d0198867e2c12ce095521fa27950fcae7d15ccef013ef0d5b85134b7d79b13c3fd739ddb5bacb1c576333bde9beb02aa88684fbcf24195a9)
(pk 9 29 0x1fe39e9a3f15d35035dabf89920093ced3f3013247fd67b05fbc4f7982e991477f7572677ade4cf2c777399c7e16b74ee434835915dda9d77a6ac6af4f9892d13d8aeb8fcd251d926334c6808ee2dbd7ab305967367d2784fc8298c7f95cc9dd0ae255f357670aa6764d02accfa599da345102f58258f0a8b33bd5d3c115a638e22813f9baba669b33e59cf3b4d857b57591ae7192b3f932cecbf8e2b15c98a6cea167ff7bf6056ae22b3c5a2d74a3beb063f3b2cd73a91314cc9e59a6d750532091e2b321b5ea8d7673efac9a5ee5bb758d093c5f6c90570a75b56396bef1d89acef7c782c4d2bff82ea47999c670af6aa96345bd87e409dd8e5eef78aef912de05bd3fc989abdabe427e82b83cf13f262b27667320251a6d8cf677d3bbb0a46b3cdef639f9b8d54af41af1cca78ed9f82bde7b7d9f4ea15ffd3f99cf2b227bffe552bd197391f3631a2c0f0595ddb41c299d643ffa05129b39cddd71f88f11da1bfc4f328daf744fa501813c53676d705093799eae1))
(pk 8 22 0x13f1894c4757a955bd87f354c4c5f9ac36a0f2ae48b3276e84e2c5982d3e9c678f08ff89e64c2262b243672f7eb24330ea7762808270a9c4e42090f765eea613d52e68647fbcf60904bb0b4c4d709dd88e3abde4326216447b327e2304e33b0b0a13178aa82b1c9064e9abf354efa57fc658e7d46c2fb7ca6a9470ea2c81c9ecb5ba1cc27ed708acc3f2739cc6950d094d4f639f9e7dff6833e69fe8d3ef15886ebe6ae21b136a1399e9c6bad50de15e8521d737cad4155f7657))))))
(br 111
(pk 9 29 0xb2a0adf3c536970097fc2859529ed74d98f2b33ad42da6051cfd26b7c2dff1e23598e7a34d85991344ed4d35e962b5193c52baa0cd4bff082ee142d10353621bbdc873125d616b74431e973e8b3bbfc380852c4b3193c5e46f89277338cad74e6a29c7a5ac8a2b5892aabbd0707fe36a544d5e5601c670886abedd2749dff19462a6745a1039346444296ba6a3f6af52069877308b52ff427711a5bb2a42ebacf31ac65c8320a98a5ce77b2772c0b4c9a02a62facb75a0e3a8c3b5da8f356cf355f39cdb41c81d4d6a32440b35029453a5893535199b3570a1a5d16054d75cb2b3081ec8cbb162338444a2d3c8cae4d41df5f9e16249e235d8fcf6343c6fe3d537d62635533518f8e05d62b617e9502d92a7e71abad614e5f3bad537793526adfa9632b7f42c7ec0baffc9d39ff42d7613b5254bb338ae7e6a7cf1f81a169b3b83cea2a6752e16770b53562b07aa986b32ef151f50d4b5cee0fdf4440d758baff4216c096259a6af22d7fe8c2a3527)
(br 153
(pk 2 2 0x3452bff)
(br 95
(pk 5 15 0x15205973cabf52ff148368ab4bbe563ccd9a2ed08ca1d4e4b)
(br 151
(pk 6 26 0x39341898a8087898c09d5eaeb53728f0d665a28b1312b95a44cb8339d3a55713d52b549e428adb86f612c03a5783125ef53630b47bd4f89348aa73ccd9dd6a4f3fef4ed1d61)
(br 105
(pk 9 31 0x9aaaa04479e0a4d4e555cf207329dc2df54e1cd86d0254ad553b1c445769b617d1f8998aeaee555bf6e73f241bc07637cee2fadf40b0a5c5a30a2be69c4373527cac3badeb01e03aef8f2b41a3e51ffe0f40a6abbced33d0653d7c72768f27beb091448ff1522cae740bff4b82c9c2a6a73bc7e6bb8bf340b77a984b7d5fc19bc0bff37854e68499adf6831172988a7ff0b6fb0d55abe81e1ce3df67f84bb27915734ed48052eaa8594e33444ba8fff0acd8ffa92703472279a903f55f3b14e2dfe28ebefbc15ffb5b44177796b9985d7f892a5f2135a56e1c19fe0a122ecbbec2bce915862a827e4ffa9177d5c97bcbbc3c129ee412e704f6845b6972abfc5826be19b032b3fd5f9b02555ae83aef22b96357c2952aa95fd23d02f9079c4a87e0b0b35790ebc6eb8a6774f1e970b3886f8ae61d49f9ff83c01e56c614a62ba292b56d1f779feeefa4fbd)
(br 155
(pk 1 0 0x75)
(br 119
(pk 4 8 0x71df4d93141d5af95df2b)
(br 93
(pk 1 0 0xb)
(br 116
(pk 6 18 0xa7350ab2c6009f111c753ac5ab57795c6befa6276a7935aa8f05a568f5561034b38376a6a7e6c6be5368a77)
(br 121
(pk 6 20 0xa9aa2eb5cf66d994171e32e33b8ee4e9a82d521e7d73963833884e7137b751efaf939227582becca4d389be6c7d6376f06810b27915d69a85d0a8f2c5f69895)
(br 91
(pk 6 21 0x2ad49bcea9b4b89d3375b911153be14caad29bd9522b9c9b78c328afbe73bfd5bf4175c9bdef329ce22131e3e42befdba749eff4d656fb23d62c2d1)
(pk 9 27 0xa90aa0aa2409d4ee5d6f962970ea4b436e4e72a71a6a998dd0a6075d4de3fbf8858166a6ba68142dfefa7726b2938d06053ab936d2e7ffd0b37dbc070caad85325e6999ffae3a9f349a6489d5b25bfc1f54dee202994ee4e16669ec96fa6f7f9102b5c4b2239aa455acb5aacd4ca6f7fcd854d016aed7451d4cb1726bdb8c3fa22989f6059c45af7ca7ab852bffb09354c40581029636f83057fddc81aa7d8b4ff15d36d763ed1f94e01d029b6b8de2c98e0c99b3bc81c6a9c812e888fc223a9c58e1d7ea9b9e6f262577d950aac4ee734df9ab927cac4d44e588e556b66f01d4cca3284e45f2cb769347354cf3d955bc75a93e4e4f64c52c271d40b2e71ff3b957e89028c3169b4b9947ec61d7e9ce39127bd52123f00ec96bbef6c5ad5b4fe73b5cbae20b6f05939aeb1eb0633a994e19c6b6bbd026dbe9ec669173cee4d741902c32c4b58b0e7aade0784978a56988b11125ccf06fbad08934f6cb39c98a6d4eaa3f769633a0b14d80934038868d6c92ea660ea152eed53b59ebd67aeb80ae4de77ad94cf92e9fee66cb1118f)))))))))))))
(br 96
(br 113
(br 174
(pk 4 11 0x4ea3fe74adc44e7b592cd1426eb16c9ef9)
(br 118
(pk 7 18 0x35e5ab5f6c682167123666f40cd8e821655acc14aa82e2df4b2dde63b56e629315786c71326393232abeacaef1aca37a53acc32ecadc10b450df4bad8984c759f56d66328dbb5471d8a46b2f73cc52c983dda67151d4ec5b1dbe714f19f77a9d149601c851db124c9a1e25e0c3bce75417398454b9984c4dbd41e6d924d82a0efa55bb60d7a5b)
(br 235
(pk 8 26 0x5e9de3d9679a2b877b731a5d630a46eaab55f0568d58419dd6b2ad9d5f63268fc1e32dd474de2bc98ab65766c6c85197267963f0d41e169bdba3a9d93893abc70c8ae9b2353557103abb636533c6b29cda08fb57ef0cb75a34456e1ab1be9b679a32ecae6f9f8ee3dbac7388665e7403324edfe5f3a5c9649d5635326cc84c8a0ab307756ca776eabead592f737a5d4cb36396cb73e9bceedd3f209d4e279ab45b635beafb1cb34f)
(pk 9 25 0x152b56622992972aaadf0a3a82d3c4f765549991b1cc5cd299b14f5555b574b9cf321016fcf8cbd65baab8a8082a9fa95b89cf6eb8d8ad1cd844353e228d8fce3331f1152d99893e9399a6c0731a0bb52ef7adc8a9b2dd3c4e5bfc8b676ad4b046dd5ac9289e6e7a9cf1501326360334b00e13d496fbeeb9d09e7ec683a5d8e20f3fd6d99ef76ddefb1676e2d93b548bf39da3a8ec5a9c73d164c3f55e341fbb839c58f1e241a9bb2a42b1cdeaf86f1656f182d9dbac793029d85b280b8ca9c449b7b66dd059d4b36305389907eee0e1384e67a666f59a4ce354599c65c19196aa4caab5074b82d3cb33b9cd3b7ce8a19c2dd8ca14e23ac7bb4eaca0927f2ed24cea9715b0673e619d59f244a6ab2a2cd57362cf1a2288b8b7cc6abc71675f02b5bab3264c7e71aa151c6a5652614ab052d8b30b5532b24e2d8a5d4edf75a6caa5414967b7ce9f270591b7610d0a6538b1e3d0384663b0ed3d5f1cf76c79f4bd6996458d1ac3ded12cead159354aa518d90553f3893598ea76c6eb0b32acabf3619194ab88b61fab6712b6ee3c659ad5a82eb6493426ada373b75))))
(br 119
(pk 6 24 0x3b13aefac22daadbfda9b02516aa9984df392d35393882a5c16fa72aa4b388712b8580716d35df959e259926f20f)
(br 109
(br 101
(pk 7 27 0xfaf9cce22b5b1cb340f96710b1d5d61fe308cc7acd85dd4672d9bc2cfd5fe16aa47e82162ba5d8e9b5c222b9fe15ea46e73e85f688d85c1855db354ac3cfe733af496656b9562daa17515ffd552b4b4ebf9b5ce2c1d6c9715dfe4e1db04d6734b356c5b4f)
(br 79
(pk 6 17 0xe6dfaa496bd759f29e5927fcefb7695d4e19c1849c4c32b554efcccc9eab7d95d554ec68a2b1cf768b6fbf9d5cc383308b0af7a4ed289f2b13bb)
(br 95
(pk 8 23 0x27ccc3a8fd2e68acdae5adce33b458e98cede2b87e645aeadece21ef25bddf62bb1851ec5710de7bfccb63819aead5d73114db24d713ed6739666f2da070ccafe712f6b1daa45b4f29acc12571a38dff11ae713c6b2cd866ff32057fb886656635bd2cd177f3a3d56149affe359c5052632598893375cdb1868bb4cd37f39ed3473939ae6ba7819baccf39b23373d5bfe6499dad173bdff2150dc712c19841bac39966d73c49efe6a5bd)
(pk 9 30 0x1f20a3df8d27799b58b7d8ead7139049efb4d85baffdda571f2574de0c35dd4329b1d58d41ab0955073ea42df9c2167cd2a6cf95299081c2334f13e047893ccab3d66c6eaec650a868eccdacaf5b136c1956a25584aabcc9f331ad7301c6113fcbd54efb5d4eb999756baad54ee9451f9cf60b63bfd8d097da5d56a69f5a2eb8403ad6f9d5aad8f9c227ff909767cff841aeaaa167b6af525afafe9337cad6fb00eadb1a16ba93cb5a9c63709d6e76cd4dfeab476675af9ca97cab6066f9d039c55744c6b0610616aeac75cdda60ceaa729eb42cb35596cfa27096f73e4caec131ea6aa716f2d6c6bb52c613a9fff47c56b0a3b32aa6f1deb95b598ff0a763259aab9ce37a16b139353356c4331d567309d37ae40ef535e08171a6f2b8ceffbf95d4d5c4e01d754ce363b2d89bd6ab26259521336369567360dab90710640fef4fe58927ae6f2b87e93556bc94d5c1996b1239f442df91cfd78c2070fe66c6faa6932cdf69e4d6ae3b2da9dcf60ccb16a7496717cf2b))))
(br 153
(pk 3 3 0x5da9a677ff)
(br 103
(pk 8 32 0xfc1663ab0f6ba3c2b891e23e724f173da0cae99badf658a054e140bf47cb9ed5c64ae99a74925ac2ea9f60383989a56df3fcba3668ae4932d998a66153f2bbcf140854cc0a26325726bf9859f35be358b6d06227c84cf90295f24f9afa32162d8d616f7c450299c6c5116e6c22038d884e672b26c8af66c40ff97d0981e14de63926b4d5d5aa96c7af066aeb76cd404388587aac4ccae145de1f404a03d675ad64e19ad31b1b3d80cc8e0c5b8b7cbace74d44ede4ce981e24a9fa619a6db3501df0647892706f909a6aa6faa713d50596ced8296229e224a41aef0a58bd56e8163becf66f7fa3afa9b55a9a368f03c581e664c165b3955538badfa5059266426a612d720fca780f093a81f547e557106bba8b4b8b6b9a95350ea3f958e27896221a97f97d0579)
(pk 8 30 0x1f42cf345b4f6b88a6c1e16b0b1d074b8eadf39ed25c29c420b8b5cbd2a514282ce2d7b72982b2e6a56c88459596c9bbe7dab3e85f59bf367d763b933eaf5524b1f9d435e96f6b7fc0ad7388fceeb99e27276f91dec5358f0c7befaf793586561fbb569ed1eab3b45ce9f584571758e9739411fa75ab9c51f646fa29c83d751d4e77bdf2c926859db1a99ac956a699cac7e52c9d53e49c2cfff6b41a9c2c4e7249d68fce20ad5d337ce13266adaae564bc18ab2673a3c7e7132229dae6226887577f2ad16d754d5f6ab55126bb7de4731d))))))
(br 94
(br 105
(pk 9 38 0x3fc7582c088da97582914fc582fb479917c87e227b2293c5b739536a03f3acfbbab76c2d7dc2234d8fcdb8579aa5d64ff134fccfdae7382beddb7d1bdd8d3f4f116d4cad8aae4c0b7626548148bfe173a63414a88ea7ddaac14ca243b13fadcf094e97b9d6a5ab9f1cf26b213d10effe98ec2dc66868f3ecc4f0072baa4fcd76453f34b6a6b709bfd195b059f889ecca73bd8cdb10589bb663502b741cde1fe38edce7b3ff41b2d2e22b257632309537d68e0c549509a941726b591b450249183ff4fb89d6b72948b1beb4185a0e624c22615c29f24908d30ad9effdae4d81a9153891b45c8ec4ce9d6b12654bb08988fe5639ab36244b5a37d3882429352b8577ce61b9ea9262173b5f3fc2df6fa249ca66619ab694767b82b1a813db7bb9ecb26caccad102e7c9d26499ca2b184c5583aa3e8515ca53b4f296ac27aa6357dc4b216ab3a2964f448c7c7ce7e02bfc70d4ad8c9dad1445404f91309b6bd0605711cf136c6be3b1d4149caf92bb596c40c98b66c75c8a714bb0c3f3e515a0cc313bac26571d676d9abe129f25443626152b9ffea618947ffc23b090e6c6d06d88285ac77d4ae4f0624e989d56fad14ea5c54e23e3884a377)
(br 109
(br 140
(pk 8 23 0x3c75f93b7bcce4d63167e0e61699cf7c9fd76c96631d448cea71bd8cfea94e931f2a952a93e9877f43ea69763ab35c67636eb352efac0eba859109eec2d26c64b5295b9d07acc1ff592cf62cc5557f2adb5c24ae1d4eb3f1a36b2cc48b31fa4c5733fd63a5d19c4758fc45db9cd7e7e83f9046670ce7ca39f398802656c58ac15d2ecdc19c6b6160fe4d86c039c52ec18ea33893adbe95d8663aa5c7ff27c83fdb33b314b85d4187f7315080dacadccc6b8fd8338d6c545a49945e64b7cec0e15dce633285c085)
(br 120
(pk 8 19 0x15c05fb844add88a36bb1cde7b534b8caae13f31f87fd615ef415ff34ab7b5b0ef1afbf20751f8bc35064080ccafea4cd2c76a925a3156b65e76b9313ee5bd82c8d506a773bffc23adbfd2e32052b87e1e7f917aaa85e320e1f8b207eb1be496b103dea0afa21bab0e6542b8f7bb168aaad4c39ddd485754e32f71f70f59ef3b932b60aca02576a74cf5c65aa0ae1ef6241622e238865da4d52c72aea9af5060f5ac5b0b1f)
(br 50
(pk 9 32 0x9166b17d7e6a743b5995ce276c5844a95b1e708f5061466b0baeac324f00e167613f224c3ea864aa540f4b498fbaddad62bb7e716b8ca9a5ce73d966c63b1f8b76c5414965418f854abc2138e616f07e9c4f3bf90c9119ec7530939d265987e2f2cc35401fec669e76180bd65b18c47d12cd55f2b2ed93cd71da7b39c4615149835ddab13cc9aec67b0ca7b2c44fc38e3278f8ce334fc587e2ea7e9f6a1f85bb69739d5063b0afa6f03eef183feb02d6c017d6bff82d667c9cf64512d96a66944757dc72d4264c32512227fd95c3f552a1fce8d0d1256cfce29d0af56b52af1d545497034a156ff9356feaa8021464c882bc985197f5bf6316876a2967d829845f58e73227b38155b197daabe23b55da89e3a83f26167dbb3ad19ce04a158ac8e71bd)
(br 180
(pk 8 19 0x65859f27cd6c1e7ceb82dec3b55cf7c6ba84fe23a05de8684a78c38d9199cf523e71bfd84f62216815ad6a4f3b1cdf2cef1da7a466b59f3e6256c07bb4f0511a02279d852dfab6f901ca5a55395d4d56cc4e2aba0c4f4364b2946f4f462b6571125b44f627a3c63b26222aa4b7cda950663a7556886f614f7fb3155c692d866415ed60f2466cd19bc3466b0139c19f93d9bc2c8d45ae95bcc7ee2c0d695d9ce278c28cc34ee1aed2e1dfee2c479470edbde51ea4f9c2b316bab7d613cfdcec8ef7a8eac3c230c8cd8d669f2aaab5a9ec015f8b4575a513c51a53e71beaadae12ad931556f2a73139c4c4efacf94695c985ad28e95acd3b1d28947a57e6919beb5c79c158eaa2ad754ae964ca571151f)
(pk 8 25 0x66822775b32bd0482a75fe251d9bb15cd57524b1f51becde1a9f6ed98f59c4c27ca37f92d7a989d64b6182ced3c1946e71862d9187c964f5ed38919d6c5b959f3997f4750976a70789376ce6f7738e77db9e57c2bd1d673fe77659a4d19c5db13c589885fc8c8c6fcd52d6f9ce730c3f1541b315cd0260215d9ef9644f91f0edda59a3118af9ee16f92c43edfa59f2fb5d56aed9ed730b40beb2e74f92a9a40be43b7fa742f49117c8cf321eedee4f40b352ba5)))))
(br 153
(pk 0 0 0x0)
(br 99
(pk 8 24 0x2c73837d9539dae40a6207d527aac15ca93c5b397f88fd68b088aec01deafa7507ab6d15cce76baad54effcc1b91933de9feaae20ee948a57395ac497e6962fb60cc30880f4e111da628c763b2bce954dee656883dd6c23ea723278ae764e549c5d6c1d7c1d4a5ff27a2861d2be403a6a5883f1a930dcc8d2b3f1bdce52eb87f8335c2c8827c0b1def75a94fc6fd7272947f545ed5347e45bab02d6b84ca64fa564cfcd3ecae58aef40a5ce2a70789)
(pk 9 24 0x5fb9324c0f5a85197d537c95c194b8aeefcf24f1ce7b89cf73b5c15c6515c8573f026573ce2574b561e326a672ab73c7727bfc399caadf28e84e947e2c586a963531206a9466f53d4f39c49ad747502e68cce4c9316cd561258899d41bc5fbcedf9ce63553ce55710582dbc5b2623ce7b39db3f50f2a0d56fe2fa3f99ff98b669882bbb9f8339ea836b8eed7457586a3db9df6a525f1c3cea83aa4f271ea3ce3a88dadb5d54ada0556138e0b2de0c2d71c3cf16e98f4a4f93474c7fa05e79cf4ac3ab78c393638cbb8a560c3d312a5cf15c4ff64925dcf1e7339cea6124c5ae6555aab18775af0632e78c1a63fe71adad4b56316dcfa52b6e47d93272b6f9fb222d42becdd0b277d02a2b1cd738a5754b53a817acd069884f3a633de632b855352beb9eaa0835895766635aa62c73bd58b507996ab5c4e161395caa05665d6c7932ad3cfb37a56d74b93d8e5b1f)))))
(br 90
(br 145
(pk 8 29 0x55f96f89d056eeb40a6aa710d39a1337d8630e664b7f87115dfeb7409cd7687995f3e830e35415e4416f8cb8ce2412b9cfd0663932a9a9569817fdf3b8605d880a6f39d261e5b20c782bf3ec9bff4127059cb13017ee54f281659c5be274b9951e729a92dfeee379c8972adf76eb6156ea6aed6c5b3549bdf2a74b8af056e05b239797f81f5438654a9f924d80ac81affc699a62d13b61)
(br 121
(pk 6 18 0x26a0adf6c6566ffd25b1a777ca3dd658aa63c4ed71d42832a4293454e0fde13a0beb7dabb5dbcc1b890bed4a432a9324d55f2fcd38a9d360ad152b090cc9bec28f549c5268cb3)
(br 136
(pk 7 17 0x6f828ed8cfcb3192cf3c3555ada6678a6e942df26ae9a7c9f2df38a6a3243d5d54cb97abd6e94ee3580282cf77c99de2d67e61cddd5503b7d9892caa35a6c7e4d262176e02d2e5a6ad895)
(br 118
(br 135
(pk 7 23 0x217f8322a5d0a3a9dfe5073dbfcae057fb1fd02a9c81ffbd0927776d13e82c989b052a589e29368ad6bd393b0f24f090ac64338cfcc32ee76fa58b447cb30adb2ef7e87c15354fe2a150faa079f23f8d2d621b0f4b16ff4d8d5591758cce3ccae15e9ca5a60f0f986caa5cfae41f4b0acd461829b3b33da7f90a3)
(pk 9 29 0xa6ad99d836c54eaa3f7d6f853ec4c9ac6d737a6abd611dc77a6998ca1ed12c5f2bbd557a0f7be73b2c7e71a6d15505b26f6105d81386135ac13f95de0f153ba12d613c1902a56139ef9cb16163426efb1294c666715d6577db8abccb5aabb081b59dec554b1595e9f3abcd5c81eaac2fb638ea8388e6f33b1c11f76eaadf39ac63a8f816efaf42c1ef915605c5367725b062da09ce55a677da15cee0a734b3262bd659f22d84ed3665265b80f2ea095c4976b445f79f7d2e66238db829027e570aef9a8a39dbefa561056d6156f2358d2ce4ff983d6b1256fbeb5815af73674a15ce1b6c7537d6b770ef02e14705be6a9c70c1ad14cdf2c36c23364f9e49956f5cfd89da2f7a7640f15cc857061def585f5d9f20baf909bb76f4a1a8ec15b194a7e5bb8652ccca5d88aa4cdfc204e0b19cf1672762a413db8673fe526ee8439b7ad8b1a4b2fe2566bfe1f9d8775b4bb8656f8687f04c32617bef812dbd31be27fcc422d1909335431befaedff26ccb1a1f0fc1fb636e639305ff2d7b325b7d0c24acc52ef89a3))
(br 58
(pk 1 0 0x59)
(br 95
(pk 7 24 0x2dea4a943495b14c457411902fd38b1a769bff05d672693d5b6116ea4e227accdffa326fe34a9bbcab634d8a59bc159cfc1dea4cee3c1cde2f9294fb27da76bf31f97a0a598cb66b59e6b1a712177)
(br 139
(pk 8 38 0x29022cba79a6c4dbd4bb1fbedd12f1952b3a26fb97da64dbe98d31190baa50a47cccdf8238786acc3ef2ca6815db0602658b44963f1a910d52b7d8e6f630b3cd44b5228a59f34a52869be81cba6fb9a9b3b7e6953f464ae59f90c64b8b26a6c651e3a9c97699d80a0bdf46da2b2f9a96eb419c5f9a8395d337dd9814df67792c4b6f7bc9a5495da2c27276f960dcfa71520538931553863e85659c49a99859cb9ac6b29654ebefb0676c20acfa20f5297390a6f0b4d935e202caf4bda41bbc3968904bb4ae7ec4b3351db6e0b264985d137e602cba2489b1ea77d6c535a6933b430e3be2b8eafb5de9a90dae59bb58ddc73d2f1b7a618fc5489cedbbb9cc2bfc9535544fe630e366b10d6e9556207963331623f10ae07cccc95)
(br 141
(pk 6 17 0x6cd6ec9971742be4a9c296fae3aa9866c96e2d54e7b29fcdf27c87a363a9bc66a4a965cf6355762bd6321)
(pk 9 35 0x632a93638b6c2d139dae47de8ea3f03ae4b66b5b1b1ac2d15eace0cabc73df4d4a77259ced7827b7d957f4ca2d6ff11920b1d492c86d023be830bb4e55b2956896f7abbc8fd895384679a8652f66e3df364fa846753b083e654a2143658acc994e7e23fe5dbec2854831fda3bacc1756609bb4f14edfc66f197e9ec98b2def6c49676b2d11db76fd192c58d07ded531ca9dd4da5dd64e0c3134ca1e589312073df52d89dcab7d857b8339edf7a8ba6f972dc9d8cec9ec94d4b3215516053bb62d713110db829e2ec640b567daa9a8869dbec692ed47b4d89d96324b21b6eb4195686a6a149719a64bb9c7e634c57795697194cda2a561a7131c741ccb6f0ea5b7d84e2ea7f686bedb340aeffa658b6c5656a4f2cc84ecae2782a3cb31955259aea52eb1a8604ead52c93b7bc9aa6d9b1aa73c5f29a8a5b72e96203c0a9b09aa9233d06eb2732b9e66903b62fe6341879dcf332a9a6eb62c47987995bc7b09ea77ca8ee09efdfc43b955353a04b16c52c5ad1efa545b533b262aa32bbdf2052b9cd4d666124deed2589ecb4706fb2ce121b9)))))))))
(br 116
(br 82
(pk 9 37 0x318149fff6363b2c39addf98ed668c267d4f11b9ddb3c42ce40a7283beb1b52eb289bd350d53353bde32197e6c19ce53c7fecb5b96676570ca694ed4078ca0a35a9dbe51b3acae7893c2ce5989862484cea31898cf89bdf8f2a4aeb375a6a826899533b0c35115211e3f7d1a5ac65db3381a0f21b538bb8d11b9ee0735befcccb5fbc8f4fbcd0a23d53bf967d27b1a9adce41eedab69a3ecd9ff5bc19beff4b8c9be4476d9b18d5db535b9c83ceb5605ac6b365845db06b54d426edadc2c238f3b194d56a147c678b319e4c596177e5653014ae163a9864d4defb898d3682738eab54acab4f0e624a9c33db0eb833062c9ffa715b88dc8af1d324b3aa05af865ef9313d86ad8b249ef7add8e97174de4f9371eb3338c8ea2ceaa57564fa6b1b3dce55f60cec3f64a909b3dc3e2632b409e29ab2d4e26276fa163272cb53a3476751da6abecc4c3555926a574311ffe2070ac6d9a3a7157d77858c9db061f77)
(pk 9 28 0x3b050efe5f4142d54013da0765ad5d62d80b5b1624c4b646436c508a3f246c92c405ad95c66ff335d96c6d59f604d76348857b2211013e73108e8640f69f37340ffe3b5fe0a43232140f26108df2d9fe78fc898d6cb15140ecb8f1cf325316f8d6d739f5b3e2cd4f0fbda26275f691c4503be4fb1d2ac289e8f55b5c64b348cd055445cf059321c6c5993156c6a0682b79894afa81263be7895df3fe7fd92cc33428cd72c97c9675605b6685463915f1a27ab773551957cab1f1f7fd73553946d92b215e95d68676cebff10fd767d10ad42aacb36346555664cdf3e223c922260425721918cdab3b5530d67fc3e9f4fc42a3aed02e7b93c3dc66a7f1a6364cc6aea35035962328e6340b3e7feaa76d7c567fbe4f671ed8870a08c91b1a36af9e26131a8dbf3e23ab0e28c7cf9b233481facc6c995b46e3a474893fdb8301e2b9f53cadc9a17f306bda81219181a735beeb4d))
(br 75
(pk 8 29 0x1e4632b093f5b3b03d3105417aa17d49e2bf93fc4041378abe090b5de22763283abec25727c16398ae3e813e744462bb110eae7c905fe03aac0f71139f25d2311125a265668390b51412418e6436faaf854ae46d1f90ae46c2d157cb6150d8222aaff714981e27cf33133651cf60922d9515c27ff30c0660ae86d08547d269ff96157cf93c51832aa161e78bc8cdfe67ca0fce334ff0b39328b6faa61cd0a4d5f23906020c3fe4399e22beb85b38702335f23350285fcd5f13899f3e8d010c3669dbe757da227fe7467beb1084cf6829357c39bf9aac1a394a3918559de81688730a95dababe96150fd910d8736c5a24b3c43e2b1d)
(br 103
(pk 9 28 0x6e9c482de12aa4b32b2c42e5fff2fa24992cd2ac25fe725719a6b1bf5c16092bbfdae651bdc83ecc46b33555027c99a1effa02d5c66ca39c32e86488cd02c574c4e749aac1481d07e4fa3ed5cb615c96ff1139c6104e46bc90f37a9be85980b2daef601f92c6154c242ce77c2d6f31682320d71f9207ff826ac65aa387cf35f3137f8c0f726f7df4081f4b7b2090dbfce4b140859ec01d9ac6df4c4f9a2213fef0f73985d7cbc4493e50d8dee43e5b8d81225879b6b74bfc9ed0526d5d28ea62095d2efa14823e3925990cd32b5c3c89e680f559ce3aa3c41cc3f7eb60f8570b6e7e4ca73ffd027b3e6ff337c630a411267379316627b38bfc66b916cdb0b0f32b62d77f3eb1c421033f9174ae8f1140b9eeb334c90e6aa6187c4946df262b422170ce7630f363fcc210fd5c17724496bb57387be33d2c4c65b2b1be934d7aadee3679305027b02ccbf26da0b7b9ec3c63f90b4bbfdabbf98404e457bf8bac8d9ac07fcafe2fe6eb6bd6ccc5f22622df27)
(pk 8 26 0x2111fc8436572ad1beffb7c7cffb662eb3178bac46f23c6c9d6cb16c62bff07a1378ae8f3b12a02e54d56327624aaaca5d4ed996278857d1335b107c0abe1185a0757dd622d10fac87e20f93102166f634bbea115c45655f7ced1335fcc3e267fabe0d102863a6fc6c66be876571244abe461f49f685ad189c6b9f0b09c5ac2a32b98c44c9a364c35538a3a789c849e55f4b))))))))))
(br 156
(br 134
(br 118
(br 104
(pk 8 25 0x96d1c2127dc96e2cdc37fa0d17393195bbe76bb496f862d896e9e7764aa9370ac847669b1336bc4d2f19649aac477b5016fd9a1ecc83c6259af16b66978cd9991e58aea74cc4526af0a455dbf1d401417ce4d0c73dd1b1bb24f36b9f94e6b9f69c9aac9ab5bb6c73d96219891ebc4d18d52bf489611ebc8893af2f07e537693d254e66924437b981a4a392ddc2bdd4c9263ba6169e2157b902ed6bbc96a7393b347d9a3ad8acb7dae2f21b7e784b3b696bbd54f9e735c34310fcec57669190ab45e1edbdd81c3166e58abb620685)
(br 116
(pk 8 33 0x6f764b2c58e6778b1d9a98623a9cd278b666b7cafd204ebe42c21fab6bf3cdf9b986e6432bddc9f46007159be0d19bf2ed27ccd23ad18aeb6944746e77af099181aa52ae04a24d0fd29c281413fb653502d79f6a9da640af235d6ba5431f6077c52c9bb5beee5a2b0df7f1a3f9f3c677b66cd3b46a068e6fc8dfd9bb8c8ee069f356f3506a863344c73d9df5e61c69572bd4b7303f4a8c72af21b255676f7b4710d232c8fa5855d06b5144b5b93d9646babb55ab9a6899aea21a14bb4ee7baf1bbe54ea56f9181aad16d964d6b91)
(br 60
(pk 9 36 0x5d4d2c3260f0b15ce5fb8fcebe76dd2f1b8cd998458159427e7cc3f0a635be5d0630466c742f53a30ea3e59a50cddf08604eec87d1bed0e1d287dda4117c9dde232aefecc24dbcfc6e1743d4a1f4745b6cd1b5d4a8de0afdac770d475fbb34011f1cb23649100b6f93814f0bc4f7d054e963267919635961fc445da8e88ae68ab66823746d4a99dcc42152f0ffc97352834452ca98df7ce54ac6a9d567637cca9cf2ed46d1df21f4752c2d85b1d6426c2435cf62109f9cad62e92c862a218fcd53e769f134922f90b6342b8e7cb1f48c918010a5cca6144769451ed2c4b32c8bb32cdca655b992c9e726488bb3cc6ed72e7963494b6784749cf055392c2ddcf1a3d8dcaa348139eed8d4c6435410fb7c8ce786a45f2d7108510955cc96d2372eb96798e1a29f88d7339f5f31b64964515abaf)
(br 190
(pk 6 21 0x179096b3f6cd335b8dc9e01d1b187497693eb5f2cb0ca59b1596f8f827730ea76ad7c9bd733bb9230bcdf17dad1b412c48d0c5ccbc88467c4b6f95)
(br 72
(pk 8 28 0x2d657d265a27959394365ed89355af7c2f762d687baaf96bb98b29d938e9be962ca045b6377f660d41aa533deb4223a90db31f30d386f9b82a286277042dd5926b1297e453a0445f381a6e66be67c1677c868a9622930fe04dfd26bbd5d9277337cb63d86f275f1d9144c72df3675f0fe341bcfe4c5b2f2c916adf35e2bed64f93eb4570510c7c50d6fa083c57e054bb37ce5283444d9bb8c6ecc0d99933a021f9158e772f13545f909a1)
(pk 8 34 0x33bd083e326c4658d5de735f39e5dd84fba216e6a0f450ee37d890257079c32ca102f62b28dc9a6798ae607c157cdb58b6d987347fe41f4b3087a2962a028da9515db40889dced28ecf700449258aea7211f93cf258bc28e22ce95707e6bda1556be51b57c9e22c683d332392642796355f1116ce415187eaa2ae82d9962f9634962a0380fa568a4dfcc5b614eb5ccd2339a268e81345230a96d5616c7c0a2ba3858ab26ab6381133b98048137266ed5faf196fdc750b2176b4716e941f88f5a189100455923725cf8bbd08a962d9aa8ca51d733ba6afe6af1ecd9a11670d23815abe151316c46964f594fa80a3601d0c4990d6b66b26c518cef4346d4049f01d732585d5f67eb5732c592b33357ced2384d1d068cb37ecd855f2df1ac75941c33da6146aaba8883c27be2f))))))
(br 116
(pk 9 32 0x126df19a8cee422964c771e056f9cb255b379375caf47fbca51f02a349f3c65fcdbe9aafed7393b10d386a523c697f7711ac83edf8f3b52a5953f2d068a152a545420d08415ae8aa91bb7de40bb8ad16e6212a5146eb981a4b558caa879be42f916d98beabccd9f13e1f1d03ca553ac9e517b43bc92b67718d538badf409dd9abfab605e78ab5bc945af35c3d7511528077ca3a9f034c32ae6b80b26d27659ab5d6bc9a224b1f64c9a5fabeba87d8d6f8c9e7241e8ec6c7bc8d9264bb326ac45f45b692fd5f0baf2af7c55df223b9aca3af10e5262291bb2cac4afd5831d25fd56ef5e29d0cc5d692afaace58c8d0a94162efecf8d2e4d9fd6349d6ca68f1f08b52373cf6a7877da1bfd412c43e0f1157829dc374b27f3109936b449b1a76d75ad554e8a22fa9a91a29990790be82a6bbeb29f43)
(br 106
(br 111
(pk 9 29 0x3e729ae67dd3b15f891a8da6a639b8a9869d64ecb9a5b7e6d3f9b9ccbf1205ded6c605dadc791b73998df9f092c2b645bbf8473b1b8a7fcc5b1bb3bc9d4b19ec31b11ba7570ba81d998d3868c386f79ceebfafc425eaf1b233908e55dec70c6ec6aac69dacb0b6a280533bd8fabb6646774509b7e22afb1a84c564d6d68f4a39ae46dae76b281c21579d5c78a330dccc20ac4542d2bf13686d456b918cb487cedc308b6b36ae6469dd54ababe25899f858881b9828abed9cd6b1f88d2c93cc59643ab978471198f736582eea58823e3b2c96777f2d6a6f662b59cd7305f6731346cc2f632167e62b43abb7e03926c681894f3637bd05ea0ad74d4b1194fb7565d8f62c931f8927bf0626e17a587277027d8232c6168a34dfebe345147c0a5ce3cf293319934b95fc6e45460eb84838530ee89d76f11dcf8b66ec7abe1f24c592676498b050ffd7e6610bfb9b49d9c8b6afa37db456b39a8da043767bb5db5351b514af8fd398e6135dd82a7e043e164686ef19693c87df55f479cd259ecd24716d98afe9aa9cb5a133dcdcb9efcbf85cf85f65b33317cf404b98ba265cc32932f5fd98a0ac85e5d5387c1f0561fa139a9aeae368de36086b691afe2e84d171bcf)
(br 146
(pk 7 24 0x8d6c552df2406bf6ea6772c58e83be914d256d07379f87f6e8eaa4b7c72b7750ff18ed620dc5fd31a8d93298eeed19263ddce7c3f3e8fe98b667ab6b2c70ef5f33edc8d1d58d3fda3245afccc5261f76c13fa83a7cf642c6b356229da58b7636bef257ceeab76a0e454f8ea5bafcc7f5c98d2149a05db4f99c3fc676d15753e6ab41d8e3a87ccf3d9e75c1fc99095)
(pk 9 33 0x195eeb2d9919e485da7277568bdf2136c4ecc9ab1b4c9b5b66588c919d855ddc765fc5ec4d9e9236272605b0c9cf9546699390553b2488071ecdb52386c99266f7d85c139d5ca65b99638b6d5c8c3f790b29d507f6272d2769f4b0499319391519a44ed7e10d1bb2c5b1536aab317d39633634c7e6c57e13363a224b66b5aca3ad22da3cf16305179ea648f9e5d44d52bf98af572c4ad2aed11f8e21adf8b62f3dbb5de4c9f76426c6ac637093bdbad999caa55cc4582c1586749276e0a1f9748f192a131bc3e8c1f126ee0bb591b1b85f991e3c854b3096c178c1fb24249b0f691ee4ab56768bef0db76fa3baac733b7c6ea90c6dacbf6ce4c16151e8e8a8626f3bb7ced52daab1e5c927a49abc464ad7273f02569debe2305b7e36fbc5e7bea4ee131b7622ae16f29a317b992a8298d16dfe39311afc6d2b665f58df26e2b603bf9d7cc6d2afb911d58c05ddcc07fdb57c8b7e4523c2b1a2bede1fd36fc2d8124d1a3aeccf3b6f6df0fd4c7c6393838dec6a131a77ab6398e1fd7ea822bb9376aa9d4dd498ea132c5dab98bd8e16aacde5445791bb5f22b90deee7c5376bfd7)))
(br 119
(pk 6 22 0x2788d278adc9e915c99bb78d014f078aea74eafe7e2e8f28cb2b14d5da2787f268481ad2f1e7e746c6ed8b7df21f)
(br 104
(br 115
(pk 9 32 0x39e275342a8d76b7e3c05867efa0a61aa548cd1bb9aacb1157591ec6193c43b72de74ed340aec042addcd09ad25867e1cd9d54c8cc4ea69bbe867b9546d536b6331dd08abbcc69352798fc0d73c437038f9a79d6d0a3c7e436c2d0658b310a48d81d52919a09bf61a1f15eef62c59e39b5b1ef1de4e90dd91f14f6bb49a50ea3dfd0358e6f76c822d54462bbe85b660abdc86c76ab55055ae36e7e491b59cff9a282df4968b312f39a480b0d52a731576fd1b0c34e93592fac05cf69218adc06a78de85a237324fd142fbaab6472a410e894ab1fa1bad7db56d02d737b1ab768326bf9a29a4d58e6a041ae7ccca5549bd64b16b8ab9f344348830cdc648d799f580aa8a82ab619def3211f36751b1dc78c378aef4095257615973d1430d147e9e11694cef73d8d99928e5e30d70ccb1f8dc88c3d76683f32a64619775d482456e22fd295d8ab489ee78b1de8edf82886e043243560dc593d33234f60ab1167eb1a371bc582cea2ae31d4e9564b1409919a374cc55cb122b70598d3f4f19a1654450abdc222f7370b17b9e4f08addd6e0a0d19ac690b44de46eccadbe88acebab7e76ab68e0ab7111515721b5a47a98766fdadfb1cb7160deb455855b5900aad54149bb1)
(pk 8 28 0x1560dcc6a5d91bc5b472b94b523da353cf867d315d4e3719b8d5de0f2c4ee8a0dceda5ea6415542e742595339caa9d8eafa8385ad2735b13319f0dee646168610cc8593d1d7d3907b625ae9d55cf69232fceedec83ceeed1d555eafa16720a765fae64d10d46d2335b90d52d8a9f086e55c083415452f1028aab39421860695b0351be82b3dd98a1a360f6b9bdda2ab2a93345adb36fae6f561689dc6f6ed332fa81052c577b483f4e697bdc8c34619b239df528a2f1c919dda39bdda66a14f9dc78f7a664f1f3ea2adc5e812321ad))
(pk 9 40 0x15ca95c4cf12356fab8c3b5a6ab2866681ae7a66c28f10f49bc315a1635cf5697b475cccd0981a6f23535595372aa588dcec3b193cb1aa72f5cc6e2a66b574cdaf3a82d98c6861346a503ea51d55b7eed03d85da1ddd99d8c1e2a61a7aa48d64bfb9e9ab9cc2b8c90b590a58e66eaf858655436c62aac9d83f08aec6d1c4cf9984de6687784075bd6c35f0a19bd8c1e2b8599bea99becaa8f3b56d334529b45196bad7697f30c8d739d3097561a3dce6788f7ae0f15d5a9d22e344f10db49234576aead7a92d6c69db5c57234695b632337ab457220787e2ca9a463b356502deaa22e3568ea630f31a19d98e460f3b1d724468af75325e7beac3185888aed75acfcecced1da0ddb3344664b0e74edb25ae8d4ccadd919276a46938df3298aff6ad2f10cb610c64bcab7eab2c42c985417e42bb10aafc1fb182c3e4cd8fd268abe5cf9f02fbae95315c3f8f3572ab259cd629a9da3ad1d6b1baaccd6fdda5faa48a9615254b145590545a7a3aa719079184556e7cfa747c66254f2a9df))))))
(br 146
(br 118
(br 106
(pk 7 23 0x5155827ba72370b23cf73d98d06bf98bd7a5b1c81aaf85ec4598cfabcc4ec693b11bb68dae791cab16dc31d9c90d6e9603476069e6672c4e188eed90af5b192802822ae13f904ddccc45edf3bbe4e789951e628dba4c963a8728fe90255db3eeea3b91ce23788e2c79bb04da4e30f323b9e8725bea0e6f731b4ec6e16c67762b00e8d84c294386d9b4e216a3733f)
(br 115
(pk 8 26 0x5b0fb441ec699c8d3f4a0ffd2def4ee4d0fd84beb481ce7899f75707f5f3b19b8d3efa7987b90c290c4587e569ddb3e7962bdff05951f58d529b99bb13eccc3f0c364766ac96277ad658589b8fee60b7fca39cf5ce66a0240e5013eceea3b105955f89b11487cd5fc79e5eda73c73eb4fd730a5b15e935ab84cab89a2f1fa95355900e2ae82362da83734757a8db571521a7c262de620b1c76ae3f5cc58626683157f1998ff8e7d7dec6f57daba674c8d2deca0e2f099db56b3cc7232343e5b0526d633cd8e67fd6342d8ce3ec75e8920f3da9a0eedb458c2756569cd4cd6eb9b311fa7cafb690ccc6c8da5e179dc2fb9899ab8b61336b35670e76a7c5991ada9283cc6d7c13773b6f4860d)
(pk 8 31 0x55e90f32bbe5b16cd5a947219a8ea4d566c6069f5b42c5f4bc0d1321ebe4313e2f5341d2ec6438b92b623a90fdb2cce1ab5f26d0369c2b94e6aab4b24a8c79bfd0e069b5d83f5f3b393885852d1e9df2b224a04b17d2aef4ab77087afd3be4ab3b6330a5b41e1f3bf68a77c8fc74b29601c1f9a8e4a8da5e5599fab857fcf20de1cb2ed0c59be9d8bdab87cf20350d198e4605258a197b317cb628e99a06aac4ca6462a2f29c2f499efa5991a6fdfb714f8d8e5be163457232166228d7cc6038bcec57db4ec55f54d3e42db147e42aaf85b1d3f7321b57055a5c08074d6dd1b6aef92114973133f)))
(br 94
(br 115
(pk 8 22 0xf371f3ba7d6b5eb45f668fd21d21fbfcef8e2f2fc8d8ddb3486ef51b7ff1cc7094878eaea422f2bed9a8664565b1ad2a6517f9f858e3e1114cb3f19f1ddc3f639f07ca9dac68fc5e58b1d3ff459a45f076b8d17d09b6b2343f1fdcb119e92b7bb5f86b6678e331f68d1fb3e2a7d8e8cf84128b7af8dc8d7dd217f6cbf1213e9de24e343ddf6528f83ebf0bddc6d94c7dbc6fd70254685e26630f2331c254da6be369190de3309243e883c8c24ee1f589eac70ddbcaffee57f195f0f3665b27ec9dcf51353d5acc0b9f234deafadc1fd7f490f1d2cd6cb29f6983bb60febffb84c1f422f090afa9dad521683962465f9fa3a5babe6e13843f37966afbb9cf20f4ca679c265acbd8d5b29a30bfec8427ebb)
(pk 8 31 0x2be1311afd35d8dcc81ab39e497ce4fd488d0a398d61b418137343c6c6ccbf62b157414fd791aa7b4e78e1e7ba6a9980754b6283f21da6a43b9ee708ab95f464d55be75c179633debdcf09a6a0d3ad9aa57fbe92c1ba09dfd4d499abee69296ffe57d6caf232390e9a53899a2977a2aef43c2ae877702aec6d7df2f9db1036bc1bbb53b2c0d5accda646a53bbe964d06534b9f9db9d8b98ab90cd336c6bc99b3dcbf6c56b39f8d734ba9efac7cca1a0bf919f3d868e6834af4631f63535f3ba3a9f2e6cd12ff25b68ed1276d06618732be9dfea9007133b6cb09dccd7d25a3a5e5485abe248abadc9f27eaddb0e9a9dc7c29c1ed0f9623f099b5cf4505ee54b95af9e40e399ee3faf29b6c2c133565d7d07335feb2fa454fa12995))
(br 106
(br 165
(pk 0 0 0x0)
(br 214
(pk 7 18 0x5303e43a667388cebd38db9bb5f2f45ee86e5ec7b5f88ecf7531324fe8ba6d4f9e454131209b5ebe1bfa9af6485f78cf7aad4e088a22ebbb08449d5b48a789e55222956c57f16c93132fc45721ba4d7533bad921a84fe90be5253b67b8b)
(br 70
(pk 8 24 0x126109e3ae2c64d7a215e7162f8a9cdd9ec6e2ceacd72cc24de10faeeefc443679866f88dd1bec37212db7c54e26b90dc8b31c3c63a8aa4d353b5fbe4d7236b97b47575fd5677417c8eef55b4099ca78e559de5cbf8bcee818718faeadb92e66e43b3c7684e23d8e44966377de3af8ecb33b8f6dd56ece61783411994cec12bf1549cd4dd431aeee0956afb3c4521b88bf17af4ea370b3433bfa3b56c754b81af79ec25567284021ed1526429297e3f3b7c8b)
(br 96
(pk 7 21 0x1f80e238db4954eae73eb6bf10bb98294b35cb6679aecef36be4d7825cc559dd7c3e67a7c869339a1cd7ba9d5c0275a0ec4c3316efe3c07577cff30d275d075721bea4c2ceebf117cd43dc6d8cc2401369da09cafe8a37)
(pk 9 30 0xd5e4ddd4d7a3759a662cea459f3c472117ea6118debe422f54886dcd4cc5d3c718918566a66f4cc7cd464569256cb678dfc23a999ec7229cb8827bbb2cc012b675180d30691b514d446bde2dc4bb532e6a6011bcb33cbb87c56ddc995f01b7f376e7563bb1a844f721bc7ab97324d7a7b5321bd5cf3e6b7c3ecf770c8cda42bf8841a8a289ed866676072295bbd00ec667aff33d72f45ea9759e5cf5fd1b33cee2c6079288e5986a5fcf2404517bce73f1de1491463d77f368d49fce9ccdd9a814accee36386e7adce2a62f11d92da37429d7369c551d5b008ec46778ce3752139e6e04eba04f2d24e191ab77f29cb8d75cf08ba1f5f8aea422f3c9b5dc751b459f9736307f5c797254373b74c5f895e87d56bfa58bdab153ca3c2c0379e424346d3311baba9b92b6e205b6aaf187fe926c744a6db7dea7761346ac962a7d8f73dba1f1d486bd31cdb6c44733bb75f2fd2e31c98b0ef5e98c677549b4cf73ebe1679f9077af89638ea6dbe8a9144721b8c1)))))
(br 98
(pk 9 28 0x871e01d8d76d4c25fe3b228ec8da44859ec773491858536e5cd0e2db4896488ad6602504b7ebc9414867b456616c97bfa6b81a59b26ea5331a3c7049ec6704a2bef7c2537dfb00d6bdad92da230f23d746d6b43bde1487f13013e68ef09b596ba9afd66316c9693f932caf4ee632dd662b824fc77a422b15c6f4c122bff8ed4dae2bf6c09a3872dc7e2d7b26f94d177a99da1bfd4e2bfce0e5f51966867cdba4368db19dcde12a74745701a59a367cd35794b204ee1ff58ee5b2079cc12cf3e685bfa68857d5d80b24c97939204f35f2d66d7349479a8db4ef92c406d9251d25bd14057ac38da1c97da2f63f7c4a3dcc86875fdeafb175ae71693c84cb580e72f92a11c58859dcdef490b775229b47b8d94d35f223d73924dd82cedfe2b9c4b140b7c97db57c49966defae9aaea2b8efb62b0e35e4d845753397cbfcda812c5be24d7791730db738f1475d651b431ecdad743c9926571af26deeedf27f5221a4d5f16cf6797cefa679b5756f776a1)
(br 121
(pk 3 2 0x3945427d4b)
(br 62
(pk 7 30 0x499e21f07cb70e5495d642de10a40f952e9dc2acf457cec33386559cb1a4a06deacd31d486fa678fda46e2b9df7c45bfa6a7f8ae0f4947e2a814d5bec28f3b852679c3ed07fe4e680730db12fc43a18cf1f4b474255f)
(br 116
(pk 7 23 0xdf5308f4be9bcb99e74c25dbbfd0e9abed5c7956ee76af99c573b0b20726a2a6a8166277634c30c64c46ff49aeaf79da4aabd70b73930fd467326d5bfd276401aad8b6d75fd063ddb54a1f7e9d1d06ebfa1c2dbeb2769997f824d53bad2cf36bcf83bfad745423bf9105147c7fbe8ba06a2acbe528ecf71bb249a734ee9fed)
(pk 9 33 0x54c9a6a7700ebfb3dc25f394c2d26d26f09559da3a776c63d4eb249953353335c7cfe7be33155bb5ed067cb9e198f6e697355fc9febf045fa0d54adc7e999e63dbada58552baab63f3016f73f3b9973771f919db03b0bf9a0a29f353356ce1a6b9e7350e114933f33c1e772c5751622fd09b4d6649e923dc9264d371a3268f16f1e96165074fe84337706926ed0c3b38c7eb88ffa0f39a23b0b258d54b7bb5d7556c7ee7a1d4ad2cd03ccdd86def1ec624390b4b40b3114d2ddb5cb12667726ab43cf87efa46a02c25cea5fcdcf649374706e931d5a4b03a0badfcdb354b7d56d2d7093976d14cd68e9f2a49a7c93127756cd067e2ad1d0e0359a82bf1268b647351ea9234cdcf43ab6b753b1df3bacf36b8ab0acec4fe64b0b1f05fcb68e693323da21798824de4d92f97cf5f05b02b151ba192c8fb9be55f1313e25a42ce5fee7a9d647e777c87d8d21a1))))))))
(br 118
(br 141
(br 125
(pk 6 14 0x1bbfddc145d338cf72b26dcd467a1df27ded15798e75ca6c60a2d31d7c3e0b5b564db3b823663adadf914c63e0f07e7f3fc1e549fdff731ef6602efde99)
(br 120
(pk 7 21 0xb1590072c4bda224998bb8b17947426df615318c16c85a9ab1d847c855edac70b6cceedf9c9cd0346d79bfc2642191b9796e335a179b5bff9e782f4d6fcde1f659442d1fbfc2b075c796f93e6d99c6f02324fa582e8b2a3bc105945a54c298c7f4736235cbdf51d19593c85e1ede79a66dfb44423e07c14f8e77f1596b3905ab4abfdf27945)
(pk 9 30 0x4361b8fb1b090d3357815cd5cc1f6622939e6fdf1257d370f82ae614b2ef54fb6b70053370d0c4a2af691793dc4563f058563e79ef3055ceb8bd7b6ae0f7d732fe49af98f3fb27dbe2f0bc52396785e54e7ebd38928a36efacf5505408fda42d730ab7c15554ed2291ceb9ae866f89d286f9bbb5924d6583d33391b7647ed28a16f94b2946ea76b944515e8fa3a99abe2f6353f5a01ced3b8fd8eed8a69fdc852b25eeed9b656d7c7edec6151f2b5e632caabdcff91ec28defdf5cad7c8342f7c94f5cb74d0b56be656fd9542673dabaf5965365aea23b4b7bb9ec76fdaecfb74d4afb183465dbbeabe2a906134d567e69508773e50b09620ad2934b1ad6fa2987575cd8d35d737cd7973069869c424d46ccd4cdf6a71337d2f622882f6f3b58eed83d8dc29f15373e6c332c47e14b4abeb239d70f8594ff6150fabf5ac987155b1b5bb5ce616ac96e2debe6e5cca80d7b76c1484d22d2bfe437e780dd7a74f8cb6857f19bbfd54aa2af6fd0fbf7391f85e816d69318535f7e8464880aed21a5dfe3757db15e9b5082c6e9a872591a6705b78cc1)))
(br 135
(br 106
(pk 8 19 0x2584c8df6323760c2a7e6c6f3c1337d5087e7eecca2377d36655b136c0d0290a3362eecf4383227733062cd187cb64cc14239165a057ad24cf7dd239e96d891b69b3b227ec8a84cb2844910bb91b48b6e4839b6dd205087da384c8dd86eb27b6940bb40d1f86fea6f07e37e7be80d930ddcf876c41f9b91cddb282da132e6789c376b4b74dfab9260abbcecb3386d74d555f23e6c5dc77423b46035f299a091a377b5f)
(br 70
(pk 6 20 0x52e62aab71bde8a9f3b153a12c5aba28543cfad5d3aa7696c4cd7dac96326b9854b6c2afa3a4687)
(pk 9 32 0x1d9254576a41889dae7f28da95339a9cd07854070d9d2a107c0a808dbd5cf6318dd0c98f6c2933249834331d03fb114e37c3a22db19dcf87b323dffa9d198c8cf631ebab508ee7d933a0fa0bed8cb3550348df465627d49b748456c80d3e5ae7d9bd8e7dd305b8d2673f25f46e97427cc2b1f3435148937724d54c33553a15931dbbf990666f96bb3c3765d68cb1a8a28dcc379bcf8370680e2290a3476f47226645113ba3ae6a3676d699a191f07cb67784bd33ced732337b669740bfd35b7166d2ed9334952aaf6c88f261c266cc4dd061d4a06af485548c31596bb244b829cc396df35f09fd1eb48d2c7d539867dfe83a5ca7b727d6224ebfb1153727db126aa82d9031c733c2d378c9d83df683864cd7b13f841af51479010dd64add9d7c3757db368be9de4f2c3293821667364c156e2de9da2788a1bf39341ed6edb6f4bb064d55690563639d990b40a33079e2dcdce4f63f0de75f4150e49d7d64db0b47b66a0a0f4c334ee0526464d051fa1126a729ccfd2409f9ecdcedfeaaa6d1df386e84939f230b406990599876d79d656ed276652c0a5475c766cd64ecc9978e68b9a5cc8696724a6cb16b5d5f21f96d)))
(br 136
(pk 8 29 0x24c3f6fdef0fbb7f9ecf999a4273dc32eb04429f1911d3315ad648ec6f9621d886e960f95c4b1fa1d1933219f6f91a9b1c54f64351054168eaa14abef933496930c598b24274a3b8a91b15874d00699b6f5af9258070c59293220df9ead2f16eff3769552e6d1cce9f417ce67bb050c4b296334a2643267fc832e19799251636bc537f9b8cb1c3155053e66799b9624f313fe66c6b1a0862c9288bdf29a3354a5ceb5f2c6873f08efaf53cdbdd8e16c667acc93192071577f8028249d29442f3726ab584460d21c589a371f91d386e66a10dc5ecbafbdb685737f8f5c596bc12cceda4473cd5cdbf1fb2c9a7c8b5bbe9f26e4cc426e58ac8ca1c1f5a2f45)
(br 143
(br 154
(pk 7 18 0x27ddf1c54b5e2b68e58bb5ae41c23db9b983977d8c184cee45164ffd0adbaf4169fd085e77976f1effab7467d2c5a3bb42eea21df88475227a85075ff17bcb85a9f112b9eb64ee15d9b1adfa288ee69f37fda50cdbfa8e22be8342b46622bb48e7e2229df4715eee153ba2a1dbf0c5ae372cb7e39dac7692750dceec72f0ed435eb74d48d3)
(br 170
(pk 7 22 0xb2c2f9fade4663bb92ced875683c65f656fa95a7e7d6d3ebb299f3b6db8daafb98f8a6888d991aafb6abd252293e8deafb1925d4dbf196e5bb69ecf1592dc8a069ed92291d913e7c64fd33e64a5680e7cab66a1965b3cdfd119e27fe7d27cf963a5b5ac88b8d3d9f6b442038adf9099f9f2452a368c4ad5addb0e3682edebef3)
(pk 9 32 0x14a2af53cdb37da15903a2857872c5449f4b230bcc830ff3457358669f2315295c329834968d8fd836c442bd4fabe475a6fa1c46e18cf068fd1b6c497ab81ed153dd0fab979ef3b5ad3e6f63a9b4abe2b91908bdb410a2cd40d39a4b3691a7c5e5bdeb57f929b48bd8e7b4b9256f339618366a1df24b17b57cb27b8aea3301c1c3452c486463f0345496a226228468ae1aa73519bec356fcb1768cf79b4a7b84cc1dd44562392d253b5cdf35e0e6d399869ed7b962f3688ad736f719ffe65c384c92be5e633d44cbdf9969aa3342b27ba86679a7fdd462f010084ceed8b47150c5fb9b5cf192c5bf7f92c456ba9e6056ffe4cbfb6386a8749447268ff240ca2b1c15443115d5e2f1f92d0e292dd5f8c46532b94dd93405dd41cfcddc217b689a3a99f1c8a3a98eade02531aedef65ee8756f37bfeec72aef934ce971bdf4926e3b7d720e5baca6aaf85ac9659f87f51c57e3df9ff2e3b719d42b9db12b390728b1852beb105a094553edf554bb747519469ffa5f423bd91)))
(pk 9 27 0x98cf16d566a70dae0690e0f41def25857c82befbb5f26f25bb8d7df3f47416f7ceed77caa950ad690f832305b491fa28e2dab5f6b58dcde2a06b1a2f66a06bb56b6baa8fcdedf77234226adec2fb059b90f96d7232f24a099f92c6f8c76bcc7e43179bc8dd85b56996ec8ee908bd072b4dc8d16c14b33ca5d8e5ee04745427cc5e2ddb474fdcbdd964d6bf696216c9de374b88b5d8d4749aa776ca81a9f3035bdc58bc37dfb2c45866734963f2699ed7df1f3378fdfbbd58d6bb064b5691bd86f8c6f95fbb730cf96b43e0d1a0b6f258bc669d52e59a9b44421417ba1d4aec9634f9c89188d76b21be30c47754b764fda0b6881372688826b13d966a64368a086d87adc457713708eebd2f01ee8b6b7986eda5ac28efa22c6fc682f1b5cad2115d0e0c59e04bae5eb7a3a9f362da204ae8eb4a7c451a5382ee4c5697bdea69f3bb7496f93c90dda374dc37a60c45e875ee322bedea56c984c70d0d18df960471c11c7d1c547e46b6b7ebd2284cae1bb77488a3702bcf7cd1d7791a6f6fd7a8ea7df60a2aad1d40d21bb586c9da3f235bf29cf8a84d8f830eac6cb5b9bcb28a63dfb4bb5d99)))))
(br 106
(br 174
(br 143
(pk 8 27 0x98e6ed611bc67ab1356f767b37d0d8ecde7b5d70846c6d564d5bc4cf5c6090a006b66ae13435f37d1445462a15514dfdfca97b231bf576eb1897abc8ed8db19f31ac74ba9b691b19cdf6b56b0bd5e022f5ba675f51ad49507475da9f7aadc551e3ad6c1443656f03a36188ba99afc4f9a46e4a0b67317e257ed75b3791bed692df804f656d6b3da7b91b198c6ed6b28ea7cf9b0e0358de455b09627b128395b9736b19db49ba91b7a98ededf56c2ea2b09e66a6c58d1576b7e84a6673571744b1bde7653b7935c24d6c9abc74d8a130a28980aa60d4ccf9acf747832e66f1d58d7f60dbe3bed3682562bf1624543)
(pk 9 28 0x4fe3e7160c24f7a33cb1d265f98e8f3ab7dda61aa05263bbd52a9e54c290d7c83bac7ec72ad7cf23a97e934bfa8c36788b437c84fead7c57eac29f33c8bdab46638fd14afb8ac88382b45bf7690918b7062f2a87ceac956e0f9f91de5591de140682c10fd6636fd48227bb3e7698ea6ffde7bfacc1878979ddce7ef99aa98257de4132f2fe8c7757e8095f9988d8e456409bb974776d0da2d4995f790685e11af99ac0e57fb471ab4d3e3de457e44a773a89c651055e3a9c9abf8cdb5b9e699dea3ab098d7e1f4d57a6371213db796b232cd5b37d7d8d232bf20c163d1d1bceda3cbe4c60d1a9f55ced843323dda649927cf6724f446f7716f5b75b24de9a99a79aed3b755d1d19c5b02531be3d739f0afb7b0165ab6f7b55ccebf19cdf560917a7d4ea81de7505fbad13c4754748d3e0a64cbf29c15533d6859a333aeaaa14b2525758f34eedeed8eaedbd31a4509420249ef4e6fde2b35f498254faf7187e71e76eca4d3faaa985aad2cc753b8f876edcb7dd37bf34afde981f1af78cbed853b6ea4137bde84bd1f8f4d4479f9bb6f655475f521bb))
(br 158
(pk 9 32 0xa84bb502771a3b1937a955e57a4b0f3ff339adf85a7e28f213e75b6eb1864ddd63f9c781a9f890ec47cddb788cc6ff6455d6c526fe991f7a05165f983affbc5e9835582862dd193e2bd70eb655792ac7d8d4c2d0ef656d988abe68e18cb891ee79c565834fc48cad88ffcd7a17a4856ff9afe3bcf70fa2a809f35e65d464b868a0108a16cf8d842af89ad4eb0cc3b2efaf893763c3e370ef1ea664afce83eafe34b3546f160f849571e463be0ce247bb3061f0a60f7437af9545e482d5f5f86e56d923f01bcf12299b91c93160b38a7424151409d15533918cd58375fb1deaabdd1c4154dea09af9ec13f4171eed0869b9bb561947835eeda553b7bdcf57c7e554241cdc00b88cf162105d9cc8d5ad351b8caa9dd34319e56f584593124bdcc9bd3c51f5b4cd7f0b259568dbe56d7cbf388331e861deb78660ef835e92dc361985afe7168b7cbf66bec9357de67bd5f619ce8980d10d34966b7e134e9e7e4325efbddaa756b1a747136cdc17546d7cf38c6d56d7e24c182849e53a8a38b1a1084e02fdc12a8663aa0e8e915be9f3caf43ef51547e388d115c50cc18b97)
(br 154
(pk 8 25 0x1bf1e695f1c893bd681bb17c8bc45371c35ebd88b7f15f05723a9ec2d7a2a5fa3a0522a3a2ac71d57b1efb05e98d9dbdb5904bc5262bee6acd8aadbddaafbda7cfb7a7dad5d4db7aadcbf0b0f6b2e4a8e4ea57c2bb6267831550176c7b12fb218f17ef16387c390a6fab0597e6fd5e9971c809fae7d35bcb91eabd2c23a8aa7ca6bf051f3795e9a47d8e932206fbaf5ab29c9956afb755b6387dec5e4955b14add3ebd3c95ffa165facc2358efb230fb49b829bf932fcb35343)
(br 166
(pk 9 29 0x12e36c59db8bac2c18bc47339b459d3fa57f2455c9bdeed6334fea8e2f339b56ede55956e8ea183799dc293cbb63cc9097e0a41c6459db8523f40a4c3fc9166dead2fd7a426da9bb167543e6c96fafe735655a5ed6d6e795987c7ea76e8a8c9b4bf60c8554cef656d5fc618ddb5b46d7fd8b7c54add5b25841554adbb2b73e63933cc1bd31f9f30dc3156c435bf4b97f8c17d6d44ab9264bb3061428e0e7db43de3d24baab62aab692511d43517be39e659930058592aa0a9f5fcec5237aaa9d1d4f97ba3d12b4a5c8d4d8ef7aacf6df1f8f3375995b05632675a43f237bc8916687bf379f36aec684d7f56c8629b1e5d1e8cafbd8a7a6db31cbafdc43b71d584eedf1529804c19ecc95a3e21a12be3f4ffa4af851bf2555c4d25faab1a83b9efa39fa50d8cf66f03bd1b31ada368a581d0773d4d1e1cd3f13d9e624ad4631d7dd95b3da5dcfc91bb5f3d91b485349b5f27bd2484434790cf886f2ab5eb9)
(br 182
(pk 8 19 0x568cf6f3ee172f52dcc87c0fa1b883e8fed864fc38cbbc4439d0cbb6fb563d6ac647e7913dd5ab9b787c865facc2cf1bf73cd84491b0f896e184dbf7a8ff2449fd298933891577bd653b8cee2a21b883fa7169f1911e71e78f83f12bf2b706568aba283e4359094b15f33c48a99d4ca6e2155f8bf161f6ad66db1901a9655e0dc30e2131b60c962f1c526ab57c869d3b90d876d)
(pk 9 33 0xf5e7efd8d086c390af57215ed6c43eb10c8e3f6c4e1973bf14949011c345378622656f2c5cc4fe4e69b46c46de7b06bf9c3df84c6df9607362c063656cb376c7533a4a12291cb7e6d2fc642dd6838fd2e3690d37e48e5e6abf7966bf13de763bd4662b7bf85670d1b01a55a5b68e61c85659fd1b49fc46404a8fc035fbaf73b121b77e13f91bf4336ce817bf01a47a731b61cd7eb68572e0f30efdfb88547c81149bcdfe4a8859adb9e671d592234b343069c3379e29737efa13f228b6814719c525f88da856c9759bc29514cc271b15438fc021189809bcc7ebfa1ebe2ce361673db4310ef173dfcfc4e79b7038a26fc4ec90236a8b012aef4afb8683852437501a21abf5b04ddd8d7ca1ce68e2138d9b5f5db5f89459e2f2041223516c4b1af9b68e8f569af9b63abb6c653849b6fdc75ba95f7709a3a04a842c8a36959730990e1b6cf9836351d151791b0915a4653eedacfbc323e57ce5d88d8aba51ca21356d8adcfafce865e20257b9cf3f3b6d7bc2636c3b15807157687d7e04b19197e32bdd4cec2e4cfa0bebf8dfb94dd9ddb108f1d56a72655b790fea9f0b29e1190faccc6c7530f9bd2e71bdad))))))
(br 154
(pk 8 28 0x1f89e655930e2a399f03c564c72157f09855dffcad464ba7d9c47f42b1e30627be37e37bd431c910aeb965fedf2b82eb96976c8c43efafe375bdea4c45f4173f4cbd7916e4356d15a5f51e2b95b835d5bdcf222ed4fa5854733ebf2b4bf0b115dbec94362eafe877f97e619f49e0c488d3efa728f3bafedf21834386e5beb22b9e4867cb5c8d4efb7a398f5fd09ab90ca752068891ab57a8f692c52650cda4828f658b4ab4a85cd145a18894f5d1d280eeff8573c8e63d26d2a7f422d7df1f54d2ed20f5b82b456b56962ff6f8881a99b0e0c480d1109a106e2c21fd5eb93ca5c756911c701727fedf21adcf2dd6b8aefab32f37d2642dfbb4b337ee6be6f8f822b92cda40d61a62cc7c8414379f57d52fbab)
(br 98
(pk 8 25 0x6961498e2dbf54c8fff24cae7d599ba645694e4df3bb68f373fc5261be4376d2866855f1a7fcb3c7556f31c8fadb395f4989056b95223cd5c4e1da2c26d8c9199c47da7fce9b4ffad93275625ccd3fe862368962b2af8510dfe57134deedbd01a85d8dee6721d756aa3a7464866db7c54f27b639c4fcd2ff1b849e455352be85a3a98aeed335c9542ab2afeb9b41198da7e3c6b4d11498e0d1b6ea76cdcfa8d9312976f926856e36add55be2bb88c952e42a421956b5e4c6d4d31e4a6bdcdbdd753e6dfff3fd26499fa1926b37a235bdc317f9ec4724df37bc93157ceafa74852f5b2c5da8dbce3)
(br 94
(pk 8 27 0x55b7414ed1b2fcfaa613c632ed04a31b48fe49f71259ae3e0f97b951f42a98ccb95b499aec054ca2009bdbafa870f9d97e32f9c96ee23617c87c03a6a1336c54eeed7a83c5ee64dc5faad54ee74c18b18dc37d00efbcc54dbf124e8b056b9daaa6aab548c752b6aadae9a963f38261c3713231b7e443da9987ebe27f0b758c269aa99d956454221f93ef69d6ad9e654c61e4621128fd6db5f2cafc7776d35533257e7432935363abeb2763e2ac7d2cab371145fbc6bcfde97ac64b5331e4a37914752e83bb60b5f9c55424ee42498529bb1dd9066f5654333bbb6769282a6aa90b1f9148427740f2a13ff)
(br 105
(pk 7 28 0x24c40ee6a5c2c7ab9bfe7db24bf0d388ea4d768b07b74f338a3c8dd63768b9eedb66da59f9c25f23ee8b0c931f30ad616710fbe77e67f95c54850fbe52509bbd356c41613a71fe26126690d356c5dcf23f15)
(pk 9 35 0xa6933b8dcde66aa88e74ed4ec2ab1d956c94eb09bc9a3f29d4c9b9e11b1e963ba71dd4ca840e7efe7be499bc5bb6da0c9bd0e789d8eadafa534373c96ab6f95c36ffbeb63da478326fab6d4b8ae15f1926c6f9f471b4dc87763464c590d8e53aa9a8f9fe19cde3d55c4b9a4c4c086169b1d4ed1c2ced778dcee92ff87a853791adf85ac921934e2c73380d0f6352e17be3a8dd77bde931c519dc7a6aed23fe91e3e2b6fb524b550b40bb69aa9dc3bd156da76c78deec483e2a5ba1198a1ac66c67e75b76cdec63f2ef12a6ffe73174490e1f595cc669a549528da6e07092964ea4c149664d154f68cf7a930d9a3b498aeedfe647fcee78a9263eda0feaed9afe47fc8873521ef4bd133ff7c0db256ce2bd30d55ae12f22aef4574fef7b19dd54248dc98dd356c41f298537bea5c571b1f7886a05f58d0af66ac3ceaf18671c66878d8c7e4a4cc9aa15d1ee230dec30ddccd53163f2e7a3dbe2605388b2a49bb06e554e537715dbe9ab09a326795e85f6965dbf39be8c103fce62a73b919e5dadf7ce6d5e8abb41a4d7f09a369a99b0e4784c1b83)))))))))
(br 120
(br 118
(br 135
(pk 7 29 0xb6225fe0ef94b8dd778ea82228e9b624816decbb49f46c6d1ceec7530b7a6bc9f1f2bdf64c1f3b899a4ef083757e958837bed9af4fe9b4101bb6f956bb4ec4fb96d630f83ea86e820f913747576c7347183c26af26d1b499)
(br 139
(pk 8 26 0x30854ed68e15d8db8b6d156c4493bbe57f05ef773c17db2649f6d1d2324d50d0aa286d172e112f0586f1b9ecadba5ce70556c0bf5540ad4d8d85c417b8cd405b35c46d815ad2646846dd1058a88d90bc84e2260797f38b1ae781a0ad76c5bdd3f88ec916de6ad950d7c92d2e473e21c960b6d5ff1d5b23533b6482cdc06764e705cfe0dc591c5e0b4505a9e31a4dd8ee2159b1ccd4142664199f79)
(br 115
(pk 0 0 0x0)
(br 143
(pk 9 31 0x17bb1dba168ba4b7bc8cdeed0b04c5e54da2aeb85a23946bc3ffa056bef72a8d4f5738ea57e9190affddc4472f399ef78eac6a6671919fa4c7bdcd20d27dce6e57b5c7e6b85191d724052f53190fc5b24cd266f72e288dee15a467a605b205c657a30bdbd847143ae553221cfc599a45604c8baec25542b21633b135deac6b279635755b9ec647fbf2988ad2cc48d3681b2ee1ad25924b16e754b9bb198f54e75d4b2142d31fe8599a333657a7c8415074fe6686f55d8750d55b7a8f38d06ade7396bdee4637cb8f3ae5896c56c8adbdcf69a4f8ab1a7956c14c2662db02a67610661b7186dd3ed8962d5ec96fa388dc3ab5cd3473c8357f1d8296cad17f71f9420b49f6d234b348561dbf350b1c361d604cef3bab4963e5abb8b44842c6a858b6b2c2f26afbe4b01c7973415169e29a9b4ee3f87233b2f02dbe735f3db9e6ed386b5886e6a468a1b7487ec7aa0bb70342f69ad9bf8d532dd9e27f6d635da6cc9a536776b817e2bada4abab4a7c67df6136918c95b9bc734e924d85a28d70b53c576e7d762ab8b4ac467855e0593a398e452c5f50ef5614dbde37495da4673bd8753796cd98a28d3d850b7bfafcb)
(pk 7 26 0xa6b71abdb978b6d5356d8ec93476526a3ed7aa59dd20ecc0ffdc6953eb9c009b8c6c132366158e572c8ae370bd105a738dd2e3ab1c26321e134a8dc073161ad5b71782df131d79dae971d47b738cbf45753b1aa8e1f85673c964f9578c9343563d32095cf2fa4b0b3b8df183e3660b2dbc28a0577a77994ce9fc1ec753634f384b71bcce915a441fbf)))))
(br 106
(br 174
(br 143
(pk 8 25 0x29ace651639ce0a154f9ce92fcaac2b1cb5d31574f9b5b16321ad815a3b3dd569f11449f32c66657c132a9f76aacba36916b415590a5f90abe2f2c5dac753cb1ef0aa7ea768af974ce57eb606b1b8e1795362846d9f29c4cab4fbf732c4a4bbf544bfbd4ef4068aa2485071d51e0aad975e492a0e3ab75bf592fd6ee2388b753e7ad6f7b1d7539d9c67059fc9fad02e598ea253d1cb176e13dea68cde56a7c9b27d5ff7b7c2ef6b7448eef345fef73795a132ef52b665928288d8933c782f2eaab419bd2e542f7aa095fbada4899eb7a63a10506e3a4b756a99641a468eb4aab9e19f758dea92825bc8da67cd21446a11bef47509bb1dadc27d9ddb7cf206891537bbda9b1d2e5b)
(pk 9 31 0x478cfbe592d8fc83ba5117851578ce9ad6429a9ce05cb3297e00d67d2e7a3a73a9b758d23ef55a429fcbf4d4754fbb20bde9fd3539d6ef6c702e32be5ebb9b47e2a7b69aa2ad8e3ab48bcda9b216c535adb0912beab9703f67769fddb1141d6e423ab1d4ea67b4d55f2fc552ec6de2cb86aac704e4d79d1ed14bb3a2335b8baa921124f90ac2ed2fc8225d0e77838d7f174bceaa2f6e98f84dee156eedaf8afd333aadbc55bbb1829d4b72ff480d02d7f2c63d539c8ef6f76e9bcbf162ab5f2ac2802d244ad954cf8cda5ba512d796ba94e6a425d5ece708b7846b4f9b28ee9719f7d8e5fbb4b6065f016730a05cf1e17d4adc67df9444687785f960bf0aa0c5d6ab96c7e75a36d3092c31d0b6ee33a297f49afc9f181e3f09b58d07b4ed56aa9aae73b1aa9173ebe1142ec49042f12422d88b75a26f49b0b3dcbf69791d8a66f8f4955ac72139d3fa5e08894f8d198c5e73c8021419bd1e8957adeedd82515482b08ea4615237caf5bdc9dedd17b9e7737f5f568285063fa605b76971))
(br 154
(pk 7 22 0xa7ab3b6fb754f4a4c54bf3976c764bb397b854d8152ff4765fa5c59a71cdf82a5dce1cf05d6b949aacefde751f74b753693379d92e1556245f872b716b2788e63c8da53fb2fdeedbe9ef0a39ab23dd93676e1adf128a25deac246df0c55616af857b25c93451e769212af88a352c5dadfaad6b37875765f92ee763c1)
(br 158
(pk 8 22 0xab6723cc8fa6f30a35559c642342a357fde3ea2bb31c8adf2730ef711aab692a6af8dc895415ce3d8cbc91e5f8a91b8824bf69276373f0ed1b91b1e8a2c2b18ce7e9f0fdd91e8d8e3abb48d955acee1fb1ddadf8eadef261d57e09a611aa372be1dcfd808b03ff7c79dbd554e76358d4d5a0a64763263df6fdf58e5912afaad58235f3f22b7d3e2454b168e6305711cd160bf50e1a4f26afd508b57b4113f38c782d5f5f9182c54fccc8648dbf57d56ad7bb68af89b46c7d93b918cd274830f723c62b59bce2095e73c8e3bf7abb4bf97)
(pk 9 32 0x55a0edd1d4debdd4df433ce5f39ce3a97edaa7963d97b8b3e594dff6cf232aaafe6f7137ccb198dd8edaf734dbcd9f47e3392358e25fd7eb2460bafa4c938f2aec4fae712eac16abf7956642fceaecbfbe7d20d1b33d8a9cefcbf388ca9be9bd658c6b4dcb8dafa274b8fc64ec5fa58c70ef41e1cd062bfcc5f9ee19e5b835f3e91b66c7ec67b649def73be584f7532dcbb46ddf93fbdc77f78b17e64563454f1213dacbb61634d5be773d2e167e692f6125ef45eebf530e5b52e788fc4eed9d416658c8cab76691fb9c0b2fd8c657ba9aa91b8d68ed54f6120a16c611d693912b9dba2b49c462abdf5aefa4aa752b77a66241dc3bf8d35bdf0eeb41708251e0ae7d881281dee1b88d8b8792c332a829cef7b7ebd9b31936c615a46f09ad0b2fe5cc639e15c4b10ce3a4cbf196a8a34cabf4c72e389d465adce771df9cf76f78b16fc48bdd3fb496f97e6f550ab884e258fa43a99ef1fdada1a0f1a1d020092d07689dcceaf944f66493a5cc96899d5faad22caf763aa8c97ec62c57f1b489181c9ddb68f9de6276eb19b6139e614762557de13559f91))))
(br 154
(pk 9 33 0x874bab6d16c4deb2d71fe0b277a2b9191b3df6a089cc91f075bded5ee4596037ceb27b76f1c2bd3b4734cb84d04d1d9cc76943953eb9cfa79d5f6b82dc94e82222768b6287151e70a15c147cec6c4eb2a2d27cf09f153b8f3a9f48ae46086fded32dcffe673b4bbe776d643e5fabe72b1ad1dcedf45725afef93957c1448e413267b057fb4584036bde91bc844ad1f6b8448df2f7b75db590958b2ce55f49d5996139ca5d7a146e55e90b2ff7cd89c964ae844122d89dc9646df3c8347d220356bd56ea60a133b33b5d2e162b8f637ebab426b97feba913fc5de81485c9275f1c82ef86b8afcfb2c735cea46b483c037956ad654698dc391b56801bd3d84dcf0ebbd43bbd735c15c992cd0aefabe438ac5e8ae970a3a89c8cf259069afa50e8a2b42a44ce13a56592453d81a76b12f)
(pk 9 34 0x58b499a0a469354c794e63d4926a9b2f9cee47ae4992df349b323b91bc8b1069521e61ab4b2e2099715c54892c55f2303039d913041849bd8eed6b9649c1354078919c637b1a9bb993f46681f0f265432ad57d640d4b963352be468413aa8eac9144ae3f3d8ddf58c64de199b2ae38130b1e54331b03585daafef89b638cf3dbf7a0ab35ae715902b2dae5763035756880f0b9326aef7a1de4de4713c89474c66f1de6a849361ed21d264e648ae8c0f630b035848c2ac6769a8baa86ac4b22c4498e65b7fc02c395645da5fa0507078ea575adf43abb550ae2e7c5fcbd693ee73babe46d711b880b871f6ec792fbe0fe48479938b5d2f0e261d5652e7731cbf0782aab89677b84e0f220fccfa95b25d15ec3f6ba5ce7338ea6f7d55a6389b11bbace35a3a8b08acf91343c79509bb1bf815be277911f569721c288f7c2d54f2739c446f416714214d2eeef7aa4796fe337ce2575fcab7b88909dabef9c66cf8918dad1175c1a0dcadabeaae21ffca4caa2276b119b0eeb55881c7341d339c0d01a1445a385a5cc887ab1f9c4c32c8973d1471d7ad47b6c1))))
(br 90
(br 174
(br 72
(br 146
(pk 7 26 0x132b5b64db14ea9c1faf216f9025449ff99e1c2b87d0c47ff9f8555ea75683ddae2178ab9d2ed8d3feab9719c49cec6c809956a72c6bf903986d107a945e2de1ffdf2d991b6242ed34a3d5f7a77091db125154b1afef502569af11c38aba66a75e87c876d52c99da52a18ea821f30c84ae07e77930909455dfb9cb199d0426612bb1ad0627ad766979)
(pk 9 45 0x2acab972be7455ad5d6a93c7d4f993bd8cdb32f6dfbb1cab8f2745bbe551f33886940bef078ce8ca72e37c2a1bb50f7a770159d3a8f55a0454ef261bac7ed83d92eb4d53fbb6f52e77ff20ac9b42d07a3d6e40eed40a9454eeff710fde49a29ceaca4cae6f12e8f219bd20aedd30d515be74d48c2acbfd3aed5588754ee7975909380ad242ed9c45d59556fbb6bcdeab079dd2e82ff5315138ae2497389e4de271f8aee459bd21dcaac24735e5b2751e6f7f83cee2715cda430fa4d661b415850f5ec69c9dc7286ab7f95f04c3da591f0490e7f15f1fa4bd2b89dd92676aa12ff30c456794b97882e35a15eeef44ec11f853294e2ba98bda676f78ffb78c76bce0af3aa253672d4b5677b27708bc76aae4762f408bac27b6fa0e72abfe3926a771c8241ffcb619dfeedbc0a0c7e896b672f50f9be5ca66f4be927554ed6655028f9a1d37ee6715c7544ad26f711bf020f5eb1a874d4eec2f32b))
(br 42
(br 158
(pk 7 23 0x24f19e45d6f89078d9df154b89c3e5eb390ee21690e7e5e87d84ae121a1a57bd13848fd779dd3559ff07eb43f28ab4845b3bc985b95825e4287bd31f9c41e873690cbf0f9ed357eef789c3c93b395e24c7266f89e749d51aa49b78ce4987e3d542584daed21bb2bc57b9d4dfebd932187c126f8f1755683b1c756fa5ce2794f)
(br 146
(pk 7 19 0x3b43b81c997a33c0d7f07a192684932f24db4776ed7857c68fcd93789778f9db5e9265ead8bac6abc6f1f8f16fba2f175f39bab375b19bc5995cfc936eafc6363caf43018a8da2ae42abf4e8df495353ba197b6ffe3e7ff0fbb07cfcf56e9baecc77bd9c9296356fdc1f8b78aa764f49f373966f7a0eb755b1c3dd357ee6f15c43db3d8b69d144ed7e244379)
(pk 9 25 0x29445ea6dc93556c605a76e21cd4abc26f1bd563f3cacc2aa62fd25e8baad1fb0a1cdeed76388f80b8c5a26eac1fcb33acc9886c6df2fcec533b5fa6a175c4ee2a0a426f5519c27498656bd723b19d0e3c9b65984ed8e431d4b3694ce3e4c0a5cea8abd4b36921a4d1e3f37f1bc86fd5596599ef5a424de2a6d499dd588dc7994de7b4d55526ab2fd5259ab4933be3151faf1391e768a90b95584b1cffd23b64295bb09152b9bcc7f92f47d2e2a40276ff6884bb6d8a66ed5690be49cbddf09decf25b1d9d81a3d8c934787b382a6a3b4249d9612f5546fd23e720e69de9bda51fbe2b8bd69050368afe2bb087d353b83e77af4337c8502c22b9be2d269bceda5256932b19de458b68bc1f499b4de68ed253775e4d15c7bdf17f6449bb8f1bf4cde4d768bc851ee4d2f23bc91d87ce55565be633a62b9e428f64aef6972c4d7bccba654aad276c936b09f9db24d9cda2bb4ac9d89b50a63f219e5fe59ef8c74e5697f50949b498db5f231cad4cae63ada3d5a279d)))
(br 62
(br 106
(pk 8 27 0x59368ed06b516d8ddaaace49b1c1776cd5227806d5d52dd739a9b1c9bb1d925567209ec6d376b71d894bb1afcc272615fd902a0bc9731747e693b5fccc82d0654737a04d67d5a3b1a2d9f341690fd7e412a79769dc277c6176a7594b8ba71633930afdbeab5eb782de9ef9cb457e75e9415582855dd2633acbb68e3b393871e59876d2dced8ba6d14356b1fe34ee8716da4872c565fb9f99663ab1a6a9fdd8eec6a996b2682bd4f2fc59a196a76eaca832c3bb2fd8e59a9e59a65c135363aa6341711f)
(pk 8 31 0x49ac8bdb539175f2ab5fd844e5a95c43ff76ad1cf69e4edc6218f9dc17a1bfcde5fa4d8d5a5463b537bfc5fbe09dcaeaeda9556ff7697ead6eaf5bef537cb8c36d07dbe21c7e3cdeb53b7566d7697e933cc11bf058ef4eea7333b4b2cc05d6790a6f2fcedda2a273930cdaf9c5f364d816f4c05fe27568bc6787aa7bc276f9bf1eb2790ab77f9355ad33a21bacc04deff69393b1780cfcb318dba6f1d5d64ee216e43dd2ff49e689d751fa75651e6eaccca671d4e737eace47139559524c7cf6edb1869bd5fe945d6130c930f990e94b33781afdda449b707818867e21a88c30e5e301272ff351061e3c03776346721e3da47cdd5fbb3ca78826d933b1db79c8aed069738b7c2bce89))
(br 12
(br 158
(pk 7 30 0x2891a9a4a3f6fbb6f55e90ca98f7585a71df3ba5c357bc3e4e956325d199c718713848fd5a6d07d2baf0a93b5e432676d2eff64bac5b4d5fb99caf3f15ce25493a185067c22526bf2bd8d7a95bc80623dfb74cf693093cbf77bc7e7107c9c7751aa49b1b782d16b5f1e2b90dd8251f764dda3c5741dfeab151da117486ed87c6fbd6fa5ce2794f)
(br 146
(pk 8 26 0x14e3a83db32940ff983f7487bd288b627578da03ad03493b99262dbb8864ce4ffc49acd3b0f691875421b3a7369184a42771794fbade5e9dcca53b7ab6034f39f9bba2e92684d0d878f2bcbda7478af8d24c57478f8d1e4d7e179bd52375bd6afdcf38ae1aab66176edcbf216313a9b55c491d45d53890ec775a8f934bbfcad4254de98df9cbdd88db3a126eebdb9b41d7b7c3e6de8195e1fc9a5dfe9d01b7e9c66c394a3e5690ce5be1f2a21b7f90740c99453329deb0388775478e48d7b7330afdb317e72da52c94df393bec4b39b418ad68da7649ee8f9fe8f56fcffcc18726ee01e35f38ae5f8fc8f729db52f477af16c4e2f2f40c67ad10d08342fd5b018ab3a3c4eed235ef537f90b7ce44e93fc4ef27b)
(br 136
(pk 6 25 0x42464acca515cccf4d1e4d55966c2c74c2907995ef67baad1ec2d064d5ceb6ff2e6e2498900b4e56572951fa428cada0c490a51fc350e02dab685fda8045eda8344ead)
(br 134
(pk 8 21 0x768f29ef8128fdebe74ad924d07d8ea9b13b529e4868c0592de2b848a88421a0abec6f4c995cfc4a537951d974af6faf5ec959ec252c45701803791396375d97eab1159bd8e3a87dda2a12aac347e5926e3da4add320e3faa49890c3416f565d8eda50d9caf18ebce5a4df4dda760f9dc5508fc2a674315cf2f9d4a1261e8302fd8ebd3ddec573937b49d9f34afa92101935b41abbe733528310d23cb30d8ad0c255233555e4da3f6832f)
(pk 8 27 0x2b6510ba5eed2ec73dbb55454ca211090c2bb455c8ec7c72de25cbd4c3e7b15d6602ff9477c7e21a5c9ab91fe90fcdef255aaa9a1c5e973b3fd2e4d1facaadbe316ee555352addb38a6e49ae91fb8867391cbc9da5773596f87c468f11bc936a6edaaa1deaf7acafc77266d150f8e77e66068ecca3b72c9552c91a98ab8cf8ddb29bb3bb7d922472861f0478d737a5e8edbdb99187eacd2126379596f99ecf70faf5c423ab63b09c58d95a1c76735a6833b3fad9be7723c27082b248c6f85ab152ac7c713f29a6def7ab2c06b28f5582b681fc6b331a3d53266fb7bdd789c607271d7d4dee1a7cdbab2d88ceed76d5627fe68f212fc3e99ab4bd95bb151cb28e61c775e598497a95ef85f2e2189decf25b)))))
(br 146
(pk 8 29 0xb7d0d8f77266f3d89c5b2b78eff39d2523c57ed88f36bb6e83d844e2d9ecdec7598a62be86879f489cde5be39efb403df31ddb4255879d6e2bbb1f3b4bd765d0a6dd39e3d656e1f15cdf26273d9a7fd8e7e76cb9a43edf21639d4937f951667f80cda5891af56e59806872bb4bb00c9c1e1f41d8e33c78ee5b6f8a9ed0c15e4d7b8cff710d9e9432f61ce76c45b594d52eab37a98aead5795f6e773db1b91662d9bbfedf1dd795ee297196749d27153dacafcd23435d879d9d562b8f36f6393139edbe24bd79)
(br 136
(pk 6 21 0x770aaf36c753bbde126d56d0ac9950e4d30a1ccbb75ebdeeb5496b64013684abd5b9b2d63c6d61a56c4ca2272941a2ce3ad)
(pk 9 24 0x1dd3015a7fc3568b7cf2aa858e56f08a9ff0e3f2ad92887e43857cb639c6dcdf9772218b40aaad267019c9d96f64c35a47561c6e6792fd0e6d5fc55be3f0fe35fccd7f7aaa99dbe09052310ccdc87c95d58e2da3933a4c86d2ab763390e3c777a39ad18895b9b2069c69ac90b185228a1a3c2b334ac9bdf11bc9778f9b57a4ad7b563bad01a1866a239b977f01a5c8e56a92febf36886f421b1e63bcab5cd6dda258ce2f78e6c85a8f2cd5814e37a2343368d1d1afc55634ad7f56ccd1543acb3bd54e4c6dad2b47cc6b3256de233f7baf14c3faba4cbf1d655ef48f5ea4f6238945d6241f2fca8bf49aaa04f66375de8adf88fced0e26271c34ff2e94ade1755eced5c3543b242479ddb1c7686df139e4b6077af8f6719dece4f78926f1cbd3b3902b21d507f0816c88f7721b1892788aeb2c2123bb0bb03319bd08ab7ab21fdf04a9a94bf0980cafaa54b2999bda585e454a6c2a565fb1ce493aa3f3b26f819a698ae4d34b782ba3e7e2ec23933b15ce44e5815a58cde7e10d02b6db5)))))))
(br 186
(br 134
(br 42
(br 135
(pk 6 23 0x1f455cdf5414ced1cca3df262ebb6bcd1ca962123d8eede645ed5371bcedfac68bad999d352c414266c034aec97a841f0f3496cbd725eac828b7be5ea797aec57)
(br 159
(pk 7 17 0x4e8b1164af7c8507616ea3d7a0bd2725deecaf15fa45866562dac9ec8457d45564ca1a85dfa7d9d27744af76c674d920195d0c1747c959515c5e9d3f17a588b192fe86426d1da3477641f634fcebc8f9d10c574ac62219787bfb564cb22f1549b7ce5e42b89)
(pk 9 33 0x53931ac58865e7d792fcc264ce04afa9d15b70128b6d82f74a633df6bd0d4f2c992b088ac5e4d5d5f77c032ea92adc58df1cc72bddd6c46a9a112baf5697e6d016671cc2de8383c6f7aac4589b95e755b8bc03b261dd19de64cc295a6abbc55ba6d99d6eed596f8f87b5ee6d88ac3141d2b63ab74ced9b3a68133be726ab5a2f91791b58acb7c6e6af2bfa426ea36ec1886fbf3a0db262d3a9e7e2958d1695909e69b6fb6fab61fce90c3a957d2b94dbe7929955956af55b4d4bf72533299c6ef56fdba6d8ae722a327973bee4a16b7e6d99e189f37ee127f6afa83c57fdada251b93dba2be5683b669aab64f6f2b486570874c7cba99f7a178fb571edc95bc8575573902a64f5f886ec5ba4ddc7e8129a78db2b82f7795867d33e3f4583f76840bc6957e8fdc87261aa332b36ab661d2e907c5731a0334add5aee4cc77cd4edb9d5b41dbe79151db9592d8867bc862cd26564f23bb9ce57a2d8da2dbb2f7263cb73b1905d51790955ce7b59479a5ccd8fb263732b49559d355ba3c9edd16dbea62b9d9c89)))
(br 62
(pk 9 28 0x2b410d04345e494d9424f2a9af2c53a634bf3cd930d28656490d2c4f29d3907952f53cc257021b857bbde650059eeb9bec5d157431dc86ed649945727b158ab84fce1abb2d7efcfc4c302ccf21a618cfa9386da5e9b4e187b8f38fdabaa63c060ab697f13681a741f36b0ced5cef41fdf0c29b6ccce5886a729d15817da69dc4350cf790cb75fafe531f0d4a78e2cc09fb471b63c6d3de7f84301811673997f5a6070c43e720aab0927ba6d9e7dbd2b4158d1bcc3ef47f39887b30aafcdf0b8106acabd0900d78b16341f00d7eb5b69949e9d15d5213f3e837ce775fc3ead166681f8b4302fdf269996b8faf2c41747d8edd499912755bcaf6eb1df39c37e9e68f780b7e6e3d6af68c301ef8931564ebcfcded1338cb7f24932b927521b40cdb1ddbc3ebf3d594032ad7d5926e700e6cab7d64de855c8495a9e797b2f55e7710f08868aeed54a955a02d33b7abb58ed32653218f9ef790ea69b75f926d31e5adce49b78edc8144887f3806c31bc3f565b)
(br 12
(br 135
(pk 6 26 0x17a234c32c58e2dc9b24de370bcff69d785ac7174b153815b252baa0569329b2780c1e5ee136684422564b2e48caf5eef8da572abb)
(br 159
(pk 9 23 0xbef45e6dc6908aead294547c21a55ecac57b680df394f63be57ab4ca1f0fe562f21150564acc6a191909f3168bdea4a63f29953b15c5e438acad0fdb5860f731a7e7b4ebb6a6ad99466fda6ca977262563101ad7ab86a362937ce03b59e0246c36830be7433527c8f93a03ad24db4775e548ec637a3e6adbec8c572b43c3e9593ffd3ed3393b3199ddee37492bc487ed223930c5e44fef50b69a4ddb1d592189f332bec1e9b3933a2509aa14ef6565e81ab552931f5dbdec9568a8ae1693abda96f8fdea3dd655e078ae931f0fcc0ef61691b49d93b7a6523cf73672338f854571f99d7a2ca67b4fc5c80b242c7e55df617bec3e17cac2ede919d8f7c68c34ad3aaf6cf572bc49a4f5a6ed8629b0785a894e426a98d39557914192649d7965f32b24e3ca65b2bc2c5a724add9f55e5899d5a1fbd31a8c673d818da0b9590ef952325e05fbde479128d)
(pk 9 28 0x15ab21d90db6bcc732d1c932f4ac18956e9195a5711a844990cec56aa748464dc9e792b5c8ad16908aea6b2d5ca521958da9359af341e34930f82b1dd5ebf06243762c32703abded8d3b278197e2aa61ef8daaf1ce7754cd6c493362ed0c4d9d10c0cd077a0fe4de4933b49594794f2990dc95a3f3b2680e561793d1803932b8ec86c7539c9e46f2b96c3bb75e9b60f0f91aa42d6fb1ce4e716c57235f4932a8442f9178abb62d06154f727e35e27bb29925b1ddeab4da3b2b9348695ead298a90886cac5fe393d3a5f8bc994066e753418b6a63503fa6866f593caf4cac94990919ce771e36855cab9b741d78dac30d5ab962a91746dc686237d0621a76f9d3539279f877679d2b4ae2fc5b5a0c3f4a3b2be3d191ef22de7e2ad936f4bf1958c6c9828e2bf1a6f2d88c931fbb39420fa999ce6a895eae6d30db154ef91e0617b818aea72dc7eadc9a56a92f61aa54a2eb668f3638d29b693c84f34a6061f56806af9594c86437a7a96cde73886ec573910f7caaf2ddfba43cb976c5443760baa7bccac92b2f11b0cd276aa067b9b31cde2a7b47adc9eb2dd6f8b62ba99c9d89)))
(pk 9 34 0x5d4624d0506f79dbef01043726430799e79bf8ba05465ffe5fcd332cfce7ca111b86df2c8d41a8189476993393b6fd49783fb5efcb35a5f87e3e0d6ad5ebd2ab083f21b86bc84ec16d65f8eae9b5cc6cecd293c420c6bdbf3a086b3d5fb118486b575cc854a4f2bf622c8130156d28e791570d0ee434559ab98cda52795fb1ba8cfff10cf19f848686ac565795e3fc22eeae2ae0ba50fff30158587821f7a6efede5d6a41f1d5d7ff7aa66640aabed922b99486ed5ccbfccf3ddf207d8421b2ba54e857626c6beb4b242c32c87c862af1e2118605c572627a1978468d40c2ae95886ea76fe616928cdb9977d2ac94b5af91f9a55f620d573a92a53a0a95abd5b4946f790c4ada4a0abfd56facbe715a3c077b3f1181c658e7e7bceab29b2b24adfbcbce6ed49e4c91fc792b1691e6e6f2fcb5b9c3f578aa9b15bde6399e2c0ac17f45e5f9e456cfcde7cdfbbed64ce79077862129ce0a01e4994bcedf54d5303aa43f0a5fb92a495d5cd93caa0a0957fbd7b26a61a3c8d00aed66193c43d32624dd9e691a0e2b87d25536f1dd7e57a4eac0b6461bc83de70a2ca94d56e40ad26fdf2d8d3ef01b246e9b569ed1edd2316c790ab759559569e2b85b7657b96fa989))))
(br 118
(br 42
(pk 8 24 0x3b4582b44867b33c6c5c7e955e4c57be33ebcfa16df811c7ecb349a6c0a3e64fe92ce235bf9ab4abaf127542d2ccddbe430bbd07ef69b3221762cdec39f6872dc3bddecd9db3c5b6ae4a0c27f1588b138b74f99db1bfcd5a52ec47e2a9a97ae182e9ea7ce6e7b55d29c3b7296f604876c5730c5360f38615ef46e21adfb17a8457e4876f0ee33ef45b43d29edf27ce193297449b6fbe55a67fc7fdba1d364d99498fd7a5e363f61bb47613c57b4a2e837b743593797a84d8ac8ab86154d99569b324a67b432bdf9087e42aef351bfb1363858ace18ba06ae63f9e1d5ebc7cadf576c5f69b055d50e3130a1d64bdc8ecf99b1f6317caf4dd0efa2f9d)
(br 22
(br 141
(pk 6 14 0x3f550537749acc71bb3c67059b994f99bdf631154e5859ef61f863731a59e64dc571cd301a5c750f887494da7edf47fe9c26fad95b2f02885cacb1cde16fabdf9)
(pk 9 27 0x3b4810aba1fab725b74ceb2760a592bdea5da5ab83e64b254b21f58919545526330e2b4d29342ecca2a676f8b7ad8d7f610d30dfa3256d9e215956e6cc2b3f26f9db7af97d2950c5487fc6742a9b2f14feda4b6160b3860b3f258bdba232de947653d21787fc4569877ffc47bd1c0ad6454c8ecb60b3b6168e032e82d09ddbaef7d8ee0e5982fb5a20f1f96ed2ed7716e868c9332210562f258645d2a21dfb582ba5565acba4b0be1c873f10d665fc7766a0b5b8bdbff4ed8eafa3f3e70fe4f496619462cf7dbced0b3bd5ff17b5b7f30c4b332b476f99c7e2cd3a6e46558569275d9abe11a39d90d590d5cd362d85d79a556d1d2eff152d6b2797fa15b8f500b7eba935a66cd26525109f8bceec554215f7c297b5a2778fc148d7d9956b61a0f70fead30846aa6df4d40ac2d1f9ac21a3f70d160fd0f7e237b0d5e8c24bd2f910d5954a8019b2a8517b9fd6c9f88b2f6b48768eaf2bd0af43f9a85a6b18879814dabcca46a6788aedd4b9ce210adf190b7b2ef29952f2bd756f9ce873d82ab6a51795e8d2db9))
(br 135
(pk 7 35 0x66b620310b62eeb70d4e5844952a9eabfcfa152e0f025386a6c66976e8ba0a066715c377659deb4b572c5fcc64174859df6469bd38624b441e97391ba76b44b212a49c38ee5b177e12950b1a2d8cef59be885d97b5a3e0fdfcb2a6fa7659b4aa9f71ce1b4585abb1a588b7f246ed)
(pk 9 34 0x619aabd8d593b83d7f5ebde0fd9dede0561c4dcee3a99592fb2c49abddf569f254af5ea969b908472a6bf9b9adfcd5e3cef4f615ad1c7e459bf0e218195fda0b6380cc8ae30800a156b93787df7556ec6aef07b66973c81e547264396f5b8b1cf6e92a94abd259ddcab40633bcabb43fa38e5658d0b150adad7af92f04ba73aac8a98e65ef26aacd8aa73a536e703d558d3e6c80fd2e4d3eaf7872841e5734978c8531af7a6cb61785f654a17de979c965116d4c5756bb5d80c74995ba6c5b634f22f23415196630cd7b641e462dd5a1fa194d1986d2887be9a99a40e2955bbf130d2aed5c640f2a8757b3bc5ef99d2e6af297622a8717c980ee0786dc5b5f88ae21a1de94e2c75de1fdac76720b74a572683c2bbb9ea7e9db742056b2ad2961c42812a0180af7ff9984860d50c98a5499c50fc9ab8ba1740cbd9de1360b677d7349ab41e770ae8e61056bfbe4032f7699081df498c993036cc96b2ad29509ab90b0d9f8a5d5ca855c3677be57f39b7f10d285dd2679591f962d9a1dfcdabad62a6c587e4bd438aa7528e73bc352cc65ce6b5be4bc495fddb3516b422bb7cb31f8dcee877d63443035a2df3c5f58dc2d1c5e6f11b26ad76a3ff))))
(br 146
(pk 9 29 0x456678fd7531b730d43dc8d930deac81db11b61dbe7230d7e232b92d346d96633a991bfce4e724dd8cf36a348467e934b88daee33aea189f82caa693b0e33c599742c067b5289d758da1823359bc3dd34b3bd0ec67e94944d3f0d702a53ba18dab70d6969aafe9d3b7f3372e6bf438aff3805be27eba9f36deb7c8b301e92ad835781634550c8de2b6f908404d3fcd7f67b99e1d55651bd1bc2e1d3419de4ed0fe702f9315395597e717ce434a3d4b0cd331576ae38bd98ad8654ff31bbe6ab63db6b623d81bcc3dc996c3f2ccf34d4eea55d4e19c4c3691f007853a711d8b2ad66ad9c83c76818ed87ff2bb1a0fbb918fc2479c55f66d21191568753c73b6868ada4ba48462532ab22682ea4fc764217753435ecfdcec79c7b8877cdfb341a344624ba96ce700c466f6d0fbec095d83f64030f95c1b5864330c749a4b6b30cef87369736190d38d13bb3bcc20ac571b264bad)
(pk 9 28 0x1f69418aa86f36976c0a0e163cd099e8f7bd2e930904acc1a036ac2ab99c34cc8682ce4ee435a36967be1e633beb4ab9bf67de8bf1798f9b7f4b9e29b7901abd4b186a9ce556f231671e3f194d955e42416bf11b97b07b4306887bf2cd564e028e5e805c35bafafb56c5e462737908051c59948d93b75f6e1afa7f9785f5b10d09dcde0602bc892f50e277d7d90ab60866065ee1b7510dc8dfff2b84e540b009199cca760049dba12fb56dc357e0341417a51edf3081af232ccc8db4cb80d59b86af6bc3c89c2886157bd76918a8865f4c0acf4398daf33827fb1e635c85712169bc17365fbd8a6af3a962673bb1a0330cde01e91f7fd0f26f93d85757852f5c8a90d6aacb63d87b31b5e4eed15c27d2028eed7a6f2dbacbf190afc9c5543d9bb3c6b7ce618766f5a3e4d))))
(br 192
(br 134
(br 159
(pk 8 19 0x156df83e43ad926d9e4b45be7909fb2cb41d68a7647d92422d994d5e568d3b9db1a4af66636a4fb61793ed18478d43af14c4316426530bc9197bd78bd2b15c6211e7e63458cbeebc95a315dbeb5ab4e7821924c3e6ff758e99db8f23df48e0a74910c58855b196bd1e4679ab4623efd5f4ce162d34fbc1704f7bbbd24d2b3de4337efb0ba6837a21c6cf2f939e5e54909184e48a9be9591bab8437a2b4a04e4bcd29493e795cbdad9d)
(pk 9 36 0x5ea4d2516613f07f273a5f9c87e572f6b416062562df69cc0ed8ba63fdf9bf32755d5ef7d37d791980ab63b981e3ed657e331ceeaa48fb70f5335e3e9abb55a2181a562b876998f6f0269f262f21ad8938f0f80d5a958ae279790dd45efbf15ecf3637bc8005e64301bd52b6922bc94591efddbf3f26c4f3c9ca562d343baf536743671e794326adc5756b7dda6f4e89b27f748647e4ae757a2f41c73f5651ead980e481f8cd6da42d3341d1f5e6026f56935da17f3f4f3283cee46ae62f9315b2ea757f34ccca1ee8dbed791bab95f52a52b6067ade8ca0054cebbf15f265f8bc177a60267c913c939d2bbb2b6d26f3014787d645443722f4acd2f25b023749256f798fd3c1efbf19e6cd25b0eb922ae73748d53a4cf242634aefa1f648653c9a5facb18b6634aadcdeed9cff60ee24d3769db84de72465883fbe4d15f4b244952b6fe92d9dbb62ab2435612b32c61ffbce7af76cedbeab7da748477f45716e088326d249a79809d9273a499547b7caf722ba989))
(br 154
(pk 8 25 0x2bf641163e4f6f84bfc0d212fce4ab6fcc693d7e17e9f041f9739af02e4c0f482bde2aa6c739cdfacc240b5641df2bc1a977f9ba760f3b89c55fe165987d7e72498183e86d64d9c8aa3c06fb7f90aac15e682c602ca41034472309c2ebf1a973cd09ce7ec67ad8553c79a350c4687d8d2b90eaf00d049e0d7924d92036f0f214bc160ab72f73ec15c87cadd788e934124c3e7dd7d594d0c6f739e4ffd32b)
(br 98
(pk 7 28 0xf379438fc54863c292cd6457637c98d37c998de479be46b15fe6fb24ddd4b3dc5cdf63f157aa51d8c8c2ea674cf126edf581d356832a7490390fab90f8d213ecab9e2606a7a69cd55054db255b)
(br 100
(pk 0 0 0x0)
(br 158
(pk 8 39 0x761f32078b56848ae9fd9d51cf8b1997b88e6f53bde89417feadb19b6ed9fff52e4b73d076f90c4b46631249c79f51eed3c57c9a1107af793f550fcf2972195b629d7daf41935757b6fb24c499c794f15d2e5798e74c9db27a7487ea769f9b08c8edd533ceb7c8c57494e73ca5c7f2b24d751603eed32faf5ab8f3a877937a83ddb4ad8c93765ad1e869fc6443fe7bd8d568b234b8ed90cec2d3baac96477aad137f68795a4cae1cea223acef8237df1e763e2f5f667fb54f27bdfe47a19f8f264c7890a539a755e420d63e2d5aed10d7e1d5e4e73ebb279cf3cff848aeab27)
(pk 8 30 0x7c544d153d45a3d85647ca6acd7555c99c356c1d8f8b5c39ddf4591d7aadfe2b83e54ed7fbd575339d8ee7cfe68b02dbec9a4482cc8e787f48f3953675726231d8a8fa69025896616b21f9471a6bc57593bc695e4f5a9edf0feb42454bddef0fe9add8e4ddb594e89d1e2b8774f034241e73afec62bacff8eadf4baace509e4058631b059dafe4b6348df62a13b9b9e6789d4a70dbe429ead9cd430ab3b871f034eb3af4a36727677037b5be8f2113c00bf7378c9aaf8ef234316e9cb491af4b188d7637b9cc3db7da68b5accfa6737bece46bd2764baf29a575bbd554d82b25bf))))))
(br 180
(br 146
(br 158
(pk 8 28 0x12618bac6df9d355fcee21b19b656e9d792cfa8cafed3fdce7c8f729bfeb55a2cb133bf739d648ced6b47bad1b09a9d861de4ca8edad2b82f7cfaad4203c59db78de3b7bc3dd8f4c7d2e0f395f8e2b9e2a793154bafca6750ce772624f747c53c9b18ea468b30f6926de61062eec6a7258eb8e6146538f07e21ffdc163a9bd528f187db022fe5ca636a1ef926498b0f83ca854ae6414bfd8c85fb9857e2ba9d1e976f890cb186292a0e67909cee7bc83e0b4371)
(br 155
(pk 8 34 0x19e654cc057373d754e8bfad8db6535697d41da2bf98d2f217fa1945d6873b89a038d897526f1391ab433da128f2d4ee40907a6edb746db733987d458d934fee408b18b1aa447b38909aeead46237e8da23138715bad23594790aa56b39f0ecc4c355060321d28466ebf90d0e0321fe45e6195b731ee7399b55a5ff594a7717ab6365ab7c988dd79869a9099e6695b64b26e4b4790d8d1f)
(pk 9 35 0x125fdddaa737a0e2f24fb6f78625159180afd3fadd6697091269995b4a46d0d10f0accb2da3a980a7f4b99d6ecf5471f34d6ad8de1f6b4dd855b1909c9e38647c4e2fd0e2f019b74c67639d1275a54192feb62f7ee6f39df43e928ded45984b1b1a5fac9bd85be2a0379213e89b261f6fb763c4d31d0c6034d2e2a271b9bc87fc5fbfcf2e23d44cb9ff847531acad32371ec335aa2928659e132a3fee07937d459ad1889bd67fb083d8e35dbc99ea611adeb26278d9ea2399e2f69219adba8f646c0c4e2a8d1ec541ee795a4d3da6aba867df2610fded26f598f0cefbb44d421933c6b37ab6ded40319ef618a75f392d5231de6b76dea71234f356e9a2775b386ef9d5293759446b09934618ad6b1c7c0cef646a7f6fadd9e2d66f51c2bea46d459ee1ef1ee66484679ac2bda49d6baebc338a303264b7bc3e771d47b578d64b1d61c6f46b7cb52a5ab4a4d0cc7eb2b50e9a5793674219ae9a5ca924dec57fd7e2eafa7891dea76f8eaf56d00c7b9c4a72964ff72115c314cc4e6fc6366f601a6bc8b0f9c266e066910384c34ccee6d03097691b1a689a54437b3fc7e22ba997e8756b9)))
(br 134
(br 136
(pk 8 29 0x1988b07b4ad6773c64c857e2c35dea7259546f5e57d32bdbf1e4986e862af28eda18d43af64974c5657b6b7c39ba0d0c5730dc208e8643443133e72f0bc0b6d934d3093f121a55d4c34474a3857312bc54154b33295840261f93314d2664da6131f2d3eadd2c528e23ad65f2b375077ee124b33908dd5ec747a31a25f8e1af1507b7c5730af71748d3308684ddb4a73cbcd06da557994c5a553a92b3df4d9c37fed937299924d8f1c76bf3e8902c7d6cfa16d246f20869556566dad)
(br 98
(pk 1 0 0x1cf)
(br 125
(pk 1 0 0x41)
(br 121
(pk 5 10 0x1bf54ca0b4803998f6e73c2822c84838ddbaf59)
(pk 9 31 0x43368b14e4c8deae3e838ea2eb750cdedf76b6629cc5b688ac6d7eedf077efc24f75beed1642d99bc02002871e7382cc6a1850aaa75ef26bf8e1ace23b75bf614314c5f3cc76db7d07479ceed19c29756ff4910d0c10de6d4116433f907378eac747d6ca655376f94eb6d9e90061d64d8d23bf1dbf3788ac931f6ea3c84dd0b9247a31abcad92c6c69bd5b412347bb16ba731d52b411abbdb7ef56e963a1a22b41cdb6cc17fb89606420fbf76eab484db41c751159badd3fa3ce73242956b6465bbbf78775593411f59dba42935b8bdcddbf42b6305fbd0d5b6f8b5d5c930a57da7392b760b6156b7d0736ce73b58926771fdb07c1f6e9677da52629fbd9246e1160b76ad2adcd0701755b4e736daba0eadafe76d2c98117bb25554d5b21b4cfe46bf118902d554e3df4d2cab926d8facb1a3be383e177573f3739ab4e1a66b9b9eb26aee7302b5dea736d3373d660e13deaac699dea2eb45b3649dc2bb404a3a8b5f8da0649a33b31c3bfa905eabfbf32779847ca7c62e8b230f3c2ed0cc932406bfdf0bdc6e87a47886e47ab84bdf3c79e433b69635733b886c0d8656596cdbed2b7769d91a0bc6c799af)))))
(pk 9 37 0x174c38d549c393a04d65ff0edf37d86b7456e1d0d267f993b0e44b170e933b6e8cae60f76fd4d23ed1c8c72b9abd26463384843b33c1c9dffb99deb8dba3a9c4169f111fe954a55eec34b11268748ee66970d62c8c6135ff8cce865c3164afc8858ce5a2c5676f92c48d643e0349d6cac00b01276ea4ee8317e241f66a3c4e3de6d1683bd5ba555fbeb1d5a2b9b69319ee5fe73b1919924e12f66e08694cf7c919e51b56cda430f91b8f2fc24e4dcf6c6a627301df86e22b301335a0da4068d849b51e2715c3ead532fced663cc64289a85a764349caca9150f95365d61ae5638f688f4b46ad10cae765cd7e0cffbc9a0d1e9583e272656ae6764f0e10e3dba73b19bce2373b193daaa9c764e5f986429309eb5b42433d50cff7c7871277b73ce6a0e1db494b15ee2391a83b74de738ead985adfb89bb7c43973de840b2649d6919ef12ed1542e8661b9d400a1afc977f37923dd854d5c2bb52f2b05df79193bd3fa66df33aaacbb4dec676ad3c97e934accd7c10a67c8b23e4c4b46aa767bd9e09e53a130e72c92cda484066d3014d0c8e5ecb30b5d592668d6bf927f270c064d2f)))
(pk 9 32 0x5959a96567963233b7be2b97e93155e82ffcb330af6c97ac3730936b41be5fccaf49d69ec3e0ea3ed2c6d598d26e36cc455bef93fef44c4356939b956151e06e06dfbd4782646dfeb2773b69201028eadafe86462b6d657ac851f092d72649875732b2360fcba4eac0bf7a984a6c6ebd63bd5ec6fff84abd2646219387d6636686155faf55612ff17f5a55c9886ffad918e6578d1c82b091b277cab646f2338cf1e6997558552edf3d9e42ff896c99aacb35ea686d9b3da3d7aff15c9a5373c1ebd3db24574fe4d36d1ec6ad7f8b0d615c40ae866d4789dc43ef7a99d858b5a30b5489c576f825c473a764c16f24ea9990fa3c191fab23ce37a75299d99d073dbd58c1de3895d2e797fd6cc22710c43b591b938f7d8f7d355de84e57298466337fcadad7988ce13e324caf8ccf913af66a16886fb7637d8e0e677a858aec683dd9e0f4d57313ab674517d8931ac84b885b739e42c1)))))
(br 192
(br 60
(br 106
(br 118
(pk 7 22 0x18ecf3299cafdce1c2fd7591a61d8e3a966512d93fb8b1a6c2d8b35e74878239179f6ace2179616e6b731ae1d561f15d2aa0a05d74d864079e83a6c2c88e72c06e0732d9f4c4655a98296cc71f17b2d3ac334dbe585af2621f5c7eab036f845047e9b7d0b6593d088e41b5)
(br 158
(pk 7 24 0x43f6a1c75153b9bd7f4081a73de48cbf3b4988c8f12932fcde3a9dbc75c43c09570f25ff3c3f3535d8e23aaf620ff19f10b4defb11df4756e87deac716d56770710e3dce2cf09dce49b628456cfd26239f17db08b623f5c7576df0fbe8c859e53c73f5c0d6399e7c44743)
(br 166
(pk 8 27 0x4de3afeb2aa768406f6eb8156256d7e3b2ae607d8a36789bdd66239ef3aac435f6998fc6ba1e4c144ffb389caaa6a23427d8498402fdd5b1743f466bcf9aee493b511dd873aef226b0e2c8721d19cafdf473beabe78e71eff5f688485c3a0406c0e8e881af8bdbcee068abb4f24cd095fdf1f9cf434f95f638ddb5eb9bcc67f6794f80dc0e43a19dd9686c1d4b77537d7e57d6b10e257e3bd23f2bf1e01cf806866bc9926856a498e789d3195d58edf0b7d0fcbfc3abe5ce66136f849dd673d209710fd08ea794fc21de692cc8f7ee21b9d2465ed9b6c716d6afa0053c12767264ebb03aac9e007ead518a73671694f93d56b57d2fd55bc59fd88f07)
(pk 9 30 0x15f693a5ba3a833d7da39ccdb4d3237daf53490eea2a39429f3d718120d5f825662d8b3090a7bce5e43e692b6264c2fc8da659b2c5b396f197d657c4b03a6a425f9c90dd85f89553f319cd5814ed466c0edd10d8dbab763d6cca129bb507d5b9dd700372535f848506793b6dd3f498b60976002cf6a4984a5dbf5c3f59becb5438f91b559d001d70fa7406fb16c65559756095111cb727dee1fabe5f9f359ef0e2f2187dc80b03aea4cc02b713506c0eb84d6a0491a3f5dd66f04a3cde8e980da80204d347acc8d8f8c3bb3511ca25d4b65ff3c3f7ee8e9b68f75a7c010f9dd75425ad5be8ea005e6839ce10f5f49bd44feeed49ee49eeaadbe56c488f5b8041a0349ee1eee4df5f8eecbae5a9dc5b289d8fbe92c5f79d7e4323687090999cf36be83a8cd7f21de643b3c06a1288b62389c131f07ed77b80d3b9fd2035e47cc38b194f))))
(pk 9 38 0x21d260a8e75cfb8f7fb7c2a4e23bac03b51dacce6a193d4e6b8fdf2bf8b6b2fb6f737a9c9af22356cfcd9ee9996a0d7c88e0668d96b7321cb646e9dfe2709dfe43ad5be046f1cc76c76776ce1a9b440351dd7c24396d3c4756cebc61d47eaffd2b62dcd8b33461c757d1fd930855510e9e642c4c872a7f8184f11289cebaa0e9b6889d0e234b6fa13c19acc4c2d54f232ed65bfc47dee16d75fb9310d0ff39d6793b1380d6a2da59797e1f23e75b121df33e16e09be08ff8419e58c142d5565bdd1b155fdda76117da6646c22ac682b3de4caf9db18a9c536aa0a60284d734f3cb6238260cd6a21df2f034065fa7c3f521782c0bbdcb61c61f5cff0682c0d56c6b9fa6c2c643bd076c42dd30bf497fab2b62db3d3ee4874d1cdfa0b8217daa740b27d5f04e04cf078bc0797c9a0fa59893e572ffa4973711d4052866f52b49b9889f9a6acada7d352307be7ed08cde32af9c42f2ba8858ff7ca63e03be4cd65ce0c3a7856c9ad296c0fdf7d7f30cb3ca51652c089f85640b6cf4f4d8cc6cb9a4cbe1d6b9611f9044df76e59630e27f3d866176e68243a304caaad3ea526c7df2b54b1afbdf038ad8ff5df29d27afecb432b))
(br 54
(br 118
(pk 8 30 0x1569f07ab484f271178fc7354572cd7a9337855f673829e48642933780259cd8c856dcf73ae009f15fc73a49474be85a0be42f4d258f216bf9ae5e42009f10b6063f0355a4d38a6616fec65f24bff1467417858517dd6c5e825b30cc0c8caf95cd29f15d0385b0b696c5cf7ee7c4017d57c9a74827f0ef92b60d20a6910570ca7ca20f1556b7bfd5b7db08ea0a5190c8d558ed3f82ff105a0aaebe57dce532d85b724998f3e37d783c1654290985b07ff896b4329c8c83c990c7ebd2f24d7f5291a0ebd2183ebe0993e5bcc7485d27ffda4abd8ec682d9bb5c61c853c7d82b262b8791b0a7d072188693e9657e949fbd11a59aad5b5361330ead2ac0d5e43a7c545eaf56bb4515a51e6a4396036d447)
(br 106
(pk 9 35 0x2327d310e3d54035ea6ae51d768c8a8468713a7087ae0353badbf16d1d76aaa3c5d7616de425561f9db7bec3fcf700c0d27cf8879604dae9eadb628daa57a5eaea0d378a2b67b8b60340c4f7965806244f9f55915684348368c7bb6c68154ad6a74d51d4fbb5561279b52b6ad65bad6abd16df110e1609bb7bcb322cf70930116d96ab2156bad7aa2235accc249338705f889b78bc9f0eeed8be4773f1df4413cfda2f53380762b3c4869d192c45b288e02cb32bb7d0b6835eb6384106122785e99bb2cc163cd72db198d4ed45af3ef43fb58440c06bc8c91f968e4c56c3b66eb154f9e5f246c0e42cb270969232c5077bdfbb1c87b74e9e4e2973b59c99bb6deab63241a1c29cf4331d501a6ce42f06eb8060b3f46c8952e796c3bd7cb2377a43ec411876c49e60242bd73d3a652cdd6ad5100fec3c60ee7375ab5cf6c4099b391feb9f278e833e4b3f535eef162864decc43a30301b7a438bc8d2e598419c32584b19dc4476f97e67ade97af30b6f34e2169e3bb5130ee1c4f79a7e60abbd553646f9607216593d7c47)
(pk 9 26 0xa96d2e32713b90919cd7cefb65a76b496bd5fdf29aa3c475bbac244ed1d1d3b84c5b65a9d3ae7abe96186c9d0ed07269f0344727e661324d1827e72592643960f0592c2623ded684673439962837f15ca22d8a2b25a4664fb0c388e24c1a266173c845903d480db50b616cc5a3a3d4df45d395284ceef95a90954f02eb40c10d4dea1de487414e8ae9f3c9dc55f6a56111d26b513d0b2ca22d89d0c6baf4b13297ba367896629cdbe9d85bed0c8746d54b12cc7f5f221ca196c794b2f7b54ead15c2c50c64a9ae99ad5ef8f218aec721d663bff195fff4c7c254bc80c8b1aa9feb5166bfa8cab64cadce9264e2390fd60575c8ca98f6596616b54357c0d01aa90ee1c87bd035fe26438fc58d1976c47f454d71bcae06a6a68e1768a87eafdde4d7fdf4133244bf96c3f17260990aa69c58939fff39529624dcfd7ad3089e74223f2cde4fffb4f2f)))
(br 48
(br 106
(br 200
(pk 0 0 0x0)
(br 140
(pk 4 9 0x37b96cea8704b311b874f4d43bce18d6cb21)
(br 80
(pk 8 27 0xbdd70e5331335d6b21afb7d7b5b3290f1b1d8f81a0fa67fcc37f336b87eb72b21fe895b9cb3487c40643adb93b826ec13df0351b6f70f9a2df6708fd31f1a3bc3fb53e8d20688a1b47d6c3e2788b7eed3281b5f34da8c8e6a8041127d7d1edf3881a7aa7f21b3b8abb5be06e90935c471c7684d7c6b5fdcd2ab21092781a6b9102e30b106a6aecee1f5a9750a3cf2636f5964b498a8ec4a6669738e6ac762d9e4ea39711dacc43606bb80ddf08fd0b72b10e321cc8230f5443bb1f5ab7887227ce5ef3c16f480e714f1ce58c8452ce7efd6a090ac66b9090d6abd0f97e4b1965bb4640b2d1eba980af4856ae7b7e1f166391fda738ed7e1f21aad2b04cbbeaa85885c4cc4c90fc34f8c1)
(pk 9 28 0x763bd7c0ccc79e01d968e167f3734033593f1b521eb496f917e3cf39590b1456b57ce414b21a4380e73d1d154fb7d5646f92fcf3ae431456fe64b3f0881ac85a6ab5d0656e59aedfd886628d88d7ce447a21f56d2bd7315ccc542c2907df30e7c4f900e9673e059601b3c73cd068cde99ebb2dd62273be70a4039956a1606d6b639ee1a0e667ead153b80767b90d96d8a100d1b27b7bab5fcd6a7703487d8a096cc6829677a21f5c5b5abe8c95f0a72d26bbb10faeb5386b201156f81a2c5c3592fb6fce1a5c5b231f1dde843c99d87d56ee8e8a82557be33353ea0e99859cad51b6faf40c1f59cd0cd7f904645f30ef88e40d080b476fb9ebf175771aee19bfbd258e2ee8ce7c74779a90e5b5a9af1b591535d5603df39ee487d11dfe425df984ab445b1d72ce7a27aab5dcbabcd1c5af353d41a636f4bdbbc83aef03af97e23e1fa1e3310e2dd7d8d052e2a43a19c97eb56faf5cf7388ceed17f346dbebd0356af995881683126f43ed1c55a2777ca56031fa113))))
(pk 8 28 0x2f45b0aff21307ca840596d773c82bf2cff83f3a43ef90a4c0ac396c2c8d2e32009c47e1f0f8c3cfa74683baa0c39fb2c2d4c515801df30e4b1456919dac5b4a390e5426d8855ce469e4cc566a0681f07f41858667c8c0d414f27d0455f67123eb01a68131f88b317ce0aaa99b2f5dd62d80d0809c3ccd9880d75bd11eb487433c8692f52d9570413fb6f70049a0593eb32d802430b6cf6f934e6ab53c27a69c34b79609e2b13fb42299efc56a7b24fe1c295b19309c3be7637d1563aea72fe67126b7c0c83aebd0cfbfa4c9e56d2b62c2036fda38f8aea5b00d044d7a57c0dd7ad909afcf7c88f2b01acbb5))
(br 42
(br 106
(br 200
(pk 0 0 0x0)
(br 140
(pk 5 16 0xdfc3aea01db13c9e26fd0c87a732b7ad9200855c3a79e4f14d4e74bc123606c0e42cb)
(br 80
(pk 8 26 0xee120d151f9cf870991bb398bcedb56897509d7cb5a1e6adf07343ccc16d0dacc2af121d707e6acf1a73e1c9b13d71f85ad5f4bd7704bc48708c68af3c263e16c27b102c6d35875ea4c0d649ce42ab3b5d4767e2d9cf436c4b3191ccb8ca3e17bf1250680d3ba1df748abf985b6b81a2609ccc58da8c85b62bd4f25867d74d8595b7676b90195b12ab31b6a6b9f985e406e071cf00de9ba65cb13d09ae438241b5b0b1fa0e7887df4ba73cb6004e7d6d8ebd34c79a77cadd5aea56cb60043f6a7395bc0e0fe5a3bcf7984493ce5563f30bcb0390af56bfb96a0fbb09388a8ea4fa793754f13f326cc9c9aef24cf6276d7c87739b142de447949907763b8f0b5aaf4e2ab0fa5c8f433c4f8c1)
(pk 9 28 0x45da5993f0892f9c96d1301257cf23603cb00d5b7c5bddd68246cfc514b8b75a256060fe36455aee1acbe1d6a4229b938b1ac67cd4e985365f8733c58c490aac036be2f215597e7890dd93cd36a5ec8cd05a26347c8254ee0fe36f9c3e2f4d4af97e24a4c5e821f6834d5a221a01df3b9f6b8710cac0e6e19cf8d8beb421badb0ec75c51588d8189735ce18f97fcf1675b1adf380cfc12f27896b2b1bce189273afc4fdef6834ac2ccf4d8b6a0206f3caf81c98f8a58079649d6812e78e18370b46a49fd886fdf666dd7d9940139acb4dab667c3ab5bdc06eb5135d0e5e6142bdcf712b315c9b1d3510d871b1d76892b775883e64240d5e83e0383ee19c97a84bf081ab39693bb1bae2a325f84ef8a030efb5e8190e8607cef0e2e8fc10d1f8db470357a789b155ef80701ae191b79abbcd2bf2f40ebe17f0e17f0e8e9f50c871f60738601c8773bb49a5603215ee105f895591190e6788a98ad0c3eeb4ac9ed98b6b5386df5eff313))))
(pk 9 31 0xee24c5bee0a5d6556af84a7487710ae4996ce20f9f15f0fa8b1ce218d520a4f5c138f9954c65a4961259bfd56ed3b904aed1124d793e7b2cfb57c0c06a117d6b7cebbd3c90c930e75dd9c44dd23f15cf201afe716f4e881fe454bfa157df63b157d5e85d6a944ce1e08576583c0d9f106ad3a134d485963f1f22559daf457192fc87437f8d261e7c247cdedfd3504ea401cfcf2932165a3608aa51be78a98dc3abe0350bed7a5e9e7ce6f8072f4f9e49ebd4ebadf24d1fa0bed561f1556da96c06d2431190589a999eaa0134f8da0e5bd239a5700e6c0384f2d8629b13feccf4eccca0201237bf0d69afe60eb57042a9f0fb7c011f93457e793edff9c03d71789f7ab5211570f5a10380da29f7d61932362d0fb7c57194d528e0086201cabf9dfcc5ebd215ae585ff203d05353bb7ce545923593d96132677a55cd8bdf2b552a588f2b))
(br 36
(br 105
(pk 0 0 0x0)
(br 106
(br 200
(pk 0 0 0x0)
(br 140
(pk 6 20 0x37f2e7200b25ef7f37cf6b279ef3e6b74937e2641bf18725c9f022061d0cf220c3b9c2dcd460206c0ecb)
(br 80
(br 52
(pk 8 23 0x411a3d9cf9e2f46d6b49e330fe2f92b76a7cbceb8860d0bd6b2d90f9609de88d8bf5cc04829e41c920efc06fc9ae5b21eb6cb5ac9476414653dfab68f05b8206802ad8937eac81066cb4f70b6a26330f741388585b35ebe247e76da85e0ccb5bd10787790b63ecb319a4d7aafa367887c0cdb1d5726c06ebab61f5ead5033f9105b1cfc6616e378ecb05bb584c5449bf35980c3af581df2df5a8466697c89f87ab498c9cd3f34db7d6b2b06f392db247efdd96f5870046b3016075ebe56ae7)
(br 166
(pk 7 21 0x7cc990d36bd1f8f3027757c3e3aa57ae8227b8342f4d40cc242957c2d0e010262df3d5b999cf0938abeab56ce77e5ee580c27a6d9015110f3fbe80d1eab3965af4c7d75a80273ce23e73f039330663caa4498e3f823b4556bcf0f8ccd43bc4d47f4c4376cb4fe692ca06b1c81b526febb673c7eb546c7c878307)
(pk 9 28 0xb224bf770d648f701efc03deea735f885bf930156c9e3016488d9e486afe330fc39e69cab61ea9e7e72df55093897e036307b9d57a1f130533609caf5c6b89e9235c8c656b7cc3819b7d5b01b2cbc1f49a056b16cf2e18f21eec6eda09c848ea9b76da89ffcc0d0e788d693362606ad621f48495f06e8309fcf3fd70fc5273cbc57d3d4d663233d501b96fa1695a080413c5aacca2a1f21fe9c4e7490eecb34daa9561596df51118879b004493c47ebb7eb29f21945ea1f19559e6bd7616fe641dcf635538a5c2c8d7b052b01aab17945b13285a562d93f7df4d7cb4f70139abb4ee2bae463bdf87c3e6ebc398d0cf1321c391b255b4981a6735f7e326b93c7ef209de87f198f727be8c858312dbcef339947ea3370d0b7bdcedc0e6b8fb7eadbcc5ad35e7b862a890671d3ce7d5824ee3c2e09bf738e2ab9591bfe631a3ded45a986dcf5e87d2e2665d703406cacd72f7d692aa8241160123695e58137276bd0052b7d0b3862f5a8185b0b32a6c016481470fb7d96a325)))
(br 70
(br 118
(pk 5 15 0x39e2d8ce20aab02eb80221e8081925bd195521e0a6d6af9)
(br 183
(pk 5 20 0xefe64e1c6b3897e9e70ccedfa6d8d0487976489fd6234319cb616c0d6abd)
(br 261
(pk 6 20 0x439f33670d7791363bf6ccf173c2f2dbaebe8da3a2a4d8b68646c2ce1c16f93fb1c7d6ac0ebd)
(pk 9 32 0x1b34f590e68eaadf4f10b87190d74f4e9c5f4455be7b419c8cb66f93b80c63122dac9c49e8e954bd85f4d77632ab3901c3e3363425c345b75ab68dacf3d02d068ea08cb66f93b80f038a87fbe0c6f416da79eaa3aa6cb37d3b80c65042c0d7c90e6bcd89ef3478ddf5f30381b5b5e9352a8fd0ea6738cd5b6f8e7a49ae237d8701b81cd259a044f38bf30be6dc34f36be6baadf6c8499c8f7929eb5fbd474e78ff7c557b981dbf73ce5bf9273cc670e6f735c7f0e03af90eb364ab673ef447564d63a2bef07eb39a1d375f39f566bb9191597104fc22e58d6abd56c0681155f85b136b53b0a5bb8cc71c6237729b3db1153901ab7ae0681ee032381cc302861f89e5fc3be9be34709d700c1b5f7d4d89ebd6c6085e8633c199ae5b00d7f8cc023af89bbdea79bcf218a9ddf2d8a6c5bd7c0e9ee0fcd190d02d880ceed570332f7ac549387092af7f5c870357e03608ed55567abf31cb750df5a48b122714b96627f0d21de684138f3d2e0a22032cf5eefaf85804d753aadbf7c8b646771f0638f8bc8d3d3672adc3a5c1f9c39629e61b2d91d7d92df87e8611390f8b617cf75966bd51))))
(pk 8 26 0x891b7c017ce70c291781ab667be55a4f266dd17ab6c94f9ba3e3f22def0e919b7e56b2806f216d0cb321e56a2bd0ff9e56f5a0ad4392365f8b92f5de331ccd56734cc0c0380df9d524f4db03a0ad4adf3c2f95be55a73d0eb58075ac8cf5c5158dd2231fe56a7939d65265f879c2b0c6be031d7e798df9dfcd332339df67e241c526eb03d49bdd5302167e1267e73fc9c3235a9945b54d682f626ba36062d79e5e46e56068062d81a2f2885b9594663f3cc0d17a785f6a0c703a6ce7c11ee2780aaa73dd849cf8deb944fdb1088181a21cfde4693cf5fa5601374e45edee9f3c97eeb0fa56d7cb1c3bdcf7)))))
(br 98
(pk 8 27 0x1c8d76913218ac3cadf382bc3d490f6495ce90f1e21a75d90fd621a565b5681a5fde4177bca56c78e0668f15d0d9eecb6ab9dbad4ead462398c0c4af5ed42a4e549dc65542df40cc474dbac4d8c76ce75ff9ce6be7b9e4656b05468da660b34f08daeb85bfd351a75cedf552bfb3df088e515501c3fad0196b2b0ec2df5358775ad67406e580680677534cce74adf6f66a6be39aecec623c8cdac89e760ccb5af4580d7911cb36a21c899556f7d90e5b003a7415dbecf223b1d3616aa032793)
(pk 9 31 0xd795abe794f6111c4e8f59475da9f15ad8262c95a689f1b2660a13bd2f42d1b33da0d965982b5d1e9f6c592e69af54ece1a6c7f850ab2a1f46cee6fd7cf25f90d3e4afb53f492b599a5ae1f56d2eed82bed974d3628b915c24ec4e2396df2eb0131f3b8ae9599cb62a1eef95580223a747e4d19389cd5ebac13c98554e99a56101156b7517582cc9c4b31f144b677610ed467c9f07ebfaf0e0682c9b7a238558e7168b083d5f2cd7a738987e8d3c00458952368f330549528e95e5aad692655b1cb36965b5d33637d95a7d7a4d1fbac0c1f538a9d848ae937ca51d7a3f099f20163e9ac9c3ab6958fcebe0b57fb42a9a0ffd9cf46d1d8409c3de895c3cfa7809a78f96eb405206b7ab6af96dda131fdfc47126d0613873bb0a7ce279235e8fc0c761f7dcb236864407e5c0d57d1eab0915d7f6f90c44e4adad9e447549da6cb63f649357bbf0ab0a5b7695b3f7caf4e6b7eeb0b5b7ec23f0e279264f3e09d233511637f275f35c1556fb15cb67344feba4c557e0683f28e18f8ce1ce7131566f26b1ab59dc1ea515d46562884dbfbd11eb43fdf82658b6f9d2bb5))))
(br 30
(br 106
(br 118
(pk 6 32 0x723dc6ed6ccefa2e8a892c22f4f0b391addba4647215a4b25bf55156725b6123223967a0927ae6b9565b038700dae7e0690ed3365580d36fb0b17e5846d447)
(br 146
(pk 8 25 0x1aeab57d261bccadd7d598ea32457a6bb908a104b88038265b7c4ab5111c124e4ccca1339156b90bb48c7ab868ea325f92c077d1fbb5866f9bf8265e6c5ae06ad15a8cc5fbdd6a01a2496e188e57c9c879f3c85f7ba4ad1fa089cf2bd60721160b7a48fd0f5f341ccc878dbe4e7dfd8dd708d26a03cf7d7ce99beeb4ad73827071d470c7b97f9f1c31f236f881a1d5081fd7d88255681058b66f68f3f8d6598ea7990a886b6b8ea8ebb47ebf2be132731b7a23bb)
(br 153
(pk 6 16 0x11e79870b615eb5c9347a9b0893efef5dd891cfa5eac77d53550b6311ad6c7575f29bed8d7e63191f2364e9d)
(br 181
(pk 7 25 0x1cf1fdba9bdeb2eb4112fb37b2c4e3aaac57ecadcde5b35f4907e9afda0fcf8a858c8afebb939e6c41a3f7d87c65642c5b68afc477a57cdef053eab689f6ce6411f39df62717af6360fa1)
(br 202
(pk 6 24 0x738cdbd55071d5658e1eec7ae5fe08027c4767e160a5941febf58bc1ef6a738061f42cb11ca227)
(br 62
(pk 7 22 0xcf08eb87eed49ac81b8479d135fe58c5eab03163bb6318733d3bae4396ca206984889cdf5f09d1882eb9c5a44e4b70d11288b670c7c0c43f87d71799e4b099752251034872887c7fef75df8858ebe585b554eebbde4b75aea6c6089ebe32fa229f18f5c7cd7cb0466bdc65063aeeb1af843ee2419d319f9cfab7d89291cb839ae188b781c111376de9d6edda8cae7)
(br 223
(pk 7 20 0x714626d8b4aa80ebe7223068f1bd17e3997b3baefa6ba08f80d09690520ceaafde16dce32de2db03ab58ef97d0e6e7a4c72d7463f39f7a438f945c3504888c7e6f1b535db116f2c73ef526afa1)
(br 41
(pk 7 20 0x2be6bc08fb2ab42dcf3e251222709e08fc5e39fb113875a81a20afec25fa808be1c4e4b7f3036d615f21bcf0f99de7c4a265498a89c06cb35d6b5fc5e72278739f41826843c741de8f149af56b39d6730fb2c55c3)
(pk 9 27 0x1750b6ad03f78b38bce2afdd53a0339d7089cfd7d88060d15f5fd3e9dd78139a6c5ce20c3b3c41d757d3a4b2ea5d75d045e3296dea6f870fdcd34fdc1c0fe2f15d4f7ec45e0689d6b9604dafb156d7f410fa74e6ad6b55f9aefb3e782679f1289cd11c4ef207bdd6f4221198ad31a0d24c3df9e5fc8a775ccafb138afd6b9e9d99823b11f03ecb96790f3ae278209a1cedf5db0f8d71e2cb0e23911f8e7d42dd5a75d6fb1e5b183070ce38f3d074e87315d735d9465f64179139af335ac5fd68ca3e6be587672127155c388e3f41221de3c55fb53deab39636f71980f734889f87c1f5ec137a6ce5b1d70fed61f950ec73c6f3d332588e03139cecbc0e39e823dd0a09d9942917ad4e4bf5e8ed7a399e53bae030730683bd2bd379caa9e75dbf388cbec2d62073d737bbcbe9d8cbec2f49069e7b3eb9e4727917c38cbec2fde363a4f680d4239ece65535a90aa8cbec29ab07d568704c796c526240d03335d7e5a9f87f75362846517a49111c5fa8871d8b9cd7289f175ad72c4e01)))))))))
(pk 9 37 0x1f1391afe0f952f7e46426c0e739a49fa4c840f0f90fae06908ae0f864267751f5ac4e7364ce2ff0905ace66132f96330ec67c599f29b7a528077f32a5e89c381a4f8ae071bc4e4d16c26cb0a4ca9988e716ebed8df5848d7ae724d0849dac577f84b45fcc0384e1f9f24ebf0ec0e068577383ce7a339e844dbd11c2679bb4f55ad3c8076a000f0eb76f76d7f21b5d53d85d62765ab6fa0b264b24ca87f6af9df69d5480cbc72499cd08858b6a693239f058b65455ccc5a52996fc2d99995f5f6824d267b12077f313e369b6bb2d8c1554e2bf8f85b101020e7d5f19f9cb29676af55af9cad7ceaf8b657eadbf6bb2d7f38a363e734afa5db84f1f5eb7ed739ae789899c9819daba979842d8f8aea6b23f56d7f237f32be96a736fc168a29eb73c91abe4cc7d26a736fe944f59d25ae259853db156d5b9607c15acfce24e940c73d3ce6af44c930b56e0f192584ca8bc2d8895a1307d265b04f491ace68bd3cbfe58e40c2bb88061323f9c419f615fb5fe4658aa9c9c40657fe70673f84f222a65099f139aad93705ae6b8e6ea5b09ea5ad328ab25549dad84cb3f3a092e5b3920b88bc4f35a885b030b7bfc7872103406da88f2b))
(br 24
(br 106
(pk 8 36 0x12e0327966a7300df15d4ee3f21224ce0bace195f5363849e526ad9bc85879ebf13ba1ce6887d061f55b1ee91c8cce5f39a3966f914aa536a029580711b10d112fc06a9569f85333d7145676ed401ac72c3e273d624621ab5153860399b41be5be82fe60696c341acd266bcccbf6135c5b9587e9e27a888dc89fa224f5fe61c15f99a3d76f81a95a80f3c68387153b9620343257fcc6fc7ce4ee4f2197e73f0b7df295c6c5a9c87346cb168be4494486813b92dc3135e9bf26d26c6ab392fd5f3f339e752139fea10d41389d88966ada1eb90e59a6c2d04b6683bd39a511cd7ce120d25993fcc73963c49f8f3c26fe64b65a3642f90357b2b046f6d42cf41a78124325f3d05c341303465dae1a399f994596fe6e1dfc4721c59efc878221ac96072138601c06cb27)
(pk 9 37 0x267bf2d888ae9aa9cc0156c851c9ad06e796b15c1727f2d709be78739a4b034adceaea09e4ebe73c5b420f8296eb26b58a8fa05f39d655c9cf9cd2c9915063e2a0f01c3f73a6b0e4624ddb4bfd4c751115ce6a12585484e7130343860687c4715d3342b7192cc2cbf28a7e51c8daebda9e1453cf88588abe46d1ddb975adf3c90c1752ceb59672e7b5e1dfeafa3d3b33236f90dda4223de903afe031f3821bf38ae930040388097fa52cc7e4d0260399de40e9e04d4a558f846851e7ce23f5110d04040d3a7344f3594a72c2136355052cd9f332661e1cd51bd045042d866613fe609c6d36144404075a2b6202962cd6dcf15d7a9d49ab5075ddb0e068a2ab3e755d2a6a930f8aa51c03bb55a16c0da3e585b1156f7ef99580d74fc34b0e2d96270c0dad259199de94739e8564f204059606a790debb5be4311c81d7f01d480db5))
(br 18
(br 106
(pk 8 24 0x15fad73d84e692cee2f6831fbad056a16c5e01da0db127be53356ad5075c5158f9e1df101a1dd4451e7c3b41966593b4cef4866f721a3f3e239f0e3f5d6562eaf9f9f68ac9616c5fd6b5d7a0356afa2ac692c24778735f62358466ce7a1804bf11f01b2b13df17c80e3e787031301a70df2bd17eb90df3a66c69ea434b93dc35333f2cc0de784365617886b1a7743b9a43be27cec5fccd893d7a70d4499e592cf5048885e101ade39bd30170d649aeec870377e2d90441d737a1db11243ff34ac0cd3dc3127f3cecc042df4cafe63589e0d4db868b7a41feb84859360d415e9dfee43e587cf8936df802f94cc0cdbecb5101c8703bf88e15a1fd8a4c5e4b4125070e602bfad15b4185b21a7921a6c6b00e70d81c06cb27)
(pk 9 34 0x3b43f13c7e4993e331f07e7d35871bb0535eb01f4f85886bee660b0633ec69c425fe2a4eab0ec6fa4bba84ccb775635cf4f10d4d473e7f0d93ff201ce6c383ef10fc4a3aed38beabe93c207d3d26af935529a88a67ae0868aaa4475e51c1e29ab4719c3ace6ba9cec2d77c8989e2aee03e2b0e939982aabedf4442ceeafb4776e5827e1d4a1399bf9bfdb13869e9d57da39cd11c9694776de95f03ad3cafedf00d976a431be57153b347034e9e45b2c93ab4470331e6d4050663e14f4d9e2c6d15aafe5ecccf3ae1103683438874f3869b56b0a893361cb3456a86c13fb4e9af5b1388e5fc198065b932f0af8595f55dfc14e4b6df8bc011fc39346b2eb362795c35de90e9602a8c1363daf901fd8b9e4b875e8074d455f2ed17d695a4dd72ace4557a2f1f8180d23735cb21c8716658a7af5f5a4e90049a0bcb6fc2d818e41a824b0b66f57d8e15d342d5368f363fdf03311d6b2b))
(br 12
(br 200
(pk 0 0 0x0)
(br 198
(pk 7 32 0x4ac83803f58dab424b682d0600bac41ad4ad36d89868b7ae28ac0d0e42c5764c382c5765386d069d63005d682f8d7a0a3d3eff15dbdcc04bf499cf1646c0dbe79219c31f81a01dd64a0d929d07bec9c829abd20ab43ebd73c9a7243cad8df29b386a575a580752b54a38ad96c9606a07)
(br 210
(pk 7 32 0x2c389f4a4b1959cdb10b7ccaced555242bd17a6c2d89b428e6f7daa5a0dbdebcf30798090af4872f56c141aaf2ce19107733558726a56422f0bad0af541c3a7bed5592cb179390eab821c49c7564aaa749419f3444e6be76c61c434e18075292c81ca56c55b2b13ef5522f61d540d0a38bd378e27df2af5e99e70c9996d5a0f939350a390f05ce6907cf4a3907ada3bb4b3)
(br 222
(pk 7 32 0x3184d2f0fbbd70bcbe51c81f4bb6599952e3ab1ebaf4f30b0a5969e8700eb635bec473682b50be566596cafd8a9406a56876f886bc3e82b5f9c068c36b52b10d16d5efb419991b4cd2c0eeb55406ab8dabd061c49d6d282a2f56d0e9efa0aaa16fb10d4125f3c6b4d9395b32b1bedea70d056ae789df1)
(br 234
(pk 7 28 0x578501222f5ebf9b2ebc0c49d6a79ae4f25ca3bac06da85e5b00d2b16c9e3f9992b27bea6c2d1e14afc45b5a92d332071f7d89e875ea570493150fa7d3d02dee9d0bad1785a8f4d536bf1250621a9983ff3b24962d80df6af269392b16df1)
(pk 9 30 0x136fb0c4c04851c0a39868522f4e9c36835eaa56ae791b16d2b390b519b03bedbdc295ab9e9b2232c1a122aa56c5f2ad4ad3a8773dda28ea336071156cca14afc4852b4d9cad40daf2b4b7ae28ac57c3a59afd617a66b58a2b1916d52d8af581ce70b259e695ad40d4f042f2a9154acbdf69d6c596bd0a4967c651c0fcdc346c1bae3f7ca51c967c5fcc5e4f75a7b82bc1aeb037cb1b2c5bd70b6ca5f895b52bd52b624b7cb242ccf0a45b3cd2b0353c06da9ae3efb1ee56c525f81470c53f101b4075dfcc03bacc353324d5a5e1f52af5b10bdd69d7db62a539e36568bfe59259cb25a1c118730d386a3333c294a3b4776aadd6b573df14ac020ab7bbd5fe8f6ebed3ad8802c927ab5d67715c2d7e2b516d7bcf4392d28f04dee18093d0c552b4397a75f6d06eb6c504961f40e00d9323ea5aaefaeb4e92c7e2a425efb0f821d276abae175a2670e3f9599606301035a0db17cea925bd55a1f75863352fc068908daa0a689f0fd6a4c2dbe79219283268fc24cf9422fad5ad33d72b41a8f0b4f3f9a072580df6af27))))))
(br 6
(br 210
(pk 7 34 0x1f2785ccd5ad060310d7f37cea515dbe0f5e99edee140562e7b6221b5a4e7cf0481d7f1f6937f9bdbdc2da4a54f10d39aaf2dac8b1135ebf985b67afead958134f710a5d06f9c039cd01d6abcfc274cd340b55937f84a6a65579cd07e7d7f4cca03b15efc8ad762db4aa9ac227c8b75e961138cd9f22db7e40e999cd55bf9f5c39cf4ac7eaf1c05eafb6924f1380ce1ab4bda3966cb)
(br 198
(pk 7 28 0x1f9ae5b3c88ff20321e66bf92c9ac94ebedd646cfc45ba726556cf8f3d36df0fbedd6a0228ad52d8802ad03424cbf0055f47ae23068590fa20b8d9afbeeb569ae3e4396d2b7c8988e031370e9993933fe75e1cf00b255a82ab52afc4c34064dd77592da0ef4d7b5)
(pk 9 33 0xad4f5fc8d88c3e265b9ca8087d52b5d7d5a7340020389be523346ce683413425fcfebc0696c81c0041a063880d5b9595a95bad345d6ce6f9272f4bd110689d2b1f8aafe5e01daaac1f9d9cc8ebd404e6bf9856662ce68c58d7cbd02c6a942f04c8c5f5f0e59cf4724c3e1fd79cdac56d9cd4bf257da95e8dbc87e879f0f35ead82110956a056a9aa7d335283417889f84e56dd70d92919bad3ac64f3cb4a563878d002039f34e6986a085f0efe6f95aa95a0ef4152f4da75b1417ce81c4f6830357ab54d2b610ece62a9eaf0943b621f30d7ca081a01d4ab5a90ec5e9ed27279035b12193887272bf5aaf114acb649ab4af57c4c2f872bf7c825b0bc9c132a57a08f95abfcf85e72f4eaa403a1cc35a0d05f27cd7f352de8e65637a685e3fb5a833e75481889badbdc5d3c93c81d197fb50bed6a0223fe65a80e09c11c39d24d4053ad1150844c7dfceb5f217b0d08c5f5ba0c2f998b121ec53e08e340fb86d26f4139b5e61ad06f95ade98e5669412705e9e5b0eeb5052ba51d9bd36bfad57a9b20f9fae4b)))
(br 0
(pk 0 0 0x0)
(br 174
(br 96
(pk 8 27 0x1da6a692f3b232fc869e21a4cff198ef2554ca25073617d6c2fcb6334b18bd2e3af5857e4b39c1266499daea4de384bad353630459afc7cdb45626126f9a437e45f87c461faf8bd621eb5f135d6b4e6d7877825b0b6adb588c9b2d15a6dcf150fbe68bc4347cd82639d6bc93f90f9b5f350fe22cdcd52af5fcefe0d077f8dd78bd405fcc8ddac8d96d4a4f4d49a1f5ef68462ba1a4c2681c5796d3526c4c7e58ab6aaff389dae4a02ed7aad67371a9481dfcc0c58b49cfaf4cd7a22654995b6f2695f36cb2cd5a2da0a765617e3eb725062babe362ee4c93f9206751e135f890380d356fb2cf24327)
(br 72
(pk 9 23 0x3fc54f2ad2a4f36a3f27ba7c3ed24889d05b10bc3f4221bb6c55b569dd4a275fc7624bd2f68b62ed7351b5495b8d529da24237e2bfc995fdf3e47c27174a9521f21c14cd3c279660a654fb1d6ce95b9597a17cd87c3157deac6aaeb13b629d4137bcaf244f549275a225b11b21a794ac70c7c862f00f54bce59addea76eb1dd6cded2049fda9c82470cfd3d360f87b911320834ad6121734a025e91387330b113175a0cf2b5be52b00e12df2a48cc70efc62548cc501f7aac2979cadfa9551bc6833fad019aa74906e19187c85a5b322436351ba61c71b3337df349aa74fc6fbe6952be9b46ce4489be7012d5770c7e775137594f7c7cdafbd55af9df23e6ccc5502c680e3cb9a0116c8d8f2fccf10993dbe2f00743086ad5b3811cd48cdc32d6081a0897cac70cfce665ac3aa4e049f4699a09e5ba95be69332a411f03e54255f7ce2f3cb7c8c736d53327e347342ea0b1b037b7faf)
(pk 8 33 0xbaacc7cd46c862259f398b18168e21a0ab768ac3b80e941981ef45e0038e6ee8111179c373443435f7f10ff995f404139475aa74114f7958f2bd07bfcbf40a7d8e5984c869475a963a0c9ad684096201afd8868f7f813869475aab6a4280f682566386b1af4ac5eb57f3030bccb7cab6f5b138a749e824f74ae6604d9600b62f9c06ad22114f27b9dd556ef5634d01980d2b40e019394055e01d2b236062de34277c80e944acb176d654d1b3f3637bce6d78b676599538d52a66111675e5e578b75a5fe092bb51385)))
(pk 8 32 0x1405331341329052026028563f6f721b41844ed2704d663f73c975584bec7e0398e085b438dd78ca434f5bf120708227c35363589cc0487fcc998fd5afb7342dcb64efb7a9c9db1a9b08a1a895a823aa75568560f5e90c7e57b9b5b1c994b34e84b18fc97829649af7fc13c6cae0495cff1ff1ac81c869b009365141c90b616d36e6562be087e9646033939aa6d2657d95f5b4db89b1114d1620b1141e99591a5fcff9b3feb66020f599da5993ff9881cea2febd56e56a56fd592b55a669a1cdf9d1b67881cb116c9e2ba4d5eed256a58d9acab20746fe42aefe930b69eaf958bf7b91b4adfe060b15cce2a73a75fe3a8289f561da7d913ebe21afb76813332daaa575a27cb872b45beb68eb5)))))))))))))
(br 82
(br 134
(pk 0 0 0x0)
(br 96
(br 186
(pk 9 29 0xb5f21a6cd5ee632175e033cbf980cc698f31eacab724789de6bcc05fe5cc3c7603432221956b9be6be6a08c79c9b44e139ba75fe034f8a9331f09de4cf07e7b8272def709c2adcde2cdd8ab1d54226eab393c07635e67a7dfe3583c4b7c72bf07eb46d3f31d369a4e95c2bde86e19568b236622f4d49fb989d5b3696f5f2b4b67f9ecb3bd07c333eecaf87ea51e9e02b9649941e9b190b4f8ea55e90fb7c06790b625fe9d2666d0fc7806863f15c9abddf9a42b850783c5c82d7ccf68af4f69baa1f7d2cc2c2ba794eec5ce9d5e0fc330a80e59cd3b8d0db98bfc54ffe1b4cf56d3a725731a5e642496b6af8e32d107d595e4321b7f8aaf4f102b2be7f4f95fb201cafb9a57ee657b78cb7efe03336b1c8637b9019854fbfd56df465fcbfd7ddadf1242e6b2b03f3ebd558290d1edf919e44eaf8bd36afeb)
(br 198
(pk 8 30 0x11bb52f4f1b7c86f04f64dc76cc14b355aa473779da7f019991ec0c0a8254439f2be571cbcaf5be533d8582614ecd2e222690e749ba98ae110b713b2cd575f05829d9b3af84c3e32bd68d91c42d8e9b2b27c826d2cebc5981af5bfa0cdf236837cbb4f203549067cdbfe3c966af96c0f112bcb68d9b4b315dfebf0ff5fc2db3df11166f9cad64bf3c819bb53e433b01895d6c275e57fc95f066a01b1d063c26c23a437599d829eebc7f5f20709afe8e9e49a3296caf9f2bfb42d819025707b7c54495e46d56da03234e8cb19c46dd8be42bf566e431f8f9e5be0f5ebfc57eb)
(pk 9 32 0x1c6d21a8afe292cc7b10d1951219daea619c1adb4911007b9973161048acf8a8090de7cac14801e0a89515bda6864af9bb9a57c3cc04727b1b48b7cbc178a4b9ac877a3cc04f7bdd924115caf37693cabec979de2f0b5b84a3d9e00736914155a3ce68daab692bfa6b5eff6f733e4a4ac13678f70a35ff233ddb5f25f9647c835fad209395e21d7d5b2be2f6315ced4c2dbdd332395a7c95b9a1f0332fc37df6487b84e9a4ad9e66a0eae4ac5595889b4dccf56ce838a8802098a4bfc94cf46dbdd5eb2a62f37eb6c99599a9fd750332fc9a4f8e77c5e4356cb3768268cec3ec95593464869b568acaf01c24d6331829d0f7073adeb088d6065cc8f2752bb9be48398b7cdeecd2beea4ae7c17b9af657a7c1edf3352b4e91d5c558665ceb4cc5b435adc253eaf2a6b656dc829335f12eab32b72b05abe8f46ccd09e94e8da5fa6a7356e72480966d28d84d7356c94ebd245d64a959b84dad2ddb5beaf7fa748833251af240704c8c455aafb31034f)))
(pk 0 0 0x0)))
(br 174
(br 96
(br 118
(pk 8 19 0x66d313230a9b613b2f5be5ec724d5e03aa61d231d78ae9b69af93aa7967bc7ef64cd04062f32adcb62b78d5f4d49ac22f711a416b601a7cafd3d7e956cdec684d6e71c202832f0ad24ae01cd815a4de9ee3cd6e7e15f247b2b74cffd28c4357ddaec3b67029faf5daaac74ba6ec8ed3ea6df9622a436fb1c152e7b7a96c3ccfde4468cdbf8b6b2764d45bed635a4e5b9)
(br 106
(br 100
(pk 7 18 0x2ac57f124f6916d1eed1ed406e6677a3551e486af88b90b1399996bb9980bb04d7f249b11268efeaa72bbd6b475da669e5dc5f9e554ed5f5fc24ba2a6be589dd1d3ce113ce552d36b3db18bf76220b7f474afa199a315e19f30a7e6cc56f2768fddc1326613b13dbcbf59ae71b)
(br 180
(pk 7 28 0x15f8297338bd6eadbd482de616ea46660246eb47a9a7f04a6daf87b91b24494e3a57d7e2fcd6df91ece1cc8f3b726435d8a8678211761447bb9f0bde40982ed9bd5f7b16637c78f86edbbb56d04cd6fd073d828869e52e8607d1199e42b093d6eed2fdc43b127956deb5457c3f8c8e7409d5cb747bb1c0476ce0aaa3387e9b1c4f5d4ce4565ceb666886e9)
(br 210
(pk 7 23 0xdadfcd90c9edd0a0d3ac7d22e6bf57d194e7c72f6589b6795b9ce1cb29ec28356c8d152fce29f185c9ce717abcd52a84c994c24e5bc27d32d9a488dd7c86f57239dd0a5d47c9311b352fd551eeb2be73dda2f4741393d5c228cda141a66240efc9024135f5895fed04a64055b96615973e7ccb278f9ba46a18e7dfbb)
(pk 9 27 0x47bb2fc734d5414e2230b75f4f9c95f7682aa46d057e237920efc4f3b5988d6b05552d7fb9e70926418de34221316c5062a2478a0cd4af81def9b1ac8b37b05411da2ed7c8a7c12f2379dc98656f1d974f272c2432d91b63819a99064d3a9afa80a43828c16e36d24b333d073da4c58a35f886545e2cc09afcd51d13d1b2414f60927b9cafe3153d447a50c46f51558aea098210d9bcf69d4d448b6094f3774b4575932e612a75fd04de9366898cd693b2cc7c7b8e48d4de923af95f2f04d3cbfeeac8a8e4b63aa7c72f21f29ad6d2bf30d99ce4291e09899329bd8e4af97e53b28d3b962796f1cfbf117e670a0c87673762782fc4d3c6b4cdbf33c14ca5fe6f199ed75659e43e9d59876e47615da27acc2d3c9c457c88751333d3e7b3c8973824b15d4e27704499c97e57efe2649afe43774176cd4cef11fa4690ef57d65433531d4d28d7607edd6649b790775b9c725983304e6a24a9ec0472cf1bd4e6c72f6390a699d1dc134b8eae01))))
(br 121
(pk 5 21 0x72c6dd224d5fd4eafbe53576af4b375849bc27d258b7c559ee7b)
(br 153
(pk 7 34 0x255f3356ebaa25696126b5b4fe6dbb3e6656387eafbf34ca58a0ec769dd2f7a8ae034f87cbf63549ced12fd4ccac61cd7f16aebf8da86d335291ab61f1385e2747afeadf685e799f327bafecd931ce5b1cec64f72fd3376de81e69afb181eec4ec2065e85b939f4f24ced0dbe63973d8c977362f5bef54b9ed8cbc2aa8765ffe9d)
(pk 9 28 0x1baa762b1d5cf76a79ed962a9d4b952970a27dd96c394f16c152f5f5e84ced39a2ba3ab27b7ce5f89c7e12769e7032746f4f1f20816bee2094faf6a0c9357d7a7156d964d0fe38ff99e3873018159c4258d1254e762d83cee1326b5f2bf6b055f1ef4334ae03a8309caa795fe78de5f9ff8e27369275f0506e59644afefc2a3b2d8fe903f3b546f853b8868e7484e1442819bac506d2536c72baa845d9be765b7c9abdfd1d2eaff4612a710c329cfd28d350fce789938ae75e30ce4f4d0763a790d8771383c554e9e46c776c756368ff88614f6ada669b23d0ac5b013762518eeeaa67cc750b6143bf3c23449d92835015de3f5353d4938ec4f350264f5b04e8f53a66bab46a403a0e3ac6c120946ff865c78e033054cd5b639f35309d24413564c53bb14e4f4afe7b39635567b97a5b154b9c5bfda09f1fa4e78de7eecc7cb24fb43f0a97389caa90ebe46db4bd16c9eb13b62d888fcf6ed37b1aa9ddbebf84a6df2bbcb115fe72f)))))
(br 78
(br 72
(pk 9 36 0x4f08313a665983cded16ccb123d1912e78ec7265791b909e5c46e227ec409820ebc89c556aa728ebb57f7ca6661b62d9acde88d26aa72760b4e084ed8dda2f9febe04c7fe1035e4f5fc86ff26deef85ec6df397924c9ada27f63977913cc9a6d92ad84e5b2105556c4e272ab7fafef97ceee1cabcde5e796aeab5395643df9a9be5972c6762763a6a6d27d7c519d00156e05db3697bbf3e26a0077ebe09f264eaf6a2661ee5cd34ca9e2d82a089c81ea42f24d09b554e5052e714ea7d5f5a6ae1311bf9cafa9da2fcd3b6164afed576e99f570e18be4c4cf25ff195b7256cde798124e3b5e558239c86b422812c503886660bc2679937ce7b6fda0d4ebfa0938d13cc9a690247ab5622eb25a2af416d1bd8cdd4f7fb881ccbd5e412bd7f179869e53ebf64af1a5375f5f26ce8ed341d540d7d1e2eb660f593b903a664d13bfc5897ef8848dd7d48bfbc8b60f38903a666d28cf85f6a242b6452e43329e57a40e99a4ceea26fb1d3ae4043ddf37f56cacada5)
(br 204
(pk 9 27 0x6f18691b148f9b7f1665b1d53dda25bdeab45581d7c84b72da74754fc42d8a0d3d441eedfaad7aaf9e5be4367548bfaea672c53cbc5587be35da432febc28d78bddd4c9f31a5fe9219e5c98d21d510387b84d7f4cd6f2b1972b04b3bb693219e4f9b7e2f2cd3a14af0a124f725faa4866d17a4a73bb616a4dbf7687ba99662dbd90ebd26aaed59048a0cb3533c95616dea953302b6a743dcde4f0840d52bd649e616bb7cab45f8c451d8cd2550cd4481cce9d5d54a46b7eab9b37bbe70517aa4da95a74ee9b347529dd360abfa569d13b509e3dcadd682aac10deeab5f365d4135b72056d7f8e67c4bbb66da4a2ff3bafc6df917a4c2f432abc815669d3b56a088faf17a5c8486207ed2b676b339c8f031d4f68201d2881c06da9e012f4ee9595a24f29d64aaa6c6df9548bdbf4d)
(br 228
(br 36
(pk 8 35 0x691d9d892f41c75534758c2fed5921c9b1adfaacf6590a0188d689a138e17db81207526913b911e9f5b4b8e4158cee7c31a0a8d639cbb4f25f352b57e08a1cd9c53a17ef8f7547b6f74d56aed4cdf29f9584f2f3cbb5dd04032a866c95377f01bd8f2694f5137e7c7399453adeec682c05354daaadc16be2fc9e263da19372b237b1110bf12b71101aacd2ce3928adeb657ce5a557542fdc84b78939b7b1bcb626d457f55a98534a7b97f0526c7be3838e42f1db9d3d7e200f1e3646d9ad895f132373e1c71d0ced5f8249e5f9cfbe01a0cd43951630f795c08cd41adaf)
(br 60
(pk 8 26 0x5fa3acae6cb3cc9a6ce55b5b9c58d2fcc7436faa8285eb16836c53e3862d95f21a7ae616cb15cd6e5e279ef2c09d38e56d2baa4990cc051b3d90aaadc152b6685f8d03186432c5dc483afacb19daaaa51b4956e0a24be5a2775fd2edfab4ea097313e7f1eddc5aebf56712add8ef35363be57f4726bce65011795f43659c30224d1cf80334a89edc87ba765637b4bc9075f956a63bd529b89ef1c4f5595f71393b4f9075fa56034d7b44f162693b4f51634124efe6f75fdcd17f3e0eeb6a27283a6d043dcf6c7da5fc9ef2341f6957073ab280818904f513de3829d93a8d0a5bdc202f946d64460a713b55080a6a8da3ab27700b1973034098f7c5e49dfc93838daf)
(pk 8 25 0x27d62ad88473279d95bd8b7bd781e56ebfb4ade17c88a3dfe090674ab46d0389e13330075f732bc008187bd695f2fd7356e8327d2b4d30caf1c8a4f64d1ee567756a6601d54da0a75b4278196c768f270deedd394f034e8068607d6824135e9b6d4102973724d65a7656205b53a55cf9ddc4dd0601cc3066224f69fa395f2b40b1a433ba51d051bbf88de51e9f57d1b694993cbfbbaf2bd7f8107a66ad6f8e6563b90d3edf8257b68769e9a36938e425044e5b588e4ee6e9de4c4e57ab75565365793dd8d29e8caf8236efa7eaf0cccb1da06c684c13ab4f04c4562d0601d4b456407bcef97e27a1a74cd17f6f703959ddf36a2f)))
(br 104
(pk 5 14 0x15e0645a2df1da7a7cbf30c81df299ab56a9d41)
(br 60
(br 106
(pk 8 26 0x7204b9511c84bb00e36052a276bab0104a9966f63f7dee928ea11ad995ea7b01a78e4eeac9b3490b9ada4d5f40b7cec1cc7286765e3e6c0472afa56f639f5514e99d5639180bb6fa6a9f2fcf2717ca740269494ecb989118d95f397a99c12ad99ccaf54d5d80d3a7b4ff011c4b32789eec5b09bf955ea16bb697388a21526228eafa8e9049dcb1dd2abd94d669ee114d80209b9ab67b16d56713927b9e5bc8d8bf19260097ec6abe133b24be024363c13480604a12a29d9b30c084c2924d4ded923d58088e31953c6f2d85f8398989822c4fdc4b038de5eec6f5560711cd802f53e6134eb2492e325ded66212fff27b24e0d58f7)
(pk 8 31 0x1a41e2cd0c55c43670878e4e99a956a24f699be45b07b1aa5555a82a34771d08e8e10ee6d14221dfe4dda9a9a493aa5168347a3a2dbd5a3bb4de721c9127a4d922aeb568e858d0bc2a6af2179cd95585eb105e86e213c1e712c5651b2f21be7683af85fbed897e9f256179a4f80b930165885d814c98850ce4d27198ff38bcca41e3655b34659f885bdee9e16dec1c39355873394d4cd768d15be75baa4269f23361f3a7b9cd3d99eb6c331a2b4d8d6656f764b2c35d01451ed42c5db1ad4f9d6e17666c6762c50c0ef66a789fea5bd299354f6162b7cb9b2672b1ee069d41))
(br 12
(pk 8 26 0x8818e6de9edf2df554cc776a95a6d5a8240e9ecb2c424b34dbd4f36fd73578529d2073dab5f22d8869f16d6a95abd7aa92d4b50834f6f8ecde2459d78865b1de37a8eeaa567b0313c2f27914acf6125d16aad4ac88b69f2797e9d6fccf158074a045354aaa602799cb7e06c93da569b1636ab9ab5f2612d98786610f159264575619b7e9d215493a08f72bc769ef9c03b62f952a28e95b419039953682adad85e4d770456adcb5785)
(pk 9 30 0x498b3558e2ca22b0a596c90044b4b03845cdfebdf39862d91b769d548289ce7b09d7a7d1d2fdbe4614dfd3565a7b625ed68465131dbd1e2d9cb1bd426117ccce1114a7867d27276f5232f3d818cc40c2681cbf9ee563181a7cbf099ec93c96fd2b6fccc124f38bfced9eef9df22d98640e22b28ab53382a52ac5b37b1acb3d8162ee36133d87356cdf82410e7db7f073c6b99544425a446ec0c833a005da22f95cf4195b5983dc07e022b606c7b1af37baea768247cc8ab6ec04a58b2e934bc93f1c560663add5eba96cbfc14f00c4f1eef94f8065bad2ae6324c49e390ce4ec0ccbf47a6adf2262bbd3e4bd3c2fcb2f66d7515b26bf890bddc93aa42c94ad3465979ec2c7316cce2f9d8d236f9e556d255cbf56a6d541505524e76827c9a6a95be75d4268f64b7e3dc1354297a9ecdf5ecdadcc044f7ad9f38513f12af1b24cbc0cbda9b5)))))))
(br 106
(br 180
(pk 8 28 0x55833a357d85042aa9e3fb9b4ab95a99a0c7cafb1b41b1a1f159d18e0b6adb0dd0b6a8610d5d980f8260f8c2aaaddda81157128871831e23498c6dde3e4446b337bcb8e2de23cf225852e2a1f2cdea9e5592e7eece221f092321908a981c46e34d5b3ca782aae905f1ed176d54701536aba0ab6c611b5634855fdd57d3fa6a1890a3aed60776dfb851c26d6f4cc5d2341025ad8dbba95bf79db1f29f185ece9e691bde9b7eaac6510f9133abe866930eea662ebde6f4156c3f3e0f733acb1a9f2b6b30fb75ef0555f51a6bf5621a9bd4f36fca21f57d5b4195bb)
(br 210
(pk 8 35 0x3907dbc49f36fd3357cda72ad9b6ba9e021ee236e1ceb14d7de6ecfa982428baf50f95f2356d942109420e563ab1a4782646f5d6ec2c4ef1989fc53e9587d1e723b3abac114f6f1ca99dab57a1f6fa05941748e6a9ec2c64c8fbd6f79b2dcd244b7765882bb6933f34d5d6861cccdda9fc5b6f75b8e446a9667b2789fa52b79079cde04ae43e44f2699bbf81554e775b1cf679092a050884bbc92be0a38090d1edd0482b751e73a9cdac93684f62b616ac5b2cc3ef59714d021f159b693daaab4af899d)
(br 230
(pk 8 32 0x1a66d564d8976827266d04c136755a32f55f4f119c93dda92a5cea6931b7ae209accb996cb724d9ea8af9ce9dd05b72ca04c2ab42d32aadbac6815cbd9567212a6de056fd754d58d21162b74d4db4fe8153697aaf6bed9bb08c9e25e4130b624f2ed55c111b0b3e6937414e5571ab2933b36a0a1814de76bbc8637dfd1d769b4bd33b74ecde8cbd9f3c8de7659bb5569f3c99cb6650905b5339c4c314dab6429aad66d689964ca62dccc88e48654378994c29ed755593cb3412f5d8f91eec848d11b26bfa0e0a9b1d48b1a2e96b3e3bf5553d84699f493dc8edbc2293588efb49fd6627d7c77566377c27e347c0b2e0fb887e7367b9d1dc10174bc8c2768bd3dda5ce205afaac2fbf8ee7d3adf413cc0843725757)
(pk 8 21 0x4f8277f1a424697389e24f37d662d91bed156795ee3608cc58db522393b55cac4626278ea76b5397a9bf7a5aaf6cbb4853e49e34b5226fbc95b825aa18a7be772b7e66f9bede49890b60472794121a4cde051f2a2f76931bcb6fdc14cc66611ab63abedf1de90bc7787d405b546237b11b7c2286aaed9ed5f7a9ea1526c7559bec31b11cee3493615946c8172df2d48cb5e1af88dbe9f55ac9da98b686c48d25d27b190c252654c659b53b1f2f5561304c612118f1d45d6f87d2e4949d18a5ccf4caf90dc4e4bd11029748eacde598b64da4aeb37e924a396f3dbad3ca6124f389be083e410a71256e424a898f7))))
(br 116
(pk 6 19 0xc6a79ddbff9c4e58e59bb5be427976d3cdee69511db3576ad935558c9a9e5cb7c885ba887bbb5c962599dd8ec72b2f044f2932f3ba752b6cd4e2d87d3ff282d8a957f)
(br 98
(pk 9 28 0x66846c620da5fe720c3272bbe21cd4731b0125be864e14e5fe570931d1f6aed24d666f2234a0eedbb58e3aa9b3bfc25ba426f3d96c6684355db5fcca44b8c72151b4d4ded244b30896dbef22184973642a9c5651e86d2599bc24e485332c48b6ab55f0aec76f9559ab516c23266f692ce56498d18fb2815acfdde28e85a0f4acb34cda64c8c8bb45d3690887fe58824aeeb56abeec3b43d063b57ced2188f484b44776757cf6b2c600e180eae75b7934fc12c68c01ceece095a912066abf986c9848dba9a90bb666899ba5708b457f5cfe4d16333b6bb2e6d121d4849403ab96c6ff53fd4f1a7591b1a6e891da151999432bb1ee7cdef7a876258d7691b38dee60276d9d86deaeeea30e6a11a63e7fec715c9e4cff7108a3dc8477c04a8636b88eaf976cf673a5cdec61254936323794f)
(pk 8 38 0x10841ebe73aac5b7a8ea5988a7b19da6d0929e05d9e2a6ab41cb34758e1f15730d694f069bbce2163b4ee9f9ba4e9e7698e9de5987ba05b13cc75536f1baec4f6c5bcddf556d5f55bfc75ed8b1655193076b3697af6986b758d1d45b3bb1b41aacda1f2b9ecd2e4499ece45b4f670e1c987c4c272a0fcb9ba5984bfe741554ab4e9ed2f2bad07c96d5bad226d9f03f69adcad36e213a3e9595b5f595493deb699bad920fc4a7bfc12ec5b8241df2192b27da9e57f))))))
(br 134
(pk 0 0 0x0)
(br 96
(br 186
(br 178
(pk 6 24 0x2acabfd57269f329bc2bfd288c89fdb3957bec692daad644933150fa5c2d6903b572664e3e69792607d1e32f7b7bdb995f6ff37be8b173a4e72889d560af32adb426d199b4fc439b)
(br 118
(br 135
(pk 8 25 0x3215d54c776ab64c93fb99f4b866dc331d1b7b458c1cee0f2316eaaf63e27e041eb98d6b753ab45a4087c1e4f9bbe73b05607f0828eeb35541e98e4a80cbfd7a4ced569ddf3abe6a3d97f6f232bc7d8536fb01b1c1e11059325c9ecf1d9de6aad2d8ab4ab2515cc66cf9344f336fe772cc74370564646c7d277a57b626783d5ac72be9d029fcfb266d375266d5fd2ea69e579031b593713cfbaf032ff352314b5b7b5f)
(br 139
(pk 8 21 0x4d566cc415a6a668db6eaa2374fab93ec37f1bc9fbfacca5df95ba7a42def41e2d54f315b98ab6799be98158189b2bff8803cc43153afe056aa1411a7019e6bde69ad8bc7539057d935a65b0ae9aaa9b5d85e8c373310b4d50756886b7a98291a152f9305f8ead2070b4459c991a49856fc573b391d71a49879c3cc2ded25f391de1ac02460c59e83a9a6aad56cfc4d45aa9660316c14eec97f15d362c95dda433b813698f8d499198ffe26f82b02ab5f3ab6bfb1a1e4d5be3a9799)
(pk 9 30 0x3b5f5bf0dd8ef9c5e46a5334fd2e27ddaccfaca7d222afaa2557d2ef7994a237ad81dd5f544ab357e6c76e71d8bd12b1cea1de159320fd35775a56c2b86232ad9f86d76ad192363b7d66d34c3b66b09e52ec3352b7c45543c54567e49cdbd95f0b4bb1d988cc956eb35cd3fb7c8d7f218decf54713edf0a0c3e642f6d53a4d4c6d31eb412966df218b2be7fa4af8bc648d51db12199ebfe9207f5b4dfba0ec76ea5cce432b57a83bec8edcd65b8fda4afe73dd4498b57d7f4fedf54721881166b33d2fdb1e60b93fa57eb6191f9502e99d4a652966db3b66d99c3dd8d0febe67be72cce82d1a56d3b72b4a37507f5fad85e5369b7599fcb2ad9f05990b30341c5e51198a39aaea6adaea75769e152be2c4be7f3d40cd03f55a1fb6b0cd35357a56f85308ee9c9f9aadc5734e629b27d6f6b2aa6a767956d7cc22f224d4570a057b1bd4e2caf9dd78eec858abc57d2f790701cd8cd4ab4ab7191d4ec762d4c169b1141d5e9ad92ef0f3d96475ad2bee7372c95b3b3fc69b157a3720b39ce43efb166de53d258d235785a51151d48d114d84fa7f6bb6fd8e0a5b)))
(br 106
(pk 8 26 0x2ac370b59859bdaaee658b7b87d8d235daab7d8f6cd1ed666f2dbe4057b971667b39aa734eae74661b9cb3c3b373dfa5f4166c21966fb3796c7f072acd61eeadb63632cd4372d6004f65b1edb47b83c6dfcd546b692addd41bc9a752e160dddd84493d97ef9ccea73e76d3e7f7a75535f184dc7eb5922c8b3aa3f3b16cda0669fc16be9b3497576974748dda9a8aaac9c8f790b36f64be9daa3b752e738b6672bfa47509b65c669a853635a2a7dab12478f64e8156bb53555099f31a27163b028f6e755077890198b1b47c8f16c7e4683ab69b1bfbcb2fb563daacec9c3f3afadce71d46415525133b745b3b6c42cdb5b2604850bb56ad9a49c97b27b4d53f8734745475234fb91c8b3375f84e7b09cfcb363a191)
(pk 9 36 0x11d497a36274dac9da95be2bb621ae75332b4dc11b98d65446d0d9a2e6862a5b0902babeeedcf362b5418e6ff85afb2c55414540cbdf92bebf099a7b1a069a80ae36d153acc750555ad00d8adbdc7e9997e9aae600f41d29b8e6a685b220b6062592588c7ad2a21a432347b572070bd7c5367891056f76923f33d5a8d99aa531a6b7d8b752bf846f24574d4bc233313cdd8d55327fc2f0bf457791b1aab8e67157150444aab1a653aa949adfc2f0a46d0cb11f80e59d88a6ff02b33ac9d9e28e9ce3ce329983cee3a82aa8885d691a3d73207f92e64e2e69b233b26341abe16763ad6bfdbe728f2315df3bb4afc6c4e4313ee62ada07fa2192bbfc25523a8b34dfe7b56ccf7a2d85bd29e034e8166372b82cfc7505bb325aea45b4f17eb17698e06bd097d0b709ce15dc8292645567c24c075f63403a5d52dd4753e9e9a93e572bef63a8c9a86bb8d35f6d5912eb309fa725ebb15055511ab17a2a7b03df8b22d750649d38b7d2d6ec763bb3fe253af8ea57eac373b0b63acbb708b32494c00991b9ed2eb33a7f882ebe32977d1d4ed77beedc54d25b4f0555111f))))
(br 198
(br 118
(pk 8 22 0x2cf609b90fd935626cda7382bd827575e166759a5972ec76af2c5337680c7e3babc239af95b55e9089a6b613715f89349b2ccabb2101578b353c702b39d3a4be9308b2747ec6735f137566d0337d88a75a43f1603cc4ab533b4c8eeb339d7b3534858c9ecb3df02edcc665c439a5bd5d28334a7e9aa4c2d331d221d7d5e59bb371fe20b05bec19e62ab6391a4d8c462656d91cd9a9bd93938829668e815a6ac67646df2c8983c0f161bc9845340f2a1bb6ccc2393fe3b1102b9029531d0dbe931dff844e43f7a21aadfedf2c58e22b4fe1f6f79b3d845ce05ed92e22b33c9eadf6385af7b49667b53afe5be1164b859d87ebe5b)
(br 106
(pk 9 29 0x166ab4dbec861de16c6739cd1f8d24eab57c077364bdef973c12cf0f8c98dec16b38d9a0d36ec4324ae2f513a4c553a7b33c247ec335582d66fb5cc03898bf1da19b1e7d6cab195d95f598c859c8bf71ad1c91841c2b189af95fad8fc36afdb163f3c3f18db57ee29f20e72864998f07338bdeb6651fc78e2d2fb41cec7c6520f5f6c6acafa6d1e2c55bb499c47e3a938768df4acd380c4e138f95f9309f1c72af891cf3abc4adbb1f95b1dd7d6657defab0ef2231917d814489c3772d8887d63598099e2cdede4dd390dca6b3396e8062ebe76cf96bc66e8909c73d7c29809ea16cf18c4afc59a3667bc8ddadb882ce7ac166d7bcf2f638991ae5c691f0126ecf5f4d98e97f51e33e4b8b150673938dcec2c558e3aa7fde057907e6e71d762e476cef621f5f83ddcc9c775fc6ee43e863cb753f97e129b07d6e2d665b12e2a933b7bc49264e1cf5f0a11b01dcf6d3cbd4f621aa8ac3dcfc00b25ef4b858d66d13a3c7e8657c3ff7d5c1)
(pk 7 25 0x9f07b1c5b33c11da4e6395498c8f846d6f184983c62445b127f8b07c1f935f8ab111f79a4f82c3f1a18ff2d2164e599ed2e336b03e6f3a1febf02cdc7673992b9fecb3e0facc1e8ebb70859c9bb93e77032ac93276d1563fd61971390e4ed8d410f96c41ffc7559c6f4ff09fb06d83261faf9cd)))
(br 118
(br 146
(pk 8 20 0x13ff27c83cfeece2726b2fe6696f730d75edee678a44663b3f48ec035b8b5369a53fc3c2a0398fcf3d8b701da45e16da36a948826ed82099f152b1ccd7f83ce4bae93dd6c76a6d0d56d058e7b39d8ce5fe815580d3e6dad2b57f35b246e7ba53343582b20e26569cd335f4b33db3cadb2568a417732bed26913ad8a026b2f2996667a339e149139e59331afd296b2f007b4564d76852da0522c8d5b63ff95a331eda583265ac619cfbb58cec06930fd69eda4b312a2be798e7b4bb3c6f55ac9cb1859ec6e67bb3d5a4d4cc8dbe9d6d24c01df1c92e62634e1592cbbad99)
(pk 9 29 0x2ac88ccf306b6599da4a9738abed21639a5e1c80e936f7692ff22397fe482919b5bb99731ee24eabeb0859e56e79918287bb4944ed739d15b669ac7915c5a6a1333a0e6790cf27110df3d012dc2ded827a20a6fe6b05c980773c6446cd6f3026b38666ff3c646badabc514bd58a7c26397ab6af499fe0ac4987791898ffe7cd49776e0e393cd7cafabb980ef16539e90d78e3256fcef3e21ee7bce519b4c1c8c4435bb6f9ee742f1571daae3216afa4c544c00ef9d4636619807af18f73e78e2ab49abea50f11bc336793f989ec722216ab3d99e5107bce91ba5494a8af312fe6b7373dc2ad034a06765a5be528b1464a16a9c8d26734202056af05dcc8d978af8de11adb4dc16c6a6ab73b53bb41e0349a9acabe1c4dc7ccd0039ba0b9eda064f6e6b31079b9dd5f7ce6d46d4e9aced68ab692cced3b5b4d))
(br 106
(pk 8 28 0xb7d6337a4cf246af8bd3a28d4a5c2668385611998b3e7829f78b3d24c040f9b89d261bcbd68039ac8d8e2867b821109c6f2e83f27ca09cd6782af0482875b07ba0f58f6239233d75690d66e1731301d8ac51168db9ec60022f49638038deea7b3e5deb4359cd5d43f98863a67731b6a2293795a341d6f3f49018ad14be49c8da19a4e48bfcc4897554be46b829e0e79e79eed2b98d616bdca2ad17e052bdc49b827de1ba3d660b1aca237008bc919d5905cfad8a392110c55f0b1badd8e9e0b2cc8d5b337591b7b01d3af96d)
(br 70
(pk 7 28 0x76568b06b933db15c9b1a710dc56ad4ce426b5442376176730deafa8b9c3b35a1893f99a886b31dd3986b66a785e015ed072f26ade2b2699a9455ee6ad8cdeb14b260638c110eea14a3e514f615f84e8fd6cb9867fe21efb31)
(br 178
(pk 6 30 0x643e599fd06fdc59ff56716cce416edcf3b83eb48c82241f2a8f1f29e37207932b43f5f2be9f15d20b279c55f694b8f7649a4b9a036f95ada5cd0c153a79)
(br 202
(pk 4 12 0xdb26436fa6a7348aa5a499ead9e46b)
(br 194
(pk 6 25 0x591f4b966d25fb19ad6273ba6a032a2b0189ce6b3193ad390d615be417147906be1ae740af6aa57cdcf243)
(br 182
(pk 7 20 0x111663229053cdf4e4e27921aa5be1bd66c75b946b53a498183e79f9c6d279e43e2d042a2b82f7aa9675af9c310f73cc14f24326e921b815c9a780c8c2556af86f1b533947a7431549e4860aaacf)
(pk 9 30 0x2c6109e4cbcaef7a5ca959bfd233b9801cbc4053a2ae856d2400f264326b6b3dc899edf29e7c6b2fc01c7c06334d24531f61b1966b199ceba9c741934ee73c056cd37411b40608b347d67363339d756364660f88084f93f4a0351269b4cb9f846f368dd846359a64e28364930b7f852c6d2771536938ed932d6ba8fb1a01c6e76a9dcd594e80ebe9a9261f1562b69113e29d5d42900f521acdae7b496f99e5e00e6d7abe9db7bb9e9d46c6e16b2734b99ada499e869e27c3ebfb57528a9bb7c81cb33693d5f00e0326e62003aeb3e03512eacf03e03ad4d1734f591384a5e083ef307c5ab70783e541f6d4d51e4636d7dbf332ac27e9cb7271f41394f0b4f35fc241e7cd7f35cdfe77234d51edf1b50c07f3844c257cd061cc7c0ad84c3646ec9b4bb4e9caef3b7fc0fc9954cc4924cca783f3e7985a067be83e7d2be70335de199f27f09264e9e120b5acb363465a4e2ab0c42d3cce4571d5f3695ced9ad6b57144e690d10ad3a443eb2b74799e599b49f9890395b52b9fc8e6802f979))))))))))
(pk 0 0 0x0))))))))))),
(br 114
(br 135
(br 155
(br 140
(pk 7 21 0x3ac3652d4f23378730f85a6397cfb0ba9ed6670f9ea745d7bd0e278b4860b7ea5a41cbf3eae896855976cefae04a059db72cb5c5efa3f17cce3d21bb68954a875babbfe0bb152cd77d62a69ae9f57d5)
(br 105
(pk 7 21 0x6ec56cda86c1c5f3e1fe113e9ffe4ffd9f74ebd01715373aed812b1c8c1e63d28bedd2f39e93a894c34b6e634d1022f83a106f975bfcfc12a7ce7079caf5ba4764c74f97adda7617f8beba18f4e895d6c29d5adbbb868d91787c8cee0e9c95e79fdbb6b783b0fd256c265bb8ef8e17db3a54d9f6a59f4e8bccb2183c1db985f5d44a26ded5)
(pk 9 32 0x10c23823db85daf2b75ab55d4b4fde6c770e7ba32e9c87fe62a6d90923e7fce9bb3f887a42d32daeb5aa0dde61757b75d6d125a067f0bbe9bdd64b5ccfcd4e758742ec1c2d32ea95694b3f3ea539670d7481c57497649cc27e1c1873039e1d9ad67a9243f3e27d3346ccd7e6be730f0a0e1fd3ad6066248877368e0f4b52b3badcb28cffae95daa5e3ec0bac519d4fe1cc43894fbb3139ad60f694b417aab93c0cdbab59861fddb26ab53aae8864d4ebb7ff4ea529c7c2d55131feaf0b50c2f9f324f8dc9eb53d0f5c33e7246770c2ff686fa9fb75365a8369f1fcf34b2c36e59ed8869f09b1443c25e5f01b1f67ec8f4c7fea73b918caa9650e57fd83fc0986a52580cf069687d52ad4febd75a6d3aaa336e34743a0f6eaa9d33b153e5f07d843c1bdd5071acc349f40e49eb3f9e66e8239ec0bec6e79b47179bd4b964acb36eee44a770e8c35f75e0ba58cb3a7f8dfe8ca9deb3085ed49a06f07b28768eaf7d824ea7f17abc3f84c3f54aa81649bcab8d3e64ce7e3bacb55deac2653964bea0e131799cfb3160efa6e1688edc1aa7f5cb3feab5dc7)))
(br 163
(br 158
(pk 7 23 0x3d5c34fb81bfdeca5ad9bbb4ad69f2105f77c2430fb06d97ea6be38880cd0cdbf4df690f355c0d8f9976a7a9a58eee117de995d2375f7a0d443114ac5f26a1077af5ae659868bb078c630baf71cc89aaf27)
(pk 9 30 0x31b08620fb298df7edcaa6dfaefa8bc9a4354a9d2b4f88662a7dc271f3971fdaf49ee61a1bea2a50ffde5b1c517d8aa9d3e2f72b1ce527636534b198c9e74b21a8009953ddf68659df1fe6d21a88bd4b9613ce9f6cb26eae658963af7e82615fb831c86206c3510ce5f5c9704cfadf3b87e14fbf27dc3fa889dcbf61887e0111c9fd9583c93ecfbb232c6de3b8c1a743fae591787f570be58aeeb85d95257bce735c6a275bec1ebe31ddf70bcd6152878c01658bcca345610f1898863560d8a1ff947c5be51188d7732e7a9ef5139c351adcad5c3f9f1fb2cb7983875ecd85e692bf1c239bcbf198df728b08de776f93bc99feff40e887f7869fb83ae46bfd1bf5d08665f1541dcabcfb8fa433773271fd87291d8309b5d5f8df63e11df60fbd3ed645f60d2e73b443e17e6d4e0d82381f23f867dc1de95bfd81daefdf184d835929cbd84df515eb4a5c23b98954c89cafa2f3925a982f367dd5c6f97dbcdfc60b8f9dca61f6b84b2cef4e7ce1e43d48a71f53019b968e6f2aafb5))
(br 159
(br 105
(pk 7 18 0x7a886f1b453f85dff13443d3e1b61fbe635bde84ffb6e82fa9b23e7f5777cca7deb0e6959eae444de9fb26e9677e5c37a79dc107a29f6cc1384128cdf9711da8dbd6636fb087e283e27a3ff)
(pk 9 36 0x14e2341d364b33aba2e99465f7be0259fe5c9dc23d05c6fd7a743ffd9666c443cdb2de5995db9a56625165ae2f2779b64b35fd77da45d7203e7f7aece008d67c4d7173688e9d3287f1f92ecb163c5393a4090dfd9bd5d13dc9b425a3641e324bdf3bab586d2b9691b09378250b5a5778f4654e6d4e80ce3c2fd623ec9be24da959be3fc12ca7fd9800deb85fd525413cd36da3d927785bbff4f52330dcac9d415de8952b6b87b678c4790d8ce32dec8a72f46478bb149599c339e9dd4b9bcb281fa17ad6c5725413a8384fad9574aecd92f7d1e9736a56c36d9d3096efa7adcdafb4d85d2ecb47840e9d530366fd742e6f293654a3d6cc9debbf5c96c64e1e6fd3ebf351bbbc4404ace17fdca7b59778333445a0f4bb49bd2d6ea9a3d03fe1af336ae67ff37a7f13c32b4420dabc0aba87258bc81fd44fc18884fdf75e29a3fe347fd9cd1d8adf6462ff93dcd2c8e65947cb8fb8dd3a56c62b3e110eb7c5d42b63336cda976ead71e877aaf4ca6f23e5a9b7d35eddd607c10bb5e07e29dc9e4793b44c59f23d049f846f15a6536b8ba32af5e9bcd1daf4e2a22eb7dff25ac6c5419583f9ff5e2a8c7cd1c5e278784b7d85b3b5))
(br 143
(pk 8 34 0x59439b34879f45a69d99449a895ea124ad8a224f7bdea2a8dba632f89c0f17d7a84d9b6d075308d5d13a942d632ccb66c4968a9994cb6d30c9afb2193c1e839b7be2bbbe2322fb5cd4a4697d2d7e699a87688bad9a56c1b1cdf24aa40f2a6cfde17ed66fa185f2ca30783a43bbca55749cd7bd53699b9715d44b6e59c76f98a24c56d08764475cc5c3609314dfd44b6cc5a59bd0be84c50f7bc5d53279b784c75aaf31aef8f)
(br 165
(pk 9 29 0xfb3efd44337175531e3e2f13f994961e2f5e88b0b79ea4ed11e9ea8c0c878f8f54e2ea77abd5d11e9e4b4ad5d29d0e541d0debc8c972713ef4bd9b19cbd02b5b727f19dd01792e3d0c2e1068136d2b3bdbfd0901d0f232fa7c12e437d49a7397c6b6b9f76136c8c20dba220e75d0f9bd5e3ee64861153955cde6d90cc32f7d094fef8862fa05a20beea46b54fe24a2521977eab825179c7cf4d19f366eefa5ba7f7c2f92d9ff50be1f3b84c4184e5d15248081a2f3661f43d38be8627361b12c19abab77d4fc793e27a3124099c0cc1732a56d7ba98647a9c70140f3d1b17d2d5de27a56d760c49a519fe42487ff510e2509f1e262197be81ef57710c2d23e040ccba3bff8abc0f46125718ca6740b7c652e4d7588b45053f9f76ed305770aa4179f68abc968661066fdc6d93fd4b48d09e9c6b93e310e7f012e32f741cc7eab739d3aaf4397c2fff89a21e03fa189d8fe903847570e61357a7f5ea9e04816f1bccd49b6b71fa95d68dad6ae92c6ebd09aef39deff119cc0cd5aaf1953a5a2fb1c788f812aa697ff)
(br 151
(pk 8 29 0x1efb075fe2af30f14de671acfbc795a6ea71250f2fb445436efd937ddc8cc50368133bdebaabd4e462b8e03a875d4aca71b860e3cbe373355e44a869691f02133be310ef47cf44277c943fe34fe9999a5570743c8679bec43a756aba25d7ef8ee23b29e6398bbf4c5e81e4fa760d5210696c7983ad57a98f9bedb1a26e638bd378fc198e5ad0d6586f4c0fc7ac91b45f3ff1bd8e564411df08ace2bfe7c1fed52e408bd1546d023efb25a447f1eb223ae8571d6e6393ff281b27a257bd6e2eb3177376d465bb61d7d80ee38fe3071fca17da2c323cfbc7368991ecb4f04795b69583f87e7d6b8c7bf66aeaddfe7717c4fb34cb28d1718a67637cd9646c74f90c4d14bac6e236d8c7bf86c47fe95978ced9b758a06d64838e8952e53813d)
(br 185
(pk 5 19 0x4fe06deabd7bc8c2fb5c8cdeca56b72ce298adaff124de32c95210f8ba0f)
(br 139
(pk 7 28 0x1f54996d66e87a5af5c76104a9f59bd25ad68dbe44331741d574daf56b802c1abcc223642053d8a27dcc1d26e16b92cc2376b9b6f922c640f3e6891cb4c5eb09f3e3e59ed964afd11d383e30f288ec525b5c452d6376c57ec7837c57591de6d56aa40104a16bb68f27bd5643ea73ee9f422787d8a62d749c24b8e3dae65574258e2ab22731a33d53)
(br 59
(pk 0 0 0x0)
(br 175
(pk 5 13 0x1eac50df7d9d7a4382173662385c6ef5f79ae449b655a9b3275b9f7)
(br 169
(pk 7 20 0x3df8f4ec504a9775b5cc77bc2b8aeb17bb3a5f7407e38949e18e1e16a5c4727a32263d982e36f1a1408f993e3cb5b1b74c38a09502cc5b312c18a18de3e09ae57c1274f8864b27abd853a26c7f6361872f49fd7afb33b1c11b61e3ce521cdce53c3cb43a561360c8dbf52e331cd9046ad7222a0e1c9cc73f1f29d1ec761bb7)
(pk 9 37 0x32d07663ea1fdca6e968aa7f1fb1cdb0cdc378d5e631cd52f798edcb2ee630e88d84d663d998a839cec6a833d775ef1b4d6a90756e46ebc2af7a23fd0dfbae1369ea35a899e7d3f0debd7a0e8a4f986fd639c1d57af427fd5e9dd6feacb32d8aeb6cd6e6e62b6c79cfe2380431b66b7c928b1d64293ccfc60770d2928de49e66798fb66e8057528bde6b11c21c6c396c347a8d667f128aa2b5ea7f2f3abd8eeb7bddbdddf9ca23c69a541973c266aea3f76dbf26b2e56010a3f5036969bb3f7d6ebd36d8e0ecb9bfae1af855e95aa457e866e346f78af0ebb98b3f913091b7c555f6a0df2cdf173d7acc561b52914e80e91d77bdb327d1b235750ea9fa7d1b8256d12dfa46dd6bcac5939fa3a956b235a29ddf6ce5d7b3610efa7cf563bad5d56a7cbdfeaa454a26747bde776113c3599f9637494292f7b61cc83852e73bb5cfbef1ebbf3f97b364d13c89b6cc1))))))))))))
(br 171
(br 140
(pk 8 30 0x1967fa58ecddb34dbe5f94dc4ae8fd1d2fdbeb312b9425ffb6cfb6e972bc48d67217ebd195fbecb7bcaf4307a15b1dc97e6eba9cd2ab8252e4b17ebaf9cc34353b1ae6c4b1cd797e172ab9b6820941aeab4472686a650f827fc6b1f83b77becff14d0ecab4960f396fa04b71ad3fa1585a895a2bf3b163b3d37df4a266aef25ab41e1f0baa57854e88603a86e537be45ead476ba4b57b7c5f8f0b216bd6e1697e3b0362f120f0d6dd6fffcdd6d801374b9c46eb7cfc6e2c074de6b1a82d6fc6e122f9b6310beaf9d02fdb2cb27a0553820b8f4f)
(br 120
(br 45
(pk 8 32 0x45f51d46c82765f4949ab74b9b62fc48ef44135a40cac773e17cec3c0ac6f4ccce82b5b66c624a36a502b1e87c1e5403a8123641eb754a94ec07a783abbc8cbe1ba5a7ddb299f81e543e642fd8e4d439b63599c258c7ae24db18e254cefa1f11c884dd7ca65e3035f2bd5de16892e525b243e65d623bd46391375ba5cca67531e84b0bec7877760f2342278dce28f112f344dfa62cfa33542ef2152b7e57366f532785a3d09a4a1aaa424959fbac9a32aa8f721bc1f11e36e944267c4c3435494329e6de391f4a44d116ed87e470dd9c17299f983c398b5bf58554d084b47f40f95896e4247a2f55ff)
(br 105
(pk 7 16 0x1d76241e591509ff1be6e17958542b648d3fe2b3f510d596145f3e82b1dd815c87776253c2352ae62bfe12df7d225485a68566c2354731e4ad5e3ba5036c730df3ab46e4d5575c1)
(br 39
(pk 9 31 0x3e8ba6c64ed5454ff2fc54eeaa2c371dc58cf2336c6b1eb188afd367232aae238fa9f22675a6c6a6fc45920082fea9e08edf0697a8be8926f7bccf539bc30d5bf0fe98bf1618a7dca4d2ca7c3981b125eadf533b83c5f11eb25dc8f46fa79913f1aa9d87dc89dd8d6e3f059519179c9d9b823cab7053b557a8599e18944019be781e3ae7c587df4e63c172fd0e9282cfceb0a1bb786b4d29a30afd23ae4c25f63299e93eec2b363211d8c6efa45545573aca978af2a07918fb9b2c0ab2278b1b8a7d60ba782cdd6e7e6d98be2a3787ff9849e8cb38c640a5e05ffe3c0ae4eb3d27ddaa9666ce5288fdbf533393c64470be5ecb03b36aa47158bf3674d3edf4ad1e2a24053f38bf1e21af52783a77688e26f9905b247e6210f1e1ebd0749e77b989e73ecd305d51c5181709dc1)
(pk 8 35 0xcd6f83cee2f944373b8becb11157a61b8b2d69acc4960793f522f81e267739b981a118259eb65b18dc442ed5ffc3981abbdb3207378923d093b25812ecbe7704077cc37302e982fa2df3b8f4244f769705b68bebf1d8257e1f36df99fe1e3457e3ff445d05fe27e6e26381f64c80e848f467fccb4f731d1f5d978b2144b32a6ff4fc780bfe4f4ad052e2f9cef315d93b194623aee16720568f0f8bc1e55cf))))
(br 145
(pk 9 31 0xc26d1d65f1cfd761ac3a639e85ff798c6b56a7b7c99cb85c769b4b853b6df945e186a3d534b8dcce0becec6717d0d42f36f793d8e442f85dbc95a130c438eed5a6cc7f728158418f44af7c28ad0a4f339102dde0e8b5bb054b1d82978eec814eeba0fd3c76c6173705a44e25f15aec775e1eb9595333f5861bb050fe4b5921de2eb38b6820d4c35590511974605d36fa766fb213ddbc51b7bcda3477786c0a20d5249092c2fa2fb7e7cc7728d6b73686b1faa5ef27e3288f446ec4f63d3175112fa3a8d86acb1fbded127b39b64db2c9ee42f99ce4e2e5591db688f582d33b19ddfb8530cf86e6d53975f8b2ecaae81439b4bf4ebde33d9c7e61b959c5ca0e88a5c6b36dbe6f4d308fabbd670a5cf10d43f8d6ae9f4be8eb191d420b9fa5663f5a31e8bd4cce73fe7d7fd51cda8421d26c2e21af464dd3478f1873fcbc3b8ba5ce48ec9a23b87368a3c5dc40a4bb93d13646a95)
(br 105
(pk 9 33 0x28a84defeb02a195e1683b3eb5becde3b950a1f41529f53e5d0a87c3d8edf29a3ac7761f9a9d91cf4fd90adf5cc3eed83d4abbe0e155ecb1d8dbe7a9e04dda68541764dd363c53ea51b949475026f41d4c7aaf204f1474da5240d07a2541cba106765de43fa776fda84f8ea7c883f12a60420c2d1e84cdb68e1f2955e2c39a5622df3f33be110d2b0a85b72ef6eb7c9ac28c169974d071126f7d5259af56b08f420cdf0a76e41f0ba565c2cfd0a46159f616f8ec8e9adcaf0fb1adc54f52fb30fb021061cd77a7a6d6e11841cad8e8eb6692a7e95d64d3ece83c552e5f2563f01d7246aaba05d04fc65eb2bc7d4cf117c9ef79346e6f8f0ba574dc27d5deb5e8b32c2879bc3f9586e9de220b82e2d2e83af4971f37488bc6ec73ee2fa783e5e93c3f18861fa6177a0e65dd29240e7dd6e3f050051d7cae62a2e6f0f87f0749e95aca5d183e7a0757a83a254949ea6c363d4788b908d5ff)
(br 133
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 136
(pk 5 14 0x18e86327afd76d5a959bffb0f92c14bf3eeccde9b)
(pk 9 33 0x18e11d758392cbe63991e86e9fd97deb31e255687cbf5749a32f19c80200255075309975975fa1c5f957d2590fbe056a52ba38dd71c5576fb2c7f9b2ba64b286194f36c430fac8cffac7fe6e14a57bb986c90fead65c954e6c75d4db1365f56a9cdbf0fe434b439b93f08c655869925e4da98abd55d4743edd33995f57511ca21a8d6ff958928baba53ff5bbd4a21a8d62f396f06f8ecb0366f6fa5c1d3b8a87344a65634aca2329a1b8c9353fa943561439b6fae517adfeca67e3d0cb9b729bb03bde648360de6d2ecb0a52bdd378bf171f7eb06e3f8f86e6171475fb98ecbdd0748e97a5697ff1074bcdbe6196d8176f4f2c9c86d9beea983a513e69a638dd7ddc4295b83e0d9baeecb6f90c1d5e91c4945c5e711fe6e9b30d6abe59ffbf41c47c6278d44f3d02eb3fe4f533f33875b090dbe77f0d2b41c5c9e1cbe18ba7f27936c8bd0ecb3786bf489eaeb1baf1ae8e71dda30789b50717d8cbfb2e21f338e2dee7368e87475f47a95b08fd4cec86056aec106e832e6dbd50eb74db1dbe8eb09dda85911721727bd51d46248ff3b467a1fcb8c964a984ecbcf5823d4ed2b464b54aba811575a6e9843e5b54f85)))))))))
(br 180
(br 63
(br 140
(pk 7 25 0xb4de67635ba5a6d7d57bfc284c96aea3c86689ff64bf3683ca732d5a5267df3abe04ee33bc45f898df1eaebe9caa686594b16535ba3374f45f0f5053a16b7760b2bb961aab4db0b5341da7eeb9429637aa5d6e513799c9adfbe89392cbfd1ea763abd7517c8d2536d8c247a6e7862fd5)
(br 145
(pk 7 23 0x2f914adfe28b86bb08c0bb60567178ee7483f433bb3702ef8765fb50bf832e1172378be382547a3a4223ad47a378531ee82e5b857ee1aa3a35847c73d4f4de0be3769f319e2ff4fa3c7aa6b52a7f97fdb4b98ce50ace611e9796486cbf6eb09b88d004de82fdc356585a6db953e2a2f3b99fe88d654dc80b6502678ddf52ddf4f)
(br 105
(pk 7 24 0x2742d962aa50fb0ad60e85231e8418ba970f43c0f9f37a78be2685cb22d3f8be895f61494354ab45e2fb668ead60add3d5291abafaec1605c6466f411e8be44152191aa3b3713c1577a3ac75abacfb4ae42241c71e568869e72219113cec5c9a05eb4b8dc5cc3a01dd6af25d0d3a40e21bc46db24d3e6ba369b81d17408863e29dcf1f1bab51d4b4a8bff)
(pk 9 39 0xf57d97dbad1575d600935fba36c3625874441ed9a19b51d4b9b62eac9dcff322fa705e081ede184dc594911d8ed999a81474de3d8f0da4ad8c3223fe0f46cee874e8e82e1d5686d54716a6777da08bba2066a51f03e6f328db0a99490336cd047a5750e7c169f190cc7da8173b97c3f2d3fc0038b883160bc73bbed047c2eda8bd4d1e544f8c62e3cb72a191f611dd34b55d1ebd69d4a4912dc82e31ed5db94447ac619ff0b395f8ff5a97e0f592899c6592968bc9b4e779d1cf09b451bb2190b8797e2fe5d5a2f4ad3ef50cd754c7ac29ddf0ff4babc1e4aeca7d6b15074314f6147bac5e670ba74e9ca0850bff40a339cb8cca78d92578edf079857ea5029e8bc65a60ba192c9aeb1b8fdd3cce7890c6eeb13e089e7a2abc7465ba4d25bb0cb91b7f40b5d37c8ea7ac99d8ec2190bd3a5cc7759e97e8233d32205d8e441437abe562f83a1776114d1df594d9cdd12dd8293ec82ff417f1dca671db188e3d7a9c8528958e5f9f75df64dc4f97ff465787f4e8bc2c1e9f5282aa55aae8872b7fac8abe9c88d5))))
(br 45
(br 123
(pk 7 29 0x2bda4daf7a98d679b1b0d6485df6ad1b93eecdb259347aeb574dd4b82e9965cb1b5702ec9b6d5e7c5f1eb4ff8234f3a2a0bb4893eea9658e1cc0d85deac67ddf61f02b6955308b079dc134a30582d9ceeaeb254e6d849c934ff2f82e0bec7a464176aa4eb5)
(br 195
(pk 7 18 0x3d4f1b9b6e5114b955c88dca64334c1972a992e553c5cde646fb2b586a436d0d1252e9d57b089df47b1e5947a74844ea6722c2a675339120c8b99c327a1aa99c98d8e421272a6452e6159164d55ff)
(pk 9 41 0x2c8c5c2a44e5bbca2598f53326f7a82ff41e9d39179be84371e73d3fc3cee56b5437272a85c1690c83dd82a2f9454ccadda455717417ab660f55139d88cdd32169d13c9c2b5ea7fe198f03fa3b5a83058c9cb7c5e9d47ad4548c164e3b831d2c8b282b57d84f187d1d46d2e4f3cd0b8f686a7c493259478c48f877f89832f83a4782b0f17417a23d4eb08bc4e3ba6f57d212d6a8edc9651865073eedd617aa99d84c4fbbb2192afa6d83f54372723ffe7339ccb3a2df12214f918277cb5aa2a159d0a9113e5cdf67046c8b20454263a8f0593d6eb51172a5c3edfa660dbea7322c8b21230b8a8842e67ed82e98e4c9644ff89e10365f100eeb2587d5b831ca35755e60caa74774e23b56327ccefad29d0b0b52525add2e3736d4e4d2709ea82eb74e8893d85f6fa3d7ab1a989e3c9f37ea890df64543e8f7a89dca3b4611724eb3a5d8c0f0f8b09fffde70c8c19936c85f58d4c4f3db2aa392a0b1513c13e8b8e586d4768d1e151202c3c6e646b3eec2169dbd58cdb395305a117c7a170905caaab6647ffce68d)))
(br 54
(br 222
(br 111
(pk 8 31 0x3ac8f6ccdd05ca36d3c0fb56883a0b05c2397ff1cffc3603f483ac2ce2f97e772d51d380b87e96b5495bfd5496aea7cce2486e26fb1976234ad8ee44627974bc76c79d0dbff13c467c5f7d9bfc604cddd8db8f079ddd6fa61726fd3423250582cb8130077ecb9594a6fc2bea3cee0f39157cf6a04ddce92b82e577adc5f2ab862c74f92b7616977d3cc9acb1d9b846446efbd5df3aba61a3d04c67661936d4da11a90bf3a1b899e720d53192b76977d8467d6e728baba03a2cabe9dca972392f9a6742f076a8106eed41fd9a0a3c25421b829dc6b30d07555bf2be3c9a9d4127)
(br 96
(pk 7 20 0x1995b1d5a07f0ff9fe226e50cdaa7425bb72aa0a978931cbed983ec1a0c7954ec9c3de2cdb69234651fff3f3eb511417da941d36a5cee1b9382518c9c8bc551e13878bf2d09c2593706224f168272893b5517cdabf)
(pk 9 25 0x617f8d66d9e63d63e53b4102bed0a5c05ff164bd53185ad5f49aeb093cc6e826702b20d52fca86e26279792e6717e2dc83e2f05952fc8cc8163c46759d613fe03a9e8d1e14ff79944ff4d02b913e080e919c852273991eccff41aa2d744c9fe739958119cbe5383a7717c248d6a619d4b8a8ca0426275f8bf17e64dc2337bcff3fe74655416442ee50a5f61913028e074620760a3c4e197f85d3c326e2798e6e1772a3c4f5fe18bf03b4e2e83c966d52b573923028599c5f3b093970986cbdf64b30dd114fca426d10d3ac3bfeaab5138e5ad07ea4973a0b6122186ff9ddcaaa01c5d6cd5a5fad495a92a914996a744f5e27919d990a83e3f2c4209460bd78587c642603c7e3c3354af27058749e855e37116336df439a5d1d0f99c160acda126146578982cc92d8f15a9e4ffe34519db662709bec96aea3c2d541e179972280c78161e051f75ad4e50986120fc4ca8c42f30582b10d523c8ebc424f54ce8ff1f132acd)))
(br 192
(pk 8 22 0x1dbaf9ccc8b397d951d08e7de7ffd635a89c5f096cc0f3d691d6ecd2849a2a9584ad65a0744fd24d75be8a994856ac63d739bde7627464bb4c1306af6110e89ca4f42b1111e9db30a8913812ebe5466f13df4534f461d3b03ae411c1b193caeabd19da7c24ffe50253d8cf30c65647c113c9e1c285e2788df42e13b6394e2c229ac617d3ed98ab96d42f8627bed49e0f6ccdb233b1d9ea75f41672b563077aa39e6eb4e9dbe854263c10310a720952d258beff53190b080aa0d85f54a2f1e78f01ded2546623efd049d0c7980f43f64d7abeb19da36009943113d5)
(br 272
(br 83
(pk 8 26 0x6721a5d1d8f4b414bf3b392b70627415a95a9e568980a76334f3a292f9a3b19278bc8519b363b576628f4088df3583568bd4a542a0b13ce9b35570ae39f345fa27f9d8f4f9a1739e2c1664a7219d292a54117cac76ff415a99cdeeb47abae79cf9d4085b06322f9f05aba462f1387409854e89c17ff1b88a08b5c732631ec79f622e42a0bb065289ab53cebb527c3a219d1cd749d412727e3c5dde71fe968b2fc8c3ce3d3e41277f851eb1c1347992ba1d0cf593f6a1391e2c646f433a56a7d4eedaba2763bb8948f25a26c27242465f)
(pk 9 32 0x13a7bcefb317896892926dbe53ea71905f1c42863d29f66274147e31c8cd33661d017678429cf43d1f8ab53c2937e148bbaddb3cc9f37fbac7329f7a667269c92dfb04c3e644fd32e836cb50b0ecc0a123d9d2bc9dd8272192d321f88dddaef10954b85d728f60c5a5a72375790d9884c43327de2894589cebdfb191a4a359b66899d4a654fec66d8d6732b3de27fa658905ce8f31acdb44a95b1b1cc8165ee673917df427d6d232d99184a568944eec218058332a8cdbf17c3e122723a603b967a303f5a9479c6b04f7e92b943110ccced160daae6d9189dba1256b90a532358d128ca3c4e35b1c9eec0e6ff94788b257961d806b5e1a78eb1676188491a256389d8cca0ba69a13ef316e5170ddba3cc59f75283a2791591ff07c8d5eaea7c7de9c229d27ad54c2505f78e6d2920e8e4155e0ebed3a9f4094ddc0a3e760be389f047df0606c9f0b8bc26fc9aaea7421d749f047a4ebf))
(br 146
(pk 8 27 0xb3974a95eaa6c73b29c2b298b82e5f0599511f7fc6eed8c9bb4c2c066ff1727f537613f865ee1769515b89c1d57a1d1ea632a52abbb6f0db60cd39da94272cd57659e996f88058c4ebb3e283b18526da5c219856599cf5e53780d9cb94a3f63e227729b94e3cd20a642c162fbf028af1bab5bacb547e513e9190bb185b1d7e0015117086a562716c63d074d6289eb4c618b6aef0da4a1d4a3d6315ac321be55232f4bc04ecdc02270755e9ee630b729dc0adb392317c160b3e838f4ce72a7f0bc239b73fce63c4624ffc705d31a4248f952ea8ec7635f983324428a163a3cf9a96bc30b83a0f1ad96e5b5)
(pk 8 25 0x2686a6fb7d338ff579d86ebfc3a52e04c862b4ec65f8b03c861d05813fe3d63e10561d8b3fc4cee12617214b75f58df614139881316129a152fc1e7606c293b919c9b45f1be0c22b1705d507d8353115bc30baa9dc2915230753a72fb632232dca96986120f4ea9709b45f4b8158de8ce456d4af4e8a9b64d7d1e8485ffb0d9ddb37d1e9b60a0fdd23036c61493a44969b857ecebb505b91d7fe3d6fc2efb7d37eec6e9581d3bb561b3bb660f368ed6b3a1b9d8589a1861a4711583157caeaa11fe2cde0a6d17c7ac6fb65b1c2eb55504de1bed96b5769588a74c90e4b166e171e8f30af9d5e9d064143dffa53e692d42a1528baad475522f8865afa05a1e125b4ce4263c12079b47acbff6327)))))
(br 36
(br 202
(pk 9 30 0x11dba5113fec3edf04b79944fa337f86229c8d50cb2b009869feaac21311cdb7bc27e8db7daafa89f4bfdefc7a8f815c84bde5f8e02c6894f40a7f91323ed3c44def7add1d4b5f26d6f87d842364ca32b977e5fbfc66740ae5eb0888f8e10e37a8f63c4aeaa686d5b83d1e6f6f8c97eaa14fb476a152787851bf61a8d028e652b69ff68acb28ef10ccb32b3ff188df7b45be059d03627a1bed6e4adc934720b6afa9fd541fc88b306ff09bdeb717d1e4632eb3aca9dc42db7d1ea4a4d1085da9a237856f8905d906551d12a7bf757825dc3e513eeb206c05fb1e84c78ffa716eb22aa2e02ce489651b0db7d6a642401370428621cac5e4ad1a5a72394b4487aaf53bfc2825074afe801ff7334dc2f329e4ff582789171ee5814e6c8a2b5ed93ea7477ec9a7dd531df56674eb4b55e75d921a25193baba373fc7cb2e49f219d4feaa55fa172fc9ab516ece513e144f5fbe84c4faf1627fbd075b93aed250936c7a2f919cacabaaa4d27)
(br 242
(pk 8 28 0x151c4e865f84f2efb33adc6efa479e802462f817fd64a4d36cce15c6b75954a3c85615837204ebf97051241f0c9717ea814b2fa245c0b82675b881d0c2e8fa631ca7df3952c7bec5f2331b062600a5d54bf320965bb0c6cb1e934aa9a1393b19550946cdf6db525cce3d0b65049f6f0c016f89d4df4ca4d17d09dce855b319cc858dd053f96b533d8e6dbed046e3d0bb748551c32423ead4740bbe461efa5b97d1e23727a8937ecb23d6e32c348958330d2210951221b6c160b6a729b8245f05738c160b4cad27ebdb317cc32f75b8c8244cdfb490e742f3d27c3c21cfaab886d433894672ec73c146723ca06cfb9ca2e657d8fbbb05f1d6a09827288a073d58e6e07c4cc861b3e4fe0c580e8972bf4f)
(br 272
(br 146
(pk 8 25 0x1a48676a33051917c3381c3185b0d18f29ba7a6d9059e1702f4bde76691967a5ce53d531d97907c3036013940adb721aebc260dbc0ef0cd2cf3b4b804dc56b0d36e15bec61aca3ede1805043109abd0acf3807608c401728a56a2211007b5bf703a6b0b42625cdb149bd054a853f88ef8943585d4c79c026932b25d940a7485ff98f5f6370da291ea95f6af09f283f9bba49961586b0a5ca31002e56781d2989858ba764ac483d844e098f052cf4f831a536b3404e15851e769232f7b1dec63587aec4e233bbf)
(pk 9 29 0x160585b2f7b48be12fa1360919b6138cb5690517cdee53cdbf5f8f482ec274b8f39b6766f69495ca79d5349725a997f8ee02bef8c456637fefdca72bcc0f0e81b31b933925c0e2f22651128bd51f497abdec70b2fcce32aa6934ee53b13fd85f7d9944f3a17a999d253963b03b95065655693eedf339b54c647dcac647a0f76b2977fbe9571c2e3d42c134b1f2b096a2c331e7aa3d1d3b729be2485c82b6abf28cc889f2cd990876983eca5d6b2cb79ea1487d146cfa420f6510a18cb578b268b9ca443ffe1e6f0c5acce9b621c11e918144bdeb5349836f7bd04c8ff16ce02e4d14ff9b69fc42147a4612f7efcd20f8c35097e4316408bad4ee21a55749f2f829fa7ab7e7a78632c0eb5895042f897621134a9a5189a5f6fa3c24f0c88ca775d1eb9eb118f495cb97e6fb6c64dfc78e4492f042fdff25273fc862f87adf9599c17c399b69f53825d246892c6f0d7e3ce3def0599e522547b95042d965fb1c24885fb537))
(br 123
(pk 7 19 0xfbc245d679936dd3e9a7b2f94f333dd677a4d17d8b84fe5786799342f8c397df282b13c471c39eb3d3eec83f83f893b10c8abadf57acb1c64dd546d0b8cc13fc13b2df21b49369c8c7ff0b90d073dc493baba2aaa9d167216fb21a7cdc1d57565f3bc33b26a75963b82aa6d2707fb5)
(br 111
(pk 8 23 0x4d3ecc84ef593b85db1877fe6e4d1dc88b93dbe7763125f637368b05b087d39a48143c158311bd93fdb627fd30b921d4a22bbc1492e13eeba2780eaf334ffeb3e8dceec8d2e534ffa68cd216066c75961b6eb7c644f178f5523c6e4676ab04460bc6fadf4fef0d4c2e760f9fee40b8cec6b6fb1df4c6762e7f8b4f3cc767f8beb02936914d4b844e42f1e6fc447786e7475850b8211aa8429bef7e238d69e579b8e4024d05d54e9445f270545f0a8fe7707a1b5)
(br 159
(pk 8 21 0x4ec2d8d466df88e0e98ce45222b03b0acff3fc1ce7c59dfacf98f165dc6f94ce8f3ba4a83b754660b22dfa742586cdb23970b8e447ec126d37e57049f2334447b32a3d5bbfc76ffc272b459c42e4fb972bf7c474caf820fe64e54b83d12a9a088a7f3b0ef3d7aa56e2c11d4e12469fcdb7d61a171e98308e8425be464bb94ef29334ad3dcffa6824af7f969e15a9e8d3e8da4a6d47abab2724e0792d4fb5)
(pk 9 22 0x6d7f9bc16e4ff7627091d9ca65184e1387e91a3fe334c13217aaca9be9f45ca95304fa824122b5aaffc2fa249dd1d098be0ce0cab7c60ccc7a74168476e56a15121ba3059391e1304b5abce63394d3a1b8913a0ad49e0334ad4e59af26a3a8c463eec16451e08a5d1e920d52749e0e81e47707feb53227abad2aa8f11191385b909d042ec6aaa706e6556c91ef9a43e175a93df4490333907f067fa32a4fbebec453a2719c581e65541175ff956f98341118f5a9be46e432aa73a3ce673987ce5f48ceda2814fe8f36c3976227a0ba66ff49f67504820948246a8454c9e06cdb4789d6a3d0bbed05a212d32edf428d00f329efa3713cbdf489e4e97574252555115905950c89b8c4f1697551172190ce385a9b7d5d57bad645555f62e410b0b9eba63c4f05cf9a3645f1d85874ae83a1e1b939b653991b7f426689ca1cae994ba305b4b06540f11abfe17ca5476b2d)))))))
(br 111
(br 105
(pk 9 29 0x279fe2e9dbc4eedf3fd19badb257f45e649389f3a8f30d829db908a691ea70ff6a7ceaf823c7662020f6ae3b3b8c60cdbe2279b7e153e970b13be902226e826fc78541445c84592c21f13a3dff3a4d02c202770b6a79c5c041d85a7da402786449a27413cc9fb525df137e3c40476ff9d0d4cf4ac5f5aa7d3a2ca0e3c7f44a30f66075ef3abcfe6110e90d7ce1b8be263b074bc64dac9c11c8a7d2527789dff6f53cdf7941a8c49d7fa69fcd3a3b0ebe73ccca18888bfacdfc1ba8f0c7dbadf6cd6af786a67d33aceb3d3cce5373fc593416b2444669723c45bad6aa60b7dbb34883376cefca721b10d6e879bf3fc5ad45cff2d42ecc4d2bbbf13c1d2427ad46e4d414face9276728c4fbbd54cdb39a1bb0c5f51375f4c61d13986974fbdeb747ad400b905ff87a3153275d82cdd5d2695e7704725f29c1d7d3b9cef9e73398b5ff8f45e2741534fb7d1eb5409cb34396da254adf6fab2c67fbb0b75a5d3e271dce934a717ed4a704731e69d984a36a0d5)
(pk 8 26 0x748ddf57d44aec6525110e63fcce619cecf288f1c3b5474f1734ce859fe46329772a75be234c0dc4ddb954c2c155261a7988b7d778abacbd3e5792b4ead62a262249551f16ec493bb7cda46c7196a1ab23ba6d983cbf0b84447c60afb2dc154c95ff8ed86ec8f14acdcbf23029bfa5b615326f97c7d859d4f55a714e2c454c2eaa95a68af61a2a592fc136641494cb0dbfce50b8f82f082fbe693d0885538f16429dbea7cb22d05f38ae8b4d3955270a74f84e464a492c2f1199cc7f07a7c2db302b7c2c5f61538fb5))
(br 123
(pk 8 24 0x8ca49b41e7717d3e436118e76502df059384e47f60b7989e1d2695e13d61da79a795655427170e01b08ccee65611e82aaa089c2e174c1276bab7e53911eaa92c9a270b1df5ce817ff53153b09392c99d19d69a9d138ec371113e109c58cc105d5f0c6f2769c4e1272762bdb09c654c229e4f85393b21c4e768ca69a3ff07d6193b174e8b3044e24b4f8c6e76729f13ce6091b49e279113cddf63d8712c8c7f21cc82267c314ce61c0ac3fb0a75e1a7d5e1f19c3613d520bd5d824127878d3cec5c975ded2770b83c3edf4eabdab84cec583329d841e9f11833b5)
(br 159
(pk 8 25 0xdf03cffe5c187f09a9908bcee17916313a87ed0472d96d0ac38daec36df50b9045ca33fc494e824fbb8d8445c9d7fcac4e118489c3e2392df02b44a16a663078c6a74ea50fe5446ec4e19caaca04492bdf2cce99cc30d3398587f13c11be2a1f0ab90aa331dac73fe76076a385be81d82513fc161ffe2673234de84232ab591859de2333ff94339e8a10a924f5650491b084a0786730942e513b0efc592bce6092f05d30db42fac373a4095b4e777fd4180ed39192f6b549f98779ddd02c2ad1882d84ff0f1f03cffa729ecbea9426562888c125633becd177d9349503f7c0662df61d3c129db5)
(br 195
(pk 9 25 0xa68ce41f2a27e888e0b8913ad4459a9f7d215abf79c2466d5325d89cc961a0085d04274d75d5438022730d72a5ccea62a4d10a393ce54c88cd820dc3ce63c222e728b61a19833208198f4066456a138782dc80cea908d4270dc581d2213c11d893fea85d6a191da7a749ae547848a84f54278dc7a7993bd3edd321bff9107e99f62332e482ce419708479e0d549a82544e762c3b4f17067e18e5feaa33ab8ff2bc129eec78995aa3cb22ab95166889e7419fc313ffad46479c3a10950dd1b910100cdd88b951eff394b8c8f3ecc1ed5ccdba84f1733a99cbe87299f0c6e23a984911cbfc591e16a70472ffaa27a9cbae0c7add7d30d11c3101985be9b89c2409c9763b00a982de60ff04729a11d044e18d511da9e71fe7885f8f3922009e618bea744ea63d758482ce4374f76114d0c9cdaaa8c1c785aac1a1999cc6688dd9c85a975a86f1ea61bad476cd161b9382d0848645ccef15ecd13c1df8137f8f96425d010f2a19edad53a193d3b8befaaa55125976270ab9089ca3e73)
(pk 9 25 0x5f57b954c405d622974785f729d150faaad43b1fe085854c91bfd3cceeb114b84fb2e4b24e8f4e9a4aad43eaa5793e083e2cd1335063c4a83b22a531015aecc13880aa0c567c04a3cbeaf72d93fc8a5cceb74e8ee9aa8c9667c3e34b919539507c58331c8cef80674e72131669ea0c174682b52794f3a270f0ce334ab44584b1be8f4173a4f7da0837ff46aab50f3ff4e8f5a2a6442ae45f6f94e162f689e69d5a9caa9d8be3d53327f9d918c345df47a9d3fc882dc89f1e0b2713e9879e0906a8314d03ed4ffeb05cecb28df5a2aab5391d97b7c76651f506306642e17bb6cc4e82aab54784be181e723277db60c8a0a7f30d01f834b8b3b9db453e9d1ead5854df5ea127227a313aa83ed13ee6d8f5f4e439837e0c3e2d1b392a2f8482ea82e8c4fff433e7321)))))))))
(br 189
(br 63
(br 204
(pk 7 37 0x5ffc854a1f4b42d4ff595d37368b728924606cde3bfa7705f197ea69b1db9494bd26f2c481f42179710cf4ae93b7cfa9b9d04cac3bbd40d8f4b26744a9590dd9ba5c2d6e1a9953d1e3687f4adab83a37f5a3d6a4d53139ac2ab71bfacce72a50c4f8aba3d27992d417121313d50c9d95d160b894ac0b894f47c1)
(br 216
(br 105
(pk 7 31 0x4b5644aa92b72df96be43e106a50f75cee821ccbdc5d53b9577a250b4db39534f7da5d5a2abb9d0b05cf8ee1e10ead740bd52a3791478fdc16de1f57a5cfb912943e541702655744ed7531e95d7627a316b462416e525ff)
(br 60
(pk 7 33 0x5c2913b5d2b5745e6552a30799d7a97ff0df4e2d3edf2fca53206ca5298f48a789eee13c14d9af54372a92864923791da8ee74331e13d9dfe8ea7d967fd905d365e740b7a56aa4dceadc0a5049fa2671bfd08d53e89fe86cbf533ba04a7b2b70e62fc252cd494eba239585f9d5530c75d8bf9712231bad66f26aaa3a0f6fa3dfe32162593b9)
(pk 9 25 0x6fa0bac6e2a32b53794f252dc4c454c76355ccff46379fe2d734f4ea3cb736cde9b415aaef4940d99d3e8f12557e886c47043f8921cc4e4f4adae174eadc47fe1b9eaced75565bb1210d1b7d1e4d190b721ba994aec640d8923b05ffa7a756a8f3fcdb4953e8f12557e96476469e229d33b7e9712092a19556fb9c564316322eaf5f68292ad54a24a755d47a6df4ff270910c8c477a21fd4743eeca70907f27aa2569d118976df4fab4655d154785aa8ff5756e2d5425be27bba72ba4f8acaeaaa6d4e4b549bd250b82e456a1e4ac8c0ed393d1e2593aba820b23cca75f55489fe7fa312232a55cbbdfe3216aae73dc0bbb31d52bb05360b8b046645c3dff22059c35adf2c224a945eaa770f916f119da569f4e89f44b70b7daf52edf5a99d8d1e06cbf3714ddaa9b69593c2ed1115bbfc4ec68f4753e244f36c4edf3385a3da212abf43212aab57da751e54376f8c85aab9273)))
(pk 9 34 0xdc456375b9b5ea2c3e855d099f14948c24d5fe8627cc7a27ff05d8c2d557e55a68f05b908991b41795bb1ac17e5fd8df89190b3b826585c2a876a3b37e2e27479cbec86fa2332169e0dd06ba22fb4d9ffa2776ea5a671240d9bd4cb57613b916eed196b254790536175baa89ee4772d120ba0ad51e2e91b1f552a4fecb72bec44ce6d9ca6d54770457e8464f173b32a20f45c17d5295bb099bd4c37a57d729953c553603ffc888754ab2e37e86b5160bfb27cdf8bbfd1e6432ceed68c3a23df08ce84fff20bb39550992d5a9d270c8de9b46faaa1217c3eec1e5749dbe724e64ebea4a410ba6d544b7c1664128d5d0584a742fbbb2230f0cac950ed1b91dbe8589d0536aa9292c16444fa60b954ea1a88fe093fdda9aa8ecca3c0eb91f3197c423ce8253c77f67d0b271a92e4b9b85c1a85cec9c76ce39fb2a952acea949e0b9e9548a0a3c170dc442f5ee50744e0d53d549a974e89d7)))
(br 72
(br 123
(pk 7 26 0x1c706375758c2d0e12744ae93adcc1950885d18e27a9d26dc80d93ce5d85f118be86c55cd11ccdb0badd8311e346c54da37ffa5cc2e502aa9f126e4d4941e82fb02b68a7c4eb70f89f715744edef51c4f427ff4eb195d7260c645846a826ec33bb8be24128d8be549cca72baec4e2a86193bb5)
(br 111
(pk 8 28 0x6e0b93d6a728c65542c2faaa74a4b083dfe4e5392864888c929f165192dbea91cc54c3663bbd556b1507d388e9709d87f17be84d64cf2ca5aa4a79596aee2392a753e270cbfce6ba33d37cc9e372583d64eeb77d32a4a3893cca3d559fcf88169e473193c139fc5eaa92b3ceb3e2352a9933637273f79c164e0bb0d83ab81e5ba7abc5d4e92443a7a7d36e50ba9bed2e9d19ffc72644427160f08d55127f5baa8923d0b4ad73415393c9b268731e9f175c396e6e4b1f7a6239289e4647a2b1507f3b4f8ad299cc552baecfbb705d3c447fa3fa2a23a509c5a897010f54e3c7227a6df6270bad6ec647fd78b37608646776735d0c9069912ba269388cf88e4a05ffcaefc3916ff35ddaa85cfa4e3fc5d74164477043d4f47a1)
(pk 8 27 0x5e85c6eec762e81512cc1118fe7fd3174510f7db18248b069d29cfadc2c1fc7dbe53954798339307fe53bb323570f59dd85d2efb11408a87c2d834781e653a23df133e8494c8a0d52988c1eecadaa091bd294e651e5539150aff858443c831f832731c93804b5e7fbfe3d46b5173b4ba7c2c0f67478fa8c670623b709cea88ceddc46890cb6c16aa3e2342727d1ebed3682aa72163e908f45c5e9b557d88dc8330e2e5fe8232a7c182e1f8f1cc3a74aa24a89f17ffc9c3e6650747adc3e13d5a7ef)))
(br 45
(pk 8 29 0x1d82cecc8547d84325f0bb4c4903f7c7146271d81e55c813c3cee13574269c323f8f56efa2eaa6884bb01b096729cdd84370b8f82a2508cf4c324910b909efddca87ff17becce82b719c232b99c3528736fdae92bed04de2487c1e6717b1b8a5d4c856a9b14e6dca313e47fe4fef0d425c5a98f55488e32503edc493baba1209764951ad4099b721dc4ce8de02b4f9f0586fc1995505ff82e8c7a53123bce813aee6c82e12769d7faa85adce49c37d92abf)
(br 36
(br 123
(pk 8 19 0x3ccddca3216aa9b0bc1090b8ec1fc48e616a91dbfc2d549b84374106a952504953aedd9e06e9b5d275a88cc22489ee339b318b8ec2e6e6511da4936cf191e6174f5a95e4f13c13442654af6bc9429f862eaa0f195bbecce442717abb7e23318904905349c677672114f3c32395d0c56ecf5a8efac163d3b37f78a653339b882cc8f7850d6f1647fe3d08d521c9caa17928b27aaa2727a3bae7657a94ed2572339c8930ab41d1254aa9175f2162707b45dcb2132b83)
(br 111
(pk 7 25 0x1f6ef09dfd494379b5a9f674fa4911e31dd331beb89372e13cbf6b6f912a760408a3fa9d53394d414f8aa3cfb327e68b5505a1d077da6d04ee32575d89e1eaa06c96d9494553a198fa71c9af554cd7765ba782d3eaa76d5d5ff525273ac2e2785bb7fa4a0b22270f6ba1ec15347906aa1)
(br 195
(pk 8 35 0x3e8bccac66f33c6edfa950efb414d892a733adc762ca732774ead43711a79dd6e974da085ad63a8f274aec76c94e2f592ef593260ed62496e7784c1bba3c2c1988f9f5a87868c77fc7c764e25aed64db3bad4485f3fc4a4a3d5752e221cd8d1e0f41594279de678d66536c7afa18bad2b3e69d4dad4243191c8e4a3a54ff1ba6d6a7736c8d6e9747888abe85ce3ae2573612377f8c9db908cc9cd335d1470b729944701e4724e4cf5ad5)
(pk 8 29 0x2f895e7767dd52fb4088eba974f87d3adf174ae8bcfff651e575c4a5821606d25119129d502c8b7cc824edc966dc0e8161f83178491a3ca80917dd85f2f4fa7a08158252b2699e06c1d5eabab7429b4e8894e2c12368c8bbd5255b8bcff4125e874fa5c4d0ba7dead133df46e2c17d7ff3e845084a987d05363f123a1f04a14badc8dbe20c4f231199125250f13a246f43551e3b55412704bfc85bf64ff095926d1b901e84e424a996619f0781b5b87d7abbdca16a7556fa5d255903ca918889e9f328f3e9f6a8c85a5cc33e3b7db255929c8e4affe0e5a1189eec24e53adf5108cec1d36d91758d54a830fcb1399e10c084ea1ff16fa3b4e97d64ee721dfee882e0f2a3b898921f6f8c8729e53c3b7d1cb47f))))
(br 123
(pk 7 19 0x1babcef0892093bed3a0f5a94d3c275a919c4249e0f4be584e227a0564db97f8c86e6112aacf74b455d75218f4a6a20f191844bb1708c88ecdc9e4d2b60b19364eb70b8c35ea6c447acef02b04b97f8eccefcff4f8724f5d16494139b41191e8de1322056aa25e3a4d1609119f27dfe4e0b2b83)
(br 111
(pk 8 25 0x17a730bb6fc7fd381b117d8715528bac6327255a653dde53924c65bbb151dff92b32729d75aa8983776fb117d4da08920f0b8baaa55cfab7150deba22d5d4aa6aa840bff395521dd81d4396230b554382b1dbec17dd9ba997a3c3b4d37e17af7ceaa4f4a2fa9d3e713b858aa0b0d8bac6233b339c42d2e3ba606d25574544d36248ecc8ec643cc36a11aa5198c8f5f6829b61b17a9aa99c15a74e4ae8dc9d1e294445b19feec235504a69e8f1381d2922e41929ff5d6ae87c3)
(br 207
(pk 8 34 0x541d3fd19db490593eedf4ce973947aa8be2a332d08c854e79c1d408e63ce21d6e56a4f0faa8ab9084d3eaefbe9cda4b2c969387817f062ad155394b419a7da4b2ff79c2c9eaf5e8d6b5328ddf69b411240da4aaeb44defa12658ddd64d2dc5bec5e4b4e89d5d761197274a99c2aaa46e51e3b55a72d60caf57502977da0a6c458d6eaa2aa717ce4814da747a2e83c13a29715113fea855ca13eaba248ba4b4383c58ec128d831513479049c76ab4c1998341391d97cc8aa548c7a8f1ff0dab8fa12ed85fe2bbd1e248733eb097c7ad5d8305994392d1f14eed195d7211ff958e87107bac5e3d33ff82789f0c2f619699c4e4b67dda3cff164b47cb732720b9195a83)
(pk 8 29 0x3b23c17467264442a6ea60dc471add665179b6a7e18f3a5cce1672d13b3454c54ee3a7cffc722437392720ea48f3be8b83a7fde995f64d2f61c5e3b2775a6d3a671b66716974794c9b42e4af2785c2c968fb53aca82cc9d635108aa1c5f3bbe81d121a852a6670fbed369d4791048f3a1e0cb4092a172886a47797b9fedb3b193913d53ac9e7cc249a822232172404e21b96eec9599394d9f341f0c8ed355d5c477fc4e3d17c854c42274da083d1a3c8776b73b849c86eff21412a11aa5bbe783))))))))
(br 198
(br 63
(br 105
(pk 8 23 0x6b91b2d6b3fbac28b899b6589c477d85fa87c9a6bad5bc6e1393cba5309824ef08e7c46e3dc6f0ccf2c9653c27dea7448be04a8df64e8b13c3d4a5aa193a4eaebb29adc7a46c65912824d1bbc32205c2c78afb2df37e56c210652974db1343c775a758b47b9016ca3c254a05c654a7375d815c918dc46258405773fadd021f21a5c54b7256ad4faa7c32072a4f3ac8969181386524e7851385c172a156789a351ac59730a8dc5d94775d05e3ff)
(br 159
(pk 7 22 0x6f3282f36fb5683ce4fb763595b051e1641270263ff582e275336eb88cca761705fec1336eb30b9412bed53e8f0b3edbe9d2793f3c1317dd4f47413b337dcad53a9f0f8baff2cbb05f0a883ba6241fc5c8e5ea9d03a3c1e162ab86a1fc9c4655cef157)
(br 45
(pk 7 22 0x2bdd94cca7ddb1529cee9e977d89ef5825777d8cb5e512511eea7df6cb5bb19911c9a1a913ff094cec9208b7c968cbf4bbd585c9caa7369d01d772f6c92e55be9f1257a5625cf9da74bf16088bbacebff53398f20abc37729d0b27)
(br 210
(pk 8 24 0x7f90ac471d894d83ceedf374129ced3c773ab518613ca23721d88a6e9858ba0fa52941ea92482e131e3b6d2ba4e1f74e64bf11cca9fdea359355a0f4d9c83733fe27bb4e89e244e13a6704e5117d91849d8b8fe0266d048858d54eb77a9e6239b9949e777d97e814108ccda8eeec774a3baea7476e4764e1beb94ce66c170b4136d6b6ba6d3e8f2a1e6ed2e9d39151130a99ccd85d3edf13cf)
(pk 9 24 0x597fbd42d3e1cdbec60e8f447368224a741e273b1d9651d46476d61181614ba3c0bffd38ee09d158b049d8e61930bb24844b2223d721be3df3fe7c19461254ab88c0e894e89c1e1676bf1cb1b953afb11c9a533213c4fa6ae89bb17f6a23c25a986888b29e3cff3b0b2709e08ee1326d6a8c4e538b155d2d3308ccbfca8ec49d73a538c94fbe46447f0234e3d231fd5d292a554af4e41fe6c47041fd05fe2409f865f89c8ddb9de515bb52a090ddb191eb94451e2a6184e2c73be9cbd01c67d7473bea47fb0c542ceea95a994444e2e13b68171211ff1256afb4eb7d1e435747a4db907c8cc895d3aba0ebb1fc9b33c4ea5114780f73be08e778b1cefb504918ab892bd1100e7627170f3b6bde729c4664ec164e0b2a3d09dc94a764905ea476dbe1b9f8ac35)))))
(br 45
(br 123
(pk 7 23 0x3891b3d754b37bed24f71a619fb68a7ca633fe3d08c6e3da6ff4b8c80f3684e6ecb94e95ebd53b453a9f65b485c4877a63e1e9ce35a94c6608ffb28ebd58dbed14105d96a61a8d69e72971cdb9dc5964ef9882c65d8711bd307965185f72ff0b8ee9e39c91c4d669fb13f2c9a098241767f8b27236528995)
(pk 9 26 0x445e8ac80f5befb18be1f11fbe9f4950e1fc197ab22659d106f6699914c5e10c9e89227345d8ed08edc8c614f64c9b91124cab5a36a6597711d4ab57a9c951c8909d18710f0910959b0882e7637a198f4e224b0bd4848c4e13046abad45f1f771396909a74c85f27610f9d35eadd2b09cd833cb8c277615f500749946b75b74475aa3a82d70baca5da1a3d611254e3c008b01e7765eaa623a9496b547cf8e50849caa66734b9098533722b7378fb19a7d51e12273b14e3f3e0ba13445fffbcb21e93bd1d495ef7216b18ce72cb38a3b6e974136c2e221b85cc86abadd1b95d5d66709bd56a1760f9439322c163e19110fb314da95a5b36343cf88364a8eb0f574b3043e6fb279c99220be1b6bbd58c7b1e3b150b42083eebb6b888922b65119a9d042e169c52e8f694f8909e12f56faef23b2380b943e16a5def111547b49c698176f13a98f51d29a30cbb6ec773ec6478f90885837bc6e760f8cdb994cf1385cedd3165913fe8d))
(br 54
(br 140
(pk 5 17 0x5d4eff398734d6a7ddb478bf12172bddcdcaf359fe9a1dd36093eec9f0a9d)
(br 133
(pk 8 26 0x31fdb1a09942e6f7fe91bab55d82557758dd5d0bb66ad09ad4320a17a92a1e53ab55d30c6f1b03bf20767d1d03d495e845feed9942e376e93c7a97420853a4496dd4745f60c17185ce737b6a9a5a0b4176ce7781dc186a3d1cf0d69f48650e8babcd207e0ea446d0e981d9f3fd080fe784cdaf91245d1e75354853fc14857b5a52441432d2089e82234f0e3e1fe2c20c15a5b34ea04e26739d86c5d60cdf4e2fe108828cb91c89)
(pk 9 34 0x183ff0f39ded25bfbd4a8e91aa6fb2920a725faf4da430f9dd2d63174ec5385e94f3885cda6f13f752525ab47c4be9d1dc49c82f3644166deb3afd58c12ec9a307d6011ac70fed2b0c43dee27dcdb4b4963d3785d33dee44b76b76329ca3fe7f9c50f1470a879cef29f4563bd221dd890add4dc95af456ba2656c134e593b6a36cf9adda4266f1ad2d438b3bff03692bb68eb6636d7e73aba3fe9c29dcaf574eee269465bda94f3a7f97d070ff670b56ad28c494e76436c1a3a467124814f42f86e8c151d1fe8cf40f4317e493b72233b74563586a4d65bad5aae8d98b918a2ed5d497fc76e778e7a1e910c929d1c66d04476a17ce224d14b43f3e3b694da085e0cd9bfdc8860a094f69494ca09377bc3e736e217dc84d24c6ca96d0dffc1f171b6d2727612ede0c96adc0d829dd3a43124da2d7f4f098cec7a9da7b2d04afb563275f11945c28beae86e3b9d73dca8222bd7a84f768d2e240f41cf336c7a1273c379bc60ab704bb0b56b90ae0c613683c9a10d220c43abd161ba33add85111d831ba7f22d2175e8be4339ddb41c248ced3c7582f2986e5814222cec310046a1527b2cde0f5ece9cf6504562f198335ffa1)))
(br 105
(pk 9 25 0x391c89013db73bb1dd75f634b92a7f9de049b9d6fa5c0f9cb44efde2c4f05f4352511cf8802110ba632a77add1e1272eb05e6c238cfb76592709cecde4e8d54c535165145f61acda4a4b88af58dc80b95d61abe63ecf9b94ce61a9948d00876ff5bf80b1a4046f530b4258cca76bce7f93feadb3fc5f5c28eed40aaf827283a3cba390f0b849d993bd3fbb68101feac614c57648f396694edcc73a62b270aa98dd7e60a63b776cca074aa053f8acd3affe4b81f8eba0293f15aba3bf6dd8174cedba3b724d13c0297574d20b1e0292502a717dfe1a9d995eb8d3a15fb05cfa6c3727412ae09eeb41a7630a1673be4fb1a04ecc31b9353a2f94437a5b53fc174c16145f4dad53a9f47a09358c05fdd3eec9d2709eba6f9362ce53e4de50666e9fee565369f1eb7d3a3187c788c5d6a8223a661b77409ff5d139d9f6224eb28ee0ec67c427238465c17d63e200cac4f1881e8f63b5410a67343)
(br 120
(pk 7 25 0x895370757a54bac263ec21be8bb60b73994338c7a39e981f2aaf76c1d4f0ab454cbe27a56ad17c7ad2a61340ef98f5c0f40c14d9d82eff1225b913c32dd1732bd56ed74152b49da6ce518249c958abb8e23220488b634d85fa541099d9c9dc4e0beee76244f2abf)
(br 165
(pk 8 26 0x12e4e61b4f11124ca17378f57e4689e7dccad74ace38c67b704e5ff7827a833767f4bff8e4ce66fcf87c61b4f2a0fa5cce399b75a091b4cc56a6b56e9929c7fd392d6a9b174e6a0c596e16ec6729b7536c369d4ad521f6f8929fc25741e4e03e9c59d87f78855be1f2baf5462e95f6a53879c92ffe7f8b07c8dd89e81c7fb456ec374e2a0ac9d7d8269e4e1432375a93bd3fbd5fe135e9b4a4aef5419cea6c21f4f9c84c79b320938dcc24f5f84fba1fc9f538dcce6f78d9b6f194de261b5377fc4d88a34955ee4a664dd390782b0aa56ff16411bbac9f164d7624a1e00986c7cceaf575521739d4d85fe2e8be729f8f43)
(br 195
(pk 8 26 0x5a993fc58f4f889ca7769d4d8ef1936e4776b31bfce45f8f05cf81fc7cff4d8ca0a34f8583f1e5749caebb05dfe2419dd11cd87ca7053e39c60566f47b098cf4c62cae9384eec2a24ce67f91892235769b1a6d3a8f3913a95041cd2d6a124ebb2aef13358665fbfc5bd44932bed0536c6770f4c645c56eb5379da7416f506c0f056237217d5d3927136a6e3251c90c7a545927a769da1a3d75a98be642191686864a9ceb70053a2fa7ce50ea71e13c4d3e2a8f13ce6235aaddca72249feed369d05a4e13dac27710cb764a1931b89e8ffdd114e93d4e169f75aa0858f56ef509dcd3175371ecb9667c1b95098beaebad6ad9b0da1d6ed70053eff610f8f54ce63c5f934451ea6d77f9cad44833)
(br 210
(pk 8 22 0x37197db434db4b840e9e0a2e1a9340573d611d939236e4b4b8aaba0b0a7f85829105ef82db64d0153f5ce698e64a0b9dcf86e277919b1185ca615842c9a9b13bdca7fe50ac11da7ed4b59d07f279b6b526b5c45040ad0219d1e1006a3760a17d4ebf36a0456c86f3b75851dd3ff3fc5cfdd3b3e3c77c489de0bff0053ef50f8874dae0b854fe731e1ccb81b37adc1e1a994bf049b95a2c869b26d868019d269aeecc94f27)
(pk 8 22 0x2376228f0b4fa7f7f9a253328f0b13b5c7a2382533961bd9a6c4043254bf1189c5d3b8be1f4f8a70a4f895f84e87762fdb3a653322fcaabd3d05f6532a87029ebad36469353aff0293dc872bf3727cf117dd8eccd937d3e11a716154f8bed987c663ea0c769b4e85c4e4f26ddc2c3fa7d04a7b527e94962a5322539c9184f056a9d2766c2e25ff88c88aa4af111add8c9a7aa9bb4f88e6c4f7d8dc2c9c773a820bda99cc6b84049c647a37398f432c9184845661a9d2793888274d2518684564e130baf49efb299120c969c13d3a7c248c92410b82c4e3cca143111d3e24a749aeb7d94dda6cc2e4761bff8b29dfe0ac4f8f2b49c0bb0db508f04d159f65389993ac9afb3e2004679536451e74fb72b28f8b0d0de4a0b8f87e73)))))))))
(br 207
(br 63
(br 216
(pk 9 34 0x7f9b995ca2a2272e317becde82b56fa6df4b5aa7ad976134fe968bc7a4d44a9b36d6eed8ed9d8dca2232fd5caeda054a2f2785bfe2fcef08bf7fd311c74fb553e5389251532a2fe5dbe2427bb113210d2b114753e2ab34eaa24b7cbf7d278b0be0e6bd258911a7aa437226d88e56591bd788ffc9aaaad378c85b91da6c5674610793d2d1708efa7ccea6b7150fbe9cc785f894f9affe5745a4afb32964dc13f4ff8f0a59bae94b5e92ae66f479b6ad0b7210c5bed3436fed8d05cac97d4e84a9d5e1754377fa593824e4735486cdb4aca4a3a3b9687310eef6cdfe257ef85f0f5399623aedf98734feaa6d9bec92d25a26052e27d35684459f67c773a553bae93a551e2ca949abd5749f17138dc9e81160b763912078f8de1f2778d6176b848f4a8c224451ffa1)
(br 105
(br 264
(pk 8 28 0x5ced3fbac2d4c2a08dd5d40d95a86efb9681744138546122c9bf5d6b3a0b6cca8d7110a122a9e1be302bfc244e2396e6e75ee82db67fe31da7a088dd416f50f8acb817fe9a39157f98e752e16235459514b45455d7509268ddd5c5d8d36eb413595d1bc4e4add91ee48c20d6aa50a59129d2c83d2b37a94e4277caed503cbd731d76427442313f40a72829d7d4daa911bce6fe8c088f0e8bcae587a09170752532bad6e37534dabd54133a4d6f94a2c1e552a0bae9565d9e14f57357ae9fe79c1e2df6df4da7f4e93d056afa3973c9cfb027fa75d8ab9f4c6b7551676b53967a3c13d5410b15a543)
(pk 9 26 0xe4aef3cfaed6a73c4b7c96c08d63b9b0dd1287c1ecb3b75a044e7fa7b7d6a8f4339f04ff5ba5d4dca1211fac4e177d3eed4c57361bc8f92651ad96140a2735a935d6721398917015249590e949d5968919539f5544270b86f2a079bbe8b05bb03e74129e638241aacf06b3ceff279940da987d5d39379492689d1a9a4ab55751e28950933dfe7d8b9550c6f72279132935dbe79cf3d1c9b9cf8233dcf76078ad493e13f3d52220a2a1328d2eb8a2b1d841b7d6aeb0152e95b4592a3cf1b9949a73b1b2d4a658281d126547b90f3c0906aae61102a3ae82e54659b868ac8841a757352848a83a81ff2d54afa722740a3c7a761b89eba860b19e552b116f91bb68f13ad49e12fa0b723d7d89ec90a358166d0437c6aacbba8ec1e70a2b755327b813d5fa8609929974aae879c883f1e1e72959ee41f7acb86e760a6fff76f5f57))
(br 204
(pk 8 17 0x173aebad7a714e5edf1217d3a9f21cd82ae3e54266dfe76bd2590d6eaea9a3119dfd049fecf73707fae94bae4e7d4b8cb2c2ceeab9e13a6c7224eb175a8a918f52b05df53c76095fbfc8c6454dc9cc3b12ae87acebd4781e66093e1ac2f4e6972ba2dbe8f7d35dc96e09979b3ece9fe542741aa377fc27761f1dd30b554f93a54ff8fcb13c54c82c7fd769caebb0de95020bbd05bf4fa16267d4f2dcc9f674550f57)
(br 174
(pk 8 21 0x93b510054ac2598104c2698a90cbdff552aa68883cae88848b8563ca8acf998effb27029367427bc95923729a6886b0a3c82c342f65134f99386e1253d53edd82ffe414f4e9bf3e07c79fe3e7d555288a18255255479fe0239e8cec6b2685c09abca8f049c9d92ee5ae9385eae92511278d633f29f37d7d8245cbf2bed4131e9d510c9dfe793caae133e60ea749c55c2844379b1399c9a35bec35e073b2784f3bab9e7)
(br 210
(pk 9 24 0xdf444d9762a9f25d7e435a8277c173209d50bfe87c17c4aa8dc65fee417fb05e9b5abb0f023ffd393e1e2a5f8b04ce844323cc5fabb7584fa2df66e1bda934176d86f4cb5aa0982230b9d8508cd817b26b3ce23e529c07d3eae731e195f64b1beae4d52938146191548d627ad02849fe122e3b320937a9cd93554eb8217ed44fc2153fe7d4c5a7412731e328dc9c278504cd9d88fec651e16b504859bd256f9d76a72cda751efba7029db280127553ae08453476b2faa52681ff64682c2b5049782f1e329384794129e27d4dd4d15815f61b89c58da64a6ed556a820ba0a6a6cf3f3c2f8bf16faaa724622390509e7cbf53902eec964a93a3e0975934fb99c445e1f39c5f1bbedf4aeb90b555a81f1e9ddf3ebfc2772e55a93c969d2a911543105d89e6e647f)
(pk 7 19 0x7225868e49c863905fd5d8de438104d508bacecc809ca943e2f091bff8c84624a90533e8ae6c2d0205a713ca9364e6aaff29dd94e1199ce86e646f88890e845046e462a3276ffd5c464093a184368c5fef824dedf224b2ba86aa8f1937c4e2c12545c7f0dc0fe0b5d2702cf8169d52ad4e93aec6554274b29c8b943c2fa9d5dbd))))))
(br 54
(br 216
(pk 9 30 0x30aba2caeb9092ba7afbd60f9bc8822842f8cbf0590c1776134c758b88c7817f5e0cc98365d51090c3ef523607004ecf30c46b29cdcac4211c8a78aa8464bf13ddfd9f49ae40d9ce7c5eaa639c1be9199606dd848ecf46fd6929366b7d82d3c4d22758a416bf3ac22c64f37e51905c7f9de2dc853a8f169b1eaba4f134893725134488efb1ac4f1755130593c64e2638f7d8de085fd6abd3aaeaa92c9c7f817ff11eb036aea562d3611469d631adf6179e96e4e0ba7a0ad4cbaa610b89c497a435b826985e9e9d2585bb6fb0989d5d7605c47fe3ce505d07066628e03a9aaf197d2755d76aa1299b188e0b478c9c9188ad3644cb111704a79d66b5abec53bb111c8b192585d5ead372755d11237d5aa3d8c24b51744a148474f1342fca9286eca5afd8d63b3d1d84cd8249a177dd5424785c113c37ad4127ba80b82ea7d6856a725f8b7d8842e6c4d959d626213b4f017d5facca75a126a57831d9e9365305bb7fa1cb1d88686085d390833893a1ec1beb0d8d6fb5a8f4249e5e3ac4c44c8249df3)
(br 186
(pk 8 20 0x7cff31f39a139138ee08a8bc2f541d503cc9d637a62f237623722f8c85e27ff119529c3d7aad87039a1be843a727ab4a7ff8729ea94e1442e4640fa12a53b9c58df848c4361c824e612484ec8082fa70bd1a0aa878ec4f81d7aad308b88c472b0ba7c5448471390ef98b21c1f968ed1b1a4aaa0a723b2f8c8d5d1a7cbca6571589cf0cc271b8593d7e6109e9cf995726c4e528b195556f2827078419cefa73abb945e0ab721098f)
(pk 9 34 0x2a51d0f3b7bc59085ce7115b188e8955ebd23ff12c8dc9529e92a5613c4ef1671239ced10a5f525758dc881581215effb9534614fd9aa8368bcc4ece4c8e336127f9feb7c2323d554da9c545f095f84f72226269386f046b1c8abeb18548c78ec38ff8bd194ed116610b21b07beda2bf04ce86e4e3fe055f1e0789e2625a3178abe94913c9d0c4122278939049789d4afb10fe826121ba9a310c9c0f4f3097c65a91197be84f2386f4e44d1582ca837134b1fe871fcf046a711345784d10f05ff849cf2a0aaa96a10a6fb228f7ab75f509fe2e259b86ee4ec4e13c2a0891dda82e829a9b13df66b3ce2fd4c37ff08857d19552688dd83b2feb7dfa9f635a78774c9e2f4f8ae620530ff84c0a44e49eaa5f8b411dbfd049c53a727995f4e4263e1c8f13c766e35935d6a723a230e2e8edcffefa12d1059c5a217a7a0bd46b0b9190a984a6df55e0b73950e73285c24a8bea6d9845047ced36fa8eabea554eb278551b930858be0b0f30cf984482e8d554ef52689d04557f8351)))
(br 174
(pk 8 27 0x2564ad17dda56ae94b7a812cd3a5c632fef87d3e4d952cc1110b9098c49cbe8ba775eaea56232a3b0f04c3813879ccc62e56939525e1f09dea773e14b73b7ad31c8a705b3f6692260ef54c3f54232133b917d3ec217c9d5d2a891ce353f7886d46337be8f6cce9eab73299c5f5385a4d7bc67d26f0fa9b1c789e8f530eecb97386da780a9f657a9d551ccb8a92fa46722810bff93e1cd557af6ba577fc6e3d16e4eece5fb410b826ff126056a9d2953c5e3922349dd769c9f3ec9eec768d0445a4774ea5871c83ca81e1f418f43)
(br 216
(pk 8 23 0x2f72ec3104b888e4d36cf35aa3dfe7f8b25706a54e8e5d8270e4362cc18ed9cf412f064364316a55a85cc8efef5bec4e9593ca6161715145ca422f269866dab44ee45b908b1eff84bb99b5ea9a949e245fe305fd3fe56539ba9eaf3ad444d21ff13e992b169f76179ff4e641fed4dc95a5c551e53993884f5367b7d6a248fc6193d7d494c633f67599f37043b270960d7a7213729945f5412510dd4c1f23855bdfb8849ef9b44e709cd7e2c5fc11ba2e713d0aa9d51bfec555fa990e6d3a0b93c16871efa119b8e7424f70b27a3cdee4ff72a3c5ea6eb3e6fb3253ce4c91)
(br 105
(pk 8 23 0x3ef293ff5a5dfe72b29db06b276fa9b0b90c4764a0dd4a22c390923a3cda67a5c2e7679ddb13a747273fd8d2e58d92fa12ad0fe76130b995839586d857bc6f05918b8dffea221b3cf7b911e57ec4e628bb186c14f2ea12c6fb33d04ed34a60b63ff553b2acd9d73a657d847417db19d84cca1760e5639446ea9d7d90cab8404fb39455df6444e68276121014f02445f6aedd428a0abacef758a2b32a867ab8407b6f11f99534b6a0b592c88b90aaba8c0b953ce3fd9e7a60e6cfb274113dd82e98ee056a4b8937)
(pk 9 40 0x5e93c021665195526eca36763b4d97a8cdc34456238fa1d23036fdd12858da1f4f759160719592c0e22b799ea074cbca768d8022e1b489e61f13001e57d328499c7ac67623a6df331c94af1f365494471882391959d672aa9a17cdc3697fd72eaf4ad926521af5db7a93dc4733ab5ca749a4f36cf33ee6f7d87d6e4dfd11ffa9c2e3cdfe09eb76d6aa69d26bb1dbecc8eea89e0a8790df69b55a74fea56f97eb5160887c269c17fb8f088552e9f408963edf3952a3c5919d857e8486f36ab83349d72ea6003ce78376dbe22b3ad4e1c64b2da1703e74b29e3bfb18697ba9d073e29290753a5d9cf9bad36177d9104ccb2b0aa20ddfe575941536aaf9d44374330d0753a4d2702e3ce9fdea9b4954447307548cbf3890d8ced6a1fcc1a78dcb5fb13c10dcff75cb85c17138b05c8e1bb285e9a1bbcc1bd39d30dd366f3cd921643af18316fa121761a1d6262cc8130f046517a5e3c7626c19fc05d4def036323d61a8272fa77d61d013870b60df4ed0464dd9c2f95986d4271fc38c949a4b6486e5eb9129590c724e13d751e138b195d56eabca006740fe2584e5fad5d0e61a1b938620be4a3c3716321be0d6e9ecf))))))
(br 72
(br 123
(pk 8 33 0x6e839b907b06a93387f0bcd8a92cdb4f839d387c4d8bb793437321bc5ffc2217c60fff6389390eff5b8490f099dc555d169d26c514661a79b7444e736c37c63d11c3530ad61fdc89c6f4d4f8909c25d82eaaba6794586ce6be756b19b66738939542d2e66c38ab06baa4a4643895785c163505f58266ceb3d3b5e8c94c88e23fbee0806e985458de2504357d9c994ed3a9eb5)
(br 111
(pk 8 27 0xff4627bb18c5c86a74e56a53220bd4340ba708be92c543e26f53704c1cd1a6864e216769d248770bf0e13d7299caad74d24588ebaae64f7f956741337270c82c3532a7fff00cdfe6e7deb766efd934ffd70dc9c27829b25d4f55be2a93b94e82f6aa21396ea2ff617da1cff5b9109dc4a74388a0d36bbe8f4e63c575f393bfc0392dca168f4ac55534a09e2cf8bad1e451b178021886a651ee891862f54fbad84222e873bad6fa2f85f766e3bfb05c228dc4234d36aa0bf1eaa9fca21ac14e9eae4aa72ff33c2e765574db253ae532bec475b84c9e4e17a751f6a7f89ced6aab4bef298172a9f4948d4ffd4aaf17c7a76fa276ba05be9fc73369d274e52b5ccec2c477dd513e08eefb6a35c9dd75d47a1)
(br 183
(pk 7 26 0xfa5f09e8c8aba9b306fb2bcdc473793d92ad268c85f632295b91da114d3e0964845846e23d3385951b86a671ebad05f67664a2b744a9b0b617a908bf4e21b529cf983aa3b9d1834fd9218f2a9f53c2e22714bb7d1ee539124f9c93830bcd3e2e238bfea752ebd3299c238cc19d994786f4c4e3d392155ff)
(br 195
(pk 8 30 0x1b9ca56af6ea088aca23d0c4cefb4b991f6553c2fcdb083f8fbe98c5c078df64a949369354a2fa993ce2bd0755d43b0be8f63cb20facad61e0e9c5f44756aba2ced3a0f93807c7e0d3a279f1f5c44e73542a7224124ed53b420f964f51717a30591cce0bd303f919f05cbe05a6e10bd6e7a36c8c5d427227093b08b95ea974e83a421283af401338f49a23865df58e477a32b1bea8c1a7934010c44e4632351c8abb69fd5d1391b2ff82fa3b5)
(br 63
(pk 9 22 0x1aeecce6f7d13c8846a94e2dbe9f0dc9c36d1c104cd8edc84624774c5b9bff8648a7d3adf478ce54e4b535c4ea86433fe066df09bd53fa94e4ec5954aae66e9fc419227d177d9344e47c14d84f556b51c2953d189c4f320b0dc48a864885c4e0bebaaffad4331e19c48885a3dc8677c4f13d189d2e161f4fa7f19047aceb1cd3fa4aa505c48cb57fcff8f04a3c13bad172b50dc777213bf4fe20beec7245043efa9f1dff8a846a9ea1e7fe1298b83e2a9d4f8b0cc789efb3fcdd049e86606e2ffe537627555a9641e277259163904a3df05c663ea3eae0b13dda7d3a13124fa4e12aa092a0883375a5d3e9d32158f04e248dc824b246677c8fb53ebfcae89dc888959b990c88c791efb04dd1659aa5513cf8df72ff56a3c9ea5610ba09b624772b43319c4f465d53a65d69f0b52b95194e652e8f32af5545e13094f89c2ffc4da311bb7247da8677d79cff3e93c5c2d3e24b1a6cdd72df0f63d3a3b2709e0aa9be256b51c9cc3baa9fefcd1e9f40d952b665ee46175745922a557b45bec368f6cd02777d1e8491aab6cfa7f8b2a39b513e0a1)
(pk 8 30 0x574d5ebdf53a9b3fe7c2e2fb7d8df69736ce253aa552ae5478ff2a2cd5c2cedc89d76fb38aa954a8548dc8553d1e078b2735a9fb84a7c6e477b03a4afb378bd3639aa447704375bc638f1f3af7e9d3e72822f320aac990a8b4d9dc2b55f5854c6de8848559c4e763888a31ddcb7f06279c825da7412ce7d6d9dc7aaa7fcf94e2c7f93ad420cee671f6f82ca88c2ceedf078f5d69b098a845c89267e52c9cc7821a8e081ca2fbec261e6d8f9293bc9eeb1e99d6ed0d27c59669aa9dd39cba272248bcc99aaf40b662eaf5bdba6d7a8f54a0e8bed12f47d854d36aa12773b7d0584b39fe8c8f722703f7f07433))))))
(br 105
(pk 7 31 0x12d1c363d44afb760562e88bfc4db1ddbb7c398ef66bbd2e25ae6a85f0f538af230bee44aa52f6459fa1f6fc08a75e57b95a824e53d2e0f772ef161f6dddce956b4b59f2a9dbec2eba346a954783708617a919b3e95aba455abd149b281163d05bb494c27224a50f8ddae123d2a091ba3ff)
(br 140
(pk 7 19 0xbf0bd74761712e50d54a9b32bec5689d711a58242d07e8bf370be58d661ae52fc47495db0d49a65574963bd7ff0beda574963d09594b63c4b9b4a4a4a169b792ff1ea3caae52d792d5a4d0b72219da9d5a2397ec6ff0932b94d5e74966f5785d5)
(pk 9 37 0x6fbafad8dbaf51ac15cbba9334d4b9974ce703659b70336f8b13d1986ba5f89e7a197717339945e02ebbd6ecc6772b064862db31ebd45f4940f9946248a732af17dca3db73fd9c2fb9cee728ce3529feeceb12c546786bcefa63bed89f531799ecb0b33be29ffd3ebf3709eef5c7623f676c8e08462f2f8f4db4bbedae9f410bb50d122771525a945ecb7d9ce674616df414fad7ea6cc23b7752aba2216a5d3edf537daa08a5c9e6da7f76c86cc7a2bf3c502c273936ce1442e8168a36aabf17ccf5e27f2f71bb68117ff4753e5511d90d49ab56bbad96829b3b89267fa632f0e7144bd70d6e66a7f4606d1289cec8cb474d02239689ebf0b4b3db11c744dde97bb6f892a9d8efac9ed726858cce936af3ac3a2201d0ffbf36bbc964bd788ee73178efec9e27d329914609bd1d87ab461b7cc845bc37d19ba6966a85b90c90c6b474e7058ba7dbefb0c7beb77f9917d3eb58650d85f2446109a7aeb5c433d02ede9a940e957d398f))))))))))
(br 118
(br 146
(br 158
(pk 9 30 0x65d30586216bde2385cfc17c60285a7e0f8130c0a796f02eb29fc5bed922386a67cb4970fe1b1e40702c3edf4b851b62fa43d8266b52b9eb2f933ca88e176f9b585a5efc199c3b9f8d6227cdf6051aa9c2e23bc353af02d0ae7186536f5ea28e0f5ad183f92f292f7124a5833d05f1c5343ed17c170ba5266a0ed575e92da6254a1f3c92d9f216eb098e0b69bb8cf8721d0f2ccbb2c5693258ff41ee58532c3d23fd865891709a89f442b5176bdeed9f70f375678bb1582f8ef0c4cb0c699e18998d3dc3591d5e7eecdf36c8d0c4fb945db7bc2d0f8678bb799c83b753e1699cfbbb1ee1c17971ee98c1e2851d9e98319dec883f3dbdea22c7b7cc0bbd89817ee6663f3831a854172446780a891a7cdef64b7435fb3211cdeed090bb89ba4a4847b3e1a907f53d90e1063e6f23375641290ad635a0eee6586a35b19bc8d921f97d871c18907320cc1ab4358d8321224f8f4293e548387f8e2216d387779a6dfd1ddda3da663b747e471f41e2e9fd071127f6d9bbdb31b3829ba7aa6240bca58d9617e0e659ea99076788e9ab)
(br 160
(br 135
(pk 8 23 0x768f496373d9ce77107d9890f5f6dc770946697abdf4e9fc7b3272a52d269975ac8d63a9deafb96e149f42dd3311972bd4248d0f17cc77aaddba6539cdb04a23fa098382d36ca9f51a76e0c867d85a094f45d47ad25eac18f37de5ca47e1311d29f19c676c456ef51e82d3591a2c306ef37e8abd58c1e4f97d67146531dfba96dc1af2fec140fc1e7c67b7e7a5291c9f1e93e1774f0d2dca08e4bb75e708ef54f8b4948f4147ea56e8cf6c7dca7182672e5ab43fb1a9cccf6e8ca7cb700909b9ba9f6cd64474fec76117c65e641d67ebb)
(br 141
(pk 6 27 0x2c39e29edf654de794fa3a2f9cfb20fbcd5d445db68848dbfa3bbe47a7b1173c0d25815acbeb47b4da24b09ce11a74b58edf)
(br 151
(pk 8 21 0x7b1e6633731f0965f7fdda2df32b0f6a5a73caa984d64dfc742b3edf2ff8e451c893e2adf7b6f1ed84a279efb1d7528b189243653ee148f6012dd8ac67b3700ecb466632df2130b1f81af5ca9699e94b45be3e019edf32159e6a33fb3698a4a58af7b7a418776fed197ec76bde329e38a78e513cccf4a5731b8a88b0ce3a6307b497c3f659e63717c0cd755287f766fd93965c370fdbc7dc8e1463793faa3b1587b63f36c44fb8471d75056898bbe3de3369f331fd98ef1fdd31cdb3eec6cb593442c96da529b86d1491053cc0f2a0f94a1e2fa3ae7b09bf4b12ee7290522783)
(br 155
(pk 9 28 0x252c77d8d60d60daf42dca148256ea98996e42b32bb707215fee7ab74167f0f3f29f829098b46546d490f58a60d2ded9dcc567e0a46bd786e52f4f3a0e230b7f70d61f17d8f1b7d87c6158265ac7539fdf8038d82ab48cda1ba8d856bda525beb96c96e0a517866fc4b9fc5f4f0c3d657d60ee661a4f7149ba8f3a940137ff6bce7d8e7af3f29bc654b50773ceea7bf1e77862f8de6b3e5bf5d7064f701ba51ddbf238bce94f6ced32b1ca2095cacf3435f70ade633dcafadd1e77ee6d17c6b2eb83c65b9db3d3c9dba661533f21206c9db5b9e78c60732b090d0746cff44ed025a75917dce0f5ea3f3971db9493c5187a6aba36e88d49592538ca67e5291e2b0a1ce5ef8c0d9fbb1cb44684c7bd01b8d944d1dd179fd5844e5af762bdedd0368d9968d39c86a641df111c3db7328137314973168edefddde1896e53cc139677569978698e46d075be3bd4479a7ea3996fb87b8c3d76c46f2fdc3ea54090d9e31f7f642342b78a3987062f741cc1a8fd37)
(pk 9 29 0x6316fca636d87beccf358e534683c2a7cf1415c5fdc62ecf0a5cf57960c468961b7d9b48c35b787b729f96e32a7fd4df2937c1eb59dd092e9fc2d41dbe13ba728ffe9cacb1ac6b56f29f776c12a0efb30c2d79a9ccdad247b3ce4a59e25396c1853730983f91c632dbc79a878a2337d95a2ed98c3ca206dbf36dea23fadd04cb507146dd2e9f468773f32adcf999e516fcf2c184d2ef518fee9c778e9493681e3edfe79b337a41d33186ffae304a8e9bef6d112637dddb32a056e2dc13be8e9d778dab7794b8df4c6fdd4f8b72a3fa38503cc6dd0f38d6e10d6e8ef84bdf9472537a68e94bb9298d9ba44e55106df5dfdf8de77c525d29cc462ca380c8d98fd0a72a1b089cec9f4be10a9c277d6b1529e998673b4adc5f617bc6ec67a07f06c74bb7cda96b575391b08f4e76953ed)))))
(br 155
(br 170
(pk 9 29 0x3c30f32159eb948e5eef3bd92535574391d33db5198860cd8e4636919491e66fc250b69481cd574f76aee79bff0137e607a5f0c463ce0c526fd94a68a39968cc239f172b1de2f3972c14c51c6fcf594cb169cf60f19f756a598ff63c38a393dd5afb64b2e1edcc776c8d65bf3cc65cacf3d441d8ecfe2c66c77944ffb991af5258bfca17edcf216fd18ef3e27d39715e5a0e8a3863aaec9062facf42b0b5f60107867b0ac00beeaff5236cf14b9284324f88c48d028eaf33fd555c3d2f181c63ca519e32dc5233f9de7a867943d607cef396253d5b831c779caed106513ee6e0236d97aff8607a57df28528564f765a9cf18293ff95928943ef543aae3ee0c794591dfdc9de06df70399e8d8f8f80b1a7d51587b852ad1e77da9cdba6eb94f5a4a25181f94e5fb6e87ba36a8ad0accad25f71deaf33b2f1c314bf92f0d96516927ddfeaf33d5ab7239f9ca31dcf7ead638dc058c07fcbf3bfc3e57984be5148ddd1f24e51010168be24bb7a2dd21d1ce58143896f273b3c098f3dce0e6fc4ff8683e8a1e98fae49cc0fe7b147ef0246d13cabd8bda1e74c7ab72f3b1467f86451f2d92e5239bf31c79dcf17a28e52425397242614aa3a1ced67a8996d11465ae5fb20edfb24f8a7d962fbb5ba969e7791a68b90538af956e539e39f89)
(br 180
(br 202
(pk 8 21 0x29c2fdb18cb94077999f0cee88ec71840393ec5607390f03c4c3fa9db57f3ce8df531d86df81b0c418bf9ca43e48cdb5aaefb44b0aca73b67cf5fb349e52071d295ad1dc564a5ba693cb8ce56e918dde56d63802cf08e11c7df6ca7a21b1d56f52ef3ee87abdcee1ba7bea0d87a14a27dc3e6f358a74344a9fcedff47412847dd31cc97f21139b0b143eed9f0290ebc58c672b18b62aa381b3e2baa0f81c1ee01097d8bff4653ee875b8cd4e9acee125fcdd35d29ea513e232078c70d92d6f215850f7ecdd1eb3c1796fb1b)
(pk 9 24 0x1ea7bbf3c31e8c50acca7c4dfbf759237a9eacf070538c3d42b41c655e8e9f1fb7a81b1e83332aca366f3eec68ebeedc6ef2bec1f61b71e763191063d5070a4674978a26ebb6653da60f5079f378daf533cf8945e19bcfbeeb1abf14ba9a4d24f4fb986efde19bdca28fdb1d287a8fe94dba994a839e9a4aea96e523846e4a2dd7fa36ed634f9bf96a0e247a9e98bfb98b5e72e33eec0e6f17adcd63f700b03835e3bd5a3111b4cca7291d0ac9ee72e86aea613cb1de8edb813a67ef6ee54b07cdaa6645818f2b3df1c9fd6e11cf58a6fd9e2f0f4d606b23a9d6f8ef41ccef53ee4f85a60f4cf5b945ea7dc62dfaa2b27ba36e594861bca65539b15f78c6e8d63132bf746df78e0c5bf63823e92c34b72b4623ce1ffc051b5456409acca2c08e7a16c65ee4294b15bf32b70161a7c4a2012bd4155a8463ca83bed1bbae598ef6332a361357849f133c295d45183fd))
(pk 6 14 0x6bc73d37fea79b948d8a24eeb27943ca4e55d56ecb0a6fe6679893cb2c4752b08bec7195101b438ca0f3e3cd96c77c41e85d24a42672a8fd)))
(br 159
(br 180
(br 145
(pk 7 22 0x12e46c5c0edd03bc527d8d55a67bd59635a5272c1d8b8c6eb90053e8ebfd7b8f2de0a4f29762db84729007426fdf0a36eff4753e67b159641c8b3822c6f5e54fbda0461b435e4a5ba6efabfcf646a3a9f3d53)
(br 101
(pk 7 31 0x79b52e2601cf2cb53409bcca4ef2ce30a5ab94a6b2ce294b5e2f43841afe7355a16a130d3eb71929c61b66f2975b98ada3993d69a31ebcf1ec3c61e2b0a4b3290d46bc19ea46a632fb43)
(br 57
(pk 7 27 0xcaabc26c19b5643f92c43a2bf8254b54d6e219733aac6f4836cd2e6d1ea9bfe9c6d8394a647a8b339f34e2f7d8f465835fc0fab368541ee748e52bf46d7919c44b6bb75920e7a6f0b58a0a7eabcd9992ce8873fef10bc0dab465cac5619f5ed4d1865fe5eeb72ded6c52ae0483fd1f186fddf653f287c65fe281430bc2d5fc496fd4da4de2aa79f)
(pk 9 24 0x7c55927dcf26effadd1d03e7ccac5534b8da2cd2510b6ffd4234216031243f8b400947e894dbb94796d124f147401cdbf6079781f3e23c180ce521d39ba8ebed90925b80e3e60767806461f3200e1fd7f160fad6c18bc1e03234dab2108ff9885a25c7d3ec307feaff03752253ea300c5b1426a67df536d0adaaefb7b3782a8406998c33c9dd183fbea193fe5ecda2788bd4c2dba970789281bf9bc150f519e242af33f49fff755c4355cf8bf89b476cd3e3d5b85a9bfe3a03d080c8ec82aeed2d5cf2998df1d219495ff9e2e6656cd5ad1ca4a52a028cfb1fd654c46777dd5dde2313bd750a54efef536e0c46b9b755a72b6981d7b9f62d1b6666185abe9d55c2158b72e910cf21f688f4f14b83d0842f1c518de5fe3ce4fd11b956ec91e903b74ad4329108865b3e25f4717014fd91091d315a84c6a7caaf7b21588d9e6d5cf060fe7292f655e3d07a11dd669f3cfb6e83faeba4fffa15b24b67ce7d3ab2ad0adbf64b4733cc33d89de6b5303a5))))
(pk 8 25 0x1673f7cf3230d59694b0d87cc5334cb27a724f9bd2e8ea9d754fffec546094f89e4da06dbe9fc852d7a8929f6ea99dc6f3cd2fb3124a5cbf46f9caf44a7dab86a1ee1637e0ca2949e68391a7c4643c40ba2b41fe83d2e12a753ab631dc23a8ede2109a8cdf52e3d42b1445a7aefdc82529c5252b23203a199ba8d144bc51650de94b6c7a971906cb7ba88712cb7c43507d026ed94bbea7eace54a71fd8ca3744c3ccdf29780a8aea322f1bc6acb0f63d2355d445e147e5a429108933efc6fab6317fab7b059bcc33d8fe1f36fd5c99b6879c0c558a70601fd91))
(br 161
(pk 9 27 0x260b5bf05a7e30ffb94fec74fa058c7df7cfce7e54ba1252f37d1cdbbfcfd64ce7cde1be9ce8a3b19bf36f29ff6e7a8c41fc72cb72a63bcc8578b830c684fc6a0de5607b47a9f87cde0362d78fdcfc2bdb539e6b7c2bda973ca7cdb1b7cafa4a47f2d5e82dcb1f4fc0db7cf2ed36a5b8cf35b9ce6b12d319539ff3ee67d20f97364835faa9496b99caf226b730dbe09b1e907dcd5d442039ecfcd396799f34329adc51f52deeac963b19f337bb6cb7d3cdca35b28013d9452ecb3eec736d92799b4f987ede64d276ff8dedb01ffe6f0d5670619d10bd5a8ebb5654f3e0a77cffa673865c8de5436ff86ad25f2ad68e1fd2d018f9f32bce4ded10360f4fe813fdb6c1b1ce74237b48bcb2338357e31a50a19108dff1e52e850ad6e0276ffecba76f8dfbfedd2f8e053caa76d8db42b6ffc31b7da5fdfece1553bcc72d3995db4c09b9738dbc514a1f4fa5a039022a729f8ceb70c4a247fce705b4cb3bf8314cdb13659955a061aafcb831bd94a542bbf98ef649bd2e7e1fb681e3f59df00c4cc843f242b63ac87da28711c442386655752beff8de8563279c3cdbc3f2387c7980e21a56fecc86c5af37)
(br 184
(pk 0 0 0x0)
(br 189
(pk 6 20 0x1aae6f96e162adc7bc6e50b564fb308fec65e63a8e33fbc6f6d1185edf8323b4ca6232f06c6f3db1bee63273307ba9f31b06dddf)
(br 165
(pk 9 27 0x1c85aa8eed41d2e3d3ee379cecdef0873d729f194e31cb66c6da4a72c1236d46b4abfa15322ac7f36df66d6eb4900239fbe53ee3952936c7fc6368cee4672528f1b0b7c3edd149f707394291e9917b8de11dcf29f778081b42b0a52e36fd4ca36dcace6ebd5bf0366711b2c1c6ddb9eacf510cc4a633edc88e1f7d379952e83a11b5bafaa8e7dc32e4bc5d5b63787d1b6f81b41e7f0b52e72db99c6432a2f3bcc7129291fc430db9d25561eedfaa2b7809f7f537e189954e6cfcb3f7f979c0ad1bc29f1246746169e5071e87d0ac47438a9ce179c49bc0dbe8bf8dbe1f86ddf12f7be8be7f8498ef3fc26738b94b8e4239f87e72eabfd10edcb77f9c9461c0cc513c892f38e572b7671cbfe5c72e2157ca1e14a25547036a73ff2c013ee51612adbce73d7e80c86047f1be7ecb4f8a9f7396eaa3bdec199355c339eb7fcef7bdfe1b557e778abec4944f3be15adc472f3717f511e8ddf61b6a2c67e39218caad7f0a461e790c470a5f43e3f918cd21b08c87c4372676f8782923999bfbd1cc1cc2ab5e986ff5bca1bdcb8d5ec2fb6fbe87c5f3dedf3ed0cdeaf17dca12208f6adcb765197f9e6f7d3)
(pk 6 19 0x8e9b060f3baea1f6ee10de3a11c771ac91d37f4c0c6f7cc2ffb23a036ebd94d831a85f023385b560fcddf67b6aef9596e9b45ebfb1cf82d0be7bc2a67ddcf11efcf986a2fdf)))))))))
(br 139
(br 170
(br 155
(pk 9 32 0x3132d5f0730de185abd1eb5fe9e4865257a477afeb583cad18ff5a5a3e36fd199620c3f4f71b41981363317ae7f4851d5383d14fa013e9f58f8c1edf93defe210e332bde6704a67f1771f7631f18ef3f2398ef79efd0d5e708df4ced765ee0223fa81633b8099d7a67b7e23b2dc35e68ef12b0981de188e3e2f0f259657e39dc6239169ef4de53c30b4b531dc160cdf58425efc8e1088fca167e729bf43c70fd14733e580ccc8c20f3cf1de7734a30b49af0c3fc912e28efdd7a5cfe87e81d14430054c7916004e53dcb3c3fa5378687d732d2cd7bd349931decf4a34990bddaf2db6e0fe57b7ea7ca37fcb6e81178df8528684c0ee57691de2f4da9bd6c87e5eb3a7b88e86610d862f7ee6446dd56abd645ff42c42db5d0f385fb87913638cf4d5e76e12e70e3f6b95e1dead4676c831e67c1e51f2eccb9a11199c5e739ca8d6d346041e9689)
(br 161
(pk 8 26 0x651aafca5919f0ce5af23603ba2b0acd9946f79df95ebd512f52cbd239a48cf6f9630a285492b9a508663e0f745685626eab8b7dfdeb47f73c3658a8525126b24ca28c9479f3c4e70e7ee738fbf6aba3a51768bd8ed110bb9023e63d39dad1c22966ebcd57326abe9137bf856d5ccbbf9920619dfbf60e4a37e3ecb239115e8703fc30529677338a9b7bf728479294ac711d854d4e6c666f04b97ea60c6743c0903a2409cbc84c65b443f8669cb1471cce430184fe89f0f1521914ee4b41eb22384f5fa7d30bcb688a788f84372a1d472c225be94bb252c2735388a648613d10027f300faae856d255be18d1f91080e7cdfd8a7baf3f0456f117d45e8756b172d1b4ccdaf93c54a1fa12f43d1d098a5cb2b5d)
(br 189
(pk 0 0 0x0)
(br 182
(pk 7 21 0x3159144336ca0da4cd98d8a25cf1f8e42755f9479ca2c1983d757408cdd284e592e92b9637eed5f155d111ceb8a1989f5558cecb5758bbf088f94928b9ec18febce219ee50988cd81de7a25efc9bc633de61f30c6fc4a5c8acb388f773d5aa528b5ef4477d)
(br 165
(pk 8 30 0x6ed747a3983ab4ddaf5ebe88cbc3fc686849a6556a0e8d3eed19eb73cfd18d172df22f153f790661bd18df4bcfaafba2f7eb18438cb7f7fee6ca0f741fdbce63436ee5283304779fb068d5ae78bc9abd23996bd355ca592a7d96dd43086aae5e0660fd0d14723fa80997bebb50e8d5e9f558ab09c89e518c7e57b9422f60ca244870f0ad4f8afaf29e56b6360d4ed1c1eaf212948c0845da814fb474b4e5b47965819b79fb855bddac18bd3e813c9aafbaaf42b322292ded2353e53a1b7ee22288e438997)
(pk 9 27 0x164df81988eac07aae6fe15afe4f99e3997468b44aba6f7eeed4fb183d022a53b38a0ab39e89f8753bb56e2af5228fe537298a3d67b5d0c557114c243a313cab20ff2e43eb8f5e4a7298922093c94a1246c513fcb0739cdeb21185662a2efc1f97328de74beba119c268710d575d15a325825c29690c3eb21eeabb19aae8492b7e8a09cbb5ef4051c3ce4411e50a7c3662976b99f8318ac76f875e722a87e50b38d9f8aab07f430248acfbd306786ce293199d8a0337aace72f3ade4a60d9447ecd8114aa11eabcc2234f50efa22e310f198a9bd8a52d97af2cd99d4c9796729f75108646a5e53f0266abde88d0d64549687728314e8bea4f7369561cc6bc391502edd434f57ee1325a1ddaf2077b689119b3f3445cb3299e4d00533cc433c92e2995aeb79b21389cb78cf091488a134d0ac9bc1944bc47))))))
(br 166
(br 164
(pk 8 23 0x4a4ded7395fb9ec3e6e9f7942dbcce55d735fde92cfe60cf389fc2f061fdf3bf183ed6fc3dc6a0a460ebc58f55d4a4f70ac37a1a713ea76f64eab8a5233e3297d76ae667ba9f437ca604ce895643e7b0cdcb179198e9481b7e53efbc0fe0ca1a6153aabeb9a4ccf64203912d74f79e87a075602dc564be6fa676e87bdfc3176c09794e5abcb4cddaf0c42fb830a46fd7369337cefcc19e8a7af03126fdaeaf4fd3)
(pk 9 27 0x192f6d13c044bad30dae7794b955d295ec62594a724a7258fe64c6c14d78f9f483d7a99b24f9b1c293da1253f7185748f963211e37cc060921c700754470d7f72accc2911ac8ca59ca6394852c7af68fca99a484d2de501aaa67b0ce0da25e2f51a8954db6b95d23a75bac1918538403f4b1f191852d130664a2dfa9b6828051209e5596abb78f57afdd8c236fa77bc1499368dd6db5f082534bd658485b4c6fd26169219f336ac9191c472e3bb4fd3e48c7bc9037260cdeae9f331d5b5c4753a9b08544b3846ab60c07a160eaaddbf0a718f84734825d6e0dbc6236fc8038dad272d466c2844a44b81c1bd831216597872cb6f1edb72476c08290542f91f10d30fc8d9eda21f4fe2d15be02a3311f0621c23397b9a0d456b2d77a4a8e8c43e1ae0cc84d178c55a149ec3fd2c187c645d46397ca0a87e154c5e4342edae83bd957455bd4ddac199d8ed10fd7876fcd7b2c0c7c9bf94a94f6ad659b45eae8735f4d0bb496f98b))
(br 182
(br 151
(pk 5 17 0x9a147cfc5e6f38a7ddba6af33d5d649b48d8a3d1563)
(br 161
(pk 7 17 0x298fbbb7a535e37e106bef26c070aa95858f96ba92c4267292fdc54875d7d109cb961f57a9a755d3f2987d294d00729d74bcaaeade79e582beb099c4b3f11a290870f0d1155f331155ecb51386a6ca22605ae56f389e4265e1fc190200f9637bdfbf4a49baf49496faae937240a60de496711de755d6d)
(pk 9 27 0xc217ca5ef6ccd1ab0bfb4f7d925254abc51dd0cca296aca4935ea6fbd2bc0fe8ed56b662426f53c479e53d4aa9d654cb2843f43575c9842d0f0bdcb308a9493bb074a6517934a24a667f4faf232fbc61fa2a239348d39d8a439fcfa066f5383ff717526a7f1af58aed53611f07c2fc27883d4ef79bca279aa67a899d109e5b41dc4fd710acb98c46a5d8479c56ecfb0a9a3a0952e0ffba46aebca2297a041e1148ddd7bc0105ac2e6f4bded4e8918ef4013e69f40a9565294ed59b472a6c619e7a2a9492c629fcc7569d36c94125455e87f46974fa7564860f769ca52ba8bcdaabe1ace534941ecb4ea7d295933b78396799c3ce65b3cf01f9cf3466d37872cf11e2bc98472f5607368d7ca2f07e0ce51fc482d659bf5d64860fe6d619dc93dedd1e22d4fa3aa70f737aaccea7db308f4de79a3bd360d547c1a8de1ae588aee8d81adf98661a529794da57ccccbf01aecd8abaf409f6ca9cabbd1788d4497090f2c9dbfade1ddbc6f3f794743f9f0dfba846e9f8cde5210f6cbe84ce56f3e25157412976291486bc6f692a56595ef8945cf7d4b486f5c884deda6e98afea188ea34bd32bd4d96510fe3f29d0d831e8f85)))
(br 174
(br 164
(pk 8 23 0x529093ba4f982d6152fc94bea01ce5ae9868cd0e7d999334ba74f2877c87b80d293bc66395e4ce9712094380d5df792922a74a33d2eda5ccecb73f8a1c075e386e4993f226115dd93e698767276f19e424dda6b2ae902f9a2a1cbfaf5076929cbb244626bcb7c2348f7cb18830ccf77a2b2454e180707b89af55d235da69533259c5757115cb6492cb9f324b2927f872f1e5c3749d95f8cdbf0a426f51789fedc63295d4f5ed83dd9c791233d582daa972bd29f78e57764afa61fc183129f6d3acb6f)
(pk 8 27 0x558628c2f38b9484d25953aaf0bc6210f1e583c106e40cd2fa4c6e5124cecb1c653ee1aa0c5570399624b9696ca4269f64b45ef76ce2c7597d61a515785ef2adeabcd1f95380cca189183cc1b1bd5c90b75f318f2d81c26714e8d6c2b25127f388a592c73e6ed9cb788cdece06354263ea63d0eeca72d38a79518cf9fc65168cb6b4753e73a988cd6158e3cc0869214526763d28cbe192913f8c51890f5cb5d294a5433c91de7776a3a16f6c6500c498ccd64d64b972c6e90bb4e4f41499fd4ca7719eba1695de1a9f593ce1394caaee306b456376b1de1997e9fbb0b6616bb58df41ec71f3b635a9b7824871f7daa297957aed87d7543b0b1c8676df35eaaae9bc52fcbb7f49a2f6ba5e853b6e5a2797c849ddf4c35499ca514a5c6f9bb))
(br 186
(br 180
(pk 8 31 0x5879dcbea895a4f5a6974949a7a9ace5495bdba37995745a7f1e9b4d28c620b67155bc18fa9f733b910779de178ef50059418aa955bd5e243497616949f726b0afe6187f3382cd6315755e00dd47342c3f8fd648ae8b33be8df9263ee9559455659fcdd5744a88f229975f52bdf285a54eae9446203368b7d1e8b4058faadf284f996aba728eb455a438794b648ce53d2965260722a75291fc656d0311665f418e2e319d4c258a6f1e83cf8ccf78754d25db757514401c7a6730d5aae9b4f2d21af74decd4a5bf1895d0b575650861ebcb35297272fd394027348e632dda464174c0b5d33cda252ecf462fe66118eecf5fcd1a23c51db1aba1754358b4c6179264b780a3fd4b)
(pk 8 24 0x722f474abdd5d58a22f299e798b507fad1cce55d3ac84a45b834fb099e250fe5594ae4abc6842a0945879dfb15b4ab57ac8398b53c6cc2167ca2ac87f03394ca4a5ca9cc353fa255e99c3f9085804f53d4017285dbb198f41e720a1dd0ca9ab90eba55b6e901ef59fcc90a421065ba2815bb4a5b8b0ef8604e53d25aed7a90f6c796d7662abc3f8bda3bb4f211bc9ca29f48674bfde8234bfd42f7aabff721df3d5c420624229da13770abc1699c5a251f3060955452352904851182978cbf4171b2adf50ec213ab879f2d74ce036f))
(pk 3 5 0x4cd92c5557d1da3))))))
(br 135
(br 170
(br 151
(pk 7 24 0xc48667bb0b8ec1f64ede2f45672e88bcf7adc040a3815a36339108b783e220f7bdda9f14e10bf91e51fc4ff2b4adc198cebd61111eb753e5e21af4ee1f6e99eaf40bee1583e9f7bd66981fe7f1845ec694597)
(pk 9 28 0xbd4b8ce83846876ebd0bc48872e218fe94f97acbb717becd2251288b753ecf8433d194e6920e3fa30ac0b474fb093bf94f4bdd1087c67dd2eedd3b304a13ec11a7429f6176c104b782b8c7af51fa7d074badc9b1fc73193e3eb776dbafbf78ce9b5b87f1dcabdeed99647e99267a4aeda7d12bd71431dea866d3b8bf360f117de839b67ae32890be8867ef6ef7913d7ecae8bf8a31e1df4447ba272a6c5fdae4395b9871485f5ae5bfa9e6d9af467dd9b40a0e9f37d90491b1ebcc565b740e685af8d832dc7f59172caf4c70e6f57f8b395d107ddb21ccbcec3ca610fec93387d4333cd4b4867ccbc3672f866b81b0e67ab1a7e0e51fb147660363d2287b5e5e75ee4d37e2e00a3b2d0d92f0d0ac2532dca8388ec926a9dca0d5a65eff1c43ae92ca763b7e7e31ded71e85fecaae1de1fa1daef348729f1d98bb54a2f7d94adfae777de886cb1fa5a53c3e92f4a3b31ae1dedfb954a6be868f4860085267af60edc6b8014defc9ee14a251e9fb91d5b4ea56ef6c60dae14b247e9f76ecbc333d8fe9f41f7d9fc5763b87e998c2ef553394b82714de9f0fbb4728662e0def57b5ca23f7d7b))
(br 186
(br 175
(pk 5 13 0x7ed73cd7ab1ea8c85c14721f55d23797a5d3e65)
(br 126
(br 98
(pk 7 28 0x12cf4f4e5da76c240e70ccad13bafe8d3e23865d27e61bfa1268f8a237b1dbe9cf54463d63223f33b691ac0202517eaa7f3299d8df321c3da70a7c9f47e35b06dd32adf09dd011f3a52d6bb4424ec1407073236129224b147a3586a62b454391bcf74dfd9556415a4ce769f6f19)
(br 106
(pk 7 18 0x2f848cb4892799f668fdaa0fcfe7d773382f6e34982a511cca11cfdf6b99a26bc66f017ed93e42eaa6afa3da7da085dd9f263bf9490185c828a4f7d70cf734977d70dec0c7e4451b11dc340129ded8a67b9)
(br 58
(pk 9 32 0x21c243c36171d99408965f296ef538967240d2878474bce6124d2474b8c63aaa71eb5c7cc281538be48087c97832c8f4d14b9f3287a16adcb7a57f30d6f4329b770f4f0e09848276d3e7c5ee6dae929975719ea540e22b57fe64d8d49ba49ae511fbcc4192a51dcd097361adccd5e1c67a94e1c6c4b379d1b68aef617d289202fb3b9ac13a388a614b2ae4d81e3ebd692653d9c3289cd1ef5c07236873b99c866499c7b7a4633cc8be5cc8cca8d8d60fbbd8c474e0605dec641f19827347a2fa9dfcd866317a73558dec18bb1d8b996b4d5cd5f19bb4aad539665a8d94a42e4d5cab92d77689866c326c008bdeb47194a51f3917cee17d86bd05dce0f68e0ccb232d9ae60a83b4bea052e16844be9f1062580240e18b06fb4f8930cce68020bbe94b837da4058e1a82ea2c9328ca81de670d0ffeccf4df9)
(br 210
(pk 7 19 0x6ab8c8f836bd20ee955bcd701cce7dc6bfc99d6e01c7e4bd22222adc2efb639833299f8ac7e01baad2b718bb438d3042e7b117edf50e14f95edccbfc6cc0e1d8b86a7b5fc068700af5aecf7798f99c311ccf1f361994013d8fdf68dae67980d0ee683280e30cbe1afca36221fa5b94f6e46b)
(br 184
(pk 6 22 0x239e849dda4828d8a4d60c14c67e41174b2abab44bfa20a2e6252432837f3000a5c10d50ee6a36fb)
(br 94
(pk 7 23 0x155f330631f939a27be30040958ded7bb1dba673eeb717df23d6939780a5de1a587bc6f884534a50311c5254aec7b16adfe9cb06766517ca4a1c0380da5989bc9a23ae661ff31d993e465297e71802c22e1e02ed2c2d6379de79aea653f)
(br 82
(pk 9 25 0x4110757c6122384ff075768b3c353b9ba32d15533c1f07e3a5d653f4a3387f09bc32dd5b9dd3eed0e231197d8470ddc55cc36cc9bd14f93e86379f0687bf8a7aa0050cde8709bd31b742ed25cab74949ee7c58ef572cd9f30a5d271b3c01438471a936e1b271de4d9db1bb4c33787d920d98f7e410d5dc0099e6f43849f311ef6fc4411eb942f37730c336c56eaf50e46bbcee431526b945ab7fa4d9db82bd3386a877d0926b0623910de47f2e4827e07f181b3b9c9a5368cde769704a3b43b7ed25e18ec7a0111ceec64d60d2f025ad3ed206cee54dd3b44af57c8be6f26b067739286801321eb398cfc32fb8c47690c558e2f9da3f549b01c732e7dc6441c9c64d8b96b4d9caab1a4a3f3d25c8d3e146f23769c9da17d87852e33fe9867cee1a8866312b283964a9f707e5c82653f4a63c3df89023d3b8be0f631911cfb93e2eed0d463cd80ee6bd9049fcc74b36ba8f40121b26c19937845f14b0518c7044934c6473b63d59194fa1d92ec460ac16b79046a4d80ce09126d85c98ef3f26d047a774b8be7dc9bdd31dc904c84b188e633f268c42f8353d0f82992642467e31f88e177bf01)
(pk 9 27 0xf33cde1f7d292b74d8e1e130d75d5ceec186a2abdfc32833574809c34620be25a5f5ca97193bafeb2b70bbee4a495542e9b32bed75157005e630ca823056cf30ca486a726511c54ee70c55d837da071856ffcdf6617b3cc312a89184623f885cee079518664e1ad13865fd869b834a0ac09057b80da0e7a7dc64c73f357226927cd837db247f118c47d256585eafb5fd1476e87601799945c96acb4de9f566a94e122a969bdf564c6a737b4759815fce47307f14d74809bf575ad85ba651f9e6675eafe76d9ac94e8df6721e972aa5ce58e3d1cded83f6ec223fa2de05dcdd614b5a29753b0c0b7a0bdcc7c5bf22bfcd8a521a250692eae6aec3315557a12e69a49a4eae81c7cc8a40e6520a4075cb5a0407648bdb27abf8e68d4653f421a47ca91b0a0e22bf9556ed988ebfd38e65cfb004317a88e6730c4ac9e18888e7a32c94d740e33c34098105ec8f4461f2abd5fc1483eea5cb2aa826ae14827225869c8264009fb3c96b458a974d9bdf502b33e691dbd5c474dbd45605074b85c82ee65236170d1ebece564bff287))))))))
(br 105
(pk 8 32 0x4181613ed69b4d984a40b0dac8106caf033461da3892f517fd9a1d53e69c5e7dc55d13690dc94e1e4139bbcaaa743a74a95e9d2f9f443ab3e3fc7660f6f01a726f5de0f1539d3f9b60945f62bf74f8db37643dbf772657d9b53aaf04a81114faca09e98cdb1f9350728b94dfba1e8fb36245f37be5655e8cbf87b62fd41c0dbd4fbb7577ace88a8928953f9b6120f538f56e36b9230a0953b741e00bd4da7dd653e3d611700dbe94e86d57327194f8ea53cd4b4541e65aa2071cfb8b98ff768edf82503c2b741763bedde3e6cc1eb2dd13dd5b4ebbd3e2f8fca7af0ffe4bdc7d9fb088e436eb86b18b9eb8a0c56429560e3197cab5f046f3b86802f9413d2ef538be5eec9fc3ef597)
(br 98
(pk 8 23 0x9aad2436dd3d8f720d36aeaf47764de9f27f59870bfae9705f767b3d167b52e6d72594fa1fe9a52e3d5939194fafe69fa5407adcf5da7b3baaac8be32c69727ed6fa2a8636c6f3e7853e436319222fe29ffb5013685087d2f95fd07629a4f67f3b5387ebbd0e14c37d3ee59095ee595be0c60dcad635b5c7e651105973ea1ceed1df661977dfca89622d73b986fa8643b788637912f984ca3)
(br 91
(pk 8 30 0x397686b4d8862e1299c9b2255820a397b2de7f36d8a0d67b094f455a71ebcd144c8f65f0be72de3b2732ba723d550ca06c8f55ce4fc8d8b9064a7a8f42e21bf964a6cbdcfbb145f19b719d548e386461aebb63f04a727a0378a6bc1c140bebba26ea82825231e89cc877236f74a8ef571ac7e82e543abaad60c8a4b1dc7330b66adbf89854908702524925eea1a57441a5a52b0e88bddebf272286904960ac43839b6a828afd30a1d074b5a2037f3abd4e06820fe4a4b94bce0a61fb3e11b9057aaaa054a9f97)
(pk 9 33 0x14e1f338c84361fc6c50b55a452a53841b45f6452fb0d8667c1fd983ede53de82ea7054653b902815ccb82757b87e8755da00d8b609931774461e11bf5ca3d5748d947719453745dec3b4f5edcb4adcecedbd42d62d51fc09b6fb10e0815aef5383f86d5d17ccedd21c487a8ced37715c87287a49b8d801b705aecb7170c516c16eadcf34129e6d21733fcc551e9e665575edae9b17c8c3d724f895b98a43f533b49d8c406c7b722399d3ed279a6daba51786177d3ee32b76b911ca24e57e21ee28f68672dde5561b20701e6296955dc0cbfb9f579c16a1afe874dd52593bd3f88e226daef7b1ea9e04ad8d810fea4aedb145add7b04aa71f048b82ea2d2b7bd7c93a21aa990c994ef7780f32de56cf96e7646f53381b7ca0815b15cabbfe896550f4b4bbd19de1c323ddd3b5c93aaa3b5ba188be583a727dda241f411f1aa4122c53e91c9a510f45dcb7a3b6e9bd0e0f2fe3e1))))))
(br 202
(br 158
(pk 8 25 0x1553f87b9f126954be679d3d7c32188bdb10bb19cf4472bad7c735d55443d57a74daba88ef563e28275ec3567abac3336a5992cfc8f0c3dd3e5e7d730c6b36aba517cfd824a4a8a7b1dec88b8ad7f098f55d1fc63090d4bce35a5ac841c3867d7bc3c19f67875ed242936afe55bd2be746b3e223a1d8a329b66964292fe3fbeccd5eb19ec886b29c96b062d07ebea884495ec21f12525ed2fe8655b257cf9f5f6039dac67a552f8fa25180f1ab3824c33f87f22bb60a5e76926687b9f133bec477b157099002fa8a381b4fb90127ba1d831edf13e6c666be5751dc6a23e28778564fe295eb1aead2583227729)
(pk 9 35 0x6b3badc255d236e99c0f7fb6ea0e41e5d3e158e393b4a7943dbd3edb64fb782ca8fd84b1d2927bb0757e95674a71ea758e12726f1dfd36b090de1a5d7a293e88b7f7d8ef7a6f3b1cd753e2112c1b1e6d3ee51e733c01578bced4b6b83eee2a5e760c141e4ee3aa12e7e7f49483f6c1572b190fd27f9d76dba255d1b4be006e045eb3f6a9b65e70259fc1edf91a3ced776c296eb79f68cce1ebcb550763bb6a733bedc8cf05972abed8a1f3d274d5e1cfdcbd8e5573cdc80be725d54f321a4a0af899ad719e79c62c3e0c06457dcd88cce1eb91cb84869fc96a74bd57da0ec61f5744728debd83e8fca42a6d3a0f727faa9286afad574d917efe425cf990351f8f78a5e776de1adc6b5e93febb1c87971eccd56e99d3a9a4d8e4eefb2aebfd1188f4e307cb84b79729c29867c6bbe7e9f78c1e67811294dd521a1d1b7caf47c723963fdc9b1225d39aececf72341d3e5f1cbec8ebc63cd86a3f11df67a4fd744ffd87cc91))
(br 210
(br 158
(pk 7 19 0x258faa806ea8fbf68f99078b2908b15bcc54362ab7fa92919672a954cd911a3b5174aaa18097794b748da2b2c52aa18eedd5fcc879f67398a2d76d64f8a0e5ee4d05c899cf9aefd02954fc9aec679b5a54c3f935291fad617c4c389a6d8286a12a77d7696605a4442ed77dde8a55fce1ca424de76aaa6675ff5fe46426224b2527b56bec867ebd43aba23b06cd)
(pk 9 29 0x374fbfa62835fb577e8c5fa2d1e76391aa707e7ea8dbeda0e2a99ee5bac59725d19567f7b014fddab7673efc311a4a3f0c794d3bf25ef43f767d9d9f30feafc8f74c7dfd0f90d5479d83098fcfa3b1ffd852eda5d4e633f94778acda9af0c94de9495fc0146d5e2e6393fa7c242b5652bf8bc0ace33879f477aa8605148133f87defdd02cb855fabcec72924342b614b863640f85bd179cfdc62653db74abdb11afdda65c29252b2ce29edf70119e158b70ac2fb7ac7725ba984b66de4a45fefe2a4af5a4cadd6e022f3ee7c3127f149cace2534e9f0aef5c0533ebbc31adbf4399ecf70a447004f986aa6c557aa8fcf64b9d1bc0de54bdf3ae3ee12a4a3f0fff6ad6929f252e560cf34fb8bfe8ce967d08f6e293eda47c3797abdec23e39dad153079ed3fbdec5053ee2e2079d22114fa0554143e97695fd8333c293287f296e99))
(br 218
(br 106
(pk 7 21 0x120e9f1b1dea2585046159cdf65b35b85ac512d211f37b1565f754d733b15ca3f767abed8e22e5caf5da42f94fec762a947e3585223995ba1f972d605a7a64b9d88bb58a00b06a62735af7e052fe4304f624a5c86c517ddaa6b2d79f27cc84fc111ccb8ce4a7ae969ddda33c1ceddf98cce47ea8133d7ab73b72e9)
(br 98
(pk 7 20 0x72bec7e4bca4eeed7b26d0cb29065f1ce92522fb39f63dd54dbb60b8c6fb70cedd37a9bba6cd3292dc2d6337a9855fcab830be275c720a6afaef93399ad22fd74c71eeae28977b0b41eb59958dba3d856388ed27a34e3267f66f63a6c9bc19e1be61f9e70f75c894e3d4d828fd075576693261599f)
(pk 9 27 0x32aa3d155756e799344759328d666b5d2e722ba77bd3cc47066c1ab1c246b628ca08f7ecfbdf8e4423e6f33a99dc543f91b146428669cc4dd3d2c181e1f5d49a09c6630b4f3329f69a15aba564497edc8e65c83db532a8a88c3f04f44f7df92f8a391e98eacd8674bb4bec8f5cc6f614826433e976aab1465751aede523b448f754dd971ad835362ac8cb1da796ea7b11ddb338d34a4d639f84cf9802dd07f8c2bd4da11f093f934f6676eb7986c8f66b5362a5caacf05af7b14f89ca1a88d5533189395bc237b72b93b6e54f804dd35b198deae889e769787360d6f79b62a26f1d54f87ccf29fb6a66794b1481bd154be86b20b42984f78f8f61e6688e35827b564c6454cf467aec105f30dd5393382adf1b14da817c99e1a8d6632a97dece684f0605238090f482b74351867f7b394d6f5638e6980d9f1539b1999c8a00b06358fd0711c9b8a97df894c947e83aa98c8929f0c67be6638d4c74d253cac1b7e97056932965576c96fb17c12b747a9f41d046b43b1465ca639fbb)))
(pk 8 28 0x3ed2a7ca486a1ee3ceae9cd5531e89f0d7e87b91c17b786650bb49dbe43945c4855c80268a196a94de721ff2b436a9f36e39ed0dbfa7dab6473baa6551f9e6176ee389487dcb8f3f800d5c52fe1f68f3e29e09e8dd635e9bce575d73cf487cf94f8955ccac570d004f311dd88604a75ec356b8ad509b87b4fa7e9fc238fd8cc79d07c56e93e14c25594e90df361e3eb4fa93718f4e526bc333c7eec59d735ef4f66d84828fd18c73ada5fa48a3376c537b4efc62bb48d7b6720992acb879bd8d7f60fb04296370dd24e4d0de5349aea9a375e673497b60cd2c759df934477d986ad4d87f07b091))))))
(br 141
(br 143
(pk 8 21 0xd0baee0cdca7af4a63b786f4042d53483769b6550d86e9a76ac8dc9a436972487bab8460cc19b956ba521fc9ac37f15e6e7dd569c37030dfec5f110dd4cc8f417eb84d554cd749652163b77cdc961b92e1cedc67c9146edf25878456da0ec637fa43bea52010bc17852922196fd23dfeaf203fe588a5fa42cbfeb86ac916e2f7eb21b99019a4882dc73d9f3430dda52e3d5521b6eae62f99ac55de32796d)
(br 175
(pk 6 25 0x1bebf9da65ef0abb7154eb71737551bdb66715d3cd146e1499ef68732cd6055dc5818172b290d49a220d62d54cf36852c2df3388e0c1fc707f5c7a1265e9)
(br 151
(pk 7 24 0x44df37ed36c969474b46fc73e6b2c18dc5c4d136fc7bdba2e05f15bf94351b594cb577ec116f03094e0d043f91c663aa112f69218b257528aba66abd7af7a2a1c45f60fca45e132686a67b15ecf79e8379b90d15830b80dbba4693767)
(pk 9 33 0xc1bbacd51dc5c125e96805b8a578d60b9483f6433ccca54a5df80e78b8317b7efb21a3af6c905b2d1c345d0efb25c14a4865486d922f4cdbf4b534444e62cdac22482ddf11a22efe93ec45106657d04e62f86d20db3115fc0b6a8b3df3f90cba9f72192906c9491438e6df4742b2e839299f3ee5a249074b08f8cb2ac1b5cca6d614388beda4269c3e45eabde18b24245f578f449696bb0818860d67999525005ea8da3abbd655d4f88893962cda6cf7da45e17ba2c2fdc399b4062faa3d6907892bc06688928a9d1564987199ea2d078a1a3f31ccdb2d0d2c70d51b117dcb083334312ac94b53e3e56d3f687a8b9e47f6fd8331c0d8b3da2511095917a5cdc3ef04060b9b8358362c0b45cf6cf19f12be888bc35896f0fa2e0f836b21060b8fb1cc6f96c911165fdf317bd5aea71e951492483fa4dac2df1150c176f09b70a81b20e0dcf36abd84491788b25bee7114d16fa9c862f4cea9cebf80c2641116fcf66e6d0f9045ac9bd8362e30ddae3d7bd4e12d27b67))))
(br 143
(br 170
(br 155
(pk 8 25 0x1095e7e7f648a21b3d57b7e42ad47f6ed2692d8a62d329de27699118b4af1961b6289cd5d5b83c256b43f6cc2c517ad6b71f9e232b25f31d9678a1d8ace0bcce92bdaee5fa63a9c59f65be39f60d9f7aecb2117c2c5e725061ec396eee33df75d17f08966417f9ef105b94fbb71687dd38036e16873c5db52dac52c39cb5dd272b2fea18bcef51ca8d09f65e1797ceed1ca7178cfe504a146f09f4419ca095f53343ecc0950efb64138a6cc25f44e62d2cae6c5439f7164385af179)
(br 161
(pk 7 21 0x869c22169b6af2a633d2fa139990cef88a36fee5cdf08a6402095f4b7fdcee96b1c23366f2168bb70879b7d30a8636e0942d3c50dcac0e0ef6926e5cd9dfd5a29e5f7ccb3ce99a50b17d421e511df601cf6c5229be6401e6cdfd7bc9aae4389bb445e188ea77d578195e7db230f7c64edc26abc3866b706216fa9d0ed2aea5a19ed6d)
(br 121
(pk 7 28 0xc7b746eda4a4b6137e4e6f5e531d4a7725994e7037e188f062a31efd6f7331fde37d1d918f6f2e57a280db39bf7aa0f8a5bb477bcf3225c5229ec020923222d67d60cc37c9e6c24b6fc4b13ca8c44a742db3651072957c665fc252df1d73628cf83212bd732a12cbe3e373459b2925937f8cf48dcb37cfc47f66f)
(pk 9 23 0x1f4474ec7c69707bcbc63f73c96c66a62fdf31deadf4ef32f08867b2356b637d4ba9a309222a14355d17c06f90ff4e2aba2b07da110bec62a877d46a19a66c1b1cda511fd4714e84c362242f621c708d3289bf3389d788aed1ec451909ca22b9b9e6db1f08fcdbef37bec6710ef8fdca9b42f12f56ff2887ea7dce74b45f20c436737e303cbe83887b321d4b2e09c20fe4521f781e64619a280c1efadf110269d831434545fe500ead30667b415e509bb6bf48c229f950c43425dfdb294a9ae6b87cbb0610c834b99ebc21df106a6234fdc2fa11521efc883fa6606d8353d9cd944defb1fdb812f7d1a6611d3a199c65bea2e125db443139c395e846ff472232c8aba2afbda33d39b30a8bedcf3788cfec8fdc4389a4b07225b73c4ca4b8cf8399794219b392e46951845af67eff457b7f9564dff53db078c466c36a5f958e673d9142a670090bf7530afa949cb288fcdefbc5))))
(br 186
(br 176
(pk 8 26 0x24aa30da1b7233f0febaed6fc3f5757ba5070ae8a8936d564a6843a2c934a18bd7a795bb7eb25f0be0a6916bb3cb7d65ba85ce65e776b7e7c43f94af55aae9de31b48e1457559057989cd5d11dda3c89fa02a3c56383dbcc4b49b4ed8eae9e87cf290d503b1f5cb755156957458476b802775e62994d8428e425f1d9e85fad1dd90f549295f6f4aab70a35c4bdabd8ec50c3762a0a52891e73157b7357b24359b1e62c3f05e93237c48591adfabd4ac70feb35d45)
(br 164
(pk 8 20 0x8a7908d2f75d2b22538592613d76252aa2d0f74aba2f89666faacd29a5f4948b4fe7750fe188ed832f76f281e6176d22c796d183a5368f77cd3aae153b728ec547b6eaebee390e618f9f6dec18bde28b48d7cc1691bfbb5d2e1a87ccbfc33b69119ec7b884ce2a1692e7b8e178bfb0d47c8085f22e071190a94f6d9bb58e67f53d42aba29db5ef6f0c025fcb77a99c55e47f228e1abe43f8bcf9f280574adf62b4b9e4552dc189)
(pk 9 32 0xc76f1bcbe628fc862d1bf1885b6ab75072698e7941c1282bb241e933a5cc763b7003bdd320eb734e3534bb1d18dec52a92cf65512168049ad223b1d6ff4c5025c3ab5e6e8020923ab52edf253a54cf304bd9bada2a1ed2e79bf76fadda51979c2d4943544a14ce7a5517d4c7bc34e51e6969e5bf39ddb33b1d074b8a487b18908e03a9abc8df30039e5b57f1e2deaf53915a585a48b3484827f7218a87e3d4653696f26be5c36ba3794c6ceba46e13c9f763bb6dd4ba9c858cde436f6672ba2cc36e696d3b5d8fd154e628694964b1991a2a673ee0ae5139b1bf73690b1cedba55a7b230a120fa50cd2434ba3394cf7ee67550b3b4bb1f145769584df5e610ad36fcdec96290d99c8df3f510fbeba829cd3d8152d8e239d87acd1eeba3cfc8efe88cef147b16af37b947bc1b2867079de95923633d4db55255b81f326f0dab845e8391fd1518d1b4851544d28f9b1b1decdfae2288f4b55c4bc1b1cd3be36c955d1534b7adc778a69a54b89dec666d10ccfb9b6a8eb73b167ccc87b4a54cce7e63d2f934a688efaaa11d4ede057ccf01555311dda2f17c7a693a4488ef36be9bf083137eb8de6d163dab5a44736b5c7f4a698d91)))
(br 166
(pk 9 26 0x1bf2111c0f2436fe3bd2f95f67e6925856f7d552ae1529aff621b7119eca4466f3205314f2df46604ca5bce0525d902be6590346c4ba63e4067ca16b5d753e60cb3adf869f3f55d516687ce9cd8425565b321b7dda0300cc8b07a7ef607fcb291901a9c3fb726bdeed3e484f7544708f644b577a153b6a5c96fd61108fc59cb36aee48ddf937bed5d694b5736ba4a01cd88ded4cf98d46ae00faee1a1fd357f1e73d8c6316b8c8f55d5bdd44726c6a11b4e37daba16977bcc9aadf613f0313fc50beb70791aa38fc293ee6f850b4b73269ae9a5aeaaa642b719c36c55103bcd4369c29192efcc4de2bda0fd19e4ba996d19af9b25e05ccc81c16293b818a8fd8356ae99a99191dbe53ae847696f38f98d1dbfe6fe04ccca6f8cd9ae1a85bb416b223fca52b9819f2fb53576367baf)
(br 174
(pk 9 30 0x165a409512a525e1e6ae86fd85eed9e9f7135a7181a545bffb96b660f1e89df0a4969f3150a4cf6f86a6db1bde83997d52560d4c2f1de49a54794ab8e7bddbdd0623d60d8e6541d4d655eed05e3107b1eba70da50a4fbc92bdf376cf2b767145ec7be52494627dce50d6a9358eb2a6149f35bb75932e7d8e53f75176e5a28e86996ab1c2925af63bb2c199fe814e91465cf9877f6f7a9addba3164b1be9ed18c75eaba4f743b9724c25ff97493256fea09fb2dc4224bff2be8f3835eb7d2e5bd94a7199a4d3349d24b848beaeaf41eff60d48cf9d33efc33def5d209c92ddd8c66c7da6cce2fb06a70e4d26de5beda6f211521af564cf494db41cfbbd4ca856dd04e934d7b493da8852ca431764696ea37f34eae3d818ed6e1273fec35450483655fa116dc25bade19f49bf06637ded9f6b760ccedfb18bcdaf559df11b4cb85)
(pk 8 26 0x1faeaad19547ec9ee63e49185267b491ca23c59b574dd093dc553825639e4bd11e0c359711a97aa0491b0ca58a3cfca310251a9d28f230d51e909e6ababaf29be4680db18b4a4b77146791f492692d2160c06a8ac8ac73f2bfe97508f8aa23148ede37d36796e9ceed892688e288fdbbef569bd8e55c5230f3efd2ff60059ca5554a4e5dfa4a23945f47e4cd8485360322b0c77618719e9bbd0491af51e7036f7a5d193461b7957ed5dc91e609b0c131fd5a37d7458db1e7ca8955d08fd58a2412ddc6253560e41c258a7a2337bede82556bd2e15ec1f9bd545f25b24f9a5dbe3d237b326336c6d9e68a517d0c8d4de36f86b49d26d)))))
(br 145
(br 155
(pk 9 25 0x7cdcd7f09883f5bafb6fdfb8287dd7aa177dcf8863a526521fcce419d1f3294d17c134a61c82fb1ad362fae63f2693ece1fd3ad2440468ca52c4a509782661af32d0b660f372fe5594886749a6f30dc11b89267252a7d9a290584772f886c5ffdc0d079bc49d1cfb616bb2d04c542729bfc71f97310cb406c56f9cb1ae6f4c906ce6183d78f9fec7f03ffd878cbc562b2f37ecbd99ca14ece23b5721132ef17d4edd0b7941dead3c3511094f1dcb374fe66becc753978d67db2c5df4cb837a658dc55764fd054d8866c504dae2d0c93765f2b19bc971d23ace7dfb2f4169b8778d7c283b1aa3b2c731f6c2bbc4d965e0bcc56b9f2af705a710d908fc505e43d5e7cb630b43dd735f66fa659f93fdb9f7bf3ee0e739bc8ebea0e18b2482297935c7e239f30c5f7ca33d9c1ee5d3344bc677db2c2fb590d85a14dd2418b879f63fc50027cc297db5ccea618b1a6ca518e1a688feeda36c5cb1af974daae524de14b18bcda63fd98a9a7d9dde41e68e2f614620e8f7a6582d82fb04a46791fbeb5cd7af64bf70c45e0bd865a5ee6153b9ca7edabcf2bdaa23633d53344a68df78b29ed)
(br 159
(pk 8 26 0x799f9a7db5c789157f43d2a9ce6f29f75e3584ce1acb1747423048dc60d1451fecded4d2e1fcfb6936b1ee527deb88489297ac12349b3959f14fb43979f6c5112537f00e7c50e4b0071fe587f30d9787fa40672a6ca48b868c745577bd45ffb87f5385ef5d2f21ef7eba30dcb7b8c2a3fd93bda4bcd0f70c48d7a98ac31bfdd693aea223a0b94e94f299cddc9c36c56f9e38cdb534bd781f8be30fe0943f4a74b152ea76e8f1b7439b669b414e819af55e790d9b14a8b41eee671256b3dbf71dc250db94efa047b8e8cf3e4eeb98b4d6ede214a48d5392cf66f2285c7ac53cabc5ed577aa0d5)
(pk 8 32 0xfa2f72d368ad1c5fa23b8e66d60c06a73664837763a9cfcda3bb60d27949acf6ff1823c6fdd2f36afcb395ec57a5c5f3da32261bd1ca48f4796cea9f677148df55ea57ae2bde8218b25bf3d8f5aea70a44646522f14a774cf4441894b1a0a5ddfb4948bc925415e6e558d1d4a53a06a9d0eeec246a0af502ed892de3de72c8377d208b4e069b4d1d070b6df5362f2a0d2f7c45241ca5eaa537bde2f13edf538bf8d8e6d610cb94aba4d1117d02c7c71b28806ee2f4df685e43e34fb45daae84d7a6d8f5028eb0b4726a52df0be29bf370f2bc792f11afa269d672526fb731d3ea7579ec45357c25243f83cda3bce84334ee398cd9efa9d874729cbfb57f969be6f872efb066db43470101937b44737dbc261fcf1c66d2128b08b5a49dee70f583bed74bbdeb7a6dd)))
(pk 9 33 0x4ff293ee86ed9e52e0a2f07c8d508ee91465c2b708ef85ea26d0bc44f6dedfb86b5c2fc11150482229517c55fb37b666d4b5843f4e0340708fca7ca08bedd21b37dfdbfcb20898a3ef209ea552efb37945ef6fdbf5e72b3996fb6fa4e518c5adeaac717cab5e37dbb7caf676168a5a137bda4cd8d305be6491235bf5b9b5ae7b617bdce1ac6faac21f7bcda059b41c51cf110a82c56eb457a23bde6d1bfed91967edfa6c45ba677bcf410f2c3f047e223d5b99c5edf94699a40bd36ad0ff558aa655f39146f82d284262c1bc45c683a536b70baa5522670fb7ec93df69f29a1bda514c8a276d6e9a1ddb4f283a9884db04d1595acbebfb094e3e2fe2fcb63617c5a0f0169c475fd033e3eff9afe07ffa94bc333e08bcbfc6c830e46cfd0cc24326c7e8ad5c3e6f39d4cbce83da5bafed263c133961f803bf38689bb)))))))
(br 120
(br 146
(br 155
(br 145
(pk 8 24 0x618e96b533af167d7f5e8bce5725903319e9dc3d6e85ad9adc6b3d5a34cbe2f7633799c5f3b93e6f63d7237fc62d335dcf69ce03e7e5a3b8be4365db65aa3b1d3f4d7f07833eb99f12cb4f886b9fd7a337b58ca67a16b24948527e0f04c272f5adc6b6ebc8425f37bde1aa0e16aa55e76cf97bb14e700dc9e6ff5bb97e8452f984844e6f2c56a901ae60f051b5feedbf73792c1e033f3e6bd3ec52fc2fe395e1e5b57a8d46c1fda4f909b477ed9681861ddd4137b18061e758a67c14dcd7b2917)
(br 217
(pk 9 28 0xdc37b71956ee53b52f490e439eeb96714af09586c12ff73721d8a679e6c2d737f5e396e469bddafdce74b4f3539bc36b9ac41c6a678d70432b23d4607bc441e7d3f8c85a990acf437c71f7c527d8f1b0f46f8c9f780f2a0ec54a4def94feb71eb245e274b0cb0d2123098c342563b3c2f8619ebfd6479f7e42c7a920ec5820793e2c262f91acabc858e061ea98024682c66b3f3b4094b2d296a93f1f7b99e251547633cd0236abd6b4084da25f8599cf13959036eec9348b5ae35a0bc8eb42b308d6fddf3bf3f1459e03792bd1b8c36eee6d5d41ae7f1812af39845a798b93e5173d927984c5ebd212293e77af10e95b87cf1025b2949aea90f1e80c3d3cb927cce83b256e4635cb4619f0784c5e83add66ac33f2adc6b41d4cfb88ec93785ff97528bac5c285fd7af43e720aab07a5a4279ab59e5ffdb)
(br 109
(pk 9 27 0x9696e6200f64811b70afe64d49e23697c54bfda3851d634b01da63dd98bf17e4bc30e23aa927376d93fccf1ac5b186af78cf63bf9401e7f28b258a64d1b9a0e3d0f04e61d54903f261a553308f986e67ef7f29ecca90f331ed1cc324ff647ac541c3ebfb4d594cf243d91ebfd0835b9459455ec9324c57bf370d70e42b9fc6dd2432d3f15632a6d2734a27eb99baafc30441d9267b7e2f852af548c34d6b994504fc9c33c176286b0accabfa08626f32795a42ce5672ff52277b4440f0ad057f72b48f4c8a5eb1e9bdc3439fa98edeb28dce52798bfd718565fb8dc8d9b606ac94cfe4fe8d11a4e67907c53151198b441e5a84c2f22342d2f717f472b2daebf04ac91e89c759b43aa91ea992ccf5fd750809f831b2688070c3c26f329c31ea9d921036bf87e5275ae6af62b82324daf90a4967e0bb3cebd73435e630d3ceaf968ce61b9fc1ced668dde8d81b635fcbbc9ff08419f9cb47db3072c9e9a22d0fd585)
(br 235
(pk 8 24 0x237fa9bb4a65be3d783d7fc23c9781abc333d960f00aea2c79bd3c44e9498c16bd6317246651375e741d8a96fd42b1e279188bce62dec746f6b8d43ce958a5571adae273427d275488e97c13c278a52f93ede87e8e1c462292de5fb8daf13cccab75323b7ac54a4294aa95b8da8e97fb406d6e467731dcf7ffd1dd8507474253f36ac8ebe977b14647bf9bda7ddd3b45f0d68cfebec95e5fbb4f22733c5e377cdac25bca273286aed2f4a42d52afd21f07acf3e45cf9a6438a4a6961680feb597f9e45867f58fdf2a7964a58fae7cee9f2d7fa5e828be94b0c593cf39be9f396d74b4c339125dc76f584d8ef0f99a0350b5d566b10be87de21e62f484b23c27917d2d10d6b998d93703)
(pk 8 29 0x7c87c1d30c67310d6bb0384183f98a0e0f05de98e5f2f6ac14c546591307f2d426b8f6523e5d67ac519578198e5f0c4fc96e198067584c5db9d66fcfc5caf513e4dc03ba9f2c9eda09e67a8dc27387d701e064279d485f2deca3a0fff90bb6ee17dda46d7735730e77755b9e96aea45075f2463776b6830da94be72776d62b19e20948ce701d92fc3eed83e2d290b552b9b0c46386d7b2b99861697e6d0f8507eab22bb4e6ae6c65f138585a8e97e1f1b42edd521a96b139cd1bae75e7cf6c152c758bd30ac23ada82d713985185614ef6485734085ad2ed7d57bb65fb952979)))))
(br 159
(br 135
(pk 8 29 0xcad297676e9cb14720ac478d7f4137956a1a5b9be04b7696eb15076a1bea0bceee72557f02b7a85ac683fd074a7bd68b7c379070bfab145481f9b229d1ffb66c6d35e0f9cbe9fe16b153fafe2dd36d4aeda0e82eebf83ad16f86bafa92c83e56987aa92c9ac45ae0f271bce4033d6e9ddbf8452bb9bd02bd68bd41d61126d1a236ec892f50b507fa6fe2b0d8633d1fb7f539028700e03258736ab892a57c9bd4cff25a0b5c06a57caa0cf3538071e87e224eeb7d291f29c1b37f18ab673e34964968d4c2d73df4db629bcab74679725d0db50d138483a6d612f)
(br 87
(pk 8 23 0x4ea6b3ae637b35d3dc2af335c6a6bdd4a2f929d864b659182d2ec209565f5be46bd948c909ca45c3e0b07b7c3e2b3e09decf130f995d64a52c6181acb45be46186030781b5492c254e533e3860362b427cd79f8974fbd54e0e81ffe795e9dda21f2335dca983f6edf7d94abdcd0671a9c6ff53c89c1d68a9b093e0b3f7ab74243ce2e46ffb5cc7f4c3656ebd1177c8c3e759ae8d84d144ef42c6228d4e7af3593e01db4618a91)
(br 126
(pk 9 29 0x723255073e036b84c9f39b2670f1bb65521304a16d216adf193ff4639f7d0b54e970b76cee6d8f49219e1e5132617d092b21e133b9ce8952bfc13ea5ef4b23d2e86ccd77aa6d2b9be47ebbd4e51460b27ecbc81e170f032e9dc66c6c26b209b0dcfa76b9ead7bbc16e882ff2670bd67e9736be92c9dc0cc4744a0f12f4803d3a158f10322a31f5185216655ad8d0aefe225be83d6b43621d643ceb33df29733164ba038119e856fa651acc36cd779f30b6890d9dc06d7dd01fd6c531986c5a97d3ed923821f99e2f3932cb8f3018fdf26184c969472abbebf340f3f36ef73c963f187f2ef4a6cd4b3e5432d9408fda2a64f89539c31eb156e2eb66bf8ad6739cd09909cef816d207d396f12bd58afa9f2a32eb8f867e898ccbce19c84b77a513afe30f09eab2849fdf5e9023e1e62e3cfadbec9590199e1e30e08294775)
(br 171
(pk 8 25 0x13bd41d3e6eb03a46bd5f5d68d376983a337314b24c625fe15097fb9a1f819d6670d6f6c318635b282c471fb761584fe49fb6bac0d9b42ac34fbd9442b6b30e485a8cd8ccc684af273ad92b719258742d6788edb8cb74ca6d0b54d3ede3d724351885f8d52eb7501277979ddb6e9bc4ea331e733ca3f2378b83f3580c4a83cba1f00d55d15be461f938aaf3e6fd902debf91786b421acf387f92c3461a3fc6227c58048ca21a9a2f9b19acce2fdb451a3300f2445f93788af617cb0522a3cec61764b7cdeb21f9867d8603519bac35220a9442ade12af0c42e7d0b7ad9eb988db5be3d8d55223cf00db6cce36f9e75c1d920b4f391a5c7b3d139454cde289904ee6632230db4c9a965c1)
(br 180
(pk 9 29 0x8ccafa21167211d1686268e323a45b58ac6442776119258f5185f6e02b5905e1339ca9d7f2582f4afccaf2a9104582f184763359cbebfd6e650cf167b6f1185fa97f8707bcf0b7db27ad31e2812c8520cc79c679ad6b1de72f2a1bd8ae9cce7233cb9e2d225fc919b4bf614743cd153aa56e4ef1b57fbe210a4cf345b5d617e45f4f88021a93dc542933c6b75a1d4e665b2315dfdbec23cb6be44e262fc2386a7b33c8ab254660aa4404821d681d15bafac646d1649adf27cbee7cf28c93599ee6888fbbd998dd6bc4743c0c1e85ff99e0781b9e61b719ef66d3fe98f17fa0e3d537d616ffa9cf5f9189c7c2a548797ec6af1139a6d30e7c6716b4a15a9c6d2f0d46b7a85cbbd0bcb74c7070932a98f46d9711997d085e4f7fe1e57eff3e26f1b4bfc33e17f4e3e2995b71b5c82f22a94de129f75885f1692a8e919c97eff61074da1e089e57ea6d9a8099424e5ff522fc8ebc3694403f373)
(br 186
(pk 5 13 0x7f133fac9ee825100467a59ed46609d70abcc4e2f)
(br 228
(pk 5 14 0x41c52f33e623abccf139bca26ae7cc52c56f67d359f72406f9)
(br 166
(pk 5 16 0x1d07b6825150f91ee65cefe36ef831a73648cfae09c66e8abf7d0d318b9caf8a09bc7beb)
(br 207
(pk 9 31 0xf6f9532ad7079d7524b092fd85be8eaf55e1eebca65431036f92404f887b994475e73fc24bf6d19ee544a06d65eaa619fd6de44af6637fadcbf537a9c31211586736785a9803be68d9aeca4bf91bfac0db4995f2465fa9b1de119abd7f1ee1ec485a18a28ea33115a15be43dcdea668ac7295ed8eb2adf611ede54dce6f966830d08cfac8e18eea4b79536d13f3c0b1ebd83dfe7cd4df279d398f999df4de149f111ccaa2329457aa73635d4c6da2e9f052fac619d8d79dfefa6685a1c9dfa4dea6271d775651f30a462617c4e57d32a896e7b3af944e137c8f73ae9ccc6fa2e5d48f7305cfaf79217f131b6f6cf27b81f0ac06df15cd52c92884b19ba29823c8cf289eca9f284e19d6da3de48f6f88cf15826b8a419f5d8de77a15b8686283cf780852c93d9c3af0db7984abdd66d4142b0a4313e3733ac8e3eebb29f67c679d6f74e673c5c4040f3e4a818f20ba5e55855e9f0b139087b9aecaa7301a0b24fa2e23e2b1196efe63eaf10a881e3135c073358cdd63d11dbe3359e22c119e2e13fd04e8a2f0c5069cd8d926b)
(pk 7 22 0xd113eb5d45eff5fd8cf655847afaa630af46f2add160f53b4afcafdf19e8c53b8606c6b6317ede5e72353097db20d47ba91f0c3ebf90266f728623d796d18de42f2adf0367fb929d937879c2bf2cb299fae1b6ea2e4127))))))))))
(br 161
(br 139
(br 166
(pk 7 19 0x3eaf0980d523ebfabd8ad7a0f14a9472e3fdc61cb4098f9c32a42693f7518560fb9a729edbc619f1f977d90735bb1a866bab1d7e63f0cb28d21079ca3ce7cc8e532a73b8737d5ac1ed1ed2c94c84070781a9f5100796b6821b73579cd37a5c96b23f1a89f6d2127)
(br 180
(pk 8 30 0xc3368a414bd56e7ac4af3bc6446b3994dec69ff7e6fcd6bf829c0fbf786c762b193bd51d12a7f1388ad6e7937b038f391c30fc36077c9c8a99dbf3ee65cb2a39f75bb2d522731de6b33bde1af7e0137ec6359f763a8cccac0e170d647a730471adef008f39953dc61a35a880ac2d630f8293eef0c8d319805ca519f299c9df489fa672841f2a60703e1a4094dbf35afe4fe29f70bf358733ee477b4bde55cf0266b7bcde47791a72eb421900b038c4338c9cf0d018021f07caafef7b3c19379add6e1a65fc99e732913dcb200f59b9d60f9b40fb2656e3bd49ba674682d7253cb477d230ca8550ae77519e46a5a426fe98a965dc67dd5ef00e7340e9aebcf93e7ad750c5ca7bcde6b1a8cf0ba2337b)
(pk 8 24 0x17759d75ea6e554b2ce199ede23841b951298bef0c4a2cb2a150a403650d5ca67b712ee6a330cef6daf4855e9f1e7e5966782e06c732bcc077440f3bcb45e77bca857944b03facc8eb1701db96f8a0be39acb713ef3359159f2610f8a4ce6e54bac06e557adc7b1f21288168cf6f11c7b51ed953b6311ef2cebb98afdfbc3659ba8cce50d4ca16bad8cd3e1779bcd1cbf32e76d3e3e61743c423e4b578bd7f2a2341e2f3bb089d8e6ecbba9db6d0d6c666744a9711591a79aba9d6f30a5f26d09b1d5e038729ec83e9f390293cc55ec6deb6d9293d819a26b33fd)))
(br 87
(pk 7 18 0x5276f6b4cf929793b44041f4557b3ceb871bd0f8e57b6c454c9f186554e7bc0c1f4500d3f655e877983895451107f1c79cf9cd19ec62279af56eaf409dcbf95ed3b69afc8425896cd9f018cc67d64810f474e2548115af27ed62fce78702655ddf484d653225eb4baa3b1d7afa33e1c967c99f5ee43f6d)
(br 143
(pk 7 17 0x6d1f8bf777d3cd73329ecbfb7d84db3bd78f34e5cea43fd176c2ef68db420f4b22aa54eb22e8c567f586ea237879f2352feca75e59f30f9b3dfbbb8cf7b0bd731b93bd7f2948ef7b9435329ef7b79950c8fc09b78ba32a925bd4292a7903)
(br 173
(pk 3 3 0x7ef6e8d3dee22f)
(br 151
(pk 8 26 0x768a561ed25c01e7d7e3ac3a35c09f9d6e719f7f1793fbe2fc7c1775aff6e3de3e73818f91acf10a4fd440ea7feb32987b6babde469cd338df8e6d87ecf9f28acadc261e2283e06a71780387ac9b881d750fb03852a719ecd820cfdb6f7a61769e2a75fc58c20d20c86cfcc8eecce76f90744066dbc97af32e62fe618a54ae7815f684c79d79db7a54ef8bc2fa73b47edfd98290317fed70c7999dcaf79b6bbcdee786aafb25cc1d6faf4deb21e4fb9a44595ce7d7a61af8706a033de1703fac3567892189ef70cce3e7a2079b91de00d9e290261e4b6e9e28722a5d5275d92fde686ec35cc67dfc619106af952852bab47184609d675cfa5dda53b31d124181a3ab25f9ce53db96ec33f7bf9ac37a252e9794e82fb9537d64bbfb4878e9643c0fa76d)
(pk 8 30 0x4f83587e7beb9f5f855dc9fd1a61fd4733cf363b94150a98afb9f86bc661fb3cf363cf9dc5a0fcd62d16cf82daf9f38a15bee22bc5317e4da036eb679d68d13efb80d9ade693e2ea8e30de6e58941af17de532159f99e79b38a777911ec1ccbf955fe334844278c3f0561542df616ccf358cde4619dcf33693f8ab3baeea53153deef2e3ba5c84497ab94dec6798883ac2469b55e87738151f9d7afcfbd32f391a15633c6a8e6799c4fbf37994c77578bcaf688d57aa39e62f6fb099d8ffc4e736f6c4b388183442e0d97b9b401b3d1ac7c5613f39f3cce74b87822a96f93f8461a75e3cdce4fc38920f3b8aafc076475bcd6e9a2e2ed91adb06737e6912b8b4ac954b9ce277a83a2f2ce16f87c1cc3c0fbb8195f7a15c6c7369b76ea7))))))
(br 158
(pk 8 23 0xe70f758c63d1112b22b56a6538f93e6f326520ea1c44bf9f1f1e8cf675fc4a724dbc6438fc3e26642fa316744d1c3f45f8a8bfa622ed475bec7138cf292cfd770c8cf4ef46fbea5cdb3eec7642ef56cc6b2fca68c444ec25acf6bceb150bbdec66d2527aaf33d07114b9da134f4867770d78dbe1f23235c415619b454b88be2633d8cfc4e1b71af4e36427af1293397eeb3795777dc5211ce516f88e173eeed8bf6f1bcab66ed234a47a42f57d6979)
(br 160
(br 105
(pk 6 18 0x25a2a7e7ee241d03db4076e647fcc546bd1b824e73d0bf12373efdb1245fe8a993f85be1f7d)
(br 126
(pk 8 26 0x65ab379c5d69388f58a2481b36c3e259bcc9fe0fb5827183e0fa5097fb7e71658d6734db62e88cb19951b3783c061d9f39caba6b7233b9ca46c124b59ff5333cc57736dbcddab42b19420d8a291dc12f3c63889fddb6fff1efa8d38cca8dae661ccc329f097fe898decff37b17e8c633fea9bbbd467b783dcf3dd28e78aba5a5d73175c603915195192dfb14ca7b0f739acb55aea962ae61a3679914261bd9bdaa54743ef9bd0134a659fdf)
(pk 9 26 0x3d8ffc7faa62fc547f8a3d1bc3c6f3209df33cdf195587db47bc6629cea8ec77c88bdeed3eeff0544b79b6bd03aa53b8d15e734415a7cd60a489779dc0adb49f2487ff236d9edffa55dba98557e6f9b4c8ee388651956faf59419e8d0adbadf91bfea71252d0781b6f9cea61136993ed5adc6d5d50ad129b69739cf20f6fdda06d6e5fa98c8a4dc7a0be7903673a5acb5ba9c25b4547fbccd69f2977cdd3d7c97e46bb58b8ec8379f3cabd7a7ccca3cdb9dd753dbe83eab6d20fe1be46b00ccacf00d442611c52e65d20e7ff4e72343f32190f05fe53dbb8dbb708b741f3f37d3ff11aac965f8cfbabb4c35bf658a2f617f74d13f079958bea07e7c7edd629e4eef53d8bfdb1a3feed54a7f62aef6cc26a75b80d1d3c97e2fabc1ebd2347773890ab4b41edbba27d86de359ed5eedadc9ff532be9c77cab3dc216f561fb29bf0e9)))
(br 184
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 171
(pk 3 2 0x639bc371f)
(br 91
(pk 5 12 0x1e1b1ff919f72891bcadabd05f6fb6a0454cde7bb586630eac35)
(br 165
(br 174
(pk 7 29 0x39f4b292317bb45d409541c7a790f4be17913b70929033b67d2edf0f885f710afced3ffe9b855bc839b646a5c1b3183c5f01a7d9c462f3691a895be1f2538c076e33847fc9c39230f836427ddef72adc7225ff4c7d9f7aadcf52f9f7fc81237c83c5f049bdd672dd7d178bf20d7f4b4cf2a09a6afab2251876e035333b7cf281253f4bf65)
(pk 9 28 0x9f379b48dff42b1bd181e64f3eb3748e7397e671bc472bd3fca03370ff7e17c4a2fd5e9fdf0fc7ce52588e12dfc61e6729f37d39d2e67f58483a83af5be5eaf6fdc9bf3cc6a36c72c7fe739fe24120d80df52e849f1b9da7981d15ab2f225790fc076fc855203cb32ced6797e2debdcaa33368075471e919f7fcbae327b8527e135cd521a938afba92e839864b2fc64fcf30a8cb97ac2a8406dc80d94329f87ee5fe12b732de74c7fe31fa7ce18bf6d5bb7df43e6727ccb312bcff4226969fe5447799c8e993f562fcc646af4bff938ee3707973275ef698cda6f75be99c2b56729f89d4d2e5e2ade67350adbae1a2390bde5f973328946a44841e46655eaad2ea9019e5be7be7c2a3e329906a47eb367bf186e6b2cde32b2edca96fdc307cdff20a59ce7029f9c63746452a8eed5d45f6fbe9bce68cc65a729))
(pk 6 18 0x3e63b7a7dda031f41ca28dafe649b5bd8e46bdc217d3e838aaef25b440d82b078e5c24f8fdccbdc65383c55bebd2f2e635)))))))))))
(br 126
(br 178
(br 143
(pk 8 26 0x4cef56e23ff76b9e73d14fb97b4ea92595a4b2a3fc8acc55a55dc1766c77ae1e01937ff5ec91d80b36d2ed8c9db451d09987fe2378b24bf12ae23453388458977a30ccf7c3c68092c85dc77006e7d0164b5d524b866a39b688c85cccd1452adf474ec25857a1e2675a7fb0d731926e28c42a7fb0ca8b07a9b4bdeed54b15bec20b426946694b7d37ec8f44b92d96fa55a507535b8569c7adf7694ecb090cd843fee71e664ff768e978ce46b86bea9cc2a2c4741dbf648f41166df4f32a8c46e28f36f0d5ec54d93ca1d56b99cd2a43d8a12213d47b4b452ed9871033ca34740fdf258c915da1d)
(br 139
(pk 9 28 0x17266153b854612f78888c7dfeb7eb7334c30985aed0bd0ad4e566c975343a3a7a32137c3553f4f2777bd4eed1ee908ec9f4147a5e4dc26b88ec51169475da4b4dd29364da9ca8caa6fc443cdb788c9a6f33cfa14356fc5d4b99c7af6339bc3c1cda433df34d33426ad549a2db6cc6dd2857b52ea68eb08b04bcccd34a7b3b8f6de2cce4d092af7aca3ac22f918c4fdc142cca6f0c43fa7691bc2a968669c398c5aec50b8de14e733db282f49a74499f0d09590f7be7c658fcc352a5bc80cf9ec4bedbb51e2cee87475779d656e2f91bde122c85a96bb4267c2cde2f4748cee2ffd691e874772965d849a2e8999f38743dfcc6f175eaf6879f03f14bdd9a984bde3d39d64b28d08f2184292dbbce603b64fd0e4cc077bc0a42fee05133ebd3b831467d2f5bbb2b47cdecfb36295cf25f0d460b05bd8c43d8b0984beb78b23109b9eec2d6ecde8dbafa7b094b88cbe9f56908aa5a211733af)
(pk 8 30 0xac71acdb6f87f145e239f7379edba73a9888f5a42c17321144964c8d6a6c58203c0f171654dd9f6712a64d22d91dcb5db7bd6e173eef537b7c7a2f5e87c45a4575c175693496b5bb47a6f5b9cea68c99a09ae70ebc46ec7a59672c9d81827de10dfd2a5e91cdf9f27c96bbd4ed9a5a7733c86c7a2399c8c3a12d0d8f824ce2a311c35dcfac533c111cd1763985481da5bc82177b34a9d1e22ad68878beac0bd9078c83a2307c7ae61af9013901a647a9adcf2328725bb4549aad0bc51deb9f7defdcab7b69059790e7aca111f6083ca62c2714f31eb4b5dc4b776ab53fbf71eb5c477bce75e9958adf7aac9dc8cf612ab17cb8825467ab1e83adf4f90af4ca2f2f82a2f6e83ad15eb7c0a06fb56ed5477bced0700cf4f117cf2af0b9b)))
(br 186
(br 174
(pk 9 32 0x1724485cf7ba1d7642bfaf4ee7de081708bad20b8e7aa548cc9b7303fa92efa9de416d9046a1f1db78259cca1f7590bef845bf94ad13b566a54eb7df1dfe6bc1d073c2d98179f7647a3294ed5afab71f0795e6f2f8bcfaa5bd20a3606cf6d9892a917c67630f318b8c36f3485d047cca0fd539cad5965dab7553d3b5beab4ddb949a176e8623d6f8bc5d277adda4db5337af4fbb0bd4ca670f91b184a41c15924d4b80b5ee5f50ad52ef4255ad152a52af12a55a1e289f74c795f6e37bc9daec76e75eb93cef2227c461690da5c3e739527f827356763952a0e8a4cd55df399c5f04a7957cd8318b8976393d8e87296d5711caab43cf992ece23d6911769dc5e455b9348ce49c28a955ebfa66c239bd453ee389c9b8e9d98ef21dca52aeab4b47a2f32f456bd63a3319c8f45e656e8164a8469c73e3a2b27224388fe828f5251f4299c7aca815b8d38ccaaa54c6e7029daca957783ae1a61be5dc239988be6f4552f88c1e226f32951e9d9e401ea57f474be7f07aedda39aa39d22a6f308b89ff)
(br 164
(pk 8 23 0x32a397722d33a0e3d05d720eb0d392fbeb2173787d7a422f8974546dda2f93a7dbb2e8941d5fd77b458555f5be0731f37beafe979f05d55ce4cab2f9d7b56349c52e8d8594ae4ca452ab2f9d7a42b733a0e274f8784eec174a9bc2ed2ed17d3eaaf2151bc3df42c7de04ceb73c45f57909d8182e423b390948c3785a12fd25edc790a2347622e711d59c82e14bdb72ae61213d02555704187330df51d2aba5a7721349c4ee106d130caaefa2f2e81f4e22ab2ef7c85d654e8c6fe95bca96e6f6702afea54517f2e80c633bfb667b3b614b0c673fccdfcc4b78902de8d9f70fe68c668cecee429701bb5674342efc9baed9e9f53e22ce3baaa7afff)
(br 44
(pk 8 23 0x7d479f89ce556b2672307b3cec7bc91eb499304ab195e8bcd664b283f23ff1cf92480a8cc79822ae61618d6157f920cb8cf650a6f97caf1177c1e2f5e88aaf1ae0be52e243f5684a095f52793b30c5f697c8d61f771a2968bf5e0bed1da307be4c3269f2af4264c13fc9ac6c9359052022f0fdfc0fa0fc8beff329c8ba6f115e207d4b5700e948cf9a0c534aae52d787e5e549991)
(br 90
(pk 7 24 0x56d7d4aef23079f992cf3157f9c55756bfefe6f395f1b236545e0e85556dd3b849bdfeb2d99d9c92c5e0eafec307c2f4abd1184a3cf2ff17d9282172070745406bd46d4a3b91e3efa16a3348cd5ab2df0757f61bd8e73c9268198f4ab3d2d4b8583f5a173c9c9d83dfeb240e652313afebdf9)
(pk 9 25 0x186ff8f67c47a7696df12e5c02480b44e48c496f7ab0a3a1edf9986faaa6671e85bd82e5c21c20f23f9d521fad0bf1b18d2d2f923e2425e051fef78c19ef7fe2c4b4bb5764b91ec965e3dc6cd12153a99ced9aacde0f2f98cf44bd2327fbb73402e67fe42519b7b099f5a1f52a36c9f91f71b62c147a236ed521f6abb3cf6df6331de8b9922aa95ea1d7f17e08142d54ec495def0d9233c5cd5e0a9584c6670b7d5fd87e52e61735e17f83566317533e663c96282a5ce21519638b377fc1283f47f8b63239ac4b26677ff7d186f9f098cbe972203c618b86af6236f60ac2bfaea675288adf22eae4fffc46f74fbaf4e5556eaf1786a677d76a63209d2359fe008b017fe35cccc324046202bda28e1abc3648bdf488c37cde608dcd0a35a5da4968b325d87c44825f2715a2e4cc5aac5e79be4f8be97ae4c65f0d4adbf814fa762fb1b1d92aa7c4bfbccfcf92e97f7cc036f7ce1717af47ba9ff19e1d06b1b3e75705dc43f2765)))))
(br 218
(br 155
(pk 5 16 0xa6c664fd5324284d52305825be9109785ac0fae668ca0e238fc96e5)
(br 158
(pk 7 22 0x13fb1c2968b74a99cf1232aa988fd7ed99a515d4471ac29aff389fc03ebbb655b5aea668d62435cd8fc0a4e3b75667f795eaa2a5f374565ca971056a8b02e3c2b54e22fb7f8a25e3d7343be5922f83f542ae24785325791)
(pk 9 28 0x1e07b92a771f99c79d30af6a0446c79189dec246513a984851ce905af77e204ad588f0a135e558ac6c0b1c477637ee97163f23af6395f549a259e6c72f3b6f4557225ec4dab52f7e6309b2d12f44398a88e2c2415cb3ef9da49ff9ff068a5b7eabdbe72f80a378b36d5615aa76e99554cfcad619349b529861ee3f7997583812de8e182b3816de297b5b9547e25f204eaadc4edf8fb4a2867b0c6b42b76c3dde186af57ce48143576ceddb81b7bc0ae4ff396f0cb55fee2970e4a85a9fd4ac20a5ba36f87cde4ba7f481372ff719b2bc128ab740d802ed9db0a6f12155bb7c1d475da26e36727c3e4fae32b1ce55e55ecce46ab091b6154d7a8daddcaf903ea8169b0e6121aa36f6af09e3134db1fabc358526e98483f5455c9bdf84d6e05e55ea298f242366e5c14e3317c4741f1416ff02a2d7ad1ff728be17d190acde4e1f2be5c2aef75a8d8bc2dc53fe168a3bc327f94174dda1f139843f568382a5e6c37b7ffe0f050f986f30c744be77e34deb8fdf1e49105f14846961f053e61fe1ad38612c5b0d2e456486a35be4cf329c99)))
(br 74
(pk 9 37 0x186a3f58c261f7a9bcf369194b8a54c7aaa0a6739579d9929fddd7bfeed5fd040d8edfb54fb817749feac41c28f85eff8bb7a98f5a4b29f57bb145c99c0a608d4ab2e06b5611fd2dfb7fea6af4951e3d3969f0f5c619ebb083d7aa57f30d5fe4672bf9daca28460a71393e26f3a1c64ed54f999c3551ad27f63094b1552d51197f9d82a94e45800f3faeb725a4a45569393f8c756ed3cbf7339056efa249fd1b74ed6f5ea9825d904f4aa4564b92dc9f5c82e2f0c4d64e295e649fe5c4d479ca5cf316cf144dea6495db1ea9a3e0a5d8a4d0b4398a967fb889ce465a77e08a3b9fd1470bae4b1eb7e7c58e1ab25942adffaef9d0e2700e720ab97fabc4c650b89c292d44359b3346e8a91bd4ce9b1d8ef747752b8683a2bf7fd7f3082b530fa3c0ea6dc86a09271a3ff8e3964d50299de929cb28b70730b44e4bb554e276939c35c87dcfe20ebdead6fc9a654de3186ff5689ced14ed05f26f470d76653d69d725f288e02c52e52333b24014d3cd4a2389a255e7e07cf5cbaa23f628c8f5a4f57604a6f5dbc2ad2768c2c96272f)
(br 210
(br 155
(pk 5 21 0xd7b7e32b707a0e31df5e2e7c42f6535d362903ee66185ecf569af7a1f11ccd2586a3f)
(br 158
(pk 5 17 0x1e12aa3dd5b44e2559b2ac2df59233cbe75fc8fbd4511)
(pk 9 27 0x6f31bdf4534fe6d91bfe7116378502d582d07aa0b0567af15e8d562bddd2d5485552b47cad0f2a1ac3e3dffe037555673f4cf9226d3f953ee55713299caa842d2e5e39e2f7cc8cde274d7b09be719c47fef7994f67cebd8e55d286dffb3937eadc0a46df786e50acb935c94a098bb8984af0a2457fd303bde48e5734c52933175db7f15af2404e72fecae1b55360a8f23556b3f54dda0f26cf6670547b926d1a0edf11de88fe73f74d092f2a8f9f536b7786674fede3927d713f8b85a9be7178bee53784fe8d2b7f717849cbdbc372a5ea8d67e1140bff4b88d9b0937ead795a3e619f0ac795e5f2a43cfa5e2123535ed7a1763341f1415559e2558baa57a2395e0f11d3ebf99c2a8d27c4654ef3623bdff0a85c7c61ab58b1e53628d4fa46718393e7daa1f272f448f22a55ad72f6553fc5a3c4e7214a1584b8692e158cd0711cbd2cfdcce0a1ec35fa0f09053fd9ce1f0d6f88e7f8b04f867f9ec9c27058d91b6f0f8bdb0cab46e158148db7bcc3f3dd511b239b138fc2ccd07934dff38150ac9a3f11c25e185aabe978aaf60b8f1f0bc175c17c9223fc899)))
(br 180
(pk 6 24 0x1179c91ab5ea23b74ce6f1e85c6487fd5c6f89fe7245009e62f11d9ebf939e2968aac9f11e9fe8d8eb4e1a2ebabb667117b0a5bf19693f716763870573)
(br 82
(pk 6 30 0x4ec69b05c926a9bde3e20d84bd533529bd36bfd56789f6167b0c678a57a8388e7216f6222f2a889346a1708f86baab573)
(pk 9 39 0x23a2aa8aba27733b0ff85c2918cd652b79c4014bbfca9550058d1b1eb19a0ecf120224059f04a5e1b5e2fbf85e17dfe4667341795396195ff388af790e5505a6f0a9f38e198f75cc33fa17fcf81c2f5fe9cde189289d7f3e66fc17863d15235eeb87c121e00a9cc070e6abe20a84bf776dec83f58ef6077cec668387b8f1455b03eb80762bc31717f45ba876ca8299ebd688bd6e77629ac557b1ec5ccec51207938f72e2ab3c7ae255ff0a9eccea3322a5c3ec32ac2b0f60b045272cd35c7b5b9f76e802f7f6caade1f5b66fab3f9db148cf17539aea673e23d9ebc3798fdcd64714a2f7b4f855d70bbdd788ac470293be72959abaf2e485554c817a26ad53057552a1d6e1e84a948da2546477273883aff17e4b74e58a7cc82f6ad5ccf311d4c6a003aff5e1f4f9c8141dff13803aeb999aad11dd8af13f8b8f6ac1a9943e49e6b77f95e82ed5aa627394cf7e22856a9853e21486a770bb5dec6b6fcde480d7ae6f9c64ed95a417163911ff9944563ee0da1de1addf66c5689cff9b0b8ff9bf0ebd05ef4b83cdeb985ec309f5c3e44679ca15915ae1f13852174d))))))))
(br 158
(br 135
(pk 8 23 0xf6c7af62bac1e5176ef9b552059f1b8272cdfd23d114c844a93eec62e15fcee375e83c8a6fbd8f918872fa9d5a0afa0519538be2aaa3d9f3e8b996ee05d7093e99c772f9db148a46371e8cd795e4677190e845df05c49d8f58a46328707de97a172364769f22a995fbeaafa2322d71978ada1f26938cd40ac98a54f0cdd3e63d75fc56ebde85cc93d37cbed26f8902f8df4350c4473799cfb8aac9970e17fde0ac92205095931995e888741bd9af8f)
(br 140
(pk 7 30 0xfb8be9f28d5ed54bea5ab2d23d09389b5ae9733903b241396872685f0b4b48bf384cafad479f21264d7b5d734fa5a1f0a6f88b5e873bbe9cec526bb4e28c76e4a99f711d5af933c7e63335bde515507b5cdaec17c5a7737)
(br 105
(pk 6 25 0x3b17d5744da73dcef7896936c13f4de1f07b7c5f91048e657d34b58a0fc4af4281e8c8f23973aee6370b)
(br 141
(pk 8 31 0x1d6d29caad65f964923f3d15cd02cc50e1c31b9f75ad7f6b9157a8f098b5a47d495637ce6d0751d0ac3b08bed127d677c596d5faf43c0795f50ab38544cc50ccf9b624b190ec722ddedf68a3a463e31f3fb6154099d7576c6e870fcb4327a19738ddb28f6faf584e75d5db634b5ec2aaf5917cda9723617769318da07a2afe24be44c77c2af234483e094557b143502b65b7df2517a8cd52bd0ecb036468b2553fa0f8adf0f99d7a6d39c6ec68ffa0c3cb171ad0e07d4be71105dcec21317fd6671a4ab7d3f5e8f36b18b)
(pk 9 32 0x3f164e7af28966f4eebfa1c9b6d2c8e60aec3bb2291465c44761e8946f5e9dafc0a772d35feb18669e6cb7e738bea69f25c8aeeed7d7b02a5dbe0ac0f2fca8c6c55fd2e168297fed76d0fbe7cab5bdbe468be22b6598cc574a67b683a36c386ec6db18b8c293f1b5fc87bd1bdd773321e76d37a8cb75991ba9c39a987e2a8a07ef85cadbd02cb4c60a8dbb50eda3e0dbf3d94fe1687e5476303ca83b96bd31c399644c856bcebf525cdbf781161bee3f373b456986e5917c51665a1d1d17c1d3ad0e2f953cad6bfaf55edf05515962fbaecbd4450b8be7df1b24d608b686b57be4a8e292abd6fa5a0e82a1ceba65fd6b61a2ef3707b7cde75cd6b5fc1d5ea2845edea56f6a32c9e815be1f075e199cde2fbde46ed64fd1962dd703d8f498c4c7865e37683fc73e4546ccad6bfaf4f2af4b9b69b6b8cfa23748cb4ee7b1e55ebf185daf5a27dd8a7bd1d31d8bf774b8badf629be7696878995eadfa1f309e80d792cd7caef2343e1e815fc399149de976bbac5f1eabd4c2fa35acf2d17d3b97e546e178e111daf4ad4f9da0d9f4a9db7a37b9f2ecd5)))))
(br 166
(br 140
(pk 8 28 0x4fe162aa83dbe0a2f8ab8c422d7e0ea3d5586c14316491f8c7b3e1bc7459ff77347e8bfdf12f14672fb695a0dffd7e3e4f8dabf70cad9688f3b9671be8beda7107518668c46e46df1eb3164b1b14bf0ff6881ff1eafe230dffc473ba5b155552ed076e631d6bdec96583b563b40bc255bb86e8d33ffad074f017b65b26bcaa670c56496b739c6e1eea87fb5736fc2c5fe29a2738c5cb64a3214f87c13bf344585fa30b37addbf09aa484e70ff3cfb2dff0967bffa62bf152d50ccb296144b7e83ac76f8be77236fd2f573627eadda67d726c28bb575034264be526b5db5961481dd2711fb7c03db63c28dc9b16ab2f)
(br 139
(br 161
(pk 9 23 0x1d17f373eb98bf39e55df577f68b2874b5541d6fa5474545e768bf76b7afeb5ae696de8b33601dcc1485190f0a855e78e2fc61a3cdb05549e25487cfad61327caaab9e76d7956ff5a05d733f258f12a2733ca945d2e6f3474b20ef681dbd17b9e76cde07b2f7979cdb607207c30a4ce9689cd1d3c8bddac21cd4d7aee786eb65e88b2d15fc359b0ae38b7377985426d1ad0acb4c569bcb3092dd1af13faf775b0bb9da5e30c3a3b65b7a28b9e17f70a82f26aa3dcc79d688d0acb6f1bf19b603dbc8ef0e8b3360eb0d8e969fb91de2917e4e684371a21bb349785466c66499d4828a985c41483e3c3729c9a494dccb9e73dc46df29cbd61bbcc627591c1947bb6b5989c447cb0292af636c96d1130ab319b0dca7db7a2e70ecb30d5a8475b2cc321a42a9478747c1e6c8e60a49f675348329f693e0fdf9847f44539f3c8ffc321039d35f83983c84bf0fa3421b20ea1c119a6d4330a596c561466bb40ac84ee4b17a3e5a151cfc79f29754d3746c3fcb638bc4560e996d)
(br 164
(pk 8 26 0x41967c346397e85d2e1216e2856e7641d40be81a0f5bbac2d314be73a9c793ba9c4697f9e96b688ca777ed11a3d86b8a26074e3bf0496714c50a03315edda39ea8277e96b781e77cc46f03dce7947414139d9469697bda0ac236d17f7b4c7d46056d16cd2d37afe0352ad6810bfb42d5483d8c26a62fd58c6370f4b415ef55a99467ca62bd7e8e9ecda37b1625466281a5aed3c3628bfe8ceb27a17ecefa2439ec8782677ab0debfb152dab059fc2053b846eeb145f46dfadc4697a67ee1cd3f8d840ae74b5080a43b84bfa1259529fa6bd00d3efad1371f)
(br 159
(pk 0 0 0x0)
(br 174
(pk 5 17 0x8719b6dd1eaca9bb58edfb086a5164bac3e6755)
(br 191
(pk 6 17 0xdaaf1bef4be8f7e9287c7bf7370fdf12358e61a0fcf8934a3c35926de531c6cab0e8df989565e72d303c4c35)
(pk 9 28 0xf213cd8e1764b78baa521a513bb2c8d62b7ea642c71e8fdb4dcfb1b1bcad173e21aa377a56b4f0d144c36490b4be98684c8ac2fc6f8f5bb44fab7c769533b9b84c1536be9bf29f636144c9e679639dcfc84351486e4710865b4bc3adbc2ef0c7e79934028edfe77aea239bdcceb658296d0e8f336d50f37ee30c522f37b2c14b6fd0d58a468fc1ef62b430dbc9a29389e68727db68e918abf70190b1c7afa6e770962eaa4218b451b0d6f4faf60e88e5e898f80a48d6f1b67dccb3170d688dea236df5e6ba9b82e322ea9432dae1ad1cb24b1b2cd35fc267d2f0d5541d0f37eec50d596f7fd17bd9566f3cda4dadfa98fc317705c7c474ef0c94596eb3ef2b7e1a8dee53f0741aafca369f990b9b98688adbf0d4274661f91c51628a4a6f7ba1b4c9ca29ccb68ab3229325ed1d2cb8b7ecb6298a846d87463e217a30e9647be3d197e7938952b33e42de47d791f6b0c95a14b34da8ea1ce225e491f98b1cbf1e9ec7c32258fab55e2617acb141eab3de89dcaf1264aacee3bf87f41797557f2a30e6cb36c4629098aa5ad155e90f31e5ccbf422a716891c6f36a5a73aaeae3))))))
(br 135
(pk 7 23 0xde6e168f51b5ac1d11cf613322aa68154945d6d13bbf73177c25645d92599b07d640c191f9f028a8f5575cb25f02e275e19a2ecb63099dc4715579ed55a7e97a4dd9971e69b379dc5f30c39b4585befad72f)
(pk 9 34 0x159c1b575c93f36ce7235bf786f78be2ac74b5da17cbc2346979217658525ee87080b7db5730ac717def786dfabddb1f8c0b8472944286adfbc317cfbbdec72ccb40af66d99c8453b745f4787829f70b8ba5fa04f2af2aa628aa90b1cfb9e26d99d4c5e2fef91b788c7c9b3d1b40bc3c5f153f1bde67dc6076dba912d68c41d6fc6fcb196da3eaf0b9902ebfeb3de17d20f33f37c7e6726f2bad989ef36a887f9619af3c90fcfb98d93e18a43f1557badbe5f3943f51318a592afdf9be035b5db51cb20b41995bbf8a658e3d3708e3c3e5268bd5ecb115a5a3ccfc350c41d32df8a8dade1bc7fde19c62c148dcee1f970dc592bdbd1ab51b5fd1e2f3d88f8a1bbcc1d27ff70a8f8bfd11b45f738544a5ab736c23c5c6593d1ce9baad237b14df5ce7d2d1ca72852c73e3e1b6b7e03c6369eabc47b794b64a85fa6368986d6f01a5b84f798adad12fd2d235989b617611f0d4c9d6c2cb68b1c541e9692d556ec6789b67dc5b880a258c5ee7bb47a26c4a9944353ef551fae0b85e6d0987ea90b4b099ce70b47fd))))
(br 170
(br 155
(pk 7 23 0xd652cee198941e96a985b1d5a03006647ffc75bca1c855ba27fc2b025bd409ca3cb94b7e8db8a0fd9ce4b3f58a161f7feca9a0577f69e486bcb2bd6287d128beacb21617078bc3e6d06c03211cbf50ad6e79b206d8aa62f2f8537d21735e2144a16bebcb743e2ff6c16ed593ee62cb3ed79660efdc0eff563907969ce61ab0b81b1e996842d539f)
(br 161
(pk 9 31 0x391654af33c996fe3d6b1258ad16d5682ec7950db87e832da96ab54e6537ef8dabf2cbb8b72afaa72bf7dc44b871bdda5f8e4bf71190f0563c79d7d30a85f9571170bf710ee8ae40c79bd14eda84df8aafef54b5be0e696b8becf83ba2a3d51c1edf210af2b94382bef4faa3dccf5273788873bb9018e4a90af4f6af97002b2b7f00eed72935d62f368da842a6687b903f148954e2ec2159f3dfee4bbb48d36d4dea777d3defacb0ba5d4eddbed143a6c858ac71f2058e6db15da8f2707c3b9c5cacd56955d5e72dfc6f6d85d5d72cb3331bc9a5e47bac647ca8129cb690296bc8787730076d1debc5ffc9bfc563ccda67d2c9456dcccbad8e96c380f4688d9f4b9cadd4b9925fdec504f4e6f3cdcace42729665d7f07b3ddda033c5c80adef7aa5d6478c3b14a92531c6dad6ff94cf9656abdecfc07abc6d321f148ba7dc872a57e381f07efc0c2b3676bcc2ae2a870f8cb6c87a66fcf2f0d34175788662f614b4da79a3ae23cabc672ca675b7b3db81fb704a338baef7a1f92536c8a3fbf958e3c9b62ac30db79b58db275e9a5c42a3e26b3fdff)
(br 165
(pk 8 22 0x545b9517d1997d0a855bf5b8bffee20ce328e3c49af2de5c76ffaad7ba21946af0730f662bbd863c5ed12bfeb90cb68eb333e1cab75e8fcdacc63cc8f95a6da0ecc43e031f99d2e2aab7723c325e9f33a5d570207bb4e77c7723fe81b33b7c547ef272838952f1fffb7e55dba5a7385f0fb7ce5ab327fa7ce755e2b6387315a5d08ff7139d750362a72b94bafc558ee5faf4fbe92ffe5f846bf7127)
(pk 8 29 0x1bf6f47f2ee9b6bab187346d7b247c0abdeac73d9ba7a38e896699531b695a3e7923ef48fc22c9c714f27b036094712a9763aeaee07ffc7aab155d58daf6e579df7c728c35cdf2510b5192cf22eadcafc53bff9fe3e57e3315b4c59f234e7319e4a9e198ebab8b34ff7b6fbb7f4b25bd79e5080ad79e6168361f338f57571662c6ed5bbe9b45e27055e52e17e2b6623af2fdda030548aa53c51b080db6b94c7772bf158e3cf2df1424f6cc5ed319fd55d9119b6988c9c579dc8ec9ec2d531ea9d7f0351b3c41e2f30d0fbee45eb897c3d9f06d4f92d8be1bb49fabfa0342b316254b9f6ea3d1e67db2af0f951cb155eb27146862f299ec900aea97273c3a629b9625289e2dd38b19a7f7e7bff314c70737962c4a39037d2de5c4e9f43363f))))
(pk 8 29 0x5cd29f639dce744e7234deb76385f395e57edf768949437891705fb7847277bd295bf2e05ff35188cbf33b7ca6d2e5c43bd32a4d9ebf6a87273cd9e64da34fb549b056ed658bfdf237b1c4242e5f9d9202d26fc61edc848a9e9cf0491a72b49db9c2a62a3c82b4b8502aa9db7d7b5604b9569ce7ddea7f8e78972bb5ccd994de7d460378cfa7755f78e596fa460ef760f78c4ab5f52e2e3ee63712ae599c621dffd037a3898c49bcca009ecec81cfb86297df87baa653799d5aebab1778041d73d2e12f908ae5ecbd188f6e5a199e23744cd9562e09c6094756eecdfa614723b0a2a7b6423ff6585ceedf694fe32f1d85f52d153bb7c77bf12395cdcd2e84517d691188f4e311fbc23d3fe4bf69a70831df98dec7aa6c78f))))))
(br 116
(br 126
(br 133
(pk 9 38 0x177b11c9adfbebc34b7299ce77599e1ab2c6b7aa3adfed9c5ae46295182ee6234333a9c1e33fe06486fa96df99e1a8d62f6599dea8eb7ce74b7b67106df60be283f4cfa0d4c8d6d742b36c178952e6f17d1d0791c120c390865a356a08294b33fd03632191f2153177486fa5f6c8cf4460317c6b388f43e32a64296a3ac57db7db3b72b5f270c5d125f6423d495db6fadec85f6b8c9ed2d536cd1d1e9affeb2c55bb7c85c95a1bf18587df5f7a414c15912cdefb658b817f9420f7e42f24ab230b2f3e46504f3e7910b3bec652426d1c1d0d49afb0d79259fa3d39ab05fadb33799c6792e09924551c0ff7a9add8a78a3a2f82f2e24079f28b65b3630935d1a1cf103f488cca96ff3ad0c0f763d5cf9b22e3c41ee61df6184a5c96457ce59f41eec6618b9d6e556450a2e50818b3aefa01b2a9cf17f90d9e529eb05f278ade986180dfe974b5be2f4322b15a3b662c75a181f2e63172153628f9be0bbe4ab88e66bc040678b48ca5a294aba37592cd762859959e3dd33effd685)
(br 97
(pk 8 36 0xbfa5b5ccae57bd6b41ddabbcc339dd6030add70bc8e975925f5597bc2639f24478cfe8f7fd711ce4ba707bbd96e7a633694f3751a110f0bb5473f6c779693fb2555bffc6be9b5077c926baca22e2aee799e1a98dec4b82237117aa8f444c863ff378be28fba61cd2ce69388ce9e3bc140a1d5699fe4684eb27aa9ecc611fffd099f9af6c56ad7c87b8f4d1b59732ae7d77171ce1e61b53ec17d88d55bcc78a06d4cce2421e9df096df7d9be5e9776be74a1c787f624fbb5052473e5f7ef3ef59d6066f533ad8cc85d1571eb5c293388e517580dec238a11697dbe596b990becd82f3d934fbd52166272b3d755ab7e1488e46eb6be483d129e76d8a7b6b8c81daa62fda2b9)
(br 113
(pk 0 0 0x0)
(br 93
(pk 6 17 0xdf45c7ae7f59944fd707413f6ec6b3d8cbe6c926b2df66f4392c1eb5538b0c916f8df36397141)
(br 72
(pk 5 15 0x6ea78bdf2451eaac0a4392e6e9d8e973ec0934c51223c237d519)
(br 100
(pk 9 32 0x16b017c9367f68a9b7e6947e93ead8ad2160b9933baf082e98eeec7a69613352d1eaa974c24902d169d8c1719bf95476d6f4a643c3ef0d532dfe3d6fd8aeb17633b123ec4b95cceb223ac287a34996dc27ae16a9ac8cb2e37b3d8ebaa79358a0f737bd9c437db9c5a4ca18b1c3526b1aeac5ff494fffa0ec2b499c1d6e9bfadfe9286a70de1ae624d73d8f5e186ac721b38a5df4d67d3d83dfff386f0a76c664c5c93196b763bfa59ff3eb8a5c35e289e64ad759abeb855fc4fc5639ee60929ea22e096481f56714b84ce7ec87659105c7ab77d3adbd4cc55deec4b66896ff727109accda309b78d97f85ab763a5da42c7883b4e5953bfd6e0be963ae6972921e61bc2bf98d9a143586df4ee972932d2ad8424d98109e1ec28173476d7785be85d3c246b7d9344f998889873779ea1156fb016e4afe0ebde13abc35496670b2312dc984cb7432f12de5ccbd225d32dc9f4e30ce19cd1ac2ce525ff096ec8ce4f45bff8e69d65547a2ae8d986669ed256b84cf39b11417f9d7f11c2666975eb192d698d66ae1ac5d4d7f09a789ef627efc0ea588176fac235bad9eaa1440887e82e592518dcc0bcb259143)
(pk 8 25 0xcb4b93d77bc3099347b98c1e6f11d549b563db90cd4f787e0227bb2acd6bf87bef3efe4353ec8bac52bb13c1ef7bdb3c461577626bafe99cfae44dc63b996289e1432658b935ec09a39680a659445c038f705d863599635aa3a5ad7497c37c9f7b4fb0276e28cd978b0be99502c7538e1a05f7571964aef768d64d6367912be87a249aa74ba4a968cbb6359ed8a42351f72cfb5a188f41e726684d8c14eda7aa55391d9f45c28c392a19d67b162125ddc8d84c67f5259b26ce423bfa9c26773dd6bac8ff88aed7d110f735721c086a074077c9492f03c0381719f5ab9a3ff391bda4c9f46a2184bb550b2b4888e6c0f1306a237f414b29d5a0f6aeb99cd7c83a2f25a36bfa5adf87)))))))
(br 174
(br 135
(pk 9 30 0x697d29068d4e01a1b4502478781b49403ed4e84785ddbe56e3bb6d99ec5e42b23fc7a9700cde8da53d3a2f47bed8c21037659a60dfeb64e4f62f03df3237ddf0a633c3fadd3b6fa9bac5c3ee5a7fff3975915bed336648169ed416bf70e5beddb4b9084dbee53345eb29daa078838d661aef8ff5532187d8def769dd55923d3b0b8de09da3977c0e8badf099dd7f451f516ef1147c7b3b18904e687da3eccdf0f8029fddb68f1baa467d55ff3fcdc77ba52b91e82f2e5921375dd38ef4caa441f55d2055df51e911918f05d61b4521b6e8df40ea677b222fd37e5cb74bb66c69e0ba31c9e96eec46fbfe5525f44abfe3e32a0e92cb4a5df6a71e04ea81340f654ac36c6ff3b6ce3616bc7fe976df6a541cff228958e7b3ee3c2e3d0f609083c72e38bcb3f659faeb694fe16bb4bb7d4ceb4d8f5c8512f7fa4a669142846a84546c8e5a20ef944dea53b1b9491eb9e0e82ea747640b9da3bbc8944767663941a625d1c78ed541d7d3bff8ed4a7b1b9ddbfdb5f5d)
(br 189
(pk 7 35 0xbce8ffcdb23487f58d022e16aca9c84ca6f2fd2e3d7d8b255425175893ca52bfd4eadcb76673ecd87a0d9dc6f3bd31dad46a1f7fc5d6a18944ee9b73c35219354e4a7f89ce1c85679b25ca5141ce2cb4bbde6da4aad3c934de53aae4790997e4304a73a3b2f3952efb33a1d6e3d398f1047a1ab94f357aeaec37b74f1191)
(br 207
(pk 9 25 0xf4bbe9a7add36a7494db4b9348447a56b0e1713c89ff542f9788cede4f65a9ecb7b3f425d3ffe3d4e169b83a6da5c9aa67cc2e39447fc0d075da675317e93ee1be13dbed04de24b7cbf557dae8977fa885122928be1cd20617d14227aaaf500c1b0043ded9e564fb6e119b0eebeba4d379edc9ff3a7f9ff4d551ed2697917afecb374b2de670fbe9cb1aa9a3a4a6bf4b6bcb2af2fc1d4b41e87415aafeec775a438195e2e233e81bb2ff3fc5a97274ee98f37f1dd74d5c5ce7da94ea82ec71e3cabda2df5517e937cb2ff39339bfc04de72fcc56cd4095f5d2bddb2c5e0fa70a35f5a57a7536b70aafd6a757bec79c14b2a3cf6aeeae1719748879e55c6ae6af6e35b19bc31af70d7595eca053ab84d3cd5c034f397da3d541e6533bd95ed5cab925cb0c3225e68af471fbe8e7fb9fa44fe53ae9806ecbfe58bd9e00c47a54d9ecb7202510b9da285)
(br 198
(pk 8 27 0x9b5fbfd5d729b64d4bd3377db1ad4d284770b5eda3aef4ca7ca79575f6ecae9d70ee40debaecbf21a1d250bbed2f653a44a3ac1b4761c01c3e90f7b66da5d3a7938b0a78671f3a66f726da5c9a9d591e85c88af9b4e80c85fbb1b256a3d7b3fc452eb54fe4fece7fdb96e016cdba7d9ebb61f409cedf598f3b6b517ee3053cbf0f90ca6ff469fda5ca4eef99c6ea172210b5b62bdbdcaf636ebaad2ce37d878cec11c9b6fdd8ccf0729bfe5c036e9edf667759e853afa76975da86739e9d4fffb98bf213c447fe9fc79faa5cee16b9418e37907c3d00cc0e9cff01a2a7becaf7fb75cab55d2cbc8f2c30b4af8234703b5695cdd98d0565d71e57bac5175da8b85)
(pk 9 30 0x69633789eedf49a0314a6f64767a575c9ecc91c4dc5c5fce9a6d47b1dd3aa39379c47af7a75db339ce96c7a08af7aab69aca74de79391e40c5e20d9762bf4c788ed42e141da1650d4f635a78f9b6c77f683b942d0a2f886ba777bc79c65373945cff9b1b6e20bc78e29a56a3c0b5e714d9cbec4ffa031babba477043dd7ac9c8622f2695fa6a97791e40e064d72da80d6a9ce3ce9b594269ff9dd241baca9ffbed6a5ae90f82eaa972fd4df6d3a3b199cc28650ce749e38c137cf4b57f9555db2463d69762353019edc8e553ff3e54cde9b72cb630b9109a670f80cde17c276b23d635528db8a199b89eec44bfb50e06f4c767b6e4b99c424f7753d2211de9f6cff539b3c9fec754d2ab3a824eadec8eb26e92f14a86d4c71e166bd6e1f3290ffd6a06c3dc06729b934ce6f1a70c788f4573852820be86f93c9ce8eb45be774b536ed55c6427faa90bb13c2fc79786e76032152934ce82a3f452bfced6e7976acfd17a9a6dc8a2eb649cbe5549a2f13cdcaaf0e1ce938937ca3d7d7db190d5472ecde578b9095f1e4d17d77c3)))))
(br 186
(br 134
(pk 8 38 0x3949bab11d5a6fa6d15564fc9174a495f076333a751d0f8e7147a5fbb6460a1ed681594fb90c132ef64d9add65591bb4df972180d8ebbc6b5b99ce45f1ed32694caa43d1e08ed12b71e935049ef2371560e90df8eecd22fdce726f76cdb568c53b53ddf4c8dd51e429e20f218b0968b2ad58190cf2e500f0e7d0ecdc352f995f6399b414b8ede4bf3ed593a790a7d13c4bd92d161bc2956ec6ed2f0d8e1672b73c48627317e9c9d3b2191bb827303558284a0b4b44f246730e84cc41214eb510284a346e21e2b9416f6c78f)
(br 146
(pk 9 29 0xf3eb05d1ec71e7ad41438f3fa3cdf34b9944d241511eb158e23d68920945ab88ee182e56828f4e6415fcad2b4022e87734519714407921e7f281c0b989a4aad866871e7786455363a8cdca96786798482b14a2fa2e99d92d5c3543a0dd428c19d07980ff23cc0d3ad283bf002ab7699a525752343914bc75817de1f5f808040d5fcf2033af955aa732b60b7e64b9447018f7d25866289f3a330b225562e8f5fc06d5c5e653e6b77d0b79801050b95798ae6f9539afea3372b7e8296c301717cf30c5ba01d5cf5f0d8acc5ab1da8859ddf0daba3d6e7ccdb53056155ab58a258c639e7823142dd87d8dbaad288d4ab8720fd35bb672fa795391bb4bf7fb1484e02bf9d8280c3dc471db83128d6c70b2885fad27b9e6e5679ca08dda94480e89486ab3c3a704c79946d85c17135a0bddb3cff970185b8ba0e18a8cc79ccaa73d5ccf56a5896170e0f2f33285a2f53999e1f17ddfd07a87ad7d19c493dc5e43a4dca6057f825174bb574799e2f9c4e4a78a56c10f8bcc96ff2acf4de5fa09f320d33398d9ec539123fd1b7c3e4353389b86a05160f42c38ff37908f3a3ce270cf340d97fa49e64301859cb150f929d05fd7b)
(br 158
(pk 8 34 0xaf6fbd45faac775a253d519bfba6788d0892acf4176f08c55f563908f5bbbe6f1ac5c3c3e673f763b45ba675f94e05f31c7763dfd05f14168bf3a1bbc48a38af425f86b761bd9e35e3e6219ebf12eadec9a1e7171f1ad45079c5c6dd6aa39ce76d5c353c99ec57d510179b2fc48e76d85771d8cecf126de45f13749578dd5a246b21a497140f870ecbe35fd31cf7c3690be673ba634d5bea0eb98d63728bac61ab213d3b68776867dc43550b55d3c84852a82cb8c6370f54768e4d22bd4ce086c5c0dd583bcbdde194445f5547474ce24de67be9f702e905f151b1acf102ecc46e7a5774a18165d2d04d317e3caaed62b4b88d31ea6169bcbf5fc84ae8b8b)
(br 184
(pk 0 0 0x0)
(br 166
(pk 9 25 0x138da4c6fb9f3439e20a16e5dfb1c5f951b573753288bcc6f663094dfc38283f55da07e983e23b6d0edf828bff0d4dfa5d8dc8140516c24605723737fa437729e77828e2e235effcc7697dcc51aaadbc6f636e918c67a2e1ab151e5f0abaa3d533ee033b709198c5fa46ffedf0f8128f37e36fda4fbb0b86a361f3cc5cf91a84ef237fdfb9f325b8c72bf0ba1e3e6fb9ce10a3479d0e4b0f8537f1e39aa1a8ba73156461282f491a78b17e9fe16ce11c1a9a49570e85c17ed05cbeeb06381c6e70d1b186aed2afe30c0c460e80d4cf623bfe747dcc5e4b1575d87006f31f4318df31e6f73a097c8f62cfb935ba70c476fc8fae8f58a2fe92e92e4ce0185a4a8f28b158e4d57447fa870d72437ff92c68e25f4fb8a83add55be4364ffdfb1c8608fea9c350b57f2101ff85d8c0333a1b7eacfa62b39ce969f746cf16fb1c15e42112c56fbeb7ee5055563d78d112d7f7285d8e8c4aa8bf42432f8abff0b8f9baab970f6f8992a2c721a5c5f3a23414ff33e28f72edfaacfb90dc9fe031b8b9b)
(pk 8 28 0x49eafa6f26812a9cdbf00794bad92358a67288cf7b1bf4646b03802929ceed3d0fff95a4b65639ca7fd754a6da0eb75687dbeafab31c78fa92b19b156e6759ff29278bee0962b765cff2bb1e0091adfbb6478f3dba5c06c73d9e64d9e67ac5594353347c66db490367ddeaed3798d7edf9451b14ae975db3d5ceb74791e7ab19b1add1bb6ac7fdb8f8249b0977cc5a6610fb75c42af1bd5f6239bce273addbf5d49a1f21a9b14aba925d536ad07f95ba6ff0c5cab0ab4f70066c1de3cf7e4d56a943ffe7b63a9c395e692ca133a3adf12443a7aeafe034383d2e575b636de52d036faed88b6e738faaeac8974e866f8f23d49161878cd5a5285f2deca31459d0726966bd5a240652b9cc672d134ba652dd0c23134c2ffb0f45a1f3e8b2cd5bb))))))
(br 204
(br 158
(pk 8 29 0xbf0debd56093d693b20e75bb467dec50b69539d3de76f1064894519c73db89bf1b01312b2eeed57d681e0fd591c7812f622a17a85a988a00a9bd42d7bbc346c9b541455baebca6a242c91b925d279115d93b1b07d3a7c56a4d69aa0d7641ef13b6e21ef4530ce28ea59e4846b8f7dc330e5305164893d9f776b7c353cabdeabf671ebb6298963bb26dd6968c8f674130ec53b45ee6ee2d23089428f2f8773a6769478ce8ce2160bf47a1341cdb15776b3bac9afdd3f90b499aa6789e40fedbe82aa81f8a8dabcebf0c6b0bae83d31cdd64ec32ee00a9bb6ac8a70d3616b53b65f7d2af488a14c917c0bd73a63beb895671aa863d9e187b8a325fee8f8e904d4707bb788f1a9567a0163825a544fa12ec7b479ac76d32d0b4f)
(br 146
(pk 8 29 0x1e61bde68a466525b6aa024b6868649211d66dd1ebab750e7c5ef63aac778a124e85216b5fa08aad0bba98613478a5cfe27bce6f11d3dc4f70a4fb9bdbfe508e765e3cd0e3cc29e82b448ba67474f429e48cabc36c65f90d8eed0e449bd1f8a7fd4705bb816de646ffa1f5bcabd1c47634fe15128526764a75da8747a5e5a1ff64842a1c965e1916bde2fbd88d9c8ccaf9760f7bce721288cf8e1262534afd2e7d6db150eed47aad5a968edfb9bce2c547836b51b62c47acfd433d85f47bad2e6d8f7b608aed168fed9937)
(br 170
(pk 9 32 0xc75311af6d14b5c4f206d7544ad2a517437e29e58e4a4d36cd222937bf268026f22b2070bf2539e5d25ab54bca0befad3364950c06969b6ad3cb1e1c26f2b0d747f9bc0db4cdb1a9ab55d529b7da53094f0dce578a7fe25be0bdff7df83bf1b4bb5757d36c92c1c9aaeb3ad47d6fd0e3c314490a15bf763577fd5aaf53ab30a3a7144a657bc47ea1fe25187b1c0139d56cc5da2ff490cf206d5a8f6faba7a077b4b7d5aa6c721b149aaeb7eb552a3cc5ab971c40613db3e95efbfe3e1fe8c3ead5780d1283f0ad40daea51547321dd7e4307acaba7bca6c56fd0e3c5fbc85f81abc7721d74ad134b45ebf896d979ff00cdfb25db6db3ddbe6f0f8ba24afe713cf68496d4c9da097ff48868f6fa5bf42efae85aaf0987c060f1c36dff9ce8459fe1e67a5137fca63d326b389ae5f0c3389870a56fdda258ead40f2e320f750b691199036c511c745d1085da824b5f5ed8e5462d01def55689fa10ffd6502d2c5197dab0fbb)
(pk 8 25 0xa662bb2364bde0a9755b94de22bb64672c90cb782aaccd72bd92d2fc2cfb918f6de0bf7b258ce4ab56b7af2afe8edaa2476aaf237a997c72f543825ed2efa4b1bc290c67ab1ca89f3bb2a8def22c57b7fc347b799456e9da63978676169772aafae6c0beb0c5ca76ebcf22fb1b249afa22b7aacab42b72a893587b0543238f13dd2e8f1676794d9bc5f269dc9dfaf789cd5edd4384f5b9e450d4df9aca26755e9))))
(br 192
(br 134
(pk 8 21 0x431c94cca2beb956e6aff63db28be25b1adcca43a416f30e1effe44142122fe4905a4f4ec3900dde4b4a987af6970f4ed97c2ff699c154d2e24038c9035571cad5d15e62183363b5eda49948c7ab76fc0c699ca085331d278624139276a997eec21974153abaf1efd2ab0525c485d22d923d3eef533b1d56faf7819a462628862c7a820afaec430791c8752892dd76c15f52e823b00874a484b8f62bb5561d8b0569315c38eeadda76aae360bc7033cabf57003ca6909535585f7617fe9ed37ac7b3aeacf29d34c79946b378f6245f4f)
(br 146
(pk 9 34 0x537b5d5db3cadc84258ccf4abf814622394592df8f6f329b490c1ec776b15e6815cd30adca2c679629ac769c339adfd32bf49cbf207dbadf9f7293d6c2fa6b2cb4a15fca2f7a1c588f57bde6b093c9db4e6223cd6ab7bc31395d9c3695d50e5d1574c7b9f4faecbe11cf605163ef92faba944f355fee568f913e55fdba42c504e62c71dba58e2cd25f2202c29081b5d4db5de2fec805ba7b47add0e758917c2fe2afe17c8e0bc93afe87b947d425917a88e3969851dfd19f4b1a3349f47b0bca2f639f774233a2b74c7829cc4d25f7a8d6c622b4bd41ead1617f14313bb99a5c455d69f7633216fc21dd3cd17aa3b14fb92d8ff26ee9279478b244ca7f17c7be50b59221c0e1898aab53a1d1e2f9c9e5dadf909f769216804abb72c8592c64fb9e5da6b1e73afa05d276de215905090f737b252e2271052c7a4d22e095a057b65)
(pk 8 24 0x390fb7486fa163e5d6ab2fa41e9b11bd27cabeac9b46a2697d97c9b6ebee2ad47de7faacf69b21e921fff2ab4a3d92abb483a0f6f2369a6386f42a2236f9f2e487565e55a6c3e4d85d791bad1e70c39ab0b11ebb924dbe4e6fe0b6fddac5192dee41d56aadf637aae6cf6eb2181992d2ab2156ce93668ff892a6552c9f3dbfedf97f5e4dd5ae6ad1bc29f72e57ee94f48ffaf7892fbe288f19b0f34f5890e71414067353aab3e71d1e2f26d0caba6eb6926c59bfad4b31c3db9c8ca233cb8f614498f73156bca257bde3d2935b5663a5c6724228d756fa0a973c9e22f9f78f2af4859d6d21894435d5abcf162bed1e1687110504cba11928f45050c50e22511a4d6968655863f0daf28bd59df58ad2aa968283ce73ee439b0bfc7718265)))
(br 146
(pk 9 28 0xa2ff4ed4f881586ba8f718c49b845677986601a135e32e49735573e71de8f2ea0655c7b8af7ba5170f26e5312f31576a961be918d87042e655a5aca3c5fc337b3b63bcf30985f018b88acd60b3ccdb25b24f89a7942e0082dbbacb775ac8d67996d2dbb14b2bf12e8094c1b1251e9d1637a32155896e58c799d622b630dde76e0b8a496da9086bc57663bc77eddcce5ba837a6d0d1ac486b1b9f333b0b7ce58da1a32686899e8171272c5195d414d9dd058df497352c11e6cbe182c75bbc567cd3cc373e62675851db158e4378665ab695cc039a41407fe3dc78166b830e11c76c729dba5cdb309e9c42c438f373fcf38c325993c05f332a1cf010a7b10e377b32802d2bfdaa0f3c04e923d3ee974133a8cd4c297cc01c2e373784da49e74e9f3caeb5fcf88f88f34b47c4ce7dd054a160b44a3d3ee14a0e92f98f75fca62e7cb3bcab8619e63dc1f3e66f00ff2eb3e24710c420a4f9dd578988e8dafe55c06a52590d30cd058adc30031eed24f224a5af0175a7715c2b0c372915858f3a15b0cce190be4120901d3ae551394dd7fe783eab0b2c818928f412353c391)
(br 134
(pk 8 23 0x2ae7b05c878addcd3ea3be526c73ebdec79c286ff209c70f3db93413927cf5bc33c30562addbe9b029eb94770573cf1794e8be050bc12ac485f30c81d5a79269bc86651952b92774e1208f0c0c24ab9b41c275856304bdb48caed98a58f0d45e1990363534eafe496bdcf24af146d4ec539006643cc929fb6f7bb26d4d2d0a786861ba988a066d8038b8288ae48679c58d25f064c568143c2539764a9c0ac245f03334f30e3b2082d5b66e7984be4bbc8ab9b5332a5c15a42edcbbe042fcb43712e14aae76a7af5f90222b17cf38150ca62f84815b454e789199b0e0522ce94eaf7db152d230b77420c5db20855bb2432d26e218df1432de0562b171c898f)
(br 158
(pk 8 24 0x1929a166688c2e17fc36490859de1984c45c5656e925695704bc8f61af264a2b7c3324d61625b8b49871ba2556144d007513b065371deac60a3d629f105dec7798b4920721ae8450b9db349ac70b3c8288aa3f605c48a25f38a9cd90ead221e879c66d745cee3b37e3b1832c64d591ee3b2cd5e627dfecaea59b60a325aec3914c7633eef79e287f0cc5219443389c72f825e409ad71370254e6c313e69b6971bd929a40efb110bec3049bf3c3da58f52e35936449aad9d3ee65ea1f33b1b15a4f12297e09bedd85a3ce270d3a2fd5d97259ef0baba77e194aab5fcd6119b0975f89479c79e07ba285af)
(br 184
(pk 0 0 0x0)
(br 170
(br 139
(pk 9 26 0x6932695a5b61fb705cdb44e755b754c6dadd9c6d8b6f42b26a4a2387da2a501aac89378c8c232e4950ebaa94db5bb1d2e8fc517e46d117d8cd8c79d8a52426453bd695eb73cb184c8d8e971e77111b48063e7a29cd88998c2b32914175a7b4b31587779dbaad75236923ce7c47aad6343855d92929132990fb996287b6e4db2458eef0dcb25193866962e0466d1bc30fb44a483cca92964e2578b63a5e9ccd4794ff2494c846f3e526eea451e74a17e1cf7cf3f71eb19458ed2ec6f234e736c62a9cd92469cbfb98af2deb77cb45072bc5f315e5337456dd29e2b483234af17d7e6e911bc78a37c8be6ee1b2ce72e311f688eac866c632fb74b2bf30c06b730d369233912139d8e9776be4f46fa50dd67b233d363bb1d9eeb4c7a4482ed30f145539c41eef01451c47131c52d0e8ce57ee43494f67a6d8cf8e091711de651e72e934a1394dea6ab36d1e338a9708dbda447339111b1d1e21d272fae30e276d23dd8ade034b5d)
(pk 8 27 0x184e72f7d1005f66f30bb877ca2e7624adf1d8d1950d18b85ba710ef18c12b751bed0d9364d90bb0f11bd5e278085dedbe6373a5c48e73b33f68bf434b4db3d49b5fbb58e477adc431f26abc2446ec87b26f329b67dd2eada625df7786e5326322190963d229cdf32bad183c8a96a5c066d92da56e65e180211a6f56284c78ae87b5e2e3cc64fbb18f41ea56ebb1dcd9369657f860f395d79ef890cd430e6ecb98f495d693b0343cfa4a6d7f4392de1a1d58bf2591efb9e58e6d8b))
(pk 8 23 0xf718b9e72e333bc7cd8f0cd935e1f062c71bc7ba9cd8af13fb266af16047ad2ae9010ad1667af62cb93617dfe13cf23510279e1e430580dba6f0905d78b82537d63e59cfb578f95e4dfee2c56b490b90d3a2c16cef09575f31fbf3c79da54cfb855df321b93fd5a8dd7c3457f288ebf85df6cc536eb5743a5ac11fe54484f916c6e1ad2432693fe55c01ce53a035fd4a46ae84e4817921e578a3ff367c9259be78857f4eb9e732e0542b0b211e7157fb028a67f2ad7d8f770d39d4c58b9f29beb21e2b3e426fc84e48aefcc6c030e827dea333246246758abb25f33ae5c677aafecaea1c398e3fe9936070ac9a8f728252029721887c9ab690f38b3e62382c5c87ad4b)))))))))))
(br 111
(br 126
(br 159
(br 183
(pk 8 23 0xfc2170300dd9e4a484c73649f2a22b95ddbe3da6661176cdbe834e75b080c1361b66a541076419bed10baee1301a0a58ec17a7419693edfa661152f12d79b7ceec90db4f1707a088916fe075649e728c7aceb5d4c9e0331b5c1eb76fd6a42b764b81d1fd94f8997362e00ce41d239b0b5a9f14ba3dbe17eb32ca6177665239d6a70446fa2f5bbac2d05fe6b05bdb3cf57f9cafe468f6485c017d994ffd73eebc8f7b19f040eda8a24b3ed9413d9081edb536ba7f3ccb41019ec295913c3ad2536e56b89eb741d4d046b4b8bd3a9b27f5b955d8cdb41dfea7aecf35c4c3963cc46b41af07f224e13d5)
(br 180
(br 213
(pk 8 23 0x47a8e3318912e4bec322e476a975485f6b2bd6b22b25a986062d45f92b9aa43a0b45e1888a9952d5f5cb553e0b3b7dff0cecf272a9a63e09920313abe74009ac7a907fdcceeca68dbe82160b8f0f85fac4b41ca24fe473d99dba6505cd622579679849ffd56e791cffa98a9d6a62cd9a89edf40c2a79e51bbfbbedea67483379c20c03803cb4491ac778db31517b7cf73e6ea09eae4ceb7196d93efa6172777f918ee98ad94f)
(br 33
(br 222
(pk 8 22 0x72e9279e5fba7c5240d86a3313ee6631f34c17d88f14a319e4e33da4b9a7a7c264501acd49fe61bcccb9d32d8d04d63259e359e601f58746563aa23dfe971569b9aa89c7981b913d923fe7fac8c472d699e59e67580ea454a7f283ecb416fa3dd654f2ac91afe8a7fa09acd2765e65d505ab7552737cedf5caaaeb9d09c0646721d1fc41d2648b9ebf3a5c72460661aa5bd792d3d519df0d83d03760f19a238077980654a71dfd9db5)
(pk 9 29 0x3cd00dd19ad5129971b70d42b37f7f53980504037b11197fb9f3a7d3bcf35fe61a856a730057f928c31487dc5265534959a0522cfba9a0be997acdd3d86ff1de7b1eea737ce22eb1fcfba4ae1ac947bed55f100fee4c30ef03be3dd796e1a479d606dfda99a22d3988e35bccbf91979ca3defebc15df9d6f34b83d54e1acabcdf9e5541ea7315b54f85227b2d6aec4f63649ac1fdbf1ad81d4e7fe31658f727794e6f36335b802af05f25fe9733b7e7dc0e8b2ddc9bf7de5374f4cbaa18a994e093e6e9bbfbaa47b83daaefa1f41767d3f74f2d677960be33194b9f77287c0be4e33396e06c2d16af32c62aa8241a61de1eb7416fd24ae4556edf0f9f63d2e326732f19f5bfb52d5e63b394bbfc588ebc3d728d6315313e08e54eaf45619a06a623e55ad55ed9e186e5fa41d4dca4b17a15a9cdd9fbb97acfbdf630cf7792233a7d32dfe2c9359ed0ad250a504e68895f730fe29cfdace59d19e1d55270ab953a5afda081e9f4f7d1db93ee3ce55b939ea0778bd994c2eff1b27a8e49d4e6df93fd609a78276b2d6228ca4b27fccb0b3285a6dbeb7ee1a6705917abcc6cd86277b37cbffd3ebee735423ff30ca7eab224b660f1cd5030628f1b69e6b51))
(br 48
(pk 8 25 0x8e358520eb972504f64b155eea1ee258a4269e222583b337ce3ca28b5e5ce89e1342b0a4066fa2b0cb594f750a564f6a730054d46685682b9a67fccb51ad3af9ccab9a98889ef6cd0524f077bea099596e53ee6fccb6aa7d637c1d758a50adca9d5d5f10238fe61bad9235a789f4f42fb27dd919ec618d76414b932e5ceb85627939bf5d6d4625d4f014eafe7c49d655cdfe17519802c9266e68d7960079435d3981d197afe73ec89eca645e1a758c5e631a75f57fcb334c9e1a63df258d61889c45053e7dc3ea7547217f0f16b66834e8399cdb0afd00ffc538b4db557d30c54eef255188f2c66ab6b21581edbdd08c7f3cdf6c8565cb2ff20dfe7c161f0a5cadd41359ca4e729cbf73a4fef87c719c9ec45063ea38c6a51d9ed8d3a977ddaf294b7339a13d5af)
(br 198
(pk 9 28 0x27c46617649f13d802fb0c467a77b941f88a479a88f3a914053bcf3ff05d31387985d92fb279ec4ef14949e8ac4fe022d73e33d3ffe929c944f31e6172a7ff2abc4fa20c59467b74ca51639d1c3279ec039490768cc11d9e79888c3eb28918767353c3ac90cacf3df80a0bece8acf35d5c89c61ceabe1584f3db3ce6afee53e2008527230d3bd4ca22732a76fc4fdcd14f27785c4fd216a3d4d2e6557b95f6274e88a0d3985fe7d4d3ce68c38f32de6fe62580e11fac2385267005b36eafe22653db2496fb033ac61a7a3c1ec3618a9a4a5de0f3cce6cf8cf46a57d87c45059a393d45994017d99c3e0f690ba0955782e65faa9807292009e64665ff2fe4e33dbb3a3dc03235389c4fbf96b52d480705b4e652a899279bee594b9b6a489fe14702701d4a7dd44f238f39d1869607a3f7c760303e47b599c8c2fd675a75142388a554adf3b89c3a22f28fe70d0b9957f005ba7ee83adc293f7eb53694f335be974942a61a588e658c45ff2461a5a8896f63ae6653a5c7806c9ba8a49c3528abf987f0183a8a637df29be3cbb5ae74bf9494b80ebed44f3a2b411c04ee46dff57f88e1f47b955ecb6e9caffba9b627f59453a6b)
(pk 8 21 0x29ecc013c8622b6a7f8a4cd5198a246429f0a5ec7b2f3253aa6eb01d789f7454ceb7519aea30ed53e64b6dca55707feb594f0a7d6735f3a8b74014945e7b57b954677309c1feeaeb220fef9c14f58742f3dbac317983e0e8eed704bab7c7b72fa835666a51748d5e3d8c41d13fe8e46516bef587d2edf11c789ee19f644238f82aa639d13a3f9388c5406a75541375d94e846481b1de9e47efdad473184707f253d3a6b)))))
(br 140
(pk 8 27 0x3bb0d85c1d40b3d4da496e9e5fd94d735ae69b2feb9a047f5529cdec0dcf13ccbca386038339dffb3dcf4ba98840dbd8f6cb175cca7591fdf7520974f7c9d7692999446b5cc3fa6e74cb8200f2d548952c90b0b5029b11188b2ecf1235335f55da57511c3fa6ccb9d2f00f0745dbe3fb490a5552e6772ae6649ac101079954e094d5c3a04b7f2feb997b7e018bdaaf8ac77cf0c464d5df2a53f5c2f9b3eb7dec679db0b2df3c105dbaff59224d81f045cf8ff53413b63d719e06b9a4a2387f0b9aff6baa6c444c3d9accb9b46cde74e99df61300e03411ceae73472e13d9dc3f988a35433a8910c9cb67a3088a455ca493773af)
(br 155
(pk 9 23 0x39c2f28144afb61b234b41e6b85a9b03dfac3ad7fdc0ced8b87df61060fa729e9a6d5fbf11c2dca758b8f439a04eb0bc93f7d77d84a1e7ac7a5aa599c473eee532f5df60fd24da258201d481fd6ffbd910aed7749ffea7c3d3247a8399e7dbac632c477eb8187d92ca75f298cc1d1fcdd7d7aa983fb28cb8d3f84c5c6727e0f1287a1eb953179dce1d900c9f3dfb30a9edccb3956fae01fd8cfeb00c7f27f0d919dcbfdcceb41d6e17894b98980653cfd472fe425ef227ea60867f5b7e01ce1afea6b21fd8d52cb30dca96012dbb7e4b0ba0a0f12bef3d3c02f93973e9fc8a132376c0be58186567a7f5ceb164fb5d9cfdcca239d73e3d0ba9bb6538be79d158679ff5c51eb11c9f1fc09519fb8998cd9fc48bca57b2edc17759dc269f19efe1fc5e469619de69f897fc33d93506186b7678cfe53bbc04a48bfac2f13ef34a4adc5e7739fcbd76b0808c2cf6eafe7c55ec95aa09477e2ae16b9f7f8ba791eac92ff71fc0a7ac47f50e53e655d9257c117e58f984a26faf7ea63d5b88a53cdff89b83b97749bc64db38ff1783c0d99d6a82b9f591cb57dc7b80b47fcb00879b36cafb9d)
(br 136
(pk 6 20 0x1ea69203cee3fafe22d79f31fd52a7215b83c452af872c1ff7e66b9e5126645292fa2ea0add521373f7cc682d2406af4b32c89965e01917af49059ec9)
(br 165
(pk 9 26 0x8f4f0a54e7ccfbbaccbfe32970b7d88a099c176b8d78c1741edc8468875b35dea525afe70cab9f60ba799c2c29178c322eb3941ba8d7ff0766c4f4787803eb4d85d8c31411f3d73b9455ebf96f2e2f25da8ca3947f5a0bec5e53eb8cefb3298e254f29daf5253cf8f58399d6f5e75a6f979e07209757d7f011572588a087c6b22b7d6ee5aa01d9f01a7be728a5c4572ad7ecf34798c40f2f3eff84c967d915b9c8d6659ccd98d6b820b2d7fe9f3b8e43c2e9fdf5be5ba3eb3fea8fe390880c1fafc611169741c92dbbe85f54cbff25852656f8852e8f2dd953e0307b7c3e9ffacfb173fc2dba81277b9e23174feb7210999c3cc5f18e500f2de6734cadf1efd8a2096fe9e75b2e09fe974f80cce82c60f9b23cfbaf530f8593c5d17b7cee4b078ca5c9fd9cd9bcb1da8f7)
(pk 8 29 0x1883b6a8f7ee229b1ad963223a5f75182f6e154b8b3eea415b50f278cbf41faab2793441f3e494fb364f54949179f753859f5dca7c666143fe1ebf46b04a2ae22df8bacb4bbecb5e78b9b3166ecfeb755078b46334b36d2e130835383c17a929509ea9eaab7df2d4cb0f792992f64f13d4ed73e6fb3d9be3de7cd7b272d79bf544719be462593c3ec6647a11ea98a92f6a07fd855dcbbd1aa89661d94d8b8c71e266593ceef26e87d852eb705ddc8fb26181fbe7931cfaad3859f45d38661949179f70bfff0113c8f5394e9e06d8514a7ff07892b2df23186feaabca7c27df45d3c2d3682aa13228befe3f8495a820fedd60753c1691e8fe992cb27ff8f1c6627a15325d1eb716066739)))))))
(br 103
(br 135
(pk 8 25 0x787bb90d8d23f4a0f8749de07e39569c0d93c44fb04b53269dd5904bd2b5b1c6207b26a897963bd782ed73db246b414f204492583a33b33437e8bf8cbf8d30ce29778cb8119a5ff349f5cf81410749642bbc49534b8f563d23ec52e94edd65a6cd32533def44a9717d4d0564f6c762b38bbdf9ba4bc3265096450f27abf1a941fed5317becce2facbfdf63d8d555e13249a5490ef3fee126fe21fd6e17d964f25fad52af09dad4a69771dc5a6cc5f8f1490b77477fa3675714af224365acba3bb67f9a73cbdc98cc6e5540cddad1d054a4362eac8be2f5de7a9f)
(br 105
(pk 8 23 0x53a7f0331e38aaf75a6dfe13f9ea74b41eb5771fe2c0bf5004f6c53f52417f653d301d0f05ffee82d8c1e3e34f3d8a0f2f3485dce4f85aa7d13fc882d6b048f73e741fabd6a572b1b2436fad3d9601fdb7e175fec6c30fd9e2de9ed44d7b591862faa3babdd644ff34d5d71e26955bbc4de79a75d2d1159fcd0927de3c0bc7597a9951ec36c622ddc54db92dcaae4e70fa7d3a8f4b7e8d2ffa73d)
(pk 9 31 0x12e3eb521b0833212d77a945ad492b211c63178f05f583fbd94efb98ed54a1e2aba92278fe9d5e1329218b7e822d64f7ea03a2d05e9770f791a06e9c0f16d22ea8e9fcdb7aee99cb705b753c2ec7acd33482da71774405d8ca499e46a3dba9e0f5aa5c269f16e70587fec8fc531eb82f366b9101ce9d16a80f35d14eeeb4de99d29cf43d45b3100eaf0058a3dd140b571751e68b1abd524b041d394f77e90cda7999e21321b29267ff03c5cc3dd74ee7a4a53bb8f34d1175c0e849ed06c77a511720743f4b0b9a4b58b3e263cb649496e9f70d47c4353f29edc16f61fb39ce1e07577b3416b4f5b5cd26a9eb3a559b11dffe223d01b078fdedcf1367ea6dbfdda2e8b3e6037ae07cd89ff6e7329d9e6bd53d82f14aa23a951eeb4d9e88b925abbd4f4c0c3b858ce6066fb65a28be9d4da0473f5d96eb339ce1727bef481b2ddf9ae472c5594e9ce49114100da3543b7f36d47c731e3bad617134f9e3f473d330363f53125574a3caae0f54b146486df6723d2f)))
(br 166
(pk 9 27 0x1730a71e939ac53d8c9f6bc966b84a7f9cf58f32f4fedf11c79d399fe758b63149ae8d8d4726da7f5b91b3e93d85bf5ccc5df307b18e33f0c9342e2a718b4b47c0ca5b86a36ff3d85b255e296bb8631bdbe8e43eeb7f8ce933a36aa1639188fe0fea8d773a43f85fec1f7d759ddba6726b5c7ac50a44734ffce806a70b7bcf66f39de6c5785c062c5ed723a60b1917d84ee675fceb46b2c539d555f041f20b085fe80dcd9fef6b2a67dc53ef7c1e7d9f9a0d529c4fdfebc470a5364da7dbe2fb4b9e3f4b23cbdf63d8bf249b820fa08fe20d564b1c3cfb8b8cfb2056e83e32cfd77003eb65cd83cc31efb17acb24df0feb2a5aa69af3bb91978cf3590198c7f3e6c2d29f335627ffc2fc673803b976b66a51ccb4cd0a3fe9fa9530792f8a69a70980c01c5ac8dfcd92f96a93c3fb1f88f5e236a73af4ea7d4d0adec4d8b6973dae2e821785f57903ac80cf6a57354723ee1fcbcf682afc927)
(br 173
(br 54
(pk 9 23 0x77e5233cbf729255a7d8c83ff9e4bf484c06006bc1de7f776a7faac26030055eb5634b3ffb647b38ab01f5e292d395b9dc1fb9bbd1ed225dfd5e73b1bfc4efb16399b3fdd6ab7db9429179cb14844e525ec1fcdb05a5c13acf2af3da3c062fa5a833a109492fe5f25a6cbd4a0309986bcbf8d625d5b4a94fcb51f1571dcea0d527c9f1e6a509ae4e7cffe557b03a496cc5df53563b55f59188c17d6065530d8ba46b5425f109187cf696c79d62f29248087f139199f14eb55829b25a0d50a04d12fa744e0fd344e1a85dfc3ea52fe3f9a51a0949999844352ed138be9b2301d78013d9d99d05a4a6d2f2c3cffc5fcf6511705d566763d33e5249f820ff2d05c6b161f03a8f24adcff6ba0b1892d1131d85de416a7f6936d56e79ce524268f4205ffd56ee3ca334b93fcbe274f)
(br 89
(pk 7 22 0x2de6ef177a87bd76d8fcaf09f29a5864b43a3ca58a1a106076a4a9ab1e674175591a4acb690fe4d271371457cecd82e6b9393d9767fc843cdde3f7d92c2eaa56f3a24907b2133ac5d5eec7704d77584d1b578bd3acb0294520faecc4473dfd6fb036268bb7ccfa44d7b34b9cffb23ac5f1439ad49e825f)
(br 61
(br 113
(pk 2 1 0x9d61)
(br 133
(pk 3 4 0xff1258c5ec5)
(pk 9 30 0x1fe17c9a0bf6ba4a9ab09d5366ff6d956967fdba5a09e7da50817f4d555daca49ea55b494913e5934ffeb5a8533a4f91aaa139b37dce54994e717c9fff22a5a422e25ad4292794939dd70416a7536822ad4d5e2826ff0a4e762954fcc73af17f2f84cf1529ff529694917bb48504ba17f1826f272a4bae7b28b24967ddd64d2a5a52573820f1450d349f84c4fe1abff34b1b6dbe822efd2ed26b24bfff89a7b34cf978e147b53e7ab0985f4b12c5cd269c35e7dea9fea482edfd04a4bca5a6325a2fdfca4a0b15779b6795abac9e738ba8744ed06c41c2525a21fcaa62978a4f6fee5799cceda0268d472aa1099a386cf115f565a185a2ffd730c3f9e35200f2d5aaacabdb3e22bb5fe13529e2525bce2293d049ae7addda21793fcbc55ca496b3a4e89b179cc4f17a7426c6b53fe5a96ec611fd2d22b7c921de14b5ea2eb669b36d6e5241f7b569266aa41fefe170d4b57b4db5cb55242639cd5796773a5a9da68ca4f846cc5abf9e242106a9139bce524274b545585e7c521db170aa3a4a96bd536249495b9b60d85ad5c2f25fc85aef561b1ac8a78b66969ceb717cdb2929ec60607ecf3cf0aef17464bbd71acf109a6c2e06d4a4282c62f92c3fd9)))
(pk 9 32 0x30f082e4fe8430c5d8b533e61d757914ff09e42bfa3c5e233289159624cb43e0b52417b76f91888cddd92add7360b9291e76e4464523f5dcf292df0fe9f54e905deca92bfad6536739663e08c334baf5c84ff45289c32bdc9a41aff818e6dc61e49af0469618b1cda9a5e4ebc5596d8b5ddea9292c69687f2bcf6f23ca12be7c30e4a29bce9999a01c06315b0dae6f3a7ccda90fe2ae3869f3c4496487f8213bf986c9961d0fb7ea9a41fb4e134c1aa698f348d667be6f51157f249049e260b94344f2f5968b66168d61fd9354e73390d934db7bc06249a70b758c5d17b156e72b29d05e3eac788d2abb3175da1ae1416333cabd1628d6691601cb4abdf1caa92473643a4b59665e918745658d975655f58bc83cdff97f02f6aff228735b84f08525fe5a7f97abc24d919ec6e196aeb8217afeb720d99d27c5e3fbb18b1ebbc7cc613cba2f36cf666bb584e1ffa51d653682df26dc9da34b))))
(br 180
(br 61
(pk 9 35 0x1964fb254ac34ec69fd4b54a59989dbf5344a7da69496284dd99a189ec658d69fd6bea135293439ef8bfe5a7eac5aafec6ab5313bec2962bb53949af0dfcbaa5246b0a52e455ab7ec5268f87ab726a5aa9292abeb13eeca4ae61487f1ad2536d8a976f9547d570476ee25ab9d784c8a77696f83c3f8b89d5abb628bad9aef4b4c61e9f179dc9fdf1da76a4b50bbda58b576642721559ecee8217b255832e583ea935daca5c7a3bfb531da9235824cccf645618015a8b93a640c2ffea06c63bc5195ac5ed153328027b7d8e59f53d2537dc4e21826d8d6770fb7d3c4eaa841e117443a49d43663b5955942f27fd82eab0446beec536c642d639ede401ad6827b64abc96c5c6b296908bdbe618f63cc66ffd99417efa0721b412d6d67a836a6697dc6793bac9ec576ac8f406422e8c97c9f5569494a4935d6a63d1ac658a7bff)
(br 89
(pk 7 21 0x1a4d2f2ecaf4bb54958cdd2fbec84324163d2c24d7d908bb560f2d4f127e29ab859490fea927b49864da65799a4e539089ec8f2db2d65ced3cb91c89f81def7a996422cddc53dfd6275798cc2eec8618744ef57b19f2ffedf2acec2f279d)
(br 68
(pk 9 31 0x19eed1888aca49f711deb964f4b470ec83cd1f140f426a95bb3d3ed2ee158ed1b7cff14842b76eb4b41e76f148efdd3ccca3c3e27bad9d4c4e47fd96b3fca487d92fe60e93d7f6183d73197736fc65925fe7de665938b1c34061487cf2c9619e6fb59170582ec37b19e6d85da41d23fae088f396fb442d2c4f9f27efe271e44ceb7fbece43e7913d493e1d1dd902f3ea97b2ca7c4e465257f25c11fc2591c79f38013ac3a967dd8df67b7f35fc0cd2a75612577b14a480e00d19e80e880a103f84b962790b94e546c51e87f9980e81a7d330fad61fca4bf9b79c3b639f03b7f0f8f4a4be73951b348f3d85d4c9ecb5ad144b23608eda4964623729860e993b63da247e3366e4f131cb4a4bcda8450074bb53ee3dd488bf622a11ec621da5d5ac996f50fea6ab6900776527fcab66b7c4e5fc336a01e087c27544634a31e896454176aa228b3c31f7dda8b546f63b12c58a455780dfde623eb0591ca4956e62133b4bed058cecf376aefa959af)
(br 134
(pk 8 26 0x2ef4f018bb20da4ed7f5d58d5e0d53dca2fccc4778c407aef7e0d8bedfe731c93cdfccdcaa666b03a3319fb8369a1d8bc903d90646edbef7a9b199c4fd9c1c0e99a456799267d529b1a747cc907c5cb49f2abac0d6e8f0f2ac8deaf67ce0f72a3cf6676368aef17886bd528e01c3ea66187f6fe285f3f79f0048d1e5febca230fac160093c7adf9ecefd4ca758fe578f8b85f0beafaa538f0b607629ba64357f8855c3aeb8230f58061d3acc8bd86d7f00e9d57a3c3eab6f918311df593f489e5fc3aeb3345c7bdeafdc5ec9eb5d57f0fb7cba8b9e88dec0eb093af6f0cc9651ed34cdaa215bfc6bdc351e160560f075bf0757)
(pk 8 22 0x1defc17516f84f61aea326513dc99a1a83caae03d23e7618b27d8e7941d645f00d3edf3d36c2e30f444f0b8f0ff5872a78b8f5ec18975510d60abc2fbe71c8758da2c3645ff266092a7ff14617f7cc22c72c36882e3d75a9b14f7ca5014ccc372a5a78a0b45d8f6cbaa75b2cf616aa2e979ca3e3f946675ccc9a7b2ac11e2de73acbce51f73417691254d0565ca2fb0da0eab2ef321962a36f83c7a6fd5208fa74d63ac0dfe1d30d045aad1e7c4177f3299c728b824a78b32b183dd98a8c5e541b860b23ffe991e478b1f07f7c70d522f5fc64ca0c72dbe8f3d86fdf15ff7447329ec021f3d059ed06a85d0054dd73acf)))))
(br 187
(pk 9 32 0x35c7fb1daecb3fea5db48b9fe841eb2630319699f736fd5e5aaeaf5a8b95e64e75305fd6c6b5bb33caf4261033ac3c12c5d6bbbcf25ee420fc7163b8eeedb35acfba9acd587fabf0b1c5d8cdb5901a99f707c0b14c73d55076c67bf17b958acb55da84cf36bacaabfe6c77971d7fb82512f4b159c32d2d5ee7b57099e6b580dd80b0784e9cc32922f5ad12bb5976cceff7bfad8a42976bb90976acb05cd8f98d5e929d935649c01bb52ec7360bd54b41e770b0f5c937fec92880f03e6dd85c1d230faa4ee3d3ee06c01d5c6674beb8db32c7a069e3b69eb136ec2e98e5a4c801bbcb28bde1a9f775bb52d33b1b1c9b3b053d7a5e47239f86bca20f2162a5c9ef788e173ca98cd9a5046ebcf2c9761fc3111d574a670fb19458a4f328ee2e2f0b05ed40bebcb937ec77759c89a2e42276bbed8a32c7554097cf0dfe7dd75004caeb11def2cbfc2d17d8c477bddc3e69a632c532cf4d32e1a8d65113b249afb6bce80e73962cdd598c9ec22eb147a2ea6965f210bdf3186de94b8f)
(pk 9 32 0x69199d3ec05fe7cb4141f19f6e5927fe2957365f0b0f62ce7292fb395c8cbc37bc35c155907496b5fc5f65efcc639ff33d642e83ae1c8cbed8502f0fb6d6bc4d89d20c6496b2c962aacbe7b2f0c69b39c5d2ea541cf7febbd026332c36ed62ac92ca484df68267394ebc96a6cc1f4555c7a6cbfceb0d9e4a7276ef190b279341d766cf189b79269ce1f76b15564fd1593dec33e2f8f2a74fa3d4d86d2d05d7664ce2fb18181ebbc21f248f1538bffe3b2f4da75256309863bf64aa5644e09dde593d566d93425cd934db19494fba9ff8d60b5edd641671e7f709cafff16192fa5ddc4f26ecfd8afff44bae1da3ce191f0564c87f3cc6b759f74ba7dea42677db5d364f84ef4b32d9bde18ad6422c4e1e23c5b1ef84e0300def17c4e42ebc2d99b68f192685b9ed8f898dea76794f80c2dfe1ff2d4e35bde41b55326d5)))))))
(br 146
(br 136
(br 155
(pk 9 31 0x114f3d69689d646b52406bf89de02d5c79c3fb9e1ee676ea7c2a9b25da7aa7dfec6bf89dba793ad07d3bf6389f6edae1c6479aca1ca27638d635fa5f107dfa9b4764aaddaf0d7f63b0c2f216288b4c60733de183d17943efb3d6ad7f76a1d8e27cb06bdb31423efdcf5ab75f6d1d56c70f8beedbb5e19e80125beb2d7f139e6a68d00defd443e97f5b1c3dcb019c35accac6b51ad7f13b9592516fd4edc17ed5a2e55ad7f1e73e21ee59dcd272e5bee8d93ec0e009acb741c7015912c47328c361f0b2c4692d9661d3315b6801773af94e51970896fba1ea7868cadc046bf3bc30dcbc672b1a0ff4c51a81efa99fac96380beb2dcaafba8db8e1efd95e35b95444fc1c649ffee482683b156ea64e7a8cf5474fafedd6300794ce634272e58d2795449fca9e546cca1ad329dac73f9724a94f9455eb2ff15b9bfa64e4f93ec3c539592b7fb0a236469e8f9f9077584cfaf2a957a9c7a32a665c38afd249de0958ad27c50ad3ec9df9f7eca2107fa5f05191ac1)
(pk 8 31 0x3083eacf4355adae7713bec11ddbe838ca7cd8edd86db30a8873f2581b113cd6bb0c7b7c3c3f1963e9956b7eb08b1bd6098dce0366406dea776b88ee80d8cfbc1f07f77fa5fd4d7fa4838a0b7c24b7d4aafe1aea6527faa77691adf9b47d6ff95ea7e4b153e9144ba44503288f533f4b2ca2ed234cabf97ac94e858e359ed4ccec51e87ffcfa39ff421c9fb1ebacf888e799459665e53189f5c3ef29fbedae3adb4355794973d7f1e99427d731eff494427828a1e88b5df7310fa7edf995f623adc1f85e69f645117d618dfbba7c7a5e70a5ea277d671491f818656bfa9b33d5ac65a22ed31e6e285))
(br 217
(br 180
(br 155
(pk 9 25 0x1071ea2ff705d3637d81efdf1417f5b967f1c04eb530bb1a0e1293e16fb5362b0c7efd6d1c3e094fdd7ba0e1709aeac6061ff14c62ec22f68e131394e2c7010bc2c25259df24af1f6659f215d31717e0f17e29d662c1c06657299e31811079f57a99e42ec80b79fdccafb2358c5f6e633257885ca79b3eb753fffddca655aa9d8df6af68e5ee19fcafb095db1c05ef5b87ef6bea651c077e32b95e687cdfff9e8bdc12a98cadc23beff72a45d4411cf56b728621a9038c4eb73ee677da99471c6390aca5b5e32ff36806c302579547178eb83b1c64fb8dcf8679f718b1deff1b77e7763f29b9fe24227638c84d64ee46abe0984171b803fb8077d9f63709b47c703b51c9fd112d18ba9b9789cc73cd7dc9f820bb0d305ce0241cbf772ef3d70b19e9072284c8cf15ded1ec97c1ef285f8397b8cf321a87a00db9bf33d3e2f8ddf6655486ac77bc82ffc17bbc8046e6788ac494b5f63d5480c4c856e5bf96e0941e037f89c85f646b0d02d796ea272beec641e0e9)
(br 97
(pk 5 18 0x6cda52d76acae623d435fe69773b704d3a25aed46b1ee331beec2a667)
(br 161
(pk 9 28 0x1fe7f80ec34e02d39257f3d719d6679f763e530e07288897f13379c9f3c99ee7b6e9628677def3d93e3d45af7a58c93f4c53f506c0ebd896da30fa9b5e4c93d9129c2d6907b7c4c5c25a29bec2c34f84466fe7a8c58b1e0ba9ca48bcf13b82e1d07786279a9f0ff64c690632794f97e1af08494681998fb4a7b2c5fdcc21ac5dbe67828a8f951c5cc4c97fe697dc33d6af396d445926e32d3eedf5538e020b4f3fb94ebdc9f79a6102d3339ec6e32c61298a323e68e19c2bbccd5fde20f910ca9e1c9f5387ca9eac2a560715111945f483e651254eb21fd0e4b635fe3cd1d7f1a3e162bb45d334552da55249f3accac8199e2a7479963e0abf878194c23a60835fbc01cfd30563110066b3399e2f0d703b94450bb141ef7899ca6e4792437b731fee53df29da20955e8f7685c8d63115341d36b0071868079f1dac3444cf5e7f8991f9605a923f9e5fb14afa667baefb727)
(pk 8 25 0x4fbca361ba426af1879282078749fdf34bb8efdb6291ed27a32ead1ad1c6478f97ea62305ddc8426271959628f4f653836c2a69f0a018a74104b8c2bad5ef7995bea6c5b58cbc6e50980232eb6fd84ee6e355c0646c753ad6ab6f956a031ec511a02a3e5075f7a472c793e3412236d6e5b91597bc6b75802df994f6c2a61f62a0bee7733f198690b7e1aa0e2778bbde65593dbd46b5470058e9f6153051eb17fc6d628880d56a69f67))))
(br 174
(pk 8 33 0x105fb9e6827cdbf2896ff63599d07658bcf6c67933c2a2812a35be41f7a7d1e2a710025130c5e4685e094351deff9ecb6fa9a7c07a41e7766791a8727b9b9f6826701fca05429f3bbb3d81ee153e872f630ca1ae9287339ed05cf4f731b6c13578f39b9a63ee6029dd8ffc5f38a3d3e8237271bf697683a393e1256e07bbd27bed00332bb0b43e7ddf667288dd5e7936c1e3bd9658adbb7cb78f21414fa0e0bcf5044fdb5338f8614976821690abcf66740b7c2b1eb203531ea7c3f56234cef0d561f221e8880ce537c7)
(br 198
(pk 9 38 0x5adb0d44716c66a74fec972a0e65079e66780d997bc1775638433359757394de680db8855a57e0b270dffc85563d06aed9e6c70046b7f9e5d91e0f9e859c417a609183dedef9a4759b66e672a839db95db3db15c876371ac27d20d84fdbfb1e18ee3f9ac7756320364ef6d9e46d05bbff9fef33c33b9e6f51ee2beef17cf38ac4be7a3c9fdf171d99d1e3272273e2ff7291e6d9c5be7fe92bde67874c67cb370c9d89d8cdbe72095caff7cc5355f59db19b7c129f1139457f397fb95e694d941714e2ebfbb07a3cce7a29bbc70962ee51e9cb3c16351ca96c663d6389c3147b7cdf6504a1aa1cd6298c9c41b33d7f3b86fcf33995fe3583d02ab1e9505a8f63e2db8a71bbfc3107783cbf1f3031646c52155bde839fe3e2741639f725a72c7670589d8e83bdec59f25a73f6443ba0e67d788becf60362e618263e2ede4e53d88dfcc3641e0feb28c0959c76d284ff54b4859394ca7eb3dacbecce54fdcec2c6b05a5818ec857f113d89e7caf047afb99e4ce5a8057f19cc370c0baff4f3e4fa133cd20f2a2701e2b07aedc8f342d3b91a0e18becf667590f9ce285)
(pk 9 33 0xdb6f8cbfc3206dca35b1bb6c5138b2eaf34095a44e6555d30ca7ce242ab7a9f16f8b91b1c7129bfc6ac71f0554d51c6b36d645f4780def237ac3e1755b15fec7139f76305a88dedc41c63585dd6c279ab70f9e94c88eb1100423f665d2838cf8776cf6b7196ad51d8a3d63b93396e3ce3190f994eb69a6fb3d99ce56333cce7141d4c2e6e69ff2dcff07b1e97db90db277aa4476316fdcee5f82f6e7917d1e0b53ff6fbecce73db0e749e87a8c7284b72702f8c06dcbb67b0f8c86a3599eac1713a9803e9820b91e57158e411ac2e1f2c04b77e92591a249f76354bfc0101dbabc85646b15e35292095fe2cf14f99d04873d64a981acfe2945ca170dcf13b86aaf7fa1c17359454fb61eadf1cc5fb7632c353cc8c5ec928a09c8d61f1f7a42ddac9d612e92239e233c359f113d98ad34c450b117d80d8d6e9f273385))))
(br 199
(br 159
(pk 8 28 0xdfb5cee8bfec36906d985acb153d51458e79e22d70f95ebf33c4729eea0e15820f4ffa4236e5783f732709d9c1f13a308d16c9bf19e2c0c7aefccef234b946a67a0aa3a7f0187b9ecf3fa152ddfedd1f176f8f73e08bba42275fc4707f9457fcff722fd9c33dec0c538fc082ed2f13088b4f6401ee8b4032341139080296892a8e9fd5ea65f8aecce5397fca2e1a4ef5471789d927b338f3bec2b07e811dd53ff2fffc45f85da427fb6b309a7fd7f9f1dc5eb204bf76e3969230f8781e5fef9f84330b6105b4c0d9baff1f0799cfa8cf5dfc5)
(br 158
(pk 7 20 0xa6d217631665d3538fe130a9e9560e852078a8fe79aa71e0b116d0ab483fe599e6977b59db5de228d10e2c9fa764dd0b113b91ac992aebc2701d1ae9fa7bcceb2faf503b8d8a7e37e2e6fe9be88e3f359dbd73b66ec7b897e0b79)
(br 160
(pk 8 28 0x1fe37fad2b53da9bb67d06c3584eff0eeae51ac47ff3b41bcb23551ccf1965715f5ef59639ea06df5a6dce71665addf67b3cce776c3cfa37461b9e95ebf3b63c3edb7e10606c5becc94eab69df0f33d8b1eb746dd233c7b0e83619e55dc8c4e137d8d6af5a86ff718e75bb1dbefb220cf28f603c6f5152fd6e637d759b56aafd27dc734a114714dda63687cf446fb640f9f156677cff3199690fc79fe69a92dc553f8dbf6b3f)
(br 169
(pk 6 23 0x1ba116ff1836dd005f6eb2f399f2d0739d3f91f85ef6f9ef633272d90c8f845c42a9f03643a20fbd6dcabd7397b6c553)
(br 135
(pk 7 28 0x27c726741c1e1f4b3f6b81b3cd0edf3b883ebfd096b78f3ba7f6588fd617a9c3e398f6cca9f53bc2a448f1fa9db31141fec7206d6e83b66813b8a87ebc57d3ee91e06479936667125969fd4e2a06c1de83b1cfe90fe9bb6c559)
(pk 9 37 0x15ed9060f0748d0c5ae030ef3954b71827843edf3bb74724b1ffd0ad79ef327af59ea2d0707f2141f66738547e673e6dd4fefb0f919b5ae5141c888ccedf0fbeb5c01b705cf8c7daf21cbbabf9f1289f30c4cf631ab2c3afeb03abd7fba9dd6ecb11379cdd6d39518f899e4ef09918538d1e7e28bd467fdd70a27e8d053bf3191cb737e45f458352f3b2daf07ffd20fef6ed8f28f5bb94b70367c53e149f7179ed0277596fb750e64ed193f0cf16838cff81f6fbb4f74e032237fa7ec30ffc3f22794391ab599d1984c778867fff4fbae659cae4f222af4f8cac91a0a88e3c8d6fcfbb755fa53e775941ffccbfb1b5ef1817fe6911720f5939df5db426e03dae2ab9ae26af6fffc3edf08ece17a5926373bec6b3dbb6b2630b57be91270ee2733c4925bd55e4679c679a06d6e0f7d87c65653edf3391a7b5f8e79be41fe97fae63df8cf166074698f2c2bf6153efb444bf41ceee748d67b7103c64471c46df7d2290abc553e8f026cf6fb1dea468f3e2fb11c7e6f8a7bc035390b4bb66d288368f611b4ce0322df139dbff395966e463f6bd3))))))
(br 109
(br 235
(br 155
(pk 8 27 0xaf63886ac2f81d5481b3d69b9a10036b3081aa0d2d03b4e319ed585f43a9c066e2152472a153b68c356bfa985b1a5ac369630a597907b21ac9cfcc9fb14ccf3f1ec12987e41a63efa61dcac933cf325aeaab7dbcd2ac01bf3427eef340da5afb32ac8b83ee67bcd1ac0db4342e41e94647a7e5ee2f17e2d8eb38a39744f5211960e9fee62e75e4e41f19fe2ceb679840cdf82ee77f0b45e05abf29c1f156428bfd28780fc219f87d4248feb2b589fb42705d7)
(pk 8 28 0xfcdd321ac643f19f4ec7a4633f3e64467a358e2d0705bad05c447e93d09c2d7e64b48dc06e989dbf7d8f445ae838181d02a49193e632d341ed08083fbfe2b31879eb8e1fdcc58a53f69df590cafc4e3d3888b7e2e0d2032f75aefe3585a2ea989d654eeb36a1cfcd1ed889331a8bffed15533291deb22f478cf7ccfb86adfae68736bed8e22ff6899304a5df41c7b8a01ad3eb57b244ef79458e223affc6b1b3d136d3315fbc2aa8e2e7f910445b8c5eec2f2630f3f1d60662baf678b01b8f6bbec17047a8400ef0b6e6c928bf7f532b14c32a49c06df16a8efb04a2f02d2b8d86d6b3d60e9fcfd64298c8d6fd96fb6ba1ce2ed81b0197e0b799f162a082a7f648beeb1ea0ece63ab))
(br 244
(pk 9 28 0x1ff177c5e03216b9c56432e921638405a3a9bb632b5a1e3cfb83f113e68f413ef4c0ba709a393bfc32b3cf35d4f602fee30d3ce8f29a345ec632537b10b29daff7a9ed4c79d8de18b95f04fcaf649e6a205bd68a3a09f328b242e01c791a7b7861fb3d8cf33d4f36523818fa9e6bb4f33891af0d058f48311fb24e26d53373472710e658aff1382e9637c7325bf223d69b492d1e7163191a8b0f3a679a270d4cf054fed741c7ace63ab0015585ddbd679a4fec365eea67a97f8a0fe4214f517690c9eb922cc20f5492c5255d934909781fd0b697f20e2e648b530d5a54451273f07f29d489ca26d5799f04a7e188e0fdd01bf5108d47abc3eb3583feb61a5e763029d7522c64fadfc1ac5b48f5073e75eb21ef6a09734b3d6acaf30d5107fea2e0b82df56520f8e0b93efc0d727ecf57dbcc3d53bfc1e037dad642af20f8e16326e63ebbb)
(br 262
(pk 9 29 0xdb083d64fdbf6bbc3235a3bb51e37092029ffd31a35da239f48ad5d65fe9639a6ac0b04d1d8bbe55d397fa611e7fa4a70a7a636900c3cc814d3f5fece5369710840635a992ddb43b252d30d3be97f2a67ff12443e105036031251fb329f7cd1c545e873380da597430a9b668715b7c96bf2bda3aa49c0bff9d67e79afa22210a2595e87661091bfe96a9afc426e2495e4e673662706c278f29ccdcc42ffc709364511f9958e6764888f3d21abeb189fb4c6248787e76b7698563c35688bc6edf07e28b007d627317e9442e37411920307ae6c37ea11c0207694da296a40eb45852db994a3f98604e5c3664dfcf5033943d0a9c422f89287539b43d0e83fe91bd5986c96b03b843f8be61b20f2ff1461541d5afec3696b183d652c7dfec36d5afedf90c1155c9cfc420fe1c6e109fd2dabed05bf592589ebc171bbccb99d78fae2e7ca688fecb28b1859a38ad8449439942ca91487f28ad6033f03b8a75e5bed055e84c2f307a03c2c525b0c64bf7dfdfc1a945055e035ff311475cb9938bd6428c51fd4e0ff7f408c83cf36b8bcab0bfff6bb)
(br 155
(pk 8 27 0xc506b8ab22fb94ca2f43d6a7139736d28835fb5581609868c34e967ff860b984850e2f369862fe2bc355e2b07bbff1c8d32fb403b51b866e103abf9442faff929697f1fc21dfa1df6a442492be0e2b15e5f5fd0221a92d4292071ba0a7b985441a8b083344bc1e5fc921cee65ccf117c9d6427ed2a58acf2ff593c44907bb4669c5fd6a3dc90fe2a6eb005f6b99b565865798ea685fec6618ffc56c5358f5e51245cbbcf41eb25fccb0d0669779e9b1f15e10b21c051272715874a4a94bbc3df6061e86a5ffb41e034b02f7790bd58a6d1acbdd653fa0e212f2cfd13d59f8f5df852510b0d5f6d5c49018bd65e191ac7558dde66071ad3f8297e0947a0fd7)
(pk 8 33 0x62fd65b7e03613cdd62215ef6bbc368e46bb56b175658e09c87e96709fec22d2f7658b9a484dd044909c4901b163c7a69712fcfb806654c106c5411b889e69e6e569157586ad997fa609cd67dcf35470563b143bd6453f5629b32ef5fa5b7321ffc5e5240d1a3b31510163b4759548155e874b43f055aea5a38898bf70a13158aa1d2d5925b3c8f7f8ba22175294965a5a4b15032ef382f4dca7986a679db79ad3da1244ed1ddaa8e5e7092bdd8e79ab2f787806110f02dd25ee27bf857b4da82b21ae30d66331d28bb1c0e9136a0bacc8b14cc56c252487fd8c4919590a92fb412c29fa0ad67113ac8dcf34edf7878ba71a467e14162fdab)))))
(br 235
(br 100
(pk 9 27 0x5305d8d4e3238d32a33f0919c89c32026eed8e18f96168b9945af2cce00bdebaf598f8a1bc79c4e6dcdcf376cfb8d60f0fe8f6e8cb14ca1fd4dd9e2dd0781b3c8aa3c64fba5bfce58f7eaf37099864f73cc6b63036c5217f9e28f758c9c4f45332d9f6e7dcce39636519423323417df8d0d75dba5a5a0b53ddd23cc1f2a2023af4a5aa66739c5634e5944d277ba0bd3ab2d5bf69fb00de285b19e6f789ca23b3765b4c390ed22bae0968aa642ec77a423b9338ef188a2c455257f233c429ba32c6ab33829c859114c7ccb309843aa703a558686b14865b0d0eb3ce18dc265103a3fa3ca67bc7cddfdd8f6b11f8ae1cb537402c7377d43e8d294d1f09490758611c88b0c3459fee4454f49ea1f3d03a5f31a30d5cbe137da5a24a99868d87b4b8464c22e2130d5ad6e4bd2c51bb778c37fc59ba0eafeb5bed51d86ca4918523d217901ee1d91656b5dfba1fc1298683a1de2049ff1c278bec7a42b2a670d6b30e9dd88a1fc2efb10864926750154765a987c3a5de260b5105d07739b0c8d658a78853f)
(br 82
(br 180
(pk 8 31 0x1fcdd8e0eb9462c62f1902b32445325ca57bd7fd737653db94fef0f8bc492be98c422d782b2bf183c5b0b47036d9aef63bfdef19124ca57d3189a3dfca661892463763a28ec7dda0f633d07f8bb074c35fc02a736fc1592babde1cf0d48722dfe2d0774f7714373385912bc46aca7041bb1dcad5739320263e07036a60c609854edfa08bd4d8f070dd7eec5d46214ad59ca7c60561a8ef141285a5f3ac235145f11c27fd5918b8d11bd39c950522f8549ee139e533d86c494b430f4702b7697e1fce4a801a60f41028f845052d5cde4a953b6984bc79b51ba2ebf483e619cacb75fe32c52345ebf8c32357f590b8bc58da446317462f8a62d8e082e17924830f8f05d8d86c1e46a71b8897e0b7282838bc7df48d63d05df)
(pk 8 30 0xc61c45f2d4ccb358be7941c17fe33c6e327ac70dd4edcc6cb65390c32a37533efa4cb870d41aa3394cf64b4b1aa46b639db174386ac553590b7fabdd83e29e3c582dbad34c7adf0a9b8be2f1f7720deddd85f690bda86ed267ff82e8fac691fcfb9132d4c3f8bd64129e592228278b7c2b95da1dea67aea22b079e206cee2aeb3ee1a95e146b6282fe1691734e359348dc3f9e6a0eba99e0f6339dd05f7c67713487dbe1ab1c107ae10d58eddde380fd32a4476f57929b485d8e3715ff15704c7a4e50e1bf6cf988e650f45ceb67ad56f1fbf))
(pk 7 20 0x1e51e2704ac60b984af454798679166eb1d2d0405a3b1ddaeeec70cf41e7e22a3dc82ce488679391b88a83b9f8a85bc476e509b5fe2d07190dcaa3df611ff88e45bf2fc77c703b0416e2d70fcf48b4e23477ae3c47f1ac6d7187017852d0958ca77e673c927882e950e17bb8a9085d8a14dd4139628c83c2e8f1153ab)))
(br 244
(br 91
(pk 8 22 0x2dcfddba14ee8243e2bb150881bc60175dd9e4f89444717c0bf6322a7b117237488ab5cdc731e3b5bb1a3c545ce2338f55ee558e23b14f34ca359c50ec93fc9d84a614ec177ee7988802c554753b70a99fda1a8b3b9b4290b9491ad778a48fef130ddac72280d564791ee518ee61c0a5a05c78784b115b44774765e770b89c766b31518e6ac46bf4b4490788e3f08c307f30de21d05defcd84bf6194955ee892af1498f05d1e788248b524a81d08ec32141cbfa676e1b23c3d2da73f)
(pk 9 23 0x1724b3c1fddaac370595dd6b88a16b7d237e2efb6b9a509c9d62d51d866144b0517c8c0d3c4dfaacf11b8be46b76317c51154af0ca2160fe545f23a653c705daa588ad7532a98ff1c23f9c33d9860fe55f6d70ae928e8e2a0c2b148d4a2020582f59443fa98cd6f39ebf6373db5d8e478ac1933f58ef744e5129e96b9ed51e1c166be96ae67aa3849ba94cb7248b8cf86fb4a60e814764b0389cf985df6d5ceb3e6c0ec336485ce1bef159ed56a8e44f503a5269ed4f1328b1bb1c21c2e183151185c31303af6221f721c2b71511a65da463754705d38fe31c768774be2317f0d9845f8101e2c16546e42ab5fd0e4b61b33918f4e63ca705ffc6eb729c9241f14171e236b0ec1edf8887d082d16b747e90545bac262fbec7b1fca7618f05d476382c89da04168469c78d4776b48f8f6076951b0c656ebb60f9bbea003baeccbbf78646cc3544b54b638ec01358264b7b374896a8ccf4cfc7abb63a9944f6dd7f9c4e42c04b85f6143f7dc39f307f0e1d6b94a4b5de810c879f6558c1d29d868a39223f335787472d))
(br 186
(pk 7 21 0x1fd2b48543d8a1fd30aa12dde63b8113bed0701f4a0b2a3d4587cedcd759e62e15d71a391a17799b8c35e1471cf7f0787cca06b0ccde75d4e18cf374b3087c65a67a0a1df59e6dd07e2c7a14557c605fb6b82caae7cd628f4854dae542a6e610ba3fa5867b5d868ddc301d1fca4fd5aa298661fcd1ed5196ec6fb1d82ec34fc55f54eac5abb87)
(pk 9 27 0x17ba460f044ff4347a2f96ac7323df4e01092e28f0893816982f9ffd02c0879a3f8dc7a75874a6145f237ba0570c409f8be16c33cdd866d39537e6e9e89d1e70ca2679e6192271469846114965d8fe61b5b19fff4a66b298b3e85b3c6cc285d6e1fc2c54976a613219efbf7702190b3b59c705c7e28a63fad5022f81d420f0fe98f35ee801faba9f13e62389da488e98dcf307d6a16cf1e96e3fd21243f99e3d69635285d1f0fc3c768cdd2f81ee4c3f52cb589ddb63b1462a3485f58ac79dd98681c0f69510fd51fec27595b8c3a8ea642fa44c6788bab2540fd381d1c132d70a3d8e05423b1734a985d18543c2be191a1f83e04f307ff6465a3b07eb82edd292c72113a5ad283828f5d6177e9cbecf0f5c3e05e970cb77619586d7259c31ee3dff4c74b3ce12c922a3f817db1bad4a517a60c4de77dbeb1b50d4b452415bde4b7f7063647a72eb30ad63f85d5ad65f47a17249d66e5ac2c6eb51e85c15f61e0fe1f5ac7afa2fad5f68d17e3d61d03ab2fb0fb0cfd141d99234fb84763e2d37ee79b183ccf02e9492532233dc91e5453177105893f5ae53d3da3498eecfcfbb5c456efb637d23ab))))))))
(br 134
(br 180
(br 133
(pk 8 25 0x3dbac5efb2921145cb80f29dba45182371a6bed7848c493d85df678a5ce4a4a5bfe211e97bc2e24bed8632da54df68cceb5b7d6e725f1a51a161e699f149a6dd63a5329ecce768f9c87f30d8adf6174e81806177d8dc5f17951ba0a6646a6cd5de89494193592033905b4aab905a5db5ecb4ebee9c1631d3afe96b0bacc6e54f48bee5873480deab753616f85e0439d3f41f07f00d153eaf7d806a48b4088a960b618bdbee543e283e9d4fea67b6e8abec2e9772b7def62a119618e33d2bdd62f1e8cbed3f9e4b7339f78d1b7d7f36684fb6d95ec25d366558a7dcb94e5dfcf0f31a9dbf3a4b0d9fab145a5e99ca2e18afaed675e58185)
(br 105
(pk 9 32 0x79a76b611787f648a65ef5e1d10f8420c5f8aff10b724f6cb4b46e2f2287fe51434faa635bde2f22a5ac963734c30780ee59490f94e2337bd8ccf672e49255f87f0785c0727d92792a17a683f81073e1d03beaa8e9683c9f79eb1e5c854066f36e39a175fc6e52d793e1e06df135dc5cc8b6ee79e46eaf03e7e9cb59e2df3ca9c1f2e2d3a811e977994f69d391540beb25be39a74117bac3c5a4ba69d9a9dbedd41c65de2fca8f54e9d41cca9fc3f2e7d61c50bac7129b33cb7c3e72db1e29d0f02f2452c3f5b66bfb182cbf6353d796b7b4e98f2c0c287a5f05eac1629c5db9869fd07728be6517944eb7ce03124cd2ff5ecb29c3cda2f639d32c6244b92170c3894dc2fa9a6a081f8a6583144b4e4d1b70daa38bbf497b19734eeebc81a934a237658bef23ce352a0fd047e5179940ee28dcda1bd383c815241afd4b5a40f9d25a2e5295f0e0f53a5a2fb48be1580ee29442e359350f043ef4c593fe39f3bbb)
(br 63
(br 123
(pk 6 21 0xbf05d8dd8a3d0b892977d85fdf630f9c9ea77a41e7a81a7cf60c9874a57a5a7dbe2caf1e85d8da5befb36cf6b74ba315)
(pk 9 31 0xe8f2c2436b5841bb174a4a9455a7770795420c921dd397cab3a07cfb7c035fc762d8d3ba477462f064039935e19cb1dbb8b1e4f4330219651dd596ece1f2305e280ac5dbe2587fc625a9e7c456385fd81eaafb9d05a95029d338f29a6555bec77558ce74817160a69b2df6bf12921fca304aa032bc5dec163cabdd8cafe829473d9b84d4ed30737902b392040730c290fe7b1ba7ed625a7cbf572bd85d64b0d53edf728bff4c64f9e2fa76d38b1e9530a04db19124ee1f4bb7ccefb0bd542f81d23cfd1c818061e72d5806f6559f3180cf62e19af3d5a4dc9f1ed314ddb660f630fbe9e6083e5455a700c39d3193d90ad8c5ca79729de453a76902576ee19dd12e7c67fd6f9daa72a4f8a99a37758071064f878ba83758c87f5ac3ae52894936995f6cb03b4a8133504ee2fabcc68c3e415b9b8f5be01b3be87a167901baf7295f4c6d4d12e085f17079ca2f80c2ca779aa01fd07f75cebb118cd058752c6ee42a8ffea72321b85cf2a6c61fdf62ccb5100e7ccd3d6748d5fa476465e230f9c9da080784031b8fe9f7d178ad5c83))
(br 77
(br 106
(pk 8 27 0x362ef454b06dda07573dbec45fa0e8bea7ed1e8ef143997302d146e33aba047bb3059d850fcddee97f7894e2f994f6fb41dea3d12415f406ab0e96840dfddad9aded6bbc0a8a0e8beb98c92cba206a9561d04641d25a94030a7b7dc8305f76b583ab74953a6daa8c8016525acb82eb33cf6fb5f9da63344ae73025aaedf67b1b94936c65dc033b5fd045f3bbec64fd7a994145a8567b05d38b94c4b2e9e296a1ceefa81396418dc7c370ba0becf66dad6928ecf5b34653a7c3e771adda767dc2efdde18bf32374fe839b665231e8beaafa9d7de9)
(pk 8 33 0x2370255659154c9ddd3ee772f9ca15be1f7d7d8dd8a16f57d6337bd6ea67672162285aa469495fcaae64a596beb3e718986258750e22a054e202392f82fa29c9ecf41fcb7166e066591bebee08e54cb73ee2c1696539dd2016a8a281955dd6e51917120f15a74bccd3e96e268bbb3ad2c7afb329c9ca1746c73ebd9f496fb198105cbe1ea052d494dc0362e080946354cb63b152502bd819779ed8a1645175d65ef243be70ef2c0c3deb1bb48f74c5e66d59927673fac55c5037ce9d7d94f9632ea8f7cb560bc12a97c102177b416cc2ca3eb55f77c4a0cdc17d2439d7565e72b1556657ab4b66177d9ecf47625a045eab36cca9fd8a7bbbcc94e5cc2e96bf06503da9fd058a7b65a75f6e51eb757336b9ea50f9f))
(pk 9 32 0x21c3d8a7b30c6ea53c807da525ca01c65a26d6f819fb0bbbb7cf11140d7f1dc0b961d02fa2fdd3806350465f393db57451169d8a82160a3101d03eb1b3461159617e97e70d5a278afeee197f38fe37311f581d03790becb7da89b30f03292df17cee4624b44f173d8ac3564a94f9a0e945bce870c524819e52ccb01c788f146bbda2e573d0ea55fd55c7f114031fd020bdfd4d0e40e82788072abbac0ea59531bad92fb03c0cf6bfce9ca75874f2d1528c9b46e01dcf6f868efa283a4625dcc78a9c0c53818f80645bf8643c5570192c17f4f117d54e41e547f9999a4b48c025bbd342d3c4f9c9d4d2f829ce9078f388f142f9e8ee2c79eb3da98a8925e0fe82cb68b66a67b0baaa1caa542a9603336ac5de5e5fcbe816cc491507bed2d36a085c6317a76fc6e0b8182ef6a59f0aa9c5daf)))))
(br 186
(br 135
(pk 6 24 0x30fd3387ce58c8adf2307b66fb3945e4736a71b90e5f0f5070f6ddb3494db4ba144a8230ddc1f018c9dca906bc27f0d557a5c3502b43bb606c6e42322f7b0cd33ee9)
(br 99
(pk 7 21 0x2c16d281af55770787ce4abf514038452fbadbf1240efaf52bb34aab94cf6530e94907a5cfb540c4177463b9788b3adf1ec1d9f349a7e8be32731e579dc9aeb6b8be9f0750502c62f07aa954c9501ae5616cccd5fd5e513d81ccaa4b8e469843fefc060568fa7)
(pk 9 29 0x169b372751b30c1d17c1e9f52bb057d150dc87760607c789a7753d21a86e0afa0f152ef4cc148d1b6fc0c7f0ddec76aa9f7d3b85e28bc79ed8c6dceb16a5d5e2cfbca62b6d25357359944d722f815b195fa4d3f669d74e8edd6dd637287df6239e9f71e6285134ec6a0b7b0eb877672c53bbe8a85a379b3e762c14200ccd3717b4dfc7d3cea9ec7a5572c54d884ee9d179cd767d9553aedbf2ef3741638f48db30bd8e641ce9ce4f6f22efb716212afd0b3d8182cfa5f414080d3a7b07a9e3cf9d3adf806ec294c166e8254fab72feec77554e0b2a530a418f2dc1586bc51c9efa4a5cec5ff86aba437057baf1db379d3aecfaaf82075ae148c477d8a8c9ed1f928a0f336eb41191ebb059d8c8f4dc164529c7f17e96f83c3bdba10733ba5274876622a0422d3bba9481c6cd2e8b5e01cbe3b8c9da303c2c2df31778e3b1fddb12573532353934f6063483ede3cab3e2df151e5faaa6c7a5747)))
(br 174
(pk 8 29 0x771e4c9173bbed0753d787c9a18d5758f6e70a5cce7d2f347ab2a819ca7a3b55a63b579866e1c05ddfd55b479f1e6092e8731bcb496fd4a4f753906bdd603d24382b05ef28736df6030c5d66769534b850f4e4a9f40322b25d62f17c5c0420296b9e61b476e9ddf5dbec8356538291ac73b75b9eab9b07e99ca77537da687a2f17f49f73e208597423e9474ce9f6f0c8aed632699d6e9d72bb6738a98c5d4c6ec78f)
(br 204
(br 135
(pk 6 13 0x26cc7030c953ae9986090e6efb54faeda52e6763159f05d14d29b2f192fa3355eca75e4fa1)
(br 99
(pk 7 31 0x1730d7b94f32350698199f9ad6771434398ab1892c74b9e45e76c5de9606e5630830341e248be7c591fbe535bb38b72fbb0581d9f613da3c5ff479579958cce82377d4fa045f1147f17a3f4877db699d15e2e517286266b4bd45e7baa2ff844bd7a7cecd5d2cf22c76f081a4a3cf3d021fd3a416703b8cf63b6d478efbe633966c9a7bab4e01a6d1855f51eaa2f3db9)
(pk 9 28 0x21c2e1d6623b371d6408fec9c22ad987d540d5fc0cde738680c1d11cde75b8a8c48db9a51135d65e66b7c2aee5dee5465321e7c54cd3ba5d1e0575e3acfa6e9727d7e676316827d767d8123274be5b992be4a17cbc9b41a6418f2bd4eae3b48e51e70b314b53b245f3945fc560b8740d63c4b9576da56efa0d63d4e2c329b726fc2aad78fa6e9b411fcd98ca96b76d0ef95346fdd9346b32ce82f975920ea7454351ac9a062f02e85495ba67237ad78da6e7902cdb1c8d637d3917d549af68a4dcdb24bbc868740d0784369c17454082f1e822f95ff4bf187553ecf9dbe72694463a89b9dc0d5d646c79da594e3f9365e4fa3cf22f8cbe73baa82bd9364de485fd6aa7b9de794e0b05dbd794bb311818f3f38eee45f4f8e4553ff502155bc7a744d17d3a2f7593a0632ec76dda6c2b8c2dc3a062abfb7e47a288acd160b4fa3e082fc59baddea1a99d360ba7252dc9bebd23b2dcca334b1fd4b1922e17bb72bd5f5a4f75747)))
(br 192
(pk 8 28 0x2f7578fbdbb4ce329f17d3a0e8bc6b058058ed2c523b9e094e76e99cf67dd2ef0d8e2fb94cbd634917ef34ef86de2a9a746b22a69368d8cd3f42f77b3d1bf0b1ad074bae61fd3eed2692cee51d28717c65d6c762bc38205508b72c91db02be96f8cc5b0da040c4629289e1b4c4ac731dd67a3ca69f47b8895e609365f3acdf85a61f7b762a0b4bb664fa2ff0f8a3d196fd750bf04cf3e3c904848ad12fb141ea73a75a7c647ababb60a452f1449a52795d90487d24b85fb00c879f2899479c47633bbea0e6d8a935a52e439913f0f04034500fed5ea67bab)
(pk 9 22 0x19156963262a0e18a5b87944ebb8bf4c174d30d28a74b8941fc0ddf6c19177b6395e4f807e1abc3dc8ac56c61ffb62c578bd2423d69b1c793fbb623459f3638928b1eb1fec1d0c40b37e519af344b3594dec42ca72b1c2c7a9bd30ddd86fa53a53495ca35a8cd89b1e1905affac72c66398573bbc39a7cc5bf93b4eab33bb18f048cc8afc2c716191ba75077d99c174dfe3a4ca6ce83c3ec66762bece4963d3d81585f3c7616651994715eebd31e6482d8ef79f73385241fc302b694df587f1cc7995f61d06e1ca707a5d6b0ba7cf14786e172fd8a3d75b94f66443dfc844b1fc43e1b95f621668852f5e4b879ebc3f92d14734ec62ca82e26b1c471866e76a6798b6f82c5f533962b7c64f9f28f5d2ce335943ce6b34e3054582f1c79c12b94ed85bde7ce4a3bab3382e98c379e1bae692b9446963f8ee040b8bd239df9b34b954c473283c7a2a514b934dadf0f99d8b3a052c71e9ba9b1c7db80126dce97339941ffec9b8257bd83e2e3cc23a6fad3a1e539e49989867d87714afe526d0462c607f3f742f2894494b476f09943fd33385d8a4eee9d67a1893696a9aef62b75ca2d05d85))))))
(br 158
(br 135
(pk 9 44 0xcb4b2286a7a871ac470837bcc7f63db86576d6d775852259b8977f2ef3f32c8c789fdef1f8383ed254aea10afee01b1fc7318e65fc6f842bb7788e9420e3c8a4b75bee110db8d2d5d7ef8a15d8f150fef7a4ad29642c2fb76c7fba43e88c6dd2294749ec858ed17bd92af31d3b5d8b3a36c1fd1fa8239ff1a6867c53eea7a6232f8e1a1fa6c6ee23db6c7f4a7be0399d7be3d4ffa7b4dfc6c73d90a9bdec59f06f4f64c97d1a2c73b5ef50a2af9d1fbf726f0d3d468a1fa9f538cd2750efb49aaf84fac67c4e7235db41c9ad57fdc423ea63bb1cfe6882b18feb64fa47cb04d43963116724fb5ff632ddcaeefe28c365f0a8f8e39d346bc2a3e6abb678ab28b541fcc9aeb2c6ee8e4d118c42a26f6559d3dea232c2e0759e2ae811f87be35fc6b3cd1197ca27dc8d46e3c07b1c78891e3f91fda9d55233b91f4e3e539154ac73b88aba2fb7f08223fd65387ebccba612d96ed8ac78f4db3b83cdaaeb09b9db3eb264eb41c4fc1cfc6b4db5c2e4eacfd32e9c3ffb3193ff6a9962381b08e7e14b16bc7d9d6ba6c4e1bfee9fdbbdb19e57cff5d3b6c5894d77ab386e57e3a7d558cc98a5fc671df6cb6b9ebb)
(br 140
(pk 9 25 0xf9e98b1869f39dc5829cedf94c9f44b1e4942a6c89352e05cfafd8e2e7538a2fe7d1ec721078b07f1b1502fa774be8f962fc4c33c99e5d75f5071a3e5c79dc8daf64c60ac59d0cdc50fc2a9d529d5125ccb8f6fc6e77054fe1ab5d0e83a74169b0d79f92549739f44a17575d853c09ea0fa962857860e996b3f42e767e677452cbea7c9a13495be975750e22372fd8cbe0988b7ec71bae6d29f0b88cbe670de1cee977113e4943553ac8285c269745110bc9aa1fbde3764a0e73b743efa0bb269c61705a953f82b24faf6c7570bde73bb4ed7717c3efa530eb191ac33786c71dc1417da21fa1f3dfdb31e491a63f0c23c0d53588a1ac3f4d8c4565e740b1dfbbc34fe1741c6e97149566c0b772778cf0bc6a90a5367399d96376fdc441f2d55da671f86b9f764e835aa9f592c8b5247b871106ebaa9c58fca4a7f41d2e677864631a38f43b7e0a775d0c22e9ac949688885c84eec717d0707fa485c9ee7abd86222a7558c8cb2ec1f97c5af)
(br 161
(pk 7 27 0x5c4b69ed64aa38966d84c9adfabf194c6267388534b0e6df9f8a94d9c2a9a0ebea28a67f2e3245cc94b69f78e692e9a1c3f8c4db09a9c9ee32510b9341e22c95cefe38856d6ae8fcdca6e7b7551cdb0e669df85049578aa284184cf16f83c3f37c58f03aae8dd988ba714b9dd4ec847d78fc3fdfe7c6d8010aed2699c44f34e72fcf2971a9ef53d521)
(pk 9 29 0xf83fdefb36c8d1163b7ca78a0ab2ed0b85d1297d0eed8cf0f15662c5052ba1d11604371f5ac8dc61a99e3c0a7af53bbe8ed7bd961bc6cdf9fababbf2ca522f79779ac61a2e25a694a0f7bc8d6ffed3a9fc6037d60f889353bf63ced7dc2d139dba5fb7cefa4bf8a21aabd96358bfe586b73876319aaf68ebab4bd5649679197731d96d1fe9f48dd953451976b0aec1bafefa6fc2b7f49dce7596397e77ae03fa8eabbeabc778e28d962d503ec60745e3d9891a8d97e05c523cf5ea7399cc76b26b45ae777d557b1f5ea373b88bdb1164e344a51610dccb5caaf62eba48a17df9a59c3773806ddb6fd842feabf14e87377db2557d23c77101515a391a5f95f540bcf0f7f73c8165def7d91be9bfc6189bf3e8bfaf6fe74c7f673b74ec45112b7fa4e583a9f0a228c4cbfdc1f97d23bc714c2a955d153baae283e1e76fd5e14fcc62e079b80f8f3babaaa874d3195fa4880a58e793687dbe7b47cebeca3f5baf79970ea53b9b6971511575ae3d0b8df254e6e0e4f8547ceb663bafd5d1536def1de97aac9072f90e7a18b5c1eeda5c443e0e918fc6e53eff5a1))))
(br 166
(br 186
(br 135
(pk 7 24 0xd2fb85f0fe3b7d8a9f2326e34781b6961acb087875587f4d2c273866157349e6c3372fe1a9f73972a3d4c0d85545848f5c6191984cb8635df3671be9a7b1ecfc6e67ae9ae6dbe939a44e470bff29eca8adcd51798ffc7a63b39193a4e3ffea9dbec7079edf71b98a1acb8e58a0dcd8f6326078f5359611384fa5ae9b17)
(br 99
(pk 7 29 0x259b8f63d5d0bb6abccd5fc574dcf340e2ef168f1cc86c712e8e24952b5c356ae2f181e3c1bc7b97f9ed1a98963e556311c0c390b8f01b382c5ec330d4ceaa812891ac53d80df308f4fd05c8d8eab3605a7f19b60f39df417ff0f80d073d8e3360b2efd2e4d2537ae53ef9378a4e639d)
(br 63
(pk 9 30 0x25e90b88e0b8feaf23ca21bb03f2b148d119570feb591dec74f85db4329f6921df14e106066eb4feaf2363dbe7763b14847c618476d1791ab2c557b1cf3190e88ef10a3ae80fa3ff44a7dc3511c8ef4fa5c84e76291af60f8efc5fa46d23be6a60fdec3f1cb689af99ec3e175754d083c0f0bc794e6e3e63523d847f37f8e5392458f9eb8238fd2ce0fb0d2e73a9a7f1907b7ec5106066671b91b1c55c96af3e6df4fb5c35bf9a7e846b7ffedf0fafe7fcba7cf986ac79b1c9129a5cb7c8d590b4fe37d629ec9dec74da9d50871b15ba677fa9a6e74321707cdd4cfb831d21a82df311c0d99c379b26dc33775cfffaaa2483c0c267fe369ba74cfa51e9fd3edf1ffa6dd643e46b9cc9f0f19a54d7479c55dab87f31e92af01afe9b30afcff9f043fedb81c67738bfdf1639fa1782fe93781087ff1c18bd837ae9b536b29f4b98e3c0dadcd2e75399ec5c7ddfe7b63b5c161df4c47ff9fe5d4e89206d4c7e67c527)
(pk 9 31 0x63318c5ba23b18f6e4fc2f22b05a0705a8b5c6d4d4261170be42af7729ce4dc6d1b5caba510bb5e941e01f8c2c2f4f1e39bf8f673ab8546da72494e163da361882c2ebf9f9f7ff1fe2ed2326e05249542ebdae3e1f111f4be607c6ec7179f3ffa63185d3b888f11cf9b5f4b3887e98c2e514b93447610c9a4be972117e2e71639b8634b39c8d52b6c79845fae9d75ea62958e3c7dae0473f3db758b8c28c0f1ece26be6fa8c1b8fe54bd86a7fe0711c7b7cdae06696fd8add3382b5d4c1fc0e74df9edca7cd8eaa9d0dd0cd8575bfc692e96e9352e539b8894fd251bf862f4faa391ac77d0c35278b44ee0f6d53a7d0ef9c6e108778c51b6aea55fc99908fe0745cd277e2cae8bd51df33d8213f3ba7d85a4be7a9528bc2ebf8ab95d3e6a9876ae1fc29ba174be28ce0b3a5398b2f363353303c1dd240c969374f5e53d727))))
(br 180
(br 140
(pk 6 15 0x2fe0c423c6a9c934916da17d198dc6dd21b85d740a334db373d862a69d55a70e6bafb91a9fd52b2a8ea6c5062158f1e0ebfc52348fe5f03a07403d757faf)
(pk 9 34 0x8f37320a5fb1446d261c95bf04737d20ef7bcfb9a414724b920ff2838f59225a8e0fee8e56d0a96a7c4b0308ef0a848f4f9e9257711e28c355ad63d21694b53e4680ceec7dc040a2e178ca60bd6aa64836e499550b10c9573694fe31191c61828e09b79c46171fcf3574162930d5d36852b5a5c3fadcc6851859f72352331e66d4f8aaba7766aac0601dfd8ac7052163ed13707c7b07db56e6e2382d3bc0a386efb8cd9f53c212c7c1685b7e7985223b1da2c2b769371ecba1bbeea27cf1b1451ec70b0f85fac0367ff1b443d6c50b81f25e926d7b3251aac16f305b39d75d0fe1d348798fa36aeb1e3d4ad12baeeaa2113e8efc61d0522e0740caa5cc7d86c96a9594f99d4ead7faf03757c949a978f074f655cf88c2b1c0a840b2d0c9eadcee5f98ea8582d5e2e03547fb04b46d26d629e2b26da052dc6a94f8a9083ad12cbb98f7dd6dd0b552f1b45e0c46da4af623a5d18aaa2b05e46ff4b97edf88e4ef2340da0edc0463a43da3bd455d11818dbd655ab0cac8f253ffabad2dabf8926d9a4bc96cb90aac067b373385e649b86e3f85e2c8f6d4b86f5d7bfedc8ab8c3e519d))
(br 174
(pk 8 32 0xab51aa0c6250b72680ea97e517cd8e4f70bd2526beea50b80b7ffc3dd02f8ce74b9341e83a1c3546c317ce7dc5276837921541c0da5a3e234fb56ce73f7e8f18ce57f5cd9ae2179cf591e31277a5d0731cfee1ab755137fda397bb4f79dc8093dc2e030fb75f44e479089c311f6270a5077868d55b7dcb75fea50fa886ad24bf6fceb7df2e919e98f43358da54f9e14030c5f655ab759440db1c7ffd1498c2956ce7d9b592ad3af)
(br 164
(pk 8 25 0x2989d8e73e4a1eb8b7d3e33bacc7273cbde2c4f938c48387def4b355dc94eac71c673adc9dba42ba6671c47cb271339eb7c1f4b6388efab00c4e2c7f8b9f3729c9fff1159f3494cd12438bca327ce6aa5086f5d6ddfa5c05139d7d9f61a8350953ec56f84fba9fcdd8385c427ac77d0dc4e16e2974e8578bbac96030a42f7e1724f6375ef1cb386bbf7d919d6e2787733de2e6e8c58e06a9fdfe28738626775efd1b0a9d559edf54453512f55)
(pk 9 31 0x8eafd24233ff9344bbf87f368b04b68683c70118e9494f9b75658e420c426f346db80aba6dc67f80cff39a7786ae9f17bc8d56dc07ac3fedcbfeb288b95d62b633860680754afe735e1a364e115abbf62890a0e8cf22a2fa25078c9df435ca0cc6799b6332d6faca7d4c23b94fba7c58d269c864a02ccee9cb9419a4c94bf4f9e1a157fdb1c46477f6b147de9ab06518182df6ff17112e9bf82904c07fe6305ffce2171e53799bacd349fb23c2f5624ba487fd23cd0ee7afeddaf31e5a0b6d1f04c01b35febfb74c6ddae9cb988cd928065fd2a6af639ba2ec527371f7495d1d614fdab530e7ad466e1af7944f68f16bfbe63ee9a693e6af39ac0ea69655bfc7adfb1d8aa60a6746559cb864b54cf98f9a41eae87ffb1a8c63955d5599394f9b67dd250cfd9befcda0b9eb1c0642197686214a5add0dde65faa3b1da3b18b11c1f671b42e83aac9c2ce33ee894a216bec2ce53abf8521a87f30c06eb25efc28bcf6fa55d5c9)))))
(br 170
(br 155
(pk 9 23 0x3969de6c951cfc5e168be76c5f5bc4a4daea2f3cc7af10be3f30c0c5570be0371283f1c58730c06f4b1de7999e012ba3cc0e2331870ac67b4a68655d43a255471efd8cf0363d17c5e7776c07ae26ac85e58f573c25077a1c2d37e2ca742d2c537f5daf2ba72c4a0352dac3c3b7e57d8067e166fd0757a5b15978e1e93f6b0f83d6502470744a7e1705f12dbb14e517cc912bb9f6c585610ddeb35e3bb4eb9ba57d3f6c6ebb8ca6907729ca64e5b70b96faec5397eebb5672b2c2ccf0b54a1f7a9455e3f4ffd530fc094b7df803bf115c4adc048959e26d96e8476719bd4798ef64fc4d16f29867ce56b909e56e9faf01964cf37e7e44a1295dd701a0475fab967c67a6907a62f670129faca7c2e2352c3faeb3126b6883b39eac7ae965e5ae4d2117dd54b3edd1158e028727baea4b28bf746c2d2f3806d772836fd5efdf1d4c09534ee2fcb1347eedd7869a83a95ef7a85bca03fa19fbaa8ec73cd96bf8f36eaf223342d14f85cc7b58cf77050d4d01fd0fdcb5d1631d5e8399dcfb77d76984ca04eee51fff)
(br 161
(br 124
(pk 8 21 0x11e3f8f33ce8a524fdc3c1ce1c1ef4a7ae2b4896eb11599a6162e5bfdb58e72fd11a4560f1b5cbd46d3defa29cf87116eacf1654ec5292e54d2704ef536d2e8d4f8a9e21ab8a70b94f678d3b9ec5315debc7dd8bf67a9dd96a6738cf6d1241eb77d9f6658a2e52abce51e172bc9d0e263ccd273ca7b4bb03bacb989cf70e439e69fb590e72bcdd613124bf22b74969f44a7bfdc273bd7872f344bf67fb2c23f28cbec6222e29f8452fddb7d3c8fd6e6194909e14fac9854ec7777d996e7628920f6fa1)
(br 180
(pk 8 21 0xe58f397ac97a467970b59e39748779851a3cdb94f0e438f96e0622e28554a84a7cb04deffdf64b8f296c93264a2ffca54eb42033e97fe579843bcd4af253957f80edcff3cb1ccd17ad6143514f3495a5b43cd172c5bbcfedc8f0ffd925bbcc00f58cf547fdcb9c39ff7f7d9ec9f69478ab2d51c97ca64728ee291942b3cd6eebff7eefbaf02d5cd757d5deb753ff97ec707f9f27)
(pk 9 24 0x7dd8e7113646b9b72bc9c36a35b61e6e64d0187df6b26d07b9eedbcca6279f2dc5c57a5b863c92dca3f846bce29866cdabbd8e97149a75adda7733db9fbabf14f63b8baca7ce3fe7d9ff2572993c31dd4bfe1f7d9c53ec31cb6f1e01bf512c92b37fc8d3adc81766b88313c8fe0ff4a07d9ade71c94f1ff6529e696afe4baf1cafe1f38c39fe388f9ca9cd951cb1e1301b4864456cd5791adf9e44b0cc785cf26d93bcce73aea11f14bf68efdca93ff58e42495f54a0bdfc968f14eaae3e033f7758131f76b0a3d25baa959a23bcc8dfbb9bfa776818bbe110e380ebc2cfd456dff12e9281b76d6b39d4c679f0e4b8476d8dbd24d5921e9c7957990ca1c0caf62c78ee3cc3b6b915f0e7ffd36bb68f27678ff2a0319628f20634cc676e96df9fe53bcca8922583bd51ccf07b17d403fb8f1f654f2ee5ba11e62aff5ba3ebcaf2709acf3cdeac74f8c3fffa392bffccf3617e844e4d87cb)))
(br 160
(pk 8 24 0x639c433dde4a094540cd75194ca8360fbb63cf7becdb62b97b633cf3577d403646643c1fd731d36a7379edc07d59565551d4ce72fda2edbd4e27a1db1ebad0279b5d6eaefab769bf7269b6977db14677c3daacc825036ed0ac7a7dbe46aba2bb561f3d23fedaef563adc4f8c22b6ba3639e77fbc4e292db3e2c91184a7fa888fca249081b0038a169ff7523470de5389cacd57947c331aaedc67b9dbeedfd)
(br 165
(br 135
(pk 8 22 0x4627eac6f0dcf26aea06c5f4b7da04c70e0feee0fd1ffbe845cb26867b77d6319efb995ba9b37f2f943d47b35f64951f2e3b9175eba72b1a3e7c677d93ff50e5e47b7c872fbecc77e591eaaefa2abdd5da9f270df87353aaba3d3325065240d9445261c7f65bec2f97950be1f93a050e52424a9d02db3577709e255de72a588e686b74264baebad3f5e0ac794f6b6b9ddf393bc3cdd4799)
(br 139
(pk 8 27 0x776cd778ef4a3b834962abf9bf8d8eea480d17c266192c9a9b813471f9743ef971e439dc549a9f5779e17f44ba979bf6d092f2fa9344b09afe422bbca4ba76d979c83d7892e592fc324a2f92ff72ba6193770112ca9cef780dc87ef2019eb251784c477eeeb3cc9a2adfee8cf1b67e83bafe840c94f0fdfca4b39c92db80c3d5280c96a706217f2fa89d5e8fc665c1c83934db720f518aa10db53a0ec66bbf95bf0193497ba0bfbaa7619f3c037d7290cd145779e2fa7d5e73fc33c89b02031539c096dfb42de94c0ff457c35750ef792509dcefcfaf20a5bf83eb88c7d4d234565bb5d63d2676e6ec1dbf711c95dd5704a6538bd44701a7cf22f5d5d607b2547ba8392d022a8d09d5e13dde539501a3e5c23e56e87f1e81155b99)
(pk 9 29 0x1da2fccf39dcf6bbafd4a2fb1ea0e8951e2768edf80c847e7a94eda9f0624b2ad77ee273b807ef39d0edf0f0f3b7c2196af2efae9bf4b3898674f1e2f2fe84b7388f51297cee8723fef1a0e728f4ceb704adf9b6ed7ee5e70779094512a0ed1de519cac7ba5d65c0fb915f7745725e57bd7538bec6d91cce0947b1e873b81b025036fdc2d4da5b6e6404cb38fa84c2a292bc9f1a0e971f08ae5f7a9fc58cc7afdc433659ce6d93bdbeae8bc7eb7325744ed1c545e42516b87c7e8d18d2c5fb0a1d12bb4bef7b5c9a728e5799f88adef08acfdf9968f06cbbfb49be787ad3e10366d669968ffbae9cb7f21c6d813dfcbd75da4e0be4e8f5febca73e72284d4ec3ea6d8db325752c39abd8ddc2f9787e17e1d083c1fdcc840c1f7c6278f11ece9defdfe8c364278a3fde5287a9c8a6db2c03d98e7b6dfb925e526914cf8df4ab9)))
(pk 9 24 0x7d2ceff0b89ebb4c7f4dfbc3d73ee2aeb25758a63fdb6387a11d35d5dae24576f19812db96f96157dab0f4abff0673dba9576d6ed7973fdedeab597e106eb4b484a222eb8cf8e971c69aef46c5ae82b56c238d96badc3c7fb3d0739d6ecb6fd752fdd69708c92ff9b5db455b8aa04f1a624b1c84fb56a74466ee6362a5d5d1c519de1583ebc392d7b2d2ec909ffa1598afb5d316ad7576d4eb7271cbf54e6493cf85e12d3ee206e9be85ab74bb177c23ae88b6eba9e6791ae00f28f3fbbc3339be35c4f96dc795ef252dd2510f6e1596e54e5394e5fa2af564bf79285bfe13dc5aaf7290ff58f8a22925b9adc54fbdb0319e7d38d9eb19ce78f7bf21929cb119957db63a1590e06124a9e9be7129f94c57b63907856967f88ebc475d5d4aeef8bc87792bcf6d7772afb6036e7db83f950559e76d7aba9ee3b70fd64b9737ec7574844eab6cdfe43d3bacb76fb1d4e964952ef0c1b1e7b633fea15b698e25d7bb6ab3dbfdf45451329f143b96ba1f14b5fcbf22aebbf30c3d7990e5b9)))))
(pk 8 29 0x76053b23732572becf2e78f42b778555daa552929b15fa148ee7f4f9f614720336d3fbf0074e72fded9362d4ba137ee24bb79dda4b8eea8f4037168e06cfbbb4cecba63fc0d9e2ecabf471462177b24da9a7d2e7141c3eaabfbe91ac616bded31b32d3622d5630199684eefb49455f507c711af64db1b445bffdfcc6ee6fc2ac81fc6dd7b31b79c0d9ba787ca0ebac8d2176fea5df62e6911a5543f58ddab2c73d80e7459fa52949296fe5ccee3e3b189778742a1fa7aa539e99cab2e1eee8ee7d4da6ac1b65fd9dc88c3e03c6396f383ecb64051b409f60e575f53b840c71cfe5283bf67d5bf5e90a5ba7b8f)))))))
(br 113
(br 139
(br 146
(br 161
(pk 9 24 0x75853b42382efd5e2206c703a76f44cf638b847de87144db7bc458ebbd2e174253b77d1b60099f7500c859403002678ba1c858e6ff748d33be99575f0c6fa8e150a4db115f48d3790a1cdacf5baa39b88a0a875bbe8883d3e2a3502936cbf210b99fbf32802fafdc6b0d49ceb1a3ef1ac9c6782bb5bcb703210b5b329c9f031ac14a80f97758d68a4f86e9609d2ea3dcc7b47853f291eb53ed99080e9855a2a76cc46f6a9e7b80b43ea39090cca71169829a351ca79f3444ca7f016cc43300c3cc8648a2a19c662e0e6320a22a1d5f4cee531725d0afcf7fd3f0dc63d4ab592a7579f9f32045ceb0a4fecdf5d82a81bab6d51c5ca2d5d8ec51f91a672b54e81a653971e667b1ccee537a99b92e66a9edc426f8714e5c282f3efa76df50e4696e14ce4227b9b9394e0fc9e7dd91e379d4cfc32f61703cb)
(pk 9 28 0x466eb141e2afa670cbb66748357b5d840cdd6f29e3311f28df12856bee03a62a0f7ee67974f857bc7b3b8f653d36ab8fc06133eefdcdd3d3b9bc037a994de1e68e28558cfe9968c7b2216ac2b67f95fba158aa255580cdd7b3763920c7352b1db31bbebd5fb8baedcf86dd6a29965445153283ba394df5c4de3ee10ad45771bb6e045f9ba6eb6c14ad775ba9992991cedfa8dcdec71ebf7a72dc158e71378de251dca96af4e67a3a2b5e1f8db2a22fdc77af2bdbdf577a331de6e87f157d7ab1cca23a3b0cd81d5a3703204fadd9f474ee6f266546781abf313958e6ebda253e6fdc4719fbf7a95ede5337397e898b88cdd204a8babd6e8719ff63c0333abc2ea8e3394e5d568748376d3a036334fe16bdfba468bffdc1e32b77d45fb782ff455a9c7e977ee15ea1899c729f916b89cc2d7bcdef0c8d078bac79f6cc6e37428ca8dc5769392e0b9bb2e03c51dc8bde05a605895ea7a9e9bd3a3742002ce007f74fe5bd35470753e32edc5c77edbe8069fc281f0263cebb))
(br 136
(pk 6 27 0x29ddb70d7ee00aa394584fbbd52e16d1c276772adc174ccbfa713ee29946b2a98ade83bde35995eae56fc2ccf539b058fdf7ac227a4d193b)
(br 155
(pk 5 24 0x13eed3f32af6ccdd8ef51381e3f908cdd1d51c7a174da983afa1946aa9fc15db)
(br 166
(br 106
(pk 7 18 0x230e28fe556870b8c8e60aa6474e3c54efa2753aa13aab9e7b68fa23e45cb813073a7d105ca95285f40a328eb4163510eb827970d403dfaa5554f361b89d36eb0333354a130757f0d5aefa139c77082ba27d468eb0b1c2c271723d8e16c3bf3da58c3a24b5fd4a13c383a61a94743530e628f01cf9ba03087334e6ec6aa2aa116bf)
(pk 9 23 0x43b55dba7b1b8108981e2856a5020765da20767c5fd39ee6c76d4f8da21328a7c4f566da2e576b1de185292aad8c9a16bde17d726c6f4c44a9b01874152e272fe6ed11fab5ae7a2ae6fe8fa2fd61340e9f977a5cdb0a9b42f79966e1f9389cc56aa61c06f7b385da61bca8299d4c15427fa39960f17299080c3fbacce0dd52ce1680c3c54261768fbf0074c4ec61764bad7f53ecc27535485c55a3e882fda2c0a568b0b90e037585e6c3f13377e81d8f0fcdaf64d9b59a07518bf689ba580253f7eee5066edd53ad4747b2a0d13fe53717e8d558dbeb532b4c2eb5d794bfdfd398731549e195af60606fcbba3ce1494fc355aa5022621d4ea69078cd027b29d0e1fe4a9f26c791ef98bf37e4a39fc3b4437bf9d61ccbf26e8ee51b62675d373dda7cc598cf60b374df2dfb9f31732c3fa9bac8f7b07f030e9900c2c0b4db772dd681098b88ded8df5cf37fae0bc7b883f7d1488e4621fe66cf63235))
(pk 8 32 0x26c65a6c9bb738d781fda22cb7a75580c161bf172d5646a70188acdb68e2e4daea2636d25420791de677ab1d7782f45a382e6c8c06a721f0d8ca82e99cbdc069f54736d86bda2f3455d7c8307b7bdcba21357956101a3c176e64d1617bdb33791a5fbb5e190db1583c43348301909f83fe7e8d684d7f5399bb1e65361fd78b63a7cf6c502c968a0338c944e422bda39a3a28b01b1c20d9892e8586cdb2aab09d1b349f0b858ffe82a6d99e4764a2d9607f456195f9254d2df1cd57d98a716d9bfc6ea2719d4fa236fe92e8c16e262d5c38ad578cafd6e611711b8925ab0cf6887afd1638bfa74784f3f4c43fd4975cdddb074ab4bd50d4fa170a33c9b65b1dd633cba7f62d7975c61abb63f55193d)))))
(br 103
(br 135
(br 151
(pk 7 19 0xa64fca406ded544b7dea74e1f74fbd8f5f667b55fc1fcdd1586dd610646814b424f6a7f62b6619cc3c6f04a64a59f470464a9f139a05f9acb05c5a0b84acc51284187fc64a5bc86c12520e9d3ed3ba62a2bdf8ca2af75a985cc66e1ba781e038d88c37ae0220c4f6508dbb481e1701f68ca334de5a1ba0dfc37978f)
(br 159
(pk 7 24 0x65b18bca48c7a40dbbac94b35db31c799c3fc83228edc7b4bf740a5a3d532e936bdc53ca53cb7436495bf6ba7d4c294b5d69b6588afedd9709076a9f0e47aaa5ddb1f88abf58d1edd4b91e296b23d295ad390d9ec854cc7db125bafa9f1152d9fc978162e1b02e1cdaeeb62994db8f2d65c81aa4f0f)
(pk 9 27 0x2ed38443c01c7aa7b741e483c73f9944fec661ed9abd8fec0f483fdc96a2e919c4f6597032cba7abc9a67e963113da7db376bdeed9b920dba9fc70cbd3291965d7f5a88a1c6f3612d0fe9bb7639068245639ec4bc791b94ad5f67dd8d8e7b2ebb665a369f639ed3647473756b436633288a5d6e4f81241a103c0ec127e286db1b76524b228a965e30eab406c7f94b14f607a59071cc6c5dd29253b1a13183a8a65bcd3d186a2037d627fc6fb897478758fd46e5bb1b4bd6bc0ef36c1e5eec664b31cfeb77bdbf288dc9a4f4b8cafb89feac5e51b69f4b91486cf64ef64a058e42b575a6ddb5bbde37d7172ea19cc1decff482c53166e987e7da7a8792d7f6cdfe2133ba5a579dcf90f906fcd1e9021ce9c31b67293baff02a71694fa44b653db05e7c7abed36d776da56b9495a20d7f11098f8b03b15960dcb881b537d3081f9334339b6696e3694fa9dcf5296a97293babc443a7d62a41a5e74fb2043e1c43c6c2ea283d4e3fd5)))
(br 151
(pk 9 33 0xd1cb175bbde66b7e0bc7a419ecaae877168ec66eaf0d4cb948d63f04bc7a29ec35f788bb4bf878963ef2e3703b1e4a518b86e7e117246bc6345153494ddf0482148f0bfd8f4078333c458f1229341d483a71c67c07b88881aa845a63c4598e041866e2e9ca6153e318783a067db28060f1b8f1478a417683d8cde650585949920752ceb2dd4586c5664f28f7f6729bafe25d794ed1c1d478c35b83ae594c94b76492f4eed54bae04f91bb7f3e63303171e8a70b6529728afe2484199a18b2eada8cd0b6e86acb4b9f7051e8d61fca8ef7bf73bb45bbd6229fc8ffb530baae91f747955d51cf31adf67b568f504158a0f25247fbd188ca8ea69ff4897cc45cff19067bdbdb37888a8f3c5861e2d28a0f688981769c667b08d2e9955c7a25912733b51e249bcaaf02691ee04ce8716e2eeda6530a693d03a440cf799e9060f0986bed1163cf1160836907cb40f3787f30d778882b47018142e657d9bd1e248891e076e25cb416a8f0ac6fa74e688961ebbc032732534ea8e106d9b4ee8ed0f7cb492dbaa8ea6f791f8a66a9c6e968928772b45a386a2d7df299f4f25c0b68ea925a9c1d13982fb40c6fa6fb19e4973d3d549ac6c957a52c5419d)
(br 136
(pk 6 27 0x2bcdd36d3c588abd8d36bfb2cb597c5139884731d607abb1ccb10665924234e552a87ca4abf4e211d22bea878d5a704658a3a50eb89e43a387f1e4d)
(br 159
(pk 7 19 0x17316080c07a13d4ba478b8732534e7456436e41c66fa2be5d1ec5176ad7059116e2f4807a38f05e95de034fe310919e2095bc1c045c176faa1751eb7a74e0f3c485a2a8e2e85d3f9947a03d4ece7dcfb171e8927b21971e2bbc7bba5b818b7a78101fdf72344a17971ebd4ce16b737e292ec36dd23bd51cdef53cd69a6fa9f4f)
(br 179
(pk 6 24 0x48394d507adde1a6cbdcde799343101b7e1bf15f624aa3b744396842e4b6884d128525574d3db7e0b9b5399424b6a96892dd3e213658bca4cf923b652fb9293d7bdae46223769)
(pk 9 38 0x7d01d4f14e044f17639e601d1ea93f3316693403fb00c4c45374382e20c171cc581ad3dba174bb1c20c398b7d7b366edeb01dc59b23e085ba9aa5bf658ba2536dba654b9cef168faf111248c0dd9e655d5f552af7d8d66d94e6c9782ab8a1cc20c42b3727a35bbac11c8ac726aff8a82fb6aeeb5ba98730833d98a05bea2eb666d807815554a7f4b85b956e27d301b9078a0ea5a3fb7eeb479ec39841e59051abc16a64f0e603269edf6262e13682eb578bbf74faaa7f4b5ba46e387331e9bde1068f3d9976e6dbec9e79be859100c6ae253d707fd216af7a6d05e1d504a38f6b1cde7de9bac26fb6482d3daeb76eb0da41b660f7d11092a5a4b6beaa2956dcfdc9cc517988eeb04acb09b742282bbc9a4f4fe811f7970b3281cc5d5073b709cc65ab1b11873b592d10622b7996174dc420d53ba36a92336c20d86dba8a23fd173ef4a7c178f1541b64badaeed994477d98bf4fb36d577eed9a5af50a445ba132792416cf290de5d1fbd7b441d5fc5c1e03a70fa2cdb08d6da7b0d89236f7551cfb82f1d3692a25114be2a104594d53d))))))
(br 133
(br 135
(pk 8 23 0x318cb3f2369e03b96448a516fafe2e11eb12e1d5e4f94e4b1f81d37a9d8e46e30f0cf698cd272c887e8c873347e3582e1a910755f7f3b5beaf45825393bd0e2ed305e5a75b352dca5575dea726a7d2ea6fb25a92a5d96446ceb714cf08d79b995ae2792e44da92935ae4b12e09978c8aeb0c914dd5ea665d21f9da6ec7ea06e9e4b494579bb6616b5e5cc64749f764bde1bb6a9995f6c5b702e64c608e2b0b95f6f539653927ddaea946d2e030f2efaf32adc410f96bac296e4f117bc2ed9bb6df62fd)
(pk 9 28 0xe567fbd51d2cfde70ee8ef787abce59065481ba5b727789ef7cfe3393bea39f7d2fb0dcf3225cf180f458207ef84d1d72922a5a5ca48dcf7a7aef5684c81ce263df0f3f3547170dd3fcf8de5afd87dc3d965ba2994cf376e9938c78cb96f51c7dd2f04155d2e522e8c0e6248ba7c456f0227a5c9ff48b516a8ed1c4937beedd5e27974466e0745c8a0663438dc353db2d3e286892378dcfc446b7dadf14ff49bbb6c64a6b48c4b229069d1177c1d62a04114b5de711bbb60e86f02fb2922e2288a6ec30c377f4b45cbf9b9778fe52608446fb308a7f1b37c1d9f19694a5919c5db5cdf69d4830750225b0c0eecd1bd5c557483074cd7da05b365a0d4902a57bc1d3eec6c5230b8186fedadda41d6d02f9622e92054a7b7bcdc2954707e8e5a0b547699f0dde61f9ac6f9fe289704177dc453fb4b70b87eb70b82e0357baca206d04cb5deae506dd36c63a75deb77588892d70f4ba32dc024127115a5ae906174b8020f6ecfe19a8e0be14f9f6820eabc2dea9f6337d5389e5ac50a4ba105de2d149e3ee1cedc81823ef506336fe0f6671bb3d15a4f31ac9de7e683b755a1757cb4bfecc828c46235fcf6cb36bee4414c88e1c33c1bc538b5deb4c436f53d))
(br 136
(pk 9 33 0x13c5d396b4bed36aa3d5fc4f8127c3dda5c534f0329e29b6710069f26afe788ee9cda2c018b007d6cb76dd9f70f1d9eb258ac6fb57badbabfbde7b167730c40edefb4a55ecb32a9b24da969f772b1b147b6a01bde6d64d53b6099064ff440f223beb8bfa9fe4a79611c907368e06eb258061e3d0018b65cbabd92e54137da991cb4e9e316b4a62dd6af32bec06a76941d363d5576bf07aeda24361cc3957e9e5eec93bb1b44db5baa8b34eb80cf107a12fff40ff252929c3be3611cf2c3fd56ea99344d84e472f484dd6556bc129db4cbfa7acf9538a3ea1e0bb3acc2df8297327c9860b49b5f56ea6633d25c8a591b2889dda131e99a6b87b15ef258c9d9b52f5a5553b66faeb147481892a9c7a0346d4f5ebc96a05a2327734d33d9a38ad727da41e44a6d2c5dd1dfd4fab)
(br 109
(br 135
(pk 8 26 0x252aa618769a730874171ee28a9171b38dd39d63f92ca50ea1c320a7c8feda0feaa1064903b7f3ded762cbe8b77154ed9864fdcac75de275ab55dfb99c7de7f329bda40dbe9842bd53cd11752edf1cc1faa935cf5fd36ca1ccc22ed725aef631babdd868e14f53a361cc5dd1c0a06c06e7f57be92c7be361cf19cadad70fc422fa83b4974906c64e696d97ba99a76619729171920b6d5129ab2e236c339a2aef919b5e2eb66d125a1efe6335c2920cc97b995f54c9e9717747968f9323b6905cf53d2eaa371389e176933fd494c6c2948f7a231c92c61243ac22e374b489ab89e9499ad12ae96689a264de76671387f0c4a2657d6b8dccdbf8177d94a5c67a64a57f22371cc170892d3c2294cb97f969a49cfa39a4a7cfdbdfed)
(pk 9 32 0x530b036fc7ac6376287f4da0b7d5ed9a525a8643235badca9e173cd8ec6948b6cc7ac5550b533daaa949e26da682af6f9f840d3032480e607db2505ad4491baa3b48f52562b1e8e0b8c27e640627579db5efe1ca9e82a66d0b93852d425dfdbf6965bad5e2e99b570e68d9b5ae4f05d104186e3b7ef335bf659bd8c6e03759d91a1e9061061fccb6627a701667b54edd03f15bed13682abd296586a976bb66c6bf911a465da7f7aa4a7b76d3622d763552a49ee52709c2a5e1c176905cc8dd0e55037116a5799170537bd4b5170365574113bc3a76f9534a058102a344e6ed63a7846856680a2f254d8f40fc52d51baa0e83f690fc5a5a0ebb58a9e320293836ec6689cdca6e2195787f388189fae2e60a7b2e64e468dc4e6ed4f375c406c71e80d80d5eeb0b5ef0d52d3cd8e32671636f1b14a7aa44112fecd259949c6e327653816e646888dda21f993db1ce22734f2a4a94f389dbac584ea70334da9879ec5875f84a42859e61726bac6e5eeaa24b142d760333b4768fd))
(br 100
(pk 9 36 0x2ef2fceb3474f13fa7935bf1643fdb187ef79158aa617237b05c083f4fba80e87a9265f4a79b03a6cd3cf4a6cd043b6dd64d5cc77a8e653ccc8b41d8aa6177d7ab1a6c7a6e196a67b29aa3bdfdb61b125f61fc3d81b1245af789cd51d1d69349f8bb153cc8f58d36fbda1185130f54e8445d73b47ec5216b9163897224f27065368e83cdd84329747584f127b1b241e45c443da82f4ce354195f815ec858a811ef6622074f6d74f34e62c72ef16aac227af037edd375aea677aa41b14cf6ba942d6ef799afdd8e7e61cc8d51c613d8e87e49ed3c433a4810f2987fa7054f4dbe93555d902ed12dd69b3b5bb5c8a0944ebfe1177e14f5ada5f4b5a71ec0253ee9558bea19772ad329f470982e114f3ef4a6ccb76fa0b8f797576603d8a137d6ba5c8ad518a69efb7d5fd8def22ae67b554b84d2508996ea6d9a53814461d089710eb9edd677b33754d3c436a45afab)
(pk 9 30 0x44a174db32c6929094cc7766e25cd88b5da5f47d76073906df0b51d7d63a7fb7196dd3342d94bec7a2237537f896eecc90a32993ca6768df76627889514a4b19b613322c0a05b54fef513cb81332b5054958efb8a0ca361216bbd4334fa208a30d7296369714088e845dfc20ea1ccb5da53622968c34c2e30c9512afe2fe34d6edb01b970999d8c7b377948dd10b4ec563853131cda5254dae6d1d2d30a103b02875fc44594e8c62bb74c2c6eec1719537ab1d0eb73d09777b896a36e9d2e714088b5c7bb35f96aa769190cbed36c616cb3bb3109a52525aea57d138b9dd5318bfd3a5c450f55baa6cc5f4df3f3530a5ba655a857c80754bdebf94dba3982e974e8766255483bbcd1fb2d29c26fa2293ad6ee5b8ca305c2e8537b7486c6e46fa84bbc92908cdba95f54f4711973a743add4dba8d9e96bc51545c96c4afaecb721729b6d1109e9ed8e4b69b15f5ba9e0779ead3a5c840cc6e56efc09a2539565aed92d53322e4bc093cde49775f482858a27bb252429fc9edd68e768952fae19436279d8961311214bb74a4a945c1d536b9e8fb1b8ba09ecdedd6362896ed257d47b3ab)))))))
(br 121
(br 109
(br 155
(pk 8 30 0x216d10c1d1379f73c520db31bae512e72ca08e62f25ad616bfbdeaf328b9e1b5a12ffa26f3949035526d2a1a21983bc287ece2735f973f0c6ebdebf5ac610a399bcce245e4b4f0851b6a049cfa2e7858bc8d215fffc67c50283470d3a0e149a6f237fd6a5930acaa56ac605fde9cc34a054f0835fc73dacde8e99d058a2502594329017124f3692f457782b17e868a96fff4bf9f8f9a7a0becde106a72feceb3da14e9e17408bd1b3c4dba25542d73f3592e9aeff3c4861c6cfe93dea4212c2063b584fd755387f17a36789b5fed1320e62f76bdf5d)
(br 100
(pk 6 24 0xaa54b5ed539e29d388485dff6cc3f9b6738294ade47fd02106c907467c399ca4bb4556aeb2fd3a738b3884828aa2ebd58ffc3f90bada7ecb45fbb6d6d7)
(pk 9 31 0x50545381aa5679ee5ac25d5ad54474ab66aaaf758dd290740d6aec222ff7d3b5b3bfa052e9e929355e1fd57fbac6e1522525f65aae956d62ec539c14aa001ff3f4f269548a0b4928e6e4749de6543abafa10606d3a1ccbff79571ad58a15611736d6b39d2e2f4213ccbfd4fe26d99d3a906106b5b1415ba73a9de2274288ad5b42eaad916711b6aa24bf87b94ffac8bf0747a9fac8b0ebde96a13ee05fdffe22b598e09f37d8f53c7f8b9b9a4bc177feb8d5c5d547fd2cb536468a80ceca0bec84487bce7ffbfee824bf6719d6417b93c17eabffd6552b52c8e62f84d22af1308ac6c3f007604fc2e6d8b4f76cfbb5c9a376ebde1273be8f5556ada7107e9e7b7fb0bf726bdef95787eca2f1e82f74173705d576c14967ccce713239e191755258b212fc269f4435df6c8149493d069c94d7b0bead62e68dfc499dba651e858d1c7f3dbb58eb22296afc76dfcf66575b1d849e2f1e99ed46e017a76f6ea7b19ceaa6432fb96b2e35d2e166517859d165ea670b32a5c2d6fd20da42bc412dac5df)))
(br 106
(br 123
(pk 9 34 0x5fe6c5f5489b1b89034963d7cafe2f93c45be26233f1902896aff8c48f4652e2e26dae228d8be17768bac51e8cbdc104e62aa762fe2292d1cc8d856afae4f29224cae7b156a3f2584f8ead5cf7611a282bded9a37ea279c911144f7b2588a36b562c11db156e0aa946ccab5171d97c0b85df190f63951afe6f7acd88da74b448be4b1f88d17638cffaae11ec15f23f190baa949409d81b4fd9edca09dfbdee791a6511ceb11cca61b3776c51e89e45042e3bf521b1cbee093b23c6225fde04053e623995b33ef1d538fc2ffe7fb0e38e45a228d7374176654fe23ff628f5b34745774374135dcb78d772dd6d872b5d1289c6f7ad56e513b378cbfe2ea1d52816cd4fa449473df0e5d818be6ecbaaa10a482b24a4952d2eff0507515f22e8971add67b4d9bcca1509ff0eaa0308acb377201bb0b9dab9ec50b9f88a9e73be45ded196e6ba39279101d4268a7951608891c3828d9945d1141cc676290d91a2fe17bce74b9fbb965a32594931609b96b474a48be6f174dbc64d81bb47acc40ac1d19556971)
(br 103
(pk 7 16 0x16a8da52d363d7d0ba654d93dc41639b5c94b15ae8f0a3edde2e495088ce2d2db028de5c6f2522da6a83991a52c6376939cce22899290a4f214bb7448c7219b228c8de2d295547b9)
(br 99
(pk 8 29 0xc747577a5da29688a0bb99c7c89f988bb732bb4e7acb4a7bfbed3664e594a6f26ffdf2bbdf66e3bcb8ff324417822d65a326d9ce235458d25fcc8b05637a317f172373c96d24fdf05dfe2375d368e93d2e247617695380ad3f1837d1c24ef14d7ff3d995d6ee3b911e8bac57da082f6abbc828d1ce0d80376ce3b166cd4e2eae6c55df523be31d888fc6b3d8bac682b55cd2d2e31f46a87389df3fcbbf5db626ffc2d0205d177e5a1145aa8be82495fea7171133293e9ddc4df14ffef56346bbd0219aea09f9a5dae3d7d62ad6458f)
(br 95
(br 139
(pk 8 29 0x3d91a455475b99d967762b471ec2be40ac1ccbfbee8f25759c417395cf5fc448d62828924a84ca13bc6ec512e41242aae048e7965247b847ef535db66b9b616be85ccac6371ea7844c8729b7b1fcba3c377c819b869941d73d4e9b23f1be8ba97689df48de671e9cb1b746b65a0ec561094d88a59a4376f0b8487a6536c5110303742e797fd704a06bdf8443a383bdea88cd0ad1289cd4e3d697d01bb04703691bba75c9bc6427d1237b926cf4644cc0dd8258d4adf9aef609d11ac96dcc64a70a653f98c8a2b32bde7b7717312ec5c767beb32ccf051126fe4de74b4bca425ba3fbaa3866fed1d1e424686774963f7a825bcce3d36d2e70ccac539c7)
(pk 8 35 0x1974eed2d5fcbfa953fa5a399bc471fbd5f62520f0a4aeb04818b88eb9cf0b7514b72536b3661df1bcff4839b82945cde7761f8bac4c136c0192e53b3112527a6309d22280cc8c6b73ee163c52b9fcad0d328013736c063d3388a0b4aa3b18ca788eca4640ada3be9f741c961334a797405c2b7e6da6c7a4fe2719bc6ef637e38ec39ad6df63beb746e610d1dce785d8730370dafe056f95701125fe4188b1e8418add8c6e87574ce3d252ec189136d3642d77df78db25a419840c76258efa2ee283bd1cbadf6eb19cec212f4a5320db33663b4b1ccee3d7298dedeaaead6fa42c36c52fa5c76120cdc3f17dbb639ed8a25ef18a8a94bf79d5c041287e265483241fe6cd8ed2cc59713c0c1bcd974767a27911d9097cdb088dccb90442fe1094b93cdc2e6f694171))
(pk 9 31 0xd9c74d5c73b57474dcdb1b7291574baaa281ae79abd48a913337c8ba6ae1d1dc77a95525ad60eb9f4e3bd2692f82f8e1bdfcc7059bc0d290529ea82c9e074882a0b74c86e33c6e641dc661d1308c222feec763abae43637054b89044b73eea8911c9b3747b91fa5d045f9060b27b1aef1709bfa26f090da5df5c9fb9b8f7ba24c38e2ebd46499a9c5835949163706b36b98f66f111beb81806220b1ff42b785af788e1a8d665658fdb33c496436321edbc5bacd75fc882fd5364fe12fa9b1fbb8dff255d19485d2293bce2f7afe283a3a1f9a2fd3ee382cbf88ba7b1f8a4bfb2a3aa96eca417ea4a6a957454e2e03a398fc16de1bb90941f1ff8234585fff4cb429385ea6517c9e8f0b0b58e4b11c1d379e22e8fd0414aa2ed3be04d8972fcd00cba1fc75bac736c2e97ff05f1a0a3da502bbc3f1bc8becca2fa0b5d2e0ad354c22efd0e7fe41973d15765ad9ad676df42c5)))))
(br 105
(br 123
(pk 9 26 0x3fc591b749b05b8dba6e8b3d9641fd654ecb5fe6c066d9b8c2da3af2ffc063763b796ea736df726c6fef7204f6c2c8d8a0315729b6fb451cb28465cd1c8cbe394d06f8d36fb0740dadd5414e7319501aa502d9a74de2fb7d4fa4dd6937973163d17e098da42dbe0a2e1ba8386db3d168e8730da357422ce856334feaa03549c8bed2ec234e4bddd63d696ccdb539f8da3cd9477ae238df9282f93d955c468e6314a7cb5cd15f27e36d529b53f588a063b4945c8ecb851f62e630aa96e8f4a8376d870dcbf6a196b999645d2e7851df6e74a75dee1a14b6c174a65d97bc162e1de9c3605ff05ae473e18dd8e1dc08eb54a057f6fb24a22269cb9d1bdb64ee1b0a2efd34a11722f81fc1ddf65a9ec82dfe726fd97e67e7f82dcee8474e76b9baa3b2c3568eedef539b6227ee14fb3b72c6c719777e91dc08e6a56449a5ba59c6370b886c4aa4db3795007aff73e6a9410b5ba2cd3fe6505a6b3dbde3717df6d70b88a9ddb639b612f5974f)
(br 139
(pk 9 32 0x1fe8e170752e6f4949a0866f90fef7b197489a47e61a4af9df2bf8d2ac8c646a9165abbcec592d9b0588311dfbad7058280aa86b7a9489149ebbc3fc7075651edd21b4765a6ee282fac247a6fe6c6f555beb845340e84bb43b934755056d96e4b473254b8b17a0e65893eedd1eb49b6c55758d0e766e32ff704aaaa8e7b4d90d8163a370baecca4dee886db6c74bb682e0a124d696ba6cfb841b473f31bb74db379decd6b070e5a0683a557115433234bd7f32b9e3d5bb7796b094bdf1a6f49362d39025096973c7eec4e61b8a55acaaeeb3776894db8e8bfa5a11dd126f08e9574ca2e4d9e9ba8388e4d3d8f4351f97b9b6eb63c5045c9d851d89ed26f17329ed8a3d39054da4b293158c271c1bb1e98f23b2e63b28c75ac84b9ef0c1288ef79f76ea3ceddb3c48d26ad63d72e7)
(br 77
(pk 6 34 0x390a4d09b77bb1b494a0fd294dc4c136181dff9acb4d827ba09ff8bb57010833c43f1110e6230ad1c36bb0361ff66f7890deba811d97c7a056da9d5222d5018ba169d)
(br 143
(pk 8 25 0x2e94b5486def26bad20c5f07b4af5759ecf58c37ca486dbfaeaa6ffd47853edb8be4d11d7eeda7b758be05cb47935aefa44aa3f3d72921fc9a2fcb44fddb205f0eca4db8a7d55b98f0d8a248a16bdf360522da86394b8ad1ccadad701ae6bfcd935f66d9bcdc31db51d2ec3824a5b76330507799447027293f374f4bdcdffbcdb3793494bb23a12229068f63bde374f3e97d18b71bb688d0ff19a79e27616b149ab9bdeaa2c233711429ef4f48313f758e7aeb8459b1209a68d1fab5d54795)
(pk 8 43 0x1ce1ea524a77d96e575aa42e6f32d03b1b9e4515b23398570da15966ef0f4021480d12ae69e6316a5c2b749a13c17440d8ec2e977d81b54c148308321b4dbe897bd6e22bfb14cb329143fc78da9b1747a8f3724b6ab58c3d22f05c2a0272565b7e39c88badda3c7a08c36f3ea791d12c50a3726bdedd0a8f1d0fec517a6dba26b70543aba037e7074136189cd12ad577bb6382b8c9ebbdba373297bbdeb75aa41937498a7a9717d189d045b39d68e8e9bd2e68e23b2c35156feca796515293b0a370b93520def2ce2adc59f42c24d255b61292bf4a23465224da68c139cde167754009e8fbe52403d94a5735fc06c36bbd4e814f550b8bc2d27f976923090ab75aa3c6ef78bf2d)))))
(br 95
(br 134
(pk 6 21 0x25f1794a71697ba3c2ae7a799f935d60fe3b2f63d20fe6e693b72eb98bda12f957e1b8ef497c0a12ed2fc5c1f9792d77b94928b8f41fbb37327598c5cce2fbd8671c0a32762fc1)
(br 146
(pk 8 26 0xd7052c8fc14767a3b0973ddafb1f9bc5c370dcffe9cf4cc7a67eb804df9bc2fa477ca0cfad7388f5ea6f7b028360b82e334c7b1c45d7678d6fb73c7a6dbdec604b64b79704fd47b1dda71076156b6339c6ef784c4a6da5f486189ff0367b2f2940b733b1eb4a3e08140ac606ce77bc6e1fde1bb4f65edfa3d058e177d223ec4794e21f87aec44bdf4c62e05d86c7a8945f0a4cefaff3f78671b28219c8bebd8ff593f2fc5f0b98efb9bb5e19da8a3d8f51c17910ff48be47718f4fbb7ce4a0206f19a0912bb2e62e30f4341fb0f0d990bd647a373eedc0bfe716129d1d0b5da3cc7f5058e7b0ddbe762e97cb)
(pk 9 33 0x72c7786eb649b359d7339f748ffcbc503ce6f945f255d481d5d6392d96cf3fc4cb76f38b7727a5903496c2c363d66871975b800e2b2bbbf00e1325f2b49365e6f3890aae46ff9f96e3ccc5cb19e27fe2e1e9bf33d75ff1e7ae1326b1df47e4b7b18ac56e2df4754e3887fb98eef653b7815b4b5c2589e131cbc8d1fc387e2f691eb5dbe73b1f682e3f389ecc9a47e7dd852edd6f9ce67196bb1c7af0e3c173499fb31ce212390de2efb93bdfbb74e73399af010b9f142b0f74940d9befda387bcf9b0ce2fc09726fc539f7f36a23f0a5da7f9cb7cc83e577d41d399175a3a3a73bd85f641c2e971ec8303564e2dfad71e2ff4847993f7fb1d6447033092eb365e7bc2fcfcdb11c9a376938cde1fe2bedd6f64dfd0cf3617d72206e25af8e7b7aa6c67b5c5c5d6cc3705604b1dbed70ba3abfc6494672c7eed03f2218e31bc78779f471ebeb4c108f1938f95842e513f0bfec4b9b04eb9aece63d29726c7ffe8244128a08890b8ffadea47badaef6fa679942806655722b747e872fd4a8561867ed77d3358a24967d1f97cdc09e565a1c44bca5c04e54d048b91528e6f0cde543bed97aee787fc244ba426f286f0e55725a7f1917cdecb6bf5bb)))
(br 90
(br 123
(pk 8 31 0x2b7f953dd63720795cfd26564934dea9551adf6170de5c378e89e67312e4a9b163782aa81bc2637103f169672dde8ebb625b2c28f556d4670cdae395d1936c9a0b9f828f55552f61bd90ebd2738caa8b1bbb6713dacc10fdd6673da6d6416d14d8fdf66fef0d2e56719cc3f9bdddda2463b189595749a1754ad4e2f57bddaf968eaa3d69d705b2d2538925b2df1948cc6735aaa3b0db75ae75cd8f5c8eee50b5ea3d0ba3aa9335f633ce8284dd669059fbedeaa902c7586c6e174f575363b8dd3672ed1227eba0bb)
(pk 9 34 0x32d36d1d071eb9cdcf7bddb642e7d028f1798153ce5870daa4129bc1d328042c2ecb57496394c6c24b4f370b0bea47aaeee8c39bb2394d7612c29e6894a2c77bc20cde173a37c7b493aee715ac81394469dc268139161c9fbb5b9b9e1b953624e23b279e8370dfe8fd1edb1ad3639f1a66839bc8d3bd268f3c12929347ecb1702f2ce45e17fce51cbb30899c418ecc2e7736f1407eee2cdc738bb15f63d7b04b729b4785c1d6eb94f6ed37d9df551ce674756ea947a9da3ad6df62da8ec0a6ebe852c65252512b9e8aab2dbe3d0f505d1075da6f3db7c7b653ce2c75aa3c2d8ab5b48dcef04d24f29c37a8339dec70efa731ed347dd1dc271d0bdf986f84cb25ef82e3cf134b891e178217d7416e414c80a1f42a78ddd9347ac73dbdeed0ba75968f38d95adbe813baa9064a3bb9b4abab5d7))
(br 134
(pk 5 11 0x1545d32673d9bb4aa8592c329e3f8db2f0ce312e3d6b09)
(br 158
(pk 6 27 0x1a2052511343eebed364d658273aec7adf3d62526dec6e6d97f64e23b2ff1bb46489aa1ba92a6d51d20d8dddf44e38cb485837331ec5)
(pk 9 33 0xee1f8ef4e3d9ce24dc7a53911ddb6474287e8ef3c1fc145c7b3b998ecbe3b2f05e38376e85ce76fcdd7dd1dd9cf3d547111844b7dbf0a9282451e7cd9a3a6815ec3f0b33f9424cb619a384a1672c952edd6fbde1fe33479b048267e1fdd7fe25848778c38f1cb79b87bcf02f7ee52345e3f2783bc1d1e9137e46bd8e77113c5c0b93f7e0b87ef51f95076336fcdb036674b9f77fadd848a4a767e39cb478585a706f2369dc85f1ec87a539126800893e50e17a73763eb87244dfcd93601758d6dd2685becf61db905670b9b6d1f1404c5ec53fb3543f05c3f3775d382990ebff25a3a83a809b85dbf075fcc20d367e69d479c42477e7aef6b8f5f238bac0cc4763b7cee97591e9f9b7e9d23536d72ead6abda1f85c44ff1a3fe2c8d053388953d5d4388e4699c153aec0cce2aa134e0e7ae5d63df5bfa455053b12f53d9647e73b14dd76326e198e133df224b985d3c23cf174c364778c663a1b97da384f0577a40ff7e9e4d1672a4a0094903552817a9c4f6468f4442e26d1d553b1217b98bed2d1f5dbebf))))))))
(br 109
(br 126
(br 155
(br 151
(pk 7 24 0x2cd3e1c9329e64d2070e50f4f3243f994f3bf8b86f1775935efff05eef17f178129c2944a79a7f72a94025fd6b8a7f84aa6d23d27f8220dff4496c381f647fc3ce9a3567bc6f0799b928354fce7)
(br 145
(pk 8 26 0x2aa0e4d7290225e8bad9630de8a053c1de2e0b9cebdcc36f100dd51cf09576382533d5af91f909bd04c32d379df62e70ec8bc6134565ce2e6f3bb496d54e8fc3caa1e28d0e7a33f92d05ca2f56fcdec214be8bdce1a8fdd69d27a7fff1858cf94838dec60fe1e96e59fe2d759ca29319eb8b9ea2384a9d31cfe1eb9767ed042868ffdae980f75ab552d5c07aeaf6abaef3a3af52f71fa0e5ae9935ef670145c9e4d530fcbd55fbb9cc686ac8743981d78b0dad69fc17457f1e6fb7eed0d03673406ad7ce2f7592d52810b49a9fdce69d41550f24872e8c758c35556a1af799cb3856b3d32d073cd7285ac70d49a46a3a7afd10fbc0f67397ed6bc5)
(br 159
(pk 8 27 0x157970703a394fc0ef585cb417a71785e13e10fe4364adfb4f19d96eb64903b5701957b32ca1d71119a0e4e27a0e7e1e64badf6d78563160e01b4f69339e67e73ad6166f4dbedaf1293f93faf7629e2162d2b5364fe1efb9d357677ef754087319d02cab259066758796473fee671f91cb3f4dd6f03fe5a6dae4b57a15939f5ba1492c1f3f9ba0a6ae94d16ea7ff92caad36eb078530705f55c648b81908f5d13942f96397475cd767bf9cf03e9c18a8be99d4a2cc965aa4deeb41c472cd5b57212fff14ea90b5853e09a2689ce2e99966eb2f4413cfeca32eb950d3f372bec43333ac96b1cd50613c73bbdaaef53c4f45ee856fa78964f577a25635339d3a0f378585a49)
(pk 9 23 0x269965a769f32d4fe83abc9685c9b6a01f59da5996a78860fd02e9b13cb52c7a76979f6747ddd6ceff154ddff41ca19a0b4aa82576e8be4ed7f8e62f2378a24fd1cd427dd39f9a2a1a872ea744f820ef20e39be4969fcce9b969f4d7759da9e1d30ff9af5a7df95782e96a72ae3feaa0e328ba7f1ea6ccf7fab0bf8babdfbbed961683f5ce076983ced1547a075569873ed475506fdcdf7f4e99affd156945bf410e69fdfbabca972b3938d5c5d381ef114fa384841e9383aa7b227fd19e1ce4053f82c9ffb8015a80ea93fb7beceb9d0ba9fe99d66fa72bc9c178275b3886ccb40b4f259781725a1df6fba276c6cfde5ac520f6442ed2f286623e13ee41d659468853a1bfe41f499cd11fb9ea09370aa0c4fb296cfe5485c1de3d3ee4b7eee51381b7bdf6af0c45ea5415ad5ab3f))))
(br 161
(br 101
(pk 3 2 0xc93faf2717)
(br 139
(pk 9 31 0xb874a77593d022e4d65be43ac28e21fcd03df997797ab4a8c34b610fe03d09103e94f50a3343f30f4947b3f19ba381e2e4d2a48be4a9f9c0fa530d5e8156a1324c903b7817661bc3da3f694f0e078cd03ea577b66dfb9ef7a4a4d27889874e17fca1d5a1fc53bdefcd02b39fa281234ab6607850e81792e10af69259fd4ba4ce0769be89a4f658cb6f3e623aea5157aabd5b368e2e1f3edb6c17176994a1aa741dfa0785214399efe2346682f037f1936c0f05cfc6de3e11bd2ca50afa872943a07952a54a70c14c303c5afa4b0fe8726a37d65392f443f9d17fa5a72d09f2d13c32967dc843c9b8d933c564b61cc37ce616684fa50fd2dea07851f988376df4574721ebc4f5781e961fdf50e0b7f6cca50792df5ef4b573294a986d6a7da0627a5d4cdb12e5a0565bb66de492d877d0d4174d03c0f1745df554afb581e312fe96a9def5563d13395b52a6442235cd82d2f27)
(pk 8 30 0x4fbfa3d6b6299cfc3f9f9a4a7344f2a258ad539cce2a8b990e675e5b45cfb5319b7855c5f399a9d0aa78781e076ef5fd1d0ca7b9eaf68c6c4bf911e4b07e961e9d321cd8ad1c203fb57f7bd51f48173244edfa871b60c62e1ec61eeb4a3be43f986874f3ee960bc94bfd332d2d146d3a01db54eaa992ab88e13c3a9d3f1f29ede00ccd303fadf6f52a738731138d38061f81d6e8ba0bad5e61aab4444ca1df551deac50e6a6f1097552e0e9cd0e60f3c7665a89ed17cb0a7f53aaa9807ef4b97f4b05c3cca1df41ccacb40b42f9207fbccaa6af7d2710265d69068e8a89eaa7b0e74ef56376df50ec5689796a033c45ed5d8da3a054d3abbcc5d14750ee796bf261ab420db34ba5aa739d083f2af914e1e8403d9a9afe8f611385)))
(br 151
(pk 6 31 0x740746661adf9f30a4016927981b4949a7dccd1f32218a7f3d945bda439da69428060bd627a96089fa2258fc076a27e10fea878bccea6ab)
(br 101
(br 141
(pk 2 1 0x6517)
(br 96
(pk 4 12 0x9693dd67dd4ea512439be8bad20a97)
(br 135
(pk 8 30 0x14e3342362fa35eeb62b0d48ab8c2d5c65e1178d87353d905d4a1d2bd0536650abe883ac5bf95ee7b9a1fcd11f9c835797cc2225d0a58dd494a70c6b40a6ecab42f8febf873d1c32528e5ef86c2fa96adfc1cccdc27343fcb4eb0be24bc3ee739f999fd5366f5adba17f1be80cf49ca14b34a812c939903b24cd53bb4edbf97f969a4ba24a58838947b097b9a386d02ad53b9cd075de7074c33b20bdfc5a3b31123dacaf70c37daa831710cd050768ea86a5bea6f6b8b25aafe82c6b22f37f68968e652ce8fd34cfea6c52ca66e56333481c39afea7610a76bee63696297c123471877b477ee06cbdcca6f6e9f77ded8ba9e12d8d855597)
(pk 8 33 0x3e93b4737aa852ab6cd78d9ab87abec85a4b7866ae2a4bcf64ed111c799f92c6f55fa6aed7c6af35c5ab5c93ee41d55952e2f868e1449e83984aa8f56a4b6311c5f73bac9a01ee7234aba255258be0f549aba7abc9b8df44ad637b28cbed6d95e2d01df8c9cc4bb534473170482f97a441c3f275785ce7b29d0e69717c7a2e9f75a99da698dd0a17826ae1ce6ceb0b586d5e12da24dc64f1756b4d9944eb5531739e3f9d7055255633d04e9a703c4b07bf35fc4fb96ba38bc17fa654bdfc63f52583e3c2783d7f36c9a67758beb57d138a2043c2bc5dae240a4e671ebc34ba9d962b49f717df4883984f0a250536975fc53d92688ad45dd64b39a2fa3c1f2d))))
(br 175
(pk 0 0 0x0)
(br 173
(pk 9 32 0xe7ff0b51ef5629cef1b6c50360b82d90bac516846ecb19853869b1757f7eeb50b58beb5662e8e32eac89fe067efda00d87fab8dbf75fcd9da9db8a73abdf9a24d79fcf5ed8ab4da0e4d1f8babf80da3ffb3812b3564f139c35fd6a2e9e2c5822f9fe19b1b258b9ff967ff29f3d49db5e2f3c45faa40e90917a6d96fdd8af563269cef7ca1def39c50d5de13e917d652d3ee0a1bef7c92d8a2e9cef0ab8830d47e4d041a88bcaf1126e934e584e7385bf84ecffe06c4941308e52faef0fead5acfbaa5fe5139de87bf82f8965ab5536a7351b0be5e999e207f7fff968cdb265308831434bf9f72482d0b54278299ab597b985cefdc5d96eb234ce65cd814bdf606ced2f3e9411245f1cc0bfaa099ccd61b05fdec661c505c8b475acca5983a6d7781d05f0d51cd969da5e0bbee76e9251c258be102874cbaa618d8f6455ef94d8c328ebbce6978142e39956c94a96b2dcf4da1c399f759557c8e697afeaf9989e0ee30bdeba7fc270b93c157f24d5e88398314158473337452d5de8f4d85a1d68e226d8bdb35fcd1ab567dc49474f1548bed22ea10aa630fd7bbfce7170d43a228224153a5570fead2595)
(pk 9 34 0x12ce72482f6b123375ccaa727bde238077144aa0dbf3f04aab9548ab5029d3eedd2d6aac523404ee8ba9c3988b6c5d139bae711a31ff04c13380bdc921198905ee4917410c77402b55a543643bce42b588f4e7cb5c0da0f3c0e8b4d79d5fd5214c531499d57bca828195439b1dea2e9ab953fc5a06c20da86bde832d0497cfdc254e1061cc497ce3f7bc9fda057ee3f2163b758a5e62cd8142a09153290850ffca030b2cd62bfc49b632c2b9cca32ff7629eccdaabf8b9feaa469ce2199b6ed956ca757f13d485539c495168157f394bcca0b51d179b78c731db5930a38962e8e2f84e15132d32c2af54067dc3991a274b46312e76ba756b32bfd7fed014a86bc91753a6db941352629f82eff739ff2d3ffb45f238fdc4c11f6545e7ab8e0bffd9c0931ff8ad57290afe656ea74ce4f6b8739fc030b9fe4ec79b6f0144a5a2aed17f581ccf10a0b8cd3c56b0af928bacff4f7681b17ad52e812a673eec296c789bff32ca76a1ad1c2f739a4939aae8d205bfff18964927f378533bde97d2113d81b7bdf61723536822095c57abb627124c567710f)))))))
(br 192
(pk 8 28 0x24d24cc7f8a82fb6babaeda3ac815ec3f03d0b1d04f65ff5d5f8c3fb534a9b44c81e7a2797f0ad7df1077287f762a0adf9b550fb9be7f7bcf679aa90b5a54cfcf36581d65f587f05da9eaeaa8b16a214f534d9ede1b1df6cb172e696fb88d23f16d709ff07e9e714b5fed73ec4a0e0b5b673a9935540a7a052ab995fe969b3daba4e01e7e8762a6ce71553633b328f45f21b50305824bed775a5d5eff0c85a78477ffd368b7c8afc235655fd)
(br 123
(br 155
(pk 8 24 0xfd0a985c3f3257a752d2f9ce676af6a1fc375fc42729534c6799161fdd621d1066fe2e0ba9c1c16cefb17f839b92dd27e9e212990a7a751d39d2d292d1649b41e5fc5e08966910d30b53d3b4e214e8194c5f0b5f6d283aa8f5361739c9a4e1bf0babd52842d17fc5a6906d5ccea713a7847169ff43777454ccb8dafe8137b1839d489ffb99c75b0d1669657d9e662d798c5c7a7e07f3c28af6fc28dc436aedd7006c83dcd3cde248cff78e9063385308dc7dd3893a24d7586fae337312e61d4ef29a2376baa505f6847da0dcc973f815732ae890a0d79ce65a087f1ea6dd64237a635d3d73259382353f449cc2fa779e4e94d3fb4214f63a983c1d3f73f13ebcde67c512091b9db5f5d)
(br 161
(br 140
(pk 7 22 0x34439b685d36cf07828fc16b25554c6e0bcd9120b0d19ee57cc370bff95d6fc37ff557bc627280e6fea41695d221cef82234ce7088b847b5520e60a43fe11c72a44e64b574a49c4495fda3bb4ca1739d67199c0e81e59a3a043fb083fd4aea2210112ee614e5969f92ef99ffef1be981eca007a7046e638b82dad112b0d036974143bd42ecf1977f674f)
(pk 9 32 0x14d2d494f332b199cfd36359356a825cc7b0d6612b53ed4fd65374d921fff9bc9a651b96b250f9a7c1137196aff328df4718a00e0ffcaeb7bdfe7eb2d1d527cd3c9a372a42b73aaa146c1fda885046b3d9f365a9a7ad6eb34ffcb94a421e4107cb0d16acae607ff9fa08e5c35b96cf732e99537f3cccb7b4f7d823b958dba358b43fa69fccabf997fefbd24ba75fef9df2a6cf324dea606cf3417fbedbf75a8886675a0be641af42e7b570a0506f7f68e9681a42eb2920f05970305d07f9d39e1d42074924d46c7fa12799d2d3f13f570fd521e29a1591772c7fe7b9b8cb7c8aba578279bc1d30c6b289355f7f3f134dd6ba5527b575d6079139ab21fcda960dfb64d61204965115269bcfc3f90bc37db2c61533f648ba0f475fbb19032d334a486fbf953b47e97f53fd8a79a895aba5a970e63206c49d13e60feda9e15e7ed215dfb2c3fbd4f9dfe4a1ff5825a78514f3f5d58d2539efef0c3dd55f704a6441fdabadf6906738aa040d655d170ed2e857450555925245d5273ebcedeae6d078928775acaba0b9171))
(pk 9 38 0x3bcea73785f193feab892675ada39b64ed982f85d6dd18d3f85612898775645f0fd845fc92f77bc2e13cb4238e63f51bdb641672360bd62436f1ff87e59176502f64dd2e0504914da09f76e99ca2eb1bb4342ea74be92c8e7227a25a41697ee249cc7d5c492599413a27ddbaf576c7aff33826ba46b88144936f142d70296814dbd14b9c53c5d39cfb8f5363340a9ec582dd0c7a58a9ecf7f2c8153ce2828958e7e6a55753a1fcc8794cdd0bd353b9429759f336a087fbafbd1c2bc376a1c0f811b92c44224e6c738a6ce73ec16c9a22a4fcc6b3f61b40bb6f0ccf37e2e8725bb58e229e07317079b87ed14b4e7786ed638de08be4e56b2d05e1b1dda9b39dd6c9579346ed3ae29b955efbf568e323f3d18ee2fb8277136b38df9caa9272347aaf3cd2e6764a6cd1c8bac2b1cf6d738ce9054f8c6f38e2aaef83d17d524e3f638c85ca2f503048c5318b8fdcf2887aca5dd614c613a413050263ae8db3d43abc554d55086f32875cd36d17a8f54a031563b5)))
(pk 8 28 0x2bc0d85afad9b4736c85bbf704fb3d20f2d39cb3be1fc5e43f6d1db33eed624abc67dbd9be4e17c7e7dd1d68ef79eda698d713961d9460d50abd73289fec962f1fb94d7cb0a06f56775e43d60e62aec957b77c8956376ac6fbeb58bcca3d6353693efb4863c788dd545e659702e3db2cb055781a0eaef3c51d68eaa228fc503f7d93b5da491ab985638f554969762b743bfb12eb328399bbb43c73c0a44fbbc37bc9a650bb1c6e4e762c46c41df37631157995a38bead2e788583cc82e12d7712095))))
(br 161
(pk 9 31 0x5d0af690215bbc86c17489fa25513193900ac5f7ca69d7690da5a8705c20929eeefeeb2763ab2532885af7a5c1d7ad313cab7cfc831d29b29e69b7d89e2924b4ed3eb64896975abd82acf1f94e5cb553b7370cb90ad3f4f0d4f333d367237b22ded4372adf3470aa4de96baccac95925e589629cec75d96bae985be14b8553dad2dfb52ef524b79b0976b2d1bc54dfd38e85604e5b2aeb2c5ccb149a60a9b83acf414eb88a69b0fe0bed961fbbb55baba1a84d64e355146ea5afe0ab287157c8b28ee1035a3a5a810b8bad1438aa5dbf292f937077fc05ca72ea93bbbed40aa5ed4f9ddef929d285ccf4f019a5f44126fec30e614bffaba61b729b9cd1375913f7cb572aa8442ed597592c1d0300bfe8eaa70a5d658e3224b45778a8553c9696a36717691)
(br 143
(pk 9 30 0x440dbd4a2f79bce6746c4953a25639166cb753d376c2ff36670ebf358a373154d1a3af35a5cf08fe6aea73903bd5ca23996d26e22e285a33e393d7fc22ae52448462fb158eb2bfe110d5693cdb292978704a1dca7fe28be72e976cd2f98ce3504f58b3bf629f111dbe4dd31b9104a784d8e6ff53628ab86a455693d1b7e5265cdb1329d1b1a5a3d32f994a7ff124b9c748ab52920613cd77bc8d6384f44d7c912177fc060dfff14ffa65bf6c4748a9da397d64a5df423e60ef2972c13a40d26f9e9706af62e88987edf21ed65fe6da9d5a06eb85a23bde38d37586e45188f14a573dbf65b143a526ba075a2377aaef38b7c357d9a49b3733cbe6d9ebae654bb1c09cb7b05f436a168ca473d29a58344f68a6730d962b6325cce0deb8848847e50f68c86dbf21d1cd0d23d2394cf4fe78fb8ee28934faad5be14d769049bfb28eb5def5b9102f598a8a21ed9b64759ce2b51ba5aed63a98bede2baa614d3a5ccf62b1c0664370513d8a8d8737bda3a5a8ebb4bbcf8ea66717c48138485b301a25ed867d7ae8cbb)
(br 155
(pk 8 30 0x463144819c4d18941c650eaab57d97f1ddb02509ed3b62d2ff028e94904e741398b48466edda6fb72bde73a36d164a5a1719df6c58e891ac133a54a586ec5ba8e7168c74f7db2c6b8394d956a19c4a751d39d2d06ca7da37608dd6a810fc252a52c8116a5ad1ed8a76afb694b4a69e37320bea76a135708bbc270b4502d2149d15386d4ebbd8af78939cb9a9d77b494e43703a26e8dd6aa707204ba68bdedd5de8e8f5a56b4a53ecc53c704e2bb68ea9db3692f89da615712cb1ec391d4e8481812d542612b58a8cc3f75d)
(br 163
(pk 5 18 0x1f76aad2176addbda54aaeef8bed14b80c45fe7109)
(br 101
(pk 7 25 0x278ba94fb8ba3d6899c27d3594e93d6ac20ea969bec2e84cec52deb5a20bdfc319d36f75a75a20e99df6642924f529edcf62d32e84f19a7a4b23304422d75e74f453dd970a31dbb896a97339f98be4b2102e362a6d1aba4947ef5d68d9632ccd82f96fb6968e4281414b9b63f5a9b817cdda51b712c8502b6c2e674b91)
(br 95
(br 160
(pk 7 30 0xde147a7eecb1f78e4a738253951a7ef0736cf78dc35f6d570539c12a0eb33f85f06c4733ca2df85a254d8a68c7413843da7fa8436b61698209713eeeb31cdf800a0b7fabf7215d445f637e58932deda2d732cf4a238d33713d94c36a97)
(pk 9 34 0x417cbad8af1cf6d7529146734b58a066d11249e0a8e8ab98a3994edc4824fc063e71b5ec89cc5fdbafb12f564bac2d1adca2237dacdd5fe6c45d141d6e17c3535ceb2f815cdbed0735c28fc449e20a28fc45b6b74741283bd9c76a293f14fbbde65c213c1536ce65629f7970f975d3dd2088aa6eb0b43536ce71108f80eb8929252dfca7ef3ee3ee1bc1970ab28f0cce6786acb37b95da5257f12f55746b3ee6511c9616bde6de32cc39ae9e17c0dc4c60a22f55ba5c49629c47e38d93d17f64882437ba056b75fed612cbe1cd779b85a19d8c47c364d3904a7675bcb8ab9853c339b085177a2e88913ec86f8a273d1c6d8615fc4b38d6eb65d3117db4438b39ba5cfb9bd8f494ed40278c5f27b0e935d459206d128527b225c762a3aeb4112483b704faa994e5def1e994fb9bd642b6a8404bd88a67768bae1b4dcf629952ed27de6cc71d75845658d08fc0c4dfc2b12066bf85fc51165b450eb715631740ac128e31d08d380da39094f2ed24b99c8a4b116abbb5ae7a3f376397f694fff))
(pk 0 0 0x0)))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2.result
