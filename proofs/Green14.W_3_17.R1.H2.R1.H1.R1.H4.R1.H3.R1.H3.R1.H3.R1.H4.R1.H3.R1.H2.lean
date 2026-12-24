import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2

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

private def cellTable : Nat := 0x4001be001c7000353d2f440010cf3bcc7a9e58005ac001ee0007e789e18002e1e077cf1bbc791dd80024400348edbb5000738002e9d875cecbad000a680067c00240e9ba4751d13aae81dc73e001c300105800811cc72e00044729c9800149c871ce6b8d0002e800799c470ce2b85000ad382e04002e4dfb7d000ec800179bc6ee0006c6e9b9800529b86de00095000d536ada1b66ccdeb650002d800109b06be001e86b9ad800431ac6ae000ee6a9a980068c00338d3b4c6a1a58002fc0012cd1b44691a1362d01ce67e000f50009e33ace4002920008866999336cc4002f6000b26599532eca40010a001cb000198000b4000160022c6398d8000818c62cc7b15001138000598861cc4b0c641858007f98460e0005660981800144003f8bfafd0001c2fabe1805ecc8af464979800599785de00187000542eaba1765ccc9ae500076800381705be000cd000328007696c5ae001a05a9692dab416e59e00197000922cab24000c20004d000072c2b0400034afabd000172baae16256e0004e569598004c95855e0019a559558003a95454cb1aa4599512e2a819e53e00113000d329aa64002f8a5a95000858002894851e0019851945292a24000fa0007050941800209404fe000b04f93d8005113c4ee001310003d2729c4002fc9ba6c4e9352869a4003660008e4c9318004640041a0021d0010425a9640008095a544b9298007892849e00203000f524a9212648e001b84892125e9013047e000ad000c423a8e11e46e000a50007e2328c40032a000804591580024c0011489a244511122e8811a43c99a1d000658003e90c42e0008d0009d212844001b483a0c429058005c4002b081a050001d8000c1003fe001ec3f8fd8000ac0004a0000c3e8f91f67c40041c7b9ed001008000f0f43cc7a9e50001f1e2780fc3be001f10003a1da760ee3ae0006f000f2800128e839c749cc3a8e58003e0e438c809c4410e18002bc0014c6f9bd0006a1ba6e40038a00142368d9800270d835e00191000b61aa6a0d634c6d9a4380d121a6814e33e00109000508007840023465994330c919a6440031e0015c318c518e624002ca0018c308c1800604001845f97c300bd1865e4001e2001dd000fc80007c000505b96c2e0b51725a4000b05996500033162584003505795c2e8ad800320ac2ae000d1000558006f4003585394c2a0a5152520aa28c5d945000ba80031c0036a001d5000e613a4e09e26c4f934280998006bc003244b92d000c580034c003ea00027001128004b89023e000110000211a4608e22e0022a228898008a4000384390c22085800064000244190500003800008801fc408fc2107d1223e0921ee001c81e87980077c000c43b8ec1e0751263a0941cc4a8e4260718002dc002ec378dd000a98005e06c1ae000ce1a8690da3407019c508cd000d8800124003e4318c5000230c2304003ac2f8bc1905d8005005c16e000bd000df8007bc000d02b8ad000fb0aa2a4000e4298a4160510b22805a13e001850005a09a2604e12e000c1000b78006ec0039c2388c12045092224001c600168108410862004a0fe00183000e980086c0042c1d875001090721c4004201b86d0001106a1a4003f4198640f0318001e0300bc1e85d0004d8005882c0ac168550004f8006d82809e0015e098258003102408c148450004c8001d82007e001c10002a8000d4004460021e068198008501805c0d82d0010302a0a4003a200036048110260801c03c0e81c0780d8005800c02e000d700079012044002a80380c028050420203e00c3280433801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10400300000000000000000000000000000000, 0x8088068880c00000000000000000000000000000000) :=
(br 151
(br 165
(br 161
(br 115
(br 152
(pk 7 22 0xa7ba9a71c4445bec74d5d52d567536822a63605e19d7b44f039fd65d4ce694aad3b2f77c948b875dbf2e7b1d85dfbcbaed6f7e4d3379592937d49d552ed26a963137e7c2dea328689efc8ec3f37cf6ab15975da8e2eddc4be7)
(br 124
(pk 7 24 0xea07bd4a8f67142b73799c8e2237b7f863110d9328814ce2224e62b63d8ac1f430b5bd5bba84ee737aa462f6d39d108f091b273e7554945a67b19aacec511916cde8d0fd52f0a5ee155aef5ee755b4ca23690f54fcd2692f3b5f433255622fca74eadf00e99e79f6b72c9cf947485b0ce903df176b5b912f3b77)
(br 166
(pk 9 27 0x67a4d8dd725962e309c88c6110fb497496edd983fa0ffa49e1632292515485dda9aab33b3587f786d42e21ba6d4f768518c14f93715a2dc62b6d70930c50e4bc68a68c5a10d6a6c1ee394abae4b69232c52a444618d03ad4cc6e6b5bb7a6a36f52ac97318580fcd375cf16f69bb3a07efa2db38e7f5c8c140c9ce908c43edd15aac89da5bea07d2c23cd231125944853a5ba6c98479d277272e89e0d95808cc39e9aa61930231ea949294d6dc9a9a947beab0c9ee80d92035bab5dbd2711aa5614d475830b83e2b02369d46d4d37a754c632a7f4bb8d14d1c924d50ea79e7aa456ab26d1aa207ce36f0ba6aac890637cd49d47b703e02846f38ef52a312f40a88a34c7bb7205fa81eb741914d417514933b7556754bdba92efad50d46b8c2eb67502017528ad556dded25c868e0dea69d5aef85cce512affc87fa4ea3543c3)
(br 94
(pk 6 23 0x2f475eb6c436a69a61cba7da755242d379ae2b6e8c61a0a719107318b4dcc73263996e95f524eb)
(br 117
(pk 8 23 0x95dd3a9baeab445a57dc74b9d46cdd5dd2e1a88e25fbabbcfa1ba916c367b0356ebd54afa86c18f65af5e20d4ca40eedf75d66a1dd633a18f3415dbbab519afa115ad89c2434150db9cac51d309ca903ef5a63def5e948665a2788e760f750ddae47209caceb3521bba04dd25e4e91e33846e5da93089986f7a1186b4c273686d16d1edc96e72e89ed30d136b57d26af61da6a473d4bd4d74cea47c9c23c30eeb1755f4d71535b8547bc056141a741a96e6d9f4c7239970dab195289c34b86dba22ec9b4c6eeffaf53035111a603520a2b0359ccd2537d31164f486d4b913396847d784e26fa867277ea6a1)
(pk 9 24 0x42211103e68640b863b7b25d1c81e363b862ead392112136869a17b70c96278da9c8ec37565b9589cca8c7741b01470b663524a46d2e8633a7b750a7d436229dc7254372447ef97a0fd7bd5069d2e9f6927b6f13ea345c52aa7bd64606a4229a465bd314d3a4dd3bb9352d16fe91a12a5a7561895934d3eb7a735a98cdbc4ddf4473692a19b7c93b4df64c23835a66fce92ee103feb0de76d353cc4ba638ec63977b00a9eb72397496bd4ef7c0dee2563dd48bab7bb81afa94fb26fd423f7bdadc1aa49aa53e90aa549392d3a3b23d5e909506aeeb09741f2da9e758c6c7b73a98b4c068f79d6971b535481b6f63a6a7da9eb76997f7ef1b5ec6f1895aac31f5420ca992c87584db4eb53d6e5f785c841f5dcfb2d9c2ab54f0c289c07f7bd5a445eb07c5619b9dc728358964c1c8ec62ef9bbd618958131d274e9df5ef055b04f776edae51))))))
(br 99
(br 120
(pk 8 26 0x13ebfdf45fe6aad30b4dc63694c4a18b7497541cb8d56825d93476b471cdef90b009fd3f245f755b623f33be923ba770c0562a953ced987f877184d3a65daad6e8d46a369254c61e9dbaf3b92a4eaddd55f998f34ae30773307c76dd2fdaf69c90eebb1c435e0748cb3ef699b58ccb0b66cfb48cafcc39b6b94d9d4c675d20d7232f4041f2ef2dc300f7d57ce0c4cc33532d0bc8232a90d9c2e7cd8e70f99a5cada91683735a69487c9b4b6c381d8161d3f6139fccbf2d3ad6bc90711c05423cc3f711d2c374ee61015922394dba5b4a0ee4f8402fbfe493ce4971a7e493680545fed710e56ef97db0ae7c5fd694c4dbed8adbaef94942cbb46a7e3f347dd4f361f6e6812896d3ed366ddf2be8b85)
(br 90
(br 191
(pk 7 31 0x3ad7f01537c015b5ef49fbae759ed1f26bae25130e971bebd66b17f458ad7792f3097a9ec1ebba3e9d158352982a1c074d9778d1eea485827e3318f7969770730ea953df9a5c6b5c6e4fc8b11072495ae8d4db107a6121e98e75346b5486963afd447faeb6ce33a300eeb46a16462b69aee4a61d2ed23731a08eb492d2573827e65d0aeee75eb91c960167fb93ad318d580f9b)
(br 59
(pk 7 22 0x77c1c2a9ea4df9e3263f9f9e875f9630b7992d97620a227592dc3293f307ad753c0ee1d5613f9243f08bf70e843154a6cb18d0e34da683bfd68946f89895ec61efd4e5fbbf24efd4853ea079cff71b4afafba9e424d8fef36d873c2ec49b7190de69a26db6d35f51ac612ff8c9a3)
(pk 9 33 0x3eecd92e7502fbadd52ab14d0b740e6610edeaa894f4d5b17f371db3f8eb34ce9487ca13afdc85c91db0700cbb2cea2e31a0988516fcc5b4307f2deab369749dfc47e3588b643691594c53efb74420405921f2ea9c0b34b43f9fe941cb8d4e825382d3ce72f9f300a8879cba9b1ab06bea59350c757ee2d89beace3f27f069aaeea7a52eb90937be57d01c891632603d3bc2e888edb25aac9864b360389bdc980fa40e6e5f9e432f59dc646f358bac1f2c39d64aa486a6b6eaee3de0f419087e4d8013b75ba91ca3429a6c62f9e3248ec27a431adaadba9d2369829365f22b752534d63b5dda5f74154a3199c8ee413178024a69adff82fe7338a3f74bd56758dd612eb7413d233b191a14253fa38840649d475d362978fe475dc7c9ad974134fc1ca9cce176bcbfbe8be8546216e8096cc38381ac4c957e73c8e1dc08e2b0afa6707cb683258ff54ea530399d079bf87)))
(br 100
(pk 9 26 0x14c4fa6d72330ecbe83c92333bee3626c7e0a76c0dc2d1abb8dadd05f7eab198928edd0a466e8c4b7fe1dcd3fc5c5be7035c2f4223a6df72359cb11fea89b5ca595606bb49a6c4ed1a1f93f719351a0e19a19180e2ee70b161c1c85a4770bd0b0fd5655854d977be91f0ee6a4587e46ab5f4ae261e9c0729afc0713f0c929ab771a5c8697918cc36a95f4b1079f01fee5fbfc8ee74b7090b0d9be5f7054d01f926246e329c4dafc35d8733aa41b26d340d7dd29bee0246768d37029d83c1f0147d2e7db9f46ff81f311b9f6f48390b8814bca6bf2dcc2a4d6b8fbdbaab22dd1926ea9d080a1b9846d2ec3f3a8da1cb5e7fa4a7e7fb2dd52d34ff4307debb6716c8fc62ff48297f4691dc6430b93f25df4cb23afa8fb8cb19266c61897f24df5b86d52833d8c6a6979366773935bbbef9b)
(pk 8 29 0x3e5dcbad9b22cd30b27e377187e38ba227fce9cbb75cdb2fd2cb629f8ccc9f139230e3fa16e1b846583f24be43f1f793f25a9e6d8c9b8c7175cb62270f8431c90a784c3d5918c641f7d0461c5cb0f5292531891d88c39df03f72e556a76abbe0a464110652fb98d1c5f2a933935e646bf258a68ef097f12cdc82360dc2c1dd050b65b36b9258ce8c5e7c3ca4a9ab1c38be48c3e757e1c97fc1f2b9f8742109999d8ceab12fe76cce4725bffee0be5db4ad2bb09f9358741718e2be845f7463873325862c6e10cd7bc842631ffaadf742c389f260c20e5c65fc2e3734a333858d))))
(br 83
(br 187
(br 113
(pk 8 27 0xbd027ea9ab4092cba37808536d3a5c9728e71856a5263939fbacd8b67c9f0cee86a237ff4d7d17205d415d136d3a5ecfcb934059cc390b5e81ae601a04ea8b584152f3359cf37a779c054bbc204f6054d25ae153e6d8da3b2e8ad3ad330ee70f8b4fc9dddd73a5d779935ff06b97c9761ff662e246a58b661235b64c2cd6e88b64b76a6c2dd44bdce6c985b8b991b6b8b681512e1db35dbd1f0edacd9762deccb92dcc223f9850c5fe9f815fe66be334a3e4392dd12ef9b035d472605b5cdfce39bcdfe8b5319c5b5a1fc3ff6f985b5a1b0fd35c70b1f3c1cb8ee4d9a16bc38b4c8b61f0c7dc990d730b5e7ae5d4b6a70fdfe9abd5b45b39bcc0a867a21930fe771a46ba8eed7bf)
(pk 9 31 0x1e6eb35da94b3b4d2936d563129a171a2394c712da0fa35c7693af1b5c6822e25dafc6723ad398625b7d269119ce77201859c86327b6594dc74e175f9bb8acf31dcdf5dc0883d562ab4a4025b35fa0f7f99897d754d11398cb3b37ce973cccec3936a49a3f09efca5d3ab715863daeaa94d064dedcd6f6a7399371d77698125ced9a823b8d3ce0f905d6fa25c313286bd889be3db9b2713d6e5d4e8ec7769baab935383d9b170645be30685d8e533b7497403529859b47216739f1eda620a3ee8b7564d034da1b5ce9ace1401b8e2dae52ac72eb7855baeebd698daab3b77562bf21a580129a6179d3b4916fd21b8c6e70e38f7562ff1f9c314fc6a659b4bb112f794cabd2a96587e053bafcbb730da70b4c625323878fbc79a1666c45b4699c1f7ecd32cf6bf6d88ea6b32e52dd745564a564cc403a4aba766d3e4b8ba8e7719756d5011defcbf08ff932dc2dd17e78edb77aaa4ea04d9d897edf2758d16ca64eee9d867cc470bcd2fd1a8625bd632fa818d47454ff71c9d752ec9629a1cddbb81a0a35f3e224f87c43458df9a21ff4dab43db694c3341ae3ef0152f0e1736d0b11f66372685719d783f3699c96e7117b937e4ce141ff))
(br 211
(pk 8 20 0xe6c75bce8a6de833db4d56275c8ac08f3857ea104f5221d502ee83c2990b74db5c99738e35b0aa79a1c69a3396e72d4b852398e6f54b489fb46f4eb75256e49535ae42735483c446f3e79862b6e706ef4963292416709a8573a9b8649472d1115a74ed9f339cf539b12ce6a727444b618c1974fddd5bcf952567b66cb729e5b0341f13d6ea92ecf8ec139973ea66ebd9979bed0decda9b54862b54ddc0a9ba653a133)
(br 195
(pk 8 24 0x9dd4c96c91123aa404966f46ae41e9a497336da607a3e3e7b78c5346f5de48de0492eb0ba6a37e9aac750256a92492b6e8f8ad3539c3ebb88a7509a67381d50a23092756f45dc3204a6194d73b6e33ac1cb542bf263346a08859cbd1bc899c5392df6cdaab4d0baf5a7aa0cff313fd1c531bfac94d43306a18c90239a114edc833e378054c2bea43b2c1f53d61008c6f53a057b1ec8f521b6dcd5d3ed2ee02274762b55b4c843f2eba98e5d74689ffc46fc2d533a8c973a45a62235d30aefc92feee17217af696f2f2efce739124b393ebfa93b4d7aada6839b)
(pk 8 27 0x6d4aa3e1f89d3aea731d78797e84eb1a8cc1dee83c1f1274214ea6f3d83e0c27fa3f6b85643508354f2fcb5da775fa43db92b622ef7e09d0afafd769756ba75bbc64346c423fe543f0daff4de8e6139ec8ebe827025abfa9152dd2e2053ab4eef69da82b1718c9814dcedbf00f38eb33cb2a56e4a9d81a1b7390e7ac152ab74e89dfab639edcf62791d3aea3fbd64ebabfd0d39e833482a3f6e5bddd7a5bca9250a9e6961ce72df4df89d4c19a98eaa7feefb9cce410516cbc1df5ed38c5c6705325f81a86228d45fdbddc56a94ee6cd209d775f90dd7936e358bcc2796cf6fd54ba9a40f399bed249ed09b6036e4379a5eb39a47f730cd3946a5d37c8ea9016599d35077f))))
(br 111
(br 187
(pk 9 32 0x1cca2ea9dc707d6efd4b8c5a6493f6f534fc8b9b61ac6e41dd66cea645b6348670e1316d84578e068b6a26e8527c3e09ddc51d34b85b24c432754ba38c5f92177a4d56d0ff4e37385251a2da0ae1d1f348c766bbac204eabf61f555208b987e92d32ecbfa6b9d42c3f91db558dc669f1d061eff2170a2dfddd3ab767456639180f5bbb77028b71c86d25b41f30e3d8355b31e484cebc8dcd9b1df7cd31ec51a8da1fe4867eea7531d7b71d305b4e78e8347c0e32473ba37a916836d84fefb8b7246e1323bf16d1fc26d24671c95482a6b97ebb16ca63721c7872084da646dc552cd976d5dfd3414bbba38ac5241f55a9c0e3701f490c2702a9906b5cca5d9b3558e0d50bbbbee7edb824deb54835d1993e981ae871e6b4bf9874936d0b3af0febb169ddf769298b55c59b1bdf86ed9bcdc384c82e1189d8a22d82866751c2e992eedb798dcbb6cd56fbaf648456d0ed0c3117144057e221f09265c2ab0fcbb4f96c077f19307f325375e2397675e4316dd31a0c4e2434b0e1536aa082b0682f38159c3b27c3e2641fe8ed814dd623202f369374a63f2ec634fdf)
(pk 9 24 0xba0390556f66ece8fbcd2ebc7bb101e48844c425eeaaffa9aa3f17fe6b10fc8dcc76ce65a13850641c2f0fda4ea1b41cbe464cebddf16e9d538e347de05731a756c42160a3680d61d4edc4e10996934c6aee26434337ae154184ee303909be8f9cca6efb74b63de22043c13ac416a4125685c56133fb860e46d55aef59046685ac53ab70528b844158b8cdc1da9e6c42c3dd1719761f8fee6bf2896d02838fbcebf1c0a75e6d976e35fcd5dfc3b5f2fb9aae32583f243f9254f93c68ebc158e44c9ea467398f72553df03fe3a3475fbf81ddb112575524c9aa322d5dc6622e18091e4eb72980ea206baf917f4957117871dd48f0e7377ec40a0fc32730fe1a6b8ae203804ce4e4d13a7cc72890a7dd497254d6009d878075afc9ea833255205b8c1e23b327413bbf7c00912594dd78613b3613691ddf701fbe46a6b0fd35c070090a9feb47c23bf85c7548fa321651b1737083bc9d6e19d510fbf88792bf2ed271d79c242ce646951997f11d50c47370851c39b58548d4d731d6d4fb8797))
(br 87
(br 187
(br 59
(pk 8 24 0x11c1112677fb45fe4b99183b53973f2361549916fd07f7e468281afdab4f32d7dc0b253f0e61549a5d7fce1da080e39efa7b1b556fb9eb4746853d69ae3711d04ed6da9c7cf3ef526bf2edfa9b00c2be9cc8e0615072143b66b5aecb469b6463ef22d49afc734d720b872934fb980aafcbb22d2f1583b2c0a76e702c680ff766cdb5358dd4eab0fc8ea407f9c870bb4847073b77d4e1b37aa4a26db4d2587)
(pk 9 32 0xb93ba687e6d84edd5b593877a72db2ca7675f464856491889686e30b73ad77317106d270725d80aadd297ac8746a5c28770efda076587ebe8c96919f79720d851f79688a6b84536038790b33b9ec45b5db03614dc2392d21b07a9d72c38eda0816a4a7234d11c0c2151a1b07de61ddb15ba8886d241c21502c2cfe22676eb4b98b487bf14d7f7702d489215ce676ebd65a4d9db39a8824ce739e3bb756e0e50b37aacce42e4b98eddfa347de41538b4766eb68b681eb6c4d29277fb43f7dccea77848ca747588dc7332cd8cf6e220f7e94ec3dce382e2035df7e9a2d349cbbdf9df66b02bf4ecefd2677d7664eb45aefc683bc761cfe39c283ff7c778e5fdc3893ba8ed7a0ff350a893812ef7e22b76e9f3ced1dd35d4e9b0a60a4d72fef35c939fccd6f5b485dda68b7f733ee0a37e625c29dfe733afab1111b8cbf4c3a9c824d779baf))
(pk 9 30 0x2b7836869db7f3adf722d4c0a874d5561895806a45a1d83df814dfc31ee9ac07ea510af4ce1a11ed8c4db2dcd8023b0a822d1d6eb34821f9191f0a5f89b01fbfe733f990e1fa48a6eb350b16c6a5cd9d48cf4e6d885048c37a9aa42814b6ed751bd0552439162b0237aff365f99f74d99cd471cc76ea74dd86a0a84f6f335b4c87189d676e6df67f5ae10c1a3baacdb4bdf70bd0b2088a9d25351a9199c3370c2886dcdc9af4eb0e60d49e7c3b6733f969b6b7070728d42deb3af58e387f92759dfdfc176711538154d6f587f66c1ddf11e181504660e666b3312f708533aad9b9726c82765f9bad705fdc3c3059f25d7e4149c28e397c8dd6bbd65f504661b7dada769d685aad961fbee4667192d053981453cde3dc8671f73e42665fc449f5a314687efb8c8b74dbae5fc23857dd7a5d58876c38acdd9d4bb4c85f6054bb4d7bd426c2c693aead36efe8b5e69ae33b9866eb073cc5e4d8583f410cbee8c0779ae46685b4409f1cc39b8cb21735bab110d5a7c53be918c4cd725a33a4d39b0f))
(br 187
(pk 8 21 0xb95931d93f77c1a81c96d8d3b42eb49a0e39e5fa25f69c53744bf81c0549aedd49c69e73f272ebb26a343c69e7030804de075cba24d72ed566e4c1f2e1766dba7e56c93991d4bb3275e76e94d6e76d3a5d5dda673f6ba28d4c3e637407f554af0e8d47203bb48dce925b57d49c70dae6924e36738185d79ceed9d4d5032e8e3e78c4fc9adda6b688e764d76cc71373a83f443f36dda47cc81846ab865c973f8ed5307cec072daedaac7ae17ba1d81d6c76816e8b8294d7268ec3c015ace0edc35269b4aee369bd6e46edf373)
(pk 8 26 0x11f02d4c572ab5d6111f753abb83e438e1b066dee10ca8aa401ccbf2b69d23338ccb4c49879c4ae3a68c74718a7c561b07d774d49218f8c9c202ea424fcef581c36314f91c05ba7bc473e748d551388074d0f76b9c1f030aa56d01d2b1a75b70b883326f1dda85c7d3e75e5b83b8e552517adcc73d311fa9a78e64d7581f1d68c0e673275288b896d3d5076dcc49969474853ead5378d532e1a102c8fb991f3b54875cfa898ed3752396a83887357a9442e2b6ab89fc8f9f72099c3c5da154945c38eb298d9d46f076def5f1f3acfa9a9acef8ec1c0dcfd4875839c3a167f07599e1a127f540d7d30ed45c231c36512db2ad547c26073afac6772335ca61b230805bcdc99f71ac6fce876ebc49e7c13b4f5475dc85dd373a13197)))))))
(br 125
(br 146
(br 126
(pk 9 33 0x298f2a0bffc936b9fe1e5968afcd5bd274ac05c1a7d34f505ede054ab73a83ee86c318537c28735c986976e8af7888dc3a09e3c0e07ff8d2c69f42703874e25c9a5af0e8e297d7cb3aa830ccff07de9ed7e13f52be5a57ef52917964f3c1ed13d65a138cc453ade5c81cd1113edadb7153655f75709722bfa58dffbf83f23cc6b5e2bf0e9fcff4a240d34827fcffea1b1f2dfc29c512826bea2629ba7e568cc855dfb26f9db3a3684e2b0cefcb2bd5bbfc44dea92155858afc8da13b9cdf2d46b8b9b2a2597b034372e5c8caf5625d8ccb92e41e3c6e3f866b4cbff1b3ff1c445ad1f814deff22111d0141a97acf382ec1d68b74bbe31bbe1412d263335af56e38ac47e5cc916ff8366f2246a97ac2dd34dc8b7a99afa9853eaf11f78a5154afcde757c99aa2f77cbb03c26be7fc916416929d6abbe1d4be610156f682524e22d073abfd282f22b6147fc33bf43)
(br 175
(pk 8 27 0x14c0a16ff6cb8cb3bf94c24c768936927f691b87f9f028ebf91169ff63b9c6d2cae8b73a6cda22b3db74e794c64245b6dd29ce36b970eff2502cab0aeb9966424cabbdea4cf3cd2a645afcf62c476fa236d9fe3f2e50db3164290c6ded02f19a4a7ffc91b8a645ae7cced17cfc7ed94f8281aa78dc42f4ce886ba59ea22691338c86221324ecfdc35b25d4f321b86eb69c2e37f9d76f5f)
(br 67
(pk 6 23 0x169d78e973192fce420f0c898c7c615e2bd559b65d8120acb36f1ddfff1b8e337e39764590c744d8747ecfc5b72bf17)
(br 98
(pk 7 20 0x57c64da6f4497ae1d8a27dd36e7ff7c1294d2c62bef26957391cbd7239e978348695824b57213739bc662e1c62e1d378962a9e06adc294bc6a05e65a57d4f92f5cff4782919bfb494d3e8e6b5cd7c83689c2a781a57c04a73e976f8534fbfc660b83adc1ab0a74261263e2a9eb637cb6c54305c06851bcd26f87b9e5b0ce5eb925fd)
(br 84
(pk 8 32 0x973bfc7bc7c8cbf4e7d2ed039c2252524a242afc635a10ff81e660b2e3eced2b2181d8a3e55297cd9ceb617b728fadc7bce789739b6d2ff2d54b36431f2976f894081466e77696b45bf86915de82999b615bdb430808748676d9b254a4646effcfced35e3b8162485d4d7808e2b17183cdf3af7af15ff39cfb316e6ce790cdb23ccb2c0a260fdd6198ba07224079c63e309ac5e2b730fa4b212940f76f9809cdbf4852e05a5415c68fad2160aefb8c1f565ef1338fcc3f478c6b133ff3b4b43d90d8de2bf2d47f38e866057fa6c4df7cb8c0c24fd93bc5e66377c3a339f91e22d9b5a75bb52f7999bd21d072fa19f99de8df3dec55fbf3cb6a5225b32d2cfe8c92bbe13b9c7)
(pk 8 31 0x2df89fe6938d6ec4ec43e195f272e1975ad577cdb099d6e4d25b2146759a424ccc70e867c61e07f99d4afbfd6d3aeb9af77cdb695c8cd8c639d670a5d0b7564ef1744534ab9b1738ccc61d03bccd102a57c75ffe6db546eef83c1d461303bccd14fc63998ee461b6a9a232370eae40e01bc6a935e4377c772ec5bfe7b0eb480e5dbfd4c320549f4fc9fdd38ccebe2be66eb167fc67d118d2bcff40718ccfb4b2a69f53cde63d3598e3fb116b8ebfc3f5ca17eb31dd6118e90cb632bd1b11bd6f142ceb7f8931a4cfb42999974f6eadd7fa0cb6ed49c4f9996dda321fba2ff7ad0b9521633af9fe0c24a8753eebc33631fb721af5cd8e978bd694a616597f193b61de30cdfe9fb559b14d2afc6ef3cfc1242bd218cbb5e656198f4905))))))
(br 152
(br 126
(pk 7 23 0x14fa83cb9ea24cd5276aec86071b824de4a5dc93d86756bb96fa66f8fb7253e3261be259667a47b3b7a9be647b053256ebd219b63f34a9eb721a5c9530b2754abe06bae978caefce18c4baebb8c8242b38b202c3c28cc127fc53a99efc4a074f82cd433abebd12bb9d753193e7a611934d4df4fafc8633ff)
(pk 9 34 0x33bcd9cebc0b659af027dbc4265d5f494beaed24f636a0fa809bfde6b93df53b61a0d57d176586c95565d54b9cac172be0fa46763b7c0b9ecb354bc57ebd588c7eab45bfe4a92338ebcc09cf693203c7c5c8bf7cc77fdb8b5a67cedd98bfedc5096dc573a4eddc335fadf4c07d580b99a5f9f8df49fedf2eccb4a78f9935c33708cfd9cca3c339916e5a3ce10a25015eb7f1baca3d8fd777c33b90cc9038cfce32ddf798ca4aaf3fed0286705478bad2ec65adff739fe1e92f33f867f30fcf66d9cf4bd1e38874641402f6c6ecb02ff8ceff798c87d659ef7f70c1dcfcdf0299f867fc94df1765ad77cb9d233c919f9d8c3319d698c1715dc82e67ae4c5be2922d37d661996bd97ba60bf7dcf5f1db798c97e3a334918e2fda0719f9c67020503a4ac53a334bdce5676b84632deb8ce330f12f190fcc722f5f05fbe9f890cc0eed5312aee27bf26fb3f64e4fda69f4ea3dfe02ea5b99a4abf35))
(br 164
(br 144
(pk 9 30 0x3487fafe45b3349993bc63b90a5e144d5c2ff22db38f1b866db08f9884c8d5708b3974d47bae05e5976e32111ee107135b4ff8c74f7986cde26163333fd3f5a0c6142797252b0b21654db62ad709c847bc6e4ae31f7aa25839a2026f788c878224b596a9bce1de32e631d1654cbae19092f7e322b12e6a5badf381493f6919ff62809a26dbd66f0e8c6d5334d719f7bf9ba153feb65d1e0242f59be6d87d3795266739b8ac330f0ed885fff98c8668b141e370ea5829bdc66e9bc6ee3d9bccdb3f89521bc528ddb89b66fac5bf80e2ecba69beb41ab8c3a25d28aec90a9e1b79a8897b222588f76fba6e20aa229ce4e342fd792a431ef4fc2247c4429657f1b90a3d62458753ac6dfc6f8d897a7a524b8ddae2892e45a49611e7318c8ccf7522ca880fbab7f13741b3ddb878359bee7198dfb20d4867b1ee5ebe83664acdd696f1677408a61b6dcde430bbc4f62b13d7cb20a29f3c9)
(br 126
(pk 8 24 0x88f60514d2adff18fbe255d966fa05173fcc92f24b1319653525d19d6170785d212a998ab41c9769cb0bad02cbb70de282a4fafb07ac980e6d193799727740ace05219b838912d230bda4744bb186fd9708d21e119714fbee7338535564f90aea4b37e65efe59430e9988f46d316b4936758dc1e67dd6882385c79e2ff5a4fced936590aa78167599c433701c7436a2692fbdf4a464378f02daeb1327dd27e28c9699a44bee30d588751edfc0b1b86d8c1de3e273860a53a91c3b28612970e94d964dd8f4909fc4b76e879a5badf5f)
(pk 8 24 0x5157dc337b9c13425d3ff3f49252779cddc24ed7c0722a2d3379ff8af33fc3c97bf0baa2b284cd9ff2536c64d7e1d2d1dbaecb4bd8c325badb138d5f9257c513799cfc1723e0fff57c92665a66f9bf740749f95b85d9f998644a168cea9fe951f1bb9c70c9d2a25d8ff6f911fcb35f27e2780a34d25ece2bff915f053c67e4efc2bde921f42f51199e1718161726cbbe70efae288c8161f4bb462be46c257edce3793118ce7e6e808ec366eb7ca6cfc3c2225fcb182703f0c1381c1e4ab207a33afba6ebc985d9ccb02b39bef347bfc8dba868c6e3220f25e0e0dc1a9db3f0798c97b39962e71914a4f5b2752a192ea125fba6ee58a27f349d98cd22ecfc5d4a138dfbf1999c4f59014d2b)))
(br 126
(pk 0 0 0x0)
(br 176
(br 144
(pk 9 36 0x458c2215e136d8eebb1966fb6b73d8c9974d78ee02cb2f636967a7fc5899c78f6c7f3028fc3a4338d3f72373ae5d3d98ffa24434fc5963d9867343313344b94d011b87e2c97267ff5c3eb4bc21c5b66884d3097286f15ba68dc15c644229aebbfcf675fe65c8e98fb30f1eb18e1e4f6e966456ed2b2027b03c4c9f9ff620e59510281c2e433184c04fe174b30289d91933da6bce3ff86b11104c0a6b54c8c7240223f8e7af0ad24189866b337915c8f3c494c233ad31b429912782330cd4df782506178da1b4ea6a27bc98276e7b03c24663badc6d3da4a3ceb2ec3a9ab973ce32edb34d46a6f5e98d355c808f27bb3e5b845bb2a4ba5403e273c24f63da1e38a6b71b868b92e71f75744375c24b9c9cbdd98467cba9a9ecac86b667b2eca29a97486b7e70f08511018694451d2011243335f)
(br 132
(pk 8 28 0x8b197542cf6e8ad2f7cd79bfc5cb9326123d9980fb33307b74f607972694a612187dd92b699e335b3784ff4d8dcd15c88f0a0e051d1d79918ce3075a440c9ff87a315f0398e641e2e7f065e6ef8b8f6679fa7cebb742572323261d1d79ec533d9bc3a5daac3227590da7d68c99dfd2135f04999fe05c2b18cc64d7244b15975476e156142f9fabeea57f4a5d3e58dc88cc9b7436839ec2d9f3da193fb31edd424c88a8805ae4b959878dc8c3b690c24309cc99e77bc5c98272711ade9453471ea2cefc8b0dd68b3071b45c839cfdd01f663aeb67c070932558567)
(br 180
(pk 8 24 0x690ca88869ec2617e94fa57e7cbd5ae8f9274fb8e6f0e9448b5c89e44078d43251ea3f87f22d5f3ac359c671f428dc9cf5f8ccb7469d22d645159e7e46a0bd8e3affeafc34df7d912a457a4f2351f40f67256dcb2a233b5e46b9f9567f2e81f786b73264e193261375c0b7267ed13fdcf0cf9c0e7f8cbaf5f1873f95f51ea2e5eb4bade81cd78fe1d7fb157e8f829e4cce1f71c338bf3918df23faf5eda63ca9900b17cfc8fc90d972953cf06afca5262d90bc4f41bdb5d51f5486d5f4fc3495598101abe1c5d56e70c38bcc9d7b25d0672a9f09cf61b1ef63a49c34023e9657b9f846fc0a37993f861cc975938892709f0c95b72b)
(pk 8 24 0xb932254d7bd9456bb544f4f95f695c81d27767409cce7e1939fd71756e7b75ec85dd2863264f93f5ba30138da7558e05bccf31384cc9ccd72695b47b9d1723493145af614f159349798748d4d649d725ad5510080b0a4951cfc1357c86924670eb103a7e26bcd24b71c8c149b289f90d7f597661d64c134d8290da67ae24695af8a37207b9cb4a29283d533f4fcdc5d02dbbccebd8abd5ae4369b54d264d1aae4664fc6d496318e2e0fa056e0d626468349b3d4320b87b86acb54263694fa84f8ef36cd248cfe0086461c091b74dd3a0c82c2a4a0c75e0fd46d0cae4444d3ece21a5d5ae27a7d6edd9d2b33f0aca3a5342e9f3389eb203df))))
(br 175
(pk 0 0 0x0)
(br 166
(pk 7 23 0x7080f890a566be38c8c148b7ba9fa33a68ceb446be11d2f32be8ceb25fa292ff73cfd3f8df2181697992ffebe99c8ac29d757ea49f6b76302921bad7da2115ba51a5295974b60ef69dad2f0a75fe464fc15e65ad99b658fe974b6ab1b73f)
(br 172
(pk 7 22 0x938e246971bcf697efd7c09025b5941bd7e3afc590fa0cf6bfe1806e40fbedfa9d0dd66dc27b9cdb235f476b9768da92d294bb09221d79829b65b08991ef4ae5d13ec9403ceed496315205a669121f494b6e703ae53afd5b9f72a3496dfa7931da74ba36a4bb71c6c7f2c73f75)
(br 181
(pk 6 22 0x739fe3308cc9f9bfcbb5726246534cfd66cecb4b83e4b9c625a69a4668913cfb470e93b41c22ea3367e0b95bd9ce22674a03e944c09b3ae456d207d999fc902b7)
(br 134
(pk 7 23 0x5c3a27591b5078e5db556efd77cba225c87d66be2ddd37dd1798ceaf8119ccc0fb738d29188d564af3328f2c73f7fa49ec48de17cb0679f824898dfe36a4e900ecc236fce96fa63182ffed52ea7525a6228fc5)
(br 112
(pk 7 22 0x2e4c663b9d3ef888d662e955c86b2549ad069ca48ef7a03d3cbd54ad743524b34b919d89506444bdf166145bc5128d8df3d6276f04f6100d4a3357269ca487415ce56191119898e305eb8c66675bbe1d0cffbcd9f866f309dc918bbe71225eb46619b9dd)
(pk 9 29 0x4787f26e9133187fb904bb4cc3accd7c123a1957da5e21d6590d7205371eb34afb717982bb4cc4bfe0cfa81c32070ea3e7ae245d7cb65a19f3a72c509ac6c140bdac6afb143f09de2bded2cb02f68c814fe4e79ce132ffc0e241387d78486b9691e7f3b797a633d66f0580b950db86eb5207d1396dda6f738f79d49ef0b86d21ac1f5857add3b6cbd9d5f95c83e94799db15e2bd658cb1fff9d4cc1fad83eb9130152acf1c2ccf62b18ea7b5feaf85601a2707ea7513253b74ceadf97170d21f3757bf94973ae5063bc7d99187e40d8d52966f153c8d5bc63050affc436d70ea3e2b3782646b645e475f15ff58986f42f15e3a0e7d34a1ab6865c22bf6566639c4af92a148b2d0eae46774c77fe295f692362efe7f83c7d0297bce469448950d2e22c372be9b12b9745e61d19b2cc7257743d34950a5e8d8e3dd072ca1aefab930353947c93a5436f109e5c2b93ddafbc5bcaf9069737debc2266e80e27147f8290cdf1aa6a50f8b26ffca9e7ae0d617b1bca4cd30b2322d72f0a56be4a9a7bd3221be59177531a18493b8dbf936663705c7e30fe61d25429d786968ed0a64d3fe04ad1b82a7e054a5b236cf3f))))))))))))
(br 113
(br 126
(pk 9 23 0x63322ff484e8dba67198c647964a928cd6b9bdf95909dce4aa8b142866d447fe33828a7ce8687d0166e4f04e18c2cbbacff73838b32e5370c257e34fffa8fcf126f299168d5b3e72d5dbd739dbe19a9d1b7d39cc9bee6d96ace3781fb1e9ba9b6fcb7f7384977bf2d5164799332d365d72ca5e9e7cf77d1a3b6de9f33a9c15c3198c60b3db54cd5125fb4bae0777d8a0a338e09ad8e45cbb1425d656e4bbae5a5e29f0925ccf64675fcd98706c47c4a356ea5dfe3fde82416be57d1673c1862a7b78152f5b026d43f2ec8fd26ef6853d217bc436ea6f09af86ef1e70298d6c6dff972db6c92a0feeb8f197f9bdcf8a2992a64538f14ebec711aa68fb78a78a0d3484bab75ce09affdb14eb525774635bed29b275cabe8f331644ac2dc52902cafb7a34d2ff346558a97173a475857fa9d6a47e29bea64781cedb66c53da552e628d441a9834db4a7459a5d5df4ea9cb2d79b6a35037b4953257e9f9b47)
(br 112
(pk 8 29 0x1d762945569725757e58766d774eb747646eb98d7d37ceaeb2eb1736bbb7485565d99f9b9d44c9d61c1312468523324e9873ae6c24b6828fed792e028d093302402d7d4681559179b230dd39d44c5f69d6bc63af3f35ebb86fba4231fab75740132d98dd1ac75dcbb0704ceacdf8146e758cfcebda810fcbb05233266cbf123682df45aeabe93c3bdd28aca74e202604caee3faadb32da7b65d816f30eec6463305ef91a0299eb3442bb809df755daca687eab79f38652afcbcdaa6f591fd34376330e798903866d432269f0504999d777f9d6cb51bb36e373c12b37abae04b44f23559af1c4ba73d3abb8268477056e945653e23135f)
(pk 9 26 0x2e44db9cb3d842d1c30f9f9296642d1c09ec4a5cb9385ce23a6b188efb3ad2eb54354fea4d3849436a73ac6a5ceb5ab4cc4ba39c4ce8053a1baea101f74c9cecfc6ae6da65c36b28d30f7d00ddc8d66c85ce5dad42402be98d873337426be2e4097f191af2e81a9aacbaba27b7cecfcc38ab334711d72eb39c61c09fc335f1f94ab54355f9a01278fc8ec0ee9f7d313ec3a691dce5cd7c0f2a04dcb9efbda09ae4951abe87ca70bf81f8d2a0592b643e92b2e25cfc3258675ce26e1ddd3e53ea963d45ab0e0d57eb29567e245dcb666be4a8bff125ecaeb75a6532ee0e0d716dc85abb3e4934a891639f9d60baa21a7354b1c757fa895b2762d1ba50b754eb5cb2c9aeb0dae95fa14a94cf68353c36f09bee32aeca6b9d7d47824cad72e65c5b3ecb57c1b4ae7bb55f9f21189f64596ab456f5eb5d2e73dbac7344c7c57384d7e7b063abd41ed6835285b4aeaa66286c56ed58abe27b8695127fb8d9f89eed2beeb355cf0b74f0d1f1a7b65caf96dc8b76a63bbeed13d3f3a95d94751)))
(br 101
(br 203
(br 146
(pk 8 28 0xebd9162b748cb9e13039296d4e37fd4e4d75ea698cf6d333c43a335afb905ce071b6850cc0aca9b339e75ecc1867f2a46a8a9ffc0ad265f720b9c0e70a0d7f611cf4fafd71ae426a7b3f3eda37dcfe16226dd1a81a9ac55849ae5f2708fe835fb8c9b6903f68ed3fc4ca84e0771b157e53278b5cf1e2c57e02b9fb9ccfcccc64103df4d212dc44f62b7486fb9627bdaade0ce551e428fba20afb84c826303bac043b07ae465340d3441226a781c14cbb2435f96284ad62ab1dd93bbeb9854db0fc64db54e216359ff20ae5da36d9a013edffb840f6298dda5f2b927a3c0f7583353892d92906fa695c8c899fff716bed9d6384cae5a54e0e319568f4687afa32a74e9979f9bd7e6dae5cf171fa122e9d39ea75f46df1b4824ccde2de75c9c62646414691)
(br 164
(pk 8 25 0x2743f83828cef180a52744c4613cfccfc28265133a6bfc05babf1fc16191f564377e79d2a9d340540f07469b6078eafa3c99fce3460b86a4681adf59c73a52302dba938cc2dff1924e140a73f18bce32fff226377fc7d18dff4f2fdf9cfd6ccb19144fec56e9fe14c6739104f3f1745d4e5b9982623df39d0451478380afd3749aa3fd456e430f03c1c8fb11362e6d8147f29bd66f0eafdd1218ad8d4e7fb8cc9a4debf1380f5a664639f56fa4d0391fdc9a821f)
(br 170
(pk 8 29 0x440f2dba83e89255a0ec78ebe37fc9bda070cd1e64c151f53d1ad21d07c5d657edd378cdda3de1792b3f7b33fbe83c3e7e7699d3861f3f1bb48ee0f9c3a9db37451e324a9a07b91fe1e4a9ca9e0a6f0899afab94d1301c66cfc95dbf700f34171d53b3f410c664140d595f79ce3463f859eab4b3d72fbdf4e417122fac74e0738c4c159c19afa3bd2057f990884d72bf172c7ee19a08441c3ef708330a58fb48f077ff665892ae46e410384c469c176892a7dcc39dafab0af564d102fe73f14e259c95595c89fb3f20987bd2f6185b3344e70eb862e2416e9dbb4f6bf053f9febf173da771f2fb4f2b)
(pk 8 35 0x33888ba19ff4140973d457217ea79e58cd4fd5e94c35b6661d4e7b29c279c86d245c383ed2373afceab6cc5b939b602cfeea69bde3bae4ba73b0e534d193b206d3af3d71195bfe5d3da9c8bdd19d045a8c33fea9ced91828cff9385ce7fbf482e753b4913303ff7045edf758ba24338ffdf936daab91b8c865d7a9da41c4583eb233130c61f09bf01cff0903bf43cc607a0b484c8cbde738473d92d23378cc82e7afe3c6311191ddf5c4b9ace10981dff4f4233a50cc61dfe320bb9e7ed89f9dd14518e7dfa9e099b824aceb4239e36fb905b3cfc7394c4ae5c378974f6a7b157ed5338679fdf5da5b))))
(br 185
(pk 8 29 0x1b33af1996f622d5397e090265fa5d7507c858c2b2fb6fd1e70b8858c76d9ac8c99beefa9cb64afb16f39cf5dc12057e76d9c7e85c1f195a025f24105cae6831d3bf4859c82d276c1e7e85193f8259b55a9d3eefba2cb055fae4671e1111d6c82ea429a33fe83e0117693b6328fdfc2e9b3005917dbd676d6f1a3c0579c229f9cf962de89b60c910a11a7198fe177082b47215dc12058a4133addbfa9ebf4d1319ce14fb2c823b8cd4e32b705463f59d770fad2e38d0ce3246ef82bec441ffb9f6c14bf81d5bb1bc49f9ca9e7b29aff36237f20a048dbff68244239ffa025ba391a620d8e99bee08f5623d391998fef094cdb5cf68edad3b429da825e996cdbfafc973f)
(br 191
(pk 8 22 0x3daadc0a448c0ff392a535118f660c72a84036b1e18cf685687c8aefa048bf68e75b6976ba9eda6944c9415b30790afaab0fa0594fce1d5b9453afd3ed9c630ccce46d25fc7c0e984b37d73da87d5596874fb76a3f7f0c39986685fa5a339f8b55120b3f584df2573c5ba11a5f6a25ab7c0451d339c8c3a17df8fb37c160da76943e9ce5ace1982e7f772d53eb70d10ed917f948962b4ca61973df96bbf9651efb8daea4133a53b54eab20e7f9b)
(pk 8 28 0x5fc310ae782a61de236acae5348b19af93ac8c31512fbd117cb9e78ddc73990e40aceb10ceb59b39d1c3eb48b665345fc3eff8dc15a3989659b7453ed24715adec433f76306214a26727eb20f987745fa5a0e145d119878c482170381d092b18a9326b81ffdd4df0cdb373e6ce7c7884e797f78afa6f82736a798723829620e372329d9c82759fc17ed37100deac61791ce7827bd53bb42561336673b5b8b76353035d319c5bfe7f34ee9440228fe6ee58848b6fba8c78a3fa46b0e9410915b9d7a351eed1d99d770aa79348f397898701689fe19baf2346e70e29ccc4de16cc33cb3af1feedd26bd21d720a0bad344137d1fc63aa0ad1dd619250577fee53c040a8fda7fb2d44ed41048be54518198b895b904b58ae3092b66c79f8ce27e01676376a3e68a3f7f))))
(br 95
(br 185
(br 126
(pk 7 24 0xf79b6a87969d796d187333bfa5f776bc5724b8cd8c0785a2fbbf3beea79875fbb4391f663b11938798d0c33dfc595305e25352d9876ed7c5de5dba5b53d3e12323e9f94bf50a7658ee71153cb6be8f1b2257e19e295f19b765d1c052a6be1997cd96dba3707da65aa791988e75304e6df91ba7c8605316e9875fafa9409cdafc2ec52d53c1f5dda6b912a08dd3edda7)
(pk 9 26 0x11d6bc2e377daaab65e390c7b322d6fb7f2520a9cc3afcd20529c41c702cb129b968021566be01bb93abf96ce78bb27e705a3b5f6fea4c8e4a415f98731ada5caee422eebe4a8be58e23e92fe04af90cdc5c2b0ac0a504ed2e7cd26a549a05771ef22c0541096975d56e30e38bbbe8dc1d73cdb2d66d721e09135cf8e975dc5da417cdb2ccd82fce1e23d59cf384cc198ffcef15f9a69c9f9ab91311c76cf8b9084cedcd9753a325a0bf72309f90848530e1987cb5348cbbf890cb6efae461c6e4705e7d354f2184cefad97b640b8973cb32e2de4ebb8d2f9ec6b8c6ebc261f1d78284c87735f10fe91a9cf216eac2b2c569aee14d1d3eb6022b08f5f7e8925c0ac7ce3199a095f04b8c295dcf65a33e74b90f3634f3a6a3527e5b3197632e37ebc43ab977c861e2ee1f01fb91))
(br 191
(br 126
(pk 7 24 0x77d2ad48c3ac73d96c865dfc40709512981e332191c0f9388c1666ebe3b44afc948ee4efbc4c38ad7f5234e6d770eb190dc5144df076cb5572e1a6a03a3cb825775f8fa0e88e24b503d97dcb69a91988239994ec8ca9d390df09d1c1a49ccdcb88e9ca5d2a1406d496544c38a74f6291f50c666a794ca219a37576abe124a61f4ca99f)
(br 175
(pk 7 24 0xb2ef839ba541ed537dfa42f0fa311eff4dc5abd407cb0defda65b1650ad5b88dc4f0fa17baa988e7c9aebf7768b5a4e15ae32ea423709539c346c53b7eee70790bd527c8a38b20beefce9459e757c0e76191186f5f42239f5dd4ee78441f7569afd9673c42eb5f09b91d678d7d2abbafd4ecb1dae5f713)
(pk 9 25 0x123307df776b495fcda9d2e21d316612952137c26a7025c87e4b8984b4fe78c6331d0490e38fb638780528bd597d84ee1abe0fb48c96a7eeaa15fa5da61886448113f37ee2390a52a7968d266329a435bfbd8108e2404ac070a01a910cb8856654e28c77f8e66c2b4d029f4a77c956a4b8569408839389fe6c3e935d72ab31d38b99b2ac754ee78ba4eac9587494b673df8bbeda5fd842ba72fdbe5369ddc8d2e678e3773a113cb66fac2d331c0a7c5b131bee715ddc3318e1e09cba11900b7c3e32dd1072e34b8ad72df07dcf6a3c4941c66e8b549ae635a2695aac3a472ada617add7c0157dbefd4601dec9426b0b4d3ebb9643e6f80e07488eb0b4b4cdf0fa73ddc05574e19972134700abe82250a0af483c1c61ec802df593129efc0783fe88e411d03d19fae70f95fd30fa2447595dd4e9f6973c190398e5ce24b5a71987d0f1b202434ab17f22bd29769aff3603ccd56312ca1298748207f9cb46fa33da7d9bfb91)))
(br 152
(pk 8 23 0x4101a9157cbb0982f4e83e89321f9dfd2df750eaac9f976137dcea3f0d70474bee1f84f7fff1aaebfef0b4976b416ffb145e9c22d1044b44a7da6532ec6528af914bd96e308ec3f5c95fd2a720bee32c662f6b660a7ad8f2e0474abea713c33d776890ed294d2fce5d0f675533b47b31b32efc8ade257ef4af8904e39fe660fc1245a43cff5e98cc897bc52ea9b3ce69ddc0d52ebbbabf2d578ae5a6947e6be972a5d54db34e67c9f0e1ff890fc54b)
(br 164
(pk 8 27 0xdd1596c760ef771cb2a6e72a42f42f12500fe47b5d25c471434914221b2a6b0984f3a70c94938cdce79e9cbf2f1b0952c701dec2613acbc4765b4ebf2df699ebd4e03adaac073b1e784775df0ef5464e79b6370eff817ad899ce0b0fa03fbfa479f64ff46a780b64b32f5f5112927584a6dd53d2e3b57da65d37d762d0a0a0e7197318cc8c65b30e3ce1390c6e05b207f88ac439d0c72e33a925ca7a4516ed3c595108eed7c01c2f19adbbb61167741609fbab38a4b92fe4331f47bd34b)
(pk 9 29 0x1ba64ea75cb9c7175c73d68b87b0a0bff9cf32026e753ddf175cd905538cecc078287d4d6e8cc5ce7cbcea2d39e45eecb864321317fb81e78b9ecb75fa1ffe072ed3ab97dd3e37209640e9f7dc6eb4269a6e85026eb8955d7c6887d054d6eb4d8a0f990e258a687aac1c935c7d989ce0fada69070fafbbf6ee4c0787d0d4e441221fea7d18975a1bd7cc522079fb5f0a599a0debe3268c78d9e71f63690d3ec54d53da6dd0a42f6ffaa131ebe5fee31f54c98f4ea21f966ba569a355906aefae43a3353cfcb44af8534f6666151ce951aaca9ebd6302f444fb467257e0dba0bb7cafb0e04da276753a9d864f6c05f7c97a8565dab921dd770de1692187d78b74dd973d90d215c9871d82a5fa9fe05590f09d287f3fc3d5f73cfc9b8b9c86a709daa76562e53c701faf92eff4a251704e64f6422557c49f93103f481f9ab4c68ae494ac250f82f2984c643ae1512b94be392e123e8dd78976b90f79acbfa6a14b7f3440e4318b4f144b4e440ac24b)))))
(br 89
(br 111
(pk 0 0 0x0)
(br 191
(br 115
(pk 8 26 0x2683ea929ec7eaceebb4bbe0fa6a189102d300cf94c3b195103e436e212b0b5d474b6ba0087da6e4eb8cb4ca6d9aee220b8173c73c53bbce885356137da60eaf7baecfc56d25d83e04a6a78b76e71cfb18f65a6f1231cc98e24c7253cd8a216e9752884824a25da54f7f923426f58453b7366bb9d89d42626f865d5350e90ddf2ec0844a2b75b04e6f9c5926b38f7d50918c5616ccdf2996ff4314f8258d724328a5813d4a66354a753eef90c51b512c2897a45b892992d2f28911df5328b4af7cd2ddbc25c356f6117ffd024a7fbb302672599d93e9d2b1fb6e0a9d237527d4508a2d9e7e158147)
(pk 8 24 0x3f45f4b66bc96c6034c83bada2fce5dd3f13f689cea219c5db31d039d658a699c3c0f134d2166c563883c8e57108f3adce7e3690eb192cd103a9d0433a510c75625169099a21703c697716605e34a83b854a639636fe6890c1ef109ae5a51ab14d73492d6e01ac664be50b27ee8a9321b7f3441e2507188b66905625146b845105467526bae131448b48383cea13b39f733a3386ea516906af0beeab1137c8cb7ce29d1a59564b29cdb9b1ce84a2463899c291a6773cb14f945391887d55bee7b39c6d4a43ea5a684be7463ad3b38cf9b39dcf5a338ac15ce2da090864843cb4a743108fad2eafb83e0401d1cc43e97f9b5dda426ab20df6d4ea515f97356b232638b66be89e255b37c31cda7c12c3bee7dd6204173f))
(pk 9 28 0x190a316fe05e3e736c4d952c661de2ce1ffa205136918e14ebd2a4fedd7205fb9c39fa415b57e718820ac632f08e8671f7b18ce5bfaab7dc3a1307da54e44e3115bafdbfa682e825b462e108b678d1045db387847311c3f50fa0f694b2fd1a8d6230e093d60572bba746d2db74a61366f1c8c6207b8cd21f2d9bef04989105b831df8c63bf87ecd2ec3d3a312f58753d9c9a7ede9c64411c7d270959ba530a3beb37a5b3a898eda53a0f8a4cd8b6f52dd7c5cf1b4f65353cc3e397c9b8efed3592d85221099f18ee791f7482a7bcbf885c61420f1b18b4a73905f36053a447ea962996c26cdddc2163317d804857a836e9359df6c4227298ce246fb0e4e98edc09ceda27becb10ecc38527db7f319f231708cf9b08b712e89ef15ae5b6eac84a58cd8a424ac0d41f7e4b629892f5090456dd7ee381f0921b49054ac1447bde5311edc973f535f0b6cdd594e8233fe88b7095614676329ec4a789867ee1f987785d75cb491f3f)))
(br 115
(pk 8 24 0x1f6c6920e38740b022eb10270234ee2254f22371226fd91e1c2b02702971596d4fc75b8da364b38d521f9edbbfa5b77df62325921a5874058527d046e36ebd034649f906fa4f9108a1169e1c9a95468f0fa422051c32fd75cba074089114e96c96ce596ebf202a79ec03391dc13df4b36b90ddc1702896eac9772b58a7c12ce955b92ec22c8176a74ba5b37c0225564b3112fd22d3231c8b84e673acbbc4119767e3bd35dc6922679f0c88b481075ce5bdb9b)
(pk 9 29 0x12ece33ddd96f0b4a680967b418adcbb2daaba76fe5fc4496dd07aca35f7470bb6712efa536591e7c975dced02823a06296531db14942e9ab1fb4b2b60b80558bce13a7c48c529a387456310f698b6ee25ee8b64b6f9faeace9a768cfce2b5c94cf6cb02274175bce41691cd69afd220752fee6923c6851aa12475add1773eb919c88add777c860fb4bee41422166d4e4abdebd5fae73f01eeb2e4318875f1a5b0adfc1f4483f110e976fb82a3826c4033e77d4ef5905770ee7e11d2c63a58953c471d2e87d1d81fdf7e57e5de6c338bf18959f42337d59631112c94d52beafdd52c53a5976e366d7ec51d893ee04475b07dfa7dd4e3e956cde7eb4cd87bcfd71d887d07c622b1253a9b4dbab905c0a682efd718514e8f9f807be0197254fb67e0d56125a9eb9017af4d30e36dfd00df5bfcff69992aba7d905395f4567b39feed36e9295622d537c3eddda40224e7cd96fda66d2cddfd16cd0041aa60fa02b625e5876228e1464dbfac59f99))))))))
(br 125
(br 144
(br 161
(br 166
(br 115
(pk 8 27 0xcc6dbc6869c242132a987549c69b0507b49110c1b2c65f8c0974cae30a50d33c1ef092cc5cbe74e394d5b16d8b3fba9065309afafc85e36bfc145f6913c565d5b8661b4a3c65f4c9867d77f828be132e74a5e923e7a8078b4e9aa71cb94489c65aae5bada4e0186d52572ea746f19375e69694d52a4d7d235cbbb92e65e71e516eaf5173c6ebc339a934acb90a00ad2fbfc335cee869f6034c28375d2d8b2d80eda2f12fc661c0cae86baf2241ae44c978066e933f7f089368d0d9db71ae4a9025d8b668b7abfc1b0a4dd2758bdf637d2dc05072f07)
(br 117
(pk 7 22 0x7fc1ba2b77697c86cdb5c996a7fc9b76ae426bade8b8cbf9fe7f27f622b33ceb2e4db9a112f83c2607a688d429ae10db7f4bc42eb5f4284215351f266d2f9744eb4bca2c584df65bf980295bf9169d159f60d8190c9)
(pk 9 31 0x4d55ac41b0c3f52ea7401e91cfb9769e7aaea77f5bba20a5a548bf9aade8355f577ccb9ab7d8fa929bd2982ba2b72dc1a31ae4c99c68703087d78631b2a0c1534090cb999dab6053195594bac51f2b74e96e82bda5b210f2697ccaedf32a406326b717d0651214e5f616e6ab821cdea7f07f0acf07238c14df54cd7e90c026797da528634325e2c9b2f094e34385773dbd0602fcb17abbe2a82cb926f180657d22b8577c7581a4bf8d34360a040a96bb8b7140d8113cdb1595fb65c41f56281ce95d4e9c6b67198ceba404be420165ce783941cbc0661c8b469b69d1996c96438b0bfd13ee49a52f1301bcaf5cba1a512dadcb1148660b0cd272fbd12d799f65725050bc5f71910220614579a4dc9daa75e67ac4d275e6fe1a92707a0a906b72ea11dc5bab11c8477f2bf0c37c2ea99f94cb0e47c3e59fcca0a58e5aac851a5d5bb19aa2b97f9a753f9d799e0e5a22bf9862f575c5d9d78548361c0c4f526bd4e8ab984bb527522ba8ac23854d94da31ad9355d5b8cf64f34632b92a69dcc582a152c79622eb86b95204028569b30d7e4eeb974a6426fb66d202b6480a658bb0651354eeb58b1936ccda929613ff)))
(br 124
(pk 8 27 0x3780b0b3afac4c5998073a44f6b77fa108a8846fc974eaad24d353d929556e3b5700d6fe621b9c391fccbe6573e4de6b3cc6b3af2ed626f69afd7d33d57202abe848a1ada6e88ee75afdfe7b5f41c274f67f9165c0e79d0916ca178ecaaef9910df8be3392559a4c8e2fb6d9888f7adfae25d0d421c7a93c2888990899ae47f6981d7d326589d7ff2d2f02958ceb4d25febf4fa8689e456287e431bccc76b61137b1dbe4183fca26f4abe1796dd465df0723b2c43fff0cecceb32f99fe65220e3f8274a57cbe2612214afcbc63193b88690e387e635fb49283942d966f58dc83197bf2b7e9038fee8829fe754be9984bf58af55f746d71c98956cbf9162f8ce481)
(br 117
(br 115
(pk 6 18 0x26ec415a67b2ee6116afe4bcbe0f22d8b46962025eaa50aee532c4391bf6e44eb17f0111d20578562692cd72bb5b94d1b346fa5cace34d29add620e4b6ea3b9768dff)
(pk 9 27 0xbb037097c86c78724ed517dd15a2b4a978052e455370add52d317f511c985cd99108a123f1a384acea0305851d170d889770a35d117e48970a8d745248b5f8aee4639117d7e4590d625d8e109326cbe4b35aebd1c37e58e3f1945729ae0175892e34d0a4dff2fefa45ac4eb17cfe02a9a5e7542bbb6c4d1dc28fe2fbfc9ae7596d2ecebb6d9e2ff8c567af0be6268a7723e4c8853857bc8549916f33dac57a1e037d4296c975101b1606e5d7ebd79811f27477f21b9ceb0ef481635524587fb13445fc50f6b629b14071d7bc030579975d508a62ea1b910db86ffd7f34a47125f3099ed9b4c64c56beb1677168080c5cea22d6da6bef687b5b019be384565b5b915f42fce0eeef90dacf5a2b1930bb9c4e00e39be0d67ca5268928cf972e7b46d3d8c9c3401b9110048b872ceb08bb42285b64bc979dcbe51a4c2b748e338c060ca2d5226dbab4ba2177e7a37fc1ec06a56e9746a75688b7f90d1aebb0e3266d8becb15845ad30e441f620efa4b95f57e5d64e326d99bec591406ebaee424bf9e614e96c8fa5fd12fcacb9869b645bfe4e5))
(br 103
(br 222
(pk 8 32 0x135638da8f9edbe4af5e3ba4955c2ad25746a235cece7a499ebe6aa6c58ac22bfe5ceb4229a774c53269162c1a32742afa4b4dda6f98fbf95432ae4b65835a29966dea7692ef6d506a226fb16362981aa4e2f146e2c75ef17c8ad3d46622e7492cda67db14560d5356cc71ab0b936994c9e31f2c35ae8e373bb5eca69a8356989e2213dbec52ead8ae9a421fbdb56125888ecdf47c3655159c72e62e9ae406ce9b69760c5cf6a7245629a4cb9a997ff2e261ebbf9a67612cd5b10ad7d99daeb31fccff1f8359988494883590d7ccb756781)
(br 215
(pk 7 20 0x5762e5dd535759721c4a9aab8be3dbd7e91662f316ba15fae29ebc8a10d98aaa23e46fff50199ee196d1ef57c17fa8a4aaed115134baa49d8aadf15e5e21d31eca249415288397af57c4fea8f8353f79571cea6d0d9fe1951eb855ebe29d42eba1dddcedd35b129ecfb57d2f65b1cba3b2d81caba742f37c56d3b7)
(pk 9 29 0x2754467cbb16275bf90eb69733d5dc722b14f9775d8b11030dadd525ce987f24f770ed2e2b33c7cbfd7757dbfacc01acddfd2490237f53288fec52ccebcfb8f8c69b251ccd1b5d7fdd725d557d248fcea3fdcaac9aeb2f0da962998c8924842e23ffeb5c0ad34c1c80f2c70a89d4a276754153fe69240ad8be490b8894421ea2b13c960f5f48a97ab4bddf698a772cb17d8b9d16d9697ae80d0bb16cb5dcb637f4edc015aef8eea406bea43ff9278d3ab757042a845c5f6780f7cf3abf3c6755b552755124cb8e23b1152c57da09e53dbf2e2681f525f167553d364d53b611d50dae29ae885d4076e01908535277d6c512dbaabf3a523e12ba81c73acb92ebf9dba61f9ea054fb26010d445b72dc8b8a3d914da22ddcb79493b5270dd4eb8ad34a58b0bb4a5c325bbbab8a66f81e048924f60265afe061b59e00fa86fa5015ae756da571153d4d8b1df4a49c0b0bd6ee1ad8b6b35487f36dc59a3d959fbd4f111c41a86b33c57438cda52f5627)))
(br 96
(pk 9 38 0x2e7999e78efbf9354ccb6e01bb9a200b780e5c62e5cd4b30727d9970d23e4d78d2c78c94a2572ee566d806e485aa329797f5583372028d36c2719ae37cb8b19713b54d15f9b600b7a52cc85c7c9a4a4c3d509d72b0ff28a6ae750afaf498037232e702cafc64d2535f7704e3b159eda661ca64201b933013e5024243995eda6bb94cb6bace3011d63e37ac4072e42571873a8934a8698a57d512a9358835de131c9a77bc773517732579455252135e5fdb6e100d749704f3515b66be9758b19aee4db6acbe48b1ca1ff44c59eca62b2eaeeb76980cd1629667db55d12114efa1e1980b4c85aa0e494a98d2baadc6440aa764dc9537e46d01896ee5fd7ec528aac6bd09f64b8721af4ac386fcaab1392fd57380197e5eb9d48574ebabaa56ecb745686300c903f2d62b5d8b2c4856b912dca1aa44c693966a58b6c3edad1c3df3a2db5ba3e0e45b6b90b6bdc73087e42e69972c1e640f8d1d79843891330e7aeea92ee5659bed988ba958c66a9995d7f0a20757fe009bca2572a8ad0deaa95bba20f65994897cff07261c0267e6035ac2a60d4458b1b4ea06a95dcf6a4c535769852a7bf44e29ae9d58bb74c262cac2fa125d6651166029aab5f)
(pk 9 37 0xea6f8089ea92d85cd77857bdd73aa12e89eb4b68679ddf248bb5aebcbc5bab3ae3f0c8b9ffd125804cbd7b5a6be8b59efd218ca03550b967eb4a02b1ff21cd5265fcea9fa349a3697bb461c66255da354980bb4bf90c9f9d894b6ae76bac8faeeab3f876e555558acae978fe75bae2725934ae4bce656390c2730e75eaa16187ff46a16ede31290fa2651f99e630a233cc3ba2fd26bbaa56394cbbb1aa57e4be289406ebba811d7a34c60e556c502e3e2db6bff8cddab72c9a022516b3f2c5b24e1c06ef90ce1a5927b58b3fc88cf1ae2533c56bb96cb4aebeac5e10fdd725aadaa6d907ce320e4c60bb549b68d76cd65aadd769afa4b0b8521fbf47121a532b3ccaeb199ddd10cc89f69b2682372732c6d63ff54ba2e75a1f8c6b699398e4a1afd21a53ff8670e5581bbeed26c66d78023355a48ad8a57212180e69af3af2d116aba263b931c4a420ec06690c73fab55a6b93aa162e39d79679455976224238a5c866da35776580d29665f20e4ebce11986d7d8597f26a7e27e3f03fffc2c06bb86cebce15883926ce1d7d0fd2f2ffc67ff4439e95b8b3cc61e4d011936c8f9bd5667f5635cebdd10fc2f1c40b219d66bcfb3b78cc6e7112fabef3))))))
(br 164
(br 118
(pk 8 27 0x9485238657a96e6b0798dc2a0d435e91674bd9675451597e4f263880e6a2bf52793252cf1b788d6c8df6e861ee6a2f2c95c9e15dee1a4358b8b06b6435b552a3f98c8737b735a3501bedbcc1e8681a5729a6ac5b144f3b2fa29cfa3bb274d48d72c35877320d40a845328d915d7ea9219bcebd93b7881562b3243b6cd3ea351586b62c4668846f5fb56c8c9ed6cb924458b15c2bf242194a2d279c2b667429d9029515495c6635b2c853e9ed355d19e1ebcec2f5a9af32bbc4ebf0c557b5126db8def263dc34b7535b)
(br 104
(pk 8 21 0x23ccf07afcde65bfd5c64859ffe221573c5bc23499a5e32a59d7c67b6c71bfd7f1ef2cd7e6601e7257dfe7b574fcf12b99e9781c9f8c8ec5e2f865b3590e9b65a36f2cb707010ccbc6db7c1f59e330a7fa9e21d7ccf212ec64fe7f9ec358c9bedb1615ecccf11218087f32690f4a0b96e858672c047f33cdf4e7fc64c2e4cccde4fc85d7d2f4c22fe52be65d211d2bdfbfff92e3a3db44075112b1a8b9337ec9a49b333767c708ca195f3ff29dc2221dd154c9595f218d1336e0e83a44b2b3659bfaaa9e6da3efb0573e7b650eab88dafadc8602479117d9465967cf36e5e076be531be1f65d945642330a4e6bbd7a552d48a222573ed966792b28c949845687dff25429fe6fadc3a321787d21d3c66b632b666d9af26c9f81669af968dccc9)
(br 100
(br 113
(pk 2 1 0x103)
(br 117
(pk 8 23 0xb7dd51b2dc52916651972cbdbcd628fca13bc459a97086d259f1454c6559aa4df11434abbf8096e871e7645f21d2937c4a062dc94bfaa4377f4b88b6fe2fa6b8a284031d99ed2f38f78df8cb2edd19f7e7f216e1addaa1b6e24fcd116cbef154ca95211973d9745dcbc76d201b84433b9af2d929fb6368454c434286d7c0de56fe438a12df92fe21b5b8b7958aa9328e90daf96f1f1465ef39d)
(pk 9 31 0x3767d8c15a4aa170428f973d97565c232b79f5936c772cdaabf5b9baae4fc2e4227ef60232fb6c605ca31e9116ca46f8b15aa651f56f63fe38497cbbea5e5b92f4fee96e865b91434222727d36590a28acc4b3696486841d551b375e2fd8805ba0a7729e054266be2882afc2e631ddc65da5e573790c84cb32ebafa7f08abe1dcdb59ff00d54f6175b9664ba88a27f073dbe7f28977e5d02a12b9fe649f97ce886be9446d5975c2effcfc19e7fe66fe65ab8445c0451b24bd7cca86f35f9bd9f8becf06443a45f2dc652d3a6785d1e65025b4320b0cd8a1a259fcb719e3155665491afafde6ebb2cdcf08289ef37fb3f19815e122cb5b0be01b74ae469dd9414b1e32ccf895eba127cb38f3c43bacd6ec671bd884c9357afd2018138d6ffc8633f3f37a5)))
(br 198
(pk 5 14 0x1dd2496cb0d66f815af3663acfdf6cd9ff9f6ccce790c6fb67d7)
(br 96
(pk 8 28 0x152440e1535f6fe7d83c88286fa9eb995b61157210b3ff3770866eb01e5e3b1bcf60a9562ba2bf659b63eccc2bca1f63c65074a57c679f8b77fd7c0ebe9dcff32ccce6b196322b4bdc3258664433b74ad490e5117d0b26cb36281c96c41170f887191afa93254bd96b167ec667e57f30cc05e63a920537ebe47f7c89978cc72213267590d2f67e0ca995c858a97b8e49280392af88ceda387ed86fc95902c869788d88df57c22141c9577ca222b165bde379458a0881a9ba229e7f7d01c4754926fdf9b33fc97b164f5c38563fe6f227e7df9ed5f9c96ec50ed1ffeb137e58bf22634a8064b24869785daab72483b6cb717d386a444aab724e0f0bdaa8fa555f3aebee7ede6eacc84a97b1b6437e75e499865240a96ff6bcdd1934bc747bf197)
(pk 8 26 0x37d7f951e05adc286d7eb728ba32e15c692e0acf3fd29946b23f1ae0bfca51dfc0b254bff8be8dd9afa7fbec860e364979f32813325c3c0aae197fe39fbfb7c1e7d95c94eba7c14568dd99d702cfa1a5b33d3a7b67d83cae4aef915b6793835e35c33be92e866d028d5076596429bafb32c7ff9952816fa0f1455c515f95c2efb6cf6d8334fcb81c74b3e605e5ca26cde19f451bb930ea614e8b93420183abb0b85e18d7794aa7d996864db7814c8f5e53a9596a9522725dbc9b2b93e8672ea97891ffe0237f867c0f03b7c8c994fb70a9be5bcfa32ff371b3e30390e74e35b2c90850df59ade1b5f))))))
(br 162
(br 179
(pk 9 33 0x2be5bf1966a5fa3af179170dd43791432dd93df4d99e123962d1713f964fd7c6e2fcd08b283ead8d1966abeeb9bcc996ca770519a4f80bf0910b96fb308afffe5d16a3fae07cbc28ba3b718c865bc33fa5d98c9b6e111f49a3f17ec231cc96f35f6db327c16e30cf7c9bc37898c33d72efb40f0b72854fa6f1bc5df6aac27b64d02e57b3186b635cd785cfd719117f110f27e3c750a8f22ccff96ebb2eda171f9360ca8c681c9b8be6fab16976cb2186d9f07e439a1f5563a31ffd3eeb9764331f2c4b6e2f8998e31fb42aca7cb75a38488b5b37db9a3708e598c5f2e8145e1d21f9826074c957c614bb3790c0b641dc2e59565dcd156145c5855298c657d09aca744a17c226e571b6d05c599b969326d7cba6502a8f5cd513085cab24a1757c9b0ead10d59ab62cba02bdb165d79375f6616d59ebc29e4ca69d23ce27d1e78b180ad27c88dcd30a10b83ca1e00cd22bfdeccbe6050fabf7886b2eb2dd72f85f5d85f1d2c9775f01d2fcd6f27d5f5599556b5e686418712897643ab57dd71eb2ff9f38ab9a5dbae0505bcfb59e1971c9)
(pk 7 24 0xca3e4cef351ffe4abfc29e1d997e6e2f98eca0e6f096fd62f17fa69bd9e1472cdeedf30b41c746f0f319da65ffe7e05923316545251e5d9bd36be074bfca0e3331b3f3c6be7b60f1b8ca18b595df31ac2eb9fecf218fc32ebbcc667b62f81d244ca967e4f15202c1c9e512fde4da63dbfc80f8a69a4e63379f94d7787cb114de1e7844c869991))
(br 157
(pk 5 18 0xae574fa07a47697b2c294d4555104ee89d43fa434d26cbb3f12ca3da2173c090333)
(br 181
(pk 0 0 0x0)
(br 166
(br 134
(pk 9 41 0x1bdc666e37f9d69789e831ba3caac521efe94a9e1bc0c61ee46fc51be0c2f5b8f931a17629c9a5b6d53d6d1558be1d4dca9505024de4b9c5aa43a0cddc533424ba89ebc152863337d86fa6b4a722fb169790f285283584876cc158a514a928125cfe319bcfb0501250f0d55bbbe03b91c40284ed90cdb41aad8a0a664fceb17d2fcfde258888066ecc265817511ff37a5eb4cfdfeca51f30df9484067d9272ad73c6951b049f2b1aea4c7cb66dfcb74866d54c242f092fdf2a8ad7db9072957451ec51fc12c67d804dd971fdd131a3d0d62d93afaeaff4a719933ace8b5b64fc14b9699a65ab4be48b22d950926138fae449f9d7a92dde4c987c486b5e2debfe6cee4e36f36c861d570ae0be8de31ba5c57a967ede8fca7b60e47f0880d523a62d090ef12e5d7c23bfe1950ee5a6675972b76ccdf5d8b5df92110a10910881a3ffc6f897ad517f8101a912895cbdf0959b300a1b2886466d7cf08ea03095a976f0d83ca20a75aad9f80822aeb12119316ee8c6049fa3d3aea377983ffdd730e6d976cf)
(br 170
(pk 9 31 0x65b9a900f661f4019996b797bda9af3435f9345bab21b62de28320d5d8a979064181e6b741aaa4fcd901997a24d532be8559f8571f7fcaf8579a892e9ad98295d8a43a544f0186de237d55ed92f4d58bb4069f8a67537a892a4b14aeff1ac1f46f337881dda92af89c5af30d6c5b4bf241d93db2be4d03ea86255ca116b8dfb907bb43ed88df03414c6f723f92a4b7d2ef5877284ec5bcdbc03f6d27e979a267f8a4257120536fe519b7b154f6e95deb62d64277e49fbc2514d6ccf2686807976125e379452e8dafba2cfcbb268e83c6ecb3292838b5be4bf681e149be62d42378926987ff67859ff972a77f098745f719941c1e37dbc6f09a53735ab8df1bed17930ccaa9c95cc6865909584297890da40e5c606552577484ae28c1d7c058c667d1374efcbcd10f9809bb934c20d54ff5ae4861d09b7f4a4363357e1a4b81d5f4d1bd87056791)
(pk 9 35 0x2a413dbfae42a43a0c0715aac6d0bd94dea22d61cebfe5354d62c6fbc2b4359254cbeb0ccadbca91d2be95513ae364a54ff9100e440761d359e2899eaf89aca6335ea6a6f4a9bb3edb84337914d51aa0d9fbc989713dfe93d73c997262a7aed782657c67ecc8ae4c9a1a37996dc06938a2506f14a29521daa6f31626368f1c521dfeaf852d533d6e1328acb16eff0cddb936c5c99af4946b3a5c95f515d1354424f9707561f56e9a2b798dc5acf20f2b8c0a1e635f43a2f90c9bda4adcb484cebd7fa99648f5af525e213cd3260fa57edc26932f1fe926785e13f559127fd3ad7d54f3c83c58ca6790fa9bef53d566d84dda76a0d64bf89ed9bc52669371679ef365b792a4d6f25495b89eb286b166db480c87746ed7d647dffd495f1649bc75f7f9372cf6eddc2a132221a53ff1b4062b087b242cacf5f52937a4bbe0f329fe148fed9a65a4e912ca249cb7269c590c9b2f0951b567fc2b8d1acb4a534debeae486445d92cc60f5f4b48b4bda5c6ca3a49133c57d6911e456ac90b019b572595315b2af4df5f975703b682beb8cf160a4a1d0ae1a5f799e75fed98b0723d2c1a913af56922e4c36cb35e5d1bd27a9d6e4eb1abb5ba24df)))
(br 187
(pk 0 0 0x0)
(br 170
(pk 9 40 0xa68f5eb495c23646fac8bba84e47f4d614933f751d9271fcf3e3493c38b4ab78b911cb498ae847fde8884c2e9237694a81ec46f439ec59f5f880d6c5b7a4b7c6c977fe288fd4955641e5322bde37436bed2858ee0e59603cbdd158a49944fe9e66758df1e039afb1997cc0d797141be59a039fcafca8679f98a5bda6538ccb1fa9ff7884245a657e554f79bb5347f495703e498de556fe86848dc1e1ad24c1cbb40e21c51b38c66cb692bf348f879a63dd13aa3ffef13ff148fb9e0cb7e7e19f698a0e0cdbfcc5f1c65ea5acfcde2e2b5cc6e317d1ef3114957c3797158aa448a62a6c44e12f5a4b8cafcaa4995c0f35ffe58bd8aac779abe8f95f4de209c7642a5af598dc68fa4995d34452af3091b62e9125626fd2e31baa51e45ae5e6293cca9c74d07088cc9e0632d690cebc44125dd7c433747ddae886d62f303b3c25c88cb14c569c70bf298fc62fa3d1a2adc8aab19f4679c9a0a8b4dc4501907d5a5bfcd457e9ebf98e63996cfb3b8807678d9162ab78aaf5ab9eb131655c07ca8d37f98076999e4501e5169b8be8f2984ff7ff332cd01f2cdf6b9d747bcfb4afbcf3f51)
(pk 6 26 0xff198ec4a3e279752f65a6a01f523ea2213f8063324e8fb18267c8afbf86c334520e6bb401899221a1e134389dc70702e85f63848525db9f98b15fa8cb3f76b4d2496cb9723553)))))))))
(br 141
(br 162
(br 179
(pk 9 32 0x1e609c74b56ec9c2e0f0988936533dbc2cb42d7692fb67cf785aa516397743798be176cc67ab1910c7e079127c04f6e1cd03a17673700aaff2c32222612b3a54b445fb0e8dd8acb49c7185f0f09a9ec521b557e376770e4d0fc441e2d5d90cbf1d3af7edc6c509a6cc785e50b4be921df109f8e81712463b4d71935c949b96638cf98328e1795e21bb8e4817372f8647f26a8898269a1723ce5907e26b82eb486230f4f93e5fcacecb7888a490e7b4b13f25c7879e392f9d8c3e78dc9f89fcd71e50fde208aef942971b19eb88aa9397f79a3c12b795129183979a3c3f2fe4fd397898e344db28b9349a644c24f94cb5a7f16ec72cdfb152b941c97c89b3f893c791fe2137991fc66a92afe71b85443fbc40f9516f9a72bf2fee367136e37ef4a4ed8dc4d6f6d4a92b0b6527ea7954c631a54ab61dfccb194798cb41cb8e4ff8375f839b23de674f83c51f13c5271d7aab54dfc49e3c724da347fa3519db3e7b8e4aa7fa4e2df313eb5c72bf236707ebb1769623ca79f39363732a164b1dc1e1fb9c5cfe232164a47ef76d6f8fff94463f379d59cfdefff111f38b4dce7f303c8df14d73c57f2fc8d3b65abf42c77caf12fa504ab5bfbb6c6cf)
(pk 9 29 0x379d7b2ff29efe153af37446e37aaadd8b4354f11966fa5aa7ac58b3d90d273f2284e23d378867ca2365c92d3d827fe9a09b2e93bf1688b199f9184e554d7d90e14dbcf6ff0d8798e052512e3955bd617ac6e8f0eb6667e5f718c83b936946415c7ce01e8d1edee30e8de3762196305638cb7bae5b5625dbc51e4fc6ee317c3395a605f30e8b98e4a2668897e7ee8bc4eb6cc2e8f2f7ba23726c2e2fb3c266371df8b470e5918fbcca7731e52f303e684c63e507c79c2b620bfe0bbbf19462ed687e1317c15c641cd921eccf496591a55978b86193b0e98e268f026c7ef9fef33b02b3c739d9b98e9b31e498ed120f87940a0ef2c951967be3237cfd4408a3ba0b39fa3d62d51bb3caa47f9dbdfee30e83a55c74a9ce01092e90e8efc11e5bf689ffe27399fb1486cf478cfff3f827cd6f82ec6923572916139558ebf37de212ce09dd7b9653a7b750e8dc271144954a6f17fafcca8d4f08a5559c7831be54133e417dbcdf0bc872abc4c531e381a5353f7f2ff7428e5bb9773edd5a25dd8a73857b8b2a2f369b14b2442562f1079bc086ff69f))
(br 158
(pk 9 32 0x2dcb95ccfb4d1f6f0953526858be3ba3119932f39cedf6cfb4eb8e2b0dc0c2eb4c05bc5cdbb4fb52f35ec715e919fba0a762062b62da6dd051bcc90e024fdd649ce3a34cff8809ca8c077e09424fa192e7d9ed8ebde67fe82bf5138ed067b69afc6465192af682b2dc6a67d804ac06c7219a75018af6edd5590d3ef378ac414cfff21a5fdb9af1c5d732a186b21cdf27e1d33d36ee4f85ba9a3ff590cadeee0ad9b16656f807724fcaedd210163babf4d9cd0cbaf387e7813af26cdf0085ca69570499fb7c8722d2f3edd7898fb44fe92ba90a9a783c242978a930eafc0bae7d95d56f36958b3f2100ffb74db5c80dfa9d5b8b9fa1245b66ff0555bbe4213b9c64c8d7e388cb387e7a7c7f62dd57e570ee53d6b12191fdf67b75b3ed34f38be367dadd7547aee572132738dfdb526903129e7171624936786bed63b4b2caf340ba6f681e2eb3f295ff45b87b36ef9d4cb38c7216e95dd65de69d2336737fc47fa81c5)
(br 176
(pk 5 20 0x1fa10fb9ac717e46d5a1ad076ece1367e922a4cb4d6556b91936ebf748480b1c2e9ae775)
(br 186
(pk 7 35 0x6f54a351930ee55dadc4bfb15d457d79f68e26d8cfab75ccab77899e8c46ba631779fa5e6bc0636ffced121b525726371aa52c121411448da2b4faa9572ca5a0d62929a6fb38a9ed67e5d9af4bd564379bfccf9b09cfb1dce3217)
(br 90
(pk 7 30 0x1ff2ecfd93a5e439145f0eae82b544426021b79875c48ee3b4499d7d01b4f1f365dec4ff8f110cacf8b5ddc36988b752f1467ebac54647a8896dd5dc2bcf145603035a69a824084ee3478dc267b2aafca66f889448dbcae924a9afd)
(pk 9 36 0x4ea92d679f5f8ec5dd9dbac5a3cc657c50fd96225dd6e5a831da3434fd4385bcfe566c8b5f803ca3add25117f98d1f2ed3299ec7e7a6ac701b166bc8d74cbcdbf7a3eab11d218eeec70d9eda66ffc85dcbaf1119f19bca671147c9fffae6a4761b229bd7ec76f8962e0ba6beee5ac58fe4533ffb758a0f63aac94bbfec22ae1d64e6f2fa6f96b15e28f419f6fd4b8745f056392b4d189f4b97ae674651967e749d376382b745a2e4a96ab36c5f0fd72cd99d9e7e99fcc9d37d624abf1d89897ce18e75c5cb11d69cd98d1edd0995ccb4fff9bacaff05ff666f86cb73ad39fbe33f988e28cf465111fe9be2562baa69f62afce17f8ecd7a5e5f50c2e7bbbb8c5f25eb4eb318dde60ac9c64db36eb2d561f99eb933e7e1bd56cfdc663b715ea43fcbac45725a1b357ac128a5bb3dc32ce2cdf15a748b6e8f59d79e7afa09e1874cba4272dd4cb94bc553c945bd9a962d3537cf79b12f9da7da23007b3ee54f6904e5cfb1c56095df6a3e130fdce22435ddfe045b90d570109aee67bfc073f3416296f1d28686d7e28e7e23ff1ed5cbeb396ddc6fe4e4516e6c946712c5b749502012bf6c9))))))
(br 153
(br 162
(br 123
(pk 7 26 0x33c247645b4d6eff3dba84e834a914b23b22c8ac9dc35308c476414809de570c876a916333dbc4cf6f008cb5e5928e293629cf98db37188c35baeb4035f27c0d699363b22db3ab31436ce37)
(br 137
(pk 8 26 0x54a99c60f7e388cb51f5f17c9b6f0effddaa22989cb28a6387827aa3726a53d1643a3d3a5fc1eb20e034c7b70bbfd24c4935dba657cfb2cc2ed595147c4516880e33234a8a26fafa3cc302012dc643f0963b7aadd476f32cc9f6185d95dac630ca781549f636af84c5e9f54f2e852cb1dba8ee33086663f1fdb328866af90cf6f0b66b438d69b686b2ebbe9a83c3faf9b97631d575f10c4cc95622d686f67fc132f8abff73abe8cff36d190bcd04c66c30c60bed57)
(br 146
(pk 9 33 0x6190cc64ffccf6c7198666ab17079e26e31aedfe9781c07328d32d7cdf4783f4b04dc634f8c86de75ead1ea7b2c94bb1c20e171540ed3ff588c66618ccff48994f1077fcf80ee7678ea3be71dc2e3273c340efd2eac4be19c90edfe635378e5bcc86caab54b149aaad5cde02058ae66658917c441de4990bbcab77e90e5e7fa4cfabe1128b2add5632979b863cb46a17bf47102d2f4fb3c718efd70ed764301628e3ce2599e8d1164e326358929964bfc660d3f496c6b8c99eb163b29290c669f7fa2c3364e2e1fc5da98caac3663e280bdb4df4bc132444b3ce65b0cb2cf2cb2c2ea2370a2251f7f90d64abe3af8b35f499f4d8762571c4a3c369a974a9451949694248622be966dfcd159370cba8f22bc43617035bed523d0e257b04f514c7f026567abe0eb417bcc70e3ccccb24eb32f44fb2531bf45f33fb433f2bb4d7968887e33491bb5433d97bf1e33fa24be7d03c6f5f0a7661a4bd95b692f21808dc252717dfe32b08cfd332c86c74378631cdf25ca6796d12a190e04b1f28119ec33b02d38aed3e51558df28beed7f86b8cb5f4fb15d128a3c06ac9af69f688fea3)
(br 161
(pk 9 36 0x1195de617ea68a75456e7d90e2771ca69a3b17c7f0b89e1fb2faa69d54dce4603fe81aa1a8bf7935c6df1c28714dbd285a0d21c3f739bce733cd0b919faed533a93cdf02fd577d7894ae6f451941cefb291f534a6f7b065c1e54a5d3ec4af6ed0390e67868a78955d691eab163acd3d8ecdf2333b164389c23cb798881f4c05ffceb0d87eab33cd15d18948ba268b540e439f61e7f82e325b5441ee890c44711331655916134348a13b1646137e569d4809ff9bc2fcaed32b3a4968d3517f84e924562c367b4d0701f8c6f460433e39be134921d6e7d86c576f6983ddaa9016301c275b9695cc6cf1520e28cd0735f23e652bb4c264384ef355969f62de3cb00e2d5f331bc1bd9c0f95fe6880e6d4976896684d441e635842722851af81d25fe5d76bcd963322c8ab0a994d649edcff46d59f)
(br 166
(pk 0 0 0x0)
(br 179
(br 124
(pk 5 12 0x32ca199a67199df5b4e71739d34be79b186f334326d7c12442271)
(br 180
(pk 8 27 0x6f566701647dfa4d8e1fb2c64ed4a55911692b2c4466329271096ad244f69a5fc673a2c2e225b09f3dbceaff1bd188b6d0834351ad5a50b80ac9e4c4f76abee19181667a39798cb3a52c58085d645f65a3c4f585da33f398e8cabb7016372ede6ed0fdce02d18767162dd59e59493868b5ceed234a2cccc672adffe6334598ede1d876cf0bb8c33e3f869216d46de793751ac9789eff0b9bc8f5c20ce3f362c5fab67078ce8cdecb4788bb46667fe83297ad01e37a4dfe8c66f3113f44f3c9b86ff658ca2e7d)
(pk 9 32 0x39dfe9bfeb09762f89e8d259160f0cf38b5b313fcc4b4964eef8cac22798f1ae461ddbc469afde2fa34c6b775e17228dfda949a6617ebe37b3cab3af3bd84b3f5456e2dff7531a53db5e4d3fc9ab49637a34a67aa85a4b37bf4710d697afa7b31976d9a539fcc66af99e9b1684e7b26c65e6b70b8868370c273d85ffcaa67abfaa57c8afd7f911da8cca65b30bb5496ab0fc55ff99eb4ff230f1197c44149d7ffcc4d56f19e646329aede71363bd338db32589ce311a9b4ccc4a92cac63fd28c90a8dae1a1ad509c292ea937eaac93ceed19bde5806c194413e390735256122916ce3799e7b623b2d985c66220efaeed3e7a93194d0f53cce04256726d7d560f3f489a70d4fa924d7b6a98d1e25ff0ab4baf93f654690d0d13c1e435566f22fd754932ffd919c1ff8f9fcc78b796a30a276236737c935ea8688aa53e813fd49966be7b26c5f1fde6672d67994eace177384f022cd9e2c307d747956677fa5a48cf462737)))
(pk 8 25 0x63110c90d9c8ca27faa81c6f318dea2cfc71444d67a3eaab2b5cc514914334580fc66989863084dbcc79f46fea71ba9bea46391607a9868c54589c1acd106b9844964eca2cf19e1a46334d7f9d69e75e8f80e29144dcff3b91f03d492f9f4984a2ed9a9e62621a2c1b1711788b0a78ccb28b1c2436dfbfe518a6299cecdf0bc49bdc643699ae22e2eaa4c3c6fe137e5bca937d947cd14fa17a1aa4ce3123389c6da6fd31c2b641cc70f19e139275f)))))))
(br 166
(br 126
(pk 6 20 0xd58394de9688cba6a46ff33d0546fb5c37d4b553541bed4f1fc2d03458c6367f99d29c6379133d96ff5100c6fe393eedc3bb4561)
(br 132
(pk 8 32 0xe5ceb4a91436125ce562dd52f33c97c521c61a8972cb4be341c563b9f64787adcdeab3186188e7f5a376519f2a3b8cf12f1039a903a3c9503a1af9b6176435f71b2de6b28f3ab3e69cf01fe60311d7cdb11e90155898c56d9b8c6e67e7e3af1728cb92e4cdb72afa5cad6cc5b2f4d3adef22d9c2388ee42728b63d9f98fb4ca6f92fe316e592f9a29f685314d864bdf6c4d11be3d5f67eedb916a107db3f47974e1b102c1e4fdda8eeaf32c56ac268890ac0675bcd4f3455f535bd61c8139485eb6a9d67ad864fdd1344fb57d18b92d67fd59c65b1c533)
(br 60
(pk 7 29 0x4bd9ed86b3f2fbcdb4d7a3c9f9beeb807b4b5fb330ceacc669e31b8d797d5f0139fe997b6609224582466ef899620e5c66d84c290bddf4347de9c8be3f9be4334a325619a41c55ce96b1686b2888426595d25a36a9e27ac8abd2a231b0c8ae7a0c05d736d09a6a459bffe349fe8dcf3e4d966bd563e4fb36d4bc59d35f1cf6d8be690709f50b5af39e45a5e7d8dcc6eaafbfc459e67)
(pk 9 34 0x5b5f39ec5acb2c36951b8be4a0ee73faa764b149204e3511868dd100c3c2ed7e3c13972b3d46d2de74595bf51b66a0ef728dd1066ebb2dbc6f510107adcd173f2a1a1866365acad235bac45193f92fa264bc24deb7b15640b1686aac8e5dcfccb2e57426c59cf30d0d5b83f66f33a8e7e511b673a5f79562695ff186b19a7517bd5869a43a741c06b835c913735d167e7df55924ca90abc436b701aa24a0779bfc1aa1a54ae9597d2ca1912dd8b013452e1b43524c1aaa4a9f5bab14652565c2711256f788e1a90cedd8a6568bccebff88f160757c0cba15a889d21af8f2d3287f11e5678de1e3af3f79b4811bd52058083ff62b0a3a6480e8b1072ed2f34348a7dade6802472e437981d24fb6198c328356b9c26dac25af37ec1ebd61ba268a3d562b0910edc477d997483902e206c73f6299f68588347fa35cabe2333318bee1bcedc64d3562c1244331328974a6235a651107d9159867ac0a6e941a1))))
(br 187
(pk 8 31 0x1c8d247bc8a9a4b3d7fe65b7c2b3f876f6699d0189f308e4cdf0640dc713fa8da5ca587e22658a276f317d2e8c7fb852e5779afe38d6a2cde35fce199aa6385cf520fe6992b496e30fd72f34b97f1122cdec61afff31a5cde9a1e1a51ffbccaeab3788a6a0c034b2185f4c266700e574d146eda13698b7be7aa5c9d3880c2dca39ef5ffec591e93a9cf4d495caa52e2fb4c06279e78b75f8c329a73d5686b276ccce38bae2791a150cf7df93fde6b93aa180eb5a6688276ea937a5c5c327bc5a448a84369d534a92284775bb4da57a6fb2cae47fa234bafaf34bcf65d259af26dce5ad25b40e93dac367e8f09)
(br 161
(br 124
(pk 7 23 0x9ae900804c6d52b86bd2835f4db2f403fe652f20d0cce4249c77955f17cd78fe7c3cbb55ce57778713d564336e6993abef352643afa4342cafb1dcf50be07224d07a1af58e2e8a5d626349147fc66df3afe5df)
(pk 9 36 0x1a206138a2970f9e514bafac59ef2bf286936496331d36beb71b4971732eb5de651dfd8e86bfd4c55d355e91a5246fafbfcce04d2a2699725ec61bc0a1a1af30cadee7ae3f85ee3e934cb98de66799c3c4d192dcac757dd17f8fe57d8c1eb72d7d37999ef5e67558b9a55fa973df1fe2bf35119754749a74c1ec58899c9a9999e3f90c2eaa6322aa674ff47c93aa4536f5ba69180c56efa1044b923cb5531ac41c8fef333fe81d810ef0f6334368fa6aebae41dc0e90353a7e93d7d2e9fbb732ea4aeaa63ca078aa97537ad1f54839344fb1fcae2b86996db5596ecb2f87af4814d926977f9ccf1556bcfb41d5556a890a727b0be53440d09d3a2b3858bc73ec114d4578f2e1465f5f16df416a89da0ac95e9a5d5d175e49d3019d4a3bf9a6eb085d69788b2cce6d96ae4fb2dab17694da668f5ee7e34ea3e03694d3ecd1f32bedfcd111698ede6bd01ff1965d9e4d0f092072aa5a6f34d1b0738c977576b866f87e22b92d1fd4c8cce039a48d4f5e889bd4c1c9760f1bf1d6e3f915a6abafaa4cf31a59fe28b1caf5f37adcdf2599e5565bb436bdd5))
(br 126
(pk 6 26 0x16cbba9f62fb7f6a806eb060eb7698ccff57106aeff0f492ca325cafa4363fd5c5f738881c8d4714cee357cc66f9ec6e6f)
(br 170
(br 120
(pk 8 21 0x1256545358b5ea54568f09c4be563b786f4bd93f804ede765379e928e7e378cfdbcd16fb1c49645649312ae15c248bc7c50b20e462f8eed2a21b37c7c2be28b88530d23c3303d89d603b8458d99b5231cc546979d692072d2a6d724a8a3e0945929199597bc3b325741ac98f0d47c1e6db37292f0acebdeb47c1f345d5479893174b19d726ca2432d0b486d365e5073cc52f132ab88dbc4fcefa37995c69a3432ccd8f08dbd76385345c078397cc6cf)
(br 180
(pk 9 28 0xcdd4ade6b239468fe3704ce7ff9ffe6cb08a30c90c95708b3f31a5c66e749c52d2488dae035e281d9f87b7fb10885fc88d75211c8a2c9706762422195d2f36597ab41ad1972a6de079ce972f4ff111983979abe92b1be715525c40edd46b0bd1a1b21de22b69aa5bdbe0655cade639337cb56b97f78b155324cca497f9183c6b32c9338fae9f9d7212d5c966548387e925cac38acfc6eff17d24c8d9ccf1d75719faf9bfcaee77522d3e89e3307e3867a4446719bfcebbf889e7a4ac2bfad083cd5c6b4e51a5637e3908890fc61dbf5b7f344271bd9c840e331590e2f3cc679f8332d432e214a96d21d9f8c7dfc1e9266636d319eff1b8bee324e1b2103d882266afb7c192b0eecec567e9758acc3b588867d4bb4d24cbd6fa90c9e4c85fecfccf39ee749333835b7f162e2b8e7113cc5c6649d24aede9749333f6791de9a226b23d6ba7d7890e70a4b3f58a5d66d305f1484338b08a9832cf52d7131c2e2690b84fa92ab166b89d95f63f535e171cb0778e1e036c23afbfb7de696f91a6c65dbcb349323d291716897206b32693357e3cb4ce984cb248b23d9e975708dbc657fa16533242aea35a93789a29279f8d3292c9f51ef21d9f95562c7c503)
(pk 8 24 0xdc8c5ace71cdc72bb4cbfaf52a2b78aa55f4153199ffc6ff3478ebb3bcd341cff2d5484e38bcc8d1e6fca2a98eafb78789aa284032bb7fc513435e57843f17cdb485d73cee4670f3fc0a9f0e9f9350a8c7ffb138e5dd131abe38899fe67217ac1e8f8ee1f8657bce786b17cce65b3ce7588cbfcdc37af90cd136cf9ae46567699ecdfdc2ad3595110e2ae436f307838cb67ee8aa9699da6c52b999e671e5ae44c5c38827f0f0d11f03718ac03570727fca9244c6f2bb1e692a0e57a0542baaad7f585713a110c2bd7999aeaea7b4c8552972986ec952cfd2e3799fa5c4f8e018dbd6ffb12cf8837d9afb3f34d5446f5e4728c2f34d16cb972cfcf93d6ae2d7fefe2cade75123e57d4562923184565fc1c0326eff8a86e9)))
(br 169
(br 146
(pk 8 24 0x8716574d32e0f7386b4267a0c8a0856fe83885a4ae13ea7ed49d72caa01ff4cf53006ead531fe90e46172e9dbb41da1a2fadda4b45b59fda328bed53458b13d7ded469f60e3ede62e79f51688f0f32d8e9ff349100d1e01baff88990461f953e8e2b90b80c5f2887e1305ffc51ea7fbebae4db2c054f6ddf1dc9fac51a75b498e1e461083bcdc7249cb3558f7a523fa34a3d15b889e6fb2bfe9a46467f5633b4c7559308191794fb2ff24b7319d6c41e86baee89277e9a7fdda59889989)
(pk 9 31 0x652f46d6fe6788956ce13ab94d52d264e514d53ea6b494dd7ab996a42936c12fb7e977d62884e98cf33a1a14bf5da432a945a6b334c7d6e09cfcd2366fe67a1cd3625903b9dd279fe85206bd584fb78adc4f47cb12cd6147c6d0a50d7e476b75d15c27d376824fe5331603830de383f892ce5c833aa1d0d03c47da55e97ea5d9fac524b94598f6b8934db97aff6731f54372a0a26785d1bda5a1fae4c69233122fa6aff04993390c7b6d9a6ba495ea7705cce51130f5b1d2e33dd7b7f120baccc5ba8da9ab3fa33cce929b19c4d3520d654d5c53d33f6c4139fa54868a0719472665985f92feab0784e7de925c38d969ea7f98cf78273e401d4575a20d651573d6e719b86c58889eb219b1898ba970d4b39f845a59f8be1992b8e07912cc065134495cfcb7fd292dcaebfa612aca32468a5ed73fd1616e5e733c977f9453a031ef4a4d163a1acfddf2cc448d9c46079473f3f98e6513d8b97693edfe0e249d3489acecc1292ff62dce4333d1e9a33591183194499c44861722ca66796824cda436d79e52eba2ea6731ec47f468ee7d9d6d20e4380faa338c96b18b66fea1))
(pk 0 0 0x0))))))))
(br 162
(br 179
(br 132
(pk 9 26 0x4d71c4a3d846ae54bf92aa24fb7e5532cd7fcc76f3c57675f34774bd7d2890de6ca233722c0a4c394a2472a6f318b45edc4a2551dfcff272a25d0bc86b31e2d12a852ca0a7f08e453e3a5b934eaf6c9f85c6eb594ff0f22cde1de31184b06ab31bccff5b961bd6cfb0c5f191569b22dfe55cd4a8751ef14fb29762f82fcfcbc650bad16f187ed558425fe6e3314518b48d864faca1824c30faf9946e2f97bc3dd7378eef3138892b74a26bddf0fce1da6837983d34a6ca145b2f028e9762d4306eb4a243af8369bd6cf8d79b6b4d610785e7b9bc771d916bea5e1d2ed5f12cf23c64cb1916e8e5e22fcc470bca65f09764d173bfb35f49a05f2f7d6ecbab2af8c0ab45a1dc9c9be22af29457d4784baef1799563acf130a35db5615f4cc32c7da1b91a553e7887adc46deae4c4f09e769f4648b09e7bbc5066bd5213cab9f5841e3aeb8be3b2359051938cbb4fb549f9798c5f195a24ba02c27ac224f1256f03ef783a7c88d5614f5e27a2cbe96cfa28769fdd18dc60f63bccab3b17daa378bbfd345a64ab650a1947d455851dc8c869f5108a7c9f430bbfc14ccb255bf67)
(br 186
(br 83
(pk 8 26 0x1ad6d493171097acff4aa7bf637eeb4d8abf3d64aff61b29be40405edd5f5fad1b84c3f33c9383c3af601091b798de29febb77ec1361a6a4a6f96fe8702c781ef32debe5f2dd5f04d9d1ef36e8b8afcc32566ba48d7a51db17698944c27fcde92388be050f12f693f0eabe33548160b99d6443137b6b4ddaba53c0f4bce253c3395ff192f2585c3f6984d94cf2c8eb6d27cc325b283c6ee7254947aa426cb19fce931866bfaffbc62b2bae7b16c7875a61f89f33430ef2c1725ff84dce0e8102eb5daff67ada29)
(br 61
(pk 7 19 0x63998ca349609b3929367c6e0a535c0eb792878de93934b4c7618debe3db4dba9f19049b3abe5a26ba538d449acfca33c667eebf0b186656727fd619f8ccc33fd874c59779ce3514d25052cf3c20f4b05ef5d3c9ad10a09ac8df8e69a7d87520666b8ffe7ad5205fd8fef333c858ee287f194d2fd2c9)
(br 50
(pk 8 25 0x2882aa8ad0a0f3b12a181409ecd797d3d886944d0d0fc5a6d076a2c72522890ee0acf19e7c0bad4933c3a13960bf6b4c327b1b5da9f25430b4ca7acd936ecd048b51e0f3b2576b4c3f4b24a89a7da455917e6aeb9ec242e6f33c195aed0bd59367c9a17fd9d70f028e9fe864e536be4d491310c7e0fc8d5a2fabe1d4b144450eb16dea790ebf3dd3a0e4959f5492cb17d355f3386a8395a76cb35e8687eed31ca6b4c28b4138a674d0698e178a335014a01254301b3e79a163332c787e431b403344d27)
(br 183
(pk 3 3 0x1940d0526e13)
(br 39
(pk 8 23 0xb4431bafd2ea8147425d50eb3cede749076be75e25b219afaa25325defe25590e4ca0f05fd9a621a575c27fced4d9524b9c9646950e99e97b6d3fd1a496d1c4bb21d58be4ad7c960dd272e9763ba93673af12afe056f25495124a9acf328f909de13da68c8781e3ff3964bb16ff8be9bfb03d345f78474ec512512df83dfb30c46107e502cbc138b51d648706b4f8c339ce6d4e834455fd971b4c2d439ad792f157db3414d9099f1860ff9cbb17d2f57cf6cce9a4313)
(pk 9 24 0x10cf3092510d6b3997fe16e2c919cb6bed319cccca8dc75f9db02c2f2ede61d678675d886cf014fc665a322fbc207d7c37ff128532519c62d6f0e99e0f3c28d4f7f9ec66e7698507f5a2da4dce0f1699866c31d733943b96a59ec2fbd6e595ff0876d169c413ac8482b2d1d58a79299129bac939a4e68674d32264d2af74b57d1baf9e4dcb1b8b9e16bcef9377cfae0e43f094f9e14db5a6ed4b0ce165e2d33b2bb5a67101e5d0a7c993f464d33b9cc92f13195687e469a32f3ff32c93fc1e9a45af815ce76cd42ce7320e5fe923ae5f4627e1966b98ad17ed5f7fad174cf258be323b3082e0be1437e32edba3bad03262ff931c45f75d8b6705fcce7322d1dd35c1fd68679c24f77850bc52be75c29ee0f79bc21c85f02e592628ce58b52f57d25e6667999ccf49ff03c926e2fabeab32ff81e6518ce9219e7131b6a48ff32956549cd3b0d7))))))
(br 87
(br 231
(pk 8 23 0x3bef0afbef8ed499b69df7a6cc32547facf9e273eb2ea7e5bc2c8392bf3873d6b320d6e6f1beff1c47f134d5459efbc08931298bb71970659b4c5c48be24d44cf157c7f7fa4a7d2cdfb198292bd96f2921bc32dc47f1552cbc492aaeb8f68b25bf316639d99d069263e992ac89efdaa408aac320d64269aed1986b26d0d252298694aa67da2630c685ffa688936bb9310735e71c49b2f2fb1a8f2ec6e052e8e8556daeb86b5fa7ccc9f44c26db92966ebc1b16bf229edb39969f5d726f6b9c8e044d834684d29652cc3f5f974aa032419d909cfef679f76949cd2512b2c926df924dc9a33133b40ab72c7b645bd6d)
(br 222
(pk 8 21 0x13ebdb4d3f1aa6b4d864dc1b165b96ec69473a5c9c41878ebfefab3b1662ece58b9a9d74ff0cab94845370346d69b2c26c77ef25249a7e73e22aedcc30ba6b17fb04cab37bf0b3926d330d7e1da0c4f053ddb876945d6886d178bb3ec5bc50e69ac243aa96e13d392ca1d0724c5c5a67b228b3f358ec75d17c58b11ce39d7fd8906e1259bc23ba7de619367768cc934d055f9558e3a7af4933aece042723bb72cdfb70df6f5e5d1ed15bf8da7af83164493c6bc9295862cd1ca7caa3cf05ead0e19d66046b)
(br 240
(pk 8 19 0x164c76b263bab0ed2c8a7eff5e47b452fef0aceed493c9bd7abe33630ce96498451afc4abe18179152a4ac2e1bb5e29b3e1293c4cfdeaf8ccaf8cd6a39bbbe33a586eb47765a69060bd2bc564e7c33a56bcca4a7119c1e619993e262be76ff4719e492feda4c31859b44ede297c23384413e49b3d26134da908a97864b11566b26ef88be2257712d1e92f08cd2f3b6cc8602b3990cf2c4b3719c662604e6e450bc86bb88bff227888b118362cffb70d73eedeb865240bda3304c7e4bd9c139f5d)
(pk 9 23 0x279c5d64b2ce7b69f219968b25e267399ef8ce4ff7c886d2759d680f251ffcfc51e03f2702d59af69918445c736d099e31e75d167bd7c833d8b52a6a0233344a7992f39549a850d69f2ded13e0f6703ebe6bc9f5a0d69b19769e334f15996e14aabf658e8688f724fbe2e202555f9690e6662c5f97c043a33ef9df4a9d1658b41bae5ff102f688b346d6990ede78829e2ceba55aac162e368b51675fcd7731e5e027b17d672d0bc932bf1e096da02b38fc0bf3899ceba33a188e6f479939f2c97993914cfb537862acabe18e1dbc29df9a4dbf3be5f78a3e4aca3c5a2f56cb2ec13e657f295f6da3ae17fd24b3340a944be12e8ab4afde55f5e4796fce8e0badc4cb763bfc04772e84d25964f1682f569a66254d07a932ea4957d757cdec316bfd35699b6a936517c8b46874559bbbe2d1736d65af8cc332affcee73c78b50c4b961fc3d2f494b10e4ab7288740d2766a6f3d7e2dd12f166feebce404ba6e975d74e5ed88a021ad392786f7e1913673b))))
(br 78
(br 231
(pk 9 28 0x67809ed98632ab11463f969659d359659330cc9a1f1e238981d839f19d29348c668f3af1fdb9ae9ae4d1991c2c23370ea3c94267bf10ceafa69553f78a8f1cbcdfe139ae6e13ef9eb4d974ab3b0e9d7136f9e1e7af49daa1bf1d546f4a47cf83a238f116bf0b04d5f2a9bc055237cfa7ef112626c9f5933c0f55f11df834fc9a8a5d156740d66e01b2d98c96a7d6a9d965ce9ae185e193b7b08ebecae1a7ea407bdadc666753dd72e996ab93879a343d2967bcd6ab654a23898839f2565a7d1ec4dce4d7516880e47f27c7553c72cb191b81db78e59c95aa02f37fb183a33994673ede4aff05cdc338f3fe6866265583c5a8ef6657f9e2673b3875f519e285a88aa1d7848e041765916330983a1e63e7328efa168c74cbfe0f27cfe16defcb0fc8f2d5ff393f34b2f659b3d6d)
(pk 8 21 0x7b254ab064ad520d1403770b8dabb6b4deda618e1c1a9e450bdb9657459d8c2bb80965750e2392c712519cfa3fc04eb879eec91f34ce2a8d6cf2fb3936512d19e7703f1cbfb719d548d5b42dbe243ff88e169497a6a3e727990c2acb013d93f5ac665a69866733076be09671014d46f6d3db661717c649b5f19eafa6936efb2f38f9e63849a31bc95cfe22f88a179ad9b38bb7ff98cec66e767f8893ecd133cc11b21f9959de66187833471370c4b346742d5f19a33864613cb0571f32cbaf1ed66554d0f2d3299d6d77cfde233d87b87166cd719c8c390eb3caf9276a91b868f0cc4cb4cf4d79826ce65f7d3f2bf522f25e6f30d1a84c6d0de6b168f7b6bd622ff88a8355186ba41a898ccf9f))
(br 69
(br 222
(pk 8 31 0x1e213591e2f4a4fb21caa32c4d7e2bba4e05a90df5c57c5e0e4fb0d8ededacaa6b21d53498ebfacaa75dd7d84557cf15455023694da63e5fbcf6b222c777de7da9ad52293c57483a7b1757e224c5a4e7aea4d715dc6d12e0dedadd69a7d1eba91385e75e7cc77cf15724ec231e593f4f077d70a53d544b9a974b24722902835897b165ed3eb08da06aee3b6eb4c8f02834d35c49fa78525d2ab3e5433fc475f6436a79ec274f9e22435aa78e4dcd775caa4d831dd3ea961906259b8085ce777decc7339923fb405a7cd06f564417593bf1e70e13a6976ab788bc5a33f5ceb9108a3050b3ebb26279153e9af0346b3dc4accab154454f1b9fe2f8e618267cca61a33285ebe03fb)
(pk 9 21 0x339753a339bccf63d9035cab1448f3d44c7057fa4e7f17dc7216caf39ff25e27f9986f1262f9f3dc735f02976cf3af551fbcfea78bb960c26298af121c93072ab2599a7b09ca2d13143456bf79183e554f0e40aa7b0c0e4cb5a0395adb4aa2d2ec2e8f07baf0be672ec3be547aad18b42fce9a2a8393162727e6465d26739b95417be4ad3fd619c5d96053304c183ddf12d186fce7da3cbb1ec520bcd6e9e6b7399008ccd5662bfeb4d33bcc7719f283aff5b7cf84e344eda6a9ad1a2fb2b3c46bbd614f5c9302d3cca9f47b1d74129f3af3be4d9f3f99613293bf5f09c9f70e70ea4673b67c3c5125f899632ad0a671dcba772a3ccfe2df15358de839f4a475e8a5db2491d7fad861f3d2c17eb817b5e255f7ceb995261de58525d19f4f2ed662f3fc8c37321fb9cbb31c3c5f31d67b4cb3e9658c273be453ffb))
(pk 9 25 0xe71ec64c66023ba3d961751cbb1dd35df3ce73a886624945cefff817e7f087f2f8b556f092a7d77c6e0f32fffae1edd5a5ece3c22f9dd2f2c31e9aab0eda2e4cb5185df7e48128c5d8c796b45f08cbb83e701a39ac8552f170635bfe97bbe5d8cb5a2f939fe6741bbe5d83c2773ecca7929762d1d7fbd89b7fc94b39c4c7e8cbeab06b220897e3cbb8e949f7c553db149d786104ca40d68c3f8a4aa3bb735d761ed8d62e57db686d088b976662ac28eeeb976b4af95614c86f0a511923a78293efd94697b4d93bc4ef998be1755f6996ef8cc8cc3769764b920511130bb46a78cd564797644c32891675cbeca139f11ecf378be92949769f1973bc4054b479445f3d7e2b700ca4b524653e8c2694335e504d26327cf6ea7cdb54f75ccb0623679159c51234bc97878ee238f23f2c5adb48f4a6188cbb1b874a2d98096b3c0e593a52459db26cbb46b283d1e1d238ee2e116c82b1c37ef8be948cf1b8bb39c3328dd5f26cc378415bd9636de75592e48255d896159e1d4919cc91e4be723d3c42c5d1eef83ccc67133b169768f19c2b2c26efbae2f8b5c39ce1ec671))))))
(br 161
(br 115
(pk 8 29 0x4f8094d341c8b2adaf0bb1cb5edcc6b9da165990e02bb9ed69cf0d152bba6c8a635b9127c9f384d10ba498d6baf0454c3c23a675d94712ed0b37cf67599e9286a341e1738c8aacc66fdd0fe2d072f836c737adda7aa4d16cf952c7027ba4aac4e088bc4c3f156e35dcebcbd68c84e868272991098eda5eb76700d517555f3964cb4eb31d49c62275faaeee70229956b67d35a614511bca6dd9f2c534c80dab2a4bed30787ffa14d692c05ce226670cb5356113ea6512d97aee3b4c2d30121a3)
(br 187
(pk 9 32 0xab2394f8c4341aa959302cd3452965afccf1c5564d920555a0d9c2647df9785bb87e8d1e1d0d0799cbaff1cd62fac552ca9484c533b99e37dfa4aad8c868a62954cf8a6c7b724ee9534f6a925dba6016994cd3b269a8302f64c4f01a7867b541b0558b5f964d8b5f89fbab74ff503d0d1a78e077399c274e89e1ac7716c90da0c8fa88b6c44dd59a6ab436a805a247d476c1ee8a76ebb9d67d2937a4e1d71cf6f35845f32eb9619a6f8c775fa9d669bfba4e86a71df9e6de71e98640dadea27a99fe6729b1937be1965ddc71ad4b05f926fb4d56712ee418e2a28c2f9057ab3c3382fd774c61e3d8980a0709cbb5abf37cb5cffefcd318be558e24b923389b4d6d118be676e2858a20e0f5584d0cec7fe58b4ede66eb38768c237fa98eedc43f33f7c539f31c1e9fc9ced4d995bfbfca24da7c1cefd48b58cffabfd)
(br 91
(pk 9 35 0x36baa351ef3848a6fafab17185c0d375d7ccddbb9d54d3ad37f8e1222e97c9a1da6aaf1ce71788eee22d4c5d925597cc79675c5d62cc269d3c2956f601ed7135550d78e9f5ebcf604b134c2b7806e38ee3e038f606e3c3445ba91468e9ac47bd7724b78993085d3453b30f0c0d699ec6383bfd44984f904fbe459a6aa6f31d4805e653098289ce375548cc0e22dbf3e1bfa8c56fd53ad26b11445e0ec4f2da61b23eba1a2236baa41c0779a196bf18768b2c435a3e5d1dc3462f537ca1a17a3ea93daa80f24c69ba839bffa011390651589eeac6f975348a839f3ed91f7db22ce1d4a88f7b168684e70d54a99f27eac8a9da79aa0da89ed3a8f9bc1427771bd8ad33d9454f1be3e1393f0d22dfea7bf8366f1bc0b7417fa9eda6a7bd7b2ccd77e90c0768a8bfcc69f6780e2e21ac5d20d0dc523ede03fee39fac504dbc0e93877df0ab8baabba7c5f0f08c2eb7dfac51c470f06c584e9af0d561de9e3817be1c63e431efa9bb521db798c266387cee84cf7aa2dbb8df9fb71e6322d45bf7a5263813ac26ed738a2443bb3c1c137b87e09e5bfd2466469a5dccf7b3aa6c7cdeabbf)
(pk 7 30 0x14ad18f8e7c8dce923ec33e37eedc3c2f04f610106a7ba4aac0b31f14769abb9dba6638c7ba536f21b527537967bf9c73e47d52ab75a7855f944ff38e4ea3b4ea8915bf84e631bf15357731f4d4f4342a7d7e7f1356e648b116ce22e754838c786bab2c65fe511441c2f4921bcebb8bb9f08df83fffcd17c4c288455a0e06adc4436d3738cc26a9c7688ce3eedc8cdecf))))
(br 146
(br 123
(pk 8 30 0x1ef79a185448b21de2b133d7eb2b74f8cc978df7b6977df7f87f64dda8d559df55afbc5fb24612e995df6da4bd27086a23b635ec48a5f86f4c37fbeb0b4d8e04bf6bc3b869960bc30ed6494bfaaccf13876b3e228995bc8c2454bc1b124a5a24396f2a4bd2758466539f1eda3d7df9f034f6c7735e3687e652fac2ff192351209e19ebf132efd448a65d31dea86f4ab2689f61b35eb742d0d09c876abc53e1e8c0bb3)
(br 169
(pk 8 27 0x1edacf6f4a9952c8a18dfa1452f104df996a44b5508df67f03b952abc436a969ba996934b6885bfe46e721a0c2226199f207b711f4b3af13c0eb09663f8b8975faf5b7f58a1cca04594a9a209c6b9506bb30d18c76b69d79f58b419d74506bdcd72aac4486c5b6dd7ea90ec52d301da6b154a18245a7178a49b4f541287052ba0c8991b553eb78b48cd3298b4ec292eb8794e1dbaa46bd8c1f998450e698b80f7e0fdbff71c1ab677f34f1c36b770c8613cae74f954fb51)
(pk 9 23 0xc82adc703bbe3707b2c92055a96337f98e63b7a3328cec4afaa8b45f07bec1273b7b3c0a5bd0e12b7ac2e338c1a957e910ccb207c72a99e22d7c6eff25b701cde57edd4f6592919a7fee7a90979d7e4312fc70705c4ce73329e3f29e71b79108d88668ca9ff0df6f925f9bd526376ac3a654886ded3af8943b6f14f5b7e63e981aff57d9e04b700efb9796feb53c454a21da26bc4a267eb3d61768eda9b33e7fa1659aad96ed53dce4a5a4617091bcece3f305cc77e7da4ac92d6fe22c834fd086534e8a6c88fb528864424e37f9b9ce952f874e71fc2e1d231285f305e7fa51312bf4b3fecf1654f17c8cb52c901a43927584d10da546f63ac9a27f53cc7ff7d9e625ff053efa8cf137ffa659b73fced7f8ee4fbfd1fe9dfe705efc2673bb4e2c9c9505a480a5bd5249c37bfa0da6b10e849a24ae7ea2517d52137fdb80b09e19ce59bfd6fc794ea754ed9116aa7d4f9650ceb8bccaff130dd183706992dec209a2cea2447a6234f96568884936db42f919ed6177c8b699af0fdfe32190bfb5f51)))
(br 137
(pk 9 30 0x18ccd6e38a281e86373db7853e5a456118f8abbba829edc62697846ace1169916ecc0fb176311c529f38b5cfda6e949e2cd0b466c6434f9ee1b37bb535cedf2dc1c6f3f82225a238c640ef74d7fa88768c1a28a1ddf9dac56fc720c556f37daa63053e43b37f19c6443fe6bdc0e37f38f7adc9a5affe34aa88de869f3b4debf078be6362a7c8a86d92fca22ab14eeee2a9dade37efc52052a2bbacc37baf3859d96990c6ffe330384e4591425fbcaa09c6f55534f8a231dbe3f8a7193ede44c537e1bbf8f332d1a69678e859d783dce131bc28be9cb54d14f8bc6eb7b146f28148cde1b526eb844cdfe0d83964378ab107bc552046526eeaeede07098a76446caf72ee270dea6871bf16d316888b877e2378d8a9e343595a63b750d812a50ca9598ea5dedc1c6da3a8fb1ca99501c6b5587e039115377552ac293a0a8c2226015584fae739184d061facae86ce7112f7d591ac486cade2312a2219c6a275c8a858cc0e0f6aa5486442d6f41a16138cd2bd594178d8de2637a338ec2869a33f5f)
(br 166
(pk 0 0 0x0)
(br 158
(pk 9 26 0xe9feea149396330aaa3ce7fe290cdfd1886de37515ae9d698d112dd43427038ccec05f2aa29395628f3a6bb5ba0722dfa430787757288d52370b8ccabffb10d1235883cbbca05ed0380b94d19aff0eb3de23f4075153dba67afc1cb8da36e0b8f341cd55e5154c848eb8565e702bff8cb286233aa1afd0178a1562e199ef135eab4d19f69c64d095fbcc5d52437f9b83f85219979dfea90700467a9b785c3cff34dd4de1552ab3fcdc330d09dd0a7948c76f10ef16df1cbb86e8c173233219666966a49a050d12f73a8af784baecabe83b2731c0aa29b1ec2451b2c5a5549916332ea75e2b30cee84f5f02aa5646e97b2cbb4698f955f5890de259afc5f798cdfec601ac55f84eb735e45aacc6b10e99198cb6294c870d6036464d55f8969859cac519848fede9502ff8a2b33b0f7a4e1dafc4e04ea84ebfe1a33765277d0db337c6f9f80fe73ff2a5e074957cc6be89906bf1bfa8a2ab3ed7e138dfd4aa07b241ea86ec6b09663f4284ebfc50095f07f11bdaa1e3f2144c09fc448b352135d3a9944aa52953cde708f90790ec5bc4fb57d7e3331b1dc613db9f9584abc5dd3141aec8ddaa6f84ce80f477767)
(br 86
(pk 0 0 0x0)
(br 170
(br 175
(pk 8 23 0x14fbe13eeed30862f33d274a21d91ececeb82c7b251370c47effa876b5f1d534f1e7d929fd4b34986b58876559519f8a2ab78dfc69f4ea27aca0d52759f5284f05e49dbd4f1db86688a4a79bd2ab5d625ae2f17c743b128a51637afcaab24a9577c4f59313ca29e768faa4290bd77f126a2e21acdfc5233b78762671c7c149a76b8bcf0cfa37a30c9bfa833d73aea616be32cec9276d52b10d99e1f92bc5a68cea93b866592a6cff75cdf3f)
(br 119
(pk 8 22 0xcb2ee1fd9c5f0773888bb4659cfccfcdc05f659f8be97ac24764d290b115726f117c8d398f31e698e78b1c5e5a12376998e760a7a849d1f65e519317de68d43b9f9ec46ed77cbb17cb6cd6f32ba82e769c8bee1850286e654aceb1632c37e985da0f1ef47dfbca78ecfde222acb7b4cb3d534cb499d7219bec4b11bc532d8b218f93cf739ed1e2274555e6f5a682c25655ae70787e221e2950d1bfc5b6c4cbcfc4aed0ac569907340b598de2d0db39a25309da60a439435075f)
(br 112
(pk 8 22 0x1df0f4367e0bd2721ccfd8cc5f1bbe54f6f5dc8a37f0d067e44e0893fc4378361f95198b32f5cec6f67e3b5dc2753ded8dfd453cdd8b37d6112b78ecb38e3b936ee12cbc9e0ea30891f5c7537cfceb98f64489b2f1113bf1edbaeb263cbcc72207a1af7ac2254532928a4cfd188c16b30df943a1fbbe21a71584c8eb86bcad16cdcef37f889950c3b788521b750f00ab2d9be78d605ebe7e0504ba879b692778a3c5)
(pk 9 31 0x2daf9d65b5da2dff71ba20ec79fe1e131bfcddf2bec66599886eb8fc324a85e704e5dd4d3098b1313c2468d94189277e27a0c25351b6992704a6169a6a940e83ad70d6b124ef58d1950509035a6dfca6553b39d6647a6a2c469a9c9a20dc7d1e1e21866f3097f92a3f7e69827cdbc475209cfa2553dd7745529a86cdfd46fb105ed3598e1b7bbe978f784ecb7ef34552552cd6492677c619458654f2183b5a0e92330fdda7692a386bbf2f3d9d6a7966eabf64e034767724ef369b66e3218d346655f70c9b318264bfc6f5a21cc209458df3f1f9c570c59a2b167b7185e14baa9e4d4b078f94293432ab4cafb7a1bf912faf31c6fd93279c2ab310f735886f84944ff13c58e0a8c371a921ca613929ff7e292f7bc45e75d5fef954af82c6f328311bc57f0d00e874f29eb3f5857d8f8dfe4fab37848ec209e94d319b7a4e79826654d92778b7f86e291))))
(pk 9 29 0x15209d64cf4791c88b2dbe32f349072dcf6719dcfa22c4ce31dcd42189c7c478ee42acb4d23a78e8296fbf0c8507107ddca130b7da246dd196982a684de27f21c1da58b74d7b197e477099cede3891dfa4b4c4bdd4a3799e3b6a90eff37de2b721878de1da99bfd490ebe0d94c6e8383d4f33c271f21b4919ac84c8dbe0b12876aa631b8478c276e8fe137f8de3b232e84e130da553ed7de286966437d81dafdc37854cb58b2cda6f16aa31be7e4bc09f0c5a977ec5974f26bde25466eacd48de35924c9e6e972631a1c9ae05b38871f6588788adc0f1ad7ea970a84cc7642703954d3869a38a7f876430da556e3222cb0b83bccce92efa6868a7277643b6f07167bfc6428ba05dff8c07119c443f1591ba6936670ee7883f188fbe71c938d1eb74d590a71bc7fc47dbc7e7545e5513c36dd1541cb2ce37d3c2fcabfd0b5b8ebcabe223177f324ed289a8678b2f1898598d82c5921bc4f1135b90bd51489e338c829d9aa0e0ef55661d96d54b716eb551f5b95414fb9500778a1a6ae314a7d13cd1058aab71baf8efdf4f6d98c824e7bd19ed288c6f32b5c6ff26c077ebdc63717cceeb92722cf3ceed33dbf2950f3f51)))))))))
(br 164
(pk 0 0 0x0)
(br 180
(br 158
(br 166
(pk 8 37 0x5cdb9161a6e57dbd6ae542cb16305349dc6ff7d1e661bf96499474a94b834d2d103bfde625f6e985d4bab0a3195bdb634db97256ae39ffb1272bfc5606a888fc449035bcae517982bfc8eac2a5fb7a17e53f46ae523929b8ce117f4b7876c42b922ebacd7916388df3f319a4d256869765c3af62eba40c5c99a48534b444697974db48b01ab8b7d206d5bf623517896e6fa4a3c7139efd875565ba890ef158d7cca516dbcc0ef6c36c2b3c11dbba9948b2e94c053a8f6fef3034aede0567bc40e6ec9b9ed0ccb7ca85a1a0319303bcdfeab288993f3cd2f2f7a95c270567)
(br 172
(pk 8 31 0x2a447a4b959fd37cccf6c0ad712e6be2fa49974db34991fc6e2a9756e8f298e8731c8cbb17d0d1fc6e326fa49df8df02d4976378f0dcb76f22d5c466557f48dc14ae3a4a83895ed0f7b3f460751095b90bc334795c6d3e6231bc8cba159e25c7f5192548cf51ff0db48b3206edeb7325d034efd495de63370dfa69b207b93cd9e23fd81866973ae5c83c1c5d7e9989f8e23bfcca8c87dfc519238752066919fec6bdd74935c47f1b9b68f3f728cb792466ae67e5806eba4980acb75c34bd96e37e9b646b8ddfe232791cdf4fc76ac9be471add769e7)
(pk 9 28 0xebb8543ae7a9054e5d43499bae0f79bfc14b8b9f2962d71328348cc74fcbd92654a1c6f5731caa273affb11b3c17f1193a14bc64148dbace2175c7f1b8be5ebdb052a875fb03af7bfc07a3339942c322711f38cecf38646a9f12a4ae5547d24148d0e3584f3795f4c32b300adecfcdb40e1acb8874ff337993f0ccae2e0d7ce67962ce4a45e37a1dfb15fc4570d6cfc2fa4c68a13d667c930359933d662ab7d1f2b06e65ff9e7e5798cfda6499993f33d2f7387467a30cc859c47da2f4af4efc651bab32ccae992bee5479ec0d589f66d8386fc9131be8d71c996bafe5cafbd2f22d561d2b8fe1fcdf5cb38c9d9c655643bc4fb385a4ae67e7ff305d9616617ae574bc3fd5abecf0648fc96f8fe3bb1d1eb10e995d1f33cd7f02cbcf3459e6cf558155fb4fdbcd1ea92565c67b6d2a85ebf7881ab70cab8df92a4c3a673b4df4faf10bd25e6ea75323590f38e715ccf53d772cfcdb166955baa43a17d2679b859aff2886dd06a9597880d56653765806bdb435c934abf283238fed332ea191ff9d0b463aa3e325fd24ae79e9f56be9232aec413ca37c65d4aa8f2b255648de23fdf817d2cb5fb29b697f15f0c70f999e6567ff51)))
(br 157
(br 169
(pk 8 25 0x10d58b7f01814c63f7d958b3ac99d9ce26e8885af43aae6933e502c3485626622da795a2dd33ba24521de24fcc724cad3da2aa4838cba489520babc7886ab8786eb38b88bb40e9f49686bec388167f34c1716a5ab9f66922920b8fd62696308f7c0b9160631854d682a42671133fe1c42dff5733b3c22c5b28451d2a5942689156255fd15d440f2c83d9b1ef2ad5c281ece1d3ad7a2d2880aaf4cfd1168470bfebd354f7944ab572cd4e5147f4cdbfec5e22b99d14576306765fe0733ac4885157768bb257a1d66e3c1d28aad9b78bb7f6190b8b381971f655b448a82a9ca3eb0955eb6fe25e2eabcd8c5e6cee01c95499b9719ad473f)
(pk 8 24 0x1dd0d67078d99fb2d0d6569b9cb52894a54acb8b3ffe2460aec51e0bc5646952a6ff7a478795fb225bf31877156c73f37f33ce43bc7c1b68b7c97196531e9c9be9557cb13b37c9a2cfc0c53592d35bedb9d2e97bbe728df4836b4f3cce46650347c6743837e24fe480d2f42f4aaf90e8403403ece5034276882fdfc6c7bd3e8ec06b11714bfac8688e4566723423b01a0c68bf780cc885c20b99c2f434ee15d919e5c693395c91a23a15a4a3c172203b0ab8365ea52b814c93f0e97ab5ce47da6523c6882c299ce1327422befe05388841dfebf23588852b3f06acf))
(br 166
(br 137
(pk 6 19 0x1af51aff5cdb79974948423fe46b1658a3f9e5d9af76e927e15f482abeab1122f7cd20e67)
(br 126
(pk 6 18 0x5937182f97a5cb0f0c88be5d7696ae48c9596de5cc911e9018ac5ca2b165d59309cd71ea256bc8b)
(br 132
(pk 8 30 0x33baebfbabbedf674fafc9bef2b9ae31848d713d2e5d559d458d7c66cfd19b65f791675b976aac8d78d4f5a2bd7b78b6a4e351162eade979dceb24c5701ac44597344585bcaf64c67f88aea31e1cf1cfeade5132633f7982aac475f338c9bd7915cf76b8c0e2b33e5225e8f55b9e234bc9e6db4e2c2b0d40e2efc6ad23bb855309e26feb994078b16f1ab1657332ea1655a8a32355a45a170c97914b7746fb3f11d896914db55a49bfca2ed03b86eb9652667f6ed353943a688dc9f95d0b479691fd72533f51659b65bcbc75edd2eca5fc2f42c9f9a2661d78ee75dba2c57b0867e64a851955ffcab23c516f94ac3bb2d56058e25f7a615e9b69b64583cbacfcd797697b3c4590bcc156125478388bed47)
(pk 9 40 0x161024732d165f7806b7deb41a4991ae0d5616ea1a6899f95e5497c522aad6f7267ea200805ed9bf723badd566df5109eb23224aff81c9cf65d59be01c79952857612f435088cf14957fa8897e5cfdda479c20e559455465519201888ac0994aec55591adc028e0d4c5a138cae5c4ef9beab496ebccfb10e7feb33f239197deab030ae49e30bce12ddfd6e0f00c8524b65cfb0cd273f73c9396098721d04db63d617c93db7984dba574a6bcbaed6f2ac452456021381c266f5ebb5e6fff12dc4d7238352146021b118345c4db235c47613d6e16ee7ecb2ebaede0bd6fc667f5623cbc022c9e7e661e5840436b7078050958dc23ac2970cdcfb71d32a500c8873ea63c6ff137f13318e7ff88544b439f7a9785eb0b2cc66581008d90e75bfc8e9592494b92fff8a0115f698a5107b1d267))))
(pk 9 27 0xcdfb330eca71c8d74b994668a3499dba9318db65481ed124e8fde8454b8531bec05a7e34a572adec45370cfe02c7e75c5c7749355f6b2c056e6bd3e8e21d27e322fac5686932326278b41e3f89e6df5cef85e3d64c0b32c2e382ed26dd58c6059a27d9945c7f36c7e653b329993f00b0a97fe3486bed0fc5f1936c9fefe0d5cab2686ad77de38e4fcfb3ac760f2e63c9611eb5d107bbf8e32faee56ebe885dcf0df6cfb31d4cc73b9d6ff0a2d1d070c8e7e95e969f6b707f380e75e039bad202c596dc7235d7b2e08a1728cd9ae4bf7c4b3de2f7281cb63e2f801536f481f1cb7fc5aff3f9f6695c82cca9fc9799a459ca3b62f1dc33db3189e19becd117c8a5936d0a17125b28b875e669070cde6327d914c65e83dc8df2e1ad0167f0302e25fd711ee4ebbac9638855ea344b1f8b7fe5d24c175cd89dbdf25c75290e2db73bcd9e55833a4d249eefb16fc8bac5e9011a65e0e5e61d1989eab35e2d031ac3fcfc1705cdb37417944b5b4fb33c33fe65328c82d7d1c4fb5582eb45de7016db0a75d560c854b9845b9f8dbf367))))
(br 158
(pk 7 21 0x4d9a0b6e9d29ba974d79bf94ccc755d9727e4d1d9914d5c47d4e1a32cd19b0c61ae58c2a996702d7cff37210c332d17357e6dacb1467191be502f6936e41c1d4bc6f9bbdafde66514b92f5d17c0e376e4294c2fba4cf2c01b299e7e659e2e7ff997560e92fca7199bbe9aff679f)
(pk 9 31 0x109180c85494ff4711cba6a1aeaed0ac5a8eed47bfc66cb1bc354d1b5be2dd1c35bb456ff339beba16e27b75e28f5d6f01abcf89f5bb4c2ebf6e8ac3a428e9a4aa8b1c35a5ec5110747c650616edd37da60ee1198a21da5e1383a69bd1f15bbe1faac97e91dceadd330577244d9867bb97946e99add3506ae00f7f2169a68072258a3877963b91fab708e15b505425dd1984e8362e392eaffe7696e5d9f65b4d19340db1d6dae869d63b87e71a2d1a2f8b40fa41fff9188dd5baf59988d2f387019660722c76d319138b60ce3abaf8037fc9f27f5f215ad311768cd06c6c3afbfeddfe8ebe92a6afcca03331bf9637b397d4506add0fcb7b9ed78b5097d9743437e7d744ffb416b7ccf3e5107418ceaeead347c2e236467237f929fe8e5703888ca0cdc21b72dd5c8e57dfe7934d15ba818a3565c839668f836642e83110a2b94c9f4277cad8e4d030b96ea211dfe473e67289a2a78ecafdf223ae93ed7817140e22ea328fb4d0e7b))))))))
(br 120
(br 161
(br 144
(br 166
(pk 8 27 0xab6fd93ea4ad9a54defc98775c49d1ac4eb2457c515edc46b988f6deacb37d8c3194c189cf52891ad486a79bd4e94928120c354d457279d6a430e4f532e87586b2df97afa6b072b7318c9e9ac6fb15f4c6d51895e0c072a6032921aeb351d78313cee4d49afdb5d3ad58621a8a79a95cdf2b70c168ccbb46f55a9f7729a1acba9a83513c0294ae13a9db336c56ab18c9973a92edf4182a9de6925b58462519d)
(br 162
(pk 7 16 0xcf236aaa8c9042f88a17f2d0e33b50bc0b49798a20fc7530f29e956b34ea6d4d4c7be9359e5f4e218c90a1db31af87f252c986b3157cea1e62f39be6f6311acb1b514626f55ac44b34a23bf18f663a8808eb236d58eaf9c3e36ce6bcd7d36d4e0e116678383513d8a1dc09bcae63bf)
(pk 9 27 0xcf08cdafb84e26b7ef5c9686d97cb73b1c7c999abe92f33ee8d4bac9b1c764b8169a93c65cbc344ba2a6af62509279735261a6d10fe625d2b18cb7b4bf393465ce2792edf1d89c288a6388b342a9ee730eb149b5c2f9544a6d5fbcd444d0f5f4cf36c4dfb8be6e428bebf2e6d4289b7cc27ad30e28cd54e37f9c1c25cb6f027855f525632efb9c3f5e4dae4c6f34d431438cad73786a0459769ae4aa514398cbfb55bfabeca156a4a19f9692ea631c9a1d2ab5cb69d692af98d9405495679e19a8532c1536b9029298d943c416f8d1280542d496a1ddd52abebea7292cb2f98729eeb8c77d49526fbbed9873799819cd785df1921d54ebcd793617a545f71abe4149b101bc7ebe641b2efcb578461d68c3d39f73ee93d7cccaeb168796abf9635f2e428c3b3ccb2d12e82926fa9d62afa351f7ded475f18b59e5cf9cd2c58e7866ad48233635c9abef0393265ccbc83cb53a28381)))
(br 153
(pk 9 31 0x17e0accf298dafba683c1c01d3559717e0ed3387690dbf49b1db2984e09c1c2770aade6b335af46d13c2f0de9805eceed4bf8f962386d574551144f3a24a6a557af37ef2aa9e388a557d87607af8bdbf5b1736a8d57d1f17dfb15f5f90c0b4da52e9d32b4abeb5798dabf69a9bee0e49455116a8d0299da8b445621e9a9e55ca7d9db070089339ebe86a5427384bb2750ebdb5c37d54f76e31f483ccf21d6eb5d7e3b944fb57de6de2d490db1865f33cc1ce10f9f5e196325a988d0c771ef4ac21b4a47c97075f57abf1fceb2edf726b1aac56d992d4814c351f588da950edec24ce10781adfcfb63abe5fb7929074f6cd6e5d4eea8ca29e8afbcb9bd1aa985c82aa222976d9d49523646a288d7cea38930d029a8a6516f8a70654945746f1dd8c533f5456c67aa4940738fdc1a21cde83b7386059748a688cc274aa0d0d31af56efbd867c0f0b707961784e6f33d5f69159ed2ed557)
(br 162
(br 117
(pk 8 24 0x29e05c74a4835a6497b3d2418994a46d63b869d54a7d1cb0a2862dd4f82946be5f4cca7a4df8eb32d1de154dab665ac6c18cde65d864be2ed9e3a857999f93996df02e69ba5ba9f180d105e662a3bf466af9b6b2baebe81b069d36ec99e60a5a2e23af4bf94405e294da60d49a938c70fca1549451cb6bd3cd324df66a69a6df9c697d7cca54d7d1ad325494525e9acf0241a584de32be2e0582e64bbb5c33355f44da2d979cf358976bea5e05b1d953405b3e9c9a3119083d418d269ca3eaaa53eb86010589acf18d3c0fd378402939c35334d144df38cfbf32c9065e7357ee7517b)
(br 166
(pk 7 31 0x6ed84418f96a1d95fbdf6c83eafcaa4a63273435887af86764c85c150cddf7857d1150735bc7ed591f54cadf10dab67956db3f48fd72ad4441f5f31bb376623c6a13c27a291d3b4e2d72cb0a3b66a783546afb66dbaebebcc29c63102d4e71ba8c55c8e6db24472ea741a36cb52c45434a26f91c4d31379291497068d54f2ea747158426a993cbab0aaff5d41aa3)
(pk 9 24 0xd326ec54f4926a4daddfb53ff3cfdc6da9bd8ec9ceacb3af3ad5cef9eab0c64cd0b497cd92f3984cb24e5b0927665d8bb166bf3bada656d8dc4c51995e6b53f8d30da32ed52bf2e915ba5364ee7fd19735e676cde468200b2cc54e494da352edb31fc83df03579ac4376a17f28ff343126c3163b0996de5ab6db32d4c6d9ad03fe59b8e237c99765b4b53887a502c4da685ffd239993457920b88c3359673d84db20a523269187b4f8c2f8cb1fd939af1937db6cc294340fab53cd0bf25296d02c554649f302f96fd6dafd9eaf98e235c8bd4c66509c8a62319ecda18915bc8d2cd29a6713be4bc1a21d8d64d6fc61db13f39ce312bec663bad966d8b8f71eccade83310bcb49592c71b4173892aa7fe46998acf5469a290e8d40d12a385c63e723868b4452398b8c66e705c17e623e5f02de6b725679948d938be8d4c665255ae58fb764c6f05bf245699766377cc90d75dd197d5df27863236585c1e6209d663acc27f2da6505b1c8f9e21cb34a05bed8650431658ff6b2f164d2adf8e685)))
(br 189
(pk 8 35 0x4ebdc5657250503d3c8d96ab15af43592857f77e5bb3514ff51f26b3e75066f69cd3d1c3df9c140f9b1d4bed119b7bf187b470f11ca3e634e4cd7345be57cae1ae5cfcb75f72323b285e82a4723e5d4565325f36b5cd14fca86c4ba9a29889e36b1c9d13efdaf8f793f356593eae2b7dc4d67d1cea3b533ae6c9acb8cdf5456984fbed8d9b052297774c4575563b7817b4cdf1714e4d123718be45310390f7e252473ae9f27d1c478596a1447bd27d8c5a9919aaf36f73793501a8f2e3567d9b5711d2914d505d3047967cf60bd1e49989546d63c199ec5)
(br 177
(br 99
(br 158
(pk 8 20 0x16bafe8dfa69e7331c98ab56458143ddf32c7c8fafa5f79926fc7b2b8169e008bc6c4ddf8332e1e53e0dfaef89c5f6c4662fbcee419dd377f48d078b88f7bd9f62883466e72993b2ebf2fa32a8f53da9d34d71d33db4272ea757e7bef839d40e6aeeb4c872baa51c82f856946aacd3bebcd04d56e945f97e9be025775dd49b4e01b954bef3e7e8ae1b470173a68ca3ed24dbf6314f32077dd25e6330cefc97f381b9b)
(pk 9 29 0x2f5ba9b92e358a5d5f25e7c828d25ccc9383d49ea8fe8d01b3e557ec1e7b58836fb17f3e4ed8d11f34f00fc61a9106be438bca7af535c9f858aadfcbe0dab893a51ecfb8de6c85877256bbbe4b5369843cd69bab754ecb0bca79e11953afa3bbac8ae71d72e2f992b9698394f8d17f5724afa66147e7c946a69db2ff8c29497f2e49438bec6798be075f8ac3b29877610cef5d5ed723b90e253bb067dd06e7051dc7694e6c34baf75a229c91ed5ceafb834637e95dd436519f27c9ac18ad7e9ab08ecf6459711f17815d6419e6b7bd51d69b0afdb4ca6f91b11d969f05fa41436ebbef30870ed7af90aee441cdea635f44385e526eb3190a82914beaf99204fc9295d7503def4fe1c3d810051c17a8d935588fd4359753acda6a26f7e0c03611f9028714e0d0d48309c17ee9753a3de6cfb2393453e2fea9358c9a97c926a988c2635934ffe9aa0d80aa48706cb81463cda289a94bd929293930606aa4fb57dbf9068e4364380e7b4919aac872b29ea224eea53a40aa60bca66fa0cba9d3ec1b2b0d402fc8fbc5f37cba9d492289c19fde5c94b194f6e86daa9437e0ff4977df36764fa5c76eaae6aa4bf2fba5c876fe453d98cafa6e1))
(br 115
(pk 7 15 0xa3b9a649d736dd53d1a14b3738bedd7b866c4630f2c4f76546839ce5a669f00eb4c7fa1ef14fd2979171a9f19ac42b1d68b6cdaa0f14c296ae4660e01f8fc258e59a6e92eac0a2ecfa3)
(br 103
(pk 9 33 0xb37992717d24c6948a628a3f4f115348eb09273e4d7efe26b0fcd3d2baa74ba25ef9274e47bf54873294dbcdd0f34cd3299977c0e8fbec09dbdf74b26a2cc8c246ea92721cca665b4759fc635fc77f36ba4b3541e9e0f10bef8be43a52b0b84d56f14e4cb80769a49ae4db77dd75394dee3db4df3dd753905726da55eda9265129bdc8d616fbdc2a29b7c47631591418e9fbf8930deb810a2637b91c8715914825325ff3353ee4729ae8a69d37f3669bee3ba581b534a00ea24a49c96926f3190fbf917a894599938d270bce36e4c0e9caa482a7bcc675e07bac837b9752a9492f74ec7b4bd35065d159149405d79c12e67db408654c531acf69f0f7e99722e699eeba078eb3183594cccb8bba68f81e46fb8e6b8a7d73ae04160b804f732823f259a29f92b2153da9c8205607be7bddf2cda7d3a3b6997528327b6af96353bee3ec3c7f0cb84b9ef8c62fa0804df4f8b93f25af3cc024717269dfbebee4502a79dca48f7016566ca6f6c03aa4ba08393453c1d2f50b7ee32d323a58347dc8e23ce9188e82f726aa6e705fd42ea9a285d534b159e123cf93ecd57)
(pk 8 23 0xcc57eab091c93ba25020f3748f3e1a4cc97b8b4fd33fcf0cf9800dcf9999a6ef7c4f99867cd041b198becdf39e62d92e7d99aa2364efefd319bf9983cfd554f85c9857e0686f9997698cc2fa433ab2610d5a4d3ad14b8381a6ee6c32de0f01e7cc6ab5a4a4cb3491cc914baf35cc942cf36324f7da6fd4a2d0bd2f4f5e8ce5c042f6a8be513796d253451f5fbf5e64fb1d38660b83bcf9cab799a7be4054cb9f1989ff30f759a1983c953eef85e9ae75382ff37557ca1dde68cb96593663078becd96b9c8cb9ef88d0477c6ccc5125dd2fd35bba64d008664a52a95c5f19b376134ae5cfb30d3cba48e4663538be330cf3905ee3ce6cf80f9abe944cb24a95a3f9364def8a3e60da507e3))))
(pk 6 22 0x15f288396b3e26cfe5739369c2b76c5aee9993eafb78a2b5d25727efa7597233753e6f9d0abd6ac468a2896b374c3332e6a9c9f6f91b4b4e1a3cf1380e944715f748ad363))))))
(br 158
(br 119
(pk 7 23 0xab145625b37d47f40b9f4bbc69d24bf85c4a9ec594c598fa0feaec6052de2817c2049456d8a53750fa8c751f4094e4f8b32dab97f3d90b0a42ee4a66f02fdb2d40892185c135f628e96404a26f057e8fe05576e87668eb490a34faab28f0ba5c8c3f8085d648ed6fc5b0e9720534b9fd21a7d8a0e2980a7d1a175a8740e628557cb321b179b)
(br 175
(br 183
(pk 5 14 0x9ffd8153e4784a353ca88f310258cba6b1e55d5a5f6c0530a3e0e5567eb5)
(pk 9 28 0x638b36f876d27daad9fb4dba473ad632a63834598752a3603a4fec8f7ee5cf33ce56dc79dbcf964b3572557227ac95d629723a5e9259bf4faaded83abf2cc8ee72fcb33fa54955746597892a178db7132816cf99e6957e44817d795f3cf284a6a3eb77e56b3e23cbef10da9e5fd1c8d15aea9aa47b5655ebdd4473e6e3eb7d9bfa5cfb5b8ed1fb08040b2b9f81d469a32e73edaaafb783ff3829d48b6281ad314f7383c7d351e273aa7b6ea0df92e8da54986caaf29e1273aa9af6cfb34814cd7ce7595589197c33e35566f30bd62f14aa38d2d3ca5a8947b8efcafa6b792e69bf3791de6a7cfe4819d212974bc9aea742d49a3cdeab5902f29979c773ec8c1207af83ccb34cb3ffb3139c49fc9beb1a7a544d0578ac4c44f9733f5d34c1524d39f647d3eaacba475ae972990ea785e2fbc46db513931076eba2e37edeb13c8f259fac48c2369f697ea097edc20f230eb1cae6f5bbf554530564eb17381e6d85c128fccd3cfc136a73b7c0b4eaf906d578bd78ef340ad78d559c90152756184d33c594df57d8ebfb2d5b5c0af34d815541889fd9610bafa1d4d70d6ad513d2f3ad383a0aa773c79cf255f075b))
(br 189
(pk 8 28 0x10e2ad4e272ebf29d4198815ec9f27b1c9b8ab1315f0e5b4ebd67b2b8ed7a1b9527c57a75c8902e982e4499828524136d5632a7b168613d8eda69ade37adee84998ca9d0c242a434fa9a7efe46d698ec3ea1aa4cf6e762a0ea4c5d23161d6fcdafca795f571be1f53ad2120b3ed996c0be15304dab18a629eccca76fc8da29ce8319ffd788a77a29ee8622e05fded30ae9ff50a66236175bf14d1038cfc95caf1699899fe2c1965ecbeaad4e23abb66b2324607738904b36e70393f69bf7b74df3d9354ed4c5c714efc0f698df4f0c6c8bd312ba3957fa0701efd6fcc9a4dc55846362e926d92cd526a96efc9f98a2da1d2e1f5522e5f5545fcebdd2f49e07d9d4ba0cb553cd8c6419894d943a133ffb)
(pk 9 33 0x12b533e0f4342703b710d86f4ad481e3de6077e4270e9272e98cdb62d4ee77dc8f2ad237afad3f9e32b5313d96554ddea9262ea6a9dd4efbad6baa254c7f613efc17267fae75fde89eb2246da1773a69ab656c123793cec37acad89e6887d53c6d4e826fc7697b082eb95381a3b53ca6dd04a3ea4b6c5a683cb32e9f7dc864d36d62c14a6dd75debcd233e14f935d7a721bee039f79a69321372625fa6a2c084bd847653315f4bac5a753eea12e703565a73622d7206974f61f5526da74fd8bacc3f31e6e80b78904df9754f62954b31f909028f954ba9d0e8fa7ed7cbf73f9813520e5f8d97eddfd8bdb0a1a13a9ec52359034a7e1893e9b54aa0ab621ad52ab8c2cd01c12b66f4ba9e437dcdf0d955fbea07d2d8504809757edd3304e900d8bc4325b9a599a43de1714aa79838dd5bfd2740425639b337fb17c7))))
(br 162
(br 146
(br 119
(pk 8 25 0x4b6d7e9a7b378bfcab1d56a736dea75fb62ff0d3ac55452c8a4949aa70298d93bbef104d382c75cb1d168bebf2cd295bcc24db5016cbab2682d7c638534e0559bc4c686a697f6aad57e05b2b697e8d4a53f9ab8a22b895fac29a86b4d199605cf6cdb57e45a6ad1937db75c8bd48c86f7d7d3ad380bf30225e43416157f3e994cadf78bd67b5f8da1b77db246e5a18412f6c8a94896f4bfb512acdb8861475613a4e7e16da9ed24d163b66bebcda609a7052fd6e953ec36f1179664a0e12a31be9d0af649404df46e18bc5b9398ccbea65c916a6cb30d0b8dc4f3cdf4340acb4d7d0757ce2145673f9f193850bbc57e071b6bedaf4c64ac52285c140d4fafd692f1d79645bbe4a5f2bf0b8ee6f6ccdb5a6074f9bf340ff3fd)
(br 126
(pk 7 19 0x25728be31a372cb342c2904d7b2dd16309ccb8a8f2a9991618ec8db9245954a356051d5f406917ce38ceb0ac9c9b17066c6950f23c1d5f01ec64a5518d4e3bb8df6c281d68336f495aabe0fb1)
(pk 9 35 0x69b28f319987574bc6f8f12a781e95b20789c360ede567fe68f98754a51c7df598941f622cf867eb5e09bf78894f36f4d8117d7804eede61cb302d4afcb091b9c49e6270c72b672b7caa32e38384df3c767eafecc8f010537afa46072d67ed9bede594e75cf96529655ea0ead6255b796bd753d8e6d998b5b28cb1978638d72f5af190ef4e368af349bb338c244e27c626f90eb14e8485fcdf6d8e94314d8af9627d5c6c9faf92ba631d48af7e5503db8240e09590b8ae8753bc53405e9a7d0a41352bf21a040f4d9aa636f15f2c79e5075b964e255c7329bfa9aa571b18f66315ae289a62c5035a69781d614faae485746bf06b9c3b277391f34eb67eb52acb3ce75bed80baa46b243afdce05bbef171ab8142e05bc5a6b567f4f0de95e207cc05ac59fad43e6357eb75aeb23615c4f0c4787afcbef3b5e2cab9571f3e23e6b2aac4bd663c056106bb4d1ad59fe58c9e3c04bfd34da70296ba20bcae3111e7e368e8f9b3f75e7ebad97952f0dbc65437c7d7c69854d95455055934409984366f2cc290bcdb471ca47b2a53567d5f2c982de278f19c7c30c654cb9fc951)))
(br 137
(pk 8 22 0x588625ea28916e8b8a0b9c431d980eaa1889c3aedd8f646370c8337e55332cdec56cd64b731788d8b135516ddba12558b8c4b7d9a1a05cf895315f5458c4e391c96f5f5a8c40e68a9e06b4d8a0489f6f64116c42762d2aca83b72393440ebf1496e36594fb17d646af6a923d446fdffa861d183a1912310f26a9e7cd78634d33cb3cd654473f9b8f665f464cb3f5f145354eafb1aecb9232f2afcf636b5487b55723dce46926f5886f6f8679686ba9a3bfbc4c6289375f2b81)
(br 179
(br 119
(pk 7 19 0xffe20b257aa52f5addab35e34f03c391c49ab35a85f4a753af328bf9632fa85e14abaf8e98b0ff348aa74a58c02de32aa757cc62f9272cd34295aa7d6aadd872d49405810cd76f31ad4056e7bb2f3bf0164af7c8a2f8172731ad5242fa939ad505e715f80f1784a7d456d03c5b962bf2a2f92d5824167c9b6e75fbe36c3abf92fb50ef7e65f3fd)
(pk 9 26 0x7e9d45c630b8937b76543bb0ea791f296590e0b07fcb1abf23529fbaa2302d663f7be95754a4ca938d14521c9aea79df0924e8d0a58732b1affcc1ffcf6631b284e75967c65508fbe5583e68ca9ebf30ea703f9c5d87f399a6bf4e175c5c132f1953b19543ce6e53d90e949fafb1ae17daf03eb205e5ea97db634f91a9c28f30f0c42a68c73fb30cd4eea32e3cbb738daab74f82e9f6365ac222ac261c483ab68cb0d05957863791a8dce7b65995308be598742aa56a7987bf7814e279f189fafe6cdd65fbcf1cf30220a1ced85f02ebee1c4d2b934df37eb2cf6c8edcabe209387c7240537877ab8c24f33f52bc42fced980b979c6fdcb3ad38e7f3b24d9f23ce1c25615929e098f24e5bfae1bc51935575f1d7cd65d627f8c65a69d096ac92a934d302fcd24aa75a1856eb2afb0e4924e5bf51114553312b54ab4e18da80b1237b0e1af6fe71154eeb366a71d02f849a8c765f6de2b46ddf4120e91428b822cbc2cfa4585531624ceac5b5f0cc71db85e128a2d58c947fc59872a8781e07f38dec38cd7e1d75460351a88a2e4678d99f4b))
(pk 8 24 0x9aa7328f7a73aa054d918493bc4f3596a8f353d2ad13cdbc9579e3826c728a2e1c0c5bdbe27b1d298ea71889eb2b14dbc45e3be47e6e1bc42fc632d1952625531c1c6532161a434512518f9a9d2f3847998b146c5ee3b798f62250df8e178f7ac53d41be3a0f8f78862a263efe4171bac65f3b5135a60fe537c7102cb69e13f8cccab459512d2fe5d8ce5e30e2dcb278b69c19ca68a611c98feb52fe058cfaf2403a891f8f5f194c8c41ecb53b8d8c0a698ca48281569179446eb3184795269d979f88cb12367e5ff2d24eb32d66478751b8a65bf32d96fa02cefa9f28bf2f0c3e5afc26d45bf6c0ff359e382d645f46bc58b4a8c3e2a7d18714996fd0686976f35f41c3cd18eb28517d05d7c94eac63be8ceb97340e5962ecf))))
(br 166
(br 146
(pk 9 29 0xad8d342f6ab78de04635723038290a8c6246d96e2ef6d344db4eb06a02471ac1b5f560bcd06ab2658e6c9b70de25513c048b6102fe645256ece82e9a46f14182a5ec8579a075a8291d48df8a05a782e9ab170d0b65abea9510ae569a06aca9e42a86a74a95d2ed6ac503c78b412ae19c790613cd1b0ebb1bcdf7233321bbeafa35538281cb0b5e37a8aa6612c4579af0975d75f415965123049bcfda98f03826be2badf496209b75af6c1257799fb1e8353ca9512aa7e11962b74786b9a19b5eb0ad42e79839886fa712df0ac6fcd7e86cae0755abfb30b5949db228b5e622d6f2fbce36da8d5349f9bf242faae6da6bcbe818d457629b69f260f15dafb09960e490aaf91b3c1b15f9d67a4a9e3af2bcd8b0a74583556b21745198cf139bf944ad7a9512b4e3301419141e0757d6a6bda48cd10dac28f1222ac85d354f4aaddf6d286fab21b194e46b50b80a3d0606ac8cc369b8a2d2557d28915bc8ea587)
(br 152
(pk 7 29 0x7bdbcaab75ab3f010d9f96894d8a37d48056aaefdaa6ca0cf3d6b9a206af58a9aaddba026f8ee76ceb21beeb12d5595cb237db8ad0d0137cb1177dc318557c16435596989269cf1079716aac568a49679578b)
(br 137
(pk 7 25 0x1079417319ab55737cb75320d0a8aeaa0d4fb7f90c774b0ae8a7eb05f153a5bd486362022dd5d523a75dba02b091892c2278754436288250d576fe09f58c6fb2cd49965628a50382648263d6aafae5142180b7aa4c622a54e848ad6a549474856b71b43587)
(br 179
(pk 9 30 0xc66780dc5890a5f6cd7bc2a79065d83235d7a9cbc4874a4df7baef5e138ac8e5d8b0933d2c06a7e5c97227f45cf5234512e15bbb30be99ae514054f6ebf5f7172dc27b75f77895d4843fe8f7aeda679752e5341915245d4b0146b642de0d653953a5d76d20fbe4335e537e90ed998a499efde0334fb92c4fe3cd78562e9262e68251b86b247a2b74cf0146a55b09061dd1972d2837ef2b2abcc75e1725f2839093384eda34dea90bde246654fdc6d5252090f6e15ecca73c6dd9e33c088a02241d71928490764fbcd53a3caadd01b086dae45f757eaade61742ccd4f54a72f1785b320e6989df750bb2b41dc968562648fa7eba8acaa49d2e2fa3d25bf822c7c15751585c490aa9ea2268416fb72b288cb2dcde566bdc358668c4f26c5a616cc965575e0cdd27833c67dbad5e2efb666be7336c83aba4da909ea60bcb535c37ac1f6524d50e31db98bd99d6c8bdb28542e5ba1ae37ac0b21d2a46115bc5244e595326a8cb89860ca6b0812ac831d01121f)
(pk 8 25 0x1d61c924a3f3658b2e72c95e85d76d976f90a8961aa907ccbd4ca3a627afc48a1bb34d78b2df0ae9f2ebdfc94d1abf78bd0365d872e7a92ebd29ac919872a87c8ade29dd7233456a1d215435d4c5e21f40e5d9141ff31520ac27dfd5f6f07286b3f41a4b7dba452aa7e3162b1bc632e0fa9edd6fba94c8a3618cde0f98d858a29d2a49970adbc3aea6249b0862a68d48543641a5ca6f17db2155857d539543a1f3d6c3966a461d15441b01a835a90eb5cc39a2f306c74ad8b4a9735246c5228910e18c3e12688fac581f7acd0e85db161f5ea9e68ca8dfe6075a858cb8962d6abd28ac214e292e364b92e43d8bcc0e926a7bc55f34436b528b0ecf)))))
(br 186
(pk 0 0 0x0)
(br 144
(pk 7 36 0x145d14783afc872c45107b5147c43a5d8becf32d4f62dbfb78c8ee1ed8160fe60eca8cbe78aaf964b28d5c5a03aa8cbcc5cf365afd8a8d35e4d85d725aaf8ef9f98cc733e4812cd8718c0ed9b164dd49753a03a8c2e8d4a47763b3de263229bd626dae46552d9804b5bf7187d37e501f14a2ab124a0a4b32ee8ad6e31)
(br 132
(pk 6 24 0x1e667966cf2cc67ca8b2b41c660a8f8a4a2ba886c4a6a1713c566f9d67b6e87d548c4de8f)
(br 157
(pk 8 30 0x12e4aa595e48475766c1e8fb759efdb3f1233c12943e8cfaf91e12a9e1d7accf8f2577f57cd1384eb6e24fc6c3e856d2d3744db52f1e1ccf1980ab9e4b17282b69199691ae43a2482a7852ae194cb7fee1906495a57e24865667bee2e5892cd06c56bf1f2b124cb90e0f67e53c362b4adfd458e0b82e2927272bee9ac70e8a2332d538485d35e2bf0707847abe9af924393075f4526395c295f4eb0ea691abe05b3c82699944d88273f61cca1b53ca2cd9dbbe53521d4e0afb638b8e49293f233db7dc3e97a149885cd267df4829b1f0cbbf95c94cb244bee9728fee6a9d2abd22b3f7dde2bf1dc2e325da34825a2f8cd2eafb48cf124a1f5c60a314a55409fbb7)
(br 187
(pk 0 0 0x0)
(br 189
(pk 6 17 0x1bc79e14331f43abfcd9fb312d73f3f7621be9d9e324b838907d1b3c20733d4c79d962ccd93c290da49b865d5af38cf469ad3)
(br 126
(pk 7 23 0x1eb0d71676b0ae40d03c798bab08f1ebea3eedad4b4c591d615ca5f243b278c4925762d565a09334e89e92606caa3503a47f3ae57eb52ae48930e23f5ca263d482eb94929ad4db4523c7d2db21b0b6a39142e1b558e24328969bd9e19fdc8da6dd)
(br 177
(pk 0 0 0x0)
(br 141
(pk 5 20 0x6f12bf67e41198771d8cae02d4c786c133a2b99f292fe76ccbfb58b9ca6f3)
(br 178
(pk 5 12 0xeafc0e4c28e94b3cde3799aada4b94eaac65a64997f6f3)
(br 192
(pk 5 12 0x6789ee185c4a0c0ee902f36595121cb3fb3786df7)
(br 153
(br 170
(pk 9 32 0x9aae58f9bf65347d5292094a9345d642b49cfc1e573af5f5494d1f36d6f15ceb95ab90c64b48cec33e215bdbf692208da9e5b42941a3efc94c8aa9f58b12b4fc57dfb4b8bb7cd2f3b533f73df856fda4abe0f072d5550d048df658162b0f0f4f1e65b18779a15aa8669b244931e9eae1d05632cff7f29a3ea931c52de0a6fcbfa4c332ba498744ad748ded214bd6c70bc5f31efd6a9b0cc8dcfe62a8f36feb878b52d19a9c3b7e1b385e60f49353d620e0a403f98786d52d246cb824d354a5c1d3eb4c7e2e51fbb2b5479c2c501f646cde495a90c8db88be1b0e92737aa9655c5749d557c971dbcf482d7c707ca46974d7dcded52ac7c55cfd52a20de127b6f090f963b0ba3d64b4cfd1b1ec46f0f03fccb1595132efc0587cb78a4b2bdf34868174f23d72a72c52a14a1a75afacb0e85d1f05c5457d3ac1a8765ca795a631f2890e207276d7d0d9d72e05c917c3f90fcceb973943cc7708c543658be75cd073540f5102e450bd8b5f7154f298a3bfa683918a25f086ea83df8273f79da97e1d17de6ae26ebecf)
(pk 6 21 0x1b6ca8a2948cc2eae18c464bc1d6d2cdaa521d2ba3ae427d3b3c86a3ac57d745e2515c8f7e398da4fb5ab7f6aa499fe6cfc5933d2e59834922f2beea61b))
(pk 7 17 0x14ec71d80d3805671d6d199fb3782c67df401647975ce526d682e28fce2e86bd2ab009906b33d6255344fb0bd6beda19968ba0b7ec67d8904c71d106ac5d322db5172ac65cf8b2c80e7ef3)))))))))))))))))
(br 115
(br 162
(br 170
(br 124
(pk 6 22 0xf65e91cdcdea97ed978ca20f9fbf0911d8f75708f395257b530cf5e3b0909d7a5173989a7d42fe0a66481ca1a23913305c14affe75116725e32618c413f569b662334b54bf3f)
(br 117
(pk 7 18 0xa85bae0bec46ca230f1cc3acbf67ef9cfd8b14d17b1ca24d61cbb61dae2882791fd966c7f10f932726e61a9199abe966531bbc2516a8ec33d48af119dee133e9531e6394462198f69be1cf723e69673512a518f03646935a99c1f1d)
(pk 9 24 0x65116f77d6a758669787ee7fd8decf15d663716f2cd9e21d445737eabbe33cec836fbc20396f63b20c4ae461a19f671c37916532cfc3c172fbe175c9c1267bdc678c9d6a92ccae33d64ebb18743c8dff5ab382e75439a2cd18cec773c9479861ef19fcd6344744f638a2c383ab5ea468b3c5763944ff46b399e4da0c527ec361d37f192a2be3947a97a6f1da1cf6deda297f9f9233126c434d59887065a1ef63aa4de0bc6ada7b6962b363f180fb1434be437ae1128976830dbf6923ad8f624359e0b1291ae2874d7b53d617d877a33d045efe506c58beb510d19685c4f672699ccf28b1cafd5549f4362b9668e4aaca9895fcb854a6b0874c45999f8c4afe57a4778a4e5edae18a1c71912788e86e98ae316990da933c87462d7312bf513847ab9121cf74915dbc4686b3c2386e38ae688c56bd4171ed9931fa91b38b5e548737d4892d4b467cb9f9b82e11eb9456b9665d9ec6f410ebfd34eb94405910eb55df0fc638d4d953ae1f85dc63162c3a412f8c37eed4b530dfb3786d8e95e767e5ab385)))
(br 175
(br 146
(pk 7 21 0x1309b75ae9f0be14eb052f7175660967b1d245521b0c131b5840b1574cf19509f46220d788c9160344d34336113f1faa67848a7a60fbc6ed41c59f6e2f1247e354ddf9490497d6bfd1e9f05098cf9a468d2cddf4ad90b2b12fbcdb48b63a6ad55bbe8f678b586321fb4c8f70d182fe8173f)
(pk 9 31 0x61c3ab0e9c8ecdface5e279e788a6c845d61bd8767a7db770abd793930e3efabc44b1c1df3ca92a13fa1e2599b9bf9d0e7382bfc4c0f4690d943ac75a8bc43a542f26c164ab86efd91b6a59cd15cfd2f8c4efacc9afdc9c578d30f1e2dcb35d7e9cf6a098de69363665b125435257f207163fe0d82ac8aaba79efc8360fce15f8c8807d59f4ce7189837345b99e776acfeee4d7ed62fd3be8c9b7885aaeef85c257d4925f0ce361c5a6f0ba75629213bde7eb383523e16fccf853ff30e1114e68380eba1b98e0eb5e70c43214e76f07b8ccedd1d97c3ae6fe812685b2cd1fa43f5eb43f31afce06bff8f6fbe2dc9c8ec461c5b34362f84f33bafe919355e7c1a3cff9755844f75d774fb4c4d864d29b860706ba48be0aab235f4242e389348b29991d74622eac058b9c7264388384d379cab7f9cf6a1f975e11d0ce4e21aac7bb54d843caff6702ad462f10921c657d4a9cf1e0730ca7faf7))
(br 180
(br 178
(pk 5 16 0xb56e0a9260d56a928a8f0dbfc1b5999e68b4c96fd)
(br 179
(br 132
(pk 6 21 0x718c6aa5a5dbbe6ece5597c7b878cffe4fc1d3aa7de2b5bc67f396f6ad30f15acf645beda21f1c55f38fc37ad1bb1dfed373e519f1e654633)
(br 121
(pk 6 21 0x2528b0d4fa3b0fdd418916f099760a708ce1e5bacffad43887e8c235a8fbcbf9d659a5564dfe0b56642f1671e114796695233783d9e25aac8c71cbda667ac2b722ea8e25356c383af7)
(pk 9 30 0x9c38d16ad68886e627c98175bf0eff0cfbe2d9211327b8b63c37463ad5cf9df23cca38ce26239384ec2eef9362f8cceb31ac2e76387e719664b3ad6105d58c45b291568e4260f19a2cefc79cef739e4862ca5bf1bc445bc25b7aadbe455b869f4e48e4b2e205b8c4b922f08f0d1db8658514476bc2632069ae218dbcfa112d6703c0f1665f0598cd71335c3f4791bbe70e4fcbb6780d09d3e67b4faf5d8b0b52cb2443f5bac2078bc17cf9648a6271a327c4ce7378c83d6efd98c47cbd648876262f924e6f4e465fe61c5c327ef8c5e25c916f518d9c0bc899c8c760bad27ecfeb809d69c44f1962c38a3316ce45118bc38be4d52ff08eac3a6f17deda32178cd94c7c60bc89e2598cc2f3b6fd82c5a379237b8c8e7c22faf312ac6e46d549385fe30ecf6103723ab0bc66cbc692ff949ee33c971e33adc4e9305cb718dc273d5ad479d6c58cd8e8d4907275ec2ef8b4c802c5c397db71a7d0163a7197c648e44b08347db75594523b5e1bbf7fe0b896b5959c678889ec38312226f9e358966782facf519dee3dfdb4445c9dba48cdfbb5)))
(pk 7 32 0x6e367ecf661d0541a87ebd7ad15eda3cf9f62c2f67eea1fbf76eb232e71d84c1466116fa3c5a2ef1698df316f16efdbc5bd1f698c4148a8cfdd593e31b08e77ed52e189ef123bfeddee7fadc8f47c70c88cc64853470bc3f110bb3c0d564eb35e79ed35852f110bd3ea1a92967fb396eb3)))
(br 200
(br 166
(pk 7 23 0xd575eb7ac94fbe675e8ae5ab197db964cc9fbf34b742a37ce92a0b2c8f96f9c7ba62cc30f8c34d37c6c4767822e333cd37c8e0583586b3f2cadfa811978af349a41650fad417168f230e96988de0f9198b9b6118c6bffd2c07cfb3443af15931fc875d0c969adec38de0cccf34496fdade7d5778bf25852a8fa77742bcd86b3f7545)
(pk 9 31 0x16e6f06c55a691bfd04764d554c617c293592490390fd463495583c76b74721dee8be83a698d956149bd312f71cc7fde4d369ba439c2dec301fc43afecc35ae86bd7816eba491bf262bd0353a3166238e99bdee189be3c8e0fc2d61bf69d219e7b740e19e74922aaa3d7ad308e4b76f479a2dca0356169a489ee7138dec384bc73be369d13dba6f699104e379baf51f69a31fb67e073712dbea4b71125988274d7b8fd6f3dfd7a99347db0cb309d0d78b559e2ddaa6e8f2d3d97f756992ccade2267a49b1d7db214c2af3edc1f3d625a1c5a25e2edc16a6eff4b4d8a57b65fa3b3733d1e92bd639f6279866f0a5ebc0b54a9843d937ae89a86fd950f113bf4df4c3cfb74bd1e5d07d267d6e9351414ce86181fc59bf519c2a5678b37753798bb722a4a54c4938533f50cc6b9db1dfb19f8cf161c3b8d10e622290f0d2e8f3cc3d9377569b7554fd8be05baaf45e25b74455847ed9b160fb4c4b978de8e33c637d0a6968c4b33f1c6437db8d7e3a4b0c5325c69d40b9a5596acffd0b52c3e7ad3687e46310cfea3d3482d359935fe33f4d2f19e1f3af1a20da969109b59b3852f797873357))
(br 185
(br 166
(pk 7 24 0x164885d568fbf26f82f9d7e975d5251e0a3f5d53ac307daa1d78ac8af6e6fad19ec22b8db345730d18b79d228af64df07d6118735d54c136b54c448de2cf0da3ade9c6aec3dd0bac5b0cc435514ae27a6b6e3691bf2ea4d31115354c11ebd8557fb15cb2174515d691ac4c3a5b3f)
(pk 9 37 0x38c718a6cdb8c5246705ac493a34f7788ae314978ca85aae4e8ec6b209749cbdabbf5d43b1796ffb371f118835b39fb621d86a116f8aef7b21e29889869483e17b16f17ec668f3de7ec572337cdf4c5bab9912aafbf824e6e87699f631bc6556efd8cef41e79f60b656994c2f37d622fd919bf633c2a27e63788d876b7c72c95c57b77885faa63a48bfba3398eb26f6b96e2549bdf5524ed53860a5faae1e7bbc49ab683bba23dae8f377ec66d7829164ecae1dee9bbf29f6ee2599e22f133bf6d58f8b73f2c8aea6ea7baeeb5df94fa59312dd7746b1bc59fa7487a939c9d1922db918e7195705a345933d1a99d7d32c8fd771ed7405dae11dd33a69348c532261ad741053fdb73f5148e786540b1550e6eae977b5d356850310a1899b0db31ec636e67052311c53a0585efc912dc0aafa622d883331922dd5d1a2b91fd8af1e5919a4ab932eb3f4d33adda63b6f85ff13c37713))
(pk 9 32 0xa91ba9a36dbb16e76191401c1f344c6a9ddf358d8f5ea661e55a61564dfc907cd64b73a5255cfac375311df1daa5aa1d8d80df5eeac31386eb71d2a4631e0ef7403ced86a90fda668af413db98bdc231f23d613dc4cab9214d86cf06d8e45f106fbdcc6c8b71b91529f3599e43a7d47cc6279ee8f497af594aa388f3ee2d3922987117c4623b26d84411b1e4d568759166f71396e22f5e4b07cd17595469c65f0fdaa6e30e45469d62f97611189b3ff372c264f70fcab9a17f2261d04ab2d6192775045df4d7537471b3ab4b027b74a552dfc938c5d43f17c2ffdf35974231e2d7f9d7ce208397ea68fe7b8ecbb47a74baeacf26c90449a2217d86e713b28278d33c939bda844cc0e49a5af1235e4c0b112dc823852cbab312c7e1b2dd36c2077b3b7587f78fbcb2453124e5bca9ee6e118f16f6acf17c6617934b5aa9c889c23b0ddd626b38d52ca1b94a3dfb63bf46261ccf229270bc5f19fac75ba112a5665abadb8b34127d43841b7199a0d68e7857be54e339ce23f10e59add395a2f78b9614d78476b253b7239ce67f45a32ba14e32dc47a391433db18ba83e164d1e6a4a3cc8662ee71357))))))
(br 144
(br 161
(br 166
(pk 9 25 0xc42f0d8a67cbf24e6a426de39e839ab5187926882f500c62a922e1909fa18ad298a793ae4df54afa8c46631141ab84334634f0be9c98a741552550a496e31bd870bc8993f52a51937f4d9a698f48311985e4158b7bf6fa549cf6f8628708f0f165bff91bc637e5488ee9a9237a327d421cf471a9632f006dfd44ab787785f1c8336f49c2122ebc321c5cafe0dc6b8d957a7199878de039a894ae4c60e6355c9a468cd8d520afd313168d5c867d406bd09adbe5621a9a71ffbc24464c232f21bd41c46cab3e5c32818ac63345bd4220761c64c61fae0db2ffd01ffc43a31c21797d449a188792e759cb792f352736b8352520d69e42ab0b1639e37ac9a9e9af56e2869a28328fe479e695fea4832792aa953db8a6a5570d6b86b21d0d7e4a377168eb3262fa7222948472a48c3cc20df5c6f461de6a434c6954954e913861d2e9ab92da94d51aa12a48ffc976781)
(br 124
(pk 8 32 0x84c58be0770f2b4d7a7daf789e61c00ec4c8da61c376ab902f42c8a43b86b710b233513d2e175ca175a4cdf1090b970c5bcc625dbf497bd58e04425f4ac7261f97f37c915245c2a6f91ff163deeba1ad54d4875b9bd089e5897c8a923b0cf537c4a98812cd1618851a40a4ba9d65e4313803216387e6f32d24adb81c325f2298737c86f631808ee927b2cc2262ef887626618a5dd418acd6a5fc5f77cc8465e6ff383fa350b1da4a96f24eb74b82759ab81fa10c5160bfce067b108569a8806b70577cc6d319bae3b01ff)
(br 117
(pk 7 25 0x6c72269a100e6a21278c4ba5baf5a686947abd786b9f48e5d42e0f696aa6a86974979d25d34c56e1b20f4c8abe9bf8b19334cb49b7a5362c443bf19361a4d31037720f2ec9aeb54846f79e10a4d5b2e17f9a8692f7d269886c97c7d271a6bfe045100c2713c89580a44063b974764319362c0f037734a6ad50b9061ed301909f62b37d0d7b)
(pk 9 29 0x46b1604f9eb57f90e926330e5d4e8e2d5110c71ad535654b592620aa06549391c9f6bf885a1d3618a8831225ab52897c4683fd7192f232a9a22b5ae8362d52ff11b705662b30c443a99be369665d63a756e7d8ada70d1ed8b570df5162c9aa602b5d0dbb908a253e5485561434fb63806367b25c6b26c6f31549758b2b862953f4cc312f9d92af59b42eb7bf74c0133b5d775b977598df4b831b737d0d0bfaa5e22c5aa4035714f4c6f5d0e132eaf63452e9524e94af58e3799aa495632a7fc08a961dcebbbf4be02f8d0233b5cbbacc4e3dbab16d337cac84023d961148e10f2892ac396d3edbc61ed703f4c955fc364a924ce5c2fe512fad5fe5f233eb0ce612543925c43d6dc3107b7f5716e84ac515992a59ddf574842b35c8eda6718657bd3462222b62c06d58d2ce5c835a29966a209dce9b1c70d09d258ef5aa47f41966df19e512f820acc845195326f99e5bf507f1a1894f664689c5f7b0f72e13afad50da4bd63121c970d9c9a6133d725a4dad763aa4085))))
(br 177
(pk 7 22 0x3795b9e3ad94563a49c2b1b0ad4f574a9bc0dc2a97a743590e478b2352c2b120791e3a6f1590e460728cb8861a937f20195c35b48354bd34a3fa18f160359237ea126a1bc198b092ea0d64061b6f21236eaf4676e1580ce78032f725a47267dce3245)
(br 157
(pk 6 20 0x25c1ddd62f556e176f61392f5d0a054382737575ae6f92f245d51232decaa4aa1bd887643678f6846eaa63caa0f47c76b707)
(br 164
(pk 9 30 0x4970cfb7ac9713b16c721c5600287392b85c66546e2c654233ec6c72374b8d9f8d31a8f3db9cb4b1f5c90ed0ede10aa4a1a6337de1397f18d065c561433f5ab084ec58ae5dcf6b80b37a75f953d6b8ddce451b05c9f9d1db855ebc7bd6b91f659465aae331cdd9fa88874d99f90904f6b51dd0d052f8559d28a686da4e1a1fc49a37dd29a7cdf15df3f48c67bdc66abb64dc9c4dbacddb5c771aaaea24238c897c9f464b84f622baa8b16f7e53947d2a432362d2f8e0756a688b3c229be4ea1b7976c762ec934a2d23b908519e5f58cdf638dc6c3d9be7e4e4cf26af70db703a97570086e3a1bb719a650dede7d64b16317c73f9d2e31a2b7886cfc4beecf91888b47653d25bfc3bc4f08da3e6ccac5a8b1bf9c8f519511f530eb9cf616a4591147b9ce7d2493b2a93f3ade66374f3ea44bb167b955b8d83833d453e8c9f415a5e2079723ffc3a63118e1b716d892d6a932f1e17e65ee77fa9fb31aa5121b9d0d03cb84ed9ae6b152de3303f0a843d486a5903d16741ac9d6fc58b5c165ee77f8cc5c3699e926f6f8a7cbd8b7b5d)
(br 166
(pk 9 28 0xfc84b1614b2a16a7927039a22f83637dba4dc591b48bede7e90898f0df3b068f86fb1646df6e1463d746f234d5518b6f2361cb7055ab16333279a47d4138b50f89fa3afeb164b2ed1a469adecf2688b49870999e378892dd74bc8dc333c36d25d30f1f6443fe19f2a330bc9390e516a8952d33e3ca7ee91867ca94cba9aa892b64956896beaaf5f6d0bc4aa28dbcb92e0d80d457d37d0661c275eb54aaf1758c380736485ea1c580c972d1681ac29a9ddd5f45d834933aedd128584e5310f0c233518b6f61c4364df49756313ea5d9f8751f135baca8522d04e064b9167e67fa49b1697c9b242f38cc65d998fb6669a072446e6796e50c3e51b99e8dbca933c1b42eafcb28cf61d44513740ffc61d9fb8dba1bb08116edeea514196e440443975c8162d371016161642d04d25abb105fef0b4976631d23076e4a9f15e8de465f951520b4382621912378ae6349a9a4866f5fccf1593f0a5e15e89752fd2d0bfd43acb1e3f6dcde511b4632fa3ceb5e94d2eca8de3039926e20af14954975e12580b6315af49b097e8745f719fc4a874de67cbb8d49bf57a17ea5d594b77f27d2552c3a2f57)
(pk 7 20 0x4f2a00d6919546fe066e37c89aaa2b2cfc9767b7caa1a33d0c1e6f0072a766997255271efaac2ca5126dc6ae21c3ab237c780b6791bfdc6ca51c70be26231bd9eb50be9567e86bae909c9089451a678bc922489b93317f07))))))
(br 164
(pk 0 0 0x0)
(br 153
(br 157
(pk 4 9 0x316279f4ca76b0b5494cb85e868659ccf)
(br 126
(pk 7 27 0x514a8cc270bd6e948ed0d639ecaec31861b97da65c8f2a577f8746694a1a23ecd8e21a7e0c449f178de3f27d442fbda98a3aa27c6fbf8accf6383cf66f47c3a3370870a9e98441de21bc5f1fdeb61a551f0e8ad0d3d8eda6c72b94ea5568f59)
(br 161
(pk 8 32 0x2b82fb709cde46a91309c64d1a32955e886dd726bc0e551ecd7c348d5231a3a6e913c5303229a42f05e0ea24e8072ed516a1275450d4d9f1448fd70a69ad78e21342a0874e2d2e03170de135aec598c27d243a6298069ae93b0871647fc80892bd31d4d6e017b1b557a58b2dc95011338dbd6ba11bcf6b5c87019276fe6e015af52549bc432b062d7217085e0e7ec7097c0ea23163c9b16775ce90bc7c936540e690e4030d00edd073e04ca2377ad0add5fa803cd1c2a65d91ade2f8da9246c5f519bbe22df25c9ad2b58d07bf3cd25f1b96e377e78bed50bd6b86e871fc498ced329baf0a71a1c96a43060dcbeb54d5ae178fbb74d92eb75705f5349c4d9f51147d64f92ea6420e10b1b4daa57384530733fd)
(pk 9 26 0x8dfb1e4c8dbb79d70335e432f64a1ab2095d34cb8fb4ba3e95a7845148f6754773edb889e219a45116fa9a8c9936ac9a56c591ac2176ffd10c2efdb3871a3e6bddfb9235975d3a219bac2a7b7b166749116f81d474d62c8c459e0b84f54182d236905a3cbf8754f3af1a47bf6c753ccc85bc3324ed302c768309c7c8dc64bb570c62e7585de9caf59e4c67fdfc3856ca69926726c5e0788e3407652b9752a98d9f8b83ccc236b91e2f19f9e7ca81cb49c201feccdbc5ace211dc378d47990dccb1a339223d24ced321599500dbcd256b519afe38ccdfb113385e329b001f182f05bab3f1ac85bdeb4ba1c48678d11ec7751202dbcb68461a8367f2a4a91858f2921f88dc48c95237bc3ba182ece0ba55645286806eb25062482c1330a3e1d32415a8172b6989ad6b90e43478dc2947df937a12f833899535e26b7897649c2f77db8bf3d0d5a97f19d0d4197d9e041969020e3f61756eb094e7dfb116f0380c64f7a5a61fb1cdf1d89f338645c9226b2fdad40e056fd403126796e12b537da4ce8d03ba9185ffa5751))))
(br 126
(pk 8 32 0x6f0af1647bcf13d611dd56c766d5c8df92f7fd524fa8b4c76e71937d64b0a6afc99b226f9d40c8dceff06a3b1969914f65100c17c0d2e3ef16eade598cc496fb11bd1c9620e37f8454a2ffcebebceb0d20f4ec57a970d963ce0a1fbf2334931d99d725d1dd24d334c8cd5d73626c5f0ef9b4d4a2fcb9f4862dbc0ca2b94ba4b481d7d64e7b75ce7ea86a5e39cce6c5323308066f7e4765d75156d5257246e9052d22946d70f6d341e2cb5355ca5e2286d59357fad7751bc45078b42cb4a65125f373ec31b8b7ae47733a4bc406ab750fc3565e7d5d8b2343476e769914f651b262c49889f4d5397e4568f3780dd328b9d2f09310e9ffd461a98ae8a26a834340e5109314fdb806b0f16e193f66742aa7f16b9229ed4f1875269f51bd4ca205ac8752fba47)
(br 180
(br 158
(pk 9 26 0xb5348dcc600f4946493f56195a80afa6da73c8b55f5f28646751f58a2fd1f92f5a8ddd7691724c78a37bccad3fe0a1451cd3fe67af519d42e33918c562c7495e9958c328b37ccf0239ffa27249180875fe6325ff64fd623485ab0b88c048e92b131bf4566ffe4cf85821630edb72472fa4769fd49331752f7b156a2b97ed6237d8c04ce38898c7563ce7ac227bfd8ea201d47f6bd4a4ae2b97c0ba8bc4df190da52635eba8c65402ab17cae013352678170ab5b725e321d78acc28c798cb56787eb10dc757d49558c5ae27f95d6e0f5f5a5b333ff475b706a59af55231426f097c78b98ccc13471cf03406575b90af4deb29799e8f9c2b8c91e328e1be95adc8085dcb2f7fbf669e72e5a52eff63a3ee1a5e8cd23f27d0746c33fb4921c8b47d44cf53)
(pk 9 37 0xdc59e78bac426511d7574558489af2ea355cad445eafc92f73c11175add37c46a2719ad5b36ea1ab0b163baacdf2e94406b9471523a755add672c28c0be902f5644ce46b1ff2d6f371933443aab055a98e4eb2377d1eea06dc8c4b923abbdb413d691babaf2f2a4efb79e3624fcb75716b725b1e16abfb6b9e3795c8f610dcac8f4aa896226d6ab128ad0555a358b2ed9e2d15fae549beb7465133dc36eb3837c14568ede513448a572e9af558c981a6775c73fa8c5c362efa1965e8e47a7f4eaff695580d0d1895c2fa066fac4899c2bb52ee2c2b421be2fdf23fdcfac8c65392e71966c4fe90e889a462e5c970ee96569acc8447a4e97a490a7c43724739e56211791f613285ec88477e7252aaae0655d66ce1ddbe2cd7b62168643b6f89d1ef590403f123c2f339a20d5054df22652ba11bf6447d36eacc474bad48564e7af4aeb973958d83a8f37c8747c848fb5ea433b9c16cf11a4414666729969be4b90dcb6673d6119e8a47236f02c7))
(br 119
(pk 0 0 0x0)
(br 177
(br 132
(pk 9 24 0xb21586fbdd8edc632b6e9d67485bc8c7bceb479646e0ad25a73c8c568ffc9363eb59f3f2a28304e647551299699d6e2b7db2283954b30df0709c2fb7a6a630b67dfe1f84e320775e69ab0cfa8ef89e0c83378bddfc37620bdd796aeb21c9f63b5c9a2d06a9ab59f4637406aa5adae167520e634fb49b82f8dd54271be6a9737436becf86ec67bc834fa5222dee13866de970fc8a09d08df3501f48366e4d548c03a2d4fd78669493ef7318b5bda407976bc3ac3f2bafa5986e8d6fb499546a50b31aac696f2f8b5351637cd46fc59d731a16b54d3ac3f1bf29996a759f43a6c195d4d2ded72499ef7faad7d17544986d4eb0626ac49fb799930b9d72d20e1083a2cee21da464326e1b14e34633320d664bda93eaa4f8bc9f51162b5341c3dd65e514a5355590e42ff2c45f071bb3e839a554bb16e70fc0397f48c6644e53f46759a4d21f0b1ce5f3ddba9f3e7b4a6a3595fe5981d0b37d561855a8b2759193215b98caef77b)
(br 186
(pk 9 26 0x13254260bed413fc828be64669f0f6674886dc42ba15a0d7d4e4f60ec339c04e7fc95c61cd53a3b27d3f05e3ef5e832dc150b7432a6de8f14f17b27389a64f6028fd93237f2058be4d92b2b7510de3617945060a531d010732c369b8deb1591cac9be4d8ede2dd018c39c94461feca7c18c349c518f29ff8338ecfaad067b49cd86e55887fd9bd7d39e46b9218f7346ff5a0da6a21472c93f32a632f42728b38655cfc80edd39ef6eb99c8ca224f6e5d5ca0c7b37c777ac36b96ea6808f6a203f392b7a58a4eb70297cc9a5bf9397389dbc5d73a72ff66d0d17d7aaec3065eb5129ede061ce36a23a35413bd61918051c96fa572d32dd9d0d0ebc4068404f35a40aac8c06be86b4ea0ca33ef70c9ec5f588cc318517344aa9f1bedc5609c1bc432346dc0c01b48cdfb6acfab5c364721d1dbc51f6a8f875c183e2c926f2881d9b45)
(pk 8 30 0x5bbdc573dc97530eb9c653aba2b95888458b4228818df3b2df4ccbba4959e90510fd75eec5ac8ac440617217b06fcfcbb9c8ab17acce7b1de6d064d48c3dcbae4b57a64a6512aa9e3303ad77f935212b316473e1ecc80cdf9b00d7a4384efc8b37ba5e3325c8a11dac21791ae990c422e6fa4adc43f93ddec975310ae87cb786fd3e0c8a6908e4ca9e73cb5ef5084ed32a8cc8b8b0d2f755888acd284d38b3233ff08ade7c55298dfa53e8cab497853ea33a348f7aa7d8f79a24721b229453f3a6f4962f7417348e7a5e145622c590c8a531cf4262c068d5f91310839f9cd82ea33bce9ac301)))
(pk 8 33 0x8d463c03ca81aac6f2e944acd133ad45b6f3e32d32a90567d566f2540f6b908c8b5e7c4e37e2dc655dfc97688953c3de807512362c47230fcf75af3eac5569484eeb1b3438e019d864dda61466b4af43f1bee98f6e2c6ddba36c3386ab158c81a45756386caa7b9161d5ae3b6eb4e1a0ddbc56b728d91bca2f5adc8b7386fc431d34eb384361383bfc9879cb133230fd7d10ad5b0d0d37875e2b306175bc8b73bd6c7434aa13a1c2eb0c6e7bad4652ab741ab86f6fb1d6e834354d1f3484ed358884dd6e4643915643657598a247cfa615ae8f8acce555b8a6de141684f13b796ebacabd17db78fb7f53d1e572dcbe8d25ccc5d30c9ad2eb81641468cdbc1d8f8de87169bca8b6ac67f19f192cd06c67b)))))))))
(br 170
(br 85
(br 144
(br 161
(pk 9 25 0x312fe6fe2e45afa9780a863e64d631126b3c4d071b116fbb0e799078ed4a933c3619fdcea8b116620f7186e94838770981d8706d6f29fe5111794866fe8d35c63103c1c836218916f303a522e21796da63733e4a548f90efbafc8b2d5044deacf4d48fd49256d1963e0f4aba2a7aa56ba4ea262fe3e67838fcf53e1e9ec598ffc79e5cdff18b5b923099eff71a9d77335944066f96d1528312a8b42713c874a9befbae4abf94a4fb3c66de4582b8cebdf719ff9a56a8220879543b1334df52f34bac442220cda75c8437ef1f7fa329cbb85f1f26a9da4bf82ecc5c649e10788bff0bd6123b113e156a02ab14a8cc61c7e430ed6282979f71332dc9a5269c323345889fecafb904d780aa30cc5c43e7d11ca3ebf4aa5275e76d4e4217bbe920ddc9365ebeaa5620e2d49293468f84c8b538cb3bb7cbb24917721c98392a070f5845a466a1f213a7caa199358fe35c45ebf0784c82de21c170a4995209357db5355df07319bd957ecf97)
(pk 9 30 0x32250d8c5c668ad42fabcd2d67e0a97ae461cf78ed1e948187e12f14d0df3e0397629a232818ceee570529e6297c90ff37a5d7e4513cb40e68cddf5c82b3f17539244c03fb82644ca6faa43a4abb8385702e1f93fcb8f0518b3f75c61e49966619a186393722784df7110353895520f2a379870d23e83cde2fe5b3f32c90dccb24c9fe3a378fc86b97dc2647d1e0e5c93c0c61ed47fcf8553888a427f283dbf9059fb7a551924c581324d121c6e4509a52c50378875fe0b9f8d561d5c626fe8222fb99fa35dfcc2292b6232a8eef327d681c954ae88978c15941aa0aae4072ab2b17ee7091e3630ede1182eaaa52e4a555ca0a9c39f8ae61c36cfdf7229bc4ceb51197349a0dcb92edef162e7c07cd2bad9d474573e1c97435ef9a6f0b6de8a1d35e0ee7e32d6ffccfce7a0c369725bf4626ad95d3e9b05ebf0e838075b240ead98dfe9f67e3e58b6ccdc224366fdc2aa3751f92e2224ea570acf))
(br 162
(br 161
(pk 8 20 0xdfed59c7c89b3fcc47ba69d8b6d9306a75388162675218cb55bc8c3767b8c6532471dd3466ff0a4d41195d7786d52907136d4f72d55438854a9bc6e1e1c6488ccb1f1c414ebb3ac5e602d3998148b170c879d4631391f3ded5248cc8c87869fe9ae53ada22d542e33bfc3c05accff753fbe7893945e33a19fe923ff1934b41f1c679350e566a870399e31b550c1a439a13230399ed7136d101a4dbe4c679c413d84d3c59157e751198d3ca7bffbe1c3a3bb862de1aba7d6497e2d793df20a5243f1a5)
(br 119
(pk 9 26 0x2c4ce632b8ae3a3382cf303e4e327640e512b94d6125658be0d58e4797886de7fc785f9202d7e75ff584bb2497cde7b8b45c5b951e3731887e641eb8df0b8b286077b6ca278872f7db41cd1d705a6b161d016ce630a0ebcf660ba69350d7d6cc7d11c0b4d31d359c143a33b1bcc9a3e9107d10ffc0b3acbb23b661d1c482d783a3b0fbdf05dd4b5347e090eb2dfe0b9f80b194352d3c41abea18280b2188734ee4cca435d8cabb078916b5e3cd5cdf3cd456137976bf1f4cb055916ff965af32c773f0f6f2c86b20fb6a2ec16673882478ffaaad4aef6d33a690d61e1934b43f7db2a8e26f238bde860e43e8e26f23e58ff0f12920a659d7ff2199c1f9fac3aa2d659ffdf35e1d750fd7d19c1602c3ef5c14ef893fc8eeb9282e7e07ad4ae7ba49c5c38952a59bcc7f07bae1f40b7f9ba3)
(br 175
(pk 7 20 0xae4bfe2533ad5948cc3877cc57338506db656a7b9c237f31871b05cff661f8c928355a9bc5f0547ac9df9a67f2f2388899fe1ddf9661787d1886c5f745c60aaa4d47839d6fd8cb7857bc5f3225553bf34cacfe5e671c51e3733fa71c38ed199fbfd7f64d5650a255bc95c6677fab8469470b8f2cd9ab896697ece9780aac57f03c9)
(pk 9 44 0x1610bb4f29df4a63aaac88c2816f089668b7270cab9766bde24d8bede75bf637744bbb184c3e8e4cbf9160f4782524265a6667e932f11a199f8fcf6c2fecc7989b717446534d78fe4db54aa14a3cae37256cd269c3a2d20c6486478fa0a46cfcca1edfdc607f9ac43a8fe3a4ff8c644e3411051f6a2507b1c1c30ef1f37f86237e56309e939f8f6c45e567e173711da8c5a1b958a21f9894f3130edf8c58d66670c7724c4a2759093f5a78ca93bcc26db45775861dbcc6c6bbfc0e370ea1ab213d89c33cd0cf2692d98dc478542d4d979dc490aff7897e6e8f1c4367ebb08949b3f2f7b1ad6fc6349ca75c6e8b0dd26c47c3f191f984524aeff4d330dde62f61164dcf6dd40eabdfb8c0e0a5d8c66f19ca3f397271bc226eb43765708dfd704dd44a86461d15c3c3b5a0be6189bec44a0a05325a370eda07922967))))
(br 119
(pk 6 20 0x19b9fff59ad11cb50962e7b1c676f3dcbfd9962f31f4c9c7e25f73295c1e0a4b345a47b91050c5ddf235dcc3)
(br 180
(br 96
(pk 8 22 0xcb538b856cd8ce3d7202eaffe7b9294c3a3282588d8c383bf601b7861c2b97b1252bb1d7e8f9275c2e17fd264992df96ad459ab8ccffc70fa0f23c4c97fd826062be2c9f6f3368e638ac73ffd6a9719a7cb5528683d871272c192b0dd874fdc9c385c9f30e66a72d5a82e7f94659f00c5c41cd966a75a90e29e68f31afacfc260a37190d905fb37a7c658f7999ae5ed97e5730e6f2216661ec5657e8f83caeb53db112495ffd8e421bbdc3a01a0a3)
(pk 8 27 0x2d4c381db317c3a1f9d60a4718aea598b36fba2373361461f1e48ce84f6c61c1db3159ee1d0b98b6a640730e66652d8f0cb46de389af26c62672d1be7bc9549288d660acda7c6f9f86e7ba085ac38dc0bb0fe6cb250cacc59a319dee9fff1fe7fb7d6a652f17c068f19ccc153e7b899fb37bcc5b1e3315d048c888a3dcb6a5cc3bab3f2b19cc468b7c73d24c86fc1bb1034cce7969af0e91936cb4782a54a63166d24768f905bc574b8c48aa42b7fb3f47d2924df92ccdf30e6f4923d315c576f15f16551bec39156a30e36a915ff67fca857ff689fe972291ca6967cb133f938a0ae858731635aa4437e37a0b14478f0532a323c1ce3925fa355937e44f6ead70d8ed8a461acc692b154ae48f0d3ce3e5323c0e1b788dd7e5337cb52435e6c6f9125c7a7))
(br 98
(pk 0 0 0x0)
(br 72
(pk 5 20 0x23ff81c5f0523ca8f319bd2473d9c7bda9273f2d7cc31c52a7360be56aebb852c7)
(br 186
(br 152
(pk 4 8 0xf3f3e1f4cffe474bafd8e03)
(br 141
(pk 4 10 0x15a3e415c96b3eca46517ed8a1b)
(br 177
(pk 7 28 0x51147f68d4a78396a0d0a49a064fcabfc564fb7a494f6a9f83dc66896935d7e4667691982f0eefcf69f209bea441859349b94be92199c80eb5471e6415b13b3af1bb27490b87ffe0ce50d818336a3934e48a07690183c2b0c78cfbfd245764257ff7f19d05f71bccd65258ca79346c43a3b542bbf2fe0c1bb2f124e9428c97f9ff3f9f8290de28062b57)
(pk 9 26 0x11f5101b526f319d74a81daa46ff20bc524373e03926c65c37cfcb1655ef67f9603a699c4c6f73c0767e6378ac9e98a21b1c20e2b0733bfcf5ea21d5ae437541e2f31c4e03fecc634e5e55e20eb4ea49a51f30f626de549e6a26f49373cdfe479f9929c3fb2f5cc667e63d389a930532e2ab9e79bdb34cde8682a3c98199d6b7e5399f140d8a2e78ac65bc3fdfe5434261502b242b2f837e68f0e9697ea930ffccff7f24999251e1d5f838568230c576a28f88b43f657456b9180a9ed82773c3621c1abf5c99576064be2e90aca2a93db1bbcdfb37d91ff95ebdaae35a8be6a92a26b5bf0bd0d04d9d1e49fb9250d1586d4f639bc4e65b215999055c03cb8ed8ab2b16a875fb5aa3cae01a4e653e45747ca9aa01f9ff8dfe22bbfd365aac51e4de322d1f59638affe0df89ff938cf2e0d95ccc38e7d9c67136f3cee41d07dfc179761b2a90e97789db62a54ce41384eb3ceff3f17))))
(pk 6 23 0x1ef363f95e66326a09e626eb91829ee15e9618cffb47865bc671fc9fc912eb3cd8b349c51eed39f98aae62bbb1cbb))))))))
(br 100
(br 144
(br 119
(pk 8 24 0x25492aa9ec32163bc4de4fca86d4f5127c7d215a9bcbbf8b2b3f30c9f921f9658e5c328fa639f5732d3e3a5f86d3607407f3bf2a87d0fc8c1fffad470e7e4a87877e2526ca366332de6a7ab9fec32cb7ad80eea22b1799190bc29f372fccbff5f59486ad43c5f49119ba9ccfc6e5ae1e9ff307f0defd1f53cc31ed092e063453665ffc18c32fe3758f446a80e5d9ae75532f790bac35b88a3e6953a86c432e1e28a5fc41d8712e0e3de4fd1f3456a30eae0f2c5e69507a367e632fc0ea758a5c0bff118fa4a24cb65799360592e3e8be5b538485)
(br 179
(pk 6 25 0x3cd3f129a1f88a9e9aa164a0a43aa52e63255e73e28ba8fa553cd6cea1276d3e1f88955525b250fa9b03f1dbf493798e1ffff28be490781670ef15a8bef34637)
(br 113
(pk 8 28 0xc53796a631981ba5bff2f16ea0ca6bba1a13916075af62c70fdd14789ab0c06b5d7e8f9bc61fe7e567e1f43166ac30ab32e32cb8dd1f3dacb3f4abc5a26901d864bdf97ed10c32e206da92fcfc0db0e7cca4ff1461a11bf65872558ee8829620eca8f318bebf78a9e8685ecfc3eaee94619f9eca948de2c503a9d6c65c737891632e5b4d25f28b6c6953b66f18e72c500e7d4f67e8f31)
(pk 9 40 0x355e66383663f5115e83d8726ba3e94cb8f9f8ac32ec2897dc74bc45874fceb6b82f3430fcf8c7260e2ac2c072aa7d0e317fd6c1da8f89628b0fa23e527d535fe438390a5caa1f6fc5f14433fe3a0865dc2c525fa86d7d590a0382a52bf5fc2d707c78f06c4aa447c3b2e5ff9988147b11f7bff01a52bd31efcd5f3628c55258e561bcd630d164bdae1f45f47bb662986c63d9549abf25553c251f5490e858385e4d8bef10fa94250f799874bd7e2226b2a9e6c33140e47cf81fd7434aa47a532fa9353212f307d12f51dbbe56c177995445a21cfef961ffc4a3647b1efb2a0c6c35fb74b661c8e49b78ff8c4245f0fa1da700c07cbf52d86c47c6d877984aa57e313331c941f7271867670ef146087b101cccbb5fb0c07a72fa2faff28287e03cd38726de2635923b537821e3f993fb3195f57710d1a5d2fcfc0c39ab0e0e65a92d8c4f0cd26c61fcc5f4780ebf949caa9c3283e38e9161f464c60a6f37))))
(br 162
(br 117
(pk 9 25 0x2b8965a2b14abf6dfd44f6452d7142470f256adfc5fca47946c5e665ff1f9dfc97b45ebde627d93a2b5a725e0b3acd678ae24d9c998ab1f112f1ceff2291d7b94ee6121d1ef1311feb5678b87fa8b3d7f3fdd70163324bb79a6b38d567911d6d42939394be4e10571a9e551fdf9e9a9b06bb273b6949ec8ac30fbc23b0dd7655f48e47bc1abf76a5ac79c396655621e30ea4bb9febf84738b3c9aca41b225fe523c710f08b2ac4b5cc56d3aca82e3882aeea783522ac55294b0c2398a686567aaef3089b288cfc9cc319e7c9768630d1e37e34a2c86d2aa962bc49b79a6b4474cbf9e0a1d1bb2ca221a61df6efc2728a29b048d6cf0fe6784bafe63aea7dfb148a32121db451929851c826c5c633de76b9860ce571a0d63351d547f7aa4fde511b1ff1e514a1459e33cb6a576c51f10fe871d5448a2e25ea50a4b312c358a79a3cc54778890fc7)
(br 103
(pk 7 20 0x571171467ef659dcd741bfc272ce9e0d799eaa62cd76593b89b6f28a5e457f8cf1bbdb299763b8fa7e7cce1559a51298a2e1d99f09b9ae4f05de6331dc97a549016651c53a394c7708ff8c8ca64bb92079988e67d9325e67d9eb9fe9233b50bea7327eb8887f1719c78310fab501724ce5d9933c45e173cd)
(br 180
(pk 8 26 0x9b86e3bae1fb8c3a6347e5ad5df226f298e64037ae8ccbfbff2fcdcde3f68f175979f38cf38a5e1bed1252bac81aea05bcdfe467ad962ff5d8e37aee48b688998717fe7e074dce7679bed9817678cd9f9bec75ab1bfceb25e617d6202fcd7e1993d76719eb57fb9daf09b07234566e889acb1c75f91b3cca65c663e7e05f2ffc87198c4576518777c90eb57f95fd6926fb3d388b755913c328c939fbe1cb3d7253381a332fbcd78665e77)
(br 111
(pk 9 28 0x173b78acfcb192532c7e33d9633c6107eb1c6b894ee2c878cfcb13cdf631655daf07ce583c76c3144affb14648760fd96cac99162a8b88a52c9fae1d85e3c5fe589566b21d7eccf0763ccb07e97ccb26671e7ee105c3e4ee9c3d83de13e427d90eceea926cbf1892723e2bc76610c46cb66cab13cc5d5231088f94a11438ee07b86ce078ed8625a7e1512966798a52922ac466bf22c3b9a84dd931b86f1228fa8f0edbea93de33f3187ef1b24a3b8c83f2ba6cb2d78aac312ca44b243ba712f7cfaf0a22ae2e597f6a4a1f81f94b21d9dd6247da81f94f63e81e251fe7e7ecc48f222abcd9c754ac337c1ed2acc3f7b68b3453db1977fd45fe5f989652cfdc23f3961121d978eccb231b172c65cd32593bb3f10a8ec7d3f23f0efbe60f544ac50fca29f227a0dd4f085d4c2b6433ec8c4ece1b7d24d9cd24b5ee30e58ee33c7e26c9729659c65f5c3f114679998697eea43a9e7b30ef13a92a1577c85cce6f966315488e7567ab995546ffecc518d2b0cfcf47c91dc4e17722e4f9642a1acc9e0c3f26ddb4a65dc4eef92c8cd9fa685c5987bf607f9a6c77a6b23579303d96bb)
(pk 9 23 0xb5928f2530c8e1d31b288a683b4659218d7cd1de59973081e61f3f678ee255dcc887df23f267fe48a5da531aefe6984aa224621b5e5ef3b30d279c194452f30e861d4dfc879767b6984f26e189e32ce2d59fe5d380b2d6491c3a19e430ee5aa8c976e319f94ce479dc5f919d976e3572c8eef0a4f39958dfb19c88b12592e73199d8625a7389d4f31e61eb5316487ea26aa5b286865d8bf6caa20f37b1c3aaa79a28e70f138a2ea6f6fe1d5f95d254ecfcb2bfb532d949b47a56781ff99eda5ed99af2ed95c6928f9a32d2bbe4c38523b65630943c885dc9fa9392c7cb71b9d861d7fcafd770ed9229f9f5e79370cb53227a9d9eeda3ab3cd7bed88b8c3a8f3db65bbe5cef0bae2e26b6a4587d3db47acac5943a1dbaaca1a2517d1eb1231f56acf07b8cb14d48b0fa0f719ed874c9b318cc9e16bd679c6592bb11d1e2e2273f99266965d4e14d73be1d30924cb66f311673719cae8f1dd24c333)))))
(br 164
(pk 1 0 0xff)
(br 180
(pk 9 29 0xdec563997fef16799b0773c8727d5d610bf6a6880bc72d5e22f2d58e3bbf64507718ee9c439f88e3653a51bfdb552d2656f8c43af4ecfbf08767a31ff3e62a39140c67f380664bd1d87621adc4edd3ab9beb2924a1f59e5398b8c6785f3f0c47767e0625f956484afa492650329d9ef1071ff944acfb10ee5d667fbae9273c8cb363998ff57585291081d6637799be1c257175cafd28ae667fb198b9b59378179879c43948cfce3912612611165e4bec69df6c066fbfc7725e497bcb942b32cdf82fce4ff184bdf9b2fbc4442573229e7fa8b37b610b3d6a0bff8ee33ec95c338e0f37b8faef36719ecfc061932c93b89264776719eca8467cf8aef367e6e8f1bec4432e37c672c1d32b3c1ccfd621e0d675d9e42d7994c5cfcde926574b9afd2b211a2a5da5c6f10183b24dd7751d59f7e0e8daa435f8a8b3a8783594dbf1cfd99e5719aa4a619ca0358a3da5641f6a034897d47bcc6e6315fa865663c714c5ea5db48dcb3a73ff8dfb15c6c1bb3de77e19f7e6bd969f78bfd8e0f6faa43283b3c07c79719ede2cf3f33f331be97226398a84dea92b89b5d884dc4207f32cd9c5d87)
(pk 9 34 0x11e6a2e6d75890f8e5aa0d8fbf87ea2472a91540d2a2d545e6a603b1fc50d14c4e2a6d42f78de99443aab782ed2bd2ed0d23f7f0fcbd13df833daaff7f19bfcedbeef31464a5714136a76f4ddfc66fb94d0692d33e34a7e4a6909aa4d2d73243a7d7d0fc8b538dc61cd5a6d52a1bf9efec547874de620e836ff2ecdf5c8cd96c3b1c61f4d916b3e01e9799a71c664f99ecb184729fbfa69cf4e5f9035864fafe8f37acb142863908bc8717c36030fd45fb4a9a5bcfb90a3cc66206d2a6f3e6f58a1e798dc6da9f2fe1397fd7799d7336f18e932560a927eeb51bd092b4f34d91892429c55482e7fd49a9ef01d662482747c7630c1de641fe4bfd229a10c8fd1eb20a5aaa525390524e3695eacfd8a625999ec76883d637019d9552aa7af4f686a9c0befd8a2719b0e09d9c035d828cf06a9eaae2fc3fbd186aa127618d8aa43a8bc4e733c1a3d64ae9407118cf0bbc20ec6b962173180c8f2c4907323b8de1e430c62701e90c7a5cf3295668aa0bc1f1c0bc1d2a33f541e631dd34e7b1cde61a13160c5557ea05f71434b1928367e1f9764633b259924292cb9fe0de5cd86f7dca2f30bd067fe7f3e463373a4852b0976c72cc45a47d)))))
(br 90
(br 144
(pk 9 30 0x8fdf8979a8bd2b62c70797618faf995dc6a71304e3a0a1f7fc61861e918c2b15e2b50fb2e8220c789ba40b58bee5fb0ca2fcddc11b0c443aca131388f1f4466eb10e82937fe099ef26daf5212997756ea6b8d1f2365ff7dc2f115a9362f87d788295d2897ff6ccbb0bbc406a9744c3889a729d6a7208757e1f45f2524ba1ceb20a6916b5d1f0ea9c143edaaa8f3414785d7e4aa72888b284c464a130a36250166da989fe11f31215482c33a89a0a8c3bba528f31c5d7d0e814883ee5128dad8128d770198da437fbe7e0bbcd2e550188bc2e884b4b3f0eb284cc3b7ae46f214bb4b15345f344060d1f32aac7290e17f2aa5275d8cb8ab8e058be4bcd25e554e4bffb8d864ba534aff3f4790b370944fa20c76fb17848702d2a4a3930fa85e947d1826ae26137e537c6ee8a3caa654afc91b661fa9d6c970a07dca5507d0ab125bb96b9bc85d12358b152a24b510ea4c61e5134aa9e4acb92fc66f34cd538c33732a305093b68f67e576298c9)
(br 162
(br 164
(pk 7 20 0x7f9c7f92884e1717f3a1a7e7ae71899f9e18876a7e4e25a95c7d3c2618afc37e6498e63aba49e1b53b3ae38b9c7777c8742607a724e7e9a30cae823db1bac4f26c5b1d25df24a175ef6704e652b945556a22bbffe2fcdd9cefa520b4c6a84ebff3cfc13f8a3)
(br 66
(pk 8 29 0x31d5c02b9f81724ca95d11fdfb249b8df6329e3c0abef02bc7e57440556afdffbcc1423ceffec5a9e451ba9e497ebef1f4b11f88daf3fc47c4e49c986fb11db4920992b7ad40b1fd8662894158627f9fa3cae635fc139781c1b232bad49fbf63731a3ccfc7e97878261f9b6ecc091b8347178bdb12a08821353bbe3887d37910471c5c32f0cdb42763253c9bf275bfcc30b9761f83c6f2ff24140a448d9ca77991c828b)
(br 220
(pk 7 28 0x1ecb5619444c6e79aec99aa688352a3f83c61b185dbf9efd5e24a6a42889955bcbde51cfc9224176ce09a747def09ab934a7ac135157015e6ca6dbce228bbdb0c336dbde44676f814c58ededa43b866f9154f67e93f9c731cdeb50977ca7a5478280a4a6bde2a3cecfd95188c8a13611863b09754ab7f3451e09e3bc5d12895d4e538e8251851939f9265e09b791e6f4147)
(br 98
(pk 5 16 0x1341d1debdfb37a3d93b9c9b78874ae41784ce63)
(pk 9 28 0x9507e65e75a83fa90ec31c6264dea3897f7454e63f3839fff93ab79f9fd95ce77fc794f129abd71d6a159f9f9e260a5a9db0d8d721cb5ef9db5ef73bf230ce28f12d387e5767f2438c1d62cfd251ec21f0ec36987e38ba21717fa8940e1409e58f32da98f6162d06cfefa2485e432edc6c35f51ef322cc6cfc4d92071c48b53e56f8077e6b1341537f537d9fbe4c3be73fc14948c2b55f50c26fc90ee69a76177de232e68ec3f3c9bd7af7c1865557fa185abd4f66fb3fe1bf20159525f27d56131ae8ed309b3fb26a20e709e522cca2e83ea126fba2cfdb37e5fef93ef939dfe18fd79d29cf627f8ed5ceac67ff445f0967ef6c69bc5c627e139c7458b783dfe570528a930db46da9414e17473f7ecae3f97de9a8f5a83dfe1be7c945499dea8766e0492d931b82f398eb53792b9d865267b6bead5cecfc278658995b6ad549914243b8168f71ba27b7ce4a09d060d67fe6b107349276450967fdf35ef1462a66bfc4a14de82754bc2eefb6645914926f67f7bc14459e226ef9bf7d5858b41bf27e49a83d7d4d77c2e45a3e1da4c9abb4c2256f1f9c5d84c58509a0ec988c26577fbf3df27e4766f3a850922c3a5f5159f8bef6cb56367)))))
(br 164
(pk 1 0 0x51)
(br 180
(br 153
(pk 8 27 0x599185d62b50d90e3482f2a2f83ab36385e0bd0ab90ec558f387f07314ae46e79711c8ce74b81d480e92df125e6e72b23bf0ae49140bca5d8be5fc9fb8c7f0e8dcc60301fccdf5491ac41f7231fcccb7f9f99f857fe2ba558ab154e57ec4c6a98e63c7f38d692eb995ae2630b8cb856842e3a63ae21d23570bb79e6a936647ffabb3f4100f95fec50781671b9d5dd77452e02c4cc6d241220bede5706cae4d97f37c92333f5a9b963fe114167)
(pk 8 26 0x300df91acd7115e49b4c0ae1c18cf8b67e6daa4c67b519f9c5715d95626fa5f9dd7798c5724b83aa4537f9081dd73af7f8e7fafc0e31d2293b52987d034de2bbd668829168fbc54e4387e5724d2b5588741552c718e7e5a90badfac5537abde0f0382a558e6f2d7285697573db0e9fb5fffb3bdc2603b4cd710d644944bd9de682117fe056522c1a8ddfb078be8f0fcaa06035043a1700f9c0fa570323a3e4fc1ee185caabf75c4cbdece33bdcc59a7fc8a8458f5cb9429848e8f8fe1d25a700cffd565cfc1b39733abc967e0f110e84703652ec446eb10e99ffc33a5fd86c134adf88f58b2d9fffb4a9d04ffd32b3552e47a4a51c3bfb15eb26b8fe0eb312a1b5fbc46e439d99c1e427b9aba66f39eb08debfc735ef35aa3))
(br 98
(pk 0 0 0x0)
(br 186
(br 152
(pk 5 15 0x576990ea97986cdecfd24df5ebc43f695c94f67)
(br 182
(pk 6 20 0x1ab8e635a836c318b28c32f92576972b96a73cc319c5c2ed873b7ef53d737e25d872a187619441c63038996a8d52a07689e29521ea461c0e55c5144287d25)
(pk 9 32 0xc6df69051e7aa92412983dfe37718290efc81ef48ebf0f68317a4c7c5f9f36b82f068fca1da25eaa914555329e140be931b01c8eb13d87da85f2f4671f90ac92d7dc463a79246c14438797e0e958662fde02f3b78639fbc441b0c1fde9054966a07a2863fb10f4f7ef6a9bd9fbc4aca7e38b567e68852f59154f0d98b1c61b7d48631e3cc1ae9eb11aa5a85070fc7b1b4190e5a83d1f6a86d06ff13087a798c215d359ceaa3f90643a52e415edaf7618957ea781cd13f2f7789b8aa4ae79880bf749745c61faa7f605cfc851e30dbd8ea20597699240f8a2fd861db01d446fea3f75c98c36c3354364721d42533d61b936af12a57ffb2a65479e58f0cf7e17ad746abd47a6a1d1aac379ac45247da61f8dd1e1d6aa881a6aa1186822885f4f7886f1c491f2261733a3c5f31d55f76f0edaa5aeaa439cf15b4c274357a6347bc5fb378df2a2f8789372170fc1e13b9df763926691b4a545f319043a03dae5aeabc495a91463c956f1bc61c94adfcb88c51256fcceb1921b0be7e06dbfbfc5f0bd47158702715b1c1799c1e2bd502d8753c61dbc26898751e1761cde9396ad30d34c6a438cf2a31e28c3a54870bc5f6525649058aaa30f520a4a3157)))
(pk 6 20 0x49b96504e166754b8c3b60e8eeb96b24136337f0a1ef46c3479bc9246b94d5e6f5e3b9040e9ae777c85d9b7b961cfc67573378a62c7)))))))
(br 144
(pk 9 30 0x34133c57975e98ffcff035a86c46cf9f3fcdc5133f28a27629c16145f799526654fdc54ca83ccb513db2bcc1cbb8f60e9467c9153a4372249678bef328b1dbc09c0cc4caff4953d6af31991df84c06eaecf9501efc0fc508d4e761ad6ab115e9e5d85dc64388b17fca76325075bd520d9888666239237a084d6c0369199be979bde165254decf63afc9a76924d4509befd4630999e3f00724f365070edc81f4666881d6af358bab2a492ff8deff678c5720d4c5b7d61121065cbf331b80795a9378cf5703d44ef9161f95cde9ab2649cdf31aa728eb2a655779ffa48a9cb7fb49bef317c6649c82929f1ba319e434d2c26e035ab8c5f1dca236d076934a096a6f330ce49d9e653e296d718dd7efba1a22a94d199166f2b91dc92af3538160f2ba498e06e319aa4826517f33d22fed58e1ac820f6f81ecade2587)
(br 162
(pk 9 22 0x1d2d54e1385f9c663ff2a7d0fa0f5a894bce718c5c17f089ee8913a85dce6f1989993b28484c4f0e9962e337856a73b18fce778534d785044caff3b0fd5c51965e21304c8bdb5b311a50fcf6c6e0a1707f939c4111d03c5d4f539366a13dd42e22461505ca0bafe11b503ff60e78994885cde0bd708c887d2ee8f2af78ee235101e376dab15263b8e85c3f1441cd39c695e613ff4bc366f05ef96a0a6332f7c0e23a709c929de2eb90cf58fa54b7ba2b085c3a821fdd7584db48b32c154fdf0ed4ec67387ec5ff1f970d7e58519d83e8da0c3b8689c376bc37cdf8e574d0f268158fa847235731f8966d4eaca1f9e2bb0bb9d4eb534453fef0fa4bc3d62415a8298d613b12166290509379977e943cfc528943fd975575e9443b3c6cb444a3bc73be77c433b31856685ec9d48e96c99e2938957f6a437866392babdb4f6c4525d76553ac247050e85f54a70e36a92f6d79ba87d02cef8522dd73db5858e1f85c48bcca0e04d398d7e4a4113f4379a4acbfc1e9a4d869f91f44365f51d41c741d4d7b623f39d71fe4ecf)
(br 164
(pk 0 0 0x0)
(br 180
(br 102
(pk 8 25 0xc38e8edbf9ce75722d6a2b987178c4946f2bca4446f3dd0e2b0eac3fefdb75624a6bc61f4ba21b5982b599ee821d65587c50ac577ba1add6991c0d3cf6398e41c5752a4956ad36fe6c0ed8cf9cfe60adfe45bdd8b22b14453e2666c28565f5c8d31d01ac398f8ab107fc5cd997f6598bd9f4a15da8392a63f3a34915c5643bcd7e79e592eb1c717cc5750727ec27537b7c072b9af02c5e4ab14286e76161c50b8e3cbb4de2058acd11ef1b86cae6fbabcf360bc0579e3757598714acf)
(pk 8 29 0x32c1ccc94bef5aac5b318715876b2ef978be4ffcdf1ddd11fe45040f0af331c441f74d1925cf0bef61cae920acdac263116546a06044b9315afbd613c9ba2ca73f9c63e501afcbef3456a3725189bfd437ccc8c877892ad5e60a632fbc823281d887d3db0388cf8ffb16bce77fa5e635fb1dd50d133fd7e31492c79c82575abdc2ccd7f387b2c629f2122afc7de05a9335e6931cf6c0b0f2b84c0cc735f2f0c380c0e9f66cc99b8cbf29cec6efb2703930e44cc4701c898fae19ee8c605c342cf9f6606cc3b8c94457eb507b9329ce823a73cb923874de570fc824be67987d73b3c30e6bdd456bf37c4ab7d67cedd43422e1a4a4d75a905ce632239e23d739c4c2cf9d9eef8326ebb1cf78691c7735eeacad9e4e69f3ff17))
(pk 8 26 0x1ee0733d8e2880e37679bc1c67f2995ee6895c142603ad4c41f4ec67bfc6792ec3cf92e0e3126987b5315a228bdc970a30eb92e41ccc261872b051f8cf15ccf7f84cbb7898d8a1aee8f38b81b61c66fbba2f32395c9a2130fc14f5cb96a62065c919769241590780c660a1fbee37bdc3ef5c030c41ca2688376a570fa47522ed2eb25161d2f94824201a5cbb7b630e9757132fe49f06bd8828c3e28dfe201d4830eae5178a16e8bf61323494b81da8c3b19a26f9efa4b927cc4de92471ef4f9b0ad7294d2378b8a7b0e2704fb8827571cfa90a25739e2e9267afdd1b28301e1a0a132566f1fa8aeb311))))))))
(br 175
(br 100
(br 161
(br 144
(pk 9 28 0x13e0182d2a4a55117e78fbd8e25536348d178aa0a0b17cc3b3cebc8d33d356bb8d7f12ae8b3d94ebd192a094efff1ac71917d2c1da56ab1dc6b31c6eda9ccf7456a46ff7e7817ce12a1caaa92cdc29f58d722d6a5fcbe7fc1e1b5ae01baad754eb1ae335729d79362fd8afc6fe4ad52123ff75154ecffcaa7055fafa4b17d2fd207205ec5ff739fd7eb147d2a73e38c5c63deb5cfb23f31d40da4764dafde60f4f9b832f3ad97f718fe0f2526cc3a5da4a7623fec437967d8773ae57380cc77df984dd8bfcfbccb2c56c165e2d9d40cdc4dbacf83779adcd3aa68354d415e14fb3c6380c0b3bbfd34f0d8bcda40503ea0f3af94a79f6f84b625881b1ca67d91107d495346ef34f9f606afcf6031e794f26bf3d99e862c7a9ec07cef8753b66841c4f9120de661d7ee3eacb054db9)
(br 153
(pk 8 23 0xfc254d4699c3c8c8a5321387cd249249c0fd0eb0a53d91443a99250ba3621361f9449b56385d4ecad50792d72673710e4d6058e12b97c537fae4ce4579908bc03bf18e2f5f85e3dfe6b111636374969ca9706d29f0e251bb53f54f611368ab91346c0c753bff05e9725dfcb526c06b09f6126c7d51a5ab8e1dfe76601b94d13ed2ee35a8f7a0d7ea94e9edaa220325420e078eb6a79a9a6c24cea857e299565d0b21caecf16bd4ce224675ff2da0d614e92df7718be9216a8fefe9b2c2cf05ed110e3646ac612349b79e70f546886fd6ff37fc9d522e45f2e2d7551a4d9e7a512e1b41a772907aa7c836060d9f)
(pk 9 29 0x2d54fd1719545f6591d89bf81ffdce6f00676b0a0c1a9bd3ad292274eefd4e4732ff407250f231cfe737f14d7d4b50381eaa57fc0373aff8c53d285e8fa54e13f40d144edc8ec867d88abf5d53bf49649dceff5311c893a5973eeea036e93ae7a0e7cc4ff65e3aee5733cff24acc4933356a577ac2333e62f9f0ffa2cdc2195d21c927ecd178467cca80f8a14ff46c4a79859d02b7926ff1ae36aa562ab63a49bcff03a4e59baba6abace49bebcff3b934291dcebf27d37c8e27a557ea92e9d46d63c1d3cff4d23b9c96f67e40a6d418ee0d0be59afdaf26cf98a3b1738c179a38afdcf772fdf9499d0d7128ae14cf3fd9c5f4913f17ba23acdc75f98ffa02814fe3e7fcf3fd5f9d8cf79becbba6f39fe76dcef3e318e141cf5e5dc65b37e5621954a2dfec507053792f472efce9f2619a4dabcb9388ee74f876cf0780f3552e3371667ef9814c98e9aa90701fae7ed59d51c4d47558cb1decb16392a988e4d06817247b7e4bb7711dfae3f0a74ea7b5dd3a6567df88e969b5b)))
(br 164
(pk 9 28 0xcb2a88cdd2f110bc649da73f33e5705f1e0bc2887341b67fc6594ea553cb73f2b2e75bb3de69aa7d898eca1b1d838df33d64b080e763c2cf0ae716d7fa5127c51be36cfc8f4667e2f9500f710aa06ae63f8cb92a38877533be737c4f7e4e75d4c2dd39d9de6921b9919e6995341626b3f2c17df815ba8f79a49756ef125ff0ff4aebb3d62fda3d939fe96252ecaa5e37c88977d1759d0cfd8aa57e7e31e636950ee5d24e68a7dc77ed938cfd52550d6e786698b1e7eccf0abe889e6290cc910ccf71a54bf8e7958f5a8ca68664888bc1c03c941654ec4e4ed7e9ac7373146f3506e76fb3d7e4e63a6db889b22be897c41bb5b219ffe0f0eafd7dcfd6c077980cb7f13af1fa40effd7e07f867dc791b14e17dcceb567e70e4dbc45b6fa93fc3c6721f65f733b3f06a92b53556a929d4797428ff2188b2b3c1f67efb99c3afdfdb16e14ca9c967dbd2be934dcae33d6a2bc90da3dfb63df8b2968a4e8ae3b0fcb8df524aaa4152edfc9fad44f5f46e4b339148c0fab9bdfb7dd25367c7d)
(br 162
(br 123
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 179
(br 119
(pk 8 20 0x1ce4a0bd6f06952a906a63713c17a38161d1e28e24f149ff17a9c0b23789368d7991ca7d21bfd4f0e9b4175b8be369ed8718705d665bff954df28d49379ebe548e1d97cb7f1798b33382bc45c51a26b79a6c0bb23cf590d87e672e6b4fb7e595ab74a6470903c5ffccbf4dad56ffe33a691cbe590a6289e2ffa12736a0c49d4e7c2f98e3f9af3c50c2ec565fe89535cff3b96f0b077ca2ff385f4d9e36a7fc68fd3f893a5551b87f596a9eefc7d)
(pk 9 26 0xfa0f3fc28890c2e62febc45f0e84aff85c3be6fdd95a9e7c63704be6b53b0e814bb65ba9d01724b2f3d9c0f7885e2fb27499c8cf7e03fff5f79fedb41f4d27ebea5e172748ad4fd30e17114ea51be58ebb7525ebd3436769d0b897a85e22a7058f2dcfd5579305e0db7e49a7aabcd1fc324b2a3135539bbfdd7156ac55925ad358883596152fbd8bd5fb6405e19ef32aca32687767cc4d75486e301f1ad54442febc43aca0ceb3a94b31e3d785c9cb21afc49846d572617110e85e9d3c9b86f61da9f3814d9a3d561b85157864585ca4fc593f38774eff65a581f2cdbbcc717e9185d6a2f9542f1b92cebc99f07d9da75d43683b24dadd2a7aff12a85e5942a9f29ac870692fe19fe59a7d49fd95693849dd60d2b8e1a2950bdc39c93c1df1829274bc656a9cb382e92a779829cf1e73b7ca49bd78c3f893617d274fa32279b8901477ff1fbfe24aa6f4bd4e7fcd4f9fea679a347))
(pk 7 28 0x12853a6d2b7b8d1e12a9e38da255d2591993ff82f5ba0f54dc4fceab7feab51e787b47ca0bd292dcec9c2e0f8d853c95ba39359f3e23f88d5e73b6e81674831209f24290fa438fafab12d4c47d8b9870e82f3443b7c8524b0c52918cabf3ecdc6cbefe90c3eeab8de205c9d8e9264933e545fd8ffe223bb267))))
(br 169
(pk 8 28 0xd5929dd2fc99e83110cf67e6765b0ffaa7258361f1d9fef321d6a67ba85eae975b89e2cd14b3ba0afda544b974648e7fd923ec572344b2af24495707db2cf59965ff8e6395c1a1da7d22bcccf7ebc51f4ab1c0c57ea0bcaf6a2ba58956780f3f16508b3577ec96c779b399774496436c755116a41b31379d436d694739e7f99eae2219e57ff173d7d50669033a977f4488e92360da19f99a7eb38379f886742bb3d6e3e9bc47c5f1f5f9ef3054d49fd94efcb3f315492e5730e82adfd35d4366f0f8cf4b19ff79f12411b2cf694d4bf93a36a77dc45ea0ceaacdabf684221f5bb74433e4bbee4b7886da406437eac8f9955844f5f5523107)
(pk 8 37 0x57b7b2279e4cba1f26d0f9fc81fa73fd19bed25bf50bc0843e2f978f15dc22b99eea2467ce9fe12962dd5c3eb7867cae7e7f84818cf112544d882f09450da07d081a8915e9d7207e6b49549603378507d370cf1f4df4d25a9e0337424de7b6a790d353537dd4976e22ce67eb2c3802cb87de24b2a3689e374d54e0e386dd4223cfd6443351b80fa4df7510d399d34966f1b3f457095b83521ff4bc8a61c7f87d18afd467b781f9a370dfd59c47a4277ab3a1b9e01c2496679567f5233988b237f503baef1d2952e9154f348fa6fa68c41f55e485d120313c8d066f8350354f0d8260a8dab27f851b8c4d2122eb0f2467b7a6aa51c30fd4848c0b4e79e9124d87110700d4b2412ae65a78c537f67ec97f79f)))))
(br 95
(br 158
(pk 9 28 0x950f7fbc7f40fe71fc6e68bf61306c3eff617afde3cfd4e1255ffe66f2ae49d5180e936a22d3e3fbf6922b3784e9d8e5733c8d5d647643ba9ff2eb14f9be3db1b1b9a2a9789ff6a2bf99e38e29efcb3fd06d4cca620eac51a0f098be59fec2fe8caedd1b877079b61fac85c745f5f876648d74f84c17875bef35cca89559853f47eca966152f0ebf69f1bbfc322cc757d5fd39959e5c834ff92b5098385585cb3eba49afb2a72ca319750cb2a7659b7cea6f87155a491bcc8b5f5a7affb20c7ed906bea766254952ca859d8be178dc3667bc4b2f1c75f5e76278a13ccaf6a37f1bf2a1aed573c35c56a64c7d2420d2d4b56fbc58e570cbf6a765ea97239c6ffb2ae279df8df1923e4fce243afdf7857d3db33d251924e209fd3befd1f9cf94d790c1f8985c33ec8beb54bcd7b4dd42edd41875cf34e7750dad52552d35f87ef1326398e1357165070ae8b33c772677f29bc3aab2391d38094de703c1c2692761409ab82a481cbf9c253bad7d5583c127b0fd4fce73d93fdb793ad86415e7f7)
(br 164
(pk 8 28 0x2cf9cd5fd4f5fbfc0f4f93e38f7a725fd0b6da73bac7582c4f1ce96fa21b9c0b22a95a877c67fa30ba948fc40af10d9b897be1dbcc14c5f1b211ff8fab66ae92767c9d971ec870ebccdf07db20701e5c0f0dab2df7385e9f4f6d5029ed4e3e92e76321e783a52bca9640797bf13f2f8a31f9dbcebb862571a681d7effc9d6a5d3af4e538e8cf467ff7d6c4af38c9be461bd24a92bcee187d3dafcfb62b2ad6a43e05ddd75caf2e0e4964371afd6a1d15ffc8c377d817cc65521f4ffdc4a321f4ae454fa5c0f24789f91bfe22f2547d2cf7c789992b60d701b496b529713)
(pk 9 36 0x7d5c252f37c1abf24504daeb2b0cabf60965d221fa9ff4f05ea79f6439c352b51c21f66bcc36210a2161c61e48ea0efd0939eb52b91dc9251cca9a2623b284d2afdbfcc4d2de07d2c2bfe83a1f01d8703edb15e68068cf0a58c3f567cf8961f7ee7b5fb9cd20e2ff17c65ce1342f34913d64c7f8bfbefde49dba0369123b05edfdeb58bcd2baa24abf53fda22bf8926cad4ea83594f8cf438ed2ec38c3a5cb31b1dfd24b07de21b69b2c06f31da541426ddc73fd3e12678fa73a7d8ffb06d3ed5493edfb5f497951fcd2b31db2c1c4bcf98aa41f5bf146f5927427c4fdef84c4acb24926eb57f879cef8b75a6830e9df12ca09469a3be71678164ad904bc4b321d1a75e149a2d52ea9c2f0e8f3efc7d1fbde677d189298528612155846d2e8cb4dbbfa11ffcba4b4ea34cba739e49b633e684f2705d94cfea2c8fa1221f8cdceafd2cf3855701712c9d8e952eafd354f0dbceafc33fc870bc14366f15d183eb3c467c64fce46c71ef585a69ffd805327f5ee1baf39068c9653de7fe33c7d6298be20553e48b339c5ec383238a378aad76d6ccf6c93df39d2c2ea71209197389813f34fa337eae76075b)))
(br 161
(br 144
(pk 7 29 0x16617cd443e69d53d390d7aa2b7e4aa05a5d7e4bd4fbac78602eee42c8ba278519e6df5394f9c1e9a39faa9330e6fba285aee4a554aaa52e5abcce75df487e0fb1166db02c68b346ca09df8956a95d5506455fbcda61334f51798e4aaa95c151af353ff3cd8eff0fc454e2f81638bf48606b6a9ab663893bfd67c6b9)
(br 153
(pk 8 25 0xe75fbcd1f39c0dc62f8f3e72ea52754cb53b69817aae53fdcee18be69ea0e7fb6cff2207ffe4503cd16bd48caed5b9195095c25cbfe708879e9c2b01c066fea22376a91b9dbe73955a7f4ff4b0c7b9070f109733a536583c969a23f708b0717c2f2bafd9cc7327a79bc871ed18564cfb1584df9aba5c0b05f7268b4d52bf1306f8e0d4de4338e9cbf462f95cd31f8893bce04ec9cd03d6a9b06754d23675b)
(pk 9 32 0x7b8380ea786a0325a168d17c8755da87e22a77e88a9c83553df79a05e59e53446e4bfe019282b394e0d53a5d2587cb2fdc874a9bcd5dff4cab4d7e9bd724b75339fc4524f5132499c5615efea7df8061df52e84cde1e01d736a9afd3383df66aa320f9cb573c1bf6a8f9e79f7bf83dfa4e8ada21f9cf258344b26b7261b09cb80e7dc9614972d41c8b2455ff3bfcea65a9721eed69e53329574c1cb5709d4dc4692e7d24e5a61e1d9ef034b953bcdf739e67034a646ba690f9eae77990e06853af18fdb533b9df77d80ed32ef7316395c75ca58b28c7fcdd166f638a77be49c3195097fcdc7c9918fdfa058be17ed57e12988ddc33e785e4302dfabff31d51d399488cbb502d25e6ff1b92b8dfa312760ca64fbd5dfe71ebd2aae4d8ffee1ba8ab3910ff924b8dd753b2f99945e2f9ff6abf7e9d8ab39e75d42a9322d9cfc8eda637c0b7db4bc8e233a31d35ebfec5219d6697ece266553cc5475abcdc63732dfbf536234299c26312c7285e4d8beb502dfa1e738fdf0b9e612c43cb15fd4e3b8a734834dea7388a9d6a8b029d59dcef70f74597f7199c456293d7075b)))
(br 158
(pk 9 32 0xb5ff638c5d108caf265c7f078242f87ac56a5adb852718bc31ff05f2495388e37fb156d5d2fce0db0bff342398dc8b91e7cfd712425d4d53a5c1cbf03d6dcece0f9b53380f37e703b6ae17448e4e786e143b4dfdb1c7f18e0ffe39ede04f3f98aa12ae5fcbf52d52417ee0b99864ad43796c707874ce1663b929a0f17c316715bfdd45bb739e1412c75599c1e1db1167c60590c5c84b9c5697584b7258e421d073a919ce070bdf7cc6383a6d3925bcd50957077076585cce9a1d37bcfef944d8314676d8a477fe5a0aadcb63b9057cc37a787e0f25475f7118563925bc92cf9f85f893fb281cb7520971bc4de70975b8add6acfdd534e795ff45a891d65ed3a78f7bf22ea3b152e4bff7242ec995210ebfc9573d774dca0629515cc2b539e9b94df55874863658becffc712ae78c79c1e5a9b96226d308af283dc6e8bfcb17090d8a5f5db356d52e1d6382e7e2e86edc39f1c0642256a7e7a91d4f4d49f333f14fdfd75bceaae09a97ee9)
(pk 9 35 0x654a83d7d549874e4de4bf57ebe86b4e9edbaeb0936ac25e15b15997494c8eae7fa285b5722650ff1f56d5c369a81fab0aeb73447b111cbe2b8c57fe624e59715cfe27e1eb54609692cc8ef31d0ae2318baa75066fb157d69bf3f287eb6471b8ae9ae65e8915a5bcd54a9bc96e4328e29853ab7aa8e3715966ff15fabf6979207df3c75cb4a9cb273556490d506754511133143db7fb147b6aae321935d99e60fe5570b88b0b9106a09135575934a8359d130283c57ca36798ded56ccb6245e70cb2715e6bf4a9fb1f5fa6f251b83e061a4c7152c1b86f3552645ad5345bdd15ab8251562bf3281b3bee0987b69ba32486eb86e552f5394c6e975b88d877e837d57d5495492e1bc52e1ad1aafa6889695cbeedd019173f057e7354af252a0a0f80dbb8aa7889bc13fb0faa9251ba1047e685837cee8966953782bf78ae78492cd74f6dd752553d6ea94a8dd096c1c423ccf6de257e73cf54aab5491c7e6cab5ff04cdc371d7db4bc3f8dd2fa705e442af3d58a7859a054eb38aad32ebeda33557e4937cfd6ce32367ee70f9959f8b7c621ff8e224ee357176ddfb22a526b9f48a791535bea49d6a81cbab74b3f72f77)))))
(br 100
(br 185
(br 162
(br 123
(pk 3 4 0x24d39bb14cf05)
(br 119
(pk 9 24 0x1b88636a839f5954631d27c1e7f3d606aee9d2abe1c5c61c483bf5deab90dd7571745f27a754eb5dce460fa966fbf253e7cfd12949f2fa54ba178ecb77bf587d090daf47f58b7f5aeb6817d5c5e46a5b7f38737d8e7934f9c21bf132ccb32d0c3a22174fc246f7e3866ce7c4bf124bd9557a59bf57057ad621b66b82fab85f1d15fd622890bf3eb107d9503b3fc31ed3e2b8fbaabd14eae66ba7fc43bb5df632efd663e03d5c7f4f8bf5795156d7589352a3e13ba03d5d3e92ca7ac2a9c96b5c362b82fb2bfd507d7e8904e3966dd1fc5268979c2ffe81fa285ee74312a72aa32fe8af3fba4f82c2fada2bb0e0a6fd861f65723492ee28b6852c4523eed71b8162bf8935ec1dd3a98e7574304df94e8f81a14a0cba7b5fba94d34878e078fe4b75c2ebd3db55547c38be86f126db32585d34c61de9ce10da3e129237054a0502e28bffa22ac9be27a0df9099f47)
(pk 9 33 0x29a5fdb658bedd12e7d4e3b89614c38c975faa7afc1cabb66bbb1b547f25097854a4af25c64f92a2bf57ec311afcf58993ed97d560a1f57759ca12848fee8aad64bb3b5dfcc1dd2a7e68c69f07aee551d0b6b2b0c64dde221a7c4a4315e7d65aa25119a31ddcebf8a2861859c94f2475e7d3ae8aee8f9b6ac56477c50149514dda781afcaa44a6243a758abd78ac4c84aaec39d729c64defceb98778bcc656e243cc8a1ff8cc3ab5f8be4304915715cccf3b14bff44f8d9976b26a99f0918b1ab8ebfc47f4ab287ce3afc3f7442be55503ec4759c3297fec923b8bef335e7db1596b7110ea7de28c0491cc3afdfaae0ac7330b8973e49cdf5dde67b6d9ac54e463f8ddfb4d78b5495963c08a31d96db940d1b8c8ca0d220ff99af4d538245cca6fc786e238f4b2fc07d59944f9b38b3e7d10bb0f17c86466bcf3321753fec218a61fe6172ca58c78ab754876ee2bbf6aa09176ce70ea79238d952b0c354c5ec8a9d110eec9d135ea659fd8f264b7ac94bafc8afebdc36addc0585f70add8eea6bdfb0bdaea92726bc9448aefdaddbfb1f144ac5fd316685e7)))
(br 161
(pk 9 40 0x249be0e45f2ec2f64e5d46aeb93f1ba7dc323888160b945898727d2b49aade7a46ecb66c9ff503f354e14861f49754e0ac9c9fb369f4d70cbf79a34f6d945f4d27e43ad71bb36a7eacb2388b181fb76e88ee77e49d6fa7d96192e9d88b748f95c29ea29badb935750f99669881f430ec1f656eb156e5d90da5e7d1108b89b3e5d5dd7ec521249b92b74159e0761fcab730e6bd9643018cbcc6e8c4ea9a5d7e1722ba9a50aee5566f8c61c630a96690bea71fc9445a43ef35c838d32e290c2ee88292c937ee35bada1f6c3a5c3c37d4d8a03216eb491c12c3eb70bbf22f829748dd7694ea359f228e35361c03bb90b165c61f1c31575fb369a661e794b6a683c8c666217fb8e712cd532e80cbb19718cf423162b748da7f40bcf92c44762eee814cb36bbb157ece0c72e3b3daee955aec76290b759b694d7e9db330c3bf67d8add67a9)
(pk 9 35 0x668a9a1dd929e4bf2176a9744b87caaa970de6ebbc2454d497df759b24e9192dc6524baa97e50e53b388d29679c7387fc44b37494d5b257110fa6914f69abeee733b377e09ece05db16775c4824cc7725c2852091f4ae33d4acb48ed1fbae76591e9622fb92518159e9b8a33fbb92d7e5de7497a93c9a699ee189efb8299c8c0c032cf3a3894275480df742eafd1898734a9db365062126fd3bcc978061384f53ace88a2784f562e759aacb38c3f5c939658a306246bac91b755d2c976ab735c35916a4cdb0ba3572ab0918a499a5ec633e6c954f6523d626fa1bf642d2463e873e4bae97a9c93770b83a96570f8709145f2aa582aacc390bae5712c491bf63779b8d9494888a0c55c064aca3758a582ec39182a4fdcfbf84128e3ee22ab90c5f1ba4f52388a3c8e6873fcc7563019db71bae75f30521acac4df67ececb23a3c8ff45703ebaef1a7230fa74445f15c498721beeb22e8970dcfd57b76e8db7f25d7b6d39622e251a435907bcc8d25351cb2df1152c0f818c6434917c0a55d38fa4ea292ddc2f8483f9f8cb2397d9f852f0ba2a7a49185c1f73c249748d154e8312e89343e0300d87eacf9f)))
(br 169
(br 137
(pk 7 23 0x3571de2e72cd0641c6a3b6903403e388b9cb31dd909eb714f8ff970d6cb2ab5381a7fad99b7b62d93da549b1ad4c73fd6d5c228cba2303751fe8b3e0c7feab2b8bafd30a5eeb919af5f45f18e9da4e15aa5ccc18e6e48b759a118c325ddd115a80c853ea77567)
(br 179
(pk 8 31 0xcb8f2e9b69f197e98700cb63b7387b9d0b7db1dc7556d987ea707c65a52efd750cd8708bce7c2d99a352c8f1f7fc4b4d708a96173f805f393649d4e4b5cb54c78d0fa708bf94a719da8979523cc5bf8b611ab01ba98765f58743eb1876e0abf47eae7d603b2973f4fdf3c72ead496ce4f9ff65d509fe117383f1e3207cee0cd5b38cebf8ce328422eda9c96b30883a963339dfe068c952cc8d641fead6da5b366e4893a559b7e9877ac4b0b99c14c673d848f034c25d2daa6b7eacc1f7cc5b1ef25a9acbe0be9c951643e89eb366d3e0a43a36c2f5bcdfa2da5f3f49607293fe49d5fa5d2346a7c3ea108476d4c74930f2ecf)
(pk 9 25 0x63ffa3c8f63e6dc339d8d2f3ff741f7ea9ce7320b92be666b53379f9e7d4474630e21ccfdfe6bf48ec8b478189e39fba67ecb641f53c90fd19f3c7495b12ab6e189e5b4710fa06b746297591ff1f9b2208e65a64acc32eb83c2efd4bc452ab559756708f072319a4bffcd2e59ad59f8cae761dfee199aebd23d8e17a1a22d124e3147cfb31e5c1461d2ec639f6f2a4793cce3ed2fd508928f07cd7a5e5d03a5e55d5ba4bb2912da9c03679f1ed8b1b2f311bde06ad57297baefb61d739aac77992a1146b09c2fd4c61de52c71108f45b5638fe6317c47f6c44e2b6639feb695115582fe92ac79717f2ed849848d50d38e6c9222e6c7755a3c8d71b6b691a9c4b67ebcf5c8edd69d1ccb6e817a3d3bcd5622926fd2373c7ea9cb73b470fab31e622c3807ea13caafde294a3ebd6381a03c5d2939ec7187ca3b82a4d90fa4627a12ac8c6349dd75cfc4bac2a725efa228e0bb9edd4e9181a2796c3ebab3f41cf88e61dce8f8ed6acb1105f1c3b59b364606cf2c8b6a54edd43b984955f79167ad66035840b18b4a5d72334b)))
(br 152
(pk 0 0 0x0)
(br 162
(pk 9 29 0x8e367983c8719a3dfb7fa353167ec74933cce068c76353f39cf94d9cfa1d5263b69f7f3d93a536e4a82cb23e956ff3b8be8d067fd9437a4cc70a1bbb631cfa522fbaeb51dd93b3855d3b3998ff19b1bf52f3391157d732afa7ea54c3b1c93874c61e3746976d9b388b222f9d4c86567450751cdb4a4662e339dfccd99ff644f46fecff1b8ee8c0fb956b2430f8ec9de6170519a4c78228bb391cc68d47863ab469b65922174a593ffa7cea950a1c61ffb3963ad9559c4ab0eeca3e5e4675dceab6398cbef4be48cb64db48b4bcee16e77335d7d1358ff2907baa4a3d1a1f6d42792f46b294930e9d3d8b345750b96f8e06d3b3c473af5613cedb2d7bc5ce1c637f9c72cfb20be502816c8cd7d65b9f27197fecae723d9e9f94956058fa717de1d3453e85e3323cecaae1016cbe4c46b9cf65af29c17e7370cf07d93cf7db464e48ab563b3837ab459648d7c991a678cd7de459c34fa9d9490d6bc9cb384e77275fe71c8c6c8352d5c8d44af5eb26f13b06d669f13d5223db99ccf67e46bb1c7ecc43764d781adf11e966783555a5ec7319649e2223db91aebe99cfd8ba759fdf96ec7dd)
(pk 8 30 0xca2dc6d29bd30e9707c0d23ffc61dfe9781ab74aea0356ffec2398a9c4f41914dfd53f6220fadd18873f0df75dd48b2281afd81c911e2e47fe9fa85a572979181e477ec842f0fab7caa74a55c1142e8dab577ed2e3baa41aa52426fb3cf89722aba58470ae8efc81a0d65d614e80bf14192cf5a280b1b0891d96b0b7141a4992d64c36b14a6dc4589cbabeaace1a70d65570d0541abf227ac5e60aff39ffa15d1c0d9f94e73facf9becf192a7757eb2c7)))))
(br 166
(pk 8 27 0xfb86420320ab17d7227b997d5bbfe11470ad28af2934b7cd2261896d5243a548a1d1b34851cf925930e23a960bb8c1abf2ef8acdf7892aa4f7212384c4731b918a0fca975d4b6cb37c96470700da4db3dd243a1321fd8e7b2c156222b09143a22a5926e4b6416f01cc3914b66f209cf49f312eff222d8fa3f987588beb503bcd249461fab3c03de81a73d5657050cffc83fa0da54c65711cfd2f8a614c64be5255a237b0ecf0cf57b09ffba3ccc3b152a0767dc8456dd41b6f8de957b88bfb1152cd261e4956274e12ffcaeab0d9bc3a6bc8a67ae417f543a1b2bb4bbe1f0978755c1f30f24ec21055e9c67b7dfb3dcd28e1125ad9a5fe27eca7b64507de2b937cafea3)
(br 196
(pk 0 0 0x0)
(br 182
(pk 7 26 0x337a4331f4d103ad52411cdff99b9f468b1d528e5a83ccd64726888a5564c48effe73fc4d529f5c30fab527244ff4b5c99b594a53e9a24e9162d52e187d330ed9e2392c8a0f70d8b33c2ab9257267a55fb462b99ef35ab7f7ed2ac734524449e4aa11be494af4874a9d9cf39d083503a499ec39bf81c856b90ef149eb8a23bdc0fadfc611dbe5c47fd25)
(br 152
(pk 8 29 0xccf58bffc5d5c886a382c4573875952e3f87e13f1f88ff80b97925be41d01d1c1c5179c28c9ce353640d70e24716f14b03a963e9fe67f7c33d74ca4fa7017162ef39907e08b9c1529d505eaef131d977d4e8d5e6fd988b21f59efdbcd0632923137eee2895ff4bc17a559f4e9268d57a06acb166eb16bf4685c89b602ccc2283dc9ab29788c60719f380e0b999d896079223a4bfcc8663e8f6c660598ddf4680e2e53c91fccf0fa1714971dc60358038d6961ae8eeb8976203bdb249fc5dbf0effcb2442cf3a5da896646f49dd36c052273d24d79bd6bdf18e45046a91f1cbf8bef305188b8f5ff9d1e763c539fc74ba9cedf)
(br 176
(pk 6 19 0x2333c8dff32e93fec81a7accc0782da54e1d18a521f7fc15aa0722f159867caae82fd4cbe6fd9bc67c9)
(br 162
(pk 9 27 0x75a7ff046af9c4f4970ca74946b9e1aeae321ffdaab5209ce5f3fc0f1d330cc7d4b09e36fa899cec3883faae167f43e8c57e1fac5254fffdf0389525b1c77ff0c79de66389bbe6f538e74b09b1c5e78a089605c908b28381fd7146d8cdee3db75c96a76f81f89622ef89ee185e551a6f1c56a2f92a14222f7980ba757088fa53e29286317d6a0a3722bcd5faafd9e538bf85f9c0e8339dbd242b8bc17c9d612fe86bf59e4927993bac6e69b7c171336c03e53202b18ccf119c35fa1781d8a44920bb3dfbdf39c1fa5a497d6f33c1d389befd77eca38375eb8d5c017cf648a96cb254bdc35f84e8d5627b67baeda33c446781bfe11412fbc6dad7f7da677dbe65fdac28c2fd1f7dd5c6fd25e9615d2eacabbb68af610eebb6b2a2c979887733ca7ef9ce96b10fafd18e5867b9c1e62f8a38cd2a1051ca7e725e8c4b1d25e1e61d5c14e201f2b9cfb6397f0faf15a83c8a67b7c2e4ded8cf25bf445f15f9ed9beb16d8ff46a7fd87bf398e3581c45a3991638e2633c5c470ee13054ad3a49a0c1a98ffb36d590fa25b79052f2fe23b3c53a3b9cbfbdc67c91b6e58cd566de4e096238b92b8e45f384ce7c5bf55cdf7ec4b4515c9e1f4db30ec6760b876f7dd)
(pk 7 32 0x178b88bc50632d292e31ef3ecd13dd2e8ea93d636950e72099a9d241f4e71217fecf07c65a4ba923354acf140e22f09a4b48ce2e501329a0c8e7b227bfad8f2e117cf05e3467f8bcc67b9c6eb978a482dd5fa1f5c6ae3fd1c98867bdf74c57f8cd6af36e88aa564f718d88c38cc1eb5497886da463fb2fccf39ea5be4a1be3874e0a461f41f7537d9e22a6de4b))))))))))))))
(br 123
(br 153
(br 179
(br 162
(br 146
(pk 7 26 0x3323dda3ab0928929daf36c9b3d95e7328ac90cf6c5a97b95c675bccc78f1214ac89479bd5646b8cb863d06b4a06b4d44733bf1ed788f7b6af1a6b31feda55d840518ff12b532b3c86458c81a3b5fac9ced65f8a3fe6e23c1329968c7e33c0925788756657c798c4df98a382335adb31b87833b5a08a35f16a3f608a2c1ff13)
(pk 9 25 0x1184de68614a45ac4eb413c51fea21d5ac263991a4e9485feb04db87bf1370ab235a956a375b84d822bc742f147cc517db8e52969965e61d435dab584c07141246b767bcf0195113fe37e18caa295bd2dd6b330391cde68694fb5e80736544cfc53e1daf26ab59af4799ff147044b5f5a9308e842ab47e65fd19867326bc4a5e261120f1bdfa02017195796be87e129d511e4ccfdbd2fa7b6cb014306dfd096bec97ace328cab190241a775acdb5974e7ac6613bd7a1a6daac959398c646d4d5067b0fc77a63399eb560a5e3b592d14474dcc111bfea26f70d7a1d19abe9789f50b0bcace398e04f64dbd61b7ef0ded67fecca73ae6ef35a9bc4c34d18f4de9a9c2435843f7fd91ba88a25a13c123c46b556c5ac27b490fcbb7f966d985fd1f6ad647d3b3c4e549af58a1f91ff92b04b4f21b384a231ca4cf492ecdece0999df833da8cc3a27dadb35957d56caa72f7b5e68f2341))
(br 160
(pk 9 28 0x62cca8572bd6cccf2888f2df701973644adccfff0ef1e1bdfb056abd57c0b3995fb911e6649d6331092848ca9cc5c132bf6e35992372e59fe62532759ff5782417ff3fcdd7a62998ecff027ff5caf5fb38174aaf8cf367192b05feafa3d64ff0f5ad95041779ae5959b36c3f3375f20f84417f99c24eb5e99ebb1699fee02f3b22a884e6f2bdf713d2f1374e2d426780aca3ea1c446ff194ef1ec14a23f873ac8fbf11d38ff426e7f91aec46968165dadceb71a9378908751bfc6667f98950a9fe461fad6138e209d0aeda42a236532ff878859d826446194224128210af553e6cf433c01a3ff2bd72fbb2d644f7c3323c84bf3a87a895493c607e09d40cca274625a7067e62ed981ece212bd82a701bacea3aa8a3120153a09e6cf1bfe8418f1bb2ccf2884b360fed)
(br 157
(pk 9 32 0x2cff8bb4f2ea88ccc6a71d9147f893fd44acd38e5e9ed5ec5825365a3f67b646a2ca4a9ab1633bf2fe1a16a4b16067b1388c2d5192af9d6edb7316ff133d1472c512791e3219fdc5cb48b514d48a955f817d5b242c6b78b1607bd812af66b8cc135f1460a8a3c72869fe27048992852698fa1047129fc1814e080cc6821f7234bcbb654241129aafc26ce235c9ec865abf769cd9e15ffe925a67abefb99f369704e12b704add2492ff0a509fea25627b2d2e32a1fd03dd2564328bf55f3b7dcff53a08a77dc867b5f95b1cbf3d434278227e594154358e218f8529728e5789051817416523efc8ca2b741563bee063fc491a9d7d2d21b1ca2fd04a0b39faa73f63d9e190cf484e7b47d8e925de6c5a75a9c8df74193f33c27b4ed198cdc781b1cffaf918253f21336cf1199f0d18edc67fe944268e041718b12a785e8691a4bf408272a3e1497ecf1b58e2ea101e98511228bfd296cd7d4e48a67bf6c8ccce138c84d06fbb2da6c5af47697108101bb59bc5)
(br 165
(pk 9 29 0xd2ebb2c8e1b4e7fcaf847ff12b953ecc9cdfbeebd62bb48cc5c11ec1231cfb423d5a23bd92ce8b72c1ec2ef4b37ed5fd8ea113cc14729f96b547a34128d1c382cbf32cb49e9645209277aa510dffac8d57d82260491fffdc595ab7584369753c4f1d9745632837dd7acb86118212bd1b5ff697a7ffac639bf09a9f6613f3dbb57ed21d3d6589f899dbb336a8834c7ff8bad5da46420c8921852edc1410255f215fb05458abd922bec5176091afd0d02013e0a09b6b71702c6e7b64da16fb93f2d79bb51a0cffd7d247ac5cd87ef277ef53f61d3262a15f4a257c95b35e9b9ccde926298a83825eda9ffd75c9c72f2f50b39a33877e4691fdc1b255eb8ced9bd93bae97afab95aa49458226ce693fc37d404026fbd05f1596ed099f738de7eb072798ea4b050d6fec52312bf2fa7a66211044f2eac9a5e68d37bb582b949127f99a0c8d7e57a62fd9612f5a0aacbf1e999a5737a9c87a1d1b556a22f505286667a72d4690b254a9f69c8a2251a60a0826b2dfceb3a832e9298e44fbf0489cb31a8828e5f8138ef41dfb9b899ff8a21ea0bee029ca3572ab5ef68378a04ec58d92137ffa76b)
(br 170
(br 181
(pk 8 30 0x7f8f3036fe9505ffdf74a4de86f516a6f55490f964ed68f768ecb5b35f4d7b54e79168685d1f1543eb933d6b76bf3f2cce33478f7ae5ebc7f549847fea307c3f5aca2b90ba48cc5bfe3db2339969dfab5976d542144dd1a3347209fe14f05aa6395a80d4446123ffd0475e29bcb28c463731c688f4637ca1ba6cff47f98b5badfe5f78d1a666cd1f0d234055b37faf48d8a5e99bf56af3235372748ff3d0b6ffa529737945c6e395f54fd4821d9994f8260dc9df675a94e674237a34a21f13)
(pk 8 27 0x2f6d602a6f27e475384d72c14933b664633c6950e3737fa9c8ceb5f5da660e52a637ec6e5b951e858979c68ee605afa37493adaa8faf87417c688edc847fc7bf62786dc72ed5ab05294b955c64daf4c17199836ff47b984d60337a3c7a5ac75ea9c844f7e97aaaedf32be3339b3882f37fad64e7f76e39a3f10752a553b6d54b83dd4e642b76787988d685ed355ea69471cd4c530af49956be76e7507c76d3415479ede297f5e8612dc8debce6f169a0c5697654247dd4cf07b558275ff1b8edda3d7ef789bdb3586c9e6b713348da89a49ca0da68691e27ea26b04fdc47656111a081e852e217e8ef1c398cd0dacff670b5c7d2e24c251e1bbd2d6420f898bd46f54b86c3a24f65459bc5))
(pk 8 30 0x42e605d2bfeb55cbf784e426733da7d41e97538f6c0c4f145542ec5b8601d963a1ae670ae9afad9af4277efd27fa9da7cc3a0938aa07eb5ef570c5e7539dac1ae525accc97bf0cf47da019a7b5fe67a991e82750e84a1dea13caac7731ce4faddab59e7bf9d629f2b3c17e0b8e473bd19e1358cd78f19aee697eab08cfc776ad72a255cd7a5109b62d65396fe95609dbf3135af45efb1959e9c9eb8f1c72e70b02ceb5eca4ff413fccc48bfb5bfd2a5ae344d9b))))))
(br 175
(br 146
(br 157
(pk 6 23 0x7f818adf71b5054cd614a9c4f41b1cfb118937e7b640459c15557c7309ca1ea53044c23859ed7eca843a0167bfc4b28528f9184938dac72eafda6b7559b6af9ec943ae1a0ddaa75b)
(pk 9 33 0x9394ec1d5026da161d047833e367fa31f26d93f3cf70c24db8a4bb67cabb55ef7188db346af56a92afdca9322c2e321f9bcf653732beb90787b621d5e90e1bc70e73e4f8122fe9616cb6a9cf6997b641e5ff45c35ef462ea16120d71f27b1d24e3623f3edeafb1ca71e21874d3c0226027a38f494b9cc1db91b1189fda1f3b884c7a8e47c85e97789ccd10748e7ce1ffba9649e65c1541965083a0d2744c8b5263fb71c104dec71cde90b3d430a0d82438e09d3c947efff3ec9bf59fe399f78ea663d7d5e53c464584b2c7a53c7228aa066f1be7c638ef69cd7be607ce909e2b1273e57e8c47d175c1b0276e7c8d1300a9afa693706c743f190f407fc8fa713e07cd5f53d8f949f5f9b6fbac9566f1b8da0311a1de645a5ed3590df04c1cb0bf6a49db23c3c2f5ad7d305956a36a3e171bbcdcc8fe39974f27de7fe1e9cd4d9e10aad7048a677ef85e36a3e4fa4e2e270e596f1f246105253f12d7bd1bc3d7e92629a377106c26c239f0c733eddfea88610dbb57a0ff7a25fe43b26f7db19cb0ed49ece9a31db11df69c730ebfcdc6aa346b824bcba29bfecbf236ac2c121b4c6e3f0664899da9213060ed7c4d815b))
(br 176
(pk 9 23 0xa71b55e42d4f13d5a6b3fe79e5379eb5970e4819eab3a7146299599a8c5f5a3e673cf5c6ace80cdcb7fc362b37836799a9e78265af9d6ac6e79e75d22d439ed2832af46abe8f99c94eaf26f97982593cffa4997140fcd5663d983d4de59afdaa26079d44b3c23de60bf04f393a47b1316dfc7d2e49a70d99e671b8106e2a92778bbe8fd29275a702679753a4aa62ac3e60cbd24cf06c07f54e13dbd353384cf859b295eb43f006d5379e69b5bfa6a95e27a35699f2ef9a4af1f27164e60a3cb3321cecd2678b55df7fb48c986566278078ab9228910b09c75b9cccf7ecdea78cbc96425e69d2a91aed333cf26fbf34afcb4ceca4504e2b4c069c4375629abf9034b3493559bc8a2b1e66a9d03ec8f5e3e94a0125590f802921f9753a03d24aa62e54e7f96c6beb06f291ae6fbc42e3573cca43e15235bc125c4a61587c27df8b45c48afcafec8857140fcd442a067d180babffca60fad5d778494f2b94fb14b32d004c83e59b14cf53d6ab92d4d81f4693f7)
(br 140
(pk 8 27 0x2f42ff4ffe031b2abb5f72d339f73723e5b6f0bf8faf44d94b9cb43086cb5f976ba27f818116e162d1684ffbb426b9b22c8b7d4f6f31b9544f15beffe6f4a0179afd1afc9b6cab965dfb2a5d6e279edf95965a9d83243b1b7692bd65d1b53a591297e90dcb3fed2caed4bdf733fc237965a6b97681533a827fe8a0754e39b3b2dda452a8d80cdf5639e291e1d6cc8b5f)
(br 124
(pk 6 27 0x1fe56ebe61b3db58ac9bc1e75158fc4f0bafa97ae5d10e97ba55f24acc6eb533a7c095ec1)
(br 137
(pk 8 26 0x18076475efdd79a46d54e1415078ab82af99ca76949ff3671e1efb2041540cbbfe6e75f597e6d0f3d5153a754aab3b45d76d9274366fa33cc5dfe6723cb65efb8364523092affa88b5f1d7cd828f0d61b29b66049d1bd829d41a1637c0d6e37ed4bc055f32f500ffccee6608e65badff468368c6fbf0f88c8a9d1cc944345b22b753d9f0ec06019be92fbcf94f4f29e0c936eb2bf1ea7448008d996b2e66da37571b660ee083d7d27d82b55f6f0fc6427d397ffe37095b0f41edfea9f6d3229e403120f6500e9e837855682ac72d92accaf)
(pk 9 31 0x1bc97e9c15888e3d9446cf5abaeef90c2e2aff88ee446f237cacff8311a282917158b29e48a7a1232ff4f5ad1ec99f2ff1cbf1f824c8734934e08dbcf154f2cd4e5783b5e969ed1a81ab09a2ed249e9e48a83d56537c7ff5609192582732152d3dbb41f584bfd3d282a6386a077fc8fee34fecf9a67b751b5527d7f2e4f8556962a17d7049f6979c908d54d7a160f75d9e3ef2499e9f4d99d5f04667849bb7ccb4ceb0aab487eafb142fca2324dfc7847e605936bd21d8ab0d934b98cf126fc9383c2f609ef1ca79f0a7fc1fc93a7a9d45eb7a7c7c69cb0a56b9cd6e6f1e96569e7966f44fb7bee926733d6e70eb37e59ca970f69e751d8d8766e4fa5ec618434ff53e9760a6a4541af4cf7dc3f5f56eb9478dd66fc9f0f994f3c1197e6fba0aa33ccdc46cf2d78f59ea1d983a4933e0fbcc6ee63e1c8e4cf5ba0d055b89c2a7aaac564e7da47a7ebe07ca7bcce6aa67adc7bd3ffea63affb2ad43a3de79e279a27b11df96b9273dbbed9b043a23bf7ff9ad8aa23655aea79543ba41eb3020bcaa4d8dfe643a16ff75048d9154f638acf6b76295e59a5))))))
(br 187
(br 111
(pk 8 33 0x8327c567a67197985d4e0f932658f4fa935b87b9518dd57a5e601ad099634e23ecd0623e59144a80c367adf11c5ccefb891ccb7a86760a3d4e0320abe7b9b048af4c20aadc2933a12287b3e9abeeb2410dcae28415731f29caf5244beeb2cd86de78e0ad0df89fca83530f32e9f6ea06af50b7453f2aafa0c4d8273c8f412d338271b2f6cb4ca6c57ed7eaf34968b36753daad9b2a6afdb1673c8ab257d1d7e537dc06f639e10d09fb32c1464132df8e7cd473fae6f8ec73ea370f54f9b65882af11f4e4f00e7ca7837dc7e518ece7b66fbb2ddfb22145793282649b643b550663478dde6c13dac84d6c29caf9515e827a79a3cb624130660b38ce4f398dd9447453c8b54e85a60b818f35f29bef6b)
(br 95
(pk 8 32 0x18a9f39e732fc48ad2f1e82509167d7d04e288fa1c7ca32c6b4d7c120375530250accbf873158f67d1d18dcedfbb362351bcc77d183979afa45aac3f1976ae47a09599a46eb43dcd87b8e2100a81e2e53296a7ebe06dcfa211e55392166b5e7b31194d06973db3659bb504428d7dd564720dac0dc690ee89055f39da87a2b7ddd43653215acbf9f5ce08530fd6a4160a38dd5f4f97f2cdb35b11c82af1668d79bb59b20b069c421cc1f123d3c815e512973f6f2d5378bd7bc8b11e5806db7dc95a7107ce7c41439ed6a65533a2b61e88452b33cd5ecdad7620d8c15796b5fc84f2b146a9e82caf317)
(pk 9 30 0x118f394f28d8afcf6cd6b37ac57e57b571c2e37d3a7c11dfac4f7ab1a6a8fbed4bb16a399f783daad985cbfcf95ec546a9df75ac20d8b95cd8e327b2bcb6b5c91b0a7425b2bd1ad5c731df6ed994b6792bfaa473708f4e06ce6ceafe56306cde631ba9cb19fd3d1798851f21cde8d2ecc6236490e85ad5fb7dc93da5ed7e7cafa9ad60de288d5e5b11ad56b4732bb6236d67b27fb4caf24fb796b5b1379b09b54af1dba75b85fcc07eab7f2f931a0cbb1f24396caf66d5f62acc1b799768594ec466d699d6a5b374fc65920073ec5737adbfa5c8727eb729b1daabf466579249fc1b3732acc65465fc6e952bebef375e4101b472d8073e477e53cb5afe824381fe600fb6c442035988dcc417919e932998a792d91c8720bce3f8211ce794d6246fba3f3e20acfbcc07258e421eea98c6973338d88eaf1e6fc438224a3b491406fb976ab57de76b047e6af4fa08f3b59e4e6a72d5b0067a65925dafc24b6b3e3)))
(br 169
(pk 8 24 0x8421b2af23492d8f48a7f8182f3933d7a0bf459421755a99ae27a75bf8ed82e66785e5c4226218316b38ca76ea8fb2edc0649c877dc47252eaa19efe4fc0372d9348727dcffb2e898c74c7215fa1a5b1ea9c8f04cb47afd4e5b32f9b3c4533c928f92913f547cf84d7490ea9c676e43b041757898fd9f673fccec1cd824ef408c7595faf4091fa54e39cb9a76e1ad0601cfa495e5d4e97eb627c0a2bd6d999b3ded069cb256a432296a134a721303e547cbf795fe6858751e03fcde10152d874b4651f82fbaac752d91705041f31fda60ac8f52f0fd0d7569915f75c969096d4e4daad9527a2bd33ccf6b)
(br 165
(pk 9 30 0x7b1a4058cb4de66fae7054e5b6b3cc5efdf7339240a88fd493560356e2b9f24a1d7a4a8b23a5b36efc00dfe904989ba8268b24b5eb253e99d797e8707dac0c9b8ebf63ba7d56fb98d9b39b39837bd6221b7e472de5843e2d31e84ac8ad9b37dec937bfe1bf9b99cbf7db2d9b16cf91d2f55afa58c2631c98eba2b95a9cdda9b0bedfa359c8e8cb591c693effe5f36b538dc9fb1dfb1d5597ece5fa3027ffb103aceed9f135edd1a23bd8588e24a38240de8fbfbbc4dfdbdfe5ea1a34f61d84875562e6b475844f1d97565fe5943bd75cebd3ac1dfc567b1710c432b78a34f4b65b96e074c095cd8a9c3ac137c830f4979a34b5d4b7033e9707aeb7fb4cb1028739e4e8e2834b84e7b698749f8525adfc6d5b90e848d63df81f8997e2413e934a3939813ae7485dd10f2fcac024fdbc5f895965e99d171d58274276b8738e4b9c13d32d723dbf37dc858e473ff11e5ed607a7d9cccc10982ddfa7704c1120690ba983a645a5eab34a1c43b54e57a5599dac5af05d66f8269c2b09a7e2f7fd8c1e3d119e9b591d39559ed6abd53f6885dad9c679f1822eff79e6ca7b72341)
(br 109
(pk 7 21 0x23824eb06ba610e82f8265920f50dac4f84ceb31c6a7ebd024938f2ad9aabe4b700ce6cd9a5c68e73c2e6f5cf2cfb1c03163c6e6f3335c73fcb4c5edbfe9ec0fbf71cfd2b2f69e21c56841f091e98c2e4fdfaed0fde646a7a52e79449fd1efbf022100dfbaf168874213538b6acebd7d4e4fb2dafd9c7181aa6b32fa875828f908134a1df755bc4fbb5b789c93f8dff)
(pk 9 31 0x1aacf08c093e33c4b4bfcdb00dbcb33a3a85974128453b05248c1f02d53e412027a1c9b3dfbd60bb04ce8219e2cb3c041f6ce7c2ed275df9a50527b48d4d9aa7991817ec82b6076fc6f1286a3cb43d24b04873dbc4f9e97132ce5baa1a06504a7dfefd6acb1234a090e929775e04bfd52a83c9bb589f2115b7bec2ccf9cf03e061b82fa56414dacc11333894fe7a0826de53cf81bf02d99cf7b1ec9fe79bc9567936378bc6f9f27c8e34067a37bec1fd10498f0bf44de5b639f9ecfbf26cbe5bf85ee37ac1e43bcef426be59169f33ba36211e1bb7cf99dc6ff65afa39f64f6320740bb21063c7737894fa3e04f30033f1aff33c65271267f82508f78ec0675ac87eb9798de0346be8c96bd68f99ff3c01136b10d7e79244e414f81d2348153bfc4c5aa7c768c03b26784ccf2e27c093fdad25d2db2dc6637eceb5a84c6e4116ffcce1ded6f726126ebc9f014ddf8defb07ac7285afa27ffe79d13380d6b3852eed318264c69fffb1fe67f1c9d6636a84de6be4837e1c6261d7e9b6fd9048efc86f69559b0190bd7a634bcc0849f19cf2395c47de9480deb20a9cceff769d798c3a4dbf3ccf7ec6f7f949f7d996f41f6e73)))))))
(br 141
(br 157
(br 179
(br 120
(pk 7 26 0x3dbd0f43cf3d7e4a92454340f6792fcb3db660928adcf627ad3acd34e13b361700c7a41c11445b1e33f04bffba9c082701d3314cdb3c51d3ba3572988057ef72482b4712af3141d0333)
(pk 9 39 0xe15254e895689e477dc4bba6793ab7b2cb0d670d1acb4a88b6dd1f4a49495905b333c33c8cdb209ecbc4f14672231d2de9e07c578b00ca3df3162e22e5865951c47f72e43a2bc102399035cbf789eb0b2df72d33e3d1f5b89c5ace25a60cf6eb447df824f5c323a8a1a1384f4a32491324d3b056cc59a467836a8ade4b05690c8e410ea9cf5ece188e7ec3d248aa2d323c0dbaa7098522b5fb367b833fd7a2b7dc2e4560a72b733d48ce147291c82097b6435f9e91e26633ac3d1591df7d9b042ecb5387bba13b36d39716cc447925689427b827770436e3b3d2eddf2fd29194191dc35b19e272df3628898845b67891965fffe55397de09ecca7139ed90df733cac8f996dcc48f4116f04ca27e19ca257e9728b1c865da35387f718826dc471a679ec0c7dc122679eb28696adffc12cf26b929ed7ec7288b8105d94cc24e92509a88491d61539361d7dd4f147f6a90c88c85c90e9ed441d1f8a78f5a4a28fec9bff11e396425febd6723c277ec248ea7ad81fa315aa49b7ec26a799ddb3ac75a08ce5b19c4b4e094e173323dfec6af))
(br 175
(pk 9 35 0x773ff2c857d04f484ae432adac5df02579753aab36d72120375c0f1ddb33858ecb0f407487e6d96991197f01a74ba6d965edc786508db6ee349913c05721fb1c7f2d89894b5144a7dbd2137d3664b4f2402140995fba34239243a7baa4a5bda55014cb055b02552e8eea94e94f775f80a956ebba284af22d0547aa53ab17852a8c3f5f8f28eab7dd72450bd907aba06050f94e847680d56bf22bff547afb87e5ac512cf19e0a217909b38b447850fde14bd640ff7cb6435f8674b2caf2511568d31e05191e9db923f662d171141f84914c8be0f252bd64131ec7b12c51f4e11ddda564b6ac1284354c850fcb4842e55ac91485ba244b4ece08d144fdc8f251f2fbb1d8a45ed048453225d15cbc2ab0a5d77c38dac746b09b69783df97699c3f46a9ab756ea73d2112e94095eb25b16eef24320a420f46af7916dd2dacb2c051e27fb)
(br 183
(pk 7 20 0x29cf382ed02429daf2cf0afc1d21365857e380cb7745d2791e57df4c19730417b59efbbfc2e674197a67bc916a4d9633cd8ce23b3dec0ae544acadc66cabf019ecaacdafaf73b4f31a05cdd67f695e138a2554ecec73fd0a7269bf7dc8d8b2280c0315f69da7ab7fd8c46ed38df1765019768fadc1f33cb27b77)
(pk 9 38 0x3d2d8ac2eb1051da8c5f5885d566dae4015b8267538ee010a5d4eb759e02d5b5c8192efaf486a7d5050c5db8f4154f022f8069d7e8311d916fbe43b3d2947cce172a8b9026249451d97425e5e13b401a73d18b48c75b823cf8736009e8183d096087a1477592db3c26177dc3f5cb48c43c87c97f90a394e12d25b04adc62ff2edd777c8633c24f5f769099040b185ad22465926095ff8f9338099245419a2d3e8bc996b5a6030a4fb15afda5f73da9e5f2b90ff547c90f6e49a70f7b4c166ef41f1d87caa96f1f366ca7b07cce53a1e3255740903ba1d78122988770a6927e5aed00f041f47c6343e38ff02b6645a04dd720ff8b406240af42c4f707b403ba53c5cb78f856620a67970a7cb29015c80da4648cbb17dd1057f99ae972ff8a003625782466d96904159b2cb3abcc5195684c0bee3b3db1cba2fc0d2ef0a5e3e5f93a20a048ab23ca1aac0f42194955a1cc1d27a0f995562fafd2ea4c4fe4f69ffba099d0099d5ffb19eff2d8fb81434e83e0158f6814cb48169caf8d))))
(br 165
(br 112
(br 179
(pk 7 36 0x2d46d8edd7dd64b6ad4773af5f42639a8a529504e322d8990e5b549a7d6b64c8c243f1d4966dbf8c4195123090ba9cfb2d09d257bfb2fa1d9ea08e6414a1478ce61777c0b4e5db1187867044db55df4e5d628e28a32e4e69ea906e2585bf6731587e641e0ea88163b94eeb62b66ebb75f7590ca33056ff83709512da9d2ea93f6e1dfe75b8e340be0875df33)
(pk 9 24 0x1b8e6b63985378133284ed88704f2dd492c46e270cf50ea646ef43dad966fdee1928cb8188da54dfd44ea115bbe6f8edbbf917079327b9cc366f8ad7e51628ed67ad486af51dd93bae38b6627afaef815d75b0ddd5eeb1231b4bd3a7c941cff29f81b609b81476e6b1321edaa7c1ba764eebb15f749cd88c465e90bf7afd8bd4427af8707b9b4a21513221388437af65a7915a5cd7e6cde431ef7e1bcf9d7148d4de97ac5257edd4a2ea889fd924a305feff905e74755f4315d0a66f15aa7904d8ed51ef4bdf9aaa23ae7c1b4fc715902b15652f2346add3d31466cc854a1eb75fe0f759dfcf07b9b5ddf71dca242130bac53eb2b95f90d27ae5263dccda87b99effec15b7c3b1909f546a0ce0fdc190a94fbe2836fbafcffc1b27dc67be0ed891abee9d3b6b1511cf746f9e89782712d5993c84c29537e420dd9629c359516cc7bee83bf75afec7dc513284f6c7bb7c94e1e6ddf2326dd5f4424f4f9c40f462d28c92d89))
(br 175
(pk 9 32 0x11eae278af2a4a9880aa3119db36ed58a4d8bf8c6347f6cc1447377ac32efc2dd721b486d1dfeea32d3cb3b69202a4d8f195e892aa64a9fd7e31461b68e593718a5d3efcb8c862c51cebc24c62e35fae5d1498fed02ecd6ac5730470b3d4e52e02abf21b149b5abfd6829a349477ff98e68d1bfec06ce1d94c2b5015345a5cc27ee632beb487eae593e41b5315fcd1b152e2d0fdfb13ff305387fcb93708eca540d4fbb466c443fb8e9fe1b2b8b9622bc9a7169750c24595d2a68b15a609b2534e90d3e97ad4d372a74201d218ac6d5c8db989e3171a37db5852464ed837aa8d3fcdc47067ac6276c1ee3468153ff667685538362e06a7ed71fb21b71216fd9e755f6cef90d1a97d5b2d735fa35a81ed3e65923ab36c3dbd264b3b31186e4a9c2e571bbef7700a9519534695dda8ec73b6f32c5729275e1b29849b6a719698ed8a97cb22cf611c6ad7ed28fb6372bb548e3a3b593b6d9a4b49e71a188fc1df588f967fde9d158a6c7f62ad4370afdae57d13)
(pk 9 41 0x9d704cdbbe95dabd0c11d3c9368592a371c3b7367b90808cf1df6c28ed46bc4971d1c0bb35f9bef02c34608cf1cebcb02a09be208c4decd9e423a095883e20ddfb4cb47ba3de24142d62437a76c138a46add3b3cbc5aabf18af5fb2ded1ef3b685ac4c72e526ae8d305283bf707815be643316e08948d95cc8650549ba276fad7ffbc3f0ccae8f0058e97f7183d8a577447599ac5bf8eb3f890394a9f78704335afda36e4052d0157dde24a8d323371a3fcc2660968cdf99d0f6970c958c5bbdac578afc32953a417ed62630c7ed0be6ab0fdf72bf7c0130568908edd1681c73c98e842d13b15a63609b7deb12e6cf75dccbae008fcb7662523a33f74e90ffc2ceaaa4a7b7f1d64dc31d98c5aedb921a47379be13fad2fd215a3446aab213dffc8f215dd04ddc503a5cd76f9b6cd816b91d7f61de085326ce7462e0bcafa5a331efa71718e823acf26333277a24a3d7ac16d41d017adb8a52d553dfb4a9bcf75eaeee34625379cd82ba2f5e63b4c852d399e409c14edf9db2ff140a95eb18a8d1c9af47f1982e3ff8051bb95f97ab4edb7c3b68e9f5966c668225ab3047e0ca3409c71b26ffcdb58bf6b55f53a262e5d1e91a7e5b49)))
(br 175
(br 160
(br 137
(pk 8 31 0x7175be85da6144f3aa1a5c317537d28e7fe754527c96dcb94fa3d08e1f55c9be79ebf06a04708e2f87921199339d86f53915180d726ce4e5995968f79a4ae43cfc8e1326e1eae48cba92cb052db25bafbdf0f564cc70182e85ebc038d432df5fb386568be99b083513c8fd91172db31200b73cb0fcfea8e7c2e6d8c8f924d85b332dc236b1c6f31008e9972e230327c04067a22b1c490b0f27e9c6fda0e6b0aecfbc54ee3177cc043f6f053b6e1a164fad1cedd7a4ffdb27e0deda42a8cdb16c9078cb71638dd7d095b)
(pk 9 34 0x1d414493e4b6cb4a970279ee1bd6bd5faa492d7816d77af1085e2b78c946aa51f2e835638ec860a43a52a9e64a6247f86f5afd7baa658f1b418928112adac4ea315547975bc2dbb4b52afc6d12fadfe1d5ae6e212dfb56aef84f5b156d71b476836a975cc028a0f9469754add6a37718747a234a0f9462ae3e53aff871be9db24fcf7c5a3d1f863e54b7265f0ce18dfd45c76fe5e7909977ebd1b5ebb25f908f3cf40cff23004df1f1b5eb4bb3c03e6754fc036a53f7df6c8a43019ccb63d9f23cefa321a34469524fcbcfb40a3e6c867d3834a727c6fd94643b70b7e6371e7c932970281a92b3d432a71724ac8fc92aa192ebcffcca3a052dd7a2d8b7f91be77b20eaa96428b60b3297d187e5bda817abaeff0bb994e0b728e2321248188f647111da8f4322eff0cad120f11f28d0cf4761719638dc4616ee016cf0ca1919beefa9d7d1d98e32241b99255937c8c71925b67))
(br 120
(pk 0 0 0x0)
(br 180
(pk 6 17 0x327fb9bbe1af64fbf64b3e2e18cac23c4eeb095d3a7a2bcfa38635d66c997f47745363b0cad461c72651c4c73235aaf59cb215fb)
(br 164
(pk 9 34 0x2d5388594c6d0565327302fe63bad49478dda707e7cb12164e8f75d3ecaa743168b43f641cec4e12283cdb4ca9d939a6ad1e374fb6ffc32378fee8b99c21b479154f2f3fc433d27e9ce6ef9759e5496bc3a52a65b2531f2b085e650aff639c21b13f94a71e85a4bccae05455d33c9f85afb6e66932454b83b3f6e0f0f5e559731cded8e67c9fb70aade6799940a86d652f35e14cf2fa331e0502e54fc066fa7eec5e3a486aa194fcb2fb33c365722835531c3acb2ad23e9cd36a7e48a0a37c7c95c15a4e33e7a0e88f02153e2dd5154c95c77e3f4866c43e650dfa65e9234b863d4eab33c377e8c5a0c7be5a3db37df97efd555bccff58bf2bf1ec7b2734969c4d36a23f48799e4fc5a8f3486b3e02d94f87c0ab12b8165577e9d192fd99ee7423639ed7d02956cc9792f8f7441eb5c46efbc2058be3fdf5e6e314c74b4f6d996b5679ff8506e4964dc5adb195fad91ed20377d6a19f31fc5b5f7b14331a4780cae63ecd248b5d219e13da7c845f2186b37d1ad9bbf938c9baeb25fa4bbe27813cc2a5ebea75eb132c43ddd09876df2189e42e191815ccbf39ad842b7d07d91548e74a71729e7d9c47f7)
(pk 9 31 0xfc968f4b0b4c0d4e6a667bcc9386f2cdf79e7f9b265b4f544323490f5f44b2f3f27f8e6953e72d7d1d34c77324979e32ffdec2dfc9eb86053951f7e2537020cbce4898e7563fc0d44dfb41537812333d56bed39b63156ebd29a76d7184ba6fbe1d19c2f3585066d8e67ad983c273e6719436719fe058cf9fab47b9bc292b55abea5e0f06dff33809e8735a5f77c67320cad3716b6c7f90c5f5a8ed3a670bd68dcdb585a6337e03d68fcf124fe61274a1ceca72a6bf32afce17199eb083e7c3d299edc793e4a3d0dac202d34183f558a0f67ef4ce32e1a32557e1b4f69c1bffbcd8a922641ac986b70cf3cf6131b8b7fde61cde63d62d9020132a71d573be592c9f2ea79e0f5f4f65ae18116ecc37ff06bab2c8ebc26d8ffca64839f0999c2894312fdcc1f8b173e8f88ca9ce8b28caf58d74d8a60441b1ae27d923efa4fae9af7e51a570357a1fbdb41e0233df70d18f934bcd7ac23d5eb4d4e14ca6e086b52b9960c9fcb734602d983c3653f98dc3f191d11a4b6c1b4789eb26f2bafd7a0126c3a49c6e5746e517d6a97a757d051347)))))
(br 179
(pk 7 23 0x245c46b609732ab86dd213b40c737b8b436c1671ef7e14860bde3d7a5a42ea1b5272e7fbac7f96c959bc77ed6af3199d607c954e2e0be09086dd408073e4ba9eee479ee47e6ce1c29526de1f6bf4a5d528049a5735b09dbc5b9f08c06cbeda7d1fbfaee555490e9700d3b36235946e3917c3f5a915bfaeda26b01f7cc6ea42fbae52e9f12f09d7b582cf)
(br 180
(pk 7 26 0xc146afa94c675e387eb55582ffe33094cb397a062ef0de79b0f51ba9956c234a676783597594cf7ecceb92320d9304cf7fb87f70aa33d508de6713cfb7ecf2f15cb86f6d751980adc8d61973ee2dd276b3dfb2091c782101bca59f)
(pk 9 33 0x1e9d7538eef5ebebaa52fc8fbd4ecf7fa52beadde6799dd184d6c4664ebfb07da40af5eb55bee4119e8442ce339d59e2e318cb215ea52cf229556179691d83e5d4e98ffb7af040a5bb3c76ea176090cba311b5eb5e917b44275fdcf804cf3056fda01a737964642efde1ad357af13c8a316755a0df74ee6ccd842deea9d6776cb88c94f537b7f33c6f02fb8e66f42ab1bf4a7c1f1d818ff195fbdc62fd90ba975066f3ff497d37bf667db9cc7a00b3d6c5b6700ba818a7678c4de6379ad4db7dc8227f823799883fe76808c4cf7f818e6cf9b2ee6799b39bb6dc7abd3365d7503007e66233e0cceaa19f365f40a505c4c6c1901751e9140c2900fd601e590e831640d821b22d4e635ff6906d2438f48a6f2ae38cc3f8cdda6f9731d680447dacf09928cf16875a594bb01aafb42647e9c03fe33ddb6e3af02e0b79dbf7304ba679b02e03731da0d4ebba759c5cf685cbb17c3ad980d9b36c3f02bdc6f66c3a0b4e01ea759d58c8266dd407fe3360803c1233216b78cd7e456719f7779a9))))))
(br 157
(br 179
(br 146
(br 119
(pk 8 32 0x38c3944936a95fa0d8e7cf635cdb5f56e6bceb21c8a144f2d35f5574e121d17d293dc877849b0b853990b2887436cdb4ba3d12fcf3af5bafb941e9472a521afdc68cf63280bed318748f23e9c49cd6dfa2f85cf6033aef711a1adf2c76bdf04539edc8e68371874ba1ad8243baeb77e8bed99ecc11217b21eee87a1ed3982f284535c7afa1d5b85b0b8e43609d6bf02051963fb4f67977caa4293ac04ed3d17c13c66d87572eb85e345e9971e0a75a311f0d82237b9df4d9080bf42e2f996e40a273d878b6a75b909eed985dfaa97acf6c109c3a1574ed9b8c2f1e6d98ceb4689ff0487bda7959cd82ff7)
(br 125
(pk 8 22 0x11e24127b1971af46623ff3d2ce08c73d60f688ddb56768b812170284b969579a5ee17625e4197f89234d2321efee521a32e55e1d04e0852bf02f3d7ac870eb04f2ed328a4af15efb0cdfea843475f2cecc129544f5825fed37190d457e4a5d874c67b68fc8b3cf57c1e7b11e084e335b16d97b49388f55fa1f90cdb2bc3a2befc2957d44063132810c80bb4a7f0caf1890852bf75c867a59868144ed985d3f)
(pk 9 30 0x57a9c94864822e8682189ff9eb2804f944ffd39fea25d593fcffa77b8a3ba28a11effa0081bd6627840680ff976f205fb8ff1d3fd04633ac0b3213b4a16bf578ca65db5c994af0ad6413c341536c825eabcf3d7e5d236527ad334dee2884a131603597932994098a32f42bd7a463166d067bff2b3c8285785eda98f02c151adc4292da4da527d91eeb21cf67aef9ee76bc83deda97ef2bc578b814740a82fba5466d9e3864698f36665720a4aa2697b145e4327609ea43ed47b41d6fb4a479413dabc2bed0ca9f74948a5a57e0951018f213ff173b5a44b8e868269ca204196cc0d7782538be8a2f5c7d94a54f4a87db86949771eeda34340f28a5208c702cd7a1a12b25fd825d87f1e14b2eb3184ed983f1319ad9fe7dde6dc3ff2892d84a8ca2438beb90e9e8295e27ef645adc675f)))
(br 162
(pk 7 23 0xcf46b04a233c09e4af47ec966f4292ef2c67fad1abe336cc272fc1d9b3b20fb4cba9d2befca396af8cff9562093de119608cca35c98f5ea2263fcb4e643a0c64f6af9452b38a2f26e184863670f05)
(br 176
(br 91
(pk 8 26 0x3cf020aa762c270f22f0a8f5ea548a2b19dcc0bff6c895761eec91fac2b19e90043c9ae3e57c63d5b73173a679e87a02167f58a955bc7cff321e23f54bbd2253f5e4f601d2c5bee2734ce877a733c678663c28f203df8d4013da9cb4ce73319e8663c15df2ec5667c34c715bee1f0f57435bf7825058f84edd3c9fe8ca1aa74ebf799e5d8307af3525125e593d1e78272b5e8101b562e88e9e3c3d01593d84eebc3cfaf16158b7923213aa4331e7ac5969cf48cf93805eec52c88de5442b3875c926dc8f6364e15a7d0bc08ce8a7b94479f8a1ee2cb24632793793be32733387552e311ff8f2756a74df0c194bcac2eab3acb56e9848267198525e670f51897c780d39cd9e62c06bc9d68f01fb89)
(pk 8 25 0x10b7ece66ee9a7ffb0565f707ca7a483d64263ed1e732d4bccd6c55912a25c8ca2827165ca52f27f9aaa20fdf82eff895ba52bf43427319283ffa7f9feb4e662468c75f759f75baecc59e6a4633315ea7411a55e34e09a6be2f8e1929c461732fba5e3b8975c4196d5a5e758ca4fe90c5b8ad567b2eae44acbf414c422e0a08824752bf3044d9c46ff8a21f678462ac4878eeb2ce8d304cf31b1c5f4bd6bc231d7cdb198cf191d47864053562c8dfa3f3f6e46782367d59dd353d9069c67885a3328f5c8503c3e5913693d))
(pk 9 30 0x3d18f824795e791b4ac7a43ed1b77d00c7eaf98226ca60d38ccc67e8f4659c6737476dc65003d998f4992bcd22e32c7b4af7a34eb7edd760d387b997929edc608c81329e8cc15353cbdb1cc26a223f4adc1f653c82ec764320bb069d953f16766fd07cf6d067927e6d3043f672b2dff1e1d9b2acbf41f3c8269f9ce488f0fc3a671989fb8afeccbb02c8b4d412261d70ffd775384e19cc7fe12cd928c41f7e9cda4c95f97b1628e58a324663394728260c33f75f572565aedab05909510649b078907c7b9462bbaac65e575e42de15fc4a5ff490b27ee10f7d67589fb2fecd35f3386da24cbfad55dcaf13fc12533aac0b73ff2f7b29cc2959e7994ccb518561911815b83ab9374b4e65ba3cba4f4ff132de9c7b8321d8155a3f496a74ba47d93d03ee69aa9df7510b545da4d98c948d5e12abd6e2e6e82605f7768a324f20317d972c0bc7a08b7ca66349ef2e8f5eaf51c104dfa46511967bf0128df73383ce65a4187ffd8a0acf))))
(br 175
(br 146
(br 125
(pk 9 26 0x6a87ba334ffa4b743f15929142ad3c098a556b97eaf1a7f6c8ab72036747e436ae9da65d534efcaa65afbfd832a0caa81d22b27e450ac0b71852d22daaaff34d92adece1810a2c74b293653cbbc334b5e455267dafc56b24a067a2c43ba47705228771c48b5f43a6de57f87eafacea9d715cafcdf1fd24ddf189a227b4c9547c35de9091518d2f70f6548a4a99493979fb067f8b89267a27a0cd10f7466d9152564ef57fda10bb23d335957ffaa459db3dabced1957c14cb72c1119ee1d60a6cc1173d90b58abe0a0547abeefffa613db285f495f7fbb5e790f4f1e4cbdc133dfe453fc7ba34906afd01a0c4664db0fc8a67aea3576e5847da8abc8903d32ef826ca9e14813dfff6392a322cf64309b589e51a3dc33dcf3cbfd322cf796057f8fc9563c55c605c119765c322cf3cf61f852e3454755f015b)
(pk 9 26 0x4a92a8adf96276c72645a0a91cb2cb68c99ad0b6aabcbddc4cbff16457bff4ca916131d2fd653619174655e422cabd1e24b2b60200cc90c2ef0a5d1ef23489eda78d5d2290f94b821a5831e3295bf0f7280865e47db1d3639f157dc3d012daacaf132fe9c7b1f29453efc524782604be5827b65079e515ff42cdb47f75dd122cf253a7e8affafc06fe8091e8d01190af061509bf099e9155389b46e92f7fd7bcd30b2e83c0396013e5fbb3216cb3c8c9db015b116bf1498294f612f13f6ddf22d961f9b69ee39f153c8d33d22a0d96984564596c0bef975445ed9259092534dee1365ae4f2aa3d691279e126d98262ab25f2be9c2b134e3a9e3baf78524a5b4261d2abfc92f75f0f77df058efd1895e5b00a6d5f4559429fa5b248b65fafefb63d464259c111878df553718a8932d9654cb3ce38087e56d1ae5289dca015b7442ebebc2212db6d56b265b93d8508b1e8aff91e6bfeecf))
(br 176
(pk 7 22 0x1ff3ab76985d740f6960976c9ed5e23a76502aabee62b49658a8c8b316e4c5978651467548f957db3d9e4c8a5dfd30554c5fb8ca64322e459265efd7b80fca3551fe8e7fef23866495b2fbdf9f7678ca6bd1536d2f6f796a3a712199a8ff22d4e7b0a55eabdd0f22529771757e8cc1b245398462494e78a4eee9fbfb8e647943bb3c3e6909191301)
(pk 9 27 0x2396a811c38957c3dec83e9d0fc7ae62bc2704956703ecf00898493dd1e38be008f74a77554e498a8b756fb99e1f6c3f558ceae90055f6d1533dcd1a5d4e24d24b811cc02b658e8a99e9a9b69d1ea30b74b9e2c8163bee6395f53536de155ae5156be3cff232fe8f2307def4d609a73be64846f7fb6235b3f5cf4d4db2d4e8aa7a67ca92477672483dff02a71303e32995769e9712098a8f7529a8865d4aaacf3d2e9abef647bc70056cadae53a75cf4db2d3384ff6048cb5799d1bdc57b1cbc297638ec292a9cf53c7a9d36f06fcca026affa2964bfd2fd7fb05566799cb677cd38baa72bc0551dfbee438919ec17eaa995a7da590282a09dc4d2e7b1c1e9d2293c951ee8d4f67d9a23b2e83ebf4bbb564ad0545da93fd9e9d0aba41b554fb3d9a2dd7dd6412f297012b1e7f787b525a13415fd87a46038e2373c028d564241f3dd566227818e62adcce101d54b850f528c11ea3c13937eca5d2fc3e0f57cb6677dc23ee67ec3fa4edbee5fe08c556b1496296d19aa5d2a93ccf3ee94950b77)))
(br 183
(br 169
(pk 0 0 0x0)
(br 137
(pk 7 35 0x3d09e2be9acaef5828d6e15ca8909929655413fbc123597f8b6a88d0e258320d8b5c89cdf0ce86934bb36214508da426658eb76cd652ebeb54df5c90c0c47773168b7dccdee97e12f62319cb348844b2df737c7609325db16973d914aa036cd683d233db36133237f4d7c2b0f88ab6ed)
(br 125
(pk 9 30 0x1773297aaf42dfd2f22b7e5dcf6835509d8b11bc8c595a505d8ae97e83f64650acf01933db232553452e4b29164568d8b77ffc32472a1713d0619064bf42568dda5a6757a5e69dd6fe67890bbbdd66fc3f76965188ec4cf339e4149506df02d32b4a31d7feab1984eb20f9e9a27bbbe17129d4215ddc4f0308c97f55632973d8ed3a5f9ecf2ab57bb41f01a5e6fb771c650a8a32ac4cf69eafcf63126c4f306ca0c8a9d6993af702b467a059a2d34a89e8311bdcd245b2e3116b24782171201ee9942b253eb2309a225067ba10d7a30eac8e2ebae486e36780ab25eb28908f4cb91622bd9e9da62427bfe788c2b0513df08c0c56bb32ac6be0c9940c8da643a403bde2b3dccf0b917fe174567a13852832e48dbe3cf311f271e38078245afc12cf3db742e9443865df691225afae53a2788d084e315268322db33dc2e5eb29089e7ba0caa14ee235cbca386212956e9be14aacbb2a968cd9406451efff96591b34bcbb21b05150e9167a679e51ccf9b0f43f4e90e7b57d823309db313caf6e8c9699d77454233d3444f03506dd2d33895b)
(pk 8 40 0xed66c84527eb5fafa1ac4f0a4b5b337d2e439bebbb1cf44f2ab748b199689ade17fa748c292ec1f1dc56972282e0b2ce7b372a833dc42050564a0a19c747035a78204e5623e3a108e5fda6972d22f07672a2173c9523d0ddc2b3062ac622a7df7ecdabc17af809d0a2a2b1daad9b76852af9be553d4b8cc2e27b2cf741b74c1c7030cbc87acdb3adc228913d967ba0d9bca13c67c13ec9596b75dd6c3d2321bee2fced057db5ce5608dac721bfc8564f48b4777c1f02ad810e8e033c9e8577cb6c16abfd7e6f917153f5cf04bdd06097b3ff75770db3dcdb2d9e31))))
(br 146
(pk 9 35 0x129205a424f431c589e497b00cb972bb0276ff7c318355beeb249cd87a22a3ff18e927a8f2ed8b7faca0c4fd30f4129bb1172df3b336957fa48ec6fd95d1274b19daf3954e9d2bd820825dca80aa6b7a796a97477ec71dfaaf8f39564623f5727902f6956f4463f60b661757dcc317fbda74ac47c9593ca9c26414e95ec1bf15fcac1dd049ca7afde8d424098c277f84df720a9ca7c10ad542bafa748731decf28411ff97cbeebdd53fd8c038edfcaf1cf5cb36834aecd4f53825e5db6e11f1eadd30afabf5924adcc55637c4a305009ce54ffb122c5fca6309b054eb6090c60403938ad72bf1df7a31394771b556b2099487a84399ebec3ed1c921cb917d54719eb2d25fa1736c85731a76e0804ca7bfe049ece87696c0a3b70f54fba53c24df5f56476172e8d35b46f27b7dd9e1cd82648f23c4fc2917124e79eb0bb64976550211d8b99f6052e6b92331e5129ed973d014ce59822e7684a5caa5d3b02704ee67b5f1fe7acf1cefc036e04ee63681ab757d09e4f6dd03)
(br 152
(pk 5 16 0x32fb82abe00ffa572a9ec595892e80dba65c510675da5a3d)
(br 176
(pk 9 29 0x1a4538ad180affb760a3d97be7fdf70cd3cbb235cabf4d65619fb643a3e7faddf7235c878bfbd7e4b51f4354f7322813db7167b55890e694897ef140a238fc725504b79d0a57723e338674c91a4c976677321c2545ee308f922bed9698cc87ec53c90cce0a33b9acff832cf82479ceacd26992a715b0556439778b05a04e782bc26d9e4e6c74bc3d72a71dd9e04e82abd6a94e8550d47cf69d2b7db01b6e4555891cc92658f0ad76dfdfb02b716e33957baa22a05691a802a5604497a1498faaf19510b67c117a040d06a36a1ae1531e6a12c5a3d0e399e4259e012d490921dc60a2bafa30c78abf382827a0f5646d0f4ad1894b542939f1a8650d641a86b159a2fdf8b0c89d7e46b3511c199eef85dd73db75f703062f4bd91a893d55a75355bbae6784d7246dd7dc9539e29ff061f)
(br 119
(pk 5 22 0x1ff2456257236beeeb97f65a607fe8240dba949f65d1dd3ac5057841f559cf)
(br 121
(pk 7 28 0xc10fd032a76e2a60d3c188145718287a4adf819543efc8ecba5513d5f3ca9e454e80c692b5facabc3ded1896c25ec1165685e089e12469d2d8c6c40305606572cc123e2a7ca3e15e454072a86acbedbf51f13c0a5d8a554e83e312dde8323fc4e0bf5f6c09e53a0f96c7c8c4f6df08b4540abef0b14b6bbe518204af367776547cdb229e55f635b804259c2bab)
(pk 9 34 0xe677691976a5ebe8be11e52bcebe4b0426d985cd3157dc8f9196b66172fec12bd72138f023d8ef772ef565962c3d34dfaca0ab2bf477cae48cf5df7ef3fc32ceafbee47afd1ae4bb12cb1fbef939e576d35810981345955606acafdfac5bb572631dca805ec4609d56086712e619fdaadf70f2e802e63b62cff02a82a7b07974c446131f07703351187c1ebf6a7ff0983e8a62e74acbf0ac7fa9d72fc9588adfac74814d42b369e85c3d23670acec5dffd6c69bf9d2e9ff06230f826fda5cf29d450f51f6fe6fa5f4cd3bac5148567dc7187fcb6ed2ec291ab7ffb3726dc52b24088efb6e2fcbf7307cba5b629edbb777d877c83df712b747cf6040957856fdd504c188e3e3b2ea74b75b00b4fec032a36beeab16b81b37e230f81fa6450a58a4f0cf243d698f09bc22ee098c67fdaad0645c70096519756e4527ee782304e554f33827055f22afffce642ab2c5a6a14bb4765d2b0335c9b7c1f18c2d5026652e675923356fcacafd590e7a39f6e0aefc25e48d49edd62819bf8cb75ec1235faadf76eb17fd8eaa493fc2e49ca5b7696a9c2bc102af99c49d2b7784c645419e476672e83e5b2bf1caaab39fc63985)))))))))
(br 201
(pk 0 0 0x0)
(br 165
(br 111
(br 175
(pk 8 31 0x196736b4d391930af0ba736d529521916bf0e83d16adab9cf0bbf29d37e7d6242e4a3c670d458476174e85c73a85f2c0dba94ed68f37dba242b89fba5c138a3986d7e9f69bee920596a31fc135f03ab6b5c0c2af82baeab7e78dd351c5f977c7a4fc3dd267090f4ac13f7b22c9b87eb592182bae599f158254e5b2a759ab75f72ad2a6432f66919bf12a251623597dd3e794d493b752e861755ffaf174da176ca9b4d08ab5ac28f92981bb5ad3ca2a46af8feb147a507b64baaf829ecfba52996c86ee4f9eb4623d21bbcc286db209af88c161f89f858746e43235dd643f670cdef3a93ebb7e2357d1a82afc1e620977d643f5b2fca79f9c8255724a71924e3696d1a99d2e437b1efeef7)
(br 179
(pk 8 38 0x2d31895913d6e5d22d9b253ca720599b399e4715913cdd9c05525e1719f6c136de61f8cef6d3ecb29f66314873ec953902c3f671b1d5b3784db22d356599fb8eb5633fdcf69d253994f96b256430145f4919b33046ece3a17a1785beecb62adde61d253ee1e1946153f037327d89e9f012e8eeef93621756b59dc633613563bb4d3e791d05c7ed2d98679d0175592e9591d7c2ac298d829f67539e8091c4f6c3ae331c8ef0b079499570bef87e75f09b65a15d712f0b17695921dac156141ff502cfb31dae9ce60f75d6486cb2362abeb66296b37595e928f53b6b4c56461967bf)
(pk 8 27 0x3396b27327a75dcea6d16cf94c4f629b6326cb5fb74a72d028f2de4bee050146015913dd6c40207e64f2ef8ed3a127d89efbb74a69f418da1564db2edac92751d864f4247b96d3877df59094c8df059ca7d20510b159d966db043f0090baecb37d649b5afb8c98168f399a6be2e2f4b4a615394902cea3a0ea1acbaefbdac3d9299b11b14e14041e372ccfb1da67b62abe7bad86e8adf90deb21cedb396c3da9c2def784a6cb2fd6996055499968ab1cfe3d94d964bf713637e3608858c6705a3c608cf44ef85cdd1ef5b8c0b17f8a83f5b0fb374d8e8bf9db02c8fbf46b10a7a5ba02b29f090dbed8c98cda2d776700ecc8c0e992ea181264c5c0b27d6ebe33816737518d368fc5a9)))
(br 106
(pk 9 29 0x2524de9d60da9b55c6f595fa979a5da59642e351a735f72dd5d72ffb5722cdfa6de12fc255c564a9e6bf57099f076c4a62fe2b8e8aef6d3558a0c56f29d2f485cfa54b5d117e272e9c76cae8d4c8ba01aeae7a7c4a14b885893d2fab16095d1a58c957cbf8fd21ea51ab7f775112e94a29f0eafd8ea92ddbdbe04becf3c7cb865fd7d4aa52d2f593f479d6f30e69b491a545561fa3dee049bdc871a639bf0744e28d7cd2052e3d1cd28a9bf53064e69ca0aaf556797ac3f1fd62afa527eeaf34b875bca90e946ef152f42d875eb3b63e47abba8bcc8494274fc190c9b57d514a436429c84ef6d2e5ebac8a90a9850d7956a73d5dc85bc8e2143bda8165ec540bdf0f67ca775bf0ae6582929787b0b2c4bf8d744f20285a4d393f6a3dd56eb7d0f465b61f94e7712608af3e32861b6ab0126cf53aea1f82d967)
(pk 9 26 0xbf753792af5659ce7b36289ea497eae1ea535f0cf7eeb2d8b6ea362899dcd961e84bed83507a7506d996acabecb78572170a457ee1b4b9170ebafa3e2a28c91c726d65ac098a7a26b972a2572554936173998d8a1d1ba3cb5ad0fe36a9e8b2d1e133a3f9e9742cae2d0f6c9c722544122e4bcc988af46d4b5548123cf7894aef5aa71706fcbf10a8f7c5157c2e1d2d24afe2b6e16f45db4e0b8cad68a85588bf0eae864fb4368d1464892bab74e456ae5ffe797e26289cebe19782e6141da71c2a4306a9ca9c572f76ce9d757d82979e83a731e8924f7e7f482bb2cf7518d4c2d993f215e8a242327f219361d0b824a4cb9215132213f96b4fdb313f9f5f8513286b50756c51293174a144c8ffdb82257693663210e85fee3cd8adc425b152fc649b55bed95c6adfa8add1502c2e1d132484e7b47b8cc6421da7f3)))
(pk 9 36 0x7dca20e85ea3ff2183d72fb8b648e7820d53aa95116e2c8a97b21442e38a3a451035ac4513062b71b750ba5cae0360df99d770080d297737a9c8741acad651426599637da2b974b701f50ca5c4848abebee92c15eae4cea71970faa8976f201ae27746ff3990aadc0dd47fcfa0a9394d79756476fca9db324daca20f4a3990ebf4d96c7546c170de17e5b30eae58e97ed79559144636a969099e839e2dc310b3974a2b2ed2dbee0cb9e06490f65bc8595739bc9099c2e0bff8076bbf2c59b8a51465d06dfd294a82e0322db9bd7fd556d9ad6a969120169cd94e237dbcbcdbcdb6cc7aa239ff9fe1e2bc68df241cdbd6ea22908ce6a36109d7e5bde84d6c0522de507d4525bd73da4a1228a28c4b74276812dea45495d6ddb6b6914446e6c17fb16bf4ead6f708d24aeb506ab676dac3dc10f43e23f116ffda40552b910988d96e120fb481824ed7ba75f725468b9d47aa75486df74ea4aad9c39989bc51c12b84df7339e54eb5ddcff176cf9b9f))))))
(br 119
(br 141
(br 175
(br 160
(br 174
(pk 4 12 0x59dba52ea5d64ebe2bd5f9f63b9b6129f)
(br 186
(pk 8 27 0x1732f6ee485e4be6b7154a3eff052cf0de6051b9643dfe4b539cd086f1faa2d9fce1505d0b2cba832dbf45b4e6fbff9cfb4b96594db76a9cb65d47c2f3d6971c02bd7bfa3eebdaa5cfb7af76974968a3c6ca3f7a36d2f4902c8fe3a5c49951aafa92cb76929757afd035f9354e8f9f2ca5ea736c6e9f6f115c70fe1fef42afc05ed924bd2915f5896de5963bc495bb259b60a73b7ad8cb5acac56aadd57fe05ceb2150bcdb5065b37ea80b1e6842969d1c053d6fde9648940cb51705e68a9178f96a4b64cd31742a12afb4dec3)
(pk 9 25 0x36d1c831f9b236bd6bf3785ee7014df169ad8b6df0b5b6c701892db231261aee42e74b003c737b6fb44fad8492bec4a7636dda4501aee61ae84b090358e4278a3b6e5c129dfcab74bbc4e1476d8db2e7b5187ee733bfd340566a43f855fb98ee6f02af92152fe027b72ac5de2a5ded11cdaf1de6e0bcf8b61e04df7c408c873b71f4912373fa340db53a25ca5a15dc761da3e043718fbbe5c37adc1c7906455de8f7f8299c12db654bb4cba014221a9076e3d2f960f4a92b299d06df2e40c3f82f681ae730ff44f9f6dfc8ecb2dcac8b9577210dc8a963b16ede42ba4fb0ca95b914ba423b255869422bbc3fb7f88e776b86d717427ade38ca618dc1a90e83a917508ed7711bbd961596915e6373b6d9a0c871d8132ad88af5df4bef880d5f56efb32e39531faa2520c0968ad2e4700a122aee3b10aea3cc3b5a7)))
(br 157
(pk 8 28 0x2ee5b1f6aa8a85d5a37586b63d4a03e946cdd29c068fda018956e58e16502116ee8303406058a88a8483038e16b0c1f0191d6e2dcabbb2c7a031a6524e8faa63cca1ee387cff90aafd1f03d1c8a07c0d610fc858a034088f062d80cbcc76893a364b6442255b0db9d7e3d12329fe27ed910f5fb9c3f85a72978dd6bee4d763b761e96aac95e141adc86e7106ab4977e17c6bf461ba591e2e23b9071ad85aee42a4c3e684d83e268784d925ad7dd72372f838895dc7afbb74ba376702494c35dc8a3d47b2ad63935db26bafc67378d24893fefd5aca2b69afc8add7392c5f5c80cc35df2c4371a499d77be96e5ba706b7e92a3e5b9e810088e02bf3ded57)
(br 162
(br 125
(pk 9 27 0x273ceef2397ca5e4d73874a688e10a8d17d1e221fd1e8c022d4a1fb553e3711ff02cd0d847343fbbcdec30e17fb8d2b1535f6bb85530c294c24fb0db1c598d06ac74a46f39de0ba35df1363f07d770153f88f7e2ee1f73f89e31e00f51b57d02a2aef5dc8ee7c526f1da9fa5a12fcf0ef9a26bbd7ee3b526f7c043e464b1de0933af0a02713be4be68b936556212bbcde2fdef03e46e3964e6180a54fe4316a178f9378d3e371deebc952be62358a6ddc5371a38c9c5c955b53e85ac4e1e3c4707fff28833448c0d5ba3517dfeb11d86c4f4d534dfd59c29cf84b2d1f63886ce97986b726b85d69d79ed7e36b2c33a6bbfd57363467178cfe67f8fc4d26bc682ecfce9508f9ded40b112daab7fa543f4646afcfb7985e6f8f31c7f26b9b8b6bfc1c56daa3dcf8a3397cbf4a96a8dde1de86e72168d967fda889961f799ff1e7397c5a07ddefcf4fbfe6e557)
(br 100
(br 179
(pk 8 26 0xff2180abccfee1d6e46f89cede8f272478f835c65c6e4e7fa6d243bbcd1e4d91e687f7796a3f92fe8248d4a36ac9e87f1ba166f30cb6a9d25fa7784a3c391c393605bfc7a5902e16a770c0547f05fb2aa5979f891a2f29eacdc63c4b8e4d6f3bf8c12379503cf779dccf0b05e674ab661faa9f77e3fdb353c2cce9242c49bc9b367367c1b2350bb29d1d8da6f17d349ace4d553bc97fe94fce23f9e290b39d270bd24ff9ca3c70eef29cce3b49bf386839f354466897149f490db8e472bf4e42ffd2487fe71e890ceef251df35fec5217ce9c84a4e4e5963a387726c47a74907dce5fca4791ffe92a72ab556a0fd25361ec69fe85872239b8164adf895dfbb)
(br 99
(pk 7 22 0x13556b75b86d0b256effe5afc9a77054f849f6c9a4f778021b05094d9f6e7dfe8f21aaff438703ce1fb2ffb6ab7fa9c35c387fdbe88cb3ce6e011b9e8ebaa6d8aa71ea82485aaa6c146d1e5bdf836fb473ed996046e738525093b076bd927799cfb06a059a1dce9ec923626ceee373b0c0a618092afd3e1262bbcfb6eaef15)
(pk 9 24 0x47275ba1253788787b8a07c19d48e042affb44eb6e5dcb215bc53238fe6e5de9311c87e20a4b0f0ba2a36ffcc77d807a8ec6dea8871f3fc3e4ad3a51bcc70207cab541fe708e94a607d1e5b6c8da9d1daee7d8942848d80f0a0364b0c1f32a6188aa3a488d7a70b83ede8f1b5baea9d0902e7c01f8d4bc2ef34a7d91c6d2987a3d771b60f9868f13d2f58aef0b9a0e70ae887ce7534bcdb479e20b26d621e8fb15bb778ea75027f23dde47a99652a543fafe078d92586454ab22cb03e7c9a8605eb91eb3fe46b787c07d36ab75cc34791cce433881f25299978e06adc7a079d84a0c61a1b6c2371dd142e2a2fa3cce932ffd0ee67bf01efd4d804038e7636c93a38767700f0c6f0573b753aab4924ffb86c311c15347ab28f4907e7c01bf5bac46efb664fceef3f436a3a0d62e77f9ebe49558e3bafc6e388f564478f2fdde9d0f6ee79957347ab2469f7ebfc3faa23f54db3bc4e5)))
(pk 8 28 0x4d149cd589bca4f711eb86bf74519372afc8a7c36e885ef11fc029f4aaeee892a3ff885ebf466ab781fc64d1fc7823a303e66ed86778efffc938c7f46b2df43b888b8be654b3765fbbe9c11e3c5cbaebaad7d2325977a708a50a0ef2ddf22c711fd8ebde234d11a3b8dfa375fc785cdb0df2a7c9a155677986924b1df4e1fda846de0d58ec9dc37e42e9aebce02a3ad5c6e8a3495eb013d916173bc1244eaab03e451a01372551c3fb0ce8d3f38041f0b8fe61a9d3e7dff87ebf08aadd72384a3cdb0fd3e978fffa5addd362a67)))
(br 180
(pk 0 0 0x0)
(br 164
(pk 9 27 0x5d25896a638c24bb2a975d8a3152e7c555703937f3fac5cd199cab6d93e2bee88b1437ca9b4e0346ea72bf7c4b0f5156ccb57d5336c5f339ab4e9a144b4f94f6a9ac7789b6578f8972d63562bea99af75c738f6507bbe32beda34313a8d8e2fb66ab3db8554e3def5ed542dbb22ab9b60591ffe9b962dd1a2a0f54b1d2e16a5a4e39f7c9dfc8960b339b6b14d77934a94b1725e7c0ad52ac73ecb3baf323d5c975523daf23cfe23e8886ac8fbe96a9b1dc5f23cdc2fad422ab1fd7d170a4d6d964f6a4d3f151f645429555245be1d498a60b2b9ed7ecaddbedbbc9a8a87a169cc74798e1ba755986f30ed6aa70a05372186f151fe1ef1379671de6553af5fa2a44ff4fab96aca0aef27d8ff6cb732e930554ad562433442c6c0e6c8fee8a7d951ad15caa5fce3221716da937cdd105dde659976a42145f08a18dc0b150eeef83946bcc86beb8cae96e61f)
(br 186
(pk 8 22 0x5cb8c578d05dcc5f07b5eca26877fa6ea129ad27d0c06128ee6bee06d4fd629fd4ebd4d1dad5aed53d8fd5af34a3bdd78953646e771b7f8a93e45ed0376a6bcef22a7dfe4547e6e0b99d24b573915a76bc1e1fd0b4907e5469bcb59ad31dbb429ce5aa388c06e66f2101afb9bd2eb4b5bd00f54831b67ce33b25d14f34fb155d2c5547c49da2e30fe6ef5b7f1096b9ce7b42031b60c877ada61b54d05476fba502b35c2ae56ec17cc55570da2aad077cae6bd1fd055e626a942ee32e8bef35ef449a46db6ec7e6a5bc9a14f273e1f)
(pk 8 36 0x12a5dccda83454b42b1adfa3861f6dac206fb91debc359b69a85eb08dc1ef5a0daa95bd00dbd2f26a9bf786c8a27b15f900c0376b2df701fcb1fa95d06d9f570a61105030d87cb52f26ab93f4efc89eef354a6767694dec4bba1cc3ea729a2bdf022fb91cbbccb53e1f079bd254e5723b752c733eea7a60287cb44f2e95dbaa74203f96b9114e74554d18a644ae7f92fdc9fb503e840bdf13e445c47a6738183b4569f74054b47077a1dd07c8eab11fd12f0fae5ce25a981f17218effd2b8b42f2bff99c6f46e6229cc3785537e5f723fba2ea3e8e235712e8f4e35ffbdb3a168948477fde5c76f30fafa4bbf48476e61061f4ab2682ac5698edd77ef6886d40fb7a481)))))))
(br 179
(br 157
(pk 9 37 0x1248e46fbb2d06d33be637880d1afd5b915bb26fb67598cd79363716c94a4f6d5872c23ef8188e34efc185b6db2de2d358446b4ee07c8b2fbd93b16328186b25585187a4596a4c5b1b563f56e292561e716edffc5b7d16f05723287aad2cc1117380d7d072b71dc6e1fae45df70ca859eb8cb44d68dd76585d6efd5ca4f68a7a36090444ac925f123d8ac8a8369cd34d65b362c1f785fa632185df709dceca1f8beb94d60a9d52b766cf6f70272d0ba35244afa979eec77dc5f5cb048d469a43538e189e0d87225a63b135852b0afa2fb9d8249a703fb0c1965288c971c46f71651c68fdb2a709e6ad82ec15fbc283538522bcd9254e9bda2db1c2efd19bc7a73b649dbf716bb66db8125ece0a456029d4685c3f7af117f99cf754a0cb6b2cb62ee812441f0bd493d1fc777dc5f4bd8a2486148dd8eb5721ecd6087ace4b53a1097758647b3777)
(br 161
(pk 8 30 0xb677937149c9b4cb3a01f8d2f9363faa98b7a46a585e11ac56ab9c3fca4dad91a7c763e45c46d6aad81f5dd3aba17da2257d92d96b5b891fea23fd4fb13894777a550bd25bc558e2474bbb16c4b4ee34e9b822cd6eb4d4f7e91e0d967b9bb09d4fb4c1628c5cfc7ea4532ddb865f6eecc66ec3e0797cfd3773896f5feb53b7049b719cd0e1ce7d6a4191c9a653de778b69d7546e694bee929453a1f763dcde1632b2cdee73bc6d7dd2496a719777b46e2deec47031cd0a53777a62ce6bd335a173aa97b66c76b7677f5548de42535a47e740f3180c769d21d6a0fe08edc5553ae6cf6b797)
(br 87
(pk 5 19 0x1ba67418160f77de6e63fa3d7d0155ead9275cb3620a76ee12f1)
(br 187
(pk 8 28 0x7c9ae6f5ea75f5ce04fb0dbf57e4578a52a7755a37a34d7b68b7cc030b0ef7d259c7356799f78e0967584978e2cb31ad40485a360a1af37fb9993bbc9a2ae386d7aea37d983c53a8179ae6a74a5ed24039b13ade172ecf1948df64c55a8a4c64e4057ab3fe39a58c7c5831be9c03ce92cd9df7b01b767f1590804f4832155db50d7b69a2bd29a3e12bf53baae4062b07dbb1eade7c77f69350487)
(pk 9 32 0xb73e177e85e3b63a5d529d09c5b7fafd6de64773b178abeaa54e977eb757707d8211fb29ac107278bbd956dba975483eb4eb3e3d5b8107f5b3b8f0a6a7d24c72e46b52b97ef2eadc7f469bfb47eb9d34c6ff77d6a5d8bed542cf7434ef2a9779dc50938ab821b69afa475b5cb9dba3d021fe3482b70f23cdcc53b58a8f4ecb97496bb9dbbfe6c7b81e050e0ef75c521c0af41f2eaa53a9776a7c6eb75fc18b45b78c7a5c4d69f5c80dfbd9b73af4fb953b4564b5a9a29d54addd52eab376b5aa6ef059b3dcdb7399cfb5ebd8b45a8f0bff9d7108d6e3417e739ff790e6f23d76bb680c9af1f23cb77f3fdce8a4b17cb55cb2bff045a8f25df48d9705d8ce7fd3f59f145b2a42789ebb4f723e7c4855972caa5d7156e756f3ecf68309304ca27ec1b531a161dffc4dbfcc702d542c8f9123e1cb772c5a2e60a3d1a221e46efe657f88f98be6f32e6e281e1247e345f70cbb6e9ed9c093c5e75b16e548337a5c7a1285a542915add520e406b93de7cc5052b7e262bade885bdd0e3773)))))
(br 187
(br 161
(br 120
(pk 8 26 0x1b4cf660eeae43b851de0d4fa2a9a658111b4c9fa91b6067b29c08ca0b341a53d58db018d4bc0bba234d015303e494e7959db82ee0c14459796b767b9a4b1194cdb37dee15239b5569a83549972dd348ff73792445239f93f3072f0b8eca7ba4fa3378a7a623fdcfbe2ce94e0ef952f5bcd1756ec68a8bbc118b527f08fe57e56eab5390ebb32aebcd152998dc2234553f03c4673ca3f98e1611c6a5997248d1b1688eb79223a7e039b94bd97342ecbf2912c76b75eb2d824fc7f8f89f8b8514e02dd3ce6aec15aa4ff77d4a7124c4f4fa9cd7dd06fc8ade158535fb936d5456729786ce71afb676ccbbb53c9b0545f53afa3731811f7974fc93ee8a29ceaac02de559de45d31dc83a92ddf732c2819661f)
(br 125
(pk 9 28 0x6d80e29615bd0b2e9df2742ca4ef1166a99726fdd018de8d020b56cbecdb167783d3e033c80add6a9aff1b71477edd3af87654ba7c71ab0442a1134be9f5b96f7265ad3bff40ac5252b52ecceb625bbd56427f1682b296fae2dbf50c6f172e5faff09c8dce9f02fbafd3ca7eace100dceef25f948585e680a1b1f698e2d55ea0cceb73b6f3455ceff7198c5f657ea6a10da42e37f9edce70a6a99ba36909deb5d762722e0b97cb54b14e7ce105cfe637fc699417c54300a0cbb1fd6fa8ef1e7a8dbdd71b2bbe6eaed3e0236d0d48a608cd4f8ee4dcb5abae41cbc0fff0b65eaf2a2a32c5c171b529654d225a46da9965f3aa3537d069f1fcf71569aa44217ea7167853e9b2f0a3bc15961ac3f2a8ed6137d8b2ea6a229d22ba2d34154fad8140309fdf24f35d10fc86ff31a2a0401cade1f)
(pk 9 35 0x1068a23eb48e23baf5f5bb16c6ac21fb9d6d35e14b8b43e13b7bee6ed1ad40abab95314f4c561b6dfba6edb870a9f51d405e725cd4db7fbf43f4d0e8f562ded6ae58b1508a284e7399375df71ef7477426ee6ce8bbcea0614c1a9d4b92c9c87c8aa12e99c06dd9f14e1091da61f8ace15cdbbcdd117ea46f7cdf2dcb62d9c919c25ba7263a7a9c9b154d58b22ba22331a0aa1ac174539538862acb14f43bb970f94e4d43e7101f976ecfe3761f75c86ef8be0a553da9c5307fa28fb781595de3a2b77d01a8f86a2d46eeb9143eff718470b4e5982d0b4fcecb69ae5df92dd16b2c1e1f839435baf375c5a45d116d0c7f376cb4ec9ce12cc5b65273d43f798ddff1a6eefa1666ecbe706a6edbff4435150ffdc08ca1f3bd6e431d9b6a71df1f4e92dba4dc55f4bb521ec0c457d0fddf6e6b232d8355c9bc8576434c546a5cfe91afd4f642a54e9ad4628bcd34ff22586a549b44b9226a142725edb41a492c64c5c47bc4ba9013ad1bf5655ab665dd39150896df117be16e978554a73d52409d4ec0354b4c1aa698ac59b57462ff48c15de6f79)))
(br 157
(pk 7 22 0xb71f2dd1e96736b4ce1e92c369d6996f9cb75484e2f89e7b284ebd5f99b1ea543621fb412f20fb6cf608b9c8aa95585d4f159e2f38b3d98b278f33525f64f10694f8fbeedd3740a1bd3cbf7a759622c59ec568a887dd13d1f5fa0da61e62a841f0d96c31b2db88eb6ff2934937788b56f961b2dd96ff5520d0a681a70c5bd831d9be8d21d965d5f8f5ce13b74f602f103)
(br 169
(pk 9 28 0xa4c8af8bcc0ba86ccb9a758d0b4ef6fe1282ab73b6054c7755a5253a2a29812e88fe21de3ec71df06ab7999dbc0680564ef0d85f6f455354d562d4ef5bd4831fd0c5b8e3bf54cb94bfdcc1e87ab2386dc27f169bbc765d2cad51cb3d57aff0e23cf97a10b677d399c852e8343514453aa101115bcf6d7346bcc283fba8b5e236bf3c8f6e5d22cbc3c23b2cbc4bc80c05794d3bc5d03608891479a746bc44b16c9625611dadd6a5cc5a14e9e27a0684f4a44773455dafb8dbd43d1b1bd4db63bc6f592ead98284a7453f2095b830b56c96e63c9556e4b4eaa77f1b7da7881885da368f53a5d6580d35117ddbf84aca151cc1a538100f59f07cfafdf911adf1f2dd2c0d29a5d823b2ea74063d54ba8b6fdeb5949db1bd3e8e2ade44b7f11d295481a53454150d8890aec5325fda9a8a764458e793ae4b23b6cfcbbc978100a192976aec3629965e404ce369e8ba4f88e7bdb4f9b)
(pk 9 29 0xeb8b418c36ff9e8c7a4fa8253993658df450b88be24a7a20f42b9cf7fa20a3e042ecf6c8fd25d4df9fbc3cf9f597e915360d2913626a6c5b25e6e89c3aa858b6fc4d9fc27aec08835a8f97f3add1eac9ce35870edb3c8f514a7b08630812edbc3719428dc9a5f0f98e7f2283523e79e670f61f0b67cd709371a9adfbc4dbdb74cd65fc1c80a97132b8e162ac3fd103e04f35d763540fc7c2ef317c7ce56f26bc81fbf732c9ec7a5ef0fb753a20e7d8e73595594f616f1f90fbdb29c7bd720d2c03f7bff2830239bdb7ae4e02741cd1fd3a4b7e48de6675fb9a9deda6df7c07dcc0a719fd62f3e736d49815e40b6b9630b1bf056a9b150b1e74d36c1f87807f52908d5ad58201eb15652ed0479f15b1e4979b0144b45569df3781e1576d3bef6fac223e88162ab77312d049a0bfa39e4e2751537b990cdb539050d7e9a2b79f1bfc56c843db5cdf7235db44f3da9c360482f15c92c066ff554a5de1530cac16dac8f98fb36a4d157ef034de23013d078e7d4b78329e741f78f68b637feadc7aa94ba6bc3bb))))
(br 157
(pk 7 20 0x759e4aa1b3180c2652f1590341f3dd06cb2c9079b1e91fe2069bad3a7174edcd88e2596b28a53817b5ee3c92d1ac30de2afc12c75b96e3d5a22dd37fb2557883e7ba343661a108713829b6f107d96b2bf688cd9ebd8f20ab377)
(br 161
(pk 8 28 0x5d07c2ec7ca3e17b36d327c2e53db8cb507da76bbd776e8de845da9c960fade7c3dc87056d33589b3f8f96ec28e70d5ae6ec9f37e09b626cfed33dd54ed2dcd9edf9e2ed1f1b9a2fcf77b8d2a37a0f74edde8f22fb8d82e11d67dda372d33b74157736c8634c601add7f696bf3e72234fe0c277dcdfa5d31994393bc9f3b6731db316de5aff219fa04c5cec7ced8d4477e9e48a7bc5b4e37aee09dab7d5176a74b1e47d8f706aee6306a278db3e75c0a0daacd8f7732a9ebef9d4eabaefe594e1c9defd97c506bf07a2dfcf70566c9b3446ee32346a55cf15)
(br 59
(pk 7 21 0x960faff287e75dfcc69aff71bc9d577f59976594e6c135effc565b66e30fccef718f1f7adc71e8a92e226363a2abb9968e3403f1f77f3983e208ddf7e78c7bfc451a244bfad82e346954277631b7612fbbc43f7183f673a25f7f888ff4e9de5fc961f849cc5fc571bc63d1a8ae6c3fa1c2f8ed2fe097f234391dfbb5dcc60581cc5447f148fb1f384998a7f3d85)
(pk 9 27 0x23ee32fe02a0e4be4ce4d9bcbb0c71fceb016ac7c3fb4468baf7929a5c3d07eee1a2c7736cddacda9f8c5a1ce54543ccbd891f654d4557a823edb897c86c5f3446ed53783901526b96d7451558a5ce365417b8751766d8e7d8162e23d07c86e666b12d7fda23ebb27e3d7e9d621f44441f1ef02d3647dbc790312cde0f84df44b47eee2d3f8d15dd4e4bd51e77616eec0857151763cd39ee4341c12527302fadbb01974038fadc9acb237f86f02234e1be9d363e4fb1cceeef88f9360e5bcba47dcd293ec8f9fc29da0227ca7f8e6147bb18f34e6de38152e83019f64386d1563aa8f45a9678b2890121dda973e4f73ed154a57a5d8bee88898e15aaf5b9cceb1398f25398e9b8f9eb028d17cbb008e6177f29e5f281c8de6c6f2d3cb4c06434fa7564ba73bb8e68f779da1b62e9fbfd9b4b90cf5ae62af11dea6768d78b893c4f4ed06107bb79dfdabb3a237aee9c1b01baac87e2246c720a594e5b77c1c5)))))))
(br 153
(br 175
(br 132
(br 146
(pk 7 36 0x3674e1b9f5ab274bb1d7d57cebddf3d80cae6bd969a428378b4dd40322b1caeb2a62b936beb629d6afaddbbe1d3e4af9dc29d7ee46ce7d6a5757c870dc78b51d1796a5729fb4489b65666504aca7d6b76757881a172101b4c8aca04a7b927efb8a3b7cc8fdfb557d0d85e43a4b766bc9a1e3babec31e6b42f5a87436bf6536d4e2f986edc11836430ebf6ae60791)
(pk 9 39 0x3ab9a6d6cbdb319377d82e155f72b4cef0ba3c1c061d3c9cf0fcdf23d5f29dc86f496190cdf673adce9a2dab2cc07b203e2a9c588de0367609e4db5ce50e356422d0399acfb5f9de1b6a9e4dbb203c785a0ec56aaac0673db337dc6afc93acbef1933aaad8a6f995ccef36c8675b1ae8f01b673403da30c007a9be36ad4daad1f969c43e33e57d2e6087eeb9366fa49f6e733a683ceb61a3d4ec72be4e32e0a699d4e8f5fafac9cdf76966eb9dc418ee6f71a6afac9d5f3cbbeb73ed7f2f3adb37690c2ead1db4dc6676db1dcec16a87e1d78a3cae4fbbd6c0f0b404cec363e55f58d72d966b2018f62a9ceb2213e0fcb35e273d7d75daa22779e5d153b157259b761d7851e0773e580bde53e7301966f107d1ebf64e1b3bd0891d56a3c363de68909820e9f3b673078c53c80fa8871c0f6081344562d60cf807c1a78e6361fc5b1f344377fd127d83da03cfe73619576a10c3e73d7275e3dce3b873dcf2d8a5ca3de4ebb6c075c806fa64c03da079555c2bf5c07ea845703e84b62461909132e9f293e2d0f29e3ddbbbf3))
(br 186
(br 166
(pk 8 25 0x6d64e7303e779b5341eb529ee1d6a4e50dab5c55909b977f4933ae42efb8178861ad5f8189ac353bc83d5a02ebae5248dcf32afe3c53d8692b21b39e9b1cc7787a3091fbb01a7933ae42e3d39e03d103604747325afc0fb0c5f6ec3ab553adc5b3473018f2e6ac4b9253b39728c70bc965cf78cb97a61afcba550db76de30c39adcaeb8751e3d0ba49d6ab5e91f725acd23af8b5e64325abe92ab2287ca37dcce41d3ae42e2d8fafc0bad43090aa498acdf41afab524eb973cdfef5357acf2fb09)
(br 160
(pk 7 27 0x5b268b40b9c5c8732e6ff83fbf05dbcbf034bd939cdd255f5ae5adace7420bb396b0710dcbee9791e2d42657f83afceb5f4df4e798dc0743e11cc054e5947beeb583c0b58ae57fd7430a3e1790eb5d353791406428cc17af4b32b0cb53d)
(br 162
(pk 9 26 0x6bc9f04eb5f5c2ad541aac245f33a484d92d346eaa9239d90e826fdbb3f94f5a8d8aadb03fc4435311cbcb2734d1c57e1b070dc0f4e05eaeb542c17eed7e4b1bbc5d141c798ec103d96aede3aeb51ad565d0ea6a3c5faf8b4368f235cc53981afce6d8b52c36abb209a769883b33453028e4bcbd65570efcd3a832ddbb65789bca764731b2cb6c5f32c1fd9c10feb5921ceccd12c5c0257bf3ae32d6a185d1cafd58ddd939bcd7eb5c3aabff338dda30345f5f91c4673235df96587eb28f0b8bebf419c448dda6a75540582c75ae3bafde6ff235c36171f9120da73a2dda0dd7651c4ce1fe9ceb7db5f9bd2f29d2c1ed60f96ec1c5aae859c202ab4d49154dd5f6192f12dc38960d0b41be621cd12c5c0d793c796b5f5f92f53a3591d16513df60355d7d718be6dabe1fbcd6ebaac46aa6ab58875af22c2e629b6961b58629c9338f32365e1a9e68fb01aae27abea7986f65aefd36ef)
(pk 9 28 0x4b10b7f10a5af4b973c1c078f2a9c397738f92385ce51f7c34bd09360f25e3da621e71b57d779672c24ee6778be85baed36ed4eae799672c3f83afae8f995c5b65bfafa588e9bb42eb9d632dcf2a5e73df70f9e77e65dac9aff42d941fbfd0dd14bce7ae5ce931e19ffc0e6e5c8062d3afdfcaa0fafa0e2d73df0e6bc712bb9d7e374bcf403faf1db5affc55f33cd1faa7595cb9bed399391f732e15c368f73afd7d744a6c539d95ad4e8cb749353d6275a163cf1d4c367b7399d72bf3ce9cf3b59e76a47e5dde16e594d1c081e6fe6f5f093eec8712e4ba12983c0559adfbc9675c4aa1b47c8726c17af94fbeb4c85815fbbc5beb12e846e934e335afdeb016ec8e75412f2705f2f05fea771bd6b56a80ed705e29ebd69bd62f974939e675aa6936dd86daa0e2d21dfd86653d7fef316c7b9cfffba5d7d5ac21d517dbb4b81d95e74e7789))))
(br 204
(pk 8 30 0x3c56b6b3388d684ff3078be0e396e639e296b8586fbb2c9f3ebeae39834cb8f8b296b50790d355f535b16f4d6b9145f9e71e3cfb5bf2b606a3e674180d730babe040253ed0f355570351f338187a56182ff3d9753ae18ad1e031eabd94bc1e86d24c855d101d946afb4c8aed035662dbc9fe39f691ae4469665f321dbb30470eb64365370bb0c4d54cdb06afb875628611b53a03592cd561692d7eb12cd55a6b5daaf37191ff806ddebc618dbf22b3ec8a1f086047ae78492cd392eab9be360f8f11b7985f8e55f3cbb51aa5deb2980d8a455f9cf1201a045b8360875d11c57e2785c3fb2f99545b6d9bc9ac33cbb403f709018ac59032d9e52c25986db2cbcbed7273cce4d25cbc434d44f65012d88a9e9a85b761d638aa068f59095307)
(br 213
(pk 9 31 0x12d33edbf86d5f399a2b753cde3d0346e11dbc12069bc6de2bf5b10bc84f11826d6c737a6a7b41871b59d49341a355ba6a06bd79bd1cba1ac9d36a689bd32d6fc374ea1ad84fff01996052e79571a6ae9716f76af908ae064b6183996a385747015bdac6fb5d6dda2d3780a0d1f7eb92280c42dcccbca57f76c31df37f0bfc02854d1f003c158962361d2125abe12aa598c3d500986ab7dd1f5bff8f5c68f0f839a758627ad85cdf76b8e41ae3e8f07d2e4511b86278c39d23e9d4cbf5537adc2d39a3ed524c61bdbae970d6b107c8a36186a7a62aa744f03009583580d667dd09daf213c6559abec7159f6fb927069c38f946a7b3c80c1f4ba0d7e5312c51194cc31f646aa6e330c36eba3e795f85cdeb6fc8b77b424b87c42532dcea5bbc65619b626b0c447f814275c0ccb5d5a1950814bcba9ab97332879da7a6529dacff8f00bc9dbf700acc791211c5125bb33a6bae75e9d86b6019147b068effb94cba3c96d93a4b0d8a2de981f9a8b72f3294c88f67a3c88bd7a14b07)
(pk 9 27 0x112dc97ad81f1ad2d562b235881f422b9e803a5b0c0673c7cad58eb5bc56e57658f55455fb87a042cd5caa4547c84051c0f974aa9d2281fb70ba1f833296c730f915b607c5c43e21b696f229fc38b6c207c49d164ebe8efca27a5e234e01812d63c453d9f1183e4b0357d1ea70d6fc8744b7e5e436ef69ac403eb6fe15c0d91e4f60285e210a5e2876b0dde0fce98aba0ca043ec33c81f4b1d742038a25834c5f1070fb25ba2c34e94e7758994960e16abec30f8ef03afd4e9def81f42b75aef12eaca9806028e10ab86caabf12167270f91477845cc0c8e6711c9df4e39bacba01df8bfed79333580fe4efb13a36b981fa6b497dccea703fe13873c997586c53273bc35a9eb72388e85406768e99cbadd8387ca1f228746d49f08d9dac54e99d5f39d58c9ce7d58e1fc2452ac0cdf2e94ceb461231b64183845865d49217dd4e1d234b1089168c301ed4bc36fcbae2da4b8f11e9cb28fe318659535d0929c5c124bafdc94e8f2355bf212837929ec5f19f97)))))
(br 183
(br 115
(pk 9 33 0xfd1dd5c4582ca468275e1abd2d7e8fe5dad58e55573780c4102ed0b8e3577780508ac4fa7aed37cb6f2243bb0c0756d5d2c2d92c8e3b908169b530ef59c788425a6472a94d665c29137d467304092cb546ea15b0586951050e47acc244df88b68ed781d530931c5651e6fe65b9b510fb42e4b23eac4b2daaddab571a31133b04533bc773f80d1f67a97915657a03d41dd0c2eab115adef23cb5b960ac9dae39a1723d68b6acce61b5f3e108084bc4871fd6a3b875829b3ef0861cfcbc1d97752ec82ed27daf3c5aa950946e70fcae115987cef8de04f27617f02cde6755bdc9ba2393073e257012f0e3ef17ae75ab8fc57626baa94d65fdf623072cd6ca2fec37e7847020fbb56a5da3c47e3558858671bd8ac97bc972ed33b8e7f767380b2171a330c967f0058fbe527d954ebf17315633594c053eb4ce5dad7236ec7d87f8d2f1fd361cd678cfb2a723f83eea028f1d15dd5de4a864c3b3e0eaaa1c08ada3ddf21472196bca23ed13c561710d574b3bc4b1dbc9541f599b9e2259e85b3fd44bed338493ea79b)
(br 125
(pk 8 38 0x862d4b0b9e45642025b754f8b4115a9f75218f38710ca45b1f08b84d10723c972e2ba98be3dbb932cd0834729849de5766f2a3de17687ecb35e1727e76c1cad5bb1cb69d663c525aae5ee712f5a42ce1e484378f2a8f277b6c2459d8e54f80397a84b57979db2e23a9a33a9954cde7e89314f4f67931c09de1db097fe29deae2b1b684033f822d0240e3729a3d8ffc8c5f014fa68dbc14bf88a6461c40fd45f4d3bd3e57b5305fe6729a3c8cff574d5aafe0ac96b30f8ce872ecc3)
(br 140
(pk 8 23 0x1d1ea04875c954ea46b2373aaff5406b9dd84605df0584e58dd2941ba9d54d65aa0331ad4fb2bf197e8421ad5ff1e6f31f897e96354256d04b2121b215f904cf2e478b6caefa0bbcea3d558165b7180daa6f21d7a463fc1c09de4bf8905e41eeecdb41a745633f532d0477259d9631ef085d347f17cda9b675b541c5f2099c8c94b1c365347ccea7bf05f073b6aab708f2dda6bd561fae56e671dd7e24758f779aa9b01c3fe0a1f145384ab98eef0b8267d37c133a5d16fb4564352c871d9da2ba5bc40ce3ff698fb795f8ef42b3)
(br 120
(pk 8 29 0x23a3d065311c09def12b9bb43814a9e3702650e80c0d559f6c59f78ae48f536ec14accc15716bb68660a587921c0486dd82c433fbc4c1d50370d6a9e55c4381a300b76deb503e3bef4de032fde46ff12b8ef298ef1b66ced8bebf41bc4af8a0137ac80d358ad33daf5e201532d2bafc56833ef772e4b897465a83dd80936c13bc2961c7df87d1f00ab9748abd11d0e834e88e7a7b0251e996e061726cdb2fe691e655ab1d340b041cdeab03ec3159e43d4b07a8e439e5661ba9b367630c7697afc874ea0cf6d3091140714b33cac9941cb603789955c07c132bac97b04c3f0ae43151e9d727901d59de53fd)
(br 100
(pk 9 29 0x2fd7a43a5ca659c539e25d1d14ab0366cef2dd089f97173287dfe14d1cec10e56fe759f7eb549b1d8a7fe3bda2650f814a9a3bf137e25fda95cbf32feac704cb06df760ad51ebf21c1d656e23e6c5f136ef12fd67cc7fd2be28112bd771b2908be4b58f7e791e21d8e532daf32bb658ba2cbfe04574d8b6770f5fe4b8901a7736abdd843d4ff26c3ec30ffddb3675bf659bbe3a7592fff4762fe7e5c0689559fa065fbbc9f75c5305feae7fb04afe27fb2f8465815b12e034e4257467562c04ef2bb0de43cd392976c4b2c0fc68fa0cdf2539b01995de5398c9bfcf37c85caa23febc4428707c46297f88ef6c50d8ae7b3b21accf114c276aae4061b4b8bd07298117a07c2f12da6715d180f8278a10eb94250bc8f357bb11ec8c68718e7cef6f3c53e71acc77df87e1b23986c54b)
(br 70
(pk 7 25 0x75c62dde09c58f7dd64475b27d09bb07559f76194dfe431d888b6cd26cbcf875656e5523ddecd9363723cbef0bee4d3191268fc8f7ff388f727f838cb6e22f9dee8c7b85826199c09bb6f005847be6ec1f43a72db1e01fd0dceca7e7259b6ab29c7e035c9362f9fb35f9ec171e5)
(br 185
(pk 5 21 0xca067cc6c70e8cfe5b5d56464ba73db9d3423cb7a2fc790e67609f65530cef)
(br 95
(pk 9 27 0x37f95aa2fbc77f048036394ef412f7876027ca5407bb1058c023a3d111dbf4db7396c9662a386a686b2e9de3be38c7c50e4118186ae406d578ad4a73bbfc823b6e2d121aff0bf6886dbb58b71caf12081cdaae58e05be16a820406cd9dedc58a05b8d1f0e97c8ee8717edde38ef6892dec411dcc51358adeb788c53e59b5cb54569bbb86859030d7b31457b88beae3bc76fd5fb15660febf4a90ef175de10ef9c8253b1ae4ff6520cd31dde20dab14089ac1206598ac970632d3565cef0ae48cbe4437760e043a0e44bdeb0dd39753abdc5024ae82c517dc6b55e81c85de2e44877363bcee0ebd92e5c5ef7f98abf25f779482030dd4e8de12d42f6417e70fc0888055c46853e3bb3659b9e650b35746fd0b8b3118911b295ddecb3ae6c04c5b932aee9ca766d8c5f106d47de7d56c739e032b94e87767521070041d3e0334424e794edde6cddf18855ffde4470bba76ed8b39c480e1f3be7664ffa033181119056cca415f92ec5de8edfa63790756d23e073c92cbb708c7e22fa05e52218f4d6ef0da3e94b763b2ec962f80f14ddbd967d1)
(pk 6 15 0x7f5825dbeeb9107ab2c0ef0b29d53eb54666d2ca76092d86115864fe6cc591bbc2565f7019729c82ea465f9e80acbbe5b316ab4b29cce439c3ce4b8fdf7e3)))))))))
(br 152
(pk 7 29 0xaf86c56bf23ffcf2cb7529c3f114b1b4afc92fec86b418b7fd243f31afa2f8528fbbe75a1a5dbc2ca835fa74824b38e298bda1e84bea2b1b596f2ed0d6834959058ce92eaed971e7ee753aa386b1103ff51786d8b41a5de11587e17113a898f3cdff6412edef83d227615f382ff705d9cc5925cd7c09da02a60ecce1715810f69dd58a4b594324abec3)
(br 173
(pk 9 28 0xa334d663c16454a8ac86a18a4dda3ac5f30f5edc60efe83e6a9731fd6fcea1e553ab985b1790caaea96b74e8fd71df92cb6795ba17063b5e4042e0fbf4a7ea1b11819ee5c32a5cb9272fe3de6d539bf5c61acf77a14e922fed230f57e9afbacbc90c3580bf51eb31c68d8e730ad7a2f85d4f7ead4bb1718f12215014ea0d6eab0b99c247a5f98b231183564cfd486b635564252a179761ad06922fafda78afb3d94c56237912c37bfbd0771de308e7404062b0959a6dac1e41d7b926bd47976115d5f6cd65b9714b20c9e03698f2569d4b94c24aa1adfab501af80d6b75f2aa5c1cb051f2bfdaeafbb0c95129799759228121ef6d308bee9b47c53d8445356c7b0907915f7b73f47de5c09665611acd4f3a090f8efbc9e87dbc8894ef6e769af52c1e8b302568635e71878d83692d7d0a5ec57d402aa2580a98838f019cf3eca64b1dcf63d0bde6ea67609553b7e57c4535e6c15fb0c436380cfb03c77ea09974eb05fa5526c978a3cc09c2ab329e584675af83b6a8f5b0ba5cd54b0ee4b791e7ef6b41)
(br 180
(br 162
(pk 9 35 0xff29df3d2f73aac05f77d753f98e22db717fab660bb468f6562d4f0e9ed57d56e2fdade22dffd660d9943f8c798d82c751c56eab79bc518be1709f4e7cf0d8b3e3075363be6dc798c9b5bbb617c89ffce79a9f6607bc8168219717a9677d2d45f2d5e94da6f15f43a1b639bd547b6a342c2f02cbb7187fff78b983bda2088f41e7fd03f71a302c734ae531b661d2d56b9c5f7685c447359bd25fa8faf8ff599cc5f79bc5fadd9b9ff5f6ede2370de54cb412cc3a176718f176979661e07f7c87b3097ded313b6b6da1c56a1d6bc8f5ad8e42ed6b17df4f6dfe8ccb4591eb45dbbe5f01eab2ecec0b17fae5ad6e65732cc5f3b80b112df305edb196f5c72b0b2731f6838d9c13fdce2e0e92fddabe2d38905a7d46ed8a715e8df2a414eda0bacda6b08f45f79816ed2d6bd31bc5fffbe9c5a904bef35e058be97d585cdb3fe3de6c13be8f460bd85938ee20d38e78e57dbc8f20bcef4a7b5f195f5598e5c638bedb66c75f4eb0d905e68f2eddf35e3b9b6cb11fd47)
(br 172
(pk 5 16 0x13dfb1e05adcb49b1b9bcfb079ed8f55f39bb41f)
(br 170
(pk 8 26 0xdebd37ca65cb31bee1fc7ba9699ffcddaa9e36e23c5d72677b6156d61fbbe2cd6b1518be75afa65fe8ff8f5d94e2d1d496290f998ac123731d6f5e21f1695447caf305e3c927a6ed19d43e1edf4598d82f6b0f29cca6ec52ec3a557992fbb0bae527b4471ebb41f0168d1f5f29dbb3db0eac81771e5ff90918f4461f7dd82675b996be82210b82ffe0e87cb236be87b6b166b7a73164884abfa65f33f56b417dcde9b)
(pk 9 29 0x464788c3bacc8e844f798f256234e7f8b94e82552e4175bd4599d856b32e0e346e3942dd8ede4444f7dc8e5502d2e73f52d0f1fe7a279552e9cbab9b2c9b4798d25567913ceb2ec45aa59d3876c1fbb3ac792bf9e6ecfe1d3d642b36cffcff7339c45f7479d85b4fc720ba3fccdda303d4e820b88ee7dfc53ccca2d5ca9db37947bc4f662d668444cae629d6a3fe894bf4aac7c54baddbb789667ea3bee6f1594f1e3711dcefa25cfb0599c728bcaab71bd3ae4762b3d96d02dc6ff7ded60956ed2edfd0d426ecf947967945a46b56eda62bebbc5aaf29c9548e0b88a0d7c178adeb789ec273987c3f4b42ecaeb8be778a65972520b57fb43b65391ce3fe5fcff4d8e76a922fbcc475b4f34626d4eb31e62e82ef8763b9e83e3cfe8163cdd792755252b5799cfb47faccacf5cb8b315f1abf7a1b))))
(br 194
(br 144
(pk 6 21 0x83348de6235ac5ac21783bf3bf168d9b31d3cc1ffe04cbed0f1035f4ea6c29e99b974966a9ecf459b980c77)
(br 75
(pk 8 25 0x3ff764118af2ff5ecd1e98be279bfc1cb8cbb15b05cd24de2d16fe9ed391d8f57af11fd82235f233144115bcbfc2fdf329e91a111a0afac12d11969eaeda84db6e6b70aafa86d30d6835ad8a2786c2eb33f51cfd9d2e88fda12773b0456f13ce932d427b4b20c2f1cde5da555b96605b4de2e3177faddabe2b0d9ed2e06398768cf3414e4f6dd9f6477fadcde3d53106fb5acc6d520919bc8316bd9d8b4c14b23378efc57a11b9b9f15e60fcb5ce2292ab57cb596b5a9623eb95f83598b38f1550d25ff85a417ad1ebdd50cd759ee2ca222dffe0c6e92fdef32d79c6cc526a0b9c08bd472beb4de2787fbb11cdee7fd255e4af97a26b79a34d1e6545f25896f3e70d91f4aabee70bd8ed325b9827b72f5bfa96e05bf5bbed5b)
(pk 9 26 0x12e46a67cf5a86f15d73a9cc45ce5bf6b04098a1d171cd1c7325b765521b66efb8d0d5ba0cf69d29ff80335e6ef9547160afa46b76cd3a823ed74b316a8c7b68676c2e651b2edb32aa0cf62f91cb52385fc5b588c9b656cc3f02c2e01f317cbb3b6833daacf3bb24afd6600c79753aefadcb37c387ee36cd067b2a91c37fe0fcb58beb52c655abcc7fdaa6f141f84705667fc2c362cd74b59afd730764b64e6377d94463dce7b7f949eab056e83413f40b6efb56c1702e854c53b4b3c98abab739e740b719ed2e060435b21a048a9d69ba80cf22df187e5da3bf10ffc5b7310ad7cd537badfdfa1aad6113db30fc35ad8be5dabe0341af4f6599e77639fffbe011711ef12d027977d5f5ad065d4ea13cd83fa0153005d7d6b79b9c3b26ca4ce28c2e76b6dfeb61d7afadfe983d5f75c80c851c0e2c179bfdf68f2a89e478e86d6d726d8b3ca2b69bb45b76a1a435cb4d3a5371a0efcbfea0a6f4ba03214b37)))
(br 125
(pk 6 26 0x57c939c73c622b62b4e486dea3cdd1f4a80abd65ae299704ce9a26e2f986cafc2c5ad7d2af22d599341f298dffc5981f02841ebc96de6474e5eb5eba9d714c5534b9dcc3)
(br 222
(pk 8 24 0x2fcf5d4b60123dda0c56f325beeab0f508b5ec5983c0fddbc8b6a607aa81b027949ed12cb5a32ccdd8b5667f16d4c021f111671f5f2d55f2a88bfc36e3fde71ea8b48fa733bfc5fc7a316d10aced6225adb88f7676fdde65fa995fd51d31496b5adde21d1577626ffc5b41376f62af98b6b33ce58791186dd48e9267a537dc359b9058ad53b855af9e51f7ac82bf61847ed2d97)
(br 68
(pk 7 29 0x1db2d5b09ce2f2b08da9d5b16dbddf0bb8c362da59663cd7c56d30c5a548e8d4362f0a4aa5d1395f17422d8d6618b7063787c0632b79864b5314caa0f86d7eeac58f572032130d0c533cbc57abf0d6cb53bcd7d2dfe81d09cc357c5e631590c76033cf69b9058a97)
(pk 9 30 0x3b5bb42c277ada6f14eda7504e474797ede1b2bf7ad560bc56c39d1e2737be6150fd6c744776eec555fa9a4bee6e0dc8eed37ad86c3cab23a4ae43f1599d66ff6290437af7bc7769c88c4347afaf5c62f94e435988e46598eeacdb0f68fda1e8fc179193c53f5e4a97a8fa860d27aa6f6547df88e49ba68f26f672f7a086d6cfcf2cffed67eba9540c1ea157dcc5f52cd09957a8e8f11d7df930937e781666b15755da0e8d9bb85856845f26dc623a9cb61b5983ef119cde8f418139ea1bf3710abffa19d1fbb0df29d69cb8d7a2f9364728fb55eb0d966c50f03ef37ddb294fdbe62cc59c7adde6c56ec1f2dff37141021fd072e0ec049b7d7df66eded7e9cbeebd3747c06973cbd6416187c85ad6d1d3978a0c6d63bee92557ef3d92cce6f377ac4d60f145bf37f9e4376186e3712ccddfa674183e8f813d9e52e61b16f411e5987ee35aadbf4aa277fa7253371d004c37ef5a5ac3d1e9f4969d422da09ef))))))))))
(br 152
(pk 9 37 0xf51a734eabe8e8329d2c4b29c8e6d9ebfc319ea0bee54eeaee03150f28ad3abedd8f0098a03152785f444f4295bb1df74757c1eae13c46a028a8eefb9a2070560ae5ba2f473acef258b88af385785a3915255541b2c3d2b8100ad12c5ca941b751eff01731efc21ebc8977701a4fe3168078ca78af687a0925bfcef57ca0aaf9cd30beee72e92d15472a896db3383ae8a8aa389a722a35895be4560c3d020f51c058efb6733d80de10b957b476bdce9647af225b729c949e2bddcec3dbb4b4db195fe5aae0f46b04051557d4f58bf255127a4139a0cf21729dde2782c76a5e8e0253ab9b6f08f1472bbd8e602f26860947d8e435b85dda00aba351ce6f13054ec7a912baefcddc01577924c1df8824b4354e8aaa5ba792b30d660fbab815912fde554a506011b562c7a72ea756ef154bcc292192d77628d976533dd3e9775)
(br 161
(br 144
(br 175
(br 162
(pk 8 26 0xd791cd2a9749b96370380ffe55a55ef75c8a8dabf9f22a3b82a1b46e070dd068c5e17dbc79f57e483ab75c97f470a566ab4c9c6e37c579c659a46ddaf7828dc0e2dff73afdd18d106940b0d6a7afd0557bdd15f5d77e812340ef72682f4fbc6c1053a8557d82f2af78e15abf326b8fbe389362bda4bcbbad7385bd7eda6a7baac1abbefd3b82ceac1f937d42bb465b502ddf17d1b345d7da7cf34ff195686654fa160d42e7b8be650a9a2275ad7042acdfd0be60e59d8ea83cac121bbe559dbae945a6f54a3415da75a6838df1510bcb11ff73329cc6f5f)
(br 186
(br 134
(pk 6 18 0x398eef0afb561707a7ce7afafd1577cba14e5f6c1e9f37d7e03015a455ce7bff89554e7fd00db6018fcde07)
(br 101
(pk 6 11 0x2724fe55ae3b67f763572ad43ed7de6b9d7d7798273e885b34e68d7e48a14078527f77bf8736db2c4337936b41d15)
(pk 9 27 0x196bf55b9c5f46829fe32f07a21df28dd1ab576816be7478d9ae0da06ae0570e335e2adfc7fa69b50c211aa45f0526d5f3680d7bd115a75f9013dddb3e53cc1733b02ea8b4ef4a658a6b9a14cb033760315d5af57e26a17e91afd2ea79c357778dcb26059ccf92d7d0ab735a239aff32e348b5f89f018dd52b72835aeb7601d7cf66d07f8ab2afc5f7186c03734d4e17ebedafaaf9372f9c0357c845bce4339eacbf4d9d64d73f849f3e4d2d7d3b8cb3e458be020d6b5e175d7d1b936ac8bda23d3005e132e5cd6ec6e8ab9cf099671463b51f5c8a8fc9fafbdc17e7dbe0ccb268522a7132e34ae4abe9b60f13602c0fb5feafbb786bd335a349383c87745febebd68a8be4d0b3e73e992c9f22aef4665919ed7bbb269ee3f26927235d64d055ce9a86dfa385154c3e4e0c94f68d40d0d69d4d4732515d55bb19adde3be3e55fea5e467b1f225a98179cb5f54da60a6fe41f2533680e2ab4ca29f683c2ebeabe8a96bae5aa332ff52e234f645bc2eba2b07fed322ba2049f6edf96f26aed228ef4543901bfdd11ddcff7dc4549fa851a6f8ec067452dbb0dad3ac8aff16e5829e19afb85cf707)))
(pk 9 27 0x39e2a3db2d52c85157378407ff230d64a1b48d155d00cc98df5326ae37b0ba865e2296bcff7177f21137cdefbdf8157f3e32d95cccb06d55060345668959a1e31ae440b3f28324e0508940a07d78f64a32814236afaa7768384bff03e582bbe5bb699d6ca7b62b2157cdae74d769dc8582a35c31dc0b0354eeba5eedab007f090ee70a46cbf700e15c6dfc3f538da8aa3eafbdd7e1cd3b068d49adf158f5a35d1c35a9a468d456ca7bb76edcb1be04223852c0e957699643ad4840ffedd9ee0603dfcf8b406073828a81a453afe10fd4ee720db39aef97e06dce6ba2df00dec03dd8ee36c8fb4f74bcfc91fe1afc0673dd175c8a048a82fdddf2e25d56b42d024442d348e553b9d5f4bff40281bfc359b6926f0afd2d3a37829826f5a1fafd4ee70399a25836f86f91452be0aa7eb806ba0bd3e8c019100dcc6ed985e57cb6352ea12ee037e97456ca0a1fb9d34ee2d4fb66be8be3746aee451feac3b7b4bda660a7d7e77aac3f17c6e077b88fb42a977f0cd384caef251b82dcb068414015e1ee216c19141a90a339e2d05e8982dfdbd5f01a7c080594ed0bf7a9)))
(br 179
(pk 9 27 0x977616b79ce9f224641a7edc534ffe9ee0bcdafaf40b79995077e17d044ab329e116beef9bc689f57dfab5af3165b7b02ed2cd2a8f7393dc84de2dddd7c0b0def0ad4e88b07f5e6ff0f0afa6b7cfbf5fee72096613fd464c2f5f26adbfd29ddf73a82f5bcb3047f71a3ef59042f69af40b3dafe5c425a1f8ee75c458cf73bfce9a14ef11afcf0ad17c7bdabed80c5aab921bc16b65f97e7ff323f4ee36085bbf4a016b6b357c1ee839fea01a1aa737de17aa52e42a5dc9c83e1a5e53d6ddf1b48a4ba9956de3556ddf7b0ef03fb92e77344516cd128517d5f538166ae360b1f68aa9f5b2eadd2af48712f5077ca4f93eb6be7bcbc119feb862dd53ad301b862bc9ebf7d0b8771f8afadd2a583be5bf2a6ac07e5ff26bd89bd7b41118f2a5cb1d52b6c259bce31acc12907d72976b72a9b6bd9a43bbc779535f9723e17f992e4d25b9fa9d65e8687775cb085965d5f4d072c13ec433a5992982aa3eea488717b937b4762502d6cb68573)
(br 187
(br 170
(pk 9 27 0x5be5735f98d353d9bd7d119be344dc54d781edf11ad9fffacb12fa909e85475d0adff421542c646a97c548c636f96c06b4972185d7e453db770d01fe5455df429723039decb2ec8abe96e9c0e5e1ed25dfa7bea16d30cbc9f41918c613190bfcbb78497f180d64fa81db83eb951f3cf06bb735e756f9edab63db6f93791429cb1f94184e6bfa87e2f976af90bc2efa7279afc70d0172916cc57d96f6f0aee429f23431962d9fca43fd27df92290964fa89e43961a65d726efbed9ed8b0fc7cf97abed990ce34638e35aa639c93e7783d0485a356edb357c8a0321fd32d94c60f4c2d988ff99325e6ef2d309e142dda860737909d569d4295fef91bfe21a3553a92f0c98fd0477ad117f9562a07f15a79a03d690b8c8d46b26631bcbe73c45be80c2dcbed42d97ecc970a16afc7e377e8be632dc5416e4e8aa31bad4066303ff88d762dd380be11c48b77df6d3e375f915d74357ded9246b8cef2ed9617768becac11b994ef2dd04d997cd79c6cb395481cea16688db7ff22bd1355da49db360fdb116fa46bd61b23f7)
(br 125
(pk 8 31 0x388525e13d6c9a4486cb5ef75df91591ad5e54547798d2f088387e82ac14eaa52c9d455bc4d6fbaf8405a959937fc116f4daf896ab15a0c6fe59dc3275fb2dd703f510beb05568df8d0ef5b6a8a9d4ea6d2983c96140a65ad4bdb32189e8d5159a755b41b66f0bae326be90e1b2aad70357a82a5b39e7dadcdf7852df434a62b219125e5b6f9f0e1eab086b09c7683159ed6e978eee722a745dad87f3503854cda278557dfe9aac9a74bafdea96aa0cb646b7e98a636bc2eb8ee4515adcba9f493549ec979aafeee006b72bfc149625e72dc5eda9a9368f84e3b4e96c8a15d4914bcf61fb9da78b1530620dc2b1aa49adc9e9f757390e64e9aa7dce3590632c19551507a1a9d2243bdb71609f6a60c8b9d355998b5499312dbc8a3bc0e42bda1)
(pk 9 31 0x4ba2add9bbc5817fac54a673fdd770184e0765bd8a69dbf3ee4683452ffed8848ac5828ee835fcd1354d745ac59080c82ddcf88adf9056cc66fa7213bed9165df914f9c56835ba498832293d3f35328190c6f3b1af07cd1352d438b11aa35d1340ab54dce6f8be4d8dfa8b55362d348af6218865e4b3b88553fd739c7b9ab75f0f6d3f352f378f97af3ec56fc9e786d3a453efe14347700e0d6110d756acb914964fbed4e63418ee0375d6e4f3aa0e49a6a299156c83abed1bc4537c06cb41a6b2ec596f4c6f88a84765d20fab2d6e29adaacbbfd3b4e34551f3adb8ad77229d65c065dcd3aa5fce2d807dadf22a6d00cee4d4255807da1b0fcdb23fb8b6ea4547d2eeb92c36cb6ecbb6523431bb465b5bb07ed88bf5de38f162ddd8beefafa175936993e44d546b776aacdf5dd9677afcb6fb8ecf752ff)))
(pk 8 32 0xd53b60326cb32280362c271dcf73af2e5d4bc9f6fe52ff9c9fea1d61175f2e139ded326daa14bf7b0fb779758b69baad87fcfdf909ee7b0192dce2dacfa2e605ae77e76d340b0725d8df280d83f9e5f9fc01cfeec821beb717c8d2afd9f7ac6f9596613915da5b699eebe17ae73e075fb187357e6bfc8d1f03b4caa0a832cc6e7b6ee3432df9155f05edb20975d701816df73a9d5642477725fee08e0baa6bc29b1f20e4eda5c6e176ed6e3fa54bb76a351f559b6f5a9c8e7d964116839edbc5a764d3dc5b1a5feec3f698158c1176cfb985ddee0807bf4dafa5ef4fd7cdd886fcdcbf459bb657b1cd5f5f9ed3e273b45b7e4feece7ba39632d5f5380e7dbc9a737792e4dafafd048dfb81))))
(br 162
(br 175
(br 105
(pk 7 18 0xa8e1fa9e737fafdce85a346d94d28de779fd4e07ad495e702c8ebf9225628b5af2cc477dbbea79a0bdc6170fd3556b5cb33bebe11cbbdee24853dd5fdfc9a6f3ade61f935de2f8dcf7c1)
(br 132
(pk 8 28 0x11ae8ad0be2d0fca57eaceb7992a4acf92f4d65cb9232c9569c3bbffebe9353ef317d5f736092f4fb38ce774997835dd71fdb3399db60afaa90b9c39d6c9c774d16ffb760e20c0f350c755594d2a075a713aaac7e29b2cced355a348b9c8d1df9a7553387ca493bb05bb79abe9fed328474aff79b8dd142c9b961722c9a0689f3e6bd68b63486261eb564965df4e1ddf33b4db660b9ce6f707cf55fb9cf3cdf4aaf5616e94c2eef)
(pk 9 29 0x1394a0d42f859a55e6a7cd4a022d927bb761ee9a9ca5555820f2992851b85373073b1de55fc83b5bfbc4d491b8ee0a76c9c2e38b6c551deaf5f5483b36d3afa3995fb46d8ec77abdf9bb3dd7abf39a394fce25e3b01b25699cf39a239275397c9a07ed26cf93f7e32d3c1e86170c863f9b6bf0d69d7797f7d3775f08dee47c8f993e09f2f58d78fcf66d33afc7b8b88d0ade1b41c2fa520d3a7e41b522355e988c4da198c2a7e50e5e1fc5c5a3f9dcd2696a6d537316a68e686cb5eafdfe8de7ea5a88e5f79ba24bf766efbee715d6a736991f3e7a8f796675e737d4eddaf52baa1f38205982fb3b7be142d4da1994758f9b69a147f4ac69c2a6af55ed7c6ab788e6d11d7f5ae2ac93dd498166e2d39dcdbb15e355fe307f0a11ebe6e6da9c73ed02d35c3857832aa9d7a759abba54a675eb9d46c599ce932ae741e24e02a555eaa43692e34d535b06d4bbb6c53f3e2bbc4da782e2bd59bc532f8549078352bff9376f71b9b6a73b1833aea49ccaf38f97b24efc75ca0a7b8f7a7111cd9d24cb6a36d2c1e9a0e2f)))
(br 158
(pk 7 24 0x8377a75e6b73ec36072ccbddd6ec037e0f2e8ec2757f05bfb4d4f2cdbb65bd6739ba9ced745bafcb7f2e9db5bb4c377eb5c040a0e2bc68ed1f1df7a60c54aaf60ec2b786583328395ea4de6320c29cf151d93b7a0f09f147b53)
(br 179
(pk 9 29 0x1aa5b9baed77cd5840d2989a974fb5faefaf7b16ebbed8892de7939967714efae186da7b9c9a14dd82ced8d4e9a64a8d70d144a2cd6fda8e38e6bacfbfcddb146d5e964c6d0554bf47faf89ad8207acd8c9a0a763bcab6517d1a4db8cab43166fb79bfc44966d1669b5f299764e43deef17c8a0a94eb3e4f966c6efb98865a8d3abaffebbe05a3476496353c8eff371de0a1b5cc97814f265b6add4bd5d82ee9adcfbe4eacb8d1b40a77dde5bda70d4cdb53cd014e20bbab9bdabf79a9dff249205def0955f593499a31846d4a497f6a9fd795f01724dce70ba49a5e9c966cb60a9cdb2d1d8890593a9ebf7f86d734b2a4bd3b56cd73b2736dfef339a3bd8c6b8e61e95257e3b95f1cd949e5d1751ff4c1058768233a48bb4694bcd36345a730a05ac14b2f76904bae7fdf5e1270ab6aa48fb74f7d475d2bf582af95f339048dc35fa748b8d71b829e754baa185a4fce646e70a528dd24c6a920f188aaf9291c0b4189acc53ecaa4ae6398520925d6fc5a2e41f6b762aa9cf8836e23faa0fbd57762f6f)
(br 187
(br 185
(pk 7 16 0xc621c7c4d8ad391dce2362a06a7de301bda1e7fe5563899c0dfd2d92fb60a632581b564b03bcc82eb91d391cecfd5529f4cbb23e055f398c60a51c452d9d4d4e327afdda2acd09e75e06fe97e9b5a6da682904bb4548c9676039762f95ffd1fc9bc6e63f6c98873b3e5e9d13b20c1a7b115cd1f6f84f58577dd53)
(pk 9 31 0xbd024f6ea7d5ba554f7af0f947ea76e9807f784f94bbe39d85772288e761de9484ef7aa9f9abe86b169da04eb5f2eb4c8a46af5eafac3ba7ea99c73e4f94c1eea8657ceddd1d6bf351a3be7cfd530398a4d98ddf2194d3ee72914cfddd3b3aa5e378ac18ef9d66f6828ed7d73d39355f539cd3ebbb4d8abf2d012befd5320cedaa4f80937150d427faa9e52711da23a9bd803aa09ff7a9dcec5bfcb26e60142af5e26d4c028e13e529d5f53545477d4717e86b82a218a7fa29a38a73e7b32f6b54ef98a81c15be62c3f3b535fb56db075ed97ad3db75e667233bdceff3f25b8987a977da0a672fe2fed781b06e714fbe473453b09dba6057691dff4ebf29eee418a6f6751ac1aaeeb0a6a450d96f2af59344e7509df9069db0d62ca732726d153191a9fac7c0f5522bc65380dfca0c97b1fef2357625fd50677d182a2b5f1d40d5a8a9c4088a57ded7e46763bcf6c8eca0f2ed5f2d4d34d2c833b65b75dafd4fb7c8ab4d1a5aff1dbaa6b6e48757311cd06a14bbe26f699cdd97feb9c46737788f4e75431deeb3e3b07ea70677))
(pk 7 18 0x7c5029bfae2919be7b6efb46ebba2a455de3160c6e59aef1a75af94f0395f6f3f705152be6e779d504d13aeed8b2c9e9835024d55dfb3bd6dd09cdf013bc7bd6ea7aee689eda67d9663ddfb998aea7376afc826ecfe31569ccf9468c16f8a97668abeb59f)))))
(pk 9 29 0x17775bd6b04739a4dd34e99d564509b5a46bcf983152151bb9f698346e01bbc3bcb9e49a5a3765b1a634a65e0df775f4a8679fbf2bee657d34ee57f9cb557dde39ebe471b95f414fc4f93f9a3987fc54a7795fb92fe4bcdfb5d702cfb6afb8cbe16cfb6c4fe5dfcd13c944b9f0b274a4edb2d2e5fcdb5f8852894dd6a69d673c1c2d0bd2a94b4dcf963b9e4e6422d0739e5fc6ffe3c33e411055fab73a54b5376fe215d8a87082e0f2f76afc77013ac64cce9a477f904efc1115979575f6096ace1fb4c3bf3b2ce3d44a67c73af85e6ecdd6e57d04b33abbd5c1e4de9490cc72f1fd829507205e57fbaeed2fcdccb34eb2cc5b96316ddcfd598b7d327410b5dd23f69dc4fe0a5d6e632cd72e78a956ed77d3847bf6525ecace27efd9476831df5734b520baf072372be058be7323b2bb50dc10baa2aa598c1cbeb0b9ea869be433c90966c591dd70146e56cc1dfe76944771b809e5fee89069c733c87ea71c72c77a3fcef7)))
(br 183
(br 132
(pk 8 31 0x15cf48f7b9db384c647e557c779355d6cafaaa3467732d2c807ebe521514f948a9db35b9db3398b592bad2512c70a4f4ba9d21c3b82a08c989634ef4541badaf89e3bdee842b9cd6d4e8d5cafcba367f9cf2c73bbd8eafb7c7bee84273f2a8b15da2c850aba70630858f469cc1a8918e2af1288ed5a43456be71a2a43b2bf1295d156394f939451f953d094893d59ff4d1db4e9abf57cee04eee58146c3732897b8ab0bad1b63faf58e7a97957da57e2a056fafccaa22ca8cd269dcf75b164f5e20e1eee609d648731887f12ba75f962c4a0c2e9a45a147)
(br 144
(pk 8 32 0x62dbafc8dac7228e6875dcff0709cef659be830493cf6399581223c480f16b77e46d13d686b46a6bef95e121dba840df2a52c7437e1b0e28f21d1aa76f8a23fdbf9477891cd6d0f55ced8e35a1f8dc3b822f873070afb8179d4e9607ee77d10b16b286258b285cc3595e0c3d23c77a8bc51a4a24860a8cbb9774b31d458b7ddec5e329195c9ae62f7b8718714b5f5e1179be139ecf42e434d055debe00d8bca01908ee5d7e7a358b4b0d9ee46cb0452eeefb95dba25bd8a400dde2f02d353e91436ab6e9efda2dc01d456b1c8737705b326b8bea73db4b0513c56450d95c8eeeaf9fe0b5e839ff86caf963ce7b4dda83093b34dba3d229ccf623574fab60bc2fd7d7741)
(br 204
(pk 8 40 0x13d6652fba9d6b62d5f09c872c95ab87b1eb7273069578894e964dec41d3256e81c1abf24515cdc524c7ab5c8769b16733db86951597562dd123dfe413829bfc785417dd65a62b4a8fb735ad5cfff1237694f628a9a24aac95ce782af9ecc553ae9e3ba26524a1e838f68556e3ae7ab74543d7357da6dd639157b0f58e0e59cb78beda756b8f81a78b7cb7019df38c1a383da763aa839a58f40b2aa3d2afcb74481db63db9e3d92eee0f7c6fc2ca3a9ac0d62cdf4157dc1a9b695159044aee5de9c96835ade415ffa89ee1b)
(br 162
(pk 9 29 0xe60946b5bb55f2e88f144a511ea548a5d6edf8bfbbbfd5447ff9ee17bb55f629547a2904853157e79288f22957dde71ad6633b618c3a14a720d4df41b748ad677919ee9b5f1e8f7bf0f5e4afaaa08fb47c248227abeab7898dff151455f0ebb9f18ee2f9e48697887821b07504b58a4db39e9c86ff86d3d0742ab96bfc95477df806d38762a2894f6bbba5851bb93a41b5b1c8a073dc147a77883367d0798f411b5da9d5ad821dcaf89ad1e821705edb234bfd64b41adc476b57698923ec534479b7fe46414d58d908c73cbb2b137d0cb2ba2ea0f1c5589744c61d1147a69cd1a0bd1bfdda5dc52cdf88317a88a23d719b686c7775cdb0b8e397554c11374ee747d1ec704bdcc71501a5d4eb4c7a6f8a4430e6ed63b7cf67a837194530a515d1ea704f39abee1a2a0b1794414aa92a367b9058a4a145af14710747)
(br 174
(pk 8 31 0x37071450195c8ff1128a4151c46e791f773bc23dc6242903e52d422306e47a10effae5dbdf2d11d0ced0a77dde076d8db1b77be2a6508e0e77a18e3d73b554eff3843778250b748eb23760df9da65215975c2447ef9b88af685015351cee21071181f8c137e778ed46f238e3ea32f196be0a791ee691baee72aafd046d8ae7911aaee311db6510340624aa2f6387778a50dc5271a2bdf0af2f2f8afda38d655dde4542827bb81d2c2b96a3894ab8f655eab82b8c1aa5206a2adfd824a5d22a5636edcc5a5e02e3cba75b04ee6712845d23c73be13b9edd37c6d8566fca4aac14a9941a2257778ca4add2eb1c35ed10870ef4bab7128e6f9d75f4c6b9455fe73c1aad3bd8e2b450357b17445f0ed9b76ee3da180d5dd44436507a7)
(pk 8 22 0x15d2cdb3ae03a3b9df72325adc36856b62994ef0db77a58b71477e099c8deb7915f1456c10d88f6b034df3dd38ef551788d479e848d7a7792aa0d1c8c0d7dc177788cfa652ca16feb725bf12c652d4691a391ac537d7e47d725896e6d3035f765bcad7fe3bc23a162ad74eb957fbe1eba742f70f7a70e2734192d6b1ee3b74fc794d38f57c95652aa211de43be3c57aff19c7df3778a62dac0b3160cf7411c6ef0d63bd2cae5d255bb17b447111dee77fadd6509eeab47bee46ebbbe0aed0b92abf1522ae3dd))))))
(br 175
(br 144
(pk 8 26 0x225fb8d18df7d96e8244212466fa3e2f2e9d64558eaa3bd7e86a7996dc9dafa59ba5fa373c2e8bd5ced399ba8486235d5b80d4f5fa695d5f1b15f4d218751b7565ee398b45d8f5b8bcdf24eaaaca2a4d7ff0369ee7d4a80cdb4e82b4c8a95a9e962adf90c8a070939e7a175cf65354fa96dd47b854566fddce6c7419e783539ea79ec5712d32280d7e76639771b0bc7705e94f76ed1517c140e77a7d5b0e7fe3dfd)
(br 162
(pk 9 24 0xef53cfb60bd65f6791e91c967fd255c12eb1b7f92eeaa59234aa74ce3d2e8dda77e2ebdc46049c81d02c6d17ab8357e4a7aaa683b833d61dbdb7566d6db11bbc53d4eb4e65d017f9579c2ca1dacef03a9d5f7682bdc493bbf1b04aca68351b54f63b54bf778280bd5c49fe9565349e7b809563e05ebf06a794d27bf24305a94f6ae1b6f6ef01a1a9752ab11b40e9afb09e779fe2415363e7b80cfa2ee96b29aab60adc255f013dc1f151effa06f8cbfff454158e4a0757e3c8f9e4b77b92a57418dc7b41b7f4e9a292af9740d4d1b03d9ad8e0ab4f2ab77af5ae9a1b7dbd8dceb1c7aa7bd7b4c359273cadc7cbf21ef952aa5154f71ea3ed3430ee925a9a8f3c8da5d63df8bc12afc54cb06cae279edfe940853c6d358ee882c0d7af5aed54fa0275929ee14c757ec8ae2583034449b5ba5e5920e688bbedb1b8ffb28beb14bc4afc4a0b245b5f70c0b15157daf71660cf75bb76afaa825fe77fd47)
(pk 9 24 0x23e305ed348548c7bcb44b8f87dc7ff2e74552937f42587adc3747232b03c53587eb085eaefd0347ca53b9fa3b25f0c2b11d5e9c8fbacbb8fdca8e8aadc291518e169d77550ac1d7e719ec0d7dcdf05e47cae8e7b6e8ae9d64db2b92e28ac451e6fabffa7ebaccbda1f7796e24f3d9740b37dbab2834b18aae68ac8183b6b29d5425582a76da39a22b3ac6e8f2539c54158b83dab8beb9178372eabb4e9d2414aa7338f055f5947455ee14ef7ca1702f57ff2a92c944582474f1251e82a2db28e8a80c0d1255e7d3d0f415ecbed0541aa9e95418acb5ffa5954f737dbafc914ec8a83ce54b2ae9ccaae2f3af5f479eefd778c157ce1dd73bc7bf68dfb0bbe3bc1a2bfe81c965391a1179db6e0332bb5fa7636651a27efc13effe7da3e2f4556447fd1df1e3d1ddf89)))
(br 179
(br 144
(pk 8 32 0xfb159649ed321d1aa7d7dd35784c614a5825edba9a4562d1a8f5f905feaf9097471a52e62b4348c033f7bc58b05f7a4facd747c38eed7bc7711cbcb2968453f195bb449ce8214877abe451b50d09c25f60ab2597fa120bd8e77e7a1044bdc5942862c8b48a69da8cdd14829e8f682bf13c36459ee83b71ec47cba2b5b90509156112bf6589e1b3dd07fa3b1ce8c8a737faad8e7fbd86b5b)
(br 162
(br 146
(br 180
(pk 8 22 0x1686cfb113ddda718831e8c25466db9cf934fa6bc226f293f79ef8211d947bb4fb4a5c677071476b0ec4d8dc3aa79d65b4140b42cdbb584f1eb87fbce1bdcf6d1ba708ced5b63c1e0d8517ddf2eb82f643ff3b04f5bdcc136d2c05dac7bec99dcbe4f713c630905064fc6dbed6d156767f344bef47c20c93e32f7e0d386e34f1e831f7eb739366d8f6d8f4665ab258ebd7ec9edb820fbddd3afaab2931d209b6b27307a355f25dac7ef0e6b8f4933dc7abeb4c5f3ab4e4b73b8d64e68d079dce22f118896acdb870cec78c79e6f539fde71c7c8f730edeedd8771b83c86d9318d2cd7cfa0de3dbef21ab28c3fc6966dc17b5ff9a694ac9db5ffd)
(pk 9 26 0x2d610d3a3b77cb6d62f9ec791725abe073d7169048f9c345e51f5bb8c9607a1ffd923c88710ed3bab4e0e23a0596b07b42ee0852af83dce2221a3730b6d64b77c2ee769965cc291c54e9f5da3d3b91e3718fa70241fe96b23f2c9d4621ad738beed3c995cc2fd7c9b2adfeed16a3371e459476b3b91e493e33997bd8c433b9c794466efcf769fc2dff57c6e2f8887f2d7ff1be785b96e3c103c6e2fb044535b65acf2450bc7a034e5acca7f719c6db111bcc2372d795f52936d76d4fa9d3990c961711f68774e3d3d80b045aa7c9c659d90dc68d2083d5f2751acdac7927d436d67723c0489c47b011610334dbfd4a21a1c8476b6982c86f680b984833b91e824bd4f9398ffa0396e2831497de6bd2a1392dc34ea3e3d57eaced02d2f9a3dbdc0fb209cbe0a5287b9a13bae4b05ec9ee3b918774e0bd288aba9d2785))
(br 126
(pk 8 21 0xb5ede2bb83d394eb750636ac817a348d64e23b0780fe3ff2520b3b76b0ee05f688379fde055917d820e43f112fe9c91b752faf82e76871868978b8d3a7b7f9ffba0a60cff5fdcc20b28bc5f31af5e277b75fe5ec34969e55bbc1e948dc79c107e7720f9ddf388e7fe7f9de12cb0bd836b7681edb17c7307a711db2ceeff0ea31e4e6afaae5e6a825db253bd8e14d3bec2d7965ad1889edcdce77a19fe0e36ba7468164329dde1dc7e58535698dbda417388876d8bb5a3bf07bc1ef253ffa522fc903a13d9718da7b2c2956e1c5054e3dd3c73148b497b9dac37bf497f80b6b2307b6c5a73ed1b)
(pk 9 30 0xec95758a8d50d5e81aa783736d69f43b02867937af0083b6b12f8936ede311f435920daa1d53c29178f5de0122f0c0ebbe52590e7643a5d17add3e852b6817c1bec2edacb5d9fde1ac46f19def25fbe1d3ebbe9d2ccd2e9c76b57c97b993c240ec784b9c793b1ed386e735388f92e353b052a3437b59951a8c65a34304bd79291a3ee3156db090f4789bfd03c523de346e65731b1cc131fc3ff03a710a1ebf11217a3cef57c292e84e53975ec1784c7c75c6fcff01fde1d8505836037c668c354f0a4ed8296d5396b437fa32367d7ebac460751b864e91bbc3fb582702609c4b20b7e91fd73c9bd789e36dc33bc5c23ab791e41e4dbf5f6c0b09db33d87ec10eabe63e30c1ff5264f6cd5f1e98d942e1d123cbfc279c633f63c9b6090d7e029a4473cd0e244284f115acbe4a476e36ea0c05ceff7ef3dd3486091ba741)))
(br 180
(br 132
(pk 7 29 0x23a5eb2e31a2949b81a84473b87e279ce1eefb2ce66d80f18c1eb28f5a7a27b4c438a97b2dce2f915c9fe5aa755a5ece0795929be9fe09d69b6b965bc868ca429d629c6faa7977cdb03ffc773456ec533a085b2f738fe3b8ad720b5f00a53da15bdc2dff65c9354f2ef10814b45ebe9a2949eeb757ce6b9769ecbaab1b)
(br 204
(pk 8 27 0xb58e601ad653b298c5f49fde8f929edf6a7bee9622c931f7da8d4b5e2c1702ef82f00df66585f4e71399569b0ee963760829ff1a01f69610bc161de3eafca4b08f5ebe18c138a3c170a2fbbe8d1eae55f02c8ec87bd1f59079182dacbd11b4d8bb5813b7ee8e14fd73b6c99eb2da617df2653a5ae48b0b9f3cce561ea5275e7d0348a17768576b07a0c3db2627a4b2f8c8682fb5ac8d836018bbeeed6884723d4e0a71769181b8a922dbf77af339a205b8cb256f24bd4e27db9ce46f7)
(br 213
(pk 9 31 0x3d623bcada6e7cf075d799c7de024d9ff1a6e4d1f1cca73dcacb1e54e1443824157c412380a3cbe77c8788eb2034a54e96653ed96ebbee79ed1e5ee278fb77892697390fb8b81212092d4e451b03d474a5267d3fc7564978b996be676084b3d461ea089644921e7b82e410213f2c8f00df6737783d47ed39c8e7b01975da4b1b15f42735852901bb524368f5ac427a8a596aad6949eedc4048f8680c4f76b2c36831dc46ce77f7f8d8a593789e5a64a4069cd313bbeb73ed3a833d80d655f044082d6ce3d6d1fd8277dec576c469c41b235ece01fb8978bbda101a8ce1d30abbe48f53a499f6af8f59bf9126b70ef5820a6d90e92606a7529f6d0e99d6e733cabe4bd6b8cb701d54253bd68a09c0c32c2d18882abee7b27a65493effee705235dc9b2c827d80c5f07abfd714e04f5a538aaf9dfca21b580c9e3bffe4760a55246c23a17b8790d91505de3fd087b8b5917f03f07144214afa08d1ca5953bbc79920bfdc47b58e6369671)
(pk 8 26 0x124c1259df3d428f5ac76e9c16a3975ebd6124e7a770eef729f2c68bbc215978817686d56848ea7584a7b5bd791b9d5f4955905dad14a457c877ef3991ce1c0bb5aab92e915292788205a580b6d805ac296fb1fe3642f73167bacb4d72345a67bd39eb278ef41236edf776ac2f23c8efb2fb88bb58b0feed4e7f795994421f6e3a7657ffef5c83d1a7360abe7b4720a4b1602028dc7762d72674975e9d1ac9e8719ea39c6cae70ee37a77ddaa84424f10cc2eb805c79cc1ed51c56d38fb436217b9c68277ae7be7f924d051acaed0d92ede1ac5))))
(pk 8 27 0x1da15fcaf60dded1ddaeb96d3adc33fec879dad791904410aa7128e3158954ee347ca92437ff7c2dff6bc1482db9d60fffd25ce46c14d57d728f7199ac3a979d686c8fd7fa123a9cdcafa9d0409da4ac5b75d753acbfc82ba6e27685948e6af843afbb51eff473b4dc23bd96b5ea71cd1905f6595f4ee3b6ddfe8fbf7919cefc47a0bbced2481f5f7b1cc773fc522fa9d94b6ad3b4282f0a5de3befd2cef84787e71739965efd17fbe05a11c68cb7ae1bd3935042095bbc4bda5383c5f57d1a3262b0ebb582921d80c568cb7bf4b13f5b9b69aa52ef91aca5eed1d8579))))
(br 144
(pk 7 30 0x778ef7b0b4f3d0dc590a894d508297b6eafd7d17bedbebde104d58f6caef229c645435617af7e6c9e9777dc06a7431d85fddd4f62df77bb73fc24ac8aa75be3bc6c09597dcbbdbc55d757c06cb1debba9d561b13d1f5fbeecb1d80e6a081ee7461eae95f20b9e0a60c7b5dd6cabed)
(br 162
(pk 9 30 0x9a2787de69cd3ca38f18db63d6e87a8aa59e2aa3bc8a9063cfb6eadefc010ee864b4d17e3eb734530a0caaddca47cc9c6ecacb26d0cc62f9e35f034d33b8481c8f832681b3e8c6f9e599848f92c11e525b601bf0547008f13be3d826d9ccc6363fadc7a31a2afb22a9b0b40dacf1550ef3d4b2f477bf0f72b778c4523cf40d596986d7edd454ec0f0f55f76a3969558a2df126c7da5225ce03b9c86af99cd171957287b56bf08bbdbbfafca39ccb56b905bfa9eab4a91f279753a011268adcf27b4540e6d6949f6bf1d8031f10c8fc4f4aa4b6eff96b2306c0a2a410d64bbb802e34a5e27d9753a3d05e8f8086de24112834738ce320814d8f00ff96b2347d0663719ec7a948ee7daaceda19df5500df81b0241bb8136b479e4ecb5c55ba47a2a1eefde582b5a934d778e77787a8fa0de436474ba7)
(br 192
(pk 6 23 0x2382c555f33afdce5ae1523f8b7b31624128a7a53a3f3508e87699deaf9744f4d4358afc477f68fff6dc55ad96dd37d65061b)
(br 198
(pk 5 26 0x11e92c7593d457dd359613b9c6d57cf6dd78a544f01a3aee5dde57eb5a0d6e1b)
(pk 9 39 0x31622ffd7d46bbe0f03828be53a0abe27b9c2b7091fbffd0b99d7220c54aa05291dcdd9e20506b715ae6c5f7255b62398b8abc51f5b969e2f6d2de9c08adf74222bedb5622a0556c14c2428c00a3828ad574efb67331afcceb941906d611f028e735f81ab5f68b98aa59ec7b6a1793f48f47dd08b068f9d88f06b2d7297ad6833fd1b2aac01d53451aafa3bbe23f680df12a91fba4b399b63b4a78c42027f92fc476062d1cc4e5b8912c791fe47151c4df738f91f123b6d823df73c0621ddc63aa812088fa3216e60ab97396816be104b54f744e782c7c08860e1101d0f28e6037e657fbc8075ae757cf3e31e1b68f5e82a391b2a54068a8db77affb4ed21ae534422b197543dce149971d560a05412fb291b8ee1091c597a2b42a3fd6f8826563c7bdd16aa8f15a9ae733a2a4176aad2a7997adc03ad45404f24fd6e41b223b9ebf3bff4479de1f7c5443cef875ea0b0535499ce794b1de0142b412027920adcdcc621228ec86098fca259e477c7efc52697da3c57ab747a540449347155b664b77fb58e6bc868e73904b48e9aab47ff8979c44a894747ce7aee433b8438107a73d))))))))))))
(br 115
(br 175
(br 153
(br 161
(br 144
(pk 9 26 0x4bc03c15a8adf9784338e326ebbd78df6b83526baa072e9350954cfde93685e385bd1a4bd8e0e46dae37ea8a6eb12f4cc703f87a857990b9be5a4bff1fed2736cdce072181cd3d784a7de2fed570968355e8941d93857353a0645639101dfec74bd37862a93083dd137f6f07155a5c33d915066e03e501ffc8717c08c9cdea6e89f657ad76aa30bfa6aa63781112575c7bcd16cdfa42ab0aa8081ad77e4fb1c6b60cea1e2ebcf20d5e4d754bc8d732e3988a5d7bea4027086a2f7ace86d2b16a6f0e7c9f638df21b9c8899a41f89a997317dbb77870ef9386f73c110e8d7ea224ba6a257afa81a2b3da740caf08bab7f179069a0bc8838ebeb130e2533d968c8ac1acbdb3088a6298383c3f6ff72133d8f7aaff02699ec6eba1901c08aaa92ee97afef8467cd2d5254654a748a573d9743f192375e1a1)
(br 137
(pk 8 25 0x3ecd3a755717a3f1bbabf2ef21c1f8096f4c55ceb440d53c073abbceab68d16c882ffef266cd37b44619e33bc37cccbb480d841dc1cd334055646677516ca6af113bcab7043f785c31c475ffa35df3a8b9d4ac793041cecb9eb84c9b3e393130e9979a7f24d14ccb7c69b5811108b1c0609a19d38c42b9d29f1d9e427564593eaacaeb5c0e1484d6111782688ea267646d35b73)
(br 165
(pk 8 23 0xc7831790ebd1270bd4cd11eff25840d38ef4a6c19d1fbdeca646ea733b07694eea7a5c5b5d14c761d9ed37a64ba6e916dcda5d16083d1a373c99a6c27678536efa9e77838922983e3a3098e5353d2eed2b95641ad4d48e36a5c773aff27518efea23c303f4ad34db90949679ee1af46d3bbf4d30f768dcef793865669982f637f77834453a57422d97a3b7b3bfcec1418ada69755b4ae44c099b4930641bcf12ae9060bcda9a9754f4dbd2749e1cd6d49a22b219f)
(br 224
(pk 8 29 0x7a984c0e77b55720313cf29f228adc34d4044b066f90a8b62b9d8f7c364ed55c80cf283228ad5665f94b817ad8d294db456d34d86b4b8ef235ee4260367c0bed754ab3b0dd74e181ce8762dabaad24d350a44f01974564510e7cf202fcdef076b6b95b54f09f4def5edf2391f6764539e754daa69bc97b3ee180446df274c92916b5d562b3cb55f9069744a25d35b0df1daaad72d914ba2b3be498778791e0ff4d200fea7d2e6f8ac067346ff5a914fd835cbf25deb93a1fbae2b2280da5fa2e69ed)
(br 172
(pk 9 25 0x1c945aab9bf8ccd6ff6e266b8f79711c9a9e7f93589f897c675bfd35274bb980e6e3c9a1c324d077f88bb486388ddb375459e110a58dd94d1219e4ddaea70bbca78e8cbbbc864ad98ddd53a3b6937b7c84d8be7f7af21c94710f08909c23ba696b24076f7f918dc1ee1c033bced4bc71110f75c77a38ede508a6dfe07da919d49b7adbf95c7643e91a776b93765b32ed21e6a1719a34e0bd6e1493d677bd7b4d2edfcaee6751d8b8b7870f1c760ea7a5cd137c9c2dfcaf1a2f0b60bcb943b7646eade5d4b92f039de6bc6d24e4a1e0d1be6b66a793b30cf8de01f2e97ba9c5c32bbfcb45f2e8dff0e969a1c50d355cbbe3bc6f9792b86b62524e779af53f48fc7582f5ef1a6ad98cd65f37a4a9ac94761df2f10a2cfdbeb7f0f0e453e3b494d235bdcc4a3771eecff4b85eddba275b8449c390559a90c1effd2d984f2575e708394df58695a0f5ea5c8b5ca6bc22305482aebc9a8e41d7f)
(pk 8 27 0x3d9bc7b3bc5e4729f27cca0e7b25d8e369e5aa2f692109cbc3556efe5c45abe8dceb37c8e4d5645b29ee9e1dcb569f35fd66905fe6b89753c5e7f3ca7ce20da7f3af1d85bb57b5cb2b8726b04f63b09b2bd6d2e1085edeb4a3980d53f7f16facf670876957f1c221731be17b87691c4f20bc0dffce2de98178272f0723691c47eb9cf8ddbbbd2f4267b00cbd055a6b5dc312facf21fd6ca780ce1d95a5ce75ee34155ae0f2dbbc7e2d385b33dbfd7a7ae342a8fd28aa4a5f26a1c5a60199d2e63d7d5e5d55424dbf9f6688938bd72170ccb87fd271baf2d5070b2393a9592cdb436d3ca7e0bb4418da0673f5fd1aab6a7bf78da688ad29d5c34505fa67ebcbbc4a4d5273cf694baf417facef1357))))))
(br 111
(pk 9 29 0x1bf5213af9cf6bd3746874e115e3edfc0eaf6a826bd3f87f76cdd8ea32ef919dc3aaf8f04a28e60600f1ef2961089e4b654d6a80d655d663c7ad3c46a251c0fcf91e75594d23c1d7a094709929bfcfb9c3aaf16ea80d7bc7fd20dde51e6890c963684da406762375ed6018aa1f1cec84c8fd5239be9f027508e24cb32583c389db75375711fc4eb6b3aa7476d22b031d1579ed4f738aeb3759148f021db753700b9bf279e2cdf6e887c57cf9e8af0dc44d13b67592dfbde2f58e77bcaaae8f010781d3eb61099155d4061f13cba0f4e91c9424233e4f9eb9c474b11caeb62da18ed4c021e9d9084817e34f9bed3251eabcb2126bc2ed324eb592b55e255018af3d01e7ca7bae420477a419420286053c6f2b3672e922dd13eca66f8dac7419edaab5cf2693212690fd68059c791d06e050e2ba54f87343c786fce1b8385757a7e6f51569a2bc3d6ba7fa90e228f2cc0eb7fb)
(br 146
(br 165
(pk 8 22 0x1c6730e9bf83e4908dde224edfcd34fc10cc18ef0957304afeb0f7a9e262b9bfbfa9eef21d2e68af789bb51df2477dc9bf95cd153c2907a3974506f1bd3abf48582f11df2e83398dd16eb38d6d7396b1c1b4dd160d722ed08e91fceb7bc0b2f7a3494b86e92223bec2d9cd1612b8ad6aef2da3ac11823703d6ac731e490bad4caf721cd17eb18eef590953dda0d74f9c239dab483c3a92c14bad1da7dfce0fbf043bbac3a4de4e02f371fb378dde4d22dc35cee23bed5ce462bad37183048721ba13a89b779f78dfddf4f0dc16e896b2449db8966424a57c770efb)
(br 157
(pk 6 21 0x4f53c45c715bd65d738fe22ad09896c90897cb1e2dfd23cb474fd15f4cd1d669ca8f2da5f2e8e087a290e67a02d517c1e5b09c7cd2379205eb70655)
(pk 9 27 0x39beceb60a17bf875a9d3c479f6e62b5e9bf95ab3e37a1b1c642613a79300c6bfaa6ca47b7dd7197793ff927fb496235d07dbbe7c26d58f9a44d75a3ef5b358521316aef6a8bc779fc6fd4ed8313f83e22f4ad95e26f7aca642830bc7a1484d5c25e04adc33cf69b9cb5eb430bf24a36a7400bace693fa1c3fade39b872750a9820690990cdef4150ff8e10abbc87d49d372c9ebc406ab92d4c9f835523c3be0d4f5cd821d5347c7dbbdb35584cf15a1eb7d06ed388a683120781e9bcdd8e8f848bc472534eb2ebf28302d640953fdef96a77dde2d4dceb419bd5d823bf272ef0c9f1bc78aedfc5702cebefb27022a7df41919693fc37347d8292291dfd409758b496c11717ad7a9bd4133e8e67577ada2b8bc9485cfea85515c5e6fe25e994b224864bea20ab543aca6e8f8fe2befe0d5346d1793409671d3e0f3a8c90cab5acebcdc4a96ed14d19b39aef07f3747d95c214c8f8dd61955b4c0d70c6d6aba24a837537b28deb53e0f17c3bfa47c8ff516a57ae483755f14d87108cbd7a3df5236692ff587fe749135b)))
(br 126
(pk 8 32 0x2b92f29dac7f1eaadd1371dc0ea781cc5f344e3978755dd1375ae2aeaa3ef10883bf2ea9f5b216f1e787da457e30fdaa2fa3ef10e9c276c4f7e5d47f1cd1b1c1e9f5b694b93f8253c3f64465765558c99da648a6b2065ad4f8f27514e1837b9cf85e5cf5c5f3c98c8947ea61d20d09a4778f699d55dde16c60d3dcdd71977b1d6b2b8ae3f6ec0e45758b64bc731baba53ac738f0e9e4c47c5eef1d7041d3ef21247d9ba53bcf2d31ecad2e03577e484aab303f1dee68d6cc6e07759a5828d47ab8732bbac9b1ef148ef1d6c9de382b689b4a7514d9ad7b3e217445eaf)
(br 166
(pk 9 32 0x47c34f0d7a03ea47c520f95eb470e0911218731e1f8eac0b5a921d46fec557edd786ee106eab1cc0c8a39a3149df0b11e09aa4bf490cce1760889c990b232168d07c2e22d9cd0ead5829242b975906dc63c3edde7c3a35840475e2900846aa3d229be5bb0fec07dd4ba9f407a4b63d17dcc462351b98befd98d21f222f95a6ce4934751c8e677bf692e11180fd12f79f7808390e8f401ae74975e137c1f64e3d3be0a3c1df6479303a4fb750476684d2e6457584a0d4ceb968f4778bb4d67315ffa223db25b37c05e7814d2a1a79827268f83c7a1d55bf78e607ed7008bc03828333b78730f874eb47cbd8f2ebb47a5bd98dfdcedc759784d346da79e9a22671b426b2b66f9d45ddaef1de3991cb796b3a4b611cd05536ab47b66ea53cb89db16e35342eed236907239b3875bc832a8100f7108dbc6fdffe1dfbc13ed85d7b792db8e68a23423a2e36f214e8dfa5d495b8bf7b7c9a5d4472df2ef09bd29a5b0bbb51a3addee1fd8793ea1cdc2779d65dfd86e2f1c20b1bc1c8a2ea11c3fd9275c919d61f17c7577b662f85e12fedbc2284a782fb10890e18197972a6fdb66ab1deb612b51ebb64e5)
(pk 9 30 0xef25f87092bc6d2980965372cbbfaed32bce3ab38e48069bb5476d338c48bc5a95828f06e779bd551ed3016555b04be9ab614c2f73b2f1a340f2f80c8d7947fe80fbd6cb44b9ca66e450180a6a3ed453015ac06fd9fa3f3b8f2369bc04f46bd568601032a60d5aea7a3d6eb22fb4ce1eab9d72ef0c81895e5eb5e8ca04f477892d55ee6590f85bf5cf9e3f794f9e8d1b98e5825a0e51ee63d6aa320fadd1e2f039b5020ff5494fb6ec27481703ff529d6398380ffb05ea6578e31957bbc77accca59ae99494dc1bf50170b662dce6778be4665b23f80d13d655cfdf1792bc4837022e705fb77d64eb6fe8f110e816ccdee7075b8043c64ba03ca12d53ec12af250f80f81f8d4e1c6f72267ecde131581d24ea73191ef5426fcb052eefb76b975aa4b4922f73929f67797424389ecb3b32683af7888f5bd89088992eb493ceaf029e0810f8b35ab5113cf31cae8617e8be79e7d96facfde300ba9b8857be60ea8b648a7cefc97424ef5517275c149005704e146a4fecb317c09d78dfa2cdc31109bc98047e29f7c713871e12779f65dca03d20481c12b407e7789deaf27dca9707c571788e1659532acea1))))))
(br 157
(br 118
(pk 9 31 0x39bfc3b8f17d52937710fed06217b026b23605ab85e9708564767b578932bbdda3bdfe5bfd1deefaee32217b1d8b3df3bd5d1ae9089ec2e8abfd1aa6a3b6576aee4f1181fb26218aca2884b7a62c892ebc83721bbb49deaa052853e8885e971d89e572ebae833ca3576818071b16cc87e778bebea5e9aed048c81aeb69a9e4cef463ae07a4fffd1193d1abdc1dffb6985e14828c5d75b1def7155740a579a8aebf9284c7703a5d2f697e89abedad92f0a2ea103815ee19131dce181935019111e90fb0c0188b0c0f81fd34e9192acb28ed6dfa3dc4adc62922dc7806e792aaf06c9e79228c377a3edf1647db9a9f773fcee5df1c61a115edc3fadb4c0bc6d5e2b8916caf925dc36627929eef4b0c42dbdd863b8ed2e9795d1f13c0d83d6c4f2ba30239824469a1b5b75c44572f8bceb077df626d312758096e902f8f4fab154ff82ee989ca2bd3ea18af2f16c6e960904bde5c255b0990da45f5480d4f1486e1495e432596d54bfe2a2bb0caa8e07c5aae0aff3d)
(br 100
(pk 9 25 0xb224b71f0534f4b89e034e86c76bb8735b04a3824ec1565a4215e32ca3a6829e8f2cb1e5591ffd246ea56186184acb4b99147b3a591e8be9d054947fe812391ca9e61915ba30c967b778529d4d5770501b48d8ef494e986fd0a65c4b0e28f6e42ae258874a3c760ef4a2b641bfd4a92eaeed2d98294f23d1ffc72075f44886c4d2731cd36b106e721d349b84a245e8a965a71d1cb2128f055c87fd3244ae7abc4b9a2ff1d81d5e14987522bcc4aa1674a2afd4eadd095d2e6f865a40c32429d6eaca51e12217f0a652f17c3fa5e6f917d08a9733725d1ac4f0cd31f28863e211d029088e6ff9aa6ab9abddc471e39918955d64f430c1c141b3747acad884436562ca5501890f861aaa75aa69a97ef7e44f47d645d6ea2aa781f9d42ed5b914f20205c2adc8630e69e552b6924fa5b125dda5dffb)
(br 190
(br 46
(pk 7 26 0x57ba455ac3f3dc244f46a9aa2ac9d626703ebbb0c04c15b5902c5b30c89565bfd39e778af594d3ac8a554e8248926dd350130d09bb0bc14f4253d5b87e5b1ae2440b01697120bdde39efffd454aab28e08abc212bde1c1089bddd1541bfc8eed26ace2bc7efde1ee4e5b07ed23324c35acef4b)
(pk 9 30 0x7aae8f471da0c4f0d85c2565475b306748b1c479a07f6827854ff54b1c5f455af2efa45b923acfe26a3916f730c7b8b147caa7a5da456fd778f08db495ec10711e8f6413fb186aa69593fd5e84459a66995087ca6157f928855e5503b48be3110b487c7f45445c903ec33bd2c143de39a480f574db860347274ba3b2d8a4578d88a9553c04365b019cf593734aceaadcb35249fd1887a654b38da55e031255c54478af1b4739e145b0dd5e023f93606f1eb596d651c36ddaba0c1e114b17f0bfe15fa4ff4912b71888eb64586537b415ee398b636194b4bd9cca2bdcc4f39ebe889db1fd2f63b041c573dc1422b677e68acce8377822b652c640eaf15ffa03674292eadd348a84aa1e9ba3d37c8a5512432d92e36c73bddbfb0ae77ad9daf72a81c964553d2ed2c32dc54e9745625527e0f6effc7a6ea58be7fc54c7261a6a45b2770c0e6997ac9cf03d0c33da5b050f893))
(pk 8 27 0x29e7a271e5747418128eb6092783c0e11422fbf5dac14bd7215e6e9605e843e215515496425d76bf582c33388ef72a4a9609747761fec132443150f71cc3f5254914d4040727eb62fa491577ac92f5c890dc8f21ad935ee193d269b94718eae7a0d8f7492aa3dbe4c4d263aee7a794182f5b10dde70e8aa48c52c23cf41fa5fa2f87b524fd062796c7fbdd7bc452f18914473706e8eb60f1e892dd654f04ca86c8ffe58e835dc869d42090d95c3e117fb041cc72cab84a4a5924763d1bfec2a7574b0c0fa3e42abeb0f7a905c8c65ba2379114d26e8e6f8ec33fe3f46d6c4448ef550e7522bff935862aad8be1f08cb7246eb1b703efda3e925717cf404ab9e96d773bc1277954dd521ec7c5b834be1e5))))
(br 161
(br 144
(br 124
(pk 8 24 0x65329f01b48650a545f1b993e081f727b86428da6f214bc885da454e0f441c8fe657589b1f995eddf19588773dc3f3ac1c8feb1b5089d127f62427b982de5fcb5bde2b3d77a58f7c1fa6fc27848b1d9beb92da5d0e2132b78ae344214c10723fac4caeb194d4ebd1a11190a3930297c9f930facbf91624dccb117d395c849a362a1110f15189e4cf62b41a5c8af5018644748033284cb2f77f9c3b4b90cf5f5609d61f8625b485cc6d4e8074c15ce7b0ac0d14193b83f13f8a97f22ec4321595d769ff)
(br 166
(pk 8 23 0x3866f8840aa4986752e42314eb8675ac5cc2e06014d65e5d2f57236a77a85f549c98eaeb9bc6e5d4eafbe10f00fe85ec1915b2a4ebf0d3a5b1dda4baebfe114b08737b441f852a9d54ac205fb16fbf5521aaee031bcda38dcd2d4f691f6cdabd693cf53c1eb0aee0306a772c477ff1bc089b27e6f7fcd08a753542b44dbbe49d3953cde956917c6eb965460790974ae312d81a8d937aac20dce85e1c53a7ea1d7abbb79d69e11379d6748e5fe0a85a690b99938352da554f21119aa98e6d25cb7c95464ded2b)
(br 117
(pk 8 31 0x739cfc61744eae7434b9b31be939e0ef94445d613dc5bda697582be1d3470ed32f116eb88dc8b5a5cffa2d7e882a3473b5111bac5da5fd341e0402228aea97426fa72326ef9ed1a2f9a62e7590c6ebe93537c3500335972229a2c978e6228748043c5621bb8b7b42a9ed094ddf37f9c6fae582de16814fa0d5a643078aceb22d7d00a99be73df0ed9b9ff47364ee3468dc5f127c10576ad8f3dd12ead775419ed1446ad8091aa65ab9718fb32737c27e8078d342ee73d974f77445b5c6b62dea8d1dda7fc739686c0dfef0ba2e18ee5d3d94cc9c8ae77ff54b)
(br 187
(pk 9 34 0x5d65c06173593a5e223d9da0cbaeb81fe11dc8af5e7ad2c0daf643a540e61217354e964d153f40d3a85a642c8581bb87b736ec453a57e38379a7260195935bc03112bdfa7375459e1ed15e73b917f464c27e5ec8e53537bf4228b5b3494f3760bf643804e13f782978071c5fe69bdcc557ea7249c765d01ab9fe9ab62a4de546fba83df926c5fb11ebb117c6e8cbb9ed5eb40685d232e22f83c0f57a2a9521cda53caa5d3cf078c52a9d9a9270da8a07908e4d2a7fa375c964521e389b17d72735f46eb1214d48a8b26a733cf2bc854ba5b0798ffe6fa749d455847697f08fb74f3cf7846249c1e454ef9ac0f0dfe93a235b6f03d2e57b77354c1a4881b98ee9a9784b23771bbfc84732fa2a21d185f219531d5e3acd639cd6f9c70e6e4c22e14688b1f9bd346e4e9acc7b10d85f49c9f9be46e0f2be5)
(pk 8 26 0xe6ddbd63b0198eddde9bb43837e897c1bbba54469abec9aa184df3ec447baa4da3b4aaee564a812a445e797bc71afeb493a348737f9a8b6747bfd93654978c91ad9c6fde2366a5ec7178b6938dd153497c29e70e6bffad7a73a54c429fefd650f22d621583b8fd2f110ee36e0930b4bbe3bad661427de2fe939839386d60b2b1d1ae12d4bfcd18eff9a9fcb9310da42312b731c99166f0ee0a615369722d0b325aff7477621e2a3f6143c42aa93af6a86c629d2da6abe9bd8ec13ee543b662f58e4c8b07ba23f9a57f2fac43463484aef5b1c6d0c65495fdb0442ebc7879d6dd13f675f62ca3ad892738779ae8595c872dbf7fe738285e49cb1c76ee74dd54af)))))
(br 162
(br 146
(pk 8 23 0x11524ea62988aa390fed137253ecef5514fd792fefad72f44dc306554714d8526f8662a9d117a6754a9aa63aa762a5d259796bc309e9def8aa21531dde9aa99bea92e9bcea9435bf3ebd6b8f626fd0687105e4a4f9f0953aa64d71faa6178daab060989aca8266d8a9351b2778debc233e0bd16456c24f93c7b5e84e69828646ae84f4afd3449a21d363773af51513cbbd49a1b41ac72ea349ae431973916fd549edd60d5e0e2437509bd83fd3232ea0ca6f71d4284d6b84fdfcd170d942ffac94eaef34c09d46b58477deaf79cf3a699ee733cf03561834a9f69fd50152710f76752d733a90d29ee9a5eb868720d5e5a866744f7788669f51314ff4839f57)
(br 132
(pk 6 15 0x4bfc21da996cfbaa34187e16a332338645f4d5f568380ff0a2c9f758ea079780e94ed7b81eaf949e6fb860deea2afc8bea90142c2e07f57780fce41906efab08d4caee7d3)
(br 125
(pk 9 22 0x1c6714d26bcf354974d948bd337c35bf2b5cb48b3b6ca688b9ce3888898715b49a84d066225698cbfd82689196db0826e73f2441c978e21b7acf8deab3d96b86b5c8b3452f3bd3e963d85ca64584fbe22cfdd5b8da66f03809befc8f7df21cba9f4327c310bc7f2345238743b7879ede3b6935b5c2643357a9c3fc82655250e4fd64394c867b0549d0b0e1cf6defbf24f699be7549c70eba3da19d44d06bf82f6a84c93a2cb5d948317a74aaef354f6fdbae472e30b1ae1b44fea759f11a1ac4fc988efefb4eac9f3c2f69dab0bf1a6a3882f49da64d7a9355d608bfa98c4534fb786496220e4d1be5f940357b9f4a631698528b3289a6c1a0381555944d07532b919df770ca0e13979fb65252bc8995d6199a38d1a642e3f9fbcbfe609ff35d73d78143047d7c2c5a9642eac22a62d12d1a2f83bbe6716ff9d6ab14e1609e0f34278d70ca33b)
(pk 9 31 0x1df052c43bf8deb2afe5c3718493828af5a3b468c7e38a8b4171ae35f6a2bc3516cfd58bc3982e30fece325d9ca162f0e9b06eee7b6bd29a189cabc5790d3f5655bdc579910db68bfda95c6f5370c435d03b8714c951d5ed5f56eb38606bad77d18f664e3d7e39187e9b93b8d6a5a1dcd0fda7bfa507fe6b8b4e6b454c7759c25ef1301c9429bb3eaf418a63bead50caaad614cedeb17142d7addb716a9a255549b47097f70e38413b103d5e758666a2bc8b5ed59fc3b15e5fc8734e13ac57aa6c5df4550b5597b3e052aa1c3f15518310795fd8edab87e41dec26ebad413bde46bd42deffe4aa5ea93dcae1b8bc220e2f8e3949d0988b57aac955fc2f41817ac3155504ed70af0d5566f0d8da7b17d39bb8c75786ff610e3eeeeaf00f529bbc4384733aea7b69974142946fec31957f8be17ea9fb4d09379ae6f3873f79394c1cb5da669bf3aa077b84a06eab447e67d269ee133ac7deeba2d30962f264b6523177a8f76f34eaca77a6aab924a65e86a9a9bcaeabef9d51538717cdec9cff03bdc948aa98c713578aaae4195436954fa75bbc373ada23bc6e0a2f95eee2c44c532f9893a5ae1b4eb54d125835580dfdf7d27e7))))
(br 165
(br 166
(pk 6 15 0x673be8a956cf7a1323a691baa553a176e82de9192cf3fb45ea5b7cd3fab925e1b7a81d35c30b90b75fe225caad1c4775fd5a7525e46ba27835584440e421139bfd2c43faed53)
(br 124
(pk 6 20 0x7fbaf57f8ee1fb06f7bd634def7375c863d9108a5c8642afca4e0cc5516d334bdc0ffab7cf59ed3a22efb4d2e7632755bd8ef342b915bddd472efceb9)
(pk 9 30 0xc82e784cad25e85c2a469cdb370ae925e7bcfd069cf21952c7b90ebda56b7c97ae52c737969b9c0532e74aa5c734bbb9771cf7516694bd3afd5dec21b067b53e887483d35fa756fa993a4ea1399103b745bfdae8d70ab053529e9b7b1c98ba563defd07baee1916f70d33535a7ab98354554d63df7f74448cd356175fe955df74645cc1970bb357537e74ddd331dfe92d34b12d1c25c579c1b74958ba1dc17abc819dd3cae91ec217774962b4bb1c0d1f8fcad69b9c56b09be3b26bca2c4b5dd0c322d1f81c0d15ac2efb9ff4f0974969d15a6afca5dce4647035a7da231b4473d4448e6fb1c369d8df830edd67473fd3f48f6126a4f76a989a9d873535d13ced79e75d34e97749cf6b5d562b7e4df1b4a6e92e31ce921aee8d49f842662a279bbda0bf4dfbe746936b7f1c3a7a14e91ca62bf696a420d1bfd3d3bf969f52eeea7b94c9d1776f38f66f9f61faa436279cc47069a25753d774def9d444d25676a2c1e0e26c49d2a549f62a071cd56eb0ef8270cd21781e9e6e7511c990f1be5ece916eafcaac9f69e57470e6eb2f51ed74b0cbc85e9356ee99274bdb94d425ee913dce197923377be37d4c533dcf79620ffaef)))
(br 179
(pk 0 0 0x0)
(br 53
(pk 4 5 0x73fcbbc97ad7ac77c18f707)
(br 177
(br 124
(pk 5 13 0x13a3249dce452f62a1fc0c70f7273fefa9e794f5ebd80e41bd9d6f4eddf)
(br 137
(pk 7 19 0x4d71faa691c8e7c72b07896ac731ba352e454fce81557df78c77355d88bb2a6946a6b8e69393496d712a729f22cb57a952abf3d628717b8e9503a18140a17ea9f9aaa9ed1ab1ac76e30b)
(pk 9 24 0x39cdd3877f83b986e4ef4940e3b4eae7486e95a774915e4ce73734b845529faacaf59ecf5f0a98f6b22998545e2d53d6b22b2bd64bef4e20bc077acdde463da8d9bb17caa6a9ab7aa7cbc95eb42c3fbd8f6bddd22852f54f37f70e03a39345636b9308d53741f1da5cdbb39cf3eb3c36273bace122d94d57b1143c6e6ec0529636b89fb1c6dbe4076ee98e124ea818045a7f4e97506b59cf24e9c96ba797b94dfc5e1b9f25e02b29916b8eef9b9141aad7353789a91537abfcb9f5e22ef83846dffa53ca7dac0ae36fd23b5fa761cd2f9aae8e2227bc229275c81dbe5d4ebaa582fe91b8b1559acaf087f0a1107157fcea710f3ae4d7aa0c441b6f25e973ea602b9f4cb5bd7ad72699ba7d5ae3d9d91c9a3d4f091ae83d0bd5219165ae50e6df23db78df7aff2d6acb50a973b79cbd8583f487b76ac5ebd52e97aab535b8547bdebcdb56265724626e16430c9577bc0eb0bae6f87dbd9d9eb859343f4916dc987681cec05cea781a6f80c7f5874917fa53174061b4197a8da4de754fcea0f3ef7)))
(pk 6 17 0xb558f595bd34959a2d31ee0d1193f6f1ee71256af282f3f9828b10bbcea455dfce038e1f2c198eaa4a03ad)))))))
(br 137
(pk 9 28 0xb5e55ceb5ef548354e4f3cb68f2ef0d88857d2778b56dccbd16dd456ef3dc1f3cf37cbb3485b49e85a7326c3a26c26955c994d2c89beb0b2da26dd7a4f2dd4277f9c9269e723ec51539daf3a29b3ac3ec9a9bbde36a726e149ce151a2cde8da9c853eb1e9ceae9f1c63675329f476311dc2904e91dfee4c420f8f56d76875a7ed23db974d348a4cef70fbf9e1638d2ee8bbda48f22af6d088ad16b9d2a316bbd79df7a0facbd9162390534ba91a891905c70173e584758d6c9d56535083a8675970fb0a944393c4a12361e848e7c73eae31d5c4fab8f465eb3d8ec3db2973ca2a156b9b4b25b52328d44a0c86b74b8f6ba0f967868fa54dc50886f48326b549d4acbd9f04ad82867859b5ee1082c6d04e9192d8f494f78362d428b2695265d11ed699ceb13d3e5ae36213de4fc14b61711071341dba9d2d8f4f2ef8168a91643875eb9cff9a41d42239a8c89f77f52522c765b091ea98d364f2ab064f7fe22dd129e8f79163dbecff70ec958849e133bcb777)
(pk 9 31 0x2bba8af3e4592accfa98cac7053921ce1dc6314eaa5e2bb83c6eb703e4ad71ef29e699f1dfd44f39e2b55a0cf722a8f9ef0b3c8f5771de12fd4270e3de29f828f5aab8847a3bd4e6964ef5b8566b03f532ba314cb9129a8b177d29ab11b83bacc1183a40782a39091cbbd6a0a648ef8a9d78dc420e3b127e300f4fea3de31345d77a0a477a322d564b3c8f52e05471bada2b9e5775ac737f11c9f5652c7a0a3b7b5b9184a5c5610bdce89db5e1847ea5cfe3bf04da0dd1cfd77d89a78c4b6fef0aacb68b15db8c7c4d47090c84a5d2d0c259469dea31088f496128f1a51fbefd4ba4aee3b45529c608f1ababbc6f823ef5b8155d3a598f8163c474a12048cb1f86bd1e9e4dc610bc95151ba303f77d586ee1c8d649c7a4585df2e26dfa0f9e4b6cd02ddc62b42e74a1074fbec464a129739e077e9faef25d097af708885723b77c1c928c57747344310bdff48da095305e0a54d7246bc7abf4b529c69a4d530a3dc24df1592bbc5364f2e8e2387a9753558c5fa2b33ae5367c6c09298c57711d29165a17f1b718fe0b2ee8d078fff)))))
(br 183
(br 153
(br 161
(br 166
(pk 8 22 0x9c222382ac1221f6a9c2114d993b3b78dfc319daa70f51d776b5c2662c3e4d9dcca946f15e6f0dd7f718ff7b34756711cd8237d87dc32ed2ab7434ba9d2592a129e4a7686d4b7a2be56acc5b3589b0088b163e49582d5bdffb1d45f2e67903de8c67c8edce4e14b847bd57b544766b60836abdf611bed2e66b014246a5ef576d59a45c5c6d501fd817235c6deb9b5a07e34b56923116a9d6c100e2d040f93f9dcd25abac3bb1aadf6035f0e9b0d469a7a262e9e2937daf572efba2bb18dcd6e2f4ab9aea39e9dfcbd3de31677970393518dfaadd80dc17478dfb33)
(br 170
(pk 8 23 0xb66f1bd16b5adc2ddbf7f7ac31b7838273797c9d66ed16b71ef653a89cd04f1c0709ca8e695b588bfddeb54fd07e7b32ed792558edd8dd06fd904856bc58b620d16af60bf6797577b4c655e98d95d101cc2e60ed987e5db552a0e4cb820681dcc2b5f517f5b01bd813c7c580e07d365d9a28d5b8ccaf4e4e1072d503582de15feb344e4cea8b38c5df54abf40d4e4950e5dac583ec1469b97a5dbaa55de25fd5e6d7)
(pk 9 31 0x9819cdabc6e73eab704df6a6b1ed142dabf8ccdbc8278b19b32565eae8af4b0acf29f5348c0d13ceeed4b8affd69027112dabd3426b5b1f4caad501ab8ae4d324a26d690582c59bfc6170981ddacda5c45edaab93f40c57959da47a62b92c9b15ae65e26f1b7f399e4459b15b05fa662c99361a22c586b229c7f9609becd8cd2f7b231592b4ff601e912956d20666b3858b1f286bf482c19d1ec6d4d0347cb1cd55b4a56b15b8657698cfabbc4eb8cb68d22b16555709b784a9b9cd6b3bc36ea92f410f33e839061bbceec26d269cbf53d6666895c8319becfde795d3f48d55cac79159deaf0f9693edbc2b39e0caf19ce88279b73a9dfc3274af228475cd9fb37237e81a27974ec13c3988bd73e8dc8311072ae2d0a688d40685bc4324cc5a31d89674ba45065b5dce138313c0d7ad2f53555c97e184e6faf4f61f)))
(br 166
(br 137
(pk 6 14 0x5b8162d64b2ebd25b1cd196ffe55a7e53009bdbe2d5d844df4d2ed65564669ed4e8182fd404ede229d02caf3ee93010967)
(br 125
(pk 8 26 0x65f10902258d4228548c4d65cfebf29d55a1a5d04e563d316dfc563d535aac8c95aa95b712a265e0194d1497b201f534e6cb605284aa62cb50ecabe8aa957a5b750ee67792e61aff4b25dc64b5921b7cb74abf5fe5bf181d823f6e40cfd2b08a195e115b4738c25ba8899aa95eef1729615f1909e4e8abc4b070955a693f2d19beace49333767c457eccb60f80e19e5222d4a531bd65faf107d296f994af471de424b6efb)
(pk 9 32 0x2724a8f8e96bfdc337c7c806f12d5ca980d438b77143453225525950054d8c5bf923c3a6e7dad4e3673052c1dca019bb2fe048e227d9959c96338edae6eccc9dab109e4f4d295015c92ab4ceedcd9bb2a8520937c871f2674be54b75407434977a04e131e6707cad6e5358f0e532ec0ec155f24a6557bc1c81ce33f8fbe88fbca526e119c976922a6b652992ebfba8fb3e58b0527f14d7a1f02921d6af78391f2f1653ed7671aaca627e8f358c79edd8bbdc63c66d8cbb4a5bb5b9bb0266298a7bf83eaa66c13e2cce12465d98bf110ad37c14b2811f6b26fba95879f94bb4e4b40c27ebb4399b53c16f07dad4b1be7c8f426cacdf01ca0831e577a2bc89354c1d26c9f5d76e1f6af3ae0b38048f299688b6626b970311f7a5a6f3ec5dabc4d6675b93660a5a6b1be4389ad6aea22675b9f62bc59bf90e5921d7382a7adcc5de9727c8878f12dfaea0666ef)))
(br 157
(br 176
(pk 8 24 0xaeaf77c643d4391f587b8e695d0489dfb06eaf6e39818467ace69173f6ef047495e667ac3ecf565f93448a2780e52554ae504e868ce2246e6ca1ad0cf115e879d1a4480ed62755e2bc0d1c4db48b868af8d45793dc61ac06c5b547a9604e77c3466129783f0607a8e8707d1a936337ed8b2a89e5d2b86b09a0d6b038a4b3fa23c13dc9599d6eddad61719ffc061b9fa774fbc6234131696148ef0779)
(pk 9 31 0xac5a8a16cf51e25b8ac91faafde7881a396e1ea6d04eb9dc39a389b4c35ab83b0957cd83a224df036ed1eb7339eca8e7f925e4127812573d461a414bec854272ad1d3a27b4c3597482aef6950190eb590d0d4b13e89d2a130666c25b7162d6e95149cdd74e91426461ada6ae2780c8741e3a5c1162d044f2d66a88e24ada6c712c0d5c13e1a1306176829412031ac5b1ec7c06a5c7b23c441a3bad61ecd09d04031ad0623ad99dce5a4ec7e7d1052e8dde21a96971df9b092d998cdadd2a0d406433d0386b252ebf2126f8c5aba0aca0de25b198ae8de40ccb896505de01a3aa856121f117f63bc6ed37acdf69398cc2e55159e4cffa044e6ae5a246ed30a4df0af36dd99c1a8cd8236a6820fad72ab7e5e243a0c487e075ae3de972537ce71e09464b15de4cdfed8eaf))
(br 160
(pk 8 23 0x7da192975df7e9b8b591f8f4af112b392a36facca75371723d74fddda105c95af0dcc9656cc10b6e7fe0e33376b58080c667b2da72f115af565bc10ff9b92abc0741768ac97d64d8dccafb6edfeed0b8672ef1376ff03e2cde578ec8a4137cb6241733ad6cab5dce5a3715e94aa8319af5de19cd9d4eab919e6c1a99b57ad645219d4f149316f3adc6d656edd7370f452334210f5316673d071839b0ef16732d4342e4322f0c66cf5be1555d6c432e6985c0d0e954ae330190bf2e191ae2c03eb8f406ada5eef4b)
(br 162
(pk 9 28 0x15cef0b6ad644d8fb1f94386abc53ebb55de2f5e365bcb59dee8aab4d2cab75ff14c1c451c67d04e7a10d94dc5ff766377cbd63e42e07398109eea21aef559ec052aaa14acb4de2d54115cef26c162b8ceb5f53846e73378988267fd35528ae5adde246f5aeab62d1e9f57a73bd29b7f37cc729cfa20c79bc8760a55de14d371f2d4ae0306137c60e29935df93896e311630af0dd515f4c2ad5c3db59b8aeaa03a99bc83e22b896ef25214a3e2798d8f6b399bdbe457013bc0d02d5e71b54436378a520c78ab8a58b69b1c94fcbbec86e95039af0893ebbf6b2bcb4deb2f12acca3c9453eb96b6bc6bf9f8da624fde6fad6369052ac590e77af4945771f8816260c92c1add8f6aef1699f0f35ce2bd9ea478ddacad0ead45b94dda6c735e65ed0de6929dffa8e559dffb)
(br 170
(br 146
(pk 8 28 0x29ba88a69091fd321db31b81a4541b16f12089ac2932ba8193f6ecd34783a0e01b79950982d791e77230353473753709844bdca5de90e6776e64ddbd853126e2aeef915a63b3cf5bb162386dac6911bd2290e7b5ac86ef0536f7532c10a48551f4fa11cd84c27fd5de9762dbe752edb337dbb77d6e8362d827bfc994f12211450cca9545da1c237bccab4bd1391fa43b9791e78e0eec39f574482dda3ec12b9bcaa95c715cbdf5b76f3c7ad0d733bccd6d9b766f7b15d2a86170d7279e3b96b97918c84e4fdb32d7a67f23c730fda5944e47a290a8481adcf4c73bc77ab96bd3788efb72bfb45771b040ee8ad58e633980f1e01e91053f04f7e4df62d06d312f5eb5f296eeffd)
(pk 8 32 0x774e0a3dd1d25a5785ff4bc5185269c737cf6dceb922c1f190c9162e018e9765aed72d687176fd85cc6b94bdd75acb59c46374aa3c0f942ff6bc12d646aed06324d93f37cce82399bef15cbf6b5b044c372beefa96a4323fd1a707b41133ad64f120f7d6ea34b165d87e131bae463099c248d2fe2690f93d5fc2e9848bb59d4c964f1c63fc8f5e387c07531ed8f52af5db9a7fa2301cf77622c26d303a080e25fd69504f73ea5dad666b1f2415be9bf495efb861e8f920bf2e1bbe9562c4e699b84e542693c50add642426fc9edbcd28fcd96b27d1e88b1d6b6aba90e1d69a096b7b3384fb75aeef))
(pk 8 23 0xde7792e6f09f9b4b7b77a38dfcd8fbc771de4f4d7d9054d5623a32ebfdf9592b8ac778f69520bf29f44f590cc8d47d2442bc78df764a94dbc26dbb5cadd5cef46241d894bcde1941173f59f0572137ac3a4fda68f5ae0725419de95319cc7316d3ad9b69a9ac936ff19a599b79315d9c8247d466cce56fc89e4ab7379de53fd8275912d1c27911cf9cf5b9f1cd26663f51e383bf856d3438e6b469038dfc4248755a7d63ade9e756f0968eea27816a615ac88b4c75acf8eec17fd9a445893d666e19c3e76ec475b99c451ae19b897d4b55c47111f69646120b866777a1)))))))
(br 157
(br 161
(pk 9 33 0xd830e63120bfd3a6f974ab2791d8b7b344ab335b1d9a7a48a230308e6ce773d6e08e4347199ee27bd7d932ad185ec41bdf0c79e83d506b2093a6e9f6d69c88c21fe7d4516ee89bd309ad80d9b1d87b6ecfabad2ae38d153939bf29d1d9beb5eee0b8c5291b44f0d642a9d1db4aee036e9ccba6eb4ae4aeab33156b72f4b0669684d256115ba55258301ccff4ab2357792da676e6cbf9148e97aeee1cb88421317e90a80a1107423701dcf209aa8e7d4ee2caab72e95c272296cf63df9ac76212b3fc4c0f9b5c262784e7b2bc1e9b48f60af75dc139ef2e6f87c62cc59b23557793be2b8273bf8caaf66f9749457dd698b6c63dddc11ded5d2a550392bb50c840bc0d77954c60a4a4226f4ce79eedd835c885d70310958ef5591456675c80c856d2efa59b1d9e52ebb0ed4e845bbe7d35edd7b5ba72fc914d110eee5d0f6ef4fa5d22dada601a278357b4e5a6457af7e5c32e89cdf2a84d6c06d2424a3b4bb37fb)
(br 146
(br 165
(pk 7 24 0x43a5c8c23db7cd1135a74963614bd6dd3c96cdd5a33642277f3dc7be3825665445b49e41a11e739e2689edc0fcb69aed1d89cdd890c6274db734e3884896674e190fce3cf5b84bd9c313c96068ecbb390892f741384bb496569716c4cf712c9af6f23b5ef36ae52715)
(br 191
(pk 6 24 0x1312455b575ae7bac5722b4eea9de1d25b76c75b91f06b5d93ae4562f082efd33d7e22bcb9a69ac13dc268f5ac521b9dffa47f3669e92e908ec06dd)
(br 162
(pk 7 20 0x7b5913d6b9364b345a6b722a0c4512d6b129790e5f298d4b2735a6034f44f2dc74dc1e9bd906f343f25b048dce38b5e3766ffa0eae8458ca09748626ae2b8aeefc72d617addfbcb2f28fa0cdf638f7b5494ef2aca9e23d8f1371ea7d5af55939351e730fc8d6befa55c363bf79e55c521de96058af6b112a85269182b4dee73b062a088353506f107)
(pk 9 30 0x16803ab0c80c26d38f258576b434f6b29ac75739e068f5a28e647929c13edbfb369a2711e875a47eaacf8b768abb56e01956f14245158ec8845159fe27231e24d5b721bf42900d7482bda7ac2b13a585d4a8921a56fd7685221b7fde249a28865457bb37764ab9aae3fdfadd96e7122abbf24add69e53b71c252bb2544bf23fbb567c5be4a48a3adde5d90a894916ee3ccb3562653bdcc0a77ca9e23b0306ab26f8db2e1161358a2aa4ccba279e7d82b4b4c79e94848f77bb4aa9500fc4438ee97044035745b4bb457ca8a990e71e953bfa27692e8b6597873454a97484aaf3c4eb72dcdf8f83477915fa436cd6eed4d5947c3f799788524409c257776c736d269de8f4176827f4136e7ed957168526da0d4458220e3974e14b3552a2a47d88ef36bd9e8f6f710f391aae476b737d65e2f283))))
(br 126
(br 125
(pk 8 26 0x579eabfa3a443c7fbc426d2a8c5a1439965e210315e290fb36a1ad30189ef634b5c4ec074337c3d9703ed54bd644f0eeae869d13ac294babc8659030f52f626ea1a8477771be21578afdd097b62bb7436d962c6c2ca1a1833ae7ef3dcd92e0ad0890f4da13954f6c59ba44df419ba97031095f1ae1eb5e62f36660bb38d5acbf79281caa335b01b4d75887a8342cdb5c456c73116d2f096980c56426933b5884ae21aae24af0eae4669782b36f26506cfb19867726792646d219e08363a7588c45096b550505ba4e4990a0a918ccdf255609d61b5d8ab2e4aef)
(pk 9 33 0x1e4493d20a4166d688a5e0a791f79748c9ae719dc24dc0bfbc84f15b8522f3d43408f19bad8b6862d9887b10845ecdc717ef4a9ea73ce2ded1ec9e415593cc180feeacb872e04ce436e2c6d5c5a3c98c62119759573f28463dd1086aaf01462bbaba548cdf116e9bb2e49312279550642066a9986e189f615a1aeb293d2092786d5c75df26668a8bb1055d77653dcb81d33424aef16c256b8357e40642333bcb979b59644a9eb36660fba2ff6e906b63bed6f126c94c60957d881ecb87c1b4f4769ba6d3d04f390d643a43d148bb971045e434344f5725ed741977578f29715ac5f913caaca139b07d9eabbbc071ddbac75ae5d9548d2a1e90fdb0f736833c95e666e9de362bad8174f4da970bdfbc82c9c4f0d90cf2ae42835896c123d21691982a5dde0dabcb20b2a6919b368a968df1c756bc1))
(br 121
(pk 9 33 0x3d0150a5295ad771dacb86d309abbf209068c51f4b9e49a423b3ca2aaf0187a12ef37c3d019be972e8af926b5a0cf2fd592b22bda2daee1f01c48b04ba4513d5c217ad5c8a644ab62535151d8c57707aaf2e1ebc8255e62ff5067b83e22a27ed0ef3d1895edf459db6b097fbb53a14a6b48357e52e73c565d04b7c622dddc2daba69cf57824afa62bcaf646f87cb276270fdb227114222cef09acad71d9753a2b6907f167b80c6cfd04c84f41fc76e8c5aad5c6922ef7eb74075b638ef7b86fda2dcd07c123d970dcefb5934ee0632e4b8de9bb8bb76a0d35e7297703e2ef2b760d540b0a9e90dfb64f722d9395ab80c037787bf912ebbd97ac063615c24d98c9e92b419ee2babc62646aeef68127afd052ebb48b7911577b1c06bb8f44f596f827160d86e27b8612b7673bd155b086560fc24b6868eda6b74eb167ac6d5c1eabee80c574e9895e0dc19118f77557b23)
(br 176
(pk 9 37 0xae33796a81fc588857a41264735d2190e018ca57bb652e92937cb9bcd63f8bebb6aac8aae19b9d958b95588d2232ab27d819a5de675b89316f219a1bf6693ca1a575bb663ceed564399dfb5d9e8d2f5adcc67912c18a9a452199886c15b7625153389e1b3bff42b9d3168a8fef17ed3a0fb9c452ff09ee3cddc138ccae09de788abc77c11c5bcf535847ed85204995b66dd96bc58b75d5cf4af6980fde6c8c9b162e33fe51518956694799ec81d37f40ad5cbb19892bc13bb7e56efda2a148c42f1a8652d6ccf5f6cf3dfb6ec5b2af358fe457389699be4297e87c224f1e4af5d01c7a0349346a137ec7f70c3588a1803e192ae6e77e86b13cd169add0e15ce8665a950a48b739e78d9ee1110e7b77ff16ef22b06a14b762780cf74e9648b160977c187312c121cbb23d1f2d3165ae75710f82550564a43bc5156ed6e95125ba4f4362d7791e147319fd9facb06097b862133a6504f386d8e0a1f1cccec7698ad0d5aeaf1fa2b3db36d4bd725a241ee5d28333460b74abc1aaac95aa7b95436c5b2ee85dd36b)
(pk 8 31 0x16c567e8906625776996dfa5aef0ae255e2e8184428e63dcc4af2dc48da0759ce6c5a3d6ed2972dc8757ab9775b8cc0ed337d14112bc529722fec18b384aded734dbaf5e6c369e86d5dbd7bae0f8ec35acab89e3ec07cae43bec895e9d0527577770c9dc32bad341bf477de7a834b8915e12f22bc7b125d7b813ddc6c43e2ce1824cd187a0f4ceee627e4df18a0dd713cf7228dac5b7594273c977365615e2bc62dd588d9e4b71fbb09b8b02c2f45486171d8cc1f2b11387a42b46b21ecba74df25f74942b7b66d060dbdc224f0304b9cb4f634992acf4867ec89192ddc627941b36aa5588daffc778acafc1))))))
(br 174
(pk 0 0 0x0)
(br 161
(br 144
(br 184
(pk 6 22 0x2285d5da7b1d9bed27522c0742d2fd026931b9dee1990afe73a37f88428c5a12bfb6dcd6fd0a48dfe0ad52c6179acf3dfbda5eb37caf526138ed28865d3a57)
(br 196
(pk 7 25 0x1f603255e89e9cbf202a574275c9eb11d8077add8cc0d23972e883c5a49bdc2be2ce6c1232e8c40efc8dc66de21452537d09c2792e86ee17d332203235ca4984f3e4fabcc58467c94b9acaf3dc8e749fed3d87d9285ee35e912e5188ff49cb2a49a557a2776b7cf084c2ed24bdf48c3e75506ed22c64271db86e77ad8e453df5)
(br 185
(pk 8 29 0x2f44e42010f0e057382e710915f535390ed54438e369960c42af2e9ec8a5aeb77a0e7ba7413813f5259f636888aa841d2e834e819a5cfaabb95c2d0df2e6635f49645fa9a3ee5e3e45b3a5b4e71613d75dab92758b6f8b5ff205d51a651f735d4e7ba24bdd8df3edfaea00e92d5b95cba4de2d1a01dd89e7c7ad72ddcd005772dbc349a7c96075cbaeb457224ff44a4ff4aa45469b8419142f7bde15b915ca541c8feb11bba8229b19b9d2e02bd1468bde47d6211f982635d9a4c8e4c4c9ab74f8dcd3d127d2cc1f58e4c9a315b95caf7848a4b5ae137b27e8d718f63f769162fa08433e5ef55b8b6725b3dc37022bf841b5f73ac75dd063b2aba209ccbd6e722a3)
(br 179
(pk 4 8 0xe322c4e035dc84fdcf97aaad5)
(br 229
(pk 8 32 0x70f178b4aa79d60a0935d80e1a8c5e5f0b76334e57d2bcc5a35029a553abd92c8e0cba6f8041a9e78e7c3117fa9ed52337d2a01f5974038b3ecaf253b0cb16332d2e92c8cdf1b92ce862bd211f7aaf71c3317b9ada42f21537def359541aa74067b97509b49a0153fab9c8dfefd4e8da75d5e27316eab63d784e06ee37c57911cdfa048ddb3e2d2c4fd5f42f1db8d39398be4dab77f37f5b17c8dd5e46115efb1cda216cd1b4ef942c603bac39cfea8960ff499866137b86c0377134eb1b84c140bdafe20d5c98110a57537d3a5b5dcbb8e09895c5a9e94028a3b29e077e8edcf8e11d53a3fbc4bda9c9061263b6a9d6e65d2c56c022704c3538dbe01579625af6113d87e5a662bc33d7fc5ca570daa03368f77701dee8b)
(pk 8 32 0x8b0a790bfda48c152917aca4b63dcd5359e7883438b3acfb1c76b72bcfb06a072d70c1a89ac7dbf5eb9131ef4282ad20a3ad5534433e1ac8cdf768855e451d9ec4a038f0e2f9f5efe2acf9bf899fe6626bada21dd167849f9a7b7f828cd947763109ef04f04098b00a5c70bf815b00c071dda506cac702131889ef57725cc598b0f7f0ef53eb7035091a1848544235b1cea0318b4a0d47bd8f7a9a9c91c193e2722aee5b3dfef3dc4f916318fb9fc584ec7973aa326d64c9cea88dd40d13c06ba926b7768cb8b3ec271f29c9748e0c47770440d776f9ee5b1d914f66d09a5502832bd7d1b42aafe326848346ca3df7a7baee70805ed8ed518b9e4fa6864458fc9fd20a46be8127cdac73dc9f2f44c8ae197406ea3e5c2a3de4ad542316541))))))
(br 132
(br 158
(pk 7 25 0x4741908add405ba3737404d7e91915ee5956a315f536ed635cb5371dc3f0af48d7b4937ad58af15b74061a25cad06c580909926b04e7ad59476b932b9b1cc6ff1bbf7dae27c97b5bde635cb49be3766b1cf55f39f90ffa43f35e312bbf7b04cc030ca145de879f3e475d2d93e65dd33a9e6545a697f23bfcc5bc838d2ca475f53939a5c85ce069969e672e5e5fe0feb)
(pk 9 21 0x2ebf798bb7085e7a9163c8bbd5bc033c88d5d2eddadce6e1991ad4f1927ef47645b55a64279072f51ceabd5b27ed71c7bb18adc420f0612f3e4bf80e0d2e9425a7b4cb6b75e98b7916daeef2f43b70c7db076f978e22d73c4b4f15a753ed33047133bfd6a45a1aafba3cb7c034de5ed262545cbdce03bf2ff4d73c76465aeb6d302691bab7d2de0379776e4b5fe31f38e7b49a5cd18ddd25a7931b9c8dbb7091b79146f95a49b8657253bad316a101d6cd7a0df6655c84dbee7ce4c21bb67dceb900edeb9d2d33b8b12b39bbcdd2b8fcbd235c87ebebd637ce6dde916839c6debf80e8b331a6044d8377ae5a44f1b4ea84ae00decfa3b04ef29d159a45b9f774691b6f4b9239a79e5ea1349f2e18dd1ab5c9d17fdd5a13c092bd4eab73e25695ef4e80908efeb2613bc98749988edd18bd7ba9e4aef5a0c840437325b1db7ecc2e3933872933727ee339969c762f0ba28d3493549909927eb90fedee3c10c9c437384eb78436735fcef96711ffdce4bd72660eaf))
(br 162
(br 229
(pk 9 35 0x2520c6d579bc143f5ad0c21ac27bd469558ec588eba951077bd62a26c6218c1a3088c2d127c22a8eab7b4f8c42eafb26037060d89c35bd64a0a6f9558b7b319bd6b63a54ba68f7c2f51ddee77ef0bdeb3ecd10da558eb59be746f4517aef3851add81fb16eadd85e55dfec41c8281d2af598b6fe186662e7ffc4a7b09deb15f06e622a7cba83b708e3be6c18350dad6c74a9549a14de130d6e72f514c72286b2f7d6732541f52f7160412dea7d82bdec7578cc2e9d099d716389cf74dd19905bb25bb9ba65830cc091874c36ea9063877ac709bd9a24375435aab72eb4d3add10429bac621fac9a0e3da39d5ccddff7b841b160fc670c0364fa9d4df9f3744cbd42a199ec8b069eb09c5b811c42643bd16cf86d5e6ebdc456ea7c5e3773ed32bd184ddbb87be34eb168312a6d2a4613ddd5debb)
(br 240
(br 53
(pk 8 25 0xdfc673739a7f8c57fac267acf91f73957455aa688ef415880d074a80ddd81ab16d522ad6837ad2906ea0d5bb2322b16042baddd05727bdddc3de2c573bd6e1d1fde9b15f712e2178659ac6ef185feb7dba9a295fd8fc81a42a1acc64a472bbda54270ae8c28acf835f51d65204ebc303509babfe74e35b86b208da9f18ed6dd96f1515f868a6e2fde2fac5296ec2f2181c77bac94f500c54c6dd136960c06bab7de8f62bbbdee27ead77014e5bb4abd6dd3dbfc430733)
(pk 9 27 0x37f13c8ac59ee834a8ebfd9c2c739b767ec39bd935def589b578cf8cc6ae4bc5757f51de630d76b17a57755f5bb836386b4a4f73452ab59887b5ad3a0d4bd2827abd8b9f25e83dd1bb6b25d506657ba8c6f5cedd93e0d63bd62bbd8e76e6eadf54bd6e9cc8a7bc331ef757ae742306de252bbf29c9ceee5e9158b034f3d394aaddd4b5a6a35fec5a556e82738889b672d199f97304f4dbc233348d71ae7860c8e13b1cf3ded2a2791482d7babbcab3bf762bfac069afc9c5efe44f344ba2245071ecda5e8bd312badc4e336309e5dbb826dd51af7cbbdcef5ebba1a637fc54bddd0bdea755addebb8c6c986f1522a5044bd7e50c33150dbba457b2936f188efb598b77c0aee06abb91564d2898afaa8b1295c26d53981c35939bb826de5ef39ba1a8268e09d77b715734e61ac6d03929bb6e13738511ce1ba89e479a5ef383520dcc1b6f44f4ab1daf6ec09edd28f6261b5be1acd109f775adaaef2ee4e58b197ed6b3c9ba83543086bbd022f7767c4be7cef6edaa4add237fb9e7661))
(pk 8 27 0x162252af57138f6e69546b76451999cb445157e4bb2f55efd87dfce52632679a5271a8d7db96e6635e45730ceededd52aef0ae8e0d466fda542e453170663739cdc2a3de0bdf6d59d04e41abad63de9d22b540a5f34e5447b7468cc31dd84597bbc3bded0617b98b26c709ded1aba85cd5d331a2a8bf358f6c706afc8cd3a953630bbeee0cd6f6ef3448ace89efde956998c8ab75dd2906eaaa11e744445ed05ffcb5cd6ab173e6a8c4f706afdaee27a54aa3370fd662dfb70cae3d935685398cc9b3e26da6c7ba22ba85e5e8cc14bed5cf72bdeb418c4f5e577b0c4f78afaa19b9c7bdeb9d2f4086d62c2f1886b6edeb6abd79ccf741ee9390528a83b715c63776f)))
(br 165
(br 126
(pk 7 23 0x3a9d6f4c71b54f5582ee97ade5e9d6d75ba552f9f3acbb9cf206d9fef9e1862d306a2edddec37e7efa4e9be3d91694b89e42eaef0691b904bac14b8da86bd62743d5ba77ab8edef0f6b571af518e74d3d2e7199f679e8a9be75c9dd715c88ddbdddc22bba50c5745d1977df939a741ab877227972233f9b084f2debbb4cef4626dd4140ed25d4e8f24b9b06a6f3cf47)
(br 120
(pk 8 29 0x7b028293f2ed1a37073bef7dae8a83dee80839de8ae934d265ae8d721ec0862b9dd4580569ba6ea3817073bd72f7f358f67dd58036bb789a3b13d5645c34ac1d812eae465eb22cde5a2b9709dab6cc86c1bd2bafa3265f7bae43774db4ddb970c2e1add4b902ddcf88e11e7d2e7b9ba0ef5a2a7ba4c04de8d5ae4d45b18d22b4fcd3bc8ccc7b1bc0f388cde2ecee9f5b8ac754fa5436278129ef734435d2618318e75eb11f1c9cbad58bafb20f9c6d13956b5c0d230515a7c26dc7ba4fc145645464e7c279a9773a50c8f6e722e696b85233062a3ddbbe6b2ba5cddabd308c64dc65775c66175ccf8c9bd8e3b1b4ab7b886eafc9af25039bc2e5d1d8c51abd9d74c7be1bc864a7af4ddbcac40efc8f257312ae7cbd4725457a8cdcf9b)
(br 96
(pk 8 26 0x1bf0497851bc8a5d567193ede7b3849f4defb6ec3b4a177743bea03308648f56261c131c55683b732b0c84db39a4d20b76b546974770fdfb1b8acc7feef8768f3a1d89bab4a322bcd7f93a0d4acbda78965c6ea7c84b89bebeae88de79d4573b6ff391cc03936b71d9716e95aaee44acc2a6ebaa727b6f1f27af69af5df1ef0ec4d34df3dc5fe1a4bd742b4a37909c413d5fac39aec473715c2fc663072c11fd68761bd58acdfbb2725d1741a9da749b4117f18d062b498f58b6e52f00ef677d41a88865beefaee23b4d777ad773660a693477d52f016e999ba0ee74ca5dd721837819a2b75c15cd32731f6dec1a0359b4d570ef764fcb8c6974d1d1075a8117174298a80dbe87627d4028c33df2ac8def3a8084cef19888ac8d7766cfb00c54475de7)
(pk 9 27 0x2934575a09de48dcdda8f29f2bffa722d6f1e5d6253d90ae956265cdf43310a7f9392f39dcf21071cf3993ef23ba35bb3bc6e1f84c5b66bfc5a4c2ce77ad477cd09d58879c794abb04e976389ff0fe435bae759292ee6ff04d0b4c096a2b0982aac3f3ca098e0d4441d8c44c1d9b7a94f073cfdd4b8971d826f37577ad32309904cd63e7aa69ccf3d5dce189ed1525bb8b49445777784366b9cf7d5e15c91905152f7bbdee7529e2d9db5cef420152325399684dce410212bd790dbd5f6d7158e25709c854bb6e6d1500e26c120b764a73c64d72708eedfc27239d0b6d75d37c7b15bbc3b06935ee8e1d8b736832afeda540e66deeb5c8495e40edee142bdd02dae2ba2c9bc65edc8ae270fdce779bab4636ef0c4afc811ee5a864655906aef266e2b39035de8ae42f2dd5baee7b829020d4134e834eabae15013b06add3c86c2f15a0cdf63bf79754d6e1555add771b5bb2b8f273cdbd8f783b025d95c028e953366d06a835b9742bbca15dc4ede6411dd7ba5a326069bee739dee46bb92b4c312b4b84e5df36fb))))
(br 126
(pk 7 27 0x1d5a4665edda729f229f69d1d92f229c4d2065f56b797a5c9d5e55ccf563786a6ec9790dec18ae77b4954fb92620c0d797b10a50f32f7f87e5aeb95c062577a2c62de74c73bb9a7747b0df3ed33da356e86cef33223c97ade5d435ce9d53ca7ca47b4a7d9e79d74c8a1ad772f40c799f4b835cd8e12f5bc94cfb36df0ccbd66c5a94f69cad7d5d73edba467f)
(br 120
(pk 7 24 0x64ded7be6937c22f91609de59556ef87f2f5ee83b529322d8ceafc8342b452f65cab3887afabdf9cca4bc1d697a4b15231bbc663374369b46fec03bdc17dee1494ea8b7eddf23025a9d6ac1befb740ebe8b9076333014fb5d57)
(pk 9 28 0x5a8cd340bce7841d93bc96b74b597833076f0f36b7d195e53e571bef4e7b75747933a099b4a39e071e4cf9b7b3746e83997cdb589f8def2e7199ccbd7bbf6ff4e48a047b554eb28356ec8ad329ef603ab5dd76d0953fd5bc8f873e43f02b5c577ed291d6f4f206bf684e67b06abb9fbdd97883eaf587b77daef713af6bd3dcfb69aee035db48a5eee91a8d60d7361ab9b22a0fa8891b16027aed706a66dee763afe48c0d5dc067362c8a2bddb54d6420d4ac6aa12540e5c4a978cd9fef40d117fb116cdbd9d5cc41025c96e5252562e6f406bb86b011d907752e220e375ee7bc4a9eb42032286b27dc741f5231e4acae9762d74251598c772922d7a5e86a4622f1deb6ec829a1c6d7652eb7c588f72d2bd5904978381482e1cbd468be7f2c776b901f28298a8f28fab7992f5ba43df015ee752f50b76de32b8d7d0fd1ab5b5d499989cf5733aa7ff25de5c973995e747bff7ec5eaea7dd5ba757b3ac933ab7cac3dcf665d706a97115dcb5c93006f7ba3df563769e3dead724e5bc6fe38df79e0d44423ce25e465f36254e49cfe40e9)))))))
(br 133
(br 107
(pk 8 26 0x2e34fdaf0da1f0946dd5f40aaffa7e9d9a674fd3ef34ae8d21f971083a2a211701d06024ffa96c53fc52e7d8c995d7a4a2b2d993d9164bb6609ff5a5770ed5c67e19baea2597325ef21f0832dea652669e1bbc77c548f4592e450412f234896ea7cf23b5ef169129ae47db5ffa9185443374cae67464e9a70996eac4ba42574fa228b374ef2b25e21cd13f468a89bbaeabea74c8ad644dab8b6e497ae4b44fe9648b2fe1fa931f78455de2b68e1c22c449168a96d4fbc24d915cb275947cd8ea797796c7de530db74332e9f33656478dd5c972bfdb5922a4f089186dd10bbc5f92dacb744fbb908332f218dc0e6bd64cde93c96ae51c7588fd12b9f6413c85c671f4b)
(br 95
(pk 8 22 0x13c1b89e6f13a38c4640f90b9e0ac1b27a38911631230ac8fe093b4b87ec9d5c7d91a6213dbc3702cfe5a147b7e52e5db86f087724c9ae78deb5c3b458acc867f41c0f918f14b3377104b5c6c4f052f642458fcde90ef1176d1bb5d1c1ba796be3862ae04693b55bd62389c237a02d1617769691f5719e6c2d47234f8c9bbfa33b906e140ebbb365dad466f20392e5df7d9388faba18cc3f82c0c277ec497022396f8c57ea232dfd1893e5b72238a60668ae4118bc896d229cbe6ddf628d1ef2ed5646038936cdeb0bc31a6b0c562a7efe5afc603ad79487e58b8cb449c678d3f48ae2d075fc31791634d6dfd4f18a3e3bbd6dd3caf71c7fff1be414fbab36972d1163a5)
(pk 8 24 0x84211b13ac94f37814e93a5615fac0a46dec27ad804be6f5a638774a78fbc578e008dddc125abd6feab7858f9b3f413cd2392d0d66cbb3ad4ca4cfd55ad73edbd9b9f3c929fa95c677ec5565ac9c36ea8e232b124d1d08eb211892b8738c53217592c548a8cca73e23a7d37a3e7d8ac36ab2ac9fed2785c85a44668fd4fdd16382b4b4d154fa3088b7e96b4dc88ef219cdc8cb466f082a2a8f88f624a313ca59498627b37c56531dc6e1fd36eb1fa9aebef831b57471c8c239ef2820dfbe4dba2791ecc4070a55999d4466ebb37f8a8bb4ae1778057b01ca3908f90931bfbef21d3e1b20d26a79b8878faf48f9996ae1cf583093f104c51aae3cbf48c972eff)))
(pk 8 28 0x14c245627ac8530106a3afd615f3a14ba725de914c3eed0ad151710e9884f72e8529c8094dd42e364556cd32221dbedd3d833d56e3b37c5619dd108394c449dbb9a4082bf529af4b42e64473670dd46c7d81cb7421f0e7b2221b6e9590d1db7d6e1179ea790e09d5c48eaf706d5d6ffc02ed3bc456edd095dd29357bcacdf3966c84246d77de9486cfb26cf3c4db702c9b1b7f266b0e9f9e18256eb20d44e07da4b6e64344645fecd88cadd5be2181f69b7a7934059b4a2d0896d346dff2360c540eaec2444f3c1a92adceb3991bfd9d1a4fab73bdd4ba1b454859b4d539f))))))
(br 153
(br 111
(br 96
(pk 8 26 0x444109c6d62cba3b824edcac8d9b2380cb459b8c65b31baf49b2a9d5cc7a19915b98c752bfd8e342d7b1ebde82115b9087de20411421202e18ba43172316f546856ea26e34b467b8824cfd85d568dd9bacea464f1df26cdd1c231e2d63086c6b74157827def2d42c75214142c2eca5a333ae3f761d63c7f7ec861d0ccf48f4178812ea75576b0368af2b75208e69413e98933abf637ca093b58e60739ae8f6ab766ed8d8b022417b1dc8c273d0b89e5ac5b4c126048eddad6034798d66f13c383fb4d0ad6c30f6476992a56041ca355638a3c7f00a092b767dbb6229a4373b2852552d47814e476094766ce70347c6d7ef20b767da7494f6d36881dc4a1a056495bb7ef3d9f6431ead65d53)
(br 78
(pk 8 23 0x1081cd5e24d28b6d63b6c6413d69a3c67171e52c3fad43a22337ed6c4a599040c555305c083f759b8ad9f6e352846cb54aa116969d422bcad943a0342c7a4d5ac5b6725b9c9a3f16c88af26c745fd5438ea80c49bc473ad92c7115b444b2dbb61db3d021365799afa8bb2b25b7147bc6f42ff6ea66e046abcdd6cc66da9d228fed310b9b766bc772dcf6a62b3c80d285c66c316cc9df6c1dad966e331a396bb21ada735569d7385c712105ccd95061d13)
(br 170
(pk 6 20 0x17f19232cdfb0af2246956ecb3dc4eb1e2e8d5b9665577cb64d888df9ce33d0eee3cd844f0e39a348d9b4ab76ed9a2f108a083a757313)
(br 60
(pk 7 29 0x33b4c964b33f571adc249aa139fae223a8351c8c671177cecdc4964764dc674ea43a68faf55e279b8aa83e031e86e1ed092d5ed31cd6c9d6b01896f21baa8afea198748bab15e797089623b88d9a107d57fb16efdabcb373bacea4bcd89319b8f090791a0965a21ebb60e6b74ab44a8dbb110dd5466036186422279190a553073619913)
(pk 9 32 0x256e3fb024e612d55e461d3726aad1a33634786e2ed29e1c5da3dce46ed8b637eb857a51292f71261d36ed8b15a7259bd05ddb2ceaad69d3b8b4ce248f410498b7bb53daa555ba52ca7346905d70b661b57396e7346336185afdad98c8c5b319e5b3328f2dc881f6b15e735fc49b558e94bc51a75966634785caafd8ccf0e16c4f7c2347756985e7414a7233789668f974aa9d3b6560b8cd34ce770ee96413be319911231bb0f8c371e7710f212258ff53aeab76f1422bfbe0cbc88a6c12c58ec8eb32f49574eb3a618bc469cd6e46225babde2843e1865aad84f50eb6655998980c73258e63ba3a7485294685e4db2330920a3c1f5300bad09877a91c96af4ab7659e6c7912d6cb4599da52951d5e4b6647f6ec660e88abc3319236cc2476d6ad476c8b98b58ce38f06eaf7ecc68f2a94c3e47a0bbef3d)))))
(br 95
(pk 8 24 0x25ad683ea259b86e8e0189692c2af1021d2f48eeaef12d08b5a38486fbb3bdcef58f65676c2e3be3eb327218cf9e4ac6966054d7a421bcaf52874477792c3d166042eb2124b5e9de6e23a98861da30e9e42eb794cb49a74dec74e5e2eb92dbb47095e974a66da4ab52bc2e79cdb541700bf54f1aa7a85666bc4d62cd2735776951efa86eaf11ef4475b2994d6f2239e5f3c952bd2c7916657a3e6ce39656e2c13452a8f8742b94babbdd6045395787fddad6d517c07a44bef4af779a7c43bceef26edda8e1dd0b4a3bd161dc2bd246b3077ceda974154e4257aea8dd394978885c227a833c92feb9b07b9b4b03e12a66a87a073aa974a8f94695e2bdf3d82b56992bc7491653425b41)
(br 87
(br 223
(pk 8 25 0x3717c8ec17ed7a279cc05595f68fa757a1ba3a5dfa65eaef11cf2662d8a4cb2917694958b7eb0ed9768e04059e41f66c1dd1ef445eb098ef371717596b2d67347d209b483e031a238dd5e2dcdea601adc56d3778e61b86eb62f9d7179ae76d25aa2bb72ecde9477abc3eedde477e6c3739b4c776e2d25d9db66d7ae3960bf6330185fd4231a1ed4c3e14c93a52335ad8b6aba9d85e97019e457eb618dc5de3a0b696bbf107a77b4c7c91d6435852cd9752dfbdaa23cb96b3bc48e67de900c9e7ead60422af5983b6432eddefdef58935e83e948edacd498c357a345f41)
(br 215
(pk 8 24 0x40242ab7396c477b166ef2abc5d5d61bbc99c1f9cd2c2399de92e4e4b0f0ee62784b5f56c8844498b6ce5baa8ee9a11d223bac565a810ce71422dbc9df78a45b9b92cce85a315635fb11cef330887d363169414bd8e7eb1ee1a5b8b5cd72d226b24e7934a457d473233b34c68ccaabd3a819eb9716dbceb9b10bf5e42f618631377d3b644fc997c631d690c385a307c2f167828d41)
(pk 9 29 0x558f6b59194c535534fae9252dfac9d012380c8a562a87804af9279182f2966960a0882ef08866759db7799c4b63231de8220a103f04255b13328952cee11d292fb009147fcd8126670e8ccef7d8eed33ca6808af3c80a116ca426654bc56b9014a426d20f8fe9aed8e69a335d995d64612a19225e6c578051d9ac4b2f8e6e3966ceb17c520f6458d05660b80ba8880caa792db3677fec3cc93792fef2aa5cbb379e406cd92c7d97c2f07deb618c327924bb02c262fe51861786f27a83d4b49cc5b36d9889549602a05b285e3162f9764b77dec31ea3e17b1d2eef7ac2f9988ec8484e5230d25eb24e178ef24ad99ee2275de551868c1f1e81649ff624ec63bccd9dec30bddb3f43d26d2caf7308baaad35049abcbe4deb2b5848f748af022bc08b0cf0eab1b848f43c381654bdccbb0bc0b418e6332f941918f5567d96d65342db0d5e1797624cc62d4ee3ed0617b0ddb1de37dc432ab034358ec4f4d5658e2abec0b0a51f11f023349ce392bc24d1f859db04995e125c506f598de2eb4709b0985d5e11465e1c12661bb6058eed22f85e6741bd)))
(pk 8 19 0x24abd869515e960f329988ad5bb0cd2ac62d586ed88cef7316c960b38e43361fe8551204b51981617ae534ddcabd64abb68f8ef4a8e4a9cd6b116ed64c64b02d9b0994cef2f982c602952bc4cc10c6855fa45b07e852d3918da754f5aa8a7abd294ae6dfb1f9e0649a602ef1da96859edfaea42b21fb9c66f21996b49d2dd8af3cbed1896dda723edded242a621008ed8499ee966cef4b99b7903d6c3bed69a8e238cc4ccda0acd2c8caa5326bbc63472db1d6b1a5de33ca25bc9b8a52c315e6e049ca8cd24c30f0c32dbf4247aef752edf931866614b8e526d5665404bb31a682994bc4aa79692bc66b520eec6ecaf18f36ebc248c0b7e9272ed252beb0ccb561a3e05a57f77aeb))))
(br 157
(br 111
(br 162
(pk 8 23 0x31c939c816339d9f3c9413a1a1996d58743f4b0ce1fd5cfa16a587e225db5b2897292dc962938c361b8a7c452614247657baeca2bd7ffd822c60a824fcfd92cf1319ba7d27e8603b560a79378466ca36e723fd06c4c57ac81e66ca3f9884fdd8631e10e09e725bea93514a75eb654a49cb4463c6054fc75ee2254312feb761319b0c5fc1fb8d8c293dce30a31fe815cc3a46029bb0c5bcd224d332d6268f47)
(br 144
(pk 7 22 0xe6b52d4987457dba6a3da43245958768fdd8240c4b4123f9c5d1b0f65c4bb19ba6534c580c4e2b38d16479bddce77b9fb461065d8631b76dc4f71b9879413c4acb75960c193ede9dd739ee1f8c99ba7ac589e15b0c86b9c6d258167ba3f861589c241fd97b)
(br 180
(pk 8 23 0xf44bc58ce8da50871220312c7a637d8142f410ae722cf5c8c9e2fe038f21c9675904f4b3390524e68887970b895adc3d377eb71470d87a2382c23a42e1eb485c64ab3b0bf867ac1705c6a1e5ec4f2e884f4770bf18e63bb24e59b0f46e571e23fd578d12596e871da5c3623fd4e7c4792591fb262b59fa790cb3bdcd318c8829766bc4769ef8cc8f1704e26191f92eca8c47a15a0899e70ac13ad65aca444799316cdceb70663d6e06971b12ee775e732786e1163417e810463c96cafd4a8851efd3d3dcf26547bb)
(pk 9 25 0x6332f225a6a2237335d392d61a6885186c7b2373bdc56334798bfd128111d91ecbb10e5d8656bae4684465d98de4126057bc795fcf592ccc79030082958e65a7d84984da404fe3381b82a7d4e92b4b662f4224ff621e5c5ef32a16a90e02c67908d5ec0476b0a521490ecab782ad517a08ebc312b8f03d1e0a9766f7623dc6272588bf619cbb9dbb052d9c8057b8fbf78b8bc42f53d390a5aa02a1dcc97035b8f6dda72f16aadfbef15c4dc3d8284d8d0463ca6ec2f01adc08f6668e7a1bb3d139ee9ab74376e2ddbd9bb33b18c68b230280a1fc7d1bbb2ed1c4721c827d8f7dddb91e5d8bc10429df19b2646108b19e84d6e796ed0847d231878dc37b7056e918cdcffa0988a933d70c2bdd88efb690d67b88eddcea0cf2272369b745dad738ce723c9fa325621814e45c6ef496adc2b6773ae9a56e5dcc99d3575c944302d323111b19c441be72783382c2916cd8ca345abb3ac6637230e87e3ca19285200b227cf339b9e5ce46432d19a5c5e46af78f63d38874666296af))))
(br 191
(br 162
(pk 8 21 0x33b28cf242eed5ac66f12d6b5ce29337228f05e8b23e46ca926058cb9dfaef027b58dc625aedce6fd6cc9f9699c29ba18a53da50bc46150655a0893976926ef2ac67fa71c153ddcfe6b277163bd0e21d8b6e964f4d3a4a8e5862509c4155a74764f7af2bd666a2d6ef05478e88a228f32a311dadda49ce65ae712558fcfab64ed36ea74ab1257b9b2956861ceac3ce108cc64849cdc29948291b47b4121f1635e0b6b4b10424b9adc2a2d6448749afa732bdce02322609837f59c71e2189910795e5d176c8456bb70ccf6c30bf8bde232e71ba3d28292d6241622d2f35eed19b9d6b0fd2c22618976b0a07e50f6c35ac8cb464df29ab26b881649d1f05e95de32cdfd47)
(pk 8 31 0x2b09c0a74b29d4723faa4a1366cb2bad32ca592d1c9f8961ee33388a9eb75db464f26310a40409cb44b79e1923bd8f6ba09d9c56af16808dd1cc35c36abc49426c5a7509de450223372e36aa598d6e7bb763b2084fec84b5785ef6325d3ddeb5ac86968887e43bb471de8cb77af9c59416acb84f4504eca2b6cff4779896b1ccc446472b5b9694fdd994271d4b866b778b67fa05e13e567328b82399225d83d82ddbb415fa46825bf381122eb0c1182f5b8ee8ee749078902433dc965d0a495653a06dd12fa4765db2b55564349321cf6222e89e13208ef8625a3014eddc3f6c89518ad2ebbabc063de2c439772b6198b458af09c62d52284d652f352ef9443ba1f))
(br 103
(br 118
(pk 7 24 0x7b4198aae0cf6b6eb92e5f20c5e55f7c6ab8e6ab72297682a84bbe6d86386648fb40b3c8f6b7592ecf25a869e8089624761e91e474814a59868e16ded2e210e98849e4045c6183e3d354f277aac248d647a9606259de6191c9efd04ed3319e52906e292ed252c5da3a72af)
(br 106
(pk 0 0 0x0)
(br 100
(pk 7 20 0x1a49f4bb39acbb015ac456e2f9e50fe7a5c76ed25e3cf6ed76b588a3b8c4b1939a5c5c691707bc2ab6fe2f988441e17c5dc6d2eb97f66d56476eb0c429730c640460aed1ea4d1c45723103f56c2a2130d143247fd1cc731369a76cbbe31890696786d6c31ede4b28e2ee3e11d760b1767afd5b)
(br 190
(pk 9 27 0xd300d1f66e1ad626cc64432bef12fd2965adb3e33c25d9b8be786fa21187a45c4bd09865d85de13c33447fd09ab12c64d3b33f68f18910930d054ac2217df2f0f91d3a12fd39e4f097b0c8e4b7db187a42e8f5acef0ef3e10186199d33493c7bafbfb6930fcf083747872444b4717dda2591c7e01a9661b4bb405fa0f9184ace3238bf061166aec9ae7b1c862255bb1b83c887b8b07cbb6e9ccc300d3d30e5e848a18cb87a213230c3e4fe69df025b26bc2f8735e2f8487e5b77d1ca79b8a1a315bacb7561501d27efab0f4ec9a8e0fe5c8a619592ed22b5590a74d2249e55b491ff44b16d86d28f89fdb7bc413d590907cbb229e5c64fdbb5acba85fa591290e5e13b6374b9de1d77dc6dd913caad2c0f48a6afd421ea0eccd2c72111260e2458611049988ef3c9152ec9d352095b8dfa3f3cd67325ad844823b2d8112cbde9a64d2bb17c6e5ef121264d5b04fe87e4530d1cd2424530d341f16d2dc61fbf4e784993c2b1266ac32588fa404c7212627f686b8dd578f564b2248a259fbd14cd6b60222fd67)
(pk 7 21 0x92fbc638eeead1d2e389cf487b6442624d45c438b15e4f00c08976b0390250990ca38dc4b2ffc6258b8af2787a1e44ce13c06b2b762c8a23b76b96cd354962d64f4227115ee611315accf3a01238f7b4c58651ff44b190b8c556675b0c53f2692c3e20d15da2b4bb367b96e06423de744bb59e48ec3)))))
(br 87
(br 223
(pk 8 26 0x3b4232e5b419064f0743e20e93dc4e734d739e47da32d2ee82d53989e3b2e8b76b259ee0315a5c370fb489dba70dde7966d86027618f5773c904ef37186774b81f15e93044d760c89c08f2627a52f1739eeb2d34ea5cf2022b231efe83bc5f31849a0adc0a8dc772de0a8825ad567945914b7eb3dd64ab5a923ecb4fbc311e96cb5184cda7ee71f675e923123acc3233165627a6add591f67aa4c4b1e9f78084dfa660a5eb328b2dc7ac8fb5a24e7b756e25998b7270f4ee25f696f8e9a2d968836e2b4bb4c06d23bdac9a337b8f15b73048434122735ac08bbe723d6b2d4d593ed8e2b1dc26cd80dbb063ec8a12f2fd20d868e2086ed2ab2d22af)
(br 215
(pk 9 30 0xdf27a3fb7426848e25dac3204476bcca5c4761adf0e467b89e0eb8ffacfdedc5eb5ad2466a4c8c938b885e054ef24e5478911fb475cbca4651fcf4eb4b608be84f722bb48c939de25473444f0b536ca3f9146e697b68f189de241ea39d88f2e188ef17a3e3b4b8d62d654b88eef9d66b0445a1ca399cd78dc62460f19dd6b600dfde7a793dcb6211225e2c128a1e9589e0977919e227a0d8e3b233873dd2f4ea3d1df625e7a75a0d6b2feefbdfb3dc5b7da3d2e278c44bbbae84d9bb290a68ac477b918cd2efddb818a192470f5ccb6970e8be278ac263747bf62911d97f42fa4422ef2ebe1c4de0849a2c2f3e7bb5a4221112c1093189f3c2fa4c1366e44be60bdc2fe51fc8d04110742284dab2dd3d18bc273c8d1e60a096c267b87c62c84c5a67b70c8eb705e9f48e2f99cf35ad235b738623723a5e6a214efe89774972b0ce6cf2c3)
(pk 8 27 0x63e7924711991c9f9ee5bca5fc4f2ec252967bad62b731227eebc731309e124576a747a17a5db88c435bf5a48777b362d78e670917c5c44f5b8ac1ecd85a62b71166b4919b18f6c8a8dfb1767357a3e3e1f78f5a6c9f8bcce9a368ad777316d772597c66ca0c4f6488ef70f51896f23f7a58ac7aed6921c8db886b7e84915de2dd8d255e1f7c791f9b8fb05fb1765b377d84423c3a26cd9eec61263f8ee5d83c2f17da48c6776e3e77b2b05042dc7cef1b8873bc8e67609e8c6cd96c6e7798bf4af23e31258930634a63ec145a092f23bf795d612b1d6e09494b237686b0f44f1f41a5c4dabc124f1b84c067b976412d87cc3)))
(br 161
(pk 0 0 0x0)
(br 63
(pk 6 14 0x35e46fb7e8c4eb9dc866307b1c85bb4d2323e4bf6657784e3e098a5d60a43b9decd816672be3e238792d6e0f936bb)
(pk 9 27 0x868ef85cec7b647d244d2af2e9a4ef9a199de5da9e9484c3d57a19643e73b36321d310439e95fa54f13dce5b92652ee011b4ca9ae7a05ad657e9229e4d2661d254f74308a39a42e265da1348085c3f2d84976e73cbb5721d199dffa098b61d0744bf3c8976820d631a5266415dc62fd2bd341f46874d3265c1d0992c5d92ddecdb38c7fb11c4bc4ef63e93bcacbb1dfbb3d10d6c8f9bb2b199685c25af105f64eda97178824baecee093bc9e6ec83fa4b87c22af23e62690591f01ad65b1aa3dc7cb6479a2faad0525ce60ad70e1177dce3ba69698eb590c26412fe1717c45bbd53f5e4af420be8257d3588275d2e332d0e4ef098162fbaf139d2159aa9d6ec1f3767a7d935047f13f48740b0cddf1f0631f130610651c125f769a576695d0bcfb5dc2e3ad5e31cd8de3c5d016128924812bf4bb4bf8e1d2c63a12385e4bce4a462ef0972aee3e0cdd73917c8fad05b2be3dfb498f8ef4b7d8334b23879046e8c328c5089e13d2b0976672366cb61f8887482470326ed5113d129bb018acf5da6bc085f1ba089518860d6b3c89e47c82af0f45ae1c061718e6c3d027d9b871303b6159705a6e8eb71e29)))))))
(br 193
(pk 0 0 0x0)
(br 161
(br 144
(br 103
(pk 9 24 0xe30b50b5b4abd5a8853f2e5327d0fc373532da75d49b1060ceac5a5c73259f5a8e3499eb57b54032e96dd58b2ade8bf95eb473192f9d52e53dd90685917cd61e2996dbb11abf4cc5a5c870daddaa2fa7229b980cf73173827912e9ee41cf9ce73fad078b3662717b3fd4ac12cfbbb2d5ca5217adc9f2b0c97c32af73f698b10886f4a4eee1de7c27a9cb8e62f0ad364b94edc735a0797cafd23d6bd1adc2a9f5da39b76179744f7ef09b1623a619215dd5e2bd2831bd15cf89742ed4fadc952f10f0fa98b2f67caa73739160c4fcb93aaf22aee0300c8a0c4e5b9754c7879d8b22bfc6d13d3e17209ee22b64bc8360997698caf259fe44bde7327e3088183c5d750ffab2e117fa9ad9a8759147b8bafb351da643c5a139ee5b1f81e1dc99925f9f492f193ac9f56d7d26a2eed1684ef0a58855f3093088ab6e71db480c4c5a63973cd07e73a59c61d26bce7bb5c34d2dbbc3c3425d0914279a9eebb9cf76a68afe1958b7b37b)
(pk 9 26 0xda364f8948726a2f4fc5f10aa163c189fbd93ed16920dd613f839d05ffbc43db892410bd397acc65d83ceb398dcb89a906b636323b4e9a74c8432564fc6a8d7ac9abdb9c8b70c7757827f258ee6178b89052921d1a4b8acf6458fe8d4e96c1fbb13f9f45fd510e26cfb4cf73d92b9d5e6e1767dbcc4af7ea750622d317dd415f2672b6752bd938943dbc9b34de8940c5b08e4faa15fa4e746f705eb718bd2e69d2bd098239ad1b86d39018be13aee5794cee3da164386cde2e74a16bb94cb6e626cdc53178567b57cd272bd5ba28f589c856e417529cb8e64fc4a299d65b5ca0c8c879cb5648ed97c4aaf5a8a62f26c8b1a0bdfbd295b9f62f866b839ca345dcb9042d08deb9a35350e5efe80f9ad2fd6cc44b44e23531cf10f6e26c5f732bd1a972094dbc9cbb413a37e92746b16ca573fc61ce9f80c8b7a9f0ccbcb62fa356e2750adc064457cb9bc4c9f188b706c58adfa9737b4add541cdbb4a84d59709cba033dc73bb8e6b616d2abc465a4b15e9a44773de7c57a164d79d95b3370dcb44aaf458767bb864fbd4ba9d2bcb65a73c4a96d9bd87be913ff))
(br 162
(br 103
(br 60
(pk 8 20 0x5fc5a49eeed6eddfb5468f68a57ad69c9bc328376ad66f31c8bef0a34afe30784517fc5f1863bb469f3d8cd338f9d8b754bc260bcfbc39388c0d3766f2292f4c5f1afb518c3c42a9d2a853773162622f6b8702f5dd1564d8d77575c13c6a8681a139f431eec7f08c69ee2f9184d6b2bcecd30c54c3f0999c8305f4c456fe7107cf8b12dd6f798b1186118c174bd2ad1682e236bba1116f848e7ce30a41f0b73)
(br 87
(pk 8 21 0x1713cf472aa55989de259a8296f232edcf4998c95065571ca161bb71cc5e7397c17c5e26c6c624bc52467b97655f585f411685ae68a7b9762abbc7784ef3c1fcd3bfce86b8e4c631439e18d3d609343b9cf72ed6ffe3d677bf79542f17eadda224b0c8bfce8d12db91949a09fbcaa43a356fffaa57864b57326d345fdf26078720fe6a39905bcf7698e6231a0fcb4be8e1f657862ef02a07fac5f33581f1ad310e4ade29cd4324b5a26afe3fbc21721c4b0f37a349268fa82f26b07ce2689327da4cb447e75ac5f37ae9246ec71887eeaeb91413cf80550ee7698b7742e1fcbf563da0ce41babc4d57bf6049abfbe76e7242dcec63b61e2bd36b5876de316a8638b2a8be5acde3b45bd)
(pk 8 24 0x672d73af494f93319de9aff46adcbdfeb0cbfd93a0cce5a3b4d18c5d5e4d4bea3f68653e82f5637e2fae69a31ed8b55b9ce71725b05762396f3496ebcbc984effd8870ccc205e7fb5468be7c982e1f87b4d820bd1ae6f3fc5286104e7c9846dcc3686b0ba6ae70984e76e9a7c7bdea390ab9aaf31cbc2be9fbb72adde7317c97f5cab467c3f3bb4e7179c8bd82a1b7adce8a1617bab2ae0d8e39ad7ac7cfbd76893abc14a99267262eee757853e4b76cd4ab3dcf6bd4e79c0f978ef18d8b0ccd833cf18f9c737b8e6af5e866724b768e7fe41eecbd2fcc263a287b099199209565f15f7a76f392c1f21e45176f31)))
(br 111
(pk 7 27 0x19ae72bfa542d295e89fdc53ae718add292fe777abbb4c4f2eb8c36758ff345fedcbd3693f10652311171b393dc0f2d1ff1d5e1b9fb3e9ca356b43b5414c769d5b9a257916bfa1635eb46243ad529230ff8e95cc7ea1ccc4aaa1af31d8ceda5dd8f72931918e51df6c1c8c44f3dd96696b3313)
(br 87
(pk 8 22 0x578c692f58ff392284988e79ae4121e724562c1289366bb7372f4fc9abd1841babc6392363f266ed784a67297d78312291cb8b855ebdb8a6c57f0c85b996b1fd7a04f6e6e09e6b9cb56a7bbf7aa136379f79baa8bd42c4e7adec1397debcb7d55ad35378bc732ff1a33754d9f63ecd14baacd6dd42c31331b4825513eee9ed0e4dbb9d51ca757a04ef69ca388d354c3daef57ce14e0ff48a1f76e439397b4e95417ebc37782731a48da31a9bf48ae18cd944786bc27376968ef3edd4de5790e15e9cc18db9394cbdbb69f0eb5fa23ed14daa9668448c835bd708bd7179f)
(pk 8 27 0x27d3f3d8c928be1895594af7788ede316554e5fbd3f0bc7f1de27eaf9f7ac33130e25f0f376c59b83117b763321caa57bd606125239b513ed3655ab76ed2eb546626b4fc21d28ec4e09cdcaa179dffa27e77f38dda7e0bdde2fbf40f461451821e36ad692472cafd9767ef75c4c612abd7f2f45220b440f9c877a165da57320edcc12ddfbcbb779996a0f09319976fdb05250b3f6bfa35d609e97d61d51c9cd6e1783919d26f5b050e9b7ec667324e5da341c90ef59be5fafde18b45821d7177a52e8ec4ac6858c1778bc4a29458b79273111997a579889349ee2179ef3526aaa3d95e7362d34877397d4722399130da9f77c9fb59eed542d352a8664aac57a52f524c92940f8597643bbc3bd9ac8719bd7fa27294873b0c5820e4958d3f1b))))
(br 177
(br 126
(pk 8 24 0x7589f98dcdbb27cbe31fa999a4e34b3913f45bae719b93aef2d4ef378be4fcce33cd87110b1603bd2238d8ccdb8d4997c5aed5de708ef374b9c724a7bad6e4131f76498d38d9c75bd113851acd99ea8e32fa35aa3b97b6a77a321bc6661a3e693108fc5eb7def2f69e7ae24bd576a211c7d65a9499971af7cc21c53f0eddea4cb9565deb95644973875a88abc923c8664f575d64c454fcd97bca4dc73546c705d2f2bc32956146a9c8e20e246ef9f6039abc8bb7717737ce1367f7187e0331adc24dbb4b8643964e76c5f75d68dea6146311039468fe14bdebdcd94c473eb58cffcc5a6aab1b)
(br 198
(pk 8 31 0xb40641ebaf7bf6219794c957701ad47e7e2e5c32eb0ccc25de1a1b1551cae41ba7977e7d262c8a1b255dcf71917006d229fecc8cdcffe38cc5f5c35a1affd33e1effe1b27ee334cfa193910cd4f65626a2bd2999d3a9ee69cd53d3fda4f90e6f64ffa35427d2555ba3594b49432a63317c57f3a7d2f3aad636078ad2e6ee6a2fb9fb44be91934a9b9fc2450528303d4c36cae6719d686190d95e834d7be3dd7bc56fda7e6a97bcf3a0c95ff9a465fffa8c036725ab986cf60af16320373bac2bed27e15e839ab163321b486e74ed451284e554d5ad3e2efd7d849caf22939ff0e4e357b3562d6b15ede0306ff3c6f432343c57f694f2162d6b41bae6f21ae5a4c60f02a297dfa6e2bc5f14d2a2cea697b2d5cbb5064a65c7bc931f9c325f19914df9b)
(br 191
(pk 5 14 0x66ef456034e5eb5dc8a4a22531051bf5067b)
(pk 9 32 0x4d4b74e4f6766a93938c66131274fea8522e778f24296dc4e6dffc93bb00cf3eb2dcb5d21c8cd72db939cb5cf1d727e2bff37a5e0e4e7a182b73c6e3369bd0f6e7fe78e74dab22c56cd84c8a73854e44dab09a7e27ec675ee4799a8f6e7b278696a9a8c790c9ffb3879ab6934adfae69cd91bc23c9548c958e86bd7cd0e7de958f3a64d79c8ad7a0c3cde93e8e6de472795790a0c766f2f7d64733512c69cf2907677ff1e78c2bd284e7b39a69574e35019aa87125e7763c8f3bb49cc59a71ae915e26778f253c9f852e324e37b4dcc6b9b3fc06476e4533637615f9ebd17de4e6459c9bb1e476af22d94def59ed3906713bd8ddcd5e4790f23935527356723db9817739042b7995739b2f47bd3d31a843eabbdee6409decf2054afdf6f5066c9aa6ec980c53973ec66b94be351490c5659341a5c064d5ed24f3c42b5c5ad77a4bf68fb69b70ce4e0197a2b7f80c8355325ea1929deb59bdda8c5a9de179d77a3e4fb2539c7b9962dec5ecba35acd36f76adf56744abd5ac568333639e85ec8a7ac0c8806039e3c6a9a994225bbb36451f6073a9fef8847fb993aef71c954ebce1b53b663691b89d4921ddeeb34a7cccb5970bf395b95e6ffd))))
(br 111
(pk 8 23 0x32f75b99cb44f21bba77cc6dd39ee75d19364e2ea39a4890553a84ddeb87ba0e6aefb2775d565a239b076efce8b887867938f746d66cc9cfd726e9338656ae1c34794190f6e330679cb534320d691d854c29a8d22d6b0d198e25ad266ce6790dad5ce959b7b70d7a332d27eb73dc870d9dd580539fef321b66c0d1ce2f1afaf0c7eb276f4875b9286c3cd5e6ccdb48ac87471383b324734bddbaba16e6d6e5d8cdcee78f213a3521c365d02bdd1f507627239d5eeef88975774316b4cf9eb6e9764649c86225a384dd63114a330ff3e962d235b9d53e94d9eefe86e49c956e6ef7c3f4d13)
(br 103
(pk 9 25 0x21a4a42649782f727326c8271d58972f509e5f3ce6dd0d9ee5da7267a82f41abb90aed3e17e36ea9e737c98c138ccf6a39772211ccaf4f2429f4639acfdaf7905561b5bbac66fb42fdf1efb50642469f48f1a85e2792bae9f77deb77ef6eac2a4fcba1fb76cbb8dfbc94266494dba7c8610322f1ac353e4a4213bd1b8e6b0cdc88d45d68bbeb82fce4bae493b8c95ce7939daf53b7bf3087b69ca9e2751d35337d50c29f5d06a6127edcbd7592fbb11f664bc8eb44fcd5ceb746a7d7ac959bed00a949bac95ce73b516f2f2dfb4e6b168b977221c39ce7d53dc65d0badf7748f60ca7eb54e4c60f71842650d6984cced32e4e5cfa87b8352f4ba31ef6e4a19bb82f3e0b81a75b05bb7848246f2690999cb494f2762373f68bdb5dd25ddbdf2ee9713c8d9b22712d5296ecde3690a7da64385e225d4ebd6dd39873bb90a5e9f5ce93ac14d3cd28e4fb772e1b46c3f9e6f427e0f6937f50bd2e03ef4b5cc8e37c14b)
(pk 8 24 0x46527df12a2cebce15f0c66b5a77c97d62d67209a4ccd22e377bffa224b9de14b358edc31199049bc98e12663476e93e8444464eee90f7cea2e23da82f69411f64fce4a6b94bac4e50efde47275de632d504477fe312bf7fac25f3687fd8ba7e8f32528c79b1999b6e9d9185e2266e74ed4ebbd3f24bd6779285e96079bd3e3b7e85e79e471764b2ea51e64a5c17bbc5dd22ec2c6e1d713cbf4bb33b4c4ecda5c6673253f67c47dd25c5c478f06f4473ac4c69fef1fbf8ef4cde0bbe26b3ecdae8ba4bceb86566fe4b9b5ec9ffd01cf54b08f9b4a25ddc6c2517124e778ddc728612090e758cc7b368829fdd5de72fd84e535139efc6bbbf63b216e9ec45298684c969db7))))))
(br 137
(pk 9 27 0xe72d2e4bead73935cde55bfd8c2f39d3f468b91627c5e1615a7fc22ddd698f2e73cf5cbb47a434a4bbd89bff7a064290c2f75174209bac8ccd90a6b75774bc0524de75156648c1b43ff3784b85bd70aae53a7909a13d13c19ff5d1650e7c0aef464054f2ca113c9f13a5cff4391639a537f5173a864b4942fff0ca3122193099b0b386411d99fb70da233d2b25c3e2d83e4f16e36231ecf4ac0f93da615f84b94b347db7913a82f53c2766cf22e5a4bb8814f46e4cf0e5b0910b21b867b679edc438b9ade735c679a6382a7521a7e19fa9fbd3ea1a850e16fa80b364d66d9e72756e2426d77dffe5ef1c85aa3431f00a6a6a17096eb4c1f15ecc05910ab22561793f3784d378c174d27fac4fc5596f53aaea5c7a1d10ee82766468f9ec9711593c919eb3d2b0c985c42df3c44714c264b22286110582474431f674e43ae2e1dea9d1e88e6c320f90cf3c7a43b6622943d21231f6f36ffe093a7287ff2d8168f9a2c17693d1b8e2ca10d9ffdb87b64ad2f1dae5c34f84d4affc04de441ed91949378ee42037a4fad0afa813656e7ff5c706d1e9)
(br 111
(pk 8 26 0x15642cee8f320a177847702dd7593af6cc3263858498d7a3c2e0f1c5b302eaf483fe9a4c0ae110d16693323d2c32ce3484a72cd88ed29ca50fbcc442f21f90b6f907e4305fd635a3bf0b0fcbd49cb5c346198abfb63b339c206127263f93030abbe3af0fc156e32ef9c2126bf895f644efa16d735cefa1ba8c52ee19e49fa7c4d6253fda8c609b218cb4f5114f91becc56ab0ad3cdfc621266ccc33a6b18eebd2fe949d82516fd218ebc3c233e46d2a4c63858327df126eb)
(br 103
(pk 8 27 0xd2608dd1c823b1fc31321761fcca59369a3b269768efd559d43ae3e8494f593c2205a388ffa313bc5dc7a08e1c4b7588e1ae465b1cd67bbf4774dafaf088e228217c102e0b8f0155aa4982b53709b38712647a7e0f5d8bb97bd25d7a15c7c8c8fda8f7c31bbde3ac4b639794f8f5a3c8f90e9f4a64b8e4bf86d762ed3f0791e7b5e97f059c2276df59b8961d98c6c63470ba7d28896e3dce4363e424c1ebd758f2ebcdc49cbd729378f95eb8e41e07bbcebce15a81637413b493a41eb50b80abd602dde6f313dc983dd2c9d7a477e866691a3d7d413c935d63725c13c27eb187b7d4f91ddf2ec2eab276d5712add786c9f871b5067069e310c5de18bca6e931a4c9ccbf5d70b86c9f8976a6bd569b4e57d4b8848ebb1366202da5de0dc7a4ad)
(br 95
(pk 8 25 0xef2587afd2598e529e52e3bd0dfabd3db4a342f27e859de0613ecde951c5ca33ecc44af9e46baf3be84b546ae50b526ea5a466e062b913a528d6e8dc2937f7c94fb9f0dc4fcfbc96b93c8362f8252682a7dba8498dcd10a49fac2a794ba9e43eb348f71f3f9826bc621755877efbd660e6cefe92ec778fb45b87049da8bb1f8668d42cfe4e4ddd623e5b1c4a4d1815993d46e92d4187beea193123e8c2c13f4c13712976efaccd2723886d6426d4b518a3ec13d34e6cec70e3e64f826f7ad1a3b971de12f09761fbc93e8d630dcfd7784b368b094ddf9e02a314b93a218c809eb272d98e1617469141)
(pk 8 29 0xf3d91c9270fd394d0d916f0baa520fe16eb03d041b322ed2cc1a7982e12d251a24d9fa691a50f0b0fc3f9975ae4b9338f9a568969f949a537b19fa232d198c4f6a78952c6c84f9e0611d78270e4e43e485fd8c9f89f83f109108dc918cb1c77cd0ce72198febb53e3eeb04ad13f4a8e25ae5e47798c135a9e77b4e0ba95c4633129e0f14a5270eeb10ebb3f4c1429c9e59b922ed28c63627e1360f0b93f759df82239e57641250da580bbecde9490704184759043631558dd9490466c66f75f7a08b492ae4f31f238d1df2e11f474fbb4b647c1bbd4fadd4f9e97a31a785b437937cbabbce10bdeb0724a3b4bda85268e47226ed57ab71b230b8616b498da4e7d89452259ca9eefae41e4df59e4e1c7f37)))))))))))
(br 111
(br 175
(br 141
(br 161
(br 124
(pk 8 25 0xa7cb8d0c9fc6e46daba20a3b2db8e4ed95cc91a1f744572c295c72639c9c2b89dda914a79716d1c860549dec2356f27e72352564c861702cb61dbb61f828b6a79a37ca59323bc2dd21bd15e013b70e19490503fe6061915f2fa49773ce8b62d9da5c62a97e535253bdf26a9c70934ede554a552646bcde179ae177443f3f98f2a0933c3962709db971c38a0a73baccb7a1fd7a8710c3cb38a9d5961f83ff52bfcc0ae12f55c19eadb02c54b1f583fca2bd151890eef8ff246fb280e90cb3956d28623efcb27ab4946a3f83e5b9d32cd73)
(br 166
(pk 7 29 0xca2d65572c44a3b87f28bfc69a2571053a3e6b4830241eccca1a8af54e19fc575f26ea12c6d46e64f242d76e5c3e5c370e4b8095fbe07c0cfd2292927abc9c233b5437cabb92ed15e9b938a81e577580d3acd4b8e1531fd7a2dab8aed29bfa38e6b6d34e522a8b115dc708876fe94cbaa8d588775a5f2571fd6af30f8b6ce02cbbadcdf7)
(br 187
(br 179
(pk 6 15 0x2ddd39955a647228651ba738e43eea4e0fb54371fbf2e3a7242e4ad9663750fbb31f1422734203)
(br 59
(pk 8 27 0x38e516d610a47d4ed75263f8a68742c63f3abcc76abd8b61e2ee2c5477658c56af58763fb2e9bf657b74f93cf77cba8ab9c062bc7c834dd1b6ec42f60db76d11748aa601e929cf3b301a8a9e47e3c8af5db0805eb215af8a0782b76923b919df470db7c9cd29ad9908fa1cb6b08b89962b76553a90f8e2d8dba23bb55fa5787c69ca3bba2c51ef2d97f549eb0f9969301c90bcb559af69b552e551260728af18456d189dff3235a8af42fa2c50a3f8db02fed9c058f8fe8773)
(pk 8 25 0xd4370a0dc1f1a3103dfb010a03d50cf444d3c3c2c3c382e56c6115e4fcf791a9ae0f0e1fbb0dfcecf2787368dd4b9e1d093a7ef57ee058a80aca7877302b2d56fb888ee59b76e8b666ab9a2add37f1b87ed99ccaa0b951fa901e794e81af871c54eea7337f0a78747e48feb5248ecee70e5b5df4551b4e22aa71ff50efb30efcc5bbb29d96d794e5b10e6428a73e4dc43865b6a70683b3d9fda6e65887fea538547ce752045db1dbfca69189a17a9ccedce2b579a629cc9dfec06a766d8e2fd974d790dfb3a01d253a7405a487146ec77d542c7f690516d9ae4577caf34c55fb329b906760179e1fc71be347a8b527398c5fb34d5e5d2c9b2c05f763bd8da4500d5b5304f752b937b5b7dc8a762b24818b4e73add1b)))
(pk 9 29 0xf3455628d7ecf202a45b150b0071cce4fcb683469e5d47742cc76da9c1f98b8f1502c90287e513ab6793aa3abca929e75a21150ae8e5371d4019182996ed9475c54b4e61f7ef18817f72e4fcba5b47c023fac2831c4d103e14e6b6977e8e27669ee9083f85bb9eb4a8340ff7c7acef4824e2a65c5255c39960f97c8fec53b62b753ad0b18a55e71f3740f4d650aa94bfec05eaf22d80a3e70e830c853ceec6dc6e3803e65bb9770af792e775937dcb5e6834953029c6b1469520b971cfdb2c546ec57488f9fda21fe740fe2ab6962d2b4cb1b02af9a72161db69189e7b71339cd15ca79ada65c6b15bbc7d51e463e58a9baa8d2db0edbb0d90ee88a6730d742c85f9aefcf07b75eb3bf1f01fefe91a7bf1a370e6626d9749383ee1c758d1ea06699d16ce64390b751a76c0d419b65347deb18ad0f95dc6e4236a5c06f242d1ad25ad52e8f7a9c1f1cf1c2aa8f58a63115b7506ea793e6c4d1b5c696defe06f8e9d699890abed471ad79b9c6e63e291f8d6ed2e9f506fd9bba4fdabcb357))))
(br 164
(br 124
(pk 7 24 0xc32ba955ef0f7c2551589f355480dec33938f7568d4452eeebaeb2fb8d22b4957e586ce6a6fa2aebad54eb2dd3d5b82aa728f673189a72a4bef1f193b7c326efb95d0c57afff200f84ba7872c92b11b95f2ac98dab278669ed86ebfeb99d6c46e91f71e8aaadf79d)
(br 166
(pk 7 21 0xdd8f5d1eafdfbdb8addf67ef5422b4d1012cbca35e6169df3d03728fe02dd65b99a7c49d8f8223dcb4e656ada9a45a7aae194b6dd0bfdbc51a2eab846a4959716bf6737db3f92eeb37fb123cafe62bda87c535a77f697548c41aad5f717)
(br 102
(pk 6 18 0x5f95dfb49454b56b82a17fb4d3cb270bd524222cb468ce50dc36a6067f6e8a167586d255654573fbcca98f)
(br 194
(pk 8 16 0x65464a9f97effd8fce3abc435d0d9bfa48c6d48f29bf69539f89e98f96088fbcbdf14d191e7f2f7ad3bed7be1cce114d03d6966215ca3bbbe5f0e67435b01729f61b7894d6ad123c3e4ba0b95f746aad972e348e2f311a98a645be3d558b623d2b5939fb670f7befbce88f5b03d95680b5799c7123cfe977dc5c456a16bf65914cb731b9391beaafdef5e55df966c7ca8d045d77d9974a168d6e96c7814fe47a32346c5a6ff1f79da8448fee1f)
(pk 9 33 0x3292a65e3994cb34293f54fec7b5fc3c3b2b1eac8418b999d6eeb9b68090a74db118f873cab6898489cce21b3cd5e75bc40f4d571ce3c730523011dcb66707aad8e3d31fcc361db516352389d6025fc3642c28c4b33c95d1ee108ff6574795eb5328eb2cce6efb836b98355b1d94c85ba2b0190d7e3fa73fb16e3aa52e638dcb4fb3d493ad6a8d12e7a367ec088c1ee507b74e6974699dbb0e9096995a9a4090a9272d96f961ad5c922dfecfb2b8e265732d188ac06a98f98e6898eb6d512757f1366925716a8d68b72d93bee63adce85fc45e6e100ea87a5fc64d1373ae2a2d16ce99ce67ee6a5c85f71715ccbfb31c36572cd9569d6dd85a3fe39c29ae8ad4e643e616e6474dcb52ba31cc75fee2a190eaac0ff342d152d4686d6a370a3b6f31ba2a1bfb87c977955)))))
(br 157
(br 137
(pk 7 26 0xd545dfceb2a9edba830db713540c04dfcfe3e4cac8bab43d1b8e28957255bfb712ba72d30db75f721590f870db8f539692db4e3cb453a09495b2164aaf00897b2e8ac46fbf92897547c9a31525c5b9201e96ab714e4846e4fe3c5700e4bec4ad5a9)
(pk 9 30 0xdd1b164973d3c8af1b926ac7879fa048f5b401469361e556ad89a212529559626b6eb713c95ee1a711863e23c04d15892925b7ab94121b4211e358fe18904993d65b15342bd6a125fee9a91413a61ba504b2b14e1252fe7876e86409247abf4d5b168ddf3c02f4973a1c24cb55e5b6289048d97f4fc0f0e80a9362632a3cc8748605a9d7c8466e26db963c0f3ef24f199474dc4b67d8ecb45c48994dcdc55c4dc57c9f3ce35fd8a41add2e069a2dd024dd90bef8f499c99634fb86e8d093526ca0f8f42cf9eb6846a950fec988ec96c1fad8f5599d354ed24d92a3776ae2b807b49c6105f7c648b0b993ad7dc8d132daae1d84df70b87435cf31efb6b10cb8dc22ba51fa92173c8c879c27cf2541a35628fa2a2a03e3c85f7188126c154e553f81b9e836d9649eac9c7afc6d62ac9ed5d1558a0c84f21b030243d3be09e1abcc51ad351b4761dadc783da7e6ec565d539d7e260bd2abac5520a554543e24abb761c3bb469bb5b47f5af1ea905344aaeb))
(br 162
(br 137
(pk 6 24 0x5883f2ae52362b987a49c49b675bcc9a6e75dc224e7cf0f16abc79ad23025fc9cc91d44a729a655dd12c852fd397d9bfbca2a8f)
(br 146
(pk 8 24 0x16a6ee770cb58e5f263b843a3679454378f2d69c9a8f6396ada0ef98899641a50e8f414f613078104c27d3a3cfe47ba23fbec129ffcc44bfba2830d8ddaa017cd5e3731cac43cf38f935d676c6dbce2b2a2d4dced88835cfb799391bf7c1bf11fceb47a2aa631e54454e53ca5a8f15a9ca4b711b58e8f578dc26219914c08c50577d3ad322dc3c719099fcb259c725ca052fe44253fcab982727f5add8909a161d5359d6077171246329f8f23c7a441e892d09954951aeba54bfa9ad95b621cc7f3d311ce9e6a61fc26cb29f392a226e65d3826ca41c7cd57)
(pk 9 25 0x1f3abcdf9419ec6ccfeef91ef5fb5595690dce9a2271cbaf244393c35e38dc11dad88391b0febf8f2315684f2c0f46099b9948afc663c69e391bf2833846e2ac94d65a72c837bfa9826279541f3d94d06b70dca8e6a70998e8d4d6698d888a66e0db76ca8a96c90b68dca883698db2c26f0bf2c7659a63ac8e7d5a6a7230f83bd383725641eca95d54a074fe5b44f70d7a7b098dd3f4dc71f3fc4e137de79e4ac2c95bf62a48651aa7ca04addd81df3fd0b56b24af62a343a5b47f78889d65fe721108fbef14f8ae29f5a1e3dbf465c242e933f6d43db0f6cc2e7cf193fa9c70cd0ff1a14c750b370f61dcb011bbc466fcea5adf8987fc504d3ee1a165fc90793faa37468490b3843f078e92ae1d8b963cea122ae58b6fc0613732cf91ef34d134e44ac7c501fc7478dd34e1114390bb711ef9e85f887f9209f9fc24eeb5193ed6e2237248728caf1e2b31abf994b5340b677357)))
(br 172
(pk 6 21 0x834ab276cefc92c93c3749d1f214704a3d1c88fe27583be62d51dcd151fc4d6599710cf8edfb)
(br 160
(pk 8 34 0x169cd1b6aefa3e79ed54dc70b94fe607c783f92b2b71ea64cbb7549972e04bf9753e36817b2253d3ed2ea9195b9777f095bf814703d09ad4eaa3deb2c5025d54e3b55569a1405254fb7f39ac81b085af99f6474d71c8f170fe1e5d4fbbe97279646654c74794e848e6e6a965cc7a63feabc39c09fc0c92731ab4e8edb12b3ed354bc564cb731da28770cf982edb497e9d6370ef1e3981bbe21e724a31e8905cea7599064f9d94466732193d075d61bc78f939f7f0fc92b44837034332cfa9c559e91427f56fe943775c64e6434f928666a73a15035d9953ac6afc9744b4e84370dc0b652a93f25ea730cbad4f96356cb2cd5925a59dfc434e3b3286a8f03fb)
(pk 9 28 0x921fc3b6af5bf65ae75fa2a7e655fa2cca8ebfdcb8a78f2207d65a6fd71a5ceb8d18e5a7bfca3dfad306a8aa937451be69f17e5b6354fbf4b5cebf64e70e9fa5c748f8f877ce1cbc389ad3f1d0610dddf4a1bbb6255fcf3e31281e3a70e70ac9d6c73f9df71ee2076729724e26b6e38a3e7b17f6096e91e3fad56af7824cb9cce70e4a8d858b41d469ea3efd2fe9b0feb2bf01624d1a76f7635495b897c9183f7627e23dd9fdb31bbf6f3718679c27255c591dc9b0990f1d2a9a370db5433c2d5da41fcf9e887f4d715c88c72ba15ab84fb024db6919178dd6a954a23e165b72c85a37316a7a950c40ea172a057362a3e26ed51ef58911c753aa4f592ab51aa77e81ac50d6b513d28b51cd6dd59f0e76524da1b78e05731153a3674736a92b8439e3bd6e75af50f65c58da87a264a171283473b23c5cfa207b1ca68dd9ec91f6b5639ccc97b8a0cb86f17b5913daa43b1596e770a5c6c39894aa5e0c4796da9271cb5731167f0ff2a73f9a1073b26289bee1d468eb0f2cb851e2788e3a9c946fba6fe217bf891c7e71a71b84dfdd676c1d37049904e185bb3bed5384271f216329a5a7a4eee9c37ecf98a374a254da54c5735747)))))))
(br 153
(br 186
(br 179
(br 160
(pk 7 20 0x5a2ee64b1ea9c65fbdcebf6e259b70feaf1b62f3f66e2ff045ae70b338c1858e71a39db8659586923ef9c8d1545fb898a732a835a3c5e7f07e5a9b34d8a67f31cc57ee2f3374a1b8d7918f6c85e3a02f8fe5eec46a7479562f114c81e0659c115bcc1c5a7b88e81701f3ada24fbb3989)
(br 162
(pk 8 25 0x12eae581a65c7d69d61ff9d7a7b7ac387cb859969d6bdfb196e1c1afc642c5fe35bb12739c6ce6e5391a656b1311a32c5d5478fe658b68909abdbb1d3143b8217f7ec7f0d701aebd33a4a16afc56ed1a1e0ee7f06bbf7946a89876ab7e1e71a85e3b29bb2ae0bf61fcaa6bdd70baddeb7edcc0fd31cf14eb10a8fc1312ab1352896c9c791b24eba49b2cda25ac98749425d75f84ece4e12abc3dcd0e9fd4e85bf6ca79dbb762d09df936d671874dcfdde94e3f8ddd64c3253636c42b4eeb8a7b58925b272d68d71545c8d535d50ec090d3bc3)
(pk 9 23 0xebf6328c81925fc78ab8200e933f9906cba4040d7a3e48fa6b4f26a5c43b3d0bd6e673db9c6bcd0c2c56fe3736c8aab0bb1c6d4783febc26fd6a7e984dad34c2c8b7399c8fe5354da3b932b89c3b7f4eb27422354e0f8746ec16288535eb7332db81132745c506dc5a67d8da279748b07b2c76e71686b17a50dce68f62bcd560fd8b9639c196f6b6998f7ae7387018e6963d20efec8734a798bc9b22cf31d3ad2582bd122a8aab436023e4245a95bf874552517a9eb75fad67b5e8f7762185d5646a6cdb0798e44db38dda5ce219186c651ec1092f0ecb1d3491eb43a1b6e21ae211dcd248744cfd8dc255c417ac9b868614d564fb4e86d7a1dc52c87ab43d1325659b43b3044eec25479eb142433c6dd884741dfd8972dc384da4e693b15a6a8614e8dae156ed7e7b12713d357817c6b760df0c7caf45c4f61905f1baa6afaf235bb5e9ed4f9386dbf5ada6370995ec3)))
(br 187
(pk 8 22 0xb20d9067ca120e9edfd8e0ddac5a5c46e21e72d6a67b01ac5235d1aad726d6e2e2f594da673d5e1aab51cf45b3b16ba4a3e17fac0c839f0e73ffb18e13eb5b86fce3e492fdea927147a3b792bced96709553e6ee9e0ed6ec981c3b1b21169ec3b1b39ef581afb90a4e438d2f5ea8fc0d721e73a2f2593217cfa679a991a0600cc8ec3e53f28093a781a7f4690ef5ad71c4c103a16916d5efd994767b0f8841f0309264ec1f38746b1c93a99974ccaf2e6c3)
(br 203
(pk 9 36 0x6089538c8349643430ba29d57a9e7326dc34d038da42f48b554268446fad1c2bd0b744568f8da0d4d2aac91c6e03b5885ed7e23de8ec1f69964e712398996b4e23c1954c1fdad76a8febf1bad99607092deec5a80f822ddfc127f20eca1430a757a3b73c47227886b6a65910bce5182af2394d94aa7a11aa75fb7f693e5eb26c3a0f90f994f2113583dc2a27bf2389e4b47e85b2935135996e19fcce4627b994f2deec873483d1f07ec97f243f84d9471496083806ca921dda81a0fb4c26795acf3f5a9e736fe2f154dc6ec42a2f69acaab85417c683b7e591f90e53d357303a9965a54f58b287f1e5396c49e3c064385e3604927ef292c1f5398e479371ebee1313ca63691d3a8a00e8de8982075b7396d3857b6bbd65ae550f013c9d0e505e7f01dfb66b035cdc178115e5af5f7e43806160390eec07d0e90ed4cf2c3)
(br 211
(pk 7 22 0x2d3d8dacb2d7ef5af47f53c03ac8da6ad83ae1cb27639e52a8dfff6f2239e94d3e5907c7673daaab4d0dbeee884c6d01ed6471e94d1479650da7e48e60fecab508ed3e1221653279c507b4f0910e296d3fbb)
(br 227
(pk 9 32 0xd50bcdaa7b4ca69f3c836e529b9b0c46cf811165794cf23d2c616580b5568268e04d86d5b589ac32bc6e79298091d5665b588fab64c1780636843723fdc077589f01738f0e65bcb2409d5c7c071e67c9f9bc600feb73fd8b7371b4db00e7c877dc26e729afcaf2596c8e92d3646909e53c8fc7eedcdb21caf0bc7f03a48e791c2e3fb2995ee639e649226758e7aa9b3f64ff1beed31ead65fad94c875b908c365073ad1e1f91cfdd92bcf2d5b5cb55ac842f3f6f25789036531dfac2f47af48e6d97f3ac26f11ba35aa8f9942f47ce10fc8da4a6c321c7f2bc3c071e67c8eb2b5c9b093dd96b30c8e76d1e920753ce7e61ce616930c8496fba9d7e73d242d715b9e56ec7b3eb59965b011930bbee6da9c1cca6e1d898b59c732fefb8979824361e2ff291df72fed507bcd246e67042fee1bf602369f4796afce146a3f94cf27efca01031d)
(pk 8 25 0x1c041ef32dc103f82041c368d97ee11ef446e01858d5619c21ae13c5ac1f055ed22d8924cf803831e1fdbbc51eb02e78f11b0130d25bb7ad6e53420c3071beaaad6b8f48a428f1b43f89a7c24a670b87304b5abc7430f05e432e48644c96d2469fe8b8c6e8f7ac5b0b33b98e1cc329c0b484bcc7f29bd71a16393808938263d3bb584e0805cf216e279628863c3a0ddbafd1a0db87ca09bee9ac542d1e5a37738cd63ad28d6538747))))))
(br 96
(br 182
(pk 8 34 0xba30d3baaca79b0d1f9a90ed3494ebf63d58b1c5d4aaa2790bae30dfb4675c84ba0fdf81f85f35b5c0f9100838afc30c80accdb01c1f79e29a64eaba3856c51231f1436fdf88e15555e9ec0552123d6fe5852b1d4c1ee2d927404267c15c6b76bf47cddab966a953c12c5159e885943639e0f8e629d9bbf332fecf61d8b32b02538f1192729b6b14d6390acbc51ee191e035a1c78fbc40fab8ef14618c346e1fecc5122b959648d953515cf994d9cfaac7ac732acde77a4ebd8c36fe571123acb1c7aa6298e79d81731fb036b)
(br 61
(pk 8 20 0x4fa37316c9219d7d99ec44579e83c5be62bf2c7b65a7d6a2be5078af79ad269fd4e47e4a38739aa9c3a59b660f2bfec11730dd5d341e2bc900eaf73c570f8b7cd7bc5795d34fe2bff6641ed96389e2b6569a48337eb32a9d857d953013435d158ec251a83d575a852136494b12cd6a6a2781c453442a67b65b5ad4e63d0f86d34eb7e562474913c563715c7bfb0ad661d81c269a5a4763b4f7f2c4b5e3d382f0f4f81)
(pk 9 29 0x2fcae2d091c54e8e7b13d8e07ec87a04571e9d8057b6b15c87f62ea7cf61d13c762d3d0ef1c7f10f9a4bf63f382048fca092da72cc012cd7e7a6392390ab824844736a4e28128c5dc57380d39e642173a3accaaab115f8ae764d4ac215793c27e588ef6210f982609d811741957bcde20689dd81f2e80cfea86b81d03a659091e95c643b02caa6016a95caf5ac8e27996ba9f6ed864f83a8eb71b456bf2d1dea8c1638af54b4f45ae787a444f65ad7254f9ed5e8d43d076562826c72baf57ecb3d8edfb1ef894da6235d56991d86b33a0da7d06a554d435bf29a1307c76bf158267c07c4806b2b14483ef0b9dcf2988e716cd350e73a46389ec0d43f645d9a840354fa7b9d7e4293ed5e22552cacc76e75f8aca6c53d0851fec4207a125d179be51dd757bf6bf0d659a68ac1f1d94cc96a0eab92b1c4f21764f6532165b58217b239747673c273511e7d862fc36762b35e3fba2cb6a86b03f6a532103c7af65981f1d0f69dce1d89a7c4f03df)))
(br 87
(br 240
(pk 8 26 0x39a11e89ad1a6f8cad66fe065390bc9aa95f727d1c92af2d93a4f819084b4a0e129d9ed6c53a53de25371b6eb3c9cf5eb0c03efed54f8125a997de9d5e95eb5a685c1f3edf9558ac4f39e12258644a101894f445cb2381f0207c4cfd9b68f53b2cfb7e48d563d7891c94256f1c53adbcdeb1eb2d47558dd7a2d7b29d9c73d341fcb5788e5b1329302f12aefc5bf09141206112d31ca68dc4d899748ddf21bc465957e8432734b04894f4b6a77912a98f23d09551ccb6578af0f230bd7ec357)
(br 231
(pk 8 30 0x30d6d8afc1cb543f6e202b82708c966e7479d647a3e323d1691e6dc2cb307d289ae0ee6739b85ae16e8be1f051e1fa33a2261ccf91eff31862da54feec5796b211b4d91e1c51ee71a354f95f2384f3c17d983243a1080e7cb32d94d1f3c9f7942db291c3f7309954cb24fb211f2025f2759fc025b5ad4e3d1b9663f80cc30efec32d9186946eb62b2cc6096ac9dcf43792591d13692bf0ed3997e604996dcb3391b28749b1e97cc68565787c3d195acb6d3211357)
(pk 8 26 0xd9cf5ae9f3988e0f51d5e944246f2531cca794650761994cac30f87ab73cea994f247d3e957a060488f3f9381cf8afc26cb32f281f036994f040f8246d661e856b707c93020ba42ddb12278da0ea147d351db211357adc8ad378b280cf2bf2a8f29665b0ca607c0ab8b590cdf231bb2070fb574b70df915d54553f8974c5789964738f0989e3f815b3040495948cb3258b5d923099db6501571fcaa01fd9e892671caddac7f7ac94ed87a1d1c72890f4058e9a89e493b23b62e4b2b01d35643e23129e80ad72e8487b640ef239a9836130b92d14170d8e20fb9e0dafc0c54ceaac5619caefbae5d00c3e1716a352c5a5883f44e88ca6a74af017ec1ff37dc4a8ce78ae0336c4b3ace42d7e6ec33b)))
(br 78
(br 231
(pk 8 21 0xef8aa2cc03474afd8b3bf6294cf222cf9e9864dcb7c38fd9667cf7f22bb05063b69909865edac4c9f1708f06763d2d7f9b22bbeda60dd3c73b5cfc898aea655aa9074e06ab37e239cd3e9076b01542c7ab10eaacfe5586caeb5a9ed51b4b113618af1fdc34d8aeb5fecfc8e66ea770cb27348eb5811cc3661cfad85b619160e2d85b2bd9cb2291a39a561ad623d6cdc5b5985b7e6cb4c56af12bc982cafb838c342599f4b)
(pk 8 30 0x673e751abf21714d2d3e37257893ee632e9de4331e4e8d8e76e3d2cc03c52f58a06b1d6b2594d7e793db4d4f3150abce1a75ebd6e5794c4a7a7b5717e0e038d8e20469a3d65e10729bdb5e2b73ec7a5b8c9b2ad8083b2c8b32e2875e137cb339ed323cdcc31b06d5c1b32077f66f9868d36c7f16f4c61fad8a2dbc9662d533c9836655407d95aeac8a0319d56fb914af3a4e9fb5b1fd658a7da3164b36b30c789547fb5fe4df69bc27d96b46b6457dcf29d2980d28b41b3d4d65b4c358b57e374673c64f28d5f72280d74b279010af3d39a699c1caa5d0bb2cc32b14c8f6285eb730c64e6ae2b2eb4c5530df70eafc568f031876b2d66e791be8a3cacc1b78b9ccec52cc1d2cec7e5f737d56c5229d91cfba141876b3539869f13))
(pk 9 30 0x6ec6cf4946d2cd3a836294cc308baeb7478af7e5adb6b560bcc01111b1e8fe5d2981ef69d5b9d7e18eebf095a2d1d01f565ac101398fece06d5f9c8f77d184d6c2f0eaf11967df0169a74c32b315143d01031ec36d35936c8d1e5783b7e5d2509aac56558184966c50f96b0fe6d83da617bcdbb159e47abf30d5c794520c0c371d1e41c57598ae1f4b11c76099f08d5c443647278aef66f8219f7dc76d3638bde33a4fb9e0764f79b5837645e92a9e132ba39db13c13bf2767da67926a53cc91d088635049d9a6960706ecabc1eabff6034764f8b895e2a79cf3d9bed321555954a3e834ebf6060195e10abccb2c8cdf597ec8a1f01c9f15c0c8a7b7dc6e321f5394e26b5b1c1e1d99782961dbc839a5bee067b13caf7e52b0d969f0f8852c4f1ba35f727649d68f27c4f5faf5e28f47f7f1874e19fdad630d1c8a25ab9f7d987e1d54adcc71dabc7a12b2a63c56e2f7e40f0844c793c3b9aa741f11cf44a290984721033ad5564362370cfb33a742612e69fc535429e382f1b217ddfb5ad24b347d540fab84c1bb2a70271)))))
(br 157
(br 107
(br 144
(pk 8 21 0x27e3b4f121aa5cb69ab225ce47a5dc1d6806a4c3b1e4d716d497a8f3d95964247a972d8caa728ca4664b6c32a4965fc9fa1615e2f549b63d1595285a4ca25392265ad9a5956265cc0309593dc1284178dbee9c8af30d2ccb4793805ce46efbb270e95e4d8c879f723f2c4c1330c4dc2dfb8a8d96a72a780d3e9147a1d09079a4ac2b570edf669425ae2b2592a9f2e2c40c8da67b9096d8625091e83cbff19961b3710f16e90581e8582f4f0712e2bbb)
(pk 9 25 0x37159b622192bba2fcbf6dd874aaa7d2672d3f37e21d90c9be34dee8c3d032d7648a22fb87af2158f701f0caab15adbafb9167d02f6ebdd3eac9f76bc7a8e658b6fdda4445c575a19d4e793981646f722d65a5089747c5087f6221d53b765b151212afd648eae8a89e555acb4842e5fddd961b30d533a5381e472ea9e858162ba10d9cc48fbac9d6a76ed5cfe5554ad6434552c6bc2b22c0d215ad155f8ba9c4c699970c76fbbf6197b96d4557e132fee315acc187a1725a9dbb4e96986a78381d158dc7a67234d6ee5dd2b4c07bf5adf73551cfb89a0c4eeabf22ba5dd0e6df23b75ee23bc813d6b757e7bd26709a106d186b5dcdf4192beecb3db4d7e7b86dbe4564fd2ec9cf238a4d902eaed246af71915f8c2b95856f763911c17fb816d2034891a110dfac9f934918e4aeb9ac6c9f5e4b28d58a76099683893548612670e8160350b15154b8b6c8b41d2d5e1961957bf3b71a487696bd3db28f632761acad479e7766ed6494246e4faf2928e0795e7ba3cae0d749249dc2cdda6c71a39e497b88e67926dfb5930ea4225a126753b29cc1361a48c9292e2a250a73ec25c6e1bf68f5a1315efcce773926c9652bc9b1b5b))
(br 179
(br 180
(pk 8 20 0x1ee5e97aaf23ced18cbf5ee7b2b0ec66d634f0c5e0b8e3f711e322b7b99d072e5a1f6f29670cf6442b11e972b0bc0cf429f6b2b4bfec1dd97df144623570c5efb8cb9c1eaf27dd24505f8a19797e84c7955d9420da3d6c171ee6bdc61018bcc725874b143225b262dc9ef70d671ceaac5642232d738d45d137e87b8bcba42a32ab3c8af4c179e91eef82d905fee3986ccd7971fb1e973163eeb47)
(pk 9 25 0x13a3ddf89d0a4fa221be6c8767447136e9ef48b7b31a96efdeb68274e840af2033a5394d75406fc873f6c914f27a0f44d64ecdd274f5288548e3ca4ff6793bf6432861ddcc7da3ffa49131b9ab6e59bf3d3f4fd7b8d4d570cf6ba6cce182abe9cd13865b859d0f525fb479cd295842abbb2df7357863b4d574f73db4c6cc31b3593d4696816ddb2c861d3ac57ac89e14c34b12c4f5fb7692fdadcbd2b34436a77e9872e53d7a130db868f173584c8ed8c28d595b89e47bc67d8e61b2fe2790e3b30c9fa504747e16943b5fc963d3dc6d70d0c0bfa7ec3b57a557a7dbf791ca3e7947b711e91ec996b3bb0ed3eb2986252395ba3ffaa79e47b247189b8679650abb2869ab2a4a9c7f193bbf11d7e0b5b06e3b39c2dfa190ac0b0fdcc73b2fb9650876709b83c2815d6387b890b431e0ec6cdf29f5fa0db840b7ac7a3f875c39c9643b1eac9ba5a5c2157adc9697018f4f71791e47b29d69f9cdf64d4b64a46fbb0cb283bf15e1ad3e8cb14152ebd130371e8d214b82b57761f))
(br 187
(br 95
(pk 7 27 0xd32ea3e1ea28dab2a79063f51ec914ba1274706fe48fbec229e8dcdf3ecb7ba597929f2e8a8ec459d21506d65a5a76b11c49c61b69455649e47ea4238d8f5df1d9e55e0195076b631696ec2f15f65f7016eddc064215e3621d245593ec76034bbf51554a0db8885cc3e54fecca19bbad6fdb8c76a907c069d210d8495e832b)
(pk 9 28 0x65152181726cba7d53cb28e2970df668a85b5ad151b60c575217196900c84f69a96d2e2b7dc9d8aaac3e0f0f621e1c3e1e16d4fedfac3015d48487d0637d86797e88a7a472d8c755cc1cd72feb0abf71f3f69ae0e35b6d8c404e6e7538f4f0f2420cbbaea7755f71b5a6c33ee1f134a7dd1b7771cea46eb707cfbd5cb177d5b5977e72eef2123d03e0358321c2f5adf913f4d2e5a369e47ab709dfc0c774640d6185e66b13dfa7d954e6b71e84d3c53c1aeed227a2afbc7c1f5adfa17adf546d3ec7a12557b11f3d11cb0c768a89e8a0fb478fac6c8335b0cd2aa1f0316d9604b71861f424b8090cba07f7f1efeca71e8098656e1249649ab2b51d627b11f9c56fdabc4da4964569d3d989c39246e30cc42edb1b7a6ca49b582b32caab5acb69c57b9924c5e539c4579cf48db30ff47b590f9145b02dd1cd0bf65acaf12031b))
(br 195
(pk 9 27 0x1252a1e87b4f18a9caf07cbf8880a723de0a0f71325064381a23abd62735f91f96d2a707e54cbfbdfc0947759fb39adbfa43bd6952180d0b0badc93a4964ee553bf60f9cc9ca48904a3c5e5f203ee68f4e40f0ab68d8bb8d8c47a5fd542ec91e8980a1f1b937592cbaa77edfac3257760add1dfcc3a92480ee6190cc2c1ca35d139a74f28a84dfa3d13c248ac9758eb578f7839bae9e310195552bb9f60fd90a78acfb54d35d8547bc0f1e3f7d795564094f30ff630d644577ffddf8bbabc496975a3c491e7bc26a907c93fb2a8a975b0e54fe1e870e9e247ae606a9d3a1b06c2676b71771b375cc6561578f70dfec73a9115770f81c37b84dce5a8f4f128c20782ade2a1101aee961efc30d8da836595ebb80afc8a561b9323ac44f6ec374f015508e5526f8ad55c37af376768f80bf609b86928fd392cce455350b1ef072029214bafd61965faf2e1)
(pk 9 34 0x7b85e2bc4a8bc78904db80ffa7cf1ef762d15e9a5ba47bfe8f74dba23f845eec760709aee370dc79158fc907b476ac93d09f8dad9bb1587c93fb22a965504864e68f824174d737ba3c7d9123d147d9b8fbb5eaa9d3abb8693dd7a450d82eaaca3c25cd6e1f2c96efde2245128ffd8477ec4bf5e412b5aadfa1d4d2583ea72d1104bec8b4f010d1737ed7e59020711c9b97bea4966e4d628f5b01f1fdfb5596dcd2407c1cdd860bc363de4ca9527a479a40cc918fbc6e7da9e4d75eb4c8a8f42d150f89e4b7e9e4856e8323d6c043124ad8d8db589fc3d951251d6b2130c7de85a340f9b8501c8d4f5e807d87aabbae9a68e421b13c618c3735fac51eb602955b875ee47956f74aa3e4939a3c8a8e5495863a40f3d1d8e696423d6e61fb21e4dce158adc7ab591e374e2165d22b713d0530cb21f3ec5b1b21fd8559587e46e6bf4183a2b7edb6bf47bad9160692c7ba13f66e239e8fdbdc8f4e220b81a8a7ecd1690bc6cfd87c4efe0d82b0a7093f42c7ca74965dc3ee6022e81d860ddb81b0a375b1e9b931ef529558aae5)))))
(br 174
(pk 8 34 0x497db4be9b080cba9dbf4df071b338748c1aec9cf35cf93e8e5acb44a2a79c12488f8270afc25cf182bba3e6fadd6b2fea6859db1b456dc4ea767b45528477eba92ec8786d895f97e0f33cf8863ba6afd364653c74475a3b664497b1da55715c28ae0f1b69bdd50a564710adfc62199738415994a3db6c1b4592ea625fcbd60495f394e6fbc92f7e19c1478868d42b46a138e0dcba723a05eea990aae97739ecf2e881d828fea3cba874b25b77dd73390dd1608c6d73e6092c540932977537d644375790cc7a7d1529a362fec26af653f2048a03)
(br 161
(br 144
(br 125
(pk 9 28 0xd22d06a7be5a7cdb064f49e79b602b308adc6d5072b546e5a7e69351735cf6d7bcdb07330992a6693f26cfa358d7193b102b5af95be9d32d6cafb3305af22c58b857f16f5ceb2697f1b4847e65a59d1f3196b50b00c36f5798ae7c85a465a67bd591f32d6838d2df016293f34e3b185549b8c26d9c28595cd33e9d2bcb6ab32bf26535585cb103b8d3e4fb9ec19856a0e5e677fa21c7492cdbcb635c889f86d0daaa3840c9ae9f5aa9a424d71ceb1f22c77df0b2bc87468b7aa9ca52acdc4eebf9960eb5153f8b4d9cd384f083903947e162af443f02c88b5a4e7bbe40b75cee4d758e783865ee75cb0acbf8ffe636cf779a6b3e3ac70911dd2c4dca572fe6d85ddf285b2775c0e5f2110e4ca7710e7f01c1611b5744d2023bbab9e7183902c0eb5cbe49aee895eebf98afb33490cf8af4b92b1dd52cb51975cc21ed963b455df70bcd6bb144b1a3dbef90aed795e975ae22e346c2ceb234eb55057b5ee1061006af3b6af48d2167df946bd7c9344bc67596d2bc4a858ec7762cb8b5f3ceaefcf85aed9c4fe169fcae2efda8449a81e99d73a997bd5850f6830364e6fbbe6902559dcabebb669f06b5b2c62a4556a5b595611f8b122ccb6c02216979cd58e57a7cb61a8778277d56f713)
(br 105
(pk 7 23 0x10675a509af54f3d9b9357ba2126375ae17a540baa04fa22bdc6fba69d617c2c134fc6e21ceb4a852d74d72c46e0bc70f0e25b16a82efe31e17f9e6886ed232238216dd5ce3fe3f98156bb7f5fc97bf27c942f27d5e535fbccb71a7e782e5)
(br 100
(pk 9 24 0x4d7cb2ee537dbc7778739e26b96321a99668079b1f26afe659132c1e0422cb0a261cb03f981eb53d7839c62e2c41f284704d787e00e39740f01bb9ec03d72c03f18eda01039c980a23aabf803ebe5c58f5385faca9526889d93b82974a1ae1cfeba4e88ed85654d67c554d49c878aa14c1b5c84dd97f4a951832e1a857eb357e32ec582e30b292c867c36ce9d70715fcc0d562574d4651aa693f3a44ea32eba0c08180a79aabf484bfb56fe4bbaf3e19a95aeca4a063dbaad8ae9f2d913aa30156dfa1b0bd2a97655fe3d594e7ec3622f30356ed8ee10054f30817827547d1af62acdcb15d7f1e756556ed1a14053fa114f5777cbae036cc9f85f30bba2a93457edd97f46ea8db45885cfdae29dbe7e53eb646024ea115fa9d1fd4a182dbdd85dfb7997f050167f32e6a341cb110d38c91b8c28f8298e44e10fd35568d5fe5064febf357a28d27d093e773776b92e46eed2afd4a6583876f8d7e5ff4582e16bf27)
(pk 9 36 0x364d43604832b00a2c060d8fc4b1f26b83676f28d296acefcb8021bb50982b6622f280d93af90084c393cafb839744f0e09b28788c2603aabaccad1377e66a8284c955cd236c16d5eb4aa74223dad5fb7adbf9c2e897f0be6b81cac6347b6bc7715e1e46a34e4d1234b1d21269522df7c755888ee3898edb06f9ce121deb2fe8f9a7cc978d261507fd10fe47d2be6143e1cfe3dfe7e6b9a5a21fff6aa02b9cfe6edec77e31567f36ce7b171ad7079931569c0ffd4ea063b5dca653dee45f35f8ab1a0f2bca7a72cb5b4ba16ae5898eaa95372c54e0ff1a0da6a2b327468db15588eec859bba215c6d01b57f7a9ec52a94f438aff5857f71dbb5c85fb0a694bbaf39a4af4bcaa50a7b136c06326f35d1f2b8f0e4d769cb37601b27b14a6ed4e577dd2a38f0cb10e48b798df045318e9396bfae611ef7f2a78df73d73403c12ba749fa3e4dbf052d9160f5592e500e47f0a5a80e37a92bbe9512cb96a4a0b5263ad8af7e2a45f9442af538999))))
(br 162
(br 105
(pk 7 29 0x7ba71921f44127257a75a68651ac1d983c3f1355919d15a530e1e739c644de66e2d43a9304f148d8580f495a671b48c6eab4694fab3e0fce15fc1faadcc5787f398178e92dfc559c38edfc3d1a3c39d6495fd8a140f60fec3753aac8d8a078573a9342dee02d25346e3de35839432d3e08dc7bdce465a221fbcc6524bfaad0bbf)
(br 72
(pk 8 29 0x7731d6b96374f83f0f00f1a74d138d5c02533458bce3d98e534735ce6da52c69ebd29ebd03577b53453a7478e556c6b8bba353aadc6e73b8ce0a6ec539dbb36d0c5521c553b5739d162a9774a2e64315aeddac4ab0ef1d2b8c869f5b48dcabf11a9a7ba7cc53a1dada266382ccb2bff44d11558565bf65fe50954cf67f635c531f88ca69d2ad2daf15ece559173e1e7372dee2b89b98947f2551fcaab1116d0f19daf248a413f304fa2530c5533e33cc225e32ff76258caac059dcd7a7d956a130b6b)
(br 50
(br 215
(pk 8 27 0x15e316984d5aaf03fcd8a950399665addd98a0d5350b07adae74a08ee72d53c360aaf015ac0ebf5b51f1b524eb8d15e0f0981f1adda18e17326af91bb4709a9c5b252a47dbb7b15ef321c951dc6af57e19072c3c603eef8dce5a8fa16956eceb496ccb6ad655d39b6eb8512e2e3906e33de0283a341a87cabd61dfc8f95e75316febf733f876ce6171d8509bdc6283c1aa5584053e22bf5eb4cf72ab9ff48d16eecb684c0e735f9eed139cb6afd6273116b50bfd87bc7edccaf3ac9a8e7b850af5fe35353cf1d248632c3fb8e355f390f357ada1322c868fa7d03097c87e939967b0f73afc7cf21eece3fd571632aa971a3e1327e70afce69216d8d9a659126852162e4c286ab07e5)
(br 237
(pk 8 22 0x363d8467d0c430726b4f1ce8b993f95ce4d75cb10d774d6598439e083de69a2618eb4d3ddf5098f7ada4c269f532eac8b2fe79878f782c6eec40b3380f94861975a3e73259945b963244c1130ccd0b57e73098ffd13dd34ae33e653d596b4d79bd61e2bafe26a516b6ccecb0b3bc54d36c3f0db7f7e4c0c243a55bb0397c935ccb747cc04cca9cfeeb02c33943c330b2cca16ca1e16dab07a3edd81c874ab7f26b9d6290a3ccfeca05a16fd97f589ec85a546d7e05b5c8e45bbb12ddc135f279add668a7cc40bad4dfd)
(pk 8 24 0x3a9b67d2a7b4fa7e53ec19619d155c67bc83f5e6090de60a5fc1e9a0ebb8781ea3b8da328d74d5d1133adc614f6b4a14c1b142cb5ab97bcf78f6c3513a6df0805d12357f430dbd73040b6b6283578776197b89ae32d37d2adb3dd82f871fdb353b14a705c916b494c38236a6bae433dcbfa3e0fe19949abb837f922d8d706acb4b561fc0e96761ecd1fdac9aad528d47c9443ddf0bd878fe7e6ac966ef5c3f7391d4f54961bf0ef047b54d934eabc2e21fd5e68af5a69d0af653b5efe4041b5a25dd81ffb2390ebf0ffa8763db4d3a05a9e055bfb6ec94264d5c3335deb1b53a6881afae21f91faa3eaa175bb3b0991d7eae1dbdc3a954ebbb7bd3a09f5cecd7b8c135ac940e770ec29c34b5591e9c5fbf65526a2caf1155996d73dced7bdcf1c9f253dda61fb9ce71107fd)))
(br 39
(pk 9 21 0x570c9c2bf3df1ad42514dad94cae61f2aa39b2c077b5eafc1925f87d32fe3e5ac8b32b7678429939fe4358bfd39d0ca6a7bbf28d5390c044fa94f47df2619bd45be1d578e057080ea7e5fc97a8fbd87bbd699bb5794f4a5ead78e8545ec18110e69dfb99d41a34fe1eeda7e46b174d37c9ddc835acf605732c9826d3fc97b3e9740d5db4c90635aef8c2a623db01abd73b2f19c6aa71838db5b45725430bfc689f7c8076d8659c8c8be157db21d2af375d7b562f4cdac0bb332a6ada4d58ba2ab5accebf24e532839dc0a7096d784db4ab2afc0e6e652bbf2a7253acd48bcb0dd0b65a18ce53852fe6db765314d188b075fc6853c68097f6b65c72fe759227b66190a4d731319d2cec22e9c777995c9646ab5aecb2bc16128139aac453ffa47e75d4e3fda68f90d9271d855fad7652da952699d4e0e4682c328601e34dc578b690f577f32ff49b3fc3)
(br 28
(pk 9 25 0x657e9cb4c4fa0d5ac735f9684e7537a9a6f70f60222d99befde9aee133adacbb937a84e7dfc816f506ceb4d2c736997f27d0352afcf7ef91eec71939d9534b683f4c27ce9beb086b535aee75985b3171ee3dcb5decb9ac1e6ffe4bd928fa18405bd8326b5c404bdb580a4667762eddb4c753d694f46ab0afd8e8616e84e7d1ec1a5e8d66eddc0bfb311359435e5a7c575fcdf6cc0561699effa197ec05d5ac4326d65809933919740b384cb1758b77d4b1255300969cd63f657e5def268ff24461b4ab4dbac1745e6dd85dee7ad94d985b59560a67a7268f73faf799d4e8d5944b2a4dd34e8645cee1378cc8b6613af25bb32916cca67ba9ca74580f0abf94eb5b8c45a9e67a26388b3838333522d4f7e15d68b69d2c5799c334ecb053729c3bdacbf9eec113cf6cce929a26659565d1ddbb3f9ee67fd3b)
(pk 9 26 0x1d7ebb50afd39816b13765c5c665bdc73fd80b6d9bb0b816b1399fc5535776d8c273e890c39a4efdee1a5404950f3ddeb5e8cb4332fde29569a99d4e5ab583c0bca495a83fadc73dcd12bb28aae6a78d32c0f5afae327183087f7312aaa044b1f3de07817854939668bf6659cd625c126bdccb5efca256716294b58d60b2b6c0b4f6b92a1fc5acd385350db05620546e3a4a557b147bfdb292aaa12addd994aaf753faf1bb5a225fcdb1933996d711ae36b07b28624a4d5565446856ed4e33abb04499968665b9956b13dd1af5a9dfbc50283d6aca732fe498d3a239346eec0ace60d3dae25492ab14f753b2faf7cf09614959afda9c8dfd1fb1adb2180bbb0fee78a24b04af6ec4adb56f4457a9ca70a329a7366b9b307b3e35c059a6db15bb13d1a91b95fad98bbadab0f34ab50c2e374fe962d671942d39dd7e00bcb1998472658a68787ce2bcd7307f66ec8877ca36d9c6da59ee2feca0b4e2fee603e4c6839e175d350fe9a6dbbc3ba2ebf53dd82279353af9b069ca76713))))))
(br 165
(br 166
(pk 7 20 0x21658ba2a06b7568369422ced501aefdaa6d38ce1e5a9155ba4d2ab1136d1fc8b33b994e97250d8ace7fac9ce6ab6bdd125e2a8d46bd683d82cb5f91ffd36d466097b151312a9e2db573cbfdd9aa1efdfb507ac9bf4eb01b1512d8634bd0b89e422b237ebabc8dd75c9c45a5bbe420f3986b3c8ce85436e9128b97a567effd57)
(br 124
(pk 8 21 0x2bbd62f69cbd46ba49ac2f6652e7450cecbd70e0c9dce96bbd6844b64c7bc5ea2f54ea1fcc9283e2a2d4c876947bc32ea3fea8c9817ed867ae754596a8700a677536936cc75fdc877bc469932706b9276ce9f2c22a641e4acb4694f7e4ef77be3defc0fe67af38455ecf7b55824b770cd6c1dd0edc39971ad9a2a4353996976083d64c93a2af70efbe7db6addc05dd7521f59837e6af3e9)
(br 117
(pk 8 26 0x623d9f2236b83d7a7315bd6bf54aee676e969d9bfce8984629f51ab855f7755d079f9387e196b968f70f1ee3e1b159169507fa7bbafcd2a67607cee39eb792d4f296755dc3fdeaa57ef58baa775189277f1bb3b6131d2c7ba1815cc92376a5ddd5528e754dd9bbb5051a6d4acbf9e4e60f5b4a7750e4debec4966ef486c69b192f31ba55ebc10fe32148e20f588dc968d3de23569bb0f69fe97737574df0f64905a7dd298ac453a6fbee760c6ee962587997fa3d6530fee67649fa8ddd5d30735de4b09ed3a8369bf4df6cdeb0dbabefbf8bb94c1ae79fded34abd6a9c14a5dcdf24ef59294ef76eda663a99357912f8625fd7dd3a3cf597)
(br 187
(pk 8 26 0x7afc74556a0ddcf7088d1507b5e458b5a5f71177cc70a8aa54a6b0999a1714cab0b4e2728f7f29db65386a53cb81a9ce74ea866efe9d9939965370a2a974a87bf7fd300d8af38961d96bf790e1f92d2e41f391fa9a6ba7395bf56139ef242dbad2d32987e06e08764b585a6fbbf5d46c6e9d5ec777ebbe2246731586ced3ace07cee918ac8713c3676d3035d692c354f93b6086fa8a76b64fbb1e44e58fba8336c296086ccbbe8f8899c9c9e5eba7158299d32f4cd3467df9c8d4b00bcef28721b764efeab92ad50c7be0daba574e5186244698a91cac28d059714e457cd7444379380a97f70adf76586c0d77ff21925ee846baf227e4653aac2889b6676ed3436434ebee7777)
(pk 8 29 0x1db5a57386e6479d2741feb4a91c8c5f91e79d8af6a14ebcea90dafcbf7ad1f239418ad2a1b7b8bd0a9ca54ba06b9dbe10b76cfe928aad5e6b171ca6d3876ef4575aa7dd915057dd23ce9bea95fe93de2ee99d5e4695d4a8ec36369be0f70cb6ee1fcf7432a4ae49ead34b08f8546bd6319d4554f3a81a2b2bb487675315f9ff1cc7bd028d8772a63fece7232db1275d50cb51fd2cf9348d33aea92bf349d9fc3faf6d49d2e8354f376e10db4c97d11628c85f393b1a0f2d23a5515dfc0a708c5628aba2b53715cdffd)))))
(br 179
(pk 0 0 0x0)
(br 177
(br 91
(pk 8 30 0x9af71524d61347cab8e68b7f7ac099907a4c686c5e1fd3f124ca1614134334b6cdfed72352a7c6e4939b4828dc1c8bea1e79d59ae7649d3e8321a980f2a03e6f7c33fb3484ddf4faee534bb7f0ddf9df0580b454aa9f5ae858dcdb22b1aef8f20e95171a6b58dc0b5ae5303afc3645ea95418db116da36d3f2e827df21bf69f3a8b9fbbbce8a9128cd6f9e7f1f952752953e47873870f985d8afd1f34aaca913051f9ab371582f1ba2c6da54d883c686cd53cb8407fd98e794ea7c161942c15a46e9392a8d8ad38f7038f79f2d77c889b639a7e15e9349cfbe1da98dbb5c3fa52369d15fd)
(br 133
(pk 8 20 0x5394c41baa564fbf9d409ee5f27594e2d6ba0775536a8cbeaf709a65c2a7c87e67112377c09e77f8efd1e78e96077d4f8d29927e058ab62588135e11664abaa3878583d7ee10c81c966e4cdf20f6e876f7727695dd1f5a0303d2eb5d1a07ad7901b3e73c764b537532f54a725ec6f456539efba29a2870fa74c4bbb8c72b25110fcceb5815f81aeb4033e5e9699da6455fa35e4925a14ea7c3d88672c457eb583ca75a58c9071ed7a0dad0edee9f03b5)
(pk 9 27 0x13e3e1e34f76e223730f7a9d23de7c8d5337f6e2f3a4c387c74f83601b3515aac688c8d7be95f89b4e0e6587cc6b4ad08e35b627fe60395a5373064d4e6dbce34aa0549f69785966dad653015232d63bcce1689ce261f24fafd7a795fc27498bc5b244d742d532f6afd876c065595aad24f24fd6b35cb36ec56b454bfb7f3451f33b8d7e53975069d1dc6af39689afa99c1d9ef8e9226455b65f22f97b04f7f32d4d7f1a2d6c40b4547cf5ac6cf876731cd73e5f5c5e6b80a89ac5c4875fad69246efe2b5587ea923e5d54cb91c9c361518e536fe5f26dad71a963571c8b5892c672b4f839fc1d4b894c564d703634589d81a9d69aac57df780aeef3454bbbc80ae3939b5c6f93c391a367b93709277ed2869f516838dda47b7b8c9d15ea7b1322a1da3538d7ec3c198d2d49a92db24b84bd7b91f36f8dcc560941d3566b29a2a9d1ccb8aad250b3f82f0e76fabeb8839c21e39fecd32a11d2ad2925529e380132977f1b6fd9553e2b019e50e8d3dc735b45ee38b81fcc4ea52aa0c2e133dd3f2e5595455f33d8b57392170154fad724afe0701fee951ba165ac6a58abb5a71ccc742c36e10585)))
(pk 6 14 0x34ad56a2acb77ec57e58838896bb6c8d75915708f3bb1bb76d28d2b40f8205db636fa96b9a66e532b39162b12afe4d8d73))))))
(br 197
(pk 7 33 0x7af13eee53210b43f3e2ed485e6f808c13ed5e436fe6f85e577b8a7254d48a5737c044f54faf4fcb93f6bb283632c71580988dd57b295e740dabcaebb8fec7454956c6397415f97ddd7424550c8a8b89eb5b54f737c579f35648c55e69a9256096ff6ca3bb20ec97f6f2130ae8aa353ee84df0fb2eabeca7ff6532cdac9594b61b228af314b80c2f125523afc96fd)
(br 137
(br 201
(pk 0 0 0x0)
(br 180
(pk 8 32 0x1de310b07efe7d86ce6c5dc4143a3c9cc4f53dc724612396fe8f5b10fe55e2bc7ca61255eae799f5ff51ef6eaa4c17b8a7a98a8f2d108a82e0b01af7d57a830d82e8b5390b27dfdeae7592a9629d429d4af6b47ceb7eaf0fdeae608d9e41a86b37c4f5855e3de68aa51f5fad9ba56219d29e380f355eb0d6e1abb8e56b86fa8466757ad7825ac1d1f1f65643add7edd344a63dea93b1e529b8e50ed15e20d8febf310cb9c0cb197)
(br 187
(pk 6 23 0x46ee2bbd83ed34fbee312b5793f6506b596b1b37dba076f5bc97417e769b755cf6b28aa5d4f788c7a863942b3dd494c8a033a8121)
(pk 9 38 0xd106a8513da6dd193b5a3c1c2e0fa9c43a442cee7233843acb57bc4f20d9891406038fb57935cb6885abdf91ecfeb5a2a0c8575808f5eab9807ca1f3cf503f7f53de22be5c39abd080e56bf38407c10620f4ef7304c107371062db9d7a76438753e98adf786d1accea79bb6b05cc5329a8aff339bc8ad1fea0f832b6745bd30e757a9e5f2b63638914f63b74e75cad2030121bc57eae2dd5c148d8080c8a7b8e1bd6bd4ebf2835794c04064533f527ebf6fe689b8817aaddcc623996f2841abddf5718bc8d2af3453a7d9ef2fc1ec16592f14567c10c0ff5c8fdad1a9bef3db27349937dd0b74dd175936a81d0f8dd82434903ebb150361f7b86d6f8ecb596b575b578574ba125c296c4f29914066f9ee689f6bf494e5e25d148af310aeaf3dc0fc1ad65d15d1f3edbe4df344633e3df280876f26e20b855ea75f7419199c3ab5ab97486d2c129afdf953dbf8f269438e25d5c6c33b4e3bdc70ca614da26e39935781c387d27962c93063e314e457caf107fa98ec12bb225c1d62cfabd0605d55ac6463bdde3a4a64398a0e5b01019156f52164f7829285884b3838e970e6b0ad07338c7d51d2ce28238e59970a696e9824f5757b28633f77))))
(br 113
(pk 9 30 0x129f1b09fcb73c1382f73c9831546825687bb6d3e5b0fc256ae8a49b712d77d1b6b0dbc130518b6d4fb25a35080e038c9e706ee4d3ed93a2a3b0651c6d4d660ddec24b9ef1d6141e0dba93b960f2101dcf2d91d56214670876f164e698a848ebfd11a59e56bb218853c40ff6f1cbb8535dc96fd55a7c9ae8ff1468da162e27b1cfefa2a940f2397cb2c7670bf41b311901fa97f47ddf07dab867084a9dfa5b3b646d987ee8beda35ee8a8bd7baca3ec7386d663f188cf2fd1591dba1f837960d84992da7c978203a2c074fadcb484b3963b39e3de7db1efc5fb75d10fda69a84c7cb11d97825b259160a7f0c96d2ea8b5d2ebbf496ef9d69f0e2971d87ffd1afd270e0ffa7be09a712fc27911cfc79a54f6b29ec13211a6b3960add2824f6b24a973c97c8c86cb63432bd468557)
(br 103
(pk 0 0 0x0)
(br 107
(pk 9 26 0xe03ad195f876a603c78165ad162b33b2c53124a5aca6bf9f1ee78e92984824ec741f99c566fbd6b190f43fd691dc7f11e167599de165824c8adc34d97a871363c8de133968ef938b1865cea7665af52ed984bc8ce799f17f2d89b9fbf17f1d573556279597e40bbba2a594b81ffa178274823c7ad6d3c30fbcd30b13a1e8fa6c6d5386d687def642f6670ccee21f7a2c06a26d6fe4d6b1f2940f2bb7fbd07deb56b2571a3d5c40f4bb4c54e30aca998a0ebf1ba8e16ec8ed7f9625bb9773b96593a138d9c5ad2a719258a9fbd4c4632f723de47902eb21e8e697bad623a316a2d7e53124783cb41ddb2163ca3f2c24748584b49aa121ae4db2ce1bdc763dcc9d4f75b252c90a982b7bbb9bfbcd8e38b45ad5c7c8ee24e89ba47175921ad6eaf0ac4bf9f42454c713062fe7d6b36824847e70c5712b664e123b78965cf22d7e9f15f572c10b6e7c254c12649f2986d4d8d8ba1db26f2daab5d9bb826cc92eeea72da7c2464fd50a3539e3260f4f)
(pk 8 30 0x2c849fdb89967fe1acbf4b40b5eafc771f2fd7c91f9f5771c8c5c6b10f9e1ff555d3e63cd23929bac9ae3ac36b57083b60bf545da78ed6a5fcf67f27c755c628ab8cd5b163efe97070f55db5702d1515e5cbe4b69167d9b8cf935ce10e9ef17f37fb5b5c1fc76b50a50b13c961b1597f04f7d5de2d3455629f29a52d4f70715c951571816b12fe5f242d23869e10ac46d5670da935c88b496d570cf3c845a7b4eb7f470fe8c46bfac9972e9f0e6b6d94d77a0583f790e8780ec70792ac817778f)))))))))))
(br 153
(br 96
(br 165
(pk 9 30 0x3d332dce61aef097a8cdb7396a16323a0435c869a63975d9646869d49e5ae165d593b68fbf66c32ea8402bd02bd55b890d710dfb363d5982e19f57b6988e9460dacb5876e3c560b89c49ed3a609e96b1d699d86616b74107a825f27d8dd6eb59d6f32d4c83c664420846176b1591c85a69c21f995bbf3d246ef339b2d8c23895771d7e2ea1194eb4c36eb8a29c8d962456d987e23966cc8c13b31c91b661da19e9eda6ab0f7d42d631fc85a3856479f46320878918cf485dac7a68b43fc7a107f1f786b998c63326e5bac5a9d8eeec02a1e99625a69a9091cbe5af5aafc6e955b80c68e3336ec63b59ce6ed99d60b8ebcc6ccf4eb628742ed301218d196c67f2d7fb66c3fad659b8dfb65bae46730eb66b75a9b108b51a1ac66735ac42ae3d5862cc277858a9aafcf64242c63ddc6904665ac0b9cb7cb0263d8a0f211980b9c6ef3225ac45cc0919a6acb8c063dfb49460f4891f361118d051a4736c2620dac7f0e91e1589dd96a8cc987df)
(br 161
(pk 5 16 0x7539aac56c5a6abf234e57a0f968a6ba3b66da603)
(br 133
(pk 6 20 0x46e287482279f61b69955d43d42b5337e6bfc507b2c848631c6824f90d955944d8bad43af35fad11d9b5323dec66ab4d)
(br 172
(pk 5 18 0x1a7c779929f65a86adcd7a68250f124f07cebdf96e84f6b59753a3d)
(br 170
(br 144
(pk 5 11 0x46adc6f9482f332c79962e0bb4e9c8cb244651b2d73)
(pk 9 32 0x15b712a93603b8fcb64cc73dcc2b42af33f76e0c95b7162f54b5bd8644c70ad70d05667c48da72cd8a652fcec0d5b9af0afc4b301b157a13b0a3ef50d53d524d955eb3da35135968cb16a723c66b57ec6eb5a1a3ae5159d86efc0bcf654bf1d0cf1462e5737887a324773b2d30856f6c855e2b21b43566f3138063b278eb9ee6c1043f8f157141e62b998eb4bdf6bea169cd2bd6dd61170822b3993609f96fd8bd4eb52b0bc50d01e98061ea08753564268d50d5b85ca4d4e7085f2b144f69ecc3b0c9dfacbc596e72a9d7320f26c8f33549cc73b70bb15e6d32205de626b190339a348552a1d09ac2b27b083d41e1b13590aa551a1d3995a1ab763b16d988bc4b366c6b2c996ba4cb30aedd351a8fe15e53d6c72a8ad1f78b54b759d929d6b1309dd42ec54227df10df7b9ccc3b3276d4f7ac1212f42ce9363ce69e1f2b717a1a5b8273d471664f2f48eaa2cd2af586b435e2175b908d81ed32111fc4568e48f15b1d24aa527cf9b39d94bd22fd8cb06d4c10b8e6c87147185ecda9c8ceb26d0b3b6377eef4e6c14aa49098d6eb5a3467a9fb60ad6eacb538ccf35a3a23cee0f1103f664ab9e1ded65ad6111321d21b8276c9b5ba089))
(pk 7 26 0x2208fadc692175ef59acdc6ab1d80cab73cc655e581eaa0b89bab9994238a41321b1f633558c83cac1159e6c8f6091d7f0ac85361d07ab319ad12716341d19f99e61063c842e2786cfb59ecc11ca7db666f90ad048e6bc7f7b5bafd6b))))))
(br 186
(br 165
(br 204
(pk 7 27 0xe363ad84d64d0546d23698ac6e30c6d28279b5931df7127c38ea4c69f65f9986184bcaaceb594684c17cda72e30ea08ab32cd9e99b1c412837a2509c5048cb0426e625628dd9b0bb41dc63c468784d7ec10bb4a7f3ec6e27887642e098eb4cb20413bd7dcfbb051e4624676b0fe6097aed87715c783e43c77619369a9412ebcc11d2af37bb)
(br 160
(pk 7 20 0x1ba64a4f21b9d24b420836c9918c88560ccdfaf0b6c9a0d248c35a49e4e23b58854f4dd8fe84d39a4685cfb5eb143a5b0ad2c8c4a7add81a9b353714dfb82e1f9ccdb7c38491ab466bd62bee463d0ffbbb20b916834d035a6b27d8f954b8dfb39e557ac137)
(pk 9 27 0x17a269d1e8ce712152b885c1e94844a0d713aa19a712a4e4a8e9eda6c503a70e277606bbcc0f38773bee6d91ad625a63d4690ec98175a1336cce3d7dc8632198d49cd934c3628b537767316e35a796015bb76b5986bf211eb366608d4a67557e5d83c66c5399274fa3af7b0d6b59685c70eb642d34b04cddde9f6c55f956b6b2632c4a521a6a259d418da09a10482f1e921fa0d7e339b1fb30c8d17cda4bcc8dcf108ae68942bcbd3269048dc50eb368f236ec3c13255f9ecf43d16d281a97938712d035ade4e13079cda6e1ad62b2112dbb3d75ccd8b85a2e42ab70eb1408c5c9c4d90f4b64a1246da9865f24613d95c4e13ece6d307af58217373cc256ef59760f1c4bf96308ac38dacebced9e71a259347ab29d4151f7b4d6e1b0bf9ad670a542c3315ad632372525b98126661b3b77a46bac3ffec82dda6c2d0b99d3e966754e3d7187738a521010cbee2d176ecddd3b4c49654ee321a7d5b9ec8b158e2c509cb07c9769406fc172d339574e4b1e998ce25ada135dc5eb4a9d5ea9fbb2746d7e33f5cc72253767f2ecde1d7a5717edc6b576c5b641fe0a4bee47a0e6c953763)))
(br 160
(pk 9 25 0x12a762599734fdbcc5d82bf3cced295603e19974e62bcc66dde981a64e01e5a6115baeabb2cd87f3b679ad3b7bb29efdf0eb74693e9dc3f1d98ece92fbe6cb76ec8fcdb204fbb0f24ace2886590f410205faaf352685a54cd69c9b65d83d523e57afdb8d827d9498e9b93467c525897820bad31518ddd7730a7ddc797f1a47e2cfb7ef6a8fdf7eaa2ed360f2dc3e4d0a8ed353ecbb42caa2f05f7ef36098e7ca5305bb1d23d0419138fc5a660bcb59db761fa1a2bb20c9a575cb28c05ccf4e762957eb6509fbb5ebd7b369269c80d9662997dc8d2ab22b1db4c4817b741b16f322da64119b76c32347b7ac3bbf5bb714a94bccb74d98bd50fe736e2aa39b16ce3985294b2d6ed5858e6fb0dc748f5f936827e7de88266235c464f59121cd2a3d6596938a17b672c254fbb5b)
(br 152
(pk 6 25 0x3d5ab7434d7a55ebd3ebe1d062b4318eb4c97a25a64105c8f235319969eec2b4119a347b3d4150eecf4eb292055605e357a76c4c1dfb92cfb25)
(pk 9 32 0x37601b9c671e924da1afba9c3fbf676d243a411362d03f1776e3256340f92257af5875bb2d62a1a6312ca469afd998101f8f4a5f753e2c136e7d91a76efc1dc17fb816706c8309c573314766b881aae4d0c2451b53a4109c1f9583eb718a0457bb05efc7dc3f06628adccfbb22f4ca9ed66297a7d998577e091df7619b998f4c7dc491a2f1717981fbb4c2a75f90c2969a51823a9507554dc07cdcf4f608da7bf0ebcd247f07c9a820f62b04c57302433ec944cb2962d01264b8ee7957ac5137bb066dd8939c78434b6e376b56ee71b84f54c51d2091f7e34efc6e834786e9441a53b67b7320827771a10695f26a736dcef5a52f35eafc26416ec6e1d1b556491add71ec12958a36afd3569bb5fc798f3a643b16d93da582189a0847cfe4a87b9bd65d9b6136aa9c936e39b1877bf18d0582957a07a3cf66bc2e1fa355393675afcabbb23ccc41c7c82025bea8cd7e136407f7f1a6e3f79b8edad6c3e5498b52b867d9cc73ca435910c4c967b63add6b1e8dcc5d3425f81ccef1a553d9715b9bb049b9879270db04064ee691b9ad4735abd5386f29eb41356fc43a6f34a330ff965b909b8ac06c3))))
(br 78
(br 162
(pk 9 26 0x8d1dd947a09cdd960e61b46875948d1c834b1ced65ad047355739e6cafd7a7af3c97e8c59a39946caabd3730cc5176b33f783d865336c3b9cc6e66b62966e75ad5ebd12debefc4b5ebc8e6aa234f4f62edcd6496ca360eebf39dadceddb1cf2cb8f4a2a9e48d7e19d924c67193b1b565e175c4c09d1c06c194da65ac1bab5a3ba3534a6330eb9d1c6d4a42609987c3235f08268d49b19b76d986b4799c3a22824d2bf2cec238d86b63addb36ec477355d91860da520b4d7aaa238b5d95b98613abca6d3461dac37e559f0e4765e4458b5b6aacf20ffbe3b84e53699af2bd2cbde09d6befa0c13bc94c6d9f61a11e6ec770c8e482765fbd787e9abdb28f8ce2eef906bef98eb74711cfa04b58f42be9377d8b0fde673161b5c68ce36c7074af4b3719cb9364e23afc7bf5e2623f1af319b76831dce6c30dcfde95548f8dc6b18c7a7364e36a499948bae4d80bc24fab31fd98478d05e3cfb11784b37e2bc6c8d61b764b23cb15e11dececaa835db405f0e231ac1ba39f5df222f0aacc8cb12ed6761770c8c08f2d29d916618daaf558aa04d7bbe569964b0120b86f229)
(pk 8 28 0x222b4e86677475f81eb7b2423711b3866ddf0d5e15e50774a6746a33dedacf5f762d8a1702762918456ef8c8f957ad645b8c294fabf7892b16961eece981eaa10a56180c4aa64ee581667c98f7eb204eb3ca6e336ec82472a86f7a1bb5e1b91a6cdd9fc3b23e6cf5f0e1765810648cb701ad6232b4db20ecca273702336ecb2825fe6cf35f7cf4469625fc399bfbb2c2ef21eb04cefbb2cc61ad06cd915942ed330d8a186d35787e599913))
(br 87
(br 165
(pk 8 24 0x1963fc6b66731912dac1e3ce37d64239bec8d39a6c6e6cc5b7e1cbb09346a120f1d01b3766efc2495c21cecb185b4761677c63f98bde8e122c1d99cc3f190ae5222463683f1cc8af0e6394688e3d24b22b0984e845ae1c5a1704d4ecf342259f5b7c8ce2f0dc26927333bd6290899f048d3f8ce134d6989e630754e6eef85c138dd6c13332d276fc12944764f36b598b69d75d562b69bee46c142c44846ebd53b0c4db2c77339e5b30ea343ba3ed6b707865861341)
(pk 9 29 0x23a5bd64a0d92edde6948745b89f10952d545ac95677a1cf0d5b89332d6256773874b5af1662905c961222cb965b9ccdc372579875be4b29dbf0cad626b63984c297ef2b16d045a0639b2a166c11ae77539e8dc47643b172ce6ccd87a948c2e868b35b3b6fba5957962c9e96c76030b95448b68b6ad8e9641e4b66ccc76c1329413aea7d3790a4d9b399eacde68f3371a234279aabee470e9044466cb3be109ea3cf265e222e9c6e6bce7bcc5b1d19904796712092d4d8309e59afc6e948744589d3466031595486d62d6b6261592c3e179f48d1cc7765a52c5ad9e46e335383ed35e80c82cdb0c25e54d0921208b6411980ed620f88757e3766d4c7d87a3b6645b7163301e979b7dd96efbde5a67dcb312099d13cd9a391fb882704b22e5d07c366187a82091aca683178361d89c82178ac6bd4e33b9c3f65889df34e563711c3c22d9cb5ed924fbe4356c222b5bad65e9690aadde606171b06b1fd5453c79cc9e1120a30891bcd4e2095f5c49d715bc2e72094e8e9a46227a1547467598a41f154565266f7e07f5264fb8bf11db2b12110f9be42959076fd083a1959b28cc678d39898b35b8acce15add8e6da248d4177de1cd81))
(br 60
(br 161
(pk 3 2 0x1e4e65fa1)
(br 204
(pk 8 30 0x8acc47cd86df7033b6411378e1346929936cce0f9bb55198376e0eeb71bbee7b32555306c028f0639c8f86019b84db32d572667bf3ecddafcabe10651c77434fb41b8662e3bc2d99b63309adccee633665e42deb83ebfab03cf28f5f86c2762c6e7b3ae7acda580426fb91ac9283cdb55847bf6b1ce74cd904b31041b461d5ad1a336ccb5ce13339e846c8243e09c500c6a23d30cbcabc0d8162c8a0362822eb89195ac6e3b8279c26fba39e5e14c2bf4e8b8e60212b59e42389170999d3a4f)
(pk 9 29 0x22ed72a53eec4eb205a64a7b23f160ea32d64f255bb5501e2205658b19f5c1339eb2464a3307b77df0b3210340cfa47866d6479133a0803c31ba492b29cdaac7b5ee3886dc41237dd7af224320619c0aad8249a711478270324ad305f6bd0956d3cb98455e0edac035e8d8458f01d464ac590c78843d8e47bb624ce5a7d8dab59367959dd9bb550afef827b21375c8e66252336cd94856b018f19099551a79413d0f08175c44f4a78f2d7dc9423562adad64b2193746d30bb2c4fbf0b433bd4a89efbb1caf23d099ccac10e99d04485207bed251f2aaff142353d66c27792c965ed7e3de6c3dbca5578f2b3061703cf3a62555228aa138199bcb1e7152c0223c78dd6b4d41eb27b39a3eb71ea754c12376ec1bcb0191aaa2d4d9652c57b996e261f)))
(pk 8 33 0x12bd569484ebf2a844dcf40f8d44dfdc6d9dcfb898db5d785963be279c73e688f3a2bcdb461cf2217cd8af0881984228a79e9a0c5f9eb16069ed35010d68d44f7dd96f239a3f145df87299962522110e84e12478f2096bb705f9ccae719f5c13bb0ee1b87b39563700a87a3155cecb23f8702edddfad6f24d11fbef0b663f99dcce7135b08bae3db86b63f9cf6cc0fe75598a0607a9b1ae46f08ee3d3c9d7bf4ead1e4f30f2cc789e3e48e1b2e8ac3fce8f28acb69b14b2672d731cc0c46a63999b369675d6b7ecdb3987fca332a84d9b019e586159cc8a553ee8236c0ca601bf30c961f))))))
(br 157
(br 140
(br 162
(br 177
(pk 7 20 0x3dcd473284a307f654f272a98f96a691c8cc3f55a354745a4894b564a9cbebc1b79304a588f3e8ca5a77199ee5247a48a4126725653704b28e812451b2e809ebec89c450ddec6673618454713)
(br 87
(pk 8 26 0x4e44523836ab7113c5dce5288a4a85db939f58c7529d6180a43b55868f1df1602b0d04414d897648f90e3b4e9747bdba72bd47887b257815cc6c6345a5221898c35e829b896f27ec74251b8747f3b26d0b49bf1184c823726c4ba90a5943afb027371af0a57a523b8044c461fa53640a3a8e02ddc036ee46bd4a12dde74f205453748a467ef4a4b3ca74af0f03a6efb09e264d366268e62c0cfa4342e9d591da354a48d0b04ea71d86c8d3ab233471cf282e3b5909d146da4584f8653bd844824387ea708cfa1319c589)
(pk 8 24 0x1112464b3edaa5d03d2adc9d04e09e168e2e8db7627aa524520ee953ac33be1409f861b8eea7436a9f62182b752c61ca42ea1a30ee0b852785f7a50b86fd78679f4493e9e6b120b16d2d1992c154e05a74648d351c5a6ec16672ee8c229a4a821173ea6c47f5e1ec050cdb19bd789f30837436181e176309d8861d82721bd7bc44f6ecfa6e09d365d4935ed8c37e09b6ed29869df473192cc305b74baf15ba745d4a8e44720efcd63764cad519c4e1f8263c4b149950409cde611f69b04b046ccbfb016141dce6fc748d49e1b05a69af1dd561fa3c27d9016820fe5223bedaa1d83d284f26856acfa0dbac39910fc776ab0c1bfd8efc3452bf498f9c309f4e0a17386643f13)))
(br 165
(pk 8 36 0x11ab546ed35b813a3a125a705ef172799c23619484d0632d30ed0d4e48e7679e310fc84cea79369f486a51589c8da60769c9eb7020274736e9cce19132369ae9390889c1a42c4742dc33ec0d17de574e3146904ced30fc8e3504713a3cc9758201134597bcce6d8fe5d75c7e4c08990b46e603402eb8989e035199d1ab8704e2f0e44cc473dd8e448050c235a75b9dcb9c30dc0ddc13c2f3de9efc461769c84130689e13a3aee09c0d225abf2569ce8644f05d1fee47c1e63909d1ab664377cbdfba5da60364068241611b27df4cb31a8acb352b72e88b1f83adf24367d05e292f7a34e9ab771904e86119b988156827bf04f2e4a962591de4590a7d84c19130ba3e5abbadd67488e944b5cd639998458e48b4ddd)
(pk 8 27 0x8754264981a2784a2e86eee3b0184989e4fb1589ebf1e52f163c987f712d1c323b1370c15641b1a64432bef0b9af23c4c1d09b4e9e1785a3e9269c90b0e82f24d828eb70272b97074657a2b1b2162163099d692634e6975d6ef873db02ceb0b8ee6bc7f09a09944f5ba34bf8747e19670dc4db3864742627a347735e8b11f63088b998192b85b0432f6c442b5d99c3f34998647518328c4413eb845b6bbc3bbe34bae656e941711425ec6a670f0c4322e278ac4477f712435f810c47be2c8c260ab352dd)))
(br 161
(pk 8 32 0x38c23e6d86b55565269bc6eb97413cd54d643593aa53ad51de0a80ff19af199262d4f7bad9e4c5cbb993a562d8b67b4199c6456472302ee892dd734b21e31c52877432752e26a72ee86e91b9ce25883a7338b16dfb8768e42a3dbdc0609c5b114b2322c8dca3315b98448e7419ae918e3a4ab0ba4815087b3b79694d5a13311260cdb1999c6d159ee429d549ba773c97ca5ff42d8b271f0a49d8268b1487495b15b4c0734869d2309964d24c4325b7b81f0c4ce91ed09e5cc5b4b348bc2da507d2e43fe8dcb43c453d83df723db83b8dcd87d)
(br 125
(br 126
(pk 8 27 0x15e3d077ca9d3d85c8657aac1dc0ab1b8cce5fc172190ab8c7e4e95e1f1187a532cb48aa40ef827a1e9fc5acaebb196d05f1a173287b2c438a1ecb8c4c17907a9771a726bc061718ad3cb16ac0f4e257a318c91215e8cf209233d46b8cdccb0fc1afb2e3cb2c8904afe3848852b41e2ecdc5a3fd588e4ad8b09dc8b35e06b4c2e07b6c8ccb01908c47a058eeefa343d3fb8ec82728c6ce661ec434eeaf77c1625e331648524b9e93d8aa790e32466d8e26da372ea5da60faa45694a48f4ec1b1782b57b15a6326203169199eee2bc7a630dd6de42d4a9933a0c57d915fba3de2c9f449f0e2d32cac5c3498556920fc50dd19e508db1dda636c16072327f4bb74e311330ee0c57c34ab5b15e6e41bca385)
(br 112
(pk 8 20 0x3ba7233055b03eee1761e047b70994f5b661e09ab21bf7a6ae1915bb64377923e125d6e84ea413230c9b9e8e19e9b4f7089b6fac57cd2d22ff5ba46a653509929651f328919135f5de80df6d1b4260a2d4a7a46a46836e9eb79a910c65fa4ac54d4621313dba8a119e9ec869a84dbb3a1e4af60a6beb014e8b86575080c079ea6a9ca5dba7e814eaee4a0a5fc9c828dcf72ed355e4b817fb048b8144c338203c29880f656e8bb3d5dd524587e43225d332b)
(pk 9 28 0x1ed9017be0e7f4b3c34a4d2fb274c8af0f83f6742a131bc404fb4e4bbdd4b87add0dd49bb963b77cf57718974f7039d27e889fa110f9742977ba2ed0c5d1f99ae657d9b33b845a4c9df194fa978334a30f5e43d02592bcf74d42ee182975067901139582eb2b616c281f2b089e8c975a4dcfd0051a90e6885ef11d8dcbbfd58436c56509d2ebb912d98b3a055d278027a7965bf48caf2ec5787cba0c851778a521a4344350814ba522b07da4127b256fb609cc614a4b679eaf1767a31e2885561e95b14391a4aec20166b8378244ba0888f2a1418c44f584db1fd965a1b629e4f72dbec233d3b8e10782a5c6e9c88dd2563899120103e373ed772519223b9e50631abcba651726ab6fc1ef7c5a2f92d32bedba7ac52bd565b5848c121736dbb960f0fbd2dd219987a9436c3915a0dba32b096c7de14887a433bac9ee8e05cc88c97ca192b1b524b49f826c81407667a2784a6404db2313cb6ee2acf6fc2b7b88e4583e0e714030632cbee85612f206193497435a7464d07b36e86201d23b90c5c177b61587cab9a5b13)))
(br 160
(pk 9 22 0x1c61c49c86eb23bbf4a1989c8fcd83f11b66b2033429c30aeca6ac5becab33baeb2468233ac8926eecf43d5baa48caf0cb3a4957bb386fb02e2c24f7a712a9d682dc0d3ac958b81e4f05662738c58fa73d82e8f654b83cf6036091bddf709fa66eec89252043143472dc4f4a46d07a1af42552e365377ed240f4160895be40b478175ac153b546d3ac643f49dd8c429055b0c58bb7613b04f68e53d588e7b9933bee4610f6e252b09deb55848da191599c87c30854ad1abd6128c0bbb4d49a1df17bcf09d1e862bb27a8409e0425691924ce578dcacb6bffd0cce718f28856814cd1c13c316878c9b2ce72101cd4471d1b463fb956ce078c58b5eaa5188cf4632d18e9d8b2191c8df70e9915e210acd99c57d386447a7784db65a5243653702fdcc5a3708761b4dc82a156c4623125b2934b95eb45791d7a0313d7e1390816ca47f70174f8223518e13219e711e5b8cc6ab6087099a704adc94b)
(br 165
(br 90
(pk 9 26 0xa16b1a17ed1ef0b4d7e1c244e3637dd7e42c7d4d219586f96c126844dd96f08740540ffba9c294102b6c0ba43de723468243e8988e9c9c20fa2ecb4691a54908426a74dd99c6563d00e970ccd887d99065cab06d04849489fb3ad24c613bf21631a0a383a0a422b099287a1e1269f91db8bf82534f70ac0b86c64609c120c05ba940ffb812579b0dd827bbeedd53aa47d07b356c4653e6efc26ce03e3eb2cbb4b82a617ed349b469fcbf4b83d3717a4828139e98a0cbfd303d1c09cdc2f232d5f83d09a61391c7a2438eea597a0f0d82224ace1e90ee96216c60f469d636d1ba54f23608751c47975386c569738731b4de1012ec788b94a9e1fa34b46d1b724960eb27c103d9cf7cd8639a53dee5da9307888c66d4d8245b9d8111d6dba3699b7b83e959d64b218d7e911e68f797cb2349b2583c827c99f3c2f1881a24b1b84b61d0bbb)
(br 100
(pk 9 26 0x947bc0fda508c467124a11b08fb1b4e4431ac6691f9353cdb98488c508459d8c3f0f54f0fc77135af4baeb84cfacb3f56d1a14cb8f0fa66c4d82b369add07bae4325223bb48726f59f26d23b82c2d1c8f1780ac6470cc6c3a8d4ba3ea44a99d8d6e5b9f7afcbfb667082a7e7ec145204e5fd93929ecbb6e8553c91091f043b3ec4f6ea9e0fa75771e80b47c7d16e8e3d3ecb607c7d75c3d0f253fa2446ee21de52c10a4e15b9f69459d50d83e8966e48436a87a100a90bdd21a34120b0ebae47a42163eb1a4b664597f1ebae5d9c24307ac61f9169a8e1d2166dc38dd6fec6b77e7929656cc127929386166e23d3af27e12bd0785ea6b211f4dfc6ca7172dd9ba781e8c23b6e9306d768d4d8c643230ebae8d5380b8f53c47d20e91174da65d5836b2977ada43e091dd083c7b1eaac073653edc1f4c6091b92b687724ecd349f9b68d0799df6da48e49ab75cbbe596c2eec4a40b4d80b10c6a1889c1271176eebf1eb741ec64a44214775fcb38a64e316097f0fce175cbb5b8524d875c38c6b286053683d0b2e962ff2c94bfa5cbb5489f8bc3a5e878520a7f)
(pk 9 28 0x16e1c4e70fc6d0dc0f8ff2cb69615c602db602a433db17f490fd0b3af3db7db3ac77dd94f499bb3f84709dd9bb9cd72e6b015fe909e65a5fdc5f2267392ecdd3998561b0856e431ef3a58097cbd6335fa316d2fd1884b602435fb364ab245b188fee3ba937187ece12fbe326f08e2459360f5263a3190c370fa9dc6d218c99a4d3eeb68b92e435ba4346bee7dce41fa5c8626331f6f62da9c85e0dd7f6ccdb69a4d96335e86e9fb041d0f220828edd048fd348c0506b2563fe4e2081e116ea7e563bd84a4c6e8ee9fce47f7b6ac2179ef149a357f089bb9c67b88bf3301e45a59656d997639346b19392f0e0f0987b9b6e21796c5220a0cf6cb1b9193f4a418373df7b0b493f54e832dfe4f2c472f7d391a51e81fab22c7732fc25fc5b3f2796b212f09d6658fbd185befa1965b690b2208c2d8c21c2d168209ac48e8dd1d17348747bc94c6ae24e4cb2090e1e3ba9dba4a5288d7c98d7642e9e3af0905838e90107c24b63b8b61ef08f484bb920132c491acb4b74f621adc4b6ddbde7c9a5349dc12ebe341dd7bcbe6f485913ed4993f3840540b468740f459ec7f2f58c83cdb6ccdb2c8c7e2f7e911fdd3dcfb5e9179683019bbb134e1cb2da608f7a318f66e1e3dfb)))
(br 126
(pk 4 8 0x4199c642dca58cc5424a46c5278305462e3)
(br 182
(pk 9 32 0x23570c17ab93718db9279e36cf78d7915974986b3569e3e89fce63ce1a4e79ac5c62fb9a23771e2c84f163c5f2916a0aa350d7c34ab1604e7a7bcef958767da4e42fee4a45c9cb8d8c78ca4c4eb2723b373451cce490fa4f0d8464b1e4a8ac1d83e959ebf7fbc479d885fef469d6633d474c2643b4d430f47a431fd1a64bb2b21c93b1670d7a793178860f6ea5582370caf930990e8d0531ac99e994731604e132b3d2534f0d6d33b3de15812567ad358435a6a3b8d447ecdb883cc692e704e3eb86335efc0f9a75e340ee7b0b18e3414469ec969e56ee92350f4cad34b4410a95c78bd32674d0a635310eda40d159e79a2198d2d584df787d338d89e0accb9c5c1272b3247f7020ae49bbe6b8b14451707a454e5bf90ac7bedfbdf736c1f49e316d24a49ee197f1bc7a542089cc8ad1c3667a90c43e85e3b03df70642c8e0a6353c3f8fa3b34b542b929a82a36b367a6ab6cb44f5f856290d605bb877521e898b59c3b8323ecb765c62c7847d2b3bb198c41f5e7a0cc57d84c474fc7d8f5068dd99c682e723c5c4f7dcce1b5d01b92b2fb89b73dc0fa138f4b905063b7dcbae72549ecb3dc361f0a79e9047bcbae324ea94bb2dce5b1e1e8983e1713cce1b3dc633a7b)
(br 170
(br 90
(pk 8 20 0x4798a527ba68dcc1268278f22f123e493f26db8851e11370fb0d268156fab775dadc8d1e43905772d6091d7e5be2d2b3607d8f5ba482eecf44d31170f44c2ec6f942cd9eb38ca2f0e478c7f08be38f18b427118c71170adee7ad9c3dcc7ee4a4cd8c43af6d3db15c78883ccfbb04e47913cf1f25a2d49b70aff66ed29c33f91e261df9c7d10844ac7f0d66bc2673c7e9120fa23c7d9498b1b029126b38377704f7e135b)
(pk 9 25 0x754e2b7b94e85f716e68434f2449a73d268ceb77e1726a715f1863b2fba6a199631d3a497f3acd7b7437d9e92ec2b34cd20d95ba5da1470e7b76319918fe3196f29ce33121bb76eb7dc7d0c4a71e91c4b04bb02bb23afd2cdb0494f5061f40f5b0c622d49e5dc5e266c8587a843c20fe4f2c43e2a788d94dfd6658dc8e632ed6162a7e329baf907be16178860c5bc9c5641b1ac3eda24883d66c3e9e7a0c75c56c884c52251162d97c81f7bfbe25645bf08fdcb1fa6eec3762433221373def1711f3d5da5dfa630ac8cc51f468cc15adb9615a3ed989f6171895f9fa3ebc215a186214ad81f343d66d394192fef06f4fa426e73bb763c27e1213e492b8c3a175260f235f99ff48d65431fcebfed8210c3e3c3fbf6291099e9c123d18d0bae11e27f47d23c5c5da188f591f57a0a315b14e3ee0eecb2923dcd897636cf4ad))
(pk 9 27 0x4911c4d642367fbaae30e91c6a2df57296524b2443aabc50f652594a48704948c63ecb845824f3045c171d87596ab5852931166ddbb495b0cb3813db8d9aaf59646ff61fb0b3d34afe5b78a9eb2cb4a83d64f41f56c7f1dcd785fdb68c3f329b60b34b181ebb09eb2c9cc65d9687e3becc239136cb7361ef2e89e5b3ed534e3ec648c85bd64f692ef2f7653c278fa4afd29e957db153f083bb31089760782d562d998b994dc831fa1e1047d9b8cc3d0e7bef1257f79df460798b2741fac89af0f7ac9dc349ea757afdfeb41bdb47f35e3ba9faa1709a107d13c654e3162c932a3ea91b8f2a477ea7283d0b3f63e6bc7daac1ce934d84ef9987e3b90b4603f298f762ecb84cac5b16c5f25a8c7a4a69c3d4264e64d118927edeeceb1ecad56d983e9b86ccf1afb81f51bc42e1fbf462f7)))))))))
(br 161
(br 169
(pk 8 27 0x1341b22850fa14954ce4643493aa930542d6a66bf56aa0aa1d257e1f58e1efaaaa14ad9354e409ca6875ab2907395f90c295b63c7c03f367c6423195b36c2916e1a141afbe670c8b97fb35d05c4ea119f2e93f961fb4ca6149f3dec73dc9f9242c4c3f2e2124ad90c0b2ec760a7d2c8fa0d0d09a4b74ce463de5b9d3f67ee0ea40ccff3ec709d52658fb07f43165a847bf53bf3e03699d6a4d9ae87d3a33d2797366c05751b4433a47e4904bb1df7b9c683ef9b711aa9cb9b178f0641dfb4a52dda5)
(br 140
(br 162
(br 207
(pk 7 20 0x3d626bdd8fee6870a555ea52b72bc86458c4433e781643c681381a869557ae1a35ea059dc49c154c10ef5b995e4109c2ebb85355543fc6917c63771afcf71bf7af4632edcf29d43ba716a587644cc5fc418d02c6662ef59445eec14b75e905bb6bc148b9ebe188a36a0fa9bb49e7cea9205aee1f8cc3b8b88a6b1cf77e6512b2cd2d505820a64e669844f13)
(br 240
(pk 8 25 0x3f7a565079a28d54a5236edc96149cdba7552a7a497631c69755e1971a09392fbd0e538b69deec2d8d6eceb9da18735ba7c774a8d4359890d0e6146685d5a7dbb984635308b354e3b8287e53b09611ddf894820f5fb2997f3cc66e2543462a921ca65d0ecbb39bb8867313316455b8b52b28967263b993f0ca7ddfbf549569f19dd8bb319b9d44d160c7d48b3e49cbf5d5dd3a3b496ed8e0a0b104a6dd62dfbc660a9d0725ea75bb5205fd9cd7e0b428cdef19aa93adcdda34dd8fe2be7ca6bf16d85976c610e726e0eef091f55dd350d190a5e91ad7f187631110d6ef9275bbd65791666b8161671a9b984735770999af240a1da757eaf62cd10ef763182a957f)
(pk 8 31 0x3d673208274eb27111ccec4f234db39facbb4a6ed14232996ce48b6e6519d8cdc4a12a6850fcdb5a9768d07a3abc76f764d5b4f35873d453fcd6865efec6e85c2896164590fc620d48af3117aa7f9ac8cdb6cc939168d079b8873e1facf89d4ac591476a994857854e9e783c8e5b54d649c629f22a16c58150efddb93431bbe5252dd82c6315e3b3aada1b5484e450a8d4fbf69d1b40b2edceac04fbb06e7c821da1cbdfd8c6ac3f117af23332a8f59ba4fa2c825d5eaee1ad2a529d5794d4f22b16139542d04f1a82a414a46a9bf631b710529e18950e05058b52710e1f88a9e49dfb1894d3a5527ec7548afbd332a57b942fe922d0a18a9a527ccc2954b98295e8a78d2fe76d28394954eed1c886ea1b89efcfde26990f6e90ebd0560afc66a713)))
(pk 9 23 0x13a1518cd3e0ef4e9a539da388e2edd1285eac66975390cbef09c4f230367524cdd3b1d7d5bb9ba8748148debc274faee44bbfdc47f749482bf60aeed33dd3e26250ad040fc5c4af5d3bee3c834285d993d391857de7d12a18152712efe2edf70aede7c9f21adfcf71b6dc4bebd21b449cb53aa7fef6fe8d05ccc2bddafc9a193bd27f11d4f2defc938cc4c4a43477bad353ad52815e40a9399eac4bbf809c2bf7d5896357e7f21a539fccc9f0942904851a3bb719e32afef76d10d790b9bb3e90a7df769fd88382694f90b7f7dc0d0b8cb4d740a79251e41b4b0b1b89483a40ba58d177767ad828d6edfb8d4dda7e055d894b6dcd2669f0f37679218cc842b13a7d17d45efac338f928144e19461f815aab48b106357e7dcb445267c41431e4795fbaf372a7052c5a332ad1fbd77c698d3b12b392494c6e53a9a4c9e46bda69c773aa3bbe3dcef762346646a1c77d44c694d6319b270ee269722993b848e7977c8d0493f7111741342531af7b9ec662b106de74634f88aac8d129dd26d4f69612c692c15e83ebb5106dc8d7b3bea64e6f594aba72ac16252b3731))
(br 91
(pk 8 30 0x9a1f9f1b8ecba7b4eb361303f3883acd09be1d7e927f09eea130f8881ffd8141fef90c9ce918d1a6221aededa646e646b4efd0d16abf6cd6431b45685a7c848580d24f26346f5fde3de1f2cd716dfb6e5d809392b607dc71a38bf4861f6722da34f2aa03eefbd8eb643eb1ab1a621356c3e36e6bf53c1a5548160759f9cd7975a9e5cc85bd8f6a6551db74dd5d18aa412ea8891b86c15fa74a6055d0c5ee18d49aa060ff2e5d22d7f3edd3cb998e3ebb65da9c7342d2ffa25dd49faa4eb89ecf23f974cd6e60b1b96ef48d4129c630aefb669a9543f7eb2d774f83d247bd825deeca93bef3153adc821f5bb33)
(br 125
(br 181
(pk 5 14 0x494d426334fb66b6834baf456579d57ba5fa79)
(br 183
(pk 5 12 0x34b77f6dfcaa7ac66624fdc6140b02e584cbb093)
(br 160
(pk 5 13 0x16e5a6255f54960a5bd675431351a1ff5cb3acf976efbf50b)
(br 109
(pk 6 19 0x2d968b6f613b541ae031efbe019c50e33cb8ac290dfa0d73e0c53e3b3dda61fb8d342abc1c50c4c7b77cb50b7eadd39d212d5e9a1b53ebd5936eb550e709544b420383)
(br 112
(pk 6 18 0x9c9354b0c57508851432f7235b8ec06220bee851ee4aaa21434f87d31c3f91a6a1f8ea870ff0b17de43bdb7aeacc605a34287f130ff3e45a525d9eeb6fd)
(pk 9 31 0x4ead44e5ed0664e849c9ef6387e923183080d49b8d68b5a56d798cb33a607f669a0cbdb4d3f8bfa332c9c9dce1d6af377d241e034b2d45c5a988188ec8cf71adaadd6ccf0b666506ed8aa9f18f5f581f7ecfe08c65db06a0dba8f92da675c41f58542eaf0b4da82a450ba52c7193d8c6f71dbdd66b0fe0379954054c63105a486c134f9a5d4c60f9ba455e4f876af238303f261615e9a131177de46d30d8f7852cb319f6e6b275840d0d9920fbe4b231111e99a77bcc613fde7efa7836aab617f5b2591dba34db0f65b319714e466bc70660e69346b130995798e57f5c83f316c9adb926218fec579d53e457af235d9649ddf319d49e1f930cd5a6b60fd2c3226221f15e2af53882daeb0b5783e42315a83f8d171edba531c4639d07f480d28132dea02e488a683fad4de30b89bc7df0ff7bc9cbf78e16cc85b325dd2c5b1f8643cfe4925a6a98d34b2156d85c1fc693e033897711a177c7603d262559c3c9c8ad317bd72aa102fd59f16d4c9f1ec769c8b67fab4c7b5f22da9a4e25c7e1dd5f7cd32285ed541928b71f2a910b67d770316d743e0fe62bb88b4c8dba832b1b66396da4f676c0f8b624f8c2e0796cc6728d2f93f76a1b58d0bb74385))))))
(br 165
(br 100
(br 107
(pk 4 8 0xfd8596cfd92058e179694d21)
(br 133
(pk 7 21 0xcda9e7b13dc3239188a7413ad8f7775fb74b6eac6d25faecc70f18cc4854960f97eba3b6151a46bb86303eba1b415dc57e31ca46bd9c5b3b8b70641aed36722d8edaa229a0ffe876c772fe0a5da358d259b4dc9c639d4a0dd63ea790fe35418ec215631d9e6edac9cdd8f91bf4960f93ac9c8d18ddb02dfb8e948dab6355fab6444b37d6236e88a1)
(pk 9 27 0x718c47f631db05e35e6718bfb1bccbb3271dadb19356d2588b389068542e1ffce367205859d463dd438b7ce4687d297bcf321c4d5dc2eb6a74a59ad247107dce950b4b86b818ced6d1f02c63390ba169a17fdeb56eaa54f0bd0c28f8766205a392d291b41f4bde8771d493929965a7d12e3e835dc2bc83f2ac6d418e217366e90b4b3a6e9aaddea7b422d92c2e0f89619daf5b36d116e85c8e9a25bc85219f7e84b4d4fe1487e1b0bd2ea6b0bad51f02c0de4e3b0fdd75b40bf5cd91939e3bf0ec2e42bd00a817758c8d35fd718d1c0be6fd32c3e47a4e36e88fdea5c5b7092c867cf66ece47607fd5e443fa754ee6cea4d9fbf1561afa4cca91f2318c7e6332fe9a19b48e2e307dd70bb666ef990d59c749895c24fc6379aec8f82c977513c2ea9219f0a3d90647f74794718d2d612ed283e42334faa46397234ec68b60358c76174d5a8b71a330cbc8150867492e1f234e93ffa1e3cd605f5fd41f1116ded3a8d00a8febd29e48dfb0b02a749dbdcd835e94b6e3238d2ed2ecda7463859c24246cf85f7feb)))
(br 90
(br 107
(pk 4 8 0x791b9bb63526466d8964976f3)
(br 133
(pk 7 22 0x234c6ce4118e353918c5c3fc2cd361196c6ef90c7f70b7f0db4c0d5dd29aacdbac53c8f9b4d034f66269189f3c1aef5eb47dbaf718d96b669112720c21e235490ffaa6af23ac6583cc52e49c771c4457af598c940f06bc2ed8ebb5384571922b8c68510c6738aec32cbb24e22bd7add60f7e4c95242893)
(pk 9 23 0x3f9ce1dd8df76e9b6798991c3694be44710efc2fb50ddee3dbd21fda61e2d9e4eda317a02a474acd6b649d5217a74f24d3b834ab6368b73a5efed9b159e7a8cd62ff0b3119afcc24efc9cc2273fbce1159097c927e354fac1357923a6c2c3fdc41fed4c4dc576384498b8477cf16f8e344b739eebb90b751af5a741f38935d27e4dfba7924edcb89498c1efc9bcddb7ec36eb0e22ad35f3c12671eab523e961898cdc126175d80d921d6ebe347cff30c4eb56d35b16fd41ad6d9b15b751bc63ac75e4efb92bbe0688e56d74a71a685f766c2dd5bee371269242d2f510f98b6a7dd658c74d36c27d48d1c42cdae9bbc62db4d1abeef3e725cc24c2cd83c56abd25dcb61f43850c9a7455ad58d0b4a4d5e4444d58cdc5b0f7639c849de97abe43fd26469d5e43c4e58c2da53d717ac5c5db0a1d79bfe78630a37a91f9e13bee7f468c65c97468fe2609876ed528bf87888f69d6e85c288deac6756ebf3c278e5afdc377adee8e23e1cd73ca72cb42c9c9fcbe42e21e4b898e2b721c29f93376fee37e7a357eeb41)))
(br 70
(pk 6 17 0x71855b1b85da7cb6916da784c1e4fcb83f3ddba9a8e07b2c388fda4774ba6a53bad040a0fa3bcb07aac8b4ddd93417ee53beef31ac111)
(pk 9 30 0x196fdbaee1a4bd633ea36fee46c179b8c6e1fbf40af33ca4f9bbe679a7f1e1c365d9bb253e73849851dc0ffdc53c91db0b9677fd7392696c864b0b99c8e1e2dae705fbe3b699b9ce0930a758dd0e5f205239dbb52583ed29a6770d528fb740fdef0eeb6140c2658d87702f3a39ce7f22cdb3dd8c4e60cf29f690acf97ac6e8c631891f126e3970ebd8c4fc3f3f99b1727cbb4313f3b377be63ad99389b4998634f32718c5de72d8df2c8534db4f8b6ce64e2627e2f12f183be4e375ab4afe2db4baad4713261efd7ae04cbb4a058267132f4ee98e4d9cfdc4b71a9e4825bc9fd1df875eb6ad4632fe0be7cf2a95ab8c267f2c23dd26465b0dadc772387f2b272876aa7cf911c0f31b8d8ed3390fcf24b7dd2a0c69341410dedba96c6e5d83d6afbbd8f6d1c7b0a3bef65b0d91b4d0e538fe9fb544a92e71b8cc8d6a63a3828ae0c7b63ddf87c3147e9e64e2e1b8b5ea5da48de9de635fac18582e7dd2ef4230f75d07f499c0fda9e4cda934fb748e859a6f26d91fd2170fe9ca70fd166e91cd34e4187cf3363583bb11))))
(pk 8 30 0xbbb4d9b41b2cf61069c8d0a677dc8cb5f59bb3e56b1afae22e25f2832a9271358498150e1794fbb12b77eb129fc0af083c7ff31e61596413e4c8cdeec675bbcd6a148d46ed8a4f76257ae356efdbae3887e45887fbddb47acc9079c0b39c154e6602991fcb5a7250c8ffe60596a53a50bc6adea08e14778d490148f4fbb12aacd7ad08f4eabcb10ef5b9cdc334605fb9bb0329c8d0486bef3e962583ddf1f3c1e643b972fe79935a163d92c5a0a5533a3e4bebbb2d67c6e4b7a79b765aa73dc060f23ecc5bfa62bf))))))
(br 165
(br 125
(pk 7 27 0xc133e3bccc7216cea90789485956659d3e2b1eb482f96e35a8dcf631727316ac895b1dad3b685cebc9f86db333b2c673f9563f9cd63b61f58542b5f21dd6a2224ef422b614158f7a56b2f7a87ed9b14290c85b38456c32db9a5596c3f21ad4bb5ef1bb2d18b4451633b4a729f5abadf856ea0585eb599c9faa40b7a5db8cb6435fd27fb1982e264b)
(br 141
(br 133
(br 95
(pk 8 22 0x5b45a1e75ee1b7f2f5053ecb526bf23081e35f49e9192f736690b8911cf849847aafb08f27690f76d6152f54982c22dbc124904c11260f77ff3c7e8651c847a1b538ee630b0e4c3f526b57e7a163ef23099a34a78fbc7457163336b51f61e92030ea822633e1ecc69ac06131af0e4d5aa938babd5f9ec8fa1978716a5b4698be4f1c2331209929eb68f69fdfd063de078ece40ee35a39a5edd4b61b774db2301197615123af83349924e05d6ba43cdd65be7887b26932c3df66eb2c8c7e7f)
(pk 8 41 0x6ae90b8ee4587ec132df69a835f80bc2223369b5add63357be4687cb62d4a48449353f2357c96d3540b3e48d3de1fdc269758b648cd49af42537a229a3ef6fe02aab3849fa72468d0a7a6ef63e64667d87718ad1fed423b3063c15f85ea6b0ba934d4d99c44eb5e8c6c8c70b0fe3a0eb2da565aa5f2708c57a5fc664d9db6cc0b46be78623fb74ce709d69a2285ac874edaf5d791a65a69eddb492daf09296d87fbf0911384ce4608d6302a5b4e1d49ca57e3127e3fda8657f5e842d8dbc3862edaad1a9a3b8c67875e801594b1afd4d6d3aaa4ce1c18b29378776df9eb0a894e2c68f5bac6ae267216ebc635fd683bbc2cb6320e08c749d36217245e940fc2ecb21319044424efb0a549b55f9336ce1253dd4d69b64f828d2fe214946897557a6260bacbd75e331fc323a670f095db699f))
(pk 8 27 0xff1e2e82bf0151997ad51ecca0af48b53d7e5f82cc55a49c054708fe0f3338726df3c254cc82126d996d5fb8c88cc2c1708e2fec4799f987cf3fc68c50f199e1f1c328596bcdfb4a9c86d998ed8cd93bc2d9ad26c2d994f83d39629165b9c082652b8c578e8f198fe1b85a358c5f92f84f72663d980ab9c8c2e30b5fc22169fc311fc7aa79d649dfb6cc7bc1f7a7eeff1daa02a114d8670b1b97b61507fbf32629c9a933cd8f1a31c5d2a7e09ffec74b5c605a169c95694ea5b7ee298be627e662d5df1dcefc2d298e82b0a8521b87a9e5f2331fd8aa98d2358241758fb0de72bf0157ed7f6749))
(br 137
(br 181
(pk 7 28 0x75858d57db8777d93968fed502e0a90beeb22d971ef3ad0b628671c7462ad1be58bfe91eb5abc389cd26cdb4b1cb5bec2fe2719f36172ed96e332b2389e1c1d5acce2b27e1fccaf5f3c5a794a16acf0b76c5a1d1fd6b2fe9c9e4946fb319c45a58c1922b598aceea3d3c96c56b72fe9b49)
(pk 9 26 0x2acec7a5dad537aa61214fa19efb6618887a83d779d2da1e9c4418092f57dc8c71122d9f591933bae1fb9fab2c3335a41f10895dc42040f5b0065cb775a6f099092d33b6647279eebb481ad32eaeedd014a2db1c8f33e2e0b88c60f015ab7dcf236b75764fd24dd1d9c96dea3ace7cd676c17976cc8c9cf1909b3d36e2308e9c26ac6367ea0f71992ddd56c33e136ca736e485c173bf0b9a1f98d7d27d9566e9927d029d3aad83f4653df68f83ef793fb32ac4a6ebc2a4c772e91deb8cc8644e690f0cecdde1cbd2e9d6c9cbb2ad9c3f77db3a714fbd7d958a71077a3bab21da7a80ad5910e21ef7ef6b013bc2128d3aefb66b2dd3aad83df7b59edce19e9da56b2db2c1f5bad278ce37750a524f9ed25d9df4e4b63d4d2529e930b597ded62d7db8de6158f43c32d5d980f139ed7c81eb74d8bdb5ada360f4137a9c8373a0f2f4eed6cb07c0f5a18bec315b177012b7b2d7ba159770d7092ec4f4eda5b43d9f4ad32322140cbcf54ea72759f77cea8619a72727f3372e0953ecc1f584ba5b3a8db482e1979c7c5))
(br 113
(br 107
(pk 7 27 0xeaea2b234f80ea8493f64e5eb1816fb796759163d3276da687e7904b676b7841e3c28dd45645a615ef1937db6cdbbfa53ad836dd15a7c3e048fd2ccd80f6bc06be9b522d349665dfde9184126fb6ccd3e1252d16b199)
(pk 9 40 0x5fed45a9165b55e5beda518bd47ab0bd784b3685ad22dd713c623937e8ad2b18b76476c28e7b1cbbe658fc8f059d618d2849a1643b329c1880c30b5a0a1ff570de12177ceb6d885a57e8f41f9a9f16a68b4c564eb786d65854e1db370dba39302c24f48cb31030a163de970aff40b3e787e126de1c3eda176aeb0c52b66b584c2aed84ac8620c24ffe96c0b8f862be403f5676c0c2b50b77c0b6b595b46586d991e7f41852eb43c47e5a9c32152c42cc9b69f5583c0fcb0c4b6a4e197591eae25582d6eb580c31f70cbe5194998ced9bc392705749b360c21c6d5b312dacbe41f87b86973c816bb0b431a5016eacad6a4c8d1f21388308621e31cba9e70e07bc829a4eb393ca3e9713c853e2b25a68f9539d6ae2526be5c38d0e1b5e4b0fcf629dafcd873c8b6bc71cb1edb68171a46ecc39e5711e92e97cf7857e3d87d89dbef3547eef91c9273cf53c4f6cc8b211ec38afbc4f3cf2122e3438d59d4f46be7ca72364ed9ada32d2efc0b20c8c041f2dfebc269236d88c13abc3012d7ba86bbe7c784b1fb48781ebb196d50e34eb23d2d96d8f01b5196b2f0f536de4ef83e9f1dc8d7ed9bf4f2b59a0a7f))
(br 107
(br 140
(pk 7 19 0x23a502d06a90d909d417d3da42e4624f5d49380aeea790816b52e0f43c25e10b8891f97b210e91fd0e04d3d2e672b064714a6d99d160fc74a7e9833a7745b7911f3bba97566fc1f30b3563cf220b1b745b679f)
(br 166
(pk 5 18 0x6aa1baaa48c365fe9ca4c8bf4bfd270e6d856940b1e4763c9393663)
(br 100
(pk 8 22 0x6e3e6b5b27e0fa9c7722c7a4b0d7b48f4774d86c7cb274d22d8c653e94e25ecc4b22fd5262174e0f6db48c893487e6d9bb4e3335084481f787a6ecda949ad81ef29d07da436bf01b2d511c48e615349f73b697b3e9a435d4f0edb96690781e94d91d2f5651f784367db48337a771b453891ec78882e86235eb3ac5008cdf9d5938f5775dcd86d8790c3f1dd9621e909b7dbbd1f24b1947da87518dc4ec7a6bc7d879ed89e5fde111ff5a46d11d6a32127087fd534770f485c7da4ea65f9e26ed5fb7e1ea5a5)
(pk 9 34 0xf7092d83e6bc3f23049911c2790f22ccbf091fa797a7263d4bbf63db32176c179a21e92feb5319b62513529ee123ef7f26e901858ddb6cd6a4d21b6c6932665cd478f41e4b2370db3784fe29e8627269ee43b0a8456c479f7bc22e642391a6bf47267976d7ed997f1ead4c66dd93c2d99498977e772fda41e26b4366cbd6db7101fb37b04ee109bf0fe4c70e5feab366d93614aa45fed4fe2fe6cddb458bbb3612220f96ddb5ae58441e65e963128f4d2cb07c7a5dfa793ef4105c863b9d52d3426daa6c772d5af1af8fd20fc7b648f66c7a8265904f907741fd3cbac6adfbd63e4f6630a40c2a6f0e1b54af4db348e29b22cbc39964a3e6d42f7360f25cb22d7edc56a6d8f93c893585472653e936cff3c192dbc84b38d26bd93a6918e4c565fc8b1e83de107cb664e2286219e7f63c9b3385cc70b077d2677db23384244470e8b34e58cef269d9a161d87929b23a08a9db342cf31e0b))))
(br 83
(br 177
(br 65
(pk 7 22 0x11f4ebb87e224e4b26c7473acd5a478ac45374aaceb645ab2ce7b935e4fae3b31d56dac5be114e2509652deb4d51f9c9b8a3b14f2d337267baca5c8753c964282b1a3d6967c41f55358b6c9865e5054d2f712e2aeed34b893d92352154181afd2e84e229d6997f591209428f813c7cfea80c23932f56b4d9980fd5c5683bad65c69d63f8519c06122327b8298e43f690f)
(pk 9 29 0x11ea790d393af3ca9c96f087ea6b5aca73a9089c73d4f193dc85ecdc47cea9aa8712fac4b6a42d9c1f1a01526b11fc99f934585ad64fa86d67f264388ef2fd2589ac856af4823d68e1ef9b47c7a5b04fac44bd422b31cb4d35b346a7e9efd3ca6c2b6fe158a4368684a7c471fc560f4e86b335b7fdc41ef7ac7594f93592e587f9c99b5943425394f96bb881513682256f903e5c5ea6d270f6dfc2926b31d2996561b2f65d3f0b0337b0b3e4870cddaa6b4816d9a3dbf89b13de8f94e69e7de16a9da7a90c9ac6394d8c729c9e7def4dbd09d1a273aa7846f7109ac36f65ee9825e52e5de3e0da597a46c2caccdb4d3c255a5a96dea0a9c98251e8b0274d90b0f4242d073e4e4febf96a2d7857f6cd938e20f17f6f0e3fb145fe34284fb367de0dfaf0fcdf2d37e9e5e10516bdb2ca79a3d9fccb7ba6c0f56a6cf27b21559ee3ded6ae2fae28f20bec00aad3cbd69a9f628ffb893ea7dad0b1f25aef47d82c3b855933))
(br 67
(pk 8 32 0x878f8af2d3b69d67d9d710adbe58a21eac7b53b8605a4edfc53bb6fd07c7b34d526b2fe127cb26c251fa78cde97e816984c570d1f1dc64871a2b7c398b346bc8d9a7c91fdfcfd15b848fa12ef71349f938f0e7cd2dbb6ab02c35cd28f13dd74190c05653eea5b66d5605df813963202a069d6dfc7a5fc25d2dfe16fd2d976059968682170ac59d2b09b69cf27eab02c1f7e96c71cb1f9fa8d3decc8fbf5642e4d99b32f23ae5a583f69f08709eebf2080a85cca3cae24d976d992cbc3a6bf40b2f90fcbfb6c42d2dac8d096707e7e59d74b66ed882bf85cb664bb5855fa790a1945886a733)
(br 209
(pk 0 0 0x0)
(br 237
(pk 7 22 0x1686c2e21b41547c296902fe8b5768e6f9698a6b5ac747deb1598f56759bb889e9f76da6593c54157d71086d31ad9bf58a5d82b4c37299c876061697ea7de79e6b8184bb3e40dab88087ea707dac9496a0c37a29adedb8a6d86deb15c65221f9acdf243df85bd47125a6a2cab5ad1e67114d47da70b)
(pk 9 37 0x139fc9ce41796d990d1e25fe4d3fb8b4def19327f1a6586bbcd73d69b0e4d1646153dc1eff26156d16db580bfcf5f8dc41675bcd71c50e6e24d61b016822d330152ed0b016030ad21c270152ec377a2c2b3947d6b3dd0b2da4352ecdde8837e1b5fc8f8cd6bd334c8fce5985494eb9ae4a5a41436dc5eb8885906f4fbcbd208ccc70ad9a7ceb135fe8f5daa76d46b714f8f97eefe3aee29f0f05dee25d25a7cfb15a1a472986723d7af77de3de1c59ae7e4c6cf3d1f5e88615eb8a7db0b9d4871a759a2ad6b388e822d5d9d5364d19d69e8cecb5b96d47a727deae232c4e652b4db0fcceb5ab89bc3a7d9bbf21c1c67279e948f5616f9698948308e4c8b36c5710d9760f21ad0533fe91a46ad0ce585d3561506b91eb6bf3c9b1f797bed6d3d24781e5712ce6da54e4b5a07a08d24394ba86ef438b4c681edf27ebac2c571bf3f516bf91a5a11c436953ad17f45c6bf3c47cb06b98b0b4c20a536d31e126ff27fa5d9d48f8d9f78713aa1a58d31a5fcac65c6cfee2237d641b5afc3b97bf493af5e13d43df3585af490e72bf1f7a0a93685db88fba21b3b4c15c2c9b0d8ee41fd3f4fd47d9ca5d7a5)))))
(br 67
(pk 9 32 0x946911d04cb66691770c7a1ae3b6865fd92d8d797f1dc7ad985c4866ac85bc39b0c9dc6263969fc99ed4f15bae4591fab70c0d6fe0962aacb6ef0eae25fc874e2a448e8822d686eda3105b669058271a519ddb341b744f25ded9b53e34592fd29d449163b919da9ee18f7a4e2fe966cd973e2ad6a121ae46432d92ccc19ea9f9376cbf8782e75d26cc483c76fc21d2e93f1f86bc759edc689cfb3ddb304ebf886db5ba1d0ae7cd9df996e11d782d5647cb613fa69f08858932658b996965fb6c02699d0925e6c4366d166934e58c92decd5230f13f9643559988e4b2322c7e2ef9602dd1dc8c85995ac6737be6cdfa22d1f559d65b5fa7b796539b69dde117f0b464f82ccb3117e859d6a7e5a4e5f9ec74bf6d9aa4b2199895fa7e99bacd32d0b0fc9ccb4fa0d7e4b29c3a7da3ef0897969f3dc7b9b4d4b63336c1eb24fcd79)
(br 99
(pk 7 34 0x62a79ca69ecc72d23d2ff49ab88f63af1ee4d1ad6174ac5a4c8bef93f8d32ff3c24c2525fcf6c58d57102a973857a7583d7e12aca7d0d762fe1ae01aebfee297858622ff1a126938110fbd6926b03d967093f4e4eb2edb89bc39d78bb2306b904dba4ccb5a2565b873ef0bb75e5fc75e43a738724e26b42f8677cdc4bfd3bc85dee294bec65aec7e6e2660c51bab4f)
(br 199
(pk 8 25 0x628c436326dac2a410fc059358d27925bf261e219c9baf47cc51893f3df2c7abfa6b21c369a46a4cdb21816fd0fccc0f7597601af96464b11f7c0b3c87a68c73fa5710c4b5c331cb66058ed90dd4f25d86e9ac64c826d8cdfa5fcfbc5fec2aa71db77cbfa93430aa69af02d6152b89c38ce91261687e4b5854ebc7261e464136c0f3b8cc94184224615e5babf44f20ecb8623ea96b7f25fd63b9df5fe1603d7f5f224f4f)
(pk 9 28 0x82a2552334d698ba36c4863973907bd269a3efcb42c666d9186cbb3e1d7bb694aff7f2feb20ab47d53cf13ccb9f3d91cafc76e0a99617bf3fbe1486ff266d9b882b238982a1b10e530b3d711aaebbaf36c2e42d0df9e3ef2b897f9db49db576218df279e2dce7553523905ecd74150a4363110f712ec7df8a943362dd53c3b8a7c567b4a6e3eb54bb6b0a8fbceb15c57633135816fb35447f485d4864b1932f49963f70cc54112ad76c76d18466059d605c1f191ebc2459bc3bf4cbefb2770cc9c96320f87ef6411c98c7266edbec02b61509446cb0fc8b36f712d1267de64e42fbebf8b0a99b1e84bedc334f54bfac8934fb148c24d63b6cb22cf5e4e3152f7c0b16afe32e16430fff2626b70c66ebc09477525bc878823ef3d66ff2921e720f03cc51a431d0ebe521d1db7ac0c2b0a83a94d49293de0bc3c1d14952eb0571b26eda5c6612605d2613b297ad06c741515a347de0f4a9398e63391db18b870ebddb4a4e7aca6bc8edee8726a97dada193d6dfc66fb2c6129ac830713b9a66225c2c79cb49bc392747e9e1c23a8fb66f09b63363a45347261fb496d469d7af9))))))))))
(pk 9 34 0x60e7671dc37b6a491bee25e5060a40976d9bbe324358445a5523b0d9757e9d022cb5913828f92bf68d65bbe977395404f76ee3bdb422ca436972a98a75e1cd852032e90c039475596488eee731c0807e6376ba6736fda9db3d267753ab9a7c7d1087dbb997f432f1d1f3760e98b6edd5054c63c75ddde9d63de24e0fc1166531f17c8c982454eaf4db47eda1dcdb63d85ce2402aa04b1b7694c7149643fa3cc62497ccb201228739ff667083cb8e22552532b18472cc73def10fe2923c25aa43bdb56131888b9eee64796a8f1f8749392bcc6d4d73a9cdb1310f3e3e9e552920ab64f8842f538524a435f8ede4369d5482873a9de44f5196966fd61571d06429f754684c4be97af4189e8f23210d86406829579a35d455dd8f79f0982810908fac3e4b))))))
(br 153
(br 91
(br 160
(pk 7 15 0x7b3e753bb2d2a7fb5cc6476cf9877e4ba7cceef2fc9fea243b9d7f508ef2165acced49034df418e275cb4fa588679f69b86e43016968358ba90c78c304dfa7d347a37a70f596863bed29d862e45fa8dbfd1cf8f3f5097ff0e6ff8a16fec48de8f193bddab62d8e7d52c4bd398bd46ffd8307)
(br 182
(pk 8 29 0x112e959091e884fde959bf58a4fcc54b1b73e3e7f44599cf8cce0585cfd4314cdc1f3a88439172675afa4477590f9b611d24799308eccf639a99628f53cc924081f2b154c30a4baeaa96f3f4c542030b00badf8f4c5f30067d64df093ed85cdfd57ed9967f465a47ab4423bf152c0211438e2593542b33140466d60e6924bbdfa12450e8dd0b02c2e437983e224734a5ab88e4a1903929de6da171b91c6fd2c32588f8a1dd6996240fb4cf886d36475cd1bc04b33bd628f0f44a7cfdd90eecb9a8c320e16de5b4ba275e8fb3ed)
(br 94
(pk 8 40 0x3bcdcc6f4c22b421707245bed93f073cd7e304ec4f872f8867719310c865e2d5d1b93f9639a98b5be37c64e04b4ef2da85839588fe2e4d8a4fcebc1c578e461f10ce77d00bb6526132d073a43150838900bf67a16f5fd007f7b33cd8a3fab8de4296258262eb1097e8dd9c67598b1c9c6f817c38f69d341301b58c50729ee62b5f94de66f9191c4bc7f17d626f3bd7e9bd40804f424965995c1f3210cbc8c7a4737df9ed29f258fe3707239ac5f5ae4884059dea95f90c0848f41083f51eb988764eb2f0f4898a77ada3742cb3232393e1c98ad0b1bafd0b4c7ab591cae963b7e80e17cb8f)
(pk 9 31 0xc337d64e7ad65714dcc9f25c3e0402ef2ce28acb311e86a74276a687eebc619758a64071df3eb639e57bf1e8771937a9d963d5f98673fa884ef12168fe6397850d9653f69cf193ac7319768a4071227eef0fc17913aff31b632128e5909464f9bcb63d4bcba57238c966961cf432d6705221675be1d8a0ef588b734d4bcb71f00d87286cb117db7c3838e2217c3c2c43599d4ee570e9db398ca7e0398fa3e1854015ea0c2b116c2eb696b21bd6bea5e9a9f1304dda5f10c7f17d4e75b596d4bc649fed698f48e574b05c5f6749c039932d192e4843190152dba23d79ae190593f96d98385c49d2cebc3f23338e6ae7ecf9e1fb4c24b32391b2c1c95efa4f81e5ea7e314c9d049b8c3d4646d06a6db2cee2254b78b407d79ebec422036b08ecd860e374795c29f84b68f0b8ee3de153a22b9265cd00a300e912f5b2a8f51e0f8ac3a463601c1f02edb20a60e49d866f590bc36a9228ac7a9446b316c49d7143d2b9152c6192d7e5980968dd9c22434bd06e31eb141f69133b))))
(br 133
(pk 8 36 0xbe9bc7452c0645031171ad47260f22a5ea7b5d610ed6cf2d305317bee794bd6a16283896425b5843f78966c54a2e45e058eecb1bafae325973b301db3555ab0b4c07790fd86d2f1f087b42361d52f2dbe169914b43603075c9f63d2cd8a5b3cb6c078f0db07b5897b0da6fc03b6685736442e781d9f2b95fac22b0d839e47f022fd2c648a69c51f273cf65b01d500cf1534711c6d838535aeea0e0f9c21fb0dd610e912259cf1f7beafd873e10a58e80930d8bd4c85d3fe62bd2f36d9c0f4c8abf75fa5debdaab2c53b60596cf21d3ad4e96123db2fcc136b32e3c4b21a9b4ab9f0eb599c67bea3)
(br 97
(pk 8 28 0x7dcfc9878b67b21bbc3d6769afbd40fcb3ee5ad7f5f52c0fd2607ecf98ef5ac1e713ee14eca5966792d83eb699607bbe5c3f8ef4b0582debe6170fe87c235e5f1df1e14d2dd60b8ef1692e1ee8bcfee75a5cfad48f3c9680a7c3f5f96cf87b58f4651833f75fa5c483212af29a680caa9f0ce2a38dbfd691e73e0d715d5e590362bee5996cf32cc06abc17ad97e2419020601f58ef7ee7c9a9f1d95ea603e2f02a0d95f623f46f1519a4d21aed33c4b6435704fe80caa4780dde026fe7dcf843191b2b9de36f2f271695da4fe8e1bb2db30b8c9b6f22b80c8a1b37a5c14bc94cb63cf9f05fcc23e93f8ef29aa8061f4bed15e15e8e8642c5014f83ef313)
(br 73
(pk 8 27 0x97a114f42d553afa79eb5aab2c1bed1d8033bcaeb6fc393eba445f705cbf3ee85e7b2d6b109b887a22f81cc79d103910fd4e2dd27dc84fbcbfed3b4b67794d1d2c47759d13cf07ca4fb5867dcb5b606dd62f816eafd0d55500c6c05df93e8f2d4319af8bdbd12da3f6773983eb91da6ac5c61235c854aac321110e657f452c3f4675252d9ec8a0d3bcb31d82ee62fb8d2c0602f15f95cdb1e84bf56b7ed9ca4c196363efe891cebed110fc97b3afa33fac70fb4964b1e3ac39299db7e8d653e07784f3ef78fbf699c0e2e5c6365353ce65b019e477aa80f6b338be9791ce38f14fb44bd9d861fa9d7bceb4b7e9b70619d55cf)
(br 190
(pk 8 30 0x3c4319f085d9609379faf3cff61b14dedacbf48a06be91e849de64e845bd5538391c1bed1c602f3f0afd96b28f788485fee07b3ad3ac1f83eb581afa4cea71316c03992dbcdc6cb2a87e22375f83e97a9da4055864759698f5aa962fe935ac8ad31fcc9d08f404c9d1ceb5983fa59bd060f9a2c76a9de2786c56b5acbc57e8f0176bf4248e7595c0c11f33adf77ea9c6525dad270c0ccedb)
(br 79
(pk 9 27 0x2bf1405496126f13a9717dcf3c9246c31b6b125d5e8e7695e47599f77581c05b8d6b36fcc9fd2012d898cea776bcc21f69db0ef320b2bc3dbe9db64ed9f3f68fc79d676f9888cf6b27d2d18ef61807a44b75fb86fd221ad90a5ea73bd6a9f011315e42026196c06793c264968f07bf084cf844b0f88afafd91d4ec3590ca36901d26fde28f091e86907b97dd4e0f30e7cb9758c3b5897da5f40f0932e4e4e488b49257f1ebc5daaf05c57e0eedf32da98e6077dc067947bb5c32992c65160bc929d0921bf09308fb67ced73788bf020e69014b9160f3bd246c46b300e9236af1124ad86470fa8b5ce4cca7c064c266b01816586486b62b8a2c1e1f2de015790734a76fc44328d8626a92378a03586b80fb5e164ee3755c83cc34713a6485643603419e4db71a7c2ebea3de2c5092cc59a3fdcb58599080c6cf2453935f8b6de2cfee2da38e30b8395e795c8dcbc39d710ecb8afcea1f6953b0c553ef1f721076976cfa589f57b38b63f83ea4c8bea7b6b1090732c860b130a8f4e780fb37c3885c671dad2c5bfd6912efa7ef62a7c1ebf21338b6d17ea72be8176918886e8efbf9ad)
(pk 7 25 0x12fee09bf32d18f5c60f7ac861d20945963da4a92fb01aa52ebf02c8c86f72676d62695b43b1fd3f15e03f771ad38c1bed733f6aa0d97e2ead423d01914040d479d60e0bd49bc242b5c0e45bd6e30d837a5b62c569627781fe673210c8db638cad690701617ed5d781e3ef2d928f2e5d67f1cfd625b49de378a238b33cd1e934f8980679e29b6e1a5ef591b398653)))))))
(br 161
(br 144
(br 106
(pk 6 17 0xed966a02b1552ccaf7996cf700bbfb4ed374f9c34f9bca676c1e77968354d8652da5fab9)
(br 124
(pk 8 25 0x8fb2996831934bc2b2202f5889d6d3942b41a5f7bc9f9d1b532c54ca8730845b625f29c98063931f97bd95e7817d4930faceb0d8e4e93088450ce89872ad93534f541a74b642f6e60f9e893e429791f22026de53d8df7a505e2923eaa5b3a23f6f0e8b9f855e4c2172196ceb36dd5f75395e8b06fdce55a9ecbd37d07153c990d966dafa2b53a74068a11f3a20bca4fd3e9b61f8528ab99e78e6b5bd22cf67455e75d265adbeea7f300c84af36cd7ad4717dc76431cf4fdb12f150f)
(br 120
(pk 8 29 0xf8534e1589bd8e7ba5e0e5e60174f17ceb4df50a7d404ec3277bc98734dfe49775e5efe18cb73071be50efcb0b0c92958f87ca172983b876f7698083e617858e75a794d34c8db1db4cbf9130cd1b45f36c77cb1585328165b3e327f0fdb31d94f6c2e5d4e8aceb6994c6d1681865ee9a59a199439ad438a800f29b5de29a545017271de2fac46e04f711535e14d89b46ba2a2b26ad77991ae85818860efb7f70672a7e9c4b8198a3742d6afa17784de9f4b)
(pk 9 33 0x23e04de79e6db8cfb29a7593889be18e2ea1b901645c7e10840a5ed27da18db2e1da7dd56c25ee7c34f261cb018775ef4d886771fdf9e973cf78497ae549993a0c882c3bbdce35c9be9765bf3cf7be8052f173aa5e5fca65b15a8392a6e4ef022b3c2df1c4b9fb610811700da8b4291621adafa326bdecbe88f72d599d5b637c05d484f3c438f9f62254b7967a5ccf0847f422155e16d0dc600a7e7cf3abbc058513f5b17d6ae30435bd5b6e637bf48b495fe63777d01759e11dc21e8afa3b9ed6ad2a79661b72cdf1bad37b76967e886e596f30f10808650393f99d64b3bcf60e50603457dd4e719cc142e37315bb07e59b675cd072752e18f952eef21fa8943ceb1b92e14a3e7c9aa46e53659d62f8529eb1744c5778beaa1c34f253b2ee435992e5f5152ce30cd094ea24c054af9497c63d9e18f9c4f3579929e45b2b150b2e95e9b15))))
(br 162
(br 105
(pk 6 16 0xb54efd1925f372b1ae651312fca13e89af3b43c1fa186e430b86eaf3ddfb079b65984fc209f98730cf571e536cd783d3e9afd2bdb3671b6fda6a9c8867734b)
(br 61
(pk 9 29 0x1ecb45a8b259199c45b2cd2d7473aa3912c7cca2610e2f69df80e9f2a9b6e8fe805a6ea5f8991c966a37638bf6220e858dc5f539d6190be8bca67259193429263e39899d84583a9814731119072517d35fa576f149bf5d149ce88384c3c09b9afdfad31faa4077ed348f8ce8afc55925747c8c96578284ef4ed3a8fdcb24e60f1b994d11b39fb3e2235ebba19da9aaf31c714b064e2196d8167bbf41e9add838de32258f83c928ebf12e7cedfd19d0c5fb3bbcfe38d7ece372fd169a83dfa474fab876ea149d60f54a6867b48ff611dcd6a9f0a5e65789d933f467a94d52b571876d1c99deb4f72b9160fe659caf078dc076ef2c98535d6218fc733f4ca3154eff33a8c81c8d351f07b8cdb5fbf7b41971ad7e49f8dc5a8b21a16dc45f47c1e7787e469bfb2481dc6dd8283c5f35eed36d367c03e53791d380e3707828bee353a7d2c7b497e94c865795d528fc3)
(pk 8 30 0x1e10515e09af30fed2494e8a99628b379663f97eaf5a589bf760e03b6c07372fdd6499a2b8a689832eb969c0593fe8852a9073b6b136d0b17c0bc65b43ff9afad99d6169dee6074d2f445ad4d69f52185d62bf19c3bf26a526cf97edb6cfb43f07671221c4cabde0b71afa0a934e1bd356a197fbb045f9735e9b69abe898fd8f6db67b95e6bc713291073ac233e8f9d7b43f3b669c726c9e4e4d2d75798ebd2729290c268e3295e6d8fe1f28b1dcf73cf27073acd79de85a3e9a1fbb53ffa04d1c47ed2d7eb761e2d7028862683c9d34efea6bc4f1b9d67c39e57588677264bc35dfad988865ee0f36caf670ceb444175787ea77691d2c06a6467735fa3)))
(br 165
(br 133
(pk 7 22 0x1ba173dd1cc728f90c337d02cdd4a17832a67bcb86668cd7a4ba699f5f9bace3bde4761926d724bfa691d94f0df516ba90fe9a56bf0a99392dde6e92ffdb93f48972b5e74945d0cf59a53dfb3e0e5f9db2524e0382991d9088a6ad65b49ba7)
(br 73
(pk 7 23 0x476a47454d7f68288ae4470f36a1faee8c47b9a70ed1fa785a431fbf1da26d68eda23f91194ed32476799a8974d2d5dfdafca2a726691591576aeb98ed9852c468636d163c87934b45c79718dc25ea8e9a6d909d643115ef16bdae34625df82fdcbf3985c46ef6705cce47d3ffd)
(pk 9 31 0xd764e4b1a4167c94b5dde4222f5dc89314c1cf61f88a6a9e175391c7441d4fb5ceb02cb5d4c2bcfcd70292c712187ed2fd0f03b0f323727ee353de69bf70efb469b91d87ea785c9a3bed4399625d2dd4957bc3f12643bcdeb7945403d0e3b5c8dc940e1439a9efcbf51f4bf441db4cc2e3110e4f082c8ff692ffb8bde15a51d628a89327c3b6b1549de24dda8ab35824fee7f5a0c973309e4b9ea0e7591c561f8885f7e7ddda784ed72fd3a2f30701efc65857969455b669268eb079848c2a2e217bee7780e1e5939225feb03dc98d73f8ef2e9580e03dcdfa2b498b9030ac47de3bb8c1e9f65a9cdb92494b0bbcce4cb51ed7eea753b2c72d4990e0f7af4a6a9c4c1d5cd09520ae3dd3dca93f94ca9cb27e0579076e2178f73cbbc4bc2cf88fde898e8ad1fca622cb70aa7ceb2192cefb90568fd4df83330fdc2334ea1e2dfd3b58ee89a257255ca2a0f0afeefd471c9a6c03f854e754b193239d6cb0fcdb1145877997184c563b3a20f15a68ec27d5face0521dc3695c99ca4d36537adf71d9eb4ab55f96a3)))
(pk 7 20 0x10f55a2b16ad5c8ac953ebeb4fa80c6b89c4df21889e403811b49515018e29f4dedca757780e7af108bceb7c39c21ff510bbc075515a9c8e4a0bd19fc0176924cca2a4d9e7af4bb94b9dd3b786235d34f5fda6da9e9313f477857e77bdc659f670b7a99d3e21d3bb))))
(br 101
(pk 7 27 0x7bb74df251e95d5e9d04cfbf783e0514b2886ce8afecaa178578c850e84d1f2c97d392d67a09031743e17bc4aa07dbc7bdf917a80bf446a7039e51f15f3e148f5c6bf3150d157e85e025533ad884269fbb91d6a4b7dcef)
(br 157
(br 146
(pk 9 26 0x29c4bb58e5b4145efdea781a71875540bc9b5b4fa0b1cc3ac75cbc31500e89ed4faf716ff793452ef029e6b124aaeb263954126e927a71a5e2e1e84a58b64d898595b134301afc8aedd2553cb69f60c878184b6a16bf65bd6ed4ec54fa3d2d1273f481771851aada2a7b39ed31115c4d648add2101ae476a3d5cf49643049286b5890bf255344bba67405ef7ed21b490929a5754e698a53e8ad3a650698e7a4ba93b467ee4aa9e575c8f525153db0b90de11efa42b7e5de13c65e564bd5fa0da44c2b89fde4a6f8aa0d3ee963eef73ecef41d487b3b2e08adacb7621cd2c8f78d725a462a596f9339eb21d42cb52a0f2a7a266b3de934d391521b273c937da0bd24c9252c9553ceb63bb7ee6997348a426d9ac28aeed594942c263e528b9d20bd8e3e49f89a5dda5b3dbee098a4434a36af)
(pk 9 32 0x5cbdc2fed72bcf206112386afed06c52a9d30ea7564940d2b99ae837e4726a73b57f0646dccb6935f64722fad837353b43c57cfa17ddb2e43462eeaf0714f15e499235f869e3b927d075381645abd35079a669e43315348a4861d4217ef72bd64948479129aa31143d3e8265d150bb38f7fb86469dd594d41efba7465096d150f87e5360f4a9d61b579be76adafc13720721826c8278c33adbbcc7250a53ab5d3829791defbc542dab9e57e2b3b06c251571852bf3cae8f277aef2e29eef0316d549515f8f522c98bf7124a072a85277b8cf2840072f777e7ee5b5a5c6d302c3b95ee69d01f14bbac9690a743aef00eef122bcef5704c547dc9b325ae1b4c36f5e557e52f4d48c27b43e961be254e0f8ac432f0444c6a0f016e899da12168286f9425652eae2bacdf977a725c3e9659fc8960e3392ce6aa091334b9e02453d))
(br 201
(pk 0 0 0x0)
(br 124
(pk 5 13 0x12e1ff55dfa27b7db655ce91e8e8def6cdeb013266f88774d244e8e597f4e5b)
(br 120
(pk 7 21 0x2d196e80b8d2e0f8f59396c69a786d7ec74d8f4ae26e7d1fd5ec9d2e0d9db28be8c54b8d0c1b3b4bab8bc40627d5ef28a85797f8e2f8f7ca328c2e0f0ce915e94a963afc1e172d4917d5c457afc24eca4c57578c9bd7e1707b4f8446eb32838f206f115e533dafdde8af5)
(br 144
(pk 5 14 0x4b3991ffa3b07838f55e69ea41810ea2a325b23)
(br 125
(pk 5 20 0x17eba85d4256b1930b88abcef6a8ecdef1018f404bde8cf2ca5b)
(br 164
(pk 6 19 0x4b1e2977e1792823a4f6fcae2a78295cef3ec2f92190d72ffee1d11cd3c8ce4a6d896b62afd92e03dfa69e50a9d5e9f)
(pk 9 30 0x75caf266b02422111b29bc5d15f4f2758b62a0590c1d461fa58360fbb4d14cf70eb7794ceaf723470251d2eae1bbaa13d5154ba58a69475fec5bd1210399032a68ff42114c3627762ba3785fab5efc25efa8a9e40b29b8cb90721eec8e6da6bf4b67c4725a2a077eb553e1f888752a433d13a9f7ed7bc94a67b9ec7f1ee3de7efc32eb16b75850f56935d99bb428a846258e7b929e51505470ee5562073be496da732dc63ec49b7f75f85e059e48614b4c47534d5ac367b896848acf918ec7aa77eeed36212e6fc0942a9f3dc85d4ba1bc3992db906df3c8fdd16a377be497eae3ac88365ae17fb1bbe30383d49bec1b509ee79fbb2ea930e4fc5d5b883c0d7fd15cf534120aea65ba526bf7d9736324fde28735f549f25eb56d3f464fdcfa6cdd90b756b0377e67a23dc240e956e8294cec3ed1c2e06b4c47323d2bba24da5d2c36c657237bf8a8774abc047ed7e71c8d9bc1e2fa6b29365fbc85e8cfb0b90c961d115b0c877a58f732dd10cf42e974d25de4942583cf217573de7c859e62a2d3bd3ee33eef284bd091efed5e09cafd67))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2.result
