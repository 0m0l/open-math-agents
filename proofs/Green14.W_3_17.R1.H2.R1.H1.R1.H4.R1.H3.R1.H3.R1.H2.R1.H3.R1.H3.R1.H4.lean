import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4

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

private def cellTable : Nat := 0x4000fe0005b001068000240001e002287a9e93d6f41ec79e00022799e5800811e478e001da789e13daf04000f4efbbc7b9dd800579dc76e001530006c3b2ec1da75e000ab000ea80071400078e9ba4751d13aae8400304e7b9d0006a800669cc72ce6b950005b8006f400380e3b8d0009e38ae21c870ce4b84759c18003cc003f60002b00113800881bc6ee0001100001372dc1ba6dcdeb6c6f9b58000d9b46ce000546c9b180074c003ca0020f001038000d1ac6acd6b546b9a935ed41b069cdfb4d0007134ad240014a001bb0002c8007d40007ccfb3c6819d342ce1a266e000c666999346cc4002ce0008d000da800724001fcc9b246519132ac819663e00175000cb31ac618e62ccbb147018980036c001d8c3b0d000d78002018460e000a1000d9302c01825fcc2afd000628002997c5ee001130002b2f2bc4001f0bbaed000c72eaba17a5ccbeae5000a58000e400414b7add000208007a96c5acb6ad5000262d2b4400370b3acc5c16580069400128b1ac4591618002b40010e000ee5795d2beae16056e0018b000b02b2ac40017e00168559552aeaa15a54cb8aa462151800464000ca0002d0010480089400428a5a9500115292a414c51ca6a8d0010080086c00038a1a8500012282a01444fca2a7c5393d8007593c4eca7a750003c2729c4003009ba6d000888001a4000a499a644d131800329304bc9aa5d000bf8005e92c4ae000f5000388002212849c94a4d000a224a9212a48c96a450005a8006fc0033c8fa3c4811d800524000ba0002f001098008591845e001f10001022a8a11644c8ca24469118007bc003fc87a1d0002121a8611042e0013e429092368411c41e0014f000918006890440c82a05000a1800434000f87f9fc400fd2027e1063ec909f500047800620f83de0006b000ee800120f43ce001f9000181e2784003c0779dc3c8ed1ea76400340759d5000b91d2740f639e00093000788006c0e438e00190388e11ca704002ec6f9bc398dd80055c001c06d9b5000738001cc003a06b9ad000258007f0d434e001d8348d1800718d033c6a99c360cd1b26640030a00194328c980028c0024a001c2318c518e620c830c65984370c11f2601502fe000b1000e780018c00396001f7000f61725c0ba2dc5d96c2f0b517a5a4001160013a2c8b11665840031a001ad0003315a560ae2ae0016f000d5152540aa29c5794d0004f800244000be001a8288a1146500a427e0015c2789d8006740012c4d9350005d80061c0009e000130000512a4a40043c4992500014122484000744791d0002811a4609622e0012e2288912e4409821c4c90c2708514a4240026a00130208818005f0801fe000dd000590fa3e4000de001361e8798005a8781dc3d8ec1f875800304002b0398e500074800268701be00099000f180011c000e8358d41b0698002086819c368cc1b8650e23207418c418c5000b28002a06017e001621785d8002bc000da00076168598005005815c2d8ac17055800534002b600192148510a62840017a000ce1384d09e2605412e000190000d092244004202388d0000f80005c0045a0011610841800054000181f87c1003d800014000001d875000030721c03c0de002230010c06a1a0360cc218641103108a184003d01785d000e605a164003ce00045001018000982809e00032098250521202a08c15845000cc042104001840f83d000bc80069c001f40d8340701903a0c400172001b7000ef8007cc000c0098240501102a084001080781c0580d80034c0013a0010a02809016044001980380c0300502e0204a00c308042f801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1020000500200000000000000000000000000000, 0x259648a08040000000000000000000000000000) ∧
    ClosedState 279 (0x1020000501000000000000000000000000000000, 0x259648a08240000000000000000000000000000) ∧
    ClosedState 279 (0x1020080500000200000000000000000000000000, 0x259648a09240000000000000000000000000000) :=
⟨(br 137
(br 167
(br 151
(br 177
(pk 7 20 0xf6179fddf9b76f49f1e48aff6c532d91fa988f5febe18c3d70cc77879b38380fc60ca548e1666fedc6c0ba38298db7cde7b39afc5e17c8947a99ea0ee1c9cf33d2211449af46499f766fef2bfe37ca66f6ac3e36656cd98659b37d7e1d53cf27b2d9868622c786c6a5b67a44df3dabbea35fecc7447a8e74d24cfb8d64916a354a8fcc617c5)
(br 186
(pk 7 24 0x489a4bfd4dfa32cea47fac9fda4fdb6ecde2586cd4db837d16a4035f4f5bc68d0ea37e1acdf17134d43c6aa39f24498a9489314b6c1eb2170a5b6d70b8be7c4bd0807a2d737d375b27c13467a8cb530a4bc4c13226a0edf8056fcf2899e67b568c74d46b471fddf96695)
(pk 9 25 0x7fe7c6737cd312cdf5fde97f249f3f30f55066f1bd7e0292afec4837b64892a4c7dbfb4711d466ab4cfafc95633fe6f8700e24de9f23b5318c8f0f5203967a92f2fdc6077333c59e8a9c4c766f5747ed54935e7c8e3a87f51ecc5071479f44cf92359aa2e51470bc8f86490bf8bb63cd5e6aeb9af38d6e8717bfe6f23ea60d996b296a7ab4b5c867b06ce89cdb687355e235b7c718a689cd86a73555e9f425aadb4a89764476a8ec7ed7b2320f6ed567b0ed6749445d0e34d167a1f8c0286730d5d2a8527806eb013990db663a59acec307336254be5e4f94765069f45e87bd34836a307df7de6a2c8fc0525879e2f1ac2edb8378ad7350791f6550ea2df33d24ca9d81c5e6a03a989aa56c26691a6a9e317d1aba123b010bf53a26a83805f8d6e88d945530a28d483efca3bb04e8fa9a58602ccad6929ba1545ea6fb504af4767a89592b396744054e02806a342b551c02bcc76bf3ce8294f9f01496466dc5f6eda4b31d97b8d7a06cede6c202b5d656126ec14202af56c031af1966852f5fd19645fa9e7e5)))
(br 115
(br 140
(pk 9 25 0x6bef9736d56ba4f23e77c8e7b0746c5a36b5e1702d9e1cebb4e515eadc5a86516b7ec15930b5d5d192feac6232557e9b884bbd6714cf7515a48cef195e6efa9c2a63c8f5a93f5c53792d14ac8919adc659af4cdd149f942f5f96caf38d6cbf0747cb279cbf63ff3c4a96fe895ee569ba3cfc4df2cce5fa10ad1cea7999a703e51b1fa6b1496c0349ebd1d9fa3605a892a6bd995ebf5a60597b2ac1ae915e9147ea95d60b181ea2d447d7e8f60a3bd3bcb354d5e9145874b36d517b5c86730beb4d2df0ff51913d8df8f49e0713352dc8fba348d9cc725702da99f8f8e4b78279de8e45ca25a3a0d9abd8431d6e9683c725a52f796e3c1d60af54f1ace47ec86a717c2e5a5ba93cccf3dc8931ac9e1351354ae489c89e9305f72d1d03fde799ed11df994edd53549ea947f5)
(br 162
(pk 8 23 0x17c3cb3a16df2281ef60bc781f3bdb7516a8fcb725cf8b051fba176dc6fc2c6f8ff2a17ea6b669f7216863df99859b9f536cca1c12f2a7b5e4b983a990b4527e9f4995edd6431fa3d1f03c19a2b39ee4417e77efcd4da9659b14ca395d6a734c794f7e47a1aacdd7b0fdc9451ccf14b1f2a629aaf59da57aae91ce486b46de9da9af178ecb687d523d82cd82fd43533b0ef297a5eb257d24305efc5b8f3576659c48fdef37)
(br 173
(pk 8 24 0x14f1e2f1aece170c3b3c79ce8ef2dc4a17d4cd75b3d968be17b5337cc67b2da3d6763e7bada269b07ce0712eddbb0981cb6c1191be6de4545c9ae253de881f05a63582ee4df2d1cacf86ae8e72ccf6ed6992d3a896b5748df26b4c78df5b1afee5df0add8dff785e60a078f37c2f3e699bf7b0b3d44d45ba6fa1d8426320bb9653196a388f239adefbf00bd9c91e926f7bcedb96a881c8647e3)
(br 96
(pk 8 24 0x9585d76a9e77a93d4da9daf0bf3243c8bb4f74ba485a95a7a5513c81ed31be7935f4e153e9af3e39b2b1ca89485e4febf66214f25eb63cad77a6b986d69b3b31d53c0a15eeb92e4ca9e4f89a9fddaa3ccef2da1d2ba42f25d4c9f4700f3b35cbf4dd9a1efc766d32f3cb7624691a897ccf983c6bbf66bf95a153e4fadd761265da922fcd4d624b65fa78a578ffd4c3bdd91c7eae254f95c973ca48ae1e1247c1026f12b97ef70e96cd6be83c2ebdc79d751c2306fa92bd2d2df66510ea39e647b2090bfe6d307b54b57a07df91cb32ff5)
(pk 9 28 0x4c1faef785dea17c23f1e4b86d7a85ce66bae29b540b9112783d11af1e639b92a0be3ab4f5354723cbd0fbf3481f7e196ab90bd3e0ba3c85251d1ab92dd7a7beff5c27244a0f2dd7e4cacebd7eb0885255c1fee62f9f87e7d8856df70984c1c649f1f92885d66a105737ea483c4ace42704d5dd97e799aae47439fce35fac2c9b94f820763c0ed7bf4b47f0b304df724960b547e3b5b05c4a8f1d21ad65a9116dbe2dc9bdc3fc247b5177d29791e13f3ace07dd07c7743a8f4290be6d4d28ef04d512c2c9569193483b220c9ab0b7dceb842f04ccc7a6ed52d2549bb54a0d99863d82d5039c96a2817b72ce8e47b74d7d3440be99ab18a75b6651ed2b383bb723c16ab14c27863b23a89a96fa82e23c2875d9e8befb23fc7e2ceb8ff531dadb7cf2f512dadb66ea3bce63067046f9ac190712528fda449537c49f54723cf79e5b2c81cba6a6763a7b9ef678c47a55a37c2947a5307d40b42b512acf355ade72d048391dc64cf79be79a4d93c98d826097ded4207a155096e577e8742584f28af5153d9b31eec11eaf13c742e0199e6b0917b6c7c774df36d866f8fd0b2b8981cd5ba03eb87873ea1dbc47c69e077d5e6febb)))))
(br 103
(br 160
(pk 8 22 0x3a2a1ff89a3d9ce63f66dae0e42f490b773b0c1d0761715e13f8a8ed293e3c08fde0b83a62c7bde264361a39e59b4a8bc8f5760eee8bd9b517a8d6f3b4b0e445b6f922e40bfd7fe2f9be30cdc7f5db6efc5b37ce60de5fa84f54761affff9e245c93f8242c98e4fcc154ac6b0be2b304bd7f522559ecdb758f9be4f81548b6e4178f7bd2266fd4cf6e9d91e7ebf1b184fc76c666c3ce379b8f1f9ae866973348ac27baf50bf76b293c951d91ffb)
(br 154
(pk 9 29 0x35c12ed521d26d3076fc5fca139c3fbf89284062689a5d89c7d247de608b8c10749bde5d969fb146fd23b72a61c1777ee40fb26f99b35685229bb7390d9b7ca1365d646b19b26530ba2959391ac119e7225e0e8bc06392165e73bde5f8b7b717097142994f8d46b4564bb1bebf1797f12e8b40a8f651b785f59322ed3e6294c3c6abf571ec8e6bfd8b3b7684632f07f99d35ff17669fec17019a1bf60e7a232443374e4c3688fce1bfb74899b1b79c1b170ed7fff3fecabce4c39ab0bb76f37bc991761435279d5c59925302fae735754f7691dfacd98c37fd995157934d00a2e133f6911f6030a1392b8e85e43b5c764cf59bbc6aae9e24e8bfce2bdf8bbcb9906787823ed2f31f24e514a16f7573cf2217245291d52bf3ce4c57ca8af0e7219de68355e292bbfb7ba457e6f806a91762989a1c0565c831d14ad643afec537bd9e2629685967c914959c1b58655b3afce1716dbe19d346fe3e350598facdee0184e3c292ef3d0e37b76b41bca8b3470bea4a79ccd0936444748cf3e2a162f7279c29246779be9fcf23ab9a5442722ab28c9e8f1be03252d315bcb28e3a2b8a79fa9da45e6f260de6cd42ef396d65578367)
(br 166
(pk 9 25 0x134780e93c1d5d11a44d4df2512eb897320e92ca111fb586aaeb685847d5c952a68af0dbfb1294d453c66e3362b0771eaebf5ac5f5a129799b5af33cc1c77941781e956542fff6fd53c97379355d8a8f4fd91a85d0b48e080e0d81e62ad9761597d997bdae0ec79be3ccddfd95695036d7b36b1a92a6fb190b174889507df82c8f60bfb66c5ecaaba90b6df7226ecde5268aef6a2942ca99b16eb85cdf6d1352e59fd35cf35635da97eb4bffed527229e644b9d83a2f81c76a2c6e63d95cde05d5c94be02eac2fca9ae4da786c179116f28b695133281f76769dd9c628b80e947bd73cf366a4a84acdc85b364b923379abdafc0ec53c9333627823da6e73a27bad1aa6e5bfd8d47ddf9ae95109beacab3960b18d53e4a6f539675cec6bc912f25cbbb1421d9a8bcde1b2db7633a44f7ff6488a40a3963329e40682b041706ffb037fd85de0ab9cc05ff02d4f1d9ef7e6fcd8c1cd81c5e859a8065052ed67078b5c26768f7bbde179fcf)
(pk 9 24 0x748f9d24629996cea85e701f0b91539e74e811681d9e7dff61143c9af39784d8f438ed4ecd8a67b55b0d6cca2979d3ad42ef9202de63d766c766ba5c868af67a7dda6be135f04577827e66c7ec29f60bb48fd9c07c2d37679af999266e9e3993f951e5b508673ed8c4b90b0b99d9433d3db6647cd7a935ece53b196a4a3ca7e08bcf3edeb27489e5917859bc29b3967c247e6dff54833f5a278ac27825425e304bf2ad94f15d6d3e19dbe0aea40f1d03d693f9b2bb2f11e2e0e934a8b4d58ca7e0e54494aa166fa4f1bf3c8e42d6d3a633290b15b1f6094d85d2e42cff307b4a6e7d4f35d2a5361703ace4a875cc929f53c9779e6cc7ba6b89b2a7465d7cdbde0ec2d6937216c3178e71ef7feb99f8225c76cafb35d824dff8f617b39a6951979f32eecc6d450a50d99e3ec47174a83a9a269943d5c5fe65bc45a5e6dcba6999e4a8bff66e877dcfedbfc8f4a9355605b5048f297d0e173591e1d1cfdc0f4ab5ce89bb99a8060f23cd79531df9223b67806dbb9))))
(br 155
(pk 7 33 0xb83afd318beb3b75956b0e95dd6a74dc564d5e2c50fdbd578a4fb651ecbc7f937630c1a2b1d2695d0fee95e7261cdee0f5e2bead6ae8a617219a8bcb36e935e7479359f6d44a3c62dbd592ce980cb7564b5c73f8a6a8e4f98cb36bd65a6177b91db7fec0eff77e655b3ddc83a639d)
(br 87
(pk 7 24 0x1d9b6edbfba0ef60aabdfa2eb6c76ab655a137fb2a9d66dea687dfde11ed7e72f3dd5c054385f8243de22cc4fe6c763f559a9ecbedb0bd1d1e1d0793e0e4fb95fc4de9d08c9f609fb0b85fc64d)
(pk 9 40 0x4ac15ea0dda08d670795c0f0b1bf5227d6726ddb3617542a9910b70b4716b2583f8c6187f730454b067e448ee337f9833a617dbbcf15e75a99950964cb7a89bbd0b79a6edd6bb06acac995057f64532eecd3bcbed0b6e8faa937c9160b764d993292cd9cc2b8f057959f12b6ff0150e06b0464a158a4b6b3bafb4a9265f6bd0e66f07284d79a45788edbe489ada1d3719dae360aada671b49a7b4d4df0e7db377f6f50bfa669ab492750b69a4f4951dd8a11a5270415f6e5479cf18f11efefb55ccab764a5d91eed0ac3c426916ecc60a1f5559344aabc136e3c0ac9e54916089f688facfc75d9c6cb99e8591d5239c363248a1db731a4aad9b26dffb93e870ad825d2fd0e912752395bd79c3b1e73b7919cd3dba1de62ea9b7663e3fd96b628cef3d732bb5fd887cb0af32b8fbcafb8dd8a1654ae053dce61915827526f83dff69bf45d00d1f3e0c8138d3a4a73006f5bf37ef7de5e1a61c996bfb14c0ecda4f0bbdd52134707b3db700da6dfed4d3a028e86db7c178ce9350b9cd4f25c7f9af0e2ee7d7e1e6924ddba7cbf4dc6f3b9))))))
(br 151
(br 160
(br 173
(pk 7 27 0x44a7d8ab38d6a332e6342b327c97987bb377e4093c7cc2ec7d9ab39cdeaa33191c97711f88f4f00c96b88faa7a9cd44267ecbd876f127e492d52f335a68e3e5bede7cd1b3c6fdb398a6e4a37c83813221bd66831325c5372174fe91da5ef362bf42e6f46a1d247ed7d4c2f2f90ecdb7fbcc11ace2f8758f8d6729398c2ed081cf97139a7c3f476a62b)
(br 177
(pk 8 23 0x34871179bf1e7e2071959fae8e3f266e88e28e179f89af3f6956a6b6166b60274cfc42e3b5b1b6123b53a787e29547b0517b3c0348b5323b5e8fa299be59ddc93324ab3d44040ed56d9a4f30acda75c7e23c9ab1eb3348ea8b98669c486f2d2b323f6c8fdd85c5bc739a891cfc7fb07e8733c4204cde17e87e8ed4cf9c53533b0097a8ca2257e64ad8c5016a6b7a47925545af4febb1f5b82cc6f34cd6f8fd86d136b8a6b392a92973e42ecca893ee2476bd8ca337932f12f35ae10aef5b6498c6f133f28efd8f8e642fd533f1f66c922e93cd5599aa360fcf2556fd8d99bd6c549d244d8fb5dab4f1239a8ff318fc9c25173f5)
(pk 9 32 0x164aa36715f5bbf904ba551dbb1cfba489fb17c2cc3a951736f6e254a60ee84668dd106f53095476dcbc6aa3b6ebc525a10de3c4ae18b3435ad6c1ba89b661df92601fedae0263cc3b2950156731af476ed12b0e254066f244bd47a5ea7316df20e2ca39acdf148c56966d6d4629c3bd38a69cd99ba37f63a7316c5ffaad4c736ab784b892e9477a3ed8c1d6a9f83f65bb09cc765525cdf51135bd731c2f92ab6d4cbcd530e1c927daed4de63b3780a637f6047f765ae4dc08fdaadda4bd4a443eeabfb0913691783a041b23e92c3037cd470146e76dd46695a542fb6ef926d4d6c1b2906ea3bd4ef24927d4bfc790dd25bb0bbd688b3732cf27825875c1d00c5f8f1e3e4086d9a47c97684db3796a6b39cc3b63711a4be8f0fdfcb363f6edb71599b04ff6024b85cc63f18cedeac338b55271fcf)))
(br 90
(br 202
(pk 9 25 0x21c91020f1752711e7c93471e37a742ef523b169cc6a789d8fd70bf53a921c8e3fb031e47fc94f46856a6c71db891f7d03d2a6a66bd3a758524de7a979829329e7f92a8fadda9617817259da88e373c8379f7c896471336f4b6bb76178f2a4e3861754612937d0771c35b42c32d899f8a77c2e5dedf1bfd426df61b35ab28dba217d51c71a95586cd4518ba97f2393532f9d0bc2451d3eba1c7e6f7f64a80c79270fbf2f53a38d49c86c3e39519ae95b21d9241f7306ece23e5d2cacfba590f01d87ae59257140ed3df62cb768e9c72de4eb353ec635cec3f73e6f616a254d3bd27d52e4083bda249a80aa5c9a6b6632f067b292874ea34fb39768e6b25ed70edae2992aed43aa4e69712ade1ad5bcc8fa1c09ba0fb1abfc1d87d4429b6e4a92ef891c3635e1f53ece590f0e43ec61db529efb0bc971dd39f3ae3660056d2aa7769d58ab2a31d9ab6eb39ccd787dc78c018f23924df262dfc91fb701ca5fc9fb1f3525b03ee85e26e42f9148e630e8fcf672a5b76179127c3cf916eac2fd76a6768141eb3c60bea5c60f6a6c738d1e4e2b)
(pk 9 26 0x2d899c956c64d0b8749f6e8e52a7e255b61bb75222f8561713023b056ab873375cab9d006affb7a9cc359d6fa8c11c75b7460f98c39d1b7d0e6f0bfb42f9d41df84acf879864e87ce60e62e2fd3056371177617d2c3fcda1c9f6f0bc9bfb31a77e439c3752dfd811cc73d581bad85d3a361bfe44ad187f194f03b4f3289179964925cdf888ecace0d9cb7c678eb761705e748eb29f6a39291acdd5b13255258e2e497314d6713469c8bc3b6a1f8db146ade0bda82cc7c66e83a2e2f079be26ca6a0e0de3bc6267b61097f6d73186c630d8a5919d4f6269163aefb6cd8527d3c1d0d9aa391ff93e44ff18e8bebf319be27566bcf61b81c8ecd98c4c6b7c96dfda7d66ba1a10e9e6fe4c7924bd2f79b5324ee8ba51bec87ca65c29f375ea59e4a3d480b711c7b76bdbad7254ae8e9c62e0f12b3e71a38e25f37c0be1cf94ab1bfb6bdf810d4bfb1bb771e12bf28f0487d5847d6c2e6f91c0e9d5f9c8d93ed40d1))
(pk 9 31 0x32f1b538c6fd194bcfd2114ee9e3541b96391cca366b9af7e72b391f5309fd37fcece3a5e28bf3b0bfd4df41955da9f594db24d4d85c64f8dac8d5c522c70f3d465d4b3b9d1af257e797f64753c29aa9c53a8303d4814978d7e33ccfbe4428f396a6555f91e8d061b4ea575d3eb3aef966733c973b2b3272470e6f951a556714e493a768f7aa44df6a611f746caabf79aba7e718fca7a4d19533e53c6da4bf4a9c7db0e21ea4367907b5c0b7d74ae98ec992abfb3979bfe2f2291cdf4388f533e43ce9dbbfc055f810d0c9bf38ac86ad4eef8ce57f8845d249fb367db29c78c9d8f1c567d4926acdb0b53479f6f50587ea31b2fdc66a9141a35950149a87639fba98993f524abe7487ebf30e9eca02f4ebc282f01649edf22e9a87495718e6721d5753e6a3f8563e71079f649b21b24e6da5a994bc57f617816f1e47ea943a7506c7799bce44785614f947a46ed3f0e049f35fa5bb6544cf25e01717ab190e8f0be7c364efb57a98d6717c6b1bc1c0ff8d2a358be077a98c74df7c88f0117c76d4c0e3ab651d48c66a0f9d35d8a4ab531086dea8f1f9be695b7cd901eb3a75eaa9bd31aca8d3becdb537113ab09)))
(br 155
(br 160
(br 140
(pk 8 31 0x6c9f333e27363ed5619f3a442856ebccbe48acb5e8ccf3585ffb70679f6b63a1c477c99fa45935b55956efba1caad08b99e5ba15ee875de354662f01f743a44ba33c6c83475b0256b0de7fbc3f39b75222b0cdadd4edd37507f2eb3c9a408563f1d2cc98db0be66abc5fef91af74c6d366c0342b1f14b3d1ef7a8c66cfce6a9b75fa87199dce6f26abc11b4209b057fce73e8d419355d43eda3e87e6f1baa16dc6b7c8d554ec99f46098f05fdbd31ee4c377ea3ea3557b4ed613f78e96d682e51f30143856c72dde8b59f259ed895b5e551ad454687268faff9bd1abbe7e2d359723ecf70b9f1429bdab1e0bd123a4f1faf5828ccb47fa0c13ef5adb62f39bf)
(br 162
(pk 6 22 0x108bcdb1097c522cf09f27eda62cfe5ba9ba16d097efa24ff9668d178ff4ef897b76ab2a872d3f62954ae53e9167858e9de8d438ba3314b545d6c571b90f7a4aff725395adef)
(br 217
(pk 7 24 0x1768ce63ac7d2769bdcdded08cc9f92f71fe939e48fa9e29953198cdd73b9dee735a473dc7fa4ea7bfe63b382fc2b67b9fb26d30719f612d7ee5512b2285fa643d727dcc8fef158f78af6e7b947e66b178ad856d719d90521325c2e911ac562dcf1d0576751692387ed75b27c7ec613024d17ed87316c29f8bce2de0e7464369269bd8fb42c75adb719df5b691bf)
(pk 9 30 0x120ac495a8f695e91f6a1218e84cbe67e9ffc26ee70b7ffef7b81cd1eb4531ddb6989e169cc7453c73fe8f93c2563b9b0c2eb5856358f2b4cc14d8ed22bdd512ce5a0ea5f91248fffa77a3bc8aaed27a8b0dbaf9b3a38432f89b0da42ef95b0533e31e22bffeb489e475756bbe8256cc693c2745f2b2e4092369297c48ea77b7527be5467da8b1f1ace2b5a3c8e2d7cbdcb3253e5c544524c264312c6b149c48f9e5eed763b6c959e2e6d92f4e61c95e9bc7e258f14c5a8eb20584f6c746b0922b12c6b48d65afda8c7e2961b5323eea1635fe7482f935b12cef8d3f2db42c5c9b96daf66c5b3eb12faed4ccf3f35d550b5ed3c2d7bd1f8a923f6bbc8dbcf93cdb38bdee6a36705f5b5e2661f6a33c96c75a63f17c29127ce90bb1895a693d50a3ead6358b56bf7784cc77d0d6e639acf0b593f1739a439ee7d83ae51f9a7bffed33744eff39160abc5ef6dd1839b91d6e8e79a7d89076a1bf))))
(br 174
(br 145
(br 140
(pk 7 26 0xeb8d8faf43f71b3d8fb995c3fa267fc91cd31e095b2c9acf947d582fb2a3cb79add71b3c118a4e2c7d8e9df511acccbd55b903b5687391adb6e337b0b559405eed4f9433cc755d39aac56577bdd6fd3358c04de16e2b7b98cfc8a292d8d68f6dc9aa2f92623c4b8efcaecdbfc8d65e38e0ce32f9d)
(br 112
(pk 7 20 0x1fb3f370927f5cb6db937639acabd3e5b3fd9e559482febb1cdecf5af6c2ddce681d9ff7057c64383ae317c948e2b67f9e3aaf21e6ed310bcdc62eb3d7ed091d9a29352d84ab81f1c6acbc39dadb6439adc74473137e8a4d59a5b9d)
(pk 9 30 0x33679b606e097bccf5c56c7f93363c3367d7659ca4a7e8544f96a1679ff9e331db6a2cf14b29ab9015daf5d1ea2791d986e2fb215b56cf3e5703315cfdac15c38cf399f1214f12e36acf99c85aec048cac87e47cdacd45f219e60d9648d7339aa3d7acb8d79f3fc798955feaba17906f37bd0aa7a3dfa02a209cabd43eb9bdc7a41f9aec7652bc927d1f57665c7f80a93aaf41bf51a8715a883eab27c0bcdb7267e9ad3a3542442ed896571747eabc7f8657ef6c77353bf364e41b4536ea5fb6d9aa117c7e9df21808d6bd4e909a62785fca698f23c9ad8ae3b33b3ca95c7f3e4db3abb32e252d6372bb42dbb2b3c49e6858711af3f9b2439ad3bee09bf1e413399f5368f228ce7ecc8ba938a79ffb8ff09b328f59f30cfa63ca0c849b8164febc298ef7259c69f2f0bd1a8f698fd0faa6baac9f3f718bbef3559501625ef4eb5c6bcd9ef35f551a2f4dc42c3fad4c8fa3f5dde726ad337ef55facd8490a5f94c202f5c11b3565c6ab49c4d0a3fdfad4d9beb06affd467de45e12bf1fe2eb7815b3e7def1ad0e4d79afc5e6fbd73)))
(br 169
(pk 6 21 0xca875e22ff04601a3c5f6843a571cc17dcda63a6b1b6951e24736ed4265b58e73663738de47897f6229ad6b47c457f6e319cef8e4246b7195c3c09db1b9efbd)
(br 69
(pk 5 22 0x2f5986effbcd451ff25b92bfbf78a58e6a35954de4d2b9c96d0e7cd9)
(br 166
(pk 8 29 0x19b545f15b5c5ea7808a4f21b9ffcaf30abb7466bf118ae7f83ab702bdb059327ec96601b4205654c03684521eb39cd56615989baeb598d9b1093e87d60a29573379426934aa3122d65f0ad57e9842b6c373980936559268e99751b4c15e0a08da136eaf09f706f7b86e573dcc146e9df46b1cee7198930e6c9456252f519327e0c5fe01ac9372a3150a6add43b420f0465f41aaf63a3c4d6c63655ee17eaf4186e6b00b8f39b5c52d5217945726f704e391f46138714fb5e57de0ac04c68579b6deef9e3)
(pk 9 34 0x19892cf464ccd0997c9a1ed300da1098dcdd09179679e0a4cc124d5c0df6ce7dc07b9631828787fc3c984ad6d32f90ee58f101d17c9cf966d359cf0bec62b35c79b9fb8bb19867d73a391fe9422ff5adee9d6989a1d518900ccd158cd672a08507cfb75a69d5762b79cf1438cc7f8488f12aedb8d71346cafbc5914b1f38d1ad64d2b8569d47d31f19fa2af0fcd351b9d0fa8af6d989d0f8f6781664b82bdef30112f359e577bbcc6f73b9db6607a3e4cff87be7cf7acc3de6c369b3def9a5f15817f349a7e259a89ab1ecf0e02b250dac79d2fb990ffd8871d479c9ab1d57bcdfdbdcba02c319bdeef47d55e3f6d98ac850f26773b1c4f87c79abfb5ac1fdb127736b873db67bf5bad512d8f3efeec89f26db15cbf4666b6d1eb61eee76b17faf162a779d06954be453190c1e3f675ed89687d6eb2a08cde2cc9f0f53d9942b74dbb39952e8087fae6d8ffcc0527d4506d3fc42cf84b05fbdee4c2fb3cc66f00c862f39ab8cd1248d5d2cc5feb3b7486259c4e66fabc567bf6e4d6396c1b50fa5b1fb6e852f1a363d91b81df7b8bc4b2d95d78d97bd8e9de30be1844d93f2ef357eb145d38a3405ee877bd6b18a5f9d1bf9)))))
(br 188
(pk 9 31 0x121d38cc61bb8a0c1e859af9479d7994d7fb491c41626e5449976efdff1ad0e79cf93e1db205c498cbbd0ef79ffbfab17f46871ad0b2e8b6c51b15d7e1b8f1ab92cafcb3240f85c289f0235acb750b4959c37ee4790642d5d0a6af971b6c9a5546a1ce6fc872e9bcc66d9d6256b42cbc42f1fbaac733e3599a1b4a98be8f79d8f9cd9730bfa3106d5b6a7a49c89f399e0dccc743513563adcc38d51c85f71ccf8a46b2635c5d7e1b3780a1cf3f7de85ffbb8d1a7b0dd6b7fc04a31989cabd6540b37b5303313a60117cdcf6e31ac2f78dcdffa323fdc34e8c5c3763b2a9f3dd942b6f5c2f2cf18791e026f17acb6d7bf2097cadb1479cfa1546c7a42bb51eee64848cc05d5b1f5e9c66b2f45c37cf9256c25946635bfbb22ad978d86bf5eb98bf725b59ae8d57edb638486d2d8271fdd1b70e9f26718d6c7c24ae739e3357f263c9f6b85e7b12c531e916cc6bf18ffb47a59fd96cc692879d)
(pk 9 28 0x2fc5fed9785e8d26026f41934735727d470e3ecb6e3a586efec022f655d9b6e3583ce5a61ad0f477a4394b9fca1afde1834ffb34695d06fd0bdbcf90252cbe0dc5c7fa4e79e987e03ef0bcce1bf34061ca591d8d95fdbce722b15c7c8dc5d8beaba33783b24578717bce0f35077291dfdb14e6c82b259d0d88fab07d46dd5f978d585cbf8fbead6b398c522e9ccbea504cf90b8707c2b1d03c5215deb42479ac2f685a8a3877bcd54b30c57c60ac2f640b86e262f2970e2fa45fdfc9aad8c6e30ad6674feca581473de0975dce8d8a174e9ae12c62f1b7f23718d1cde26ab28c6a1b91c8fbec633507b95ea3efc3944f6dc6b4e8ea3c09f285b351a92c717bf44c8a79479bc0466ab3903f8c5671837159c58a8f3948ad80227fb16c37789630b8d64d2b824569d21f8c5b84afce6633cb775c228ac6e1765d21dbce31cefcbc0225f5ef40f80b8848d3b9b1e47ff609b212894762d2fac23d6c0bde8759dfda9edb39595ea8d0a4ac51b4369))))
(br 159
(br 160
(br 120
(pk 2 2 0x19b2ff7)
(br 103
(pk 8 25 0x1c51e9137c4766d6b32836bbce4c992b99b7130c8ff66993cfec948e91536d3ba170046eadfed270b4d279fdb7e2bcaec3ade13f906fc12d93699be3305ffb16e5f6be684dba6f0eb49fdb7daed0c4f11d376b8dfcab3cdf5235fe64fb74b337c27a4fec955ce447cabe447171c6a7098ee7ee54b36d3ef05f4724a503b499a1db249dd9bb47cc2b45b331a73d3e4a5ae6609af9f530b35c66fd2d9997608e7244bd4bccc1c566cc6fedf3271bf853eeb3cbb5f24c97c2f9334c899bff95ccdf9cc71366cb4ae6f9993ffa213dc63bccf884de028f34e579279d228a6540561576f92bbad13f76336ccaefa1639dbbb3f99526be9feca92467bf49bb5a477c9c813cccd7bd6c438a29d24aed2b5a1625916e97c0f1c715f05c1315f29113632f)
(pk 9 26 0x25fdc33f5fdd7d654c2076abe51a02fd495367ec66db6f7eb95dfa924d8a79b19f35279d6cf7a39af227f6016348f69149deb5e0979aed585899d09bc26fec2ca497be5bf952391e20f11f84f42cf11485b36d76fb2a03a587b349c858e99b5724a3893f3f4c0f1d088ff2726612b548f139cd011fbfb23c89eec14612db749b1d0b79ab84d976d81b9367a44be132f49eb3821fd979c91ccd22cf8d19b1fa4a4495f2724715d327679e7bb2edb3dc5ff3469825e4da6019760dc15e2670537c3ad0b3dfd91ce47fa6e48edda6b2de1f93742cdfcd7bc381b8be6d99a1c930b6921687dd0dce3fdbc9ffc48979c96c0e5a0f16859e8737b048f526796d1e54c8b542fa3b0b422654b42264717666ff9861cd573309ffbe7c12c2c9bcef941aa414257136a8f8fc98ec65b27fb50685a3aaf2167ec85b7c61879159046d317)))
(br 174
(br 145
(pk 8 28 0x43a746fc74965593cd9f842692fd76b5de7061b987de37f19fa8e182c1498ff6f09f9b2885db2181db714d8671e30e8be029bbf46611c67a6d8c67b6c661dc7773b05718834245307db61d19a1dc4c60591dfa9be110acae6f5c31daf6726cf23e7e22fbf595be1c49986ce3e2de43f198fba29b6e3f636dbf9e4a1a7bf4c25ffec2161684662fe91bdc63f1fb733421f8dff955b791c7ec4b0e80c1d938a7d9c8efd39be5ccfb532ad8e55b781da9806298cdb73cdc823718de9de773a4e72741add0cff5c6260704626406db8d62fb532be781af3c4d57b8dc407de19a39bb9d2f)
(pk 9 32 0x4c47931ee666fa7d1fefd71e39835d305cccd9c767f914e7c71d36ff596dc09c154be47f83da66fbb5bfc0ff7fe3d5e5f3cd824c81412cabdfde0dccd1e5524672aeb7486730cf6e35b1c537113efd3326c13de0f7997c4ac7db1670f1adfa29b6e075489d5e5e2dbfb983fd812df6dc8fd3549c8d63997d8e0bf3e95ee63ed8c5f7de95f3cc708c67b7c4b14da6732cc5f1dce1e571ac11aaf6de909f19784c4f8fd253be4c95838ea94ef7cb6e4f8497dc6cd7bcd3ae55871ee6fad6373ac88f97d5e08c1ec1403c98914db7199fecf06b97d296e333077625fa08da133e15fded9bb2535dcc5319fbe743f27c553f0ffad84ebb3a6e8d7e933074b4cd52f12e29957bec9a50e2f60eb8c19f2460430816aef48fc9b810f43805578fd06c5228cea7ace0b4c27ae730be9449bb1fb5c1ed3218092f1c2cc16938fe5526a83bfb1f8d2f9262425b39b9c6feff14db76980ade698ca97fbea647))
(pk 9 31 0x37bde7b6f32adf41ac95c8ad4d851ad71f9822e3fcc1870fe9e634adfe330933ff35619e9a74c1ca3780b04c6c75969a168efecc17983387c8ec6ecc9be29a982c7976c781e7b38a7495baccb082343b8fe41b93ecdb5307b148ac27f9f9834f6b8632f0253d3a0faba2f8cc2e6faac7f6447fec6097e5a59c46e4f3f3d5b5caadfe02a3d8edd823591fb05a148b0a75270cdc7b5d57f26f63a9ec2243f6e49d174385edd936a659cc68e3e49f1866cf80ba74eb791e248a63574041f6b9ca4e09379da04c65ea79c785a993acd47a595647fec6f8b5adbe52a0c03c6c1488df2f85dee0bff207266381d1e129defed1cc7719985e198bf8f763de9f5319aa5a52961e7337c4c0466fee755c1f85f20cfc074f85dda2feb16ed6250a6f6a6940b5e9cb8c8e3359e1686cf69)))
(br 115
(br 179
(br 160
(pk 9 27 0x9a717beba9cf2f91c4bc8e1b10abac7c2f8f2d5e9b7a992e6db18257fda8aa5fa2dce2f9489d9e6ebbd4971cb189fd71e4ec8ed4dd6cd170bfc2fb702e3adb5f91c0e1b6939106884e6393b63e4bc2ca905f5ef7ccdb3f15caede8ff9266d259a636b80a27d0bff1d88f7a02d38fdd6939bbfd2a9bbcf27f69a65c00ffeae9160dc13496b0c7fbe437319547639291fb6e1d63e5760d6f97e63615490a5e0ec780af72a753ed0768fed6d9c97b3e0b8a100bae5de3f217dced9b4abaa129cebb4bdc9f7be6c798eea65a4fc912b535ada5fd9c5f2608ded86b3fc12eb86d82373dca5bb5716b1b9cdeadba4be497de5ad970715a1749faef9690d91dbe6bea8d70dc50866fb3496b8a12835a67d1f5e7392a80a2eccbbde359e7a6598e6aff12b2f0b51cd5f79cdae176a6cca4f3fb2389af2b9c5d64b0b3fb5abf3371efd2649e3da66ce57eb710bc32d515758fa3fd4f797f1f2459aca39846cf530d7e8fd74b8f27e2d17b19e6dde089)
(br 83
(pk 7 25 0x2faf792436dd925a8ba165f43a4702e7e36f749f534de9c4f5698f3cc988f7bffdc69b5a9a49bf7e29ff247dfb498d25bb60892fd0b350db53617bf69a4b2d4253e3f23b536160e5199d28590bf3b5347bfb49239c4d6d36b3c9c4377588436f5429f27e926360bb4359d9beff89bdc52dd91d3eb4f7a5)
(pk 9 26 0x6b8d7ea352c8fce5d6ca36859c471ddad3ad1c396a7a46b6ed227d9c48ea990bf382f590beeba5d6f391c3654d5086e6fc286be3329c6d513b5a53486852f5967399e5fdb5c3735b2252ff18c48d6a2dd01f46b091aeec16b5c654f6c61eb0a2d56eedb8c8ef516fefb2a95a91136ef3adb77d0df05e5b0dbcf49bfef42a9cc63f49759c69582a9b58ed237a0d9b7dba7136c74f787bd4c607e085237392d6252816a93df44eb913cc9afa35825637e32a7b736d6437389c96494d2760e52ad1ce4779c5e730992d49474c2fbf11a5697f9a56693ca9edc299b136657b7348911fd43bbd09df7fe28b55ef1300d7a125b28edc6e06fc6ed54aba2d12dd6a953539be5b713364f29f2251d23087fd6b5a4d54efd25daa3649be91c9213e7f911fb6712a83c9af7bb45daf5c6768eb1f6a6f739bf06cd76ab2125efa9e7527ca39afa9a49bb696bc2c6a6767695615e7bf17)))
(pk 9 27 0xddb635df2db178cec81d0c7cdade6dbdbb0685760d99b412c6f1f4e48580f0b61a9cc1704b21e9485eecd7f706de425b3246a5ba84cd397cc2a188e6a0b036866b7a542e62e7cb2c88a742c1f48b5349356ef5931ac6a55f5b6deecabc5368bc1efeefc18d0d5ccd4aecd841b2f7bb76d57f6cbda05fcd970d75743174e272aedfdb289c39f352d23323a665c58faa5bb0d9aec1858d6876511453619a99981d0e6aab42f4857351d2bfd285b75f45d2dc5e71608afbb2fe16dbdd0160be90be1c6bf2473374f6ed823f42ef40bbdf4d90bd7e576d44c6b653993445b304dbdacc6d72c8e957b6fe6070b3d16a59cd5e67679b1b03897f2471b97a452f4edee1dbf074798dfe586521f8bd4f7f6590f1da3eb06a11e7f2ae15f366b3dedb077f047ebc46b260796d970761c3b76e07f96a6471ad950ba92a485af5aa1b325f786bbf2a7074ad))
(pk 0 0 0x0))))))
(br 145
(br 127
(br 155
(br 108
(pk 8 24 0x47b28ff64f95b3db1f20eff4b0c7bcd59c0dafe5b63fbb4447bf875b7618ff8e02dd657c402e8f59a4d6290b7473cf95f931fd56634717b7e3589dac471591e63dfb0cdd2931ac95d260ead9bb9e593597eab34d94880b2923e57b1f67c691a831f166b3e7def6dc8e2fbe51e2b5a1355a350e6263b37e4675f83c31dfd16bc0697f9431870ae145a87eb0574159e9b8c715c87302b6d82ce639decf88415fbd7eb537078e58b14f61f13e8d19c66e7b6cdef19dba2b0676d9353bedbace4cc5bacf7f27e3d6915d60f3da6ec54a16b99ff3cbf88f063f91f55bac8e728f2dcf30a22fc808f2c4b2c62dafc0d11)
(br 110
(pk 7 21 0x6743a9c629f926579eccbd42e7922ae632fcc4162d4fd758a2dbed373775e628792421f1ebb797e83c93af32e9ada65626322816dbbb85b871fe48d6db84b62cf22a6e83591713e05fcaf42ebf7eaac447f128b6c4cec367ad67226fd0ac637e08d59e525ec791a62b01a93dba0f69254af136db7fcfb32174dcde873102395f9fc4c1d572d4fa770ad53)
(br 103
(pk 9 32 0x1c4f60e97e3d8ebf53ec79bbf93247c936c1ee4fede68e18dc9fc3e1222772dd00da163914aedb1c88884bf634f9cc5f4a12df8e72b9abdedd1035e2278f126fc22170dc42b3a7d1da4cb8f6e6fd3b9497e4fbfad189c98ec87bd2b2832a60f91d032d61896d62f8acb236c443a791ce7ce2eb7b619a8a5062fa3c3691ceefd49219cad8941f3d8b4ee818ad7e5f949fff37bd442f9e6d91e65734309d9abd43bd86920f60d43843dba7df6fcbf5f70532ff6fd1fd9cf427306654505ffe3f9769f23aaf0e4bfbe89da1229cd2996c8db0f3559315fce61f1efde0bb425f1fc56490af3c1bb2aaf4186d2396af524e486b7f22db6c5b5ad79ed6b319cc873cc45c9b65a5f3cc83934483d4d7e684f2c4430e9c85621c515d269c8753af42b2d2d80a4bb8a3f3efab)
(pk 8 23 0x4955a7c6b398f1ed28e6fc4b06396bfd1a255b894e70463f5ef74ab5b1ef3c5b23c3c5c07cded60accf928e6e91d068f2da350edb69392de4f2d0fed5b62655adc5af23ec4e0354f045ca6e3cdfcfedec1e5a13df986d3016c7926f4dc562b9fd28e8ff8acbd53abbcd06871889cd7ed4ecd61a57e97bc40c5666f58467c43438c7cd3e159faae41c97bcef5653c2704f56f7a1c81dfb49dc847f3053367c4e770dcb7679a76cdb7930fbd69e6659f4bf2045bb22ac04eeeb40cd4819d6b43e1767c381f4a51d20f2ac5637e99033cc0aac4e3ce1235f6c63f98c798f4f8742b390ba0c7303c5))))
(br 179
(br 146
(pk 8 30 0x962cdfe6b22ca51e1b8231798ce46af96180a3dba08c4db77e9d12ad8e6b54da89a1086499614311365fd9dce6458b34f4abf630972acc8bd4c5f9d811462e3c6852fc96f3439fc928e6e4b78e07d1c5a2b03e7578b0cbe791ac5a4f5adba0186bb26f9bbbfdb673536536c60755e6ed112fc967472d8df39b1f4778e735246aeb912a4e28f7add4cabcc62b3d02404777e72c7591e8b817d9c1e47c7602bd63656eaba255992290272fa81ff21b9dcb68f7f6797b)
(br 125
(pk 8 25 0x8f8bdbac37b0a7b473989fc72b62fa526ebd39bf2a6a21ac5c593586d8b165efd47b598f22c2e11839630917bfb3fa7c73932b26584b767488f7f245952b48be034567e91b95688eb39cdb72d29d3e17eab29a7080a2f426547ad9165b4c8fef616e9e8b4a01091162405a729dce87d17c068ac0af2a2c5e2ceb6572dd85274a028ff32febac068d57db143a34df64179df902d5980b4f61ed0032d47d862cd5f53b55cfe692d12633d51f0a097237fb4ee86cc2ec7d4d857cbaa769082b0d9bfb5e32eec29ca898c85f51fde50add60683e67056758570a7a99f0cc7c8703564256e62bc9f82bc58067f29c45740b93f4af842ea649d5b93fda4f8c6b9daf42c39ab578e4b4fcd3c53f90e6b379947eb22b3d)
(br 118
(pk 8 25 0x9e4fedd63e2fdabd8565a319fc3e3fb98f68b55e1581621396d986eb3bfb2d9fc1b879ccb349f1e07dc5a5c424b775af5284051a0599708ce6587354bc053affb3481a63f4e3ff95fcde7f7e6496a84a9cd0bd80d04fbcf7ad1581b4b5e4f64c9fdef6d85ff16084bfc9c7fc9ef06df96938899c8ff7985fc789799cbf4b6dd7b4298e88f39176b42a64a20bb532656623399f8fadf91c8b57f87b8f3ce4ec78a7162f83c6b2ff29deb4f3ce687e4f62922d1e50916a98369aad24b91c91de763388476dfce8b7f0bfcb44ce3e1f08fb19694feba4ec6e8aeb50f8fa34b6630b91c3b727b30b5342e2db3f91a2b0edbc15e93d)
(br 174
(pk 9 25 0x5646cfa5850fe3be1c2b238e3ba5762c15e9e69e5fa0568f389c98cb77ee68115d88bc571f897bc4f82b92014f78aec80faaf9a1ae2c9f76c01f5bf9a8b0585098ea8c47e127547f98c677ee698a1d1e790a19f01096f31fc2f31da7980376ae7111d969a52baba26748e637348e8f3b0b6e68ce7e62728718fcce2d533524ecf21f31f37c5f574aff759c51e267287a207d8647c6a94807166dffe59cbe7936e37194f3670469d6186e2b0fffb479bba479b9bfbc70763f25b3b6e6a4c1536f8ddfc29693562d6c4ac4f3a3f24fbad1619c1643b778e3da18e7ec90efd6abb5118730f0a21674670dfde3935967ccd56f2456b8d34c9db24ede86b721753adf277b5f22757397c9d03a386fcfa85392bb94aee9e84ec16f7b3ac379ab8df27e453a632ba34deb61ce7cde077c8d62fa4eed4e91f59497980923673f807de2b3d)
(pk 8 26 0x3c9ecddbf594891db66d9c56c1f03e2c75c59ece42404aec2c51c4e56c5e7abcbede65f96da1034693f9f3483ffb0bd257afe31f8b7c8be6f86e171ac527c898ae2b9d8d7534c9eb8a0de34dd4730e14c5bbe61eb1325e665bc256c7e707fcd7163fb70e7e743a3bd674f9a892c9da778d6f93faced09be9114b11b6e6f17ba84717c6d6dd7e734e8f9922e0bee8d606d79e48d6df1e049d77feae4f56691dfda7c8f7f6dca76348b74e2f60ebf5929106d8fcd23eba32e3fba79d866b24b93f1f39a7b01a6337c79f37d4e5bab6179947979f1f4ca444cc78afba31d5e6547df899f937c525b05d5ffa689a47bf49c59adb46a4b6ec3397a9acf4942b)))))
(br 187
(br 177
(pk 8 20 0x79ad3b9da6e91db8b5f980a79021da6f0a5596ac9ec8e29b0d0e5e010e7a843743877fd8ce770ae0631976074ba6317a6eb2082bbd5a44a7ea681a7e88a2796309c674902fb3145e6773b2d17728618ba9fa2bf2507ccb9dc04ec5ec43b4dcbfa202853f0084e5a9a1796ea9d61d8bdddd9a6e818633b2dcb4161753effa1649d9db4eb3ba6e5fc0c5e047f17a175324e5076a7bf5af2d9fd1ba9b2bb33badce1797589372d7663db13f21d569b99c1782cc5af03e142ebbea82ec4ea73ba8a6e6813929d8fc2ff3a34511fdfbcfea268bdfcb61dfe8967c2b26f5626ec69ca7b1f10a9d8cfdd5c5)
(br 56
(pk 8 29 0x944a239a96cf6fe212a611d0fd6ca8afc0435259ed671aa5ca574f622eaf0f839949544a9b1f1f16763f44f7e73325979ecf0a0149818046b8fd58fe1d23a06ee01691b54b64aca9d31183b7e2ac1f7f2234ef5fde231d136f1f5ac31ce47ae9e48fb6e2fb1ce65e23af32232ccdf1783c81a522ec8fcfe7b2d618bffd496a6c51f8bfd3e2f2d83cb6ac0e6683ceeab0b9ec761d17a0757839d2d9de78f0fdd68b03aaf6bd1e15e7cc75b09d1724f61fcdd670b82f86d4de6fd53857923f799bd4e9b8230b8105792a85641e4cb32eb79cf6074dcfd530ff288f032063fc51fdda0fbb93faa2b)
(br 45
(pk 8 27 0x43075e6b45fe7b01468bc6b129d968ac7613afcd5e6fd3bb298c1d020af541597e68ca02febf798eceeae27d0c23be5e6862bbe887a1056d5076deecc050c9596af0ec1df34280d4780bd56525b391ec7292fcee2e2adffce5f8779a2f9beabc8ec78183f6a80afd23478564703e29f660f6181f27c561380b2bce034ee21c79d2493a40e3c52f39fc0e4adb239d97faa3e606de03dd676864d2073e54c6a4ab39bdfaf39fc8ed57110eacc6158ffcfafd560726aceed3f093d687662c9215c762e3f07d0c2b4fb2b566e0fe77f391ca78393be74b20b0fdad3ce6b2cd59d8c6571d3296a9e85559f817aff34ed5665f90391df609c7e9f2164b7d1)
(br 34
(pk 8 28 0x26ffc8b9d7661d8ea350adb9d67eb21597e3e23f7163f5717c47071c7ce5df7a875860eb5574d4dc471dd26d107c7910c0b147e1583f56492acfdfc716f0f233bae8aac8ea730c0b1995f3aa6a9ec8d02ab2dce67f3cebf07a74f6239d6b755d1399d98ddc6e9efce5e2ba2c99468fc4d7f7bc638a0ad8d64b3aa0adf25e1acec478eddfce3b8ef2916f38570a0acdb818183aca81abac36e90e8d5e18a07166315c7e0f7f7ab0dbac779d28520dae2b46302cb43a2f613dcf91e8b596a6c56a8fcb28beb3cee663354561db09ef28f666fcd105651f3c29d63f61bb33fa50ee06329c7356815bb98b147eb5a06650acb71fa3cd48eb46f4c8ee0693586a23b67)
(pk 8 30 0x717b19570e38b10bf532addc79cedf2854585de61d19d4f1753f94a79f88601770de717f3db0c71bf1adbb44432dc782bfc98c5ca528421fc9f1078e2a998efa5fb427b2d92c5f8b9f206068b02eb2ddef3d8ec3b4cbce7c9f83f57a2c703efa0ba6a34dd2f31ac9fd3ec39d18ea2513bbf7cb6d3eb38e9448fbf0707c45a19dd0ac561b1d0338b5456653b7d5aa15aaf7f60ac372dbe40ace3382ec65389cde819aa7c5e7f07d1fff127455d77ff15a4a3b4ecfeabd370e85d6a3176811fa4968b6c8efaa0f83f7f3bb540696a4d9ccd4a3be5167685e751591745254d5659d6e7649651d8967e07a8bf5e677abc7765c8187c3b7111d7e4a9f754cad555e42addf6633b40c5924710fb2b54b40680aae7c45813acfdaa4a5a6f15957a6e07fce9d2fb2b)))))
(br 203
(br 159
(pk 7 37 0x93b2a3d7d59d57bde2fbf44bb4b648d8f9153ec21b8eedf62b5497e51a631791e092d82f274788648c0a7799a95ef6dc40c496c8adbbb50699f962b545e03648d6d33912e3894a610f751e0fa06777b3370c00d9b88be748dd4a15e2c4b0bc79ed5d14daa54c9f3d87ce4570761b49f9867a0ae43773f8fd3eb3a4ff2c542b1c93b9ab)
(br 151
(pk 5 23 0xb703a6eab7cb6efd3b42a4934532707d8ed50887793b2a4c68fcdf47a7cb67cb1)
(br 175
(pk 9 32 0x1ab35b63691744c5ab374d6559e94444a2f64a2155d1a9f616284e09338c7532153ec646bac6835e4944acedaa3a639ddeaab01dcc44fffa768b481d8da9f07c0e08c37639d4942203270d998b50a64af63546834ee4e87d2a63d28bd997269277725317bf421ef424b284e56512a60f897276979bde1159cd62ba7dbf7a166fd574df1b4759d39b541b589f2919d62567e06e3f38fc8897a9a69170ecd60ddec114b1e38afcc53a2583e7bfe4942292912f0f89ff571b4f6c73c9bbc676284ed36979915834a26b15c968b1ad834df14da636b48ff613dbdeabcf2756d8ce6ef09f4245ea8771a6ab111fa4bc3cc9c091602222dbf292eb9f03ac528d0ab844fc776a8ecf728015bfc848fc273ca7deabbe8537c9d25cd246359ccf6153f955eb39249fdda285318d649f514c2bc96a459f89285bd62013d01c07bdab1a87cbf7b1ed280ee6574c48b92f97f6778f1d17a189a29fb624fd3b4fb54f92f23bded50957eacad4c536901f26c44119118a547b9)
(br 189
(pk 6 25 0x123a20da2e025f50d8e59cf674366177bd7a3d6aa644dfefe52846b7a9bec33d9a93b4d8941ce2abcd572334eff2735608e932e2f)
(pk 9 32 0x2523c7a65317ea484e45006250645cf97e366377c79ae8445abdf48b4d5fc4ca755de45823994a342cca4f948bc1a664f49af88528f598034334357f2137e463560e7130995a4847a4ca489714c6851f8ec9f621360795045533b863cdab18fe995a2d572342bff903906e57d2563d64e1d26e83131efd53928113b89ca09c512c9f22d9abbe21d755c1711025e89cca3ffed1a62b78efaa624f9781712d56656ae8b333a34de6aa46fecc45efbf9178c97a996074d8498b574f29b8cd48ceb77435e22f8a5b717fc9d82cf360639d995b55ba6adb90c22f63dbe5c42b80531f3b939bc7e71f96dd1ac5759d47ca46227b0b9e89194d864903bbd656298faa3bdf4ccf58fe2c8b11389171e139279f310061b4cdc71fb7bbdba7d8f51a630324e4bf932d36298225ec3623227924577744f4fde9e4c61f206e48b07510ee3bd39d877fad51039399702c262c6988a2762b8e77114cbcfed34f90899b45c8a276f6313fb62e666e28b9459164d85922491676737aa781c5e4361928767227d4c85419c9f9442066b6b2703929c9aff7c83b8b62896359ec950b6e70ed8b09030245bb99a5e3bbab542f111fe5bf9d)))))
(br 211
(pk 9 30 0x36dccf5a51e6ab94a25399f87e6b24f2544923d136356849db725b51b593e1fbfb2298c6b6ea8e9ae8c79f0f95d1fc59160147eabd6751575992f5689614f45a1f1c58a3da55c53eba73173cc22ef4f5a6ba8d238537b27cc5d2e4aec1fab8d64549cd51a121fd767b733c85c4b013be50a69dbe94f2d37b55c4b68fc2ea7e6e9d5f46b1e5349bde90ce472b48ec400cf462db63a4f23ef5665ecb74a458aec64895444b66a74a2f71e076ba1f7f1681798d617419be259eb1db68d3162bd4e623a1f5544ded3094961a3cf60ffe8dd2a6a29d12dfa0fbf9be5a5e37c9d0fe7d8e5b11e3d57d363358a7ee47ffd13a533d618df375035b47d9c4e8f55cc6d3619cce64e2ba3cdf61a073713a8eb3aaf12c532d8970ce50307ce66fbd87f4696e229383ec337ce4efa47b1eff4bc55fba6fb0da45c561781a37cee23e7b1be72b5a9e8ec3920ad5322ce61f189ce919ac5289a7fe7)
(br 219
(br 99
(pk 8 28 0x11f7f3a8fab386ebeb4aaf7ca7cb651722fe69be08ca255edf313984effa7ccd9d258bfa2e56b6aaf6dcb6f61ef4afcd335b6e0194c7314ce761b1c6690cdf1ce111b58e727b1bebf6eb1cf6b387d1c523e7ce5b16f344cb9219ec1f13a767b0464714b1cd345bf54279c4e870349d1fc1f5ceb463bd8b7f27379d86359d57e4465a9410dfc22dbb7ce6d22be68366726b3ce4b618241cb211470d77e2f8e38ec7cbf8f2dab)
(br 83
(br 159
(pk 6 14 0x96f923d2361ceace03917f2df693351e23c18b81bb2c5b993e245a072fb3a1723b4e38bea2dbe6525a075799ac72f8efe7)
(br 183
(pk 8 22 0x7dfdef247af6d8ef5e31d96147988fdaa93165faef0d43edb618ce02d1c2306d24ebf1f35e8ff3893af7ce397e7f45a9c067cc596e6326f9963e6aa710c16793b0979cf9c730d91aea9aa07350fbec1b58eb43b8da1dd140c22a718efb09d24fff2088ed1c7e45adca3fafd8fa8b74631e7179dd42d6eb1f04639d3bc537ca6e73ae8fefb03b6cd5867a47bfb7ab6c0ef97bd3e139be5b63b0d647a477b0060969187f95ed13cb2c463b18ba96a5)
(pk 8 25 0x15665795598afd4d8c4cefb51498b14ce6d790d866a6bcaed5893efdaafb37cd63cf90f82747e90c61b3a277f397e8e45bfb710c77eab07cfb4781dec44663bda522c275a5fa0ef37c0524944ad31eab5b41ee519c3390d448eab7b379be257b77b8d741113bbc21126f9537bdec94ea3b4581f5a5799269778d27b5592890441f5eef7eafc7fa0ef01f62cdf7a654524925a5eec8dde65b20f1790ce653ca4808834c6dde4bd60937d3e635b9446ed750cc485bf28e54979cab36f4bd924865437b1e79da56cd2bf0ea2d565fe6d87c927baf07a731b56753695e33aada4c4865b92c2e89a2443ab7eb5319cd4e88f5ff5922bac3c89458f5dcde17f8bbaa38a7d5312cb731964b70baee796648e05a57bad7e6276fb7f)))
(pk 9 26 0x15d0456e1e4446feb1bf94aec0fe4f937ff402fb3545bfeff63ecd55ce71a78de4af665669cd44f685d31bcd2f2c4727b251eb090dd681a8a1cc6670163996a50474a8891f60eb748fa14f654c8693b6471f67b3d7592888c8716379692b4ac86aeedcae87c8b69a27666f0b3db2d81c5351046752560a9df3135446732591672620314f7e22bbf2677f65998dfa259f2fb65399d403253d9174473856fbf91609111bd8a1c73a45fe176d6ca538f7a6893292219ea07af2f12cb2c581c0ff281e2c0640f5e66b907b94ce7c872ff9a1f197e47681becc42dd3c76f90f5cd282dde266fa9cc928694a99d422fedec7fa33a93b751f3adfe1b9d45f07cd40e727b206941c8476e3fe749a076ff2998acec3515593ab64db50b48a7fe30b548eab5a63619ed37698486e32edd036f8bec529eae9be73c70fc250366b4b1d27453ad3abc50afd40dbc13d425acdf9b4567c91c0d)))
(br 199
(pk 0 0 0x0)
(br 151
(pk 5 17 0x31e8dfaf114c9d0f85617a387448dbe5b390d7a47e0466fd58053422db)
(br 188
(pk 4 9 0x7f69cdf38fe6b21b1f3918e27e53e29)
(br 251
(pk 7 30 0xf90ebb429b28183fb647313ab1f5f67c7a73619ed1e072566566235f8d65e85ed5319cd995988dff24c58919f9f2739163a0e9ecf9ed7e2da3f811f9d4c67daf66a34f6bfca8f3d52ce93a2b05a52819975f67d56b591c95867b0acf96f8be628f1aece1df9cf97263d5e0fd8ac52bf3fe9)
(pk 9 34 0x129bbf27303b5e25acef3aaf053cd158963c295b0565bab1fd1f7e36efe4f8ad0e29b912a74223595deafef0c2f47d889656e75595e4e730db1d03aae2c522f86e259be035ac25eddd65b356ce633e8df9619ec6b32df9969b0c47452dd6181cb62f9a8f488d1a7b59d7e8e38f9c2b55e07431ce80f58bc5d9f1f81fa6c375e2be9be0e81d27b23d55b6cf65b55e35bce855f8c51d3da345ef3a746b316af620103e3a3d0dc5339aac0eb3aaf353da157edb1af7f8f685159ef37cf6bd770ecef94f901d3b1659f6c5fe938fd5603df4f6bf60a35aaf2d85622fe0dfe25b353c4b63f9d5369435d223311aad6718e37cd4b73eb6cc4e6fe1b51a3d059d750e3b0dadb07d8e91ce8ecfafc520160ff7a6ffecc0eb396db64d12c747f7132e6f8b37c1dab17cfafc718d2f4c65093b8f80c9f571ac2b5a1185e07b1788df44fb2ad916cb0555ef78ec23429bbccb95dff18ef7b73e6a93cea1b5f89f117fb057bc7611aaf00cba93a0ef1ba2f55e5de6a54c445fe01de27731cdf7bc564d1ac2b8e8ec2b31798d6b5fd8f92afde7478a44cb91ee9)))))))))))
(br 151
(br 125
(br 110
(pk 4 10 0x6732e0f0addb8e3f27dbd1abf01)
(br 152
(pk 6 19 0xe3294eafaed4f81df37a7137db6c73507c71b19c427bf0e30f4eb0896be8ebf8fe07b21c4078f2a3c6a63ab)
(br 202
(pk 8 28 0xfe7666ecf5f3628ef850ea71223ef65ea29863507c661620eb0a1c8ec72e9beed5360584674dc030e8d316bb14c61b33ed5d5f4a27bdd37a9e7cdd319bb4e6fb1cd76af318d8be45357586c812c57f11d8c3e3f8fe3a389494dce84ed76385e44126bbad4e634fdea34e362856ec2e7b76b1c3db60743c25d131b086e2f85c53350383ec737db78f8e3699a83e794dc2e62c701558e6957109c878507a9daeedbf0df0ec2b27e2550eab76ac9661d039be3f60f2dc79ba8f4e9fdf22b)
(pk 8 27 0x4afc97ec203dbb7eb3fc9667c87f3c8f47375c5bb5585c8f359f20f66aadaf31ad6173881c8eb66f99ed2cafe2543f3e442b6c2018931a3d060f81cde62ed238b61e6fa1c7448e747f1ad7d438fd956584b6612de909596579a0cce69139a92e7963e712f406ad86358a52a17ab29538fca69568e3e6fc3e34bcc5235a0c9a9507c881d7f8f3cdbe266748f0953f8955fa146bb4df14bd4bd636dc971fc096d3eb39e1e55604c27166865ca5840517ef471cc91cd3565e9c51f1209be9963471c37a8052e6eb485dea7f2d92a8d2392ec64f98e0c09ca7e3ed95887e375bf492e6acb678dec1f9865dc738a3ccff955887c72d8962fa3b6c2ec8de63dc9c6107be449e42eab6b915e6372646b09d3a2b))))
(br 118
(br 103
(pk 9 22 0x31cbdcb7fafa2137649fe462e7ce4e9ce4907a19e77b05ef36d9a98dbff341f7e3ce5edd07d94e2f9470def9f39fb29de717a64211d0bdbf433b0529a0fe6cbf34dfcde2e9239b39656a67c97e903cf3bec92451db5d4e472dafaff5601f6a5edd66c72f62f90c5247559af7edb4e875d99321185ef92451d562b1a7426857a01bfef30532ff7bbf16bd2b63dce9a64e4d2a63351c6fd22b36e7669727ceecbbe1b9ee8831dfbdb36f56a68f2cd578be6f96da5ae99cf36d1efecc60ebfafa018beb398e21fcad8b61f374a46dfca88757d1ce632da3dc9f39e2dce81f474ab51496d9b0dc5d38b48d6214310f1f31b5301ed743dd375d4dd4eb5339ad9afa6888638ba9ae68a63566649a6ac14d6efa2f689fdf2f63c8f6e39ef52f51ccc8f8a4bf92ad4d27b5d9bca6799577e891d9a93c861d53cc60be8fcbd5c99e2be3)
(pk 9 28 0x3e31f3bbd7e8df472d98fe7877d6c7493c924dfd707f716bdeba9fa531f3a69ded2e34691d149d679fde749cb635acec7255a63cdd99c9da723f5416dc5c60f92a637d91d9e4cf3b48d43e5fe791cf9e32a17a9aafe89441f6929b938c8a22d124fa9eb9e1cfae3ae933de728c631b4d56928a8518ef4676ab2805a77a9aa992e956d23dfc91c71eba193263668050fa9c567fc6a6d59a5fe3b88e3baa6c63b8b18bfa3ea55b1d3a7b238f79e93ace6fc78e21f33d1fa4282e3bed1a93bffe7156fb71a9b3998c5d23b3c981f47a75f2cf33ffb31b8da45638bab79a18f38b798b28ba4507cfeca42e4a874e4724c2f2575492f212ae6ce60ab60211f1de6cf3985dfd8adae3db3dae5b137c9d532639ec1185dd9b6c2b6ba459e19dd7497e5f9d9c89a688ed2392f6301d271e0f966d2db9fd446fc708e3a2b09bd9b76b1bc95bd2fd34ea23b7eaccc97a02516371215e5ae5ebab5e19ed48e33c6b90a7a4cc9e728e6499e2b1cb6edd13f528af5af6b91c2babe387))
(br 188
(br 69
(pk 9 25 0xdcf3f57fce2c7ce6fec8a6af92f31a9e0f3347f929d66c0b17d959947bd43deeb0d06caf39112a5e496a241343dae353b23e6ed3c9924fa9cc79f9134bafed9b1223be4fdaa7318e8b2769f1e70ea7b5d848e9f4eb193a6f7139651bd3a632f3743f0dba9267d9665cafd993cb75fcdd65ce2633772b361fe4ba8d631fdd9d24b79f384f95999ae6f312179858f9c49172cf14c48923a299d5381eded78c4a9fc6b01ec85d3e0a5259ac5c7c366d7f198ce3cd9ec35fa886e217c78c76a7240e635b1c5bf563899e720dce5e6f3d73cfe1be85063b1fb0e92726b1c3c7295337fd8938ef6dfac84e9f074d65bae99a38e4ee83cd4f1f24e6473ea43e5479241671d586fdd397aa3d4fb26e92a7267c97a96c6bae8e53a23fcbd58eaecf9f8b60ec79bc3f61e3b319a9d46b17c5b03a252ab2631d9bc1e1fb48b741ec466589e2dc79ba91d77f0b9f25205eb66f7b1fb14caff356b8eac7c6148c15f16bf1a3f1f1c77f9b37cd0b8f3c7b6855d5ad0ea842e13a7cdf2d8d6d4d279aaca3cd09fb6783e9)
(br 76
(pk 7 20 0x631a4366c764b3a9b097f2446eeb48ee1ce3316a6bf09cba92b2269d3f895b3da4c6e33edbc765e3c9bac6e21da498875a9243fc92f09f285ecd79d9b4f84ef33d9269ee49253b1afce26b562753f1e3572b3a4a1d4f6575eb80ebda55ae47219a71d9e916a63e64b531b333e3ce53af3926fc8f0f3f)
(pk 9 27 0xe33932fcb0dbb0e9c44cd3c0b21bd44a7cc7dbaae9abfea78ec2e13bd7147dd90e38ade1d9326f8f26ec26fcd8fb3ceb85e5b38ce6fddd09f53177dba711238b7ace59a38cdbe4f6258a1d9361934ae84b8b5c92def5249c41624b14bdc94e927b1dc7f9c7e89ce67f2db533536af54f8673ceb827146282dc6ac1394e92c5559c52bf53576dd8fbfdcd374e59190d84e2ab668bcc34f11b4ef2c679dbaf5654faacfcc50e3125e1d6d85d9b07e56ba1d3ed4cbf3b1f98cde179bec9a8790ff2ddf2bfce3c7d1e9507f8e0e17e7e924b345e4906ae64a9c49c43512ed2dea6c53ab09ed9b65e311d269e4938b7922716338c636a6471d628ecde19f29a8264924bf741d3f35e75628eae253be23f66cf663ab0fc4a9ed7e258bc4c1e75646c2cdf1aac9394de7132d3fc99add0b91d227b391fb3c7327d42dd4ec23f66dbb1db3ce77f1e1c9f6171c8fcbaed654e83c129a39cfbf4f898d649b25bae9ba4e984be3cdd7b1ac712602da85e13b5373e7eb)))
(br 97
(br 186
(pk 5 19 0xc76871cb625b285fe51a12ded13d278b24b359223a12c3cb379cea39ce84b26cf)
(br 216
(pk 8 27 0xe34fafda4eb3a1f27558860ed25b12c5bc75f47ed670bde87f0f139c70ed08d2471d5fb6c27911792a3ae797a5eceb3f368d79ccf1abf83deac371b1cdbab23b89da079a5fc0eb3deb6cb6472fc4e4ab3c5ef3bd9e73545efb43b3d2499991af59ab0aa79d7a997be66ab1957fa1fbc9e7ae3cc690b26c9a46bc653ce31dfd4693ef20fc3e956a8983de6cd665e03ed649a41de31fb34f66187e4f1a92ad20ffc97ecf17fa8bde32cd1c914fb6d8e26479d11d866193f3b9)
(pk 8 23 0x4e9eca76a66bc96e92a55eaaba6a8fd9b377a9e793a9ec3f6471d94ebd71f0bc95bf2ac3c4f8edfc3fead96eb8cf9be98c279b38dec6a63b8f9cbe8b96495c7ca6efdf679dc6c7f488ebd138ea17be71462bd9f809e7139ebd69de3f9acf5263b0eeff28e207dcfc8fd22cd8a6d0b75fc1e731acbf6a1f64d7a3f6732ffe5865b0bb427207e44744a9ab6f1f1fc7f1d597b05da98388eb25b1ca54c64fd9cf212c3c5f70f1f1ec121eea5947cc7c3bba4f94ce3c6027d7bf2da7c4c052ccf6db23aba2fc75fc8f98ee2042efa39257789693f8c1eb386d38ca649c7d5d3d91f39b1ce2ddf530cfe25afce61fcf63bea07c963b6cb62f36dc4bff938d2a2d9673598db67b63e1f0fe4d8e7107c0ebf255b68f5686cf)))
(br 179
(pk 0 0 0x0)
(br 202
(pk 9 32 0x2bc7343b73ede64b8ed8a4aa3afc7fbd6b85c6b14811b7c7b72020566379afd6495470fc6e0212139e5fdb5c743ddfe196ce62742b0f96c058ad76db0d8e4a9c80473a724aa15ae022f7f39e68714adf9b7bbf26844c5e4a9cb6dae02dd3f603ef672797f6d72d9cd8722f51c57e477ab5c2eb23f816a11c560e5f9f60fa0d1ac51fb6cc65b1d41d7d30cec3c61aa60ba389730c74d734c37289e63399ecb39cd7d7c83c1c353e2c25b31a278e76ddae3a259119ece60ff53351f03b9aea2d91f74c34896c4bee8acdd3571e31c48f83a8e89e1deebb40e7311dfc4aed88f3e3f65b130573a6f9d41f1e2d9b70b91e4c75b64fb5c7654de6d4d67769cd86ae9ec3d285646b07cf9478ac02e2f5350d44b638096c74cdf9179251c2b03ee6db7f03e4fb56183d1e0afe5be0b95d7f3e498399a473dce4c0e0293cf62fe3ab)
(pk 8 24 0x1bdb64a85d3ad731b37e77198d6766d64372570c4e9379eba9117cdf3993e1e23c79fc379337cf90f03ebcee3ab18cf7ea133531d6a0ffe4d48e0bc5613e2977a1c9d3b26e3b1b891bec7fcac223f9b4ef09edc73630f8feab0b9bed3657a83de76db0d1e6b03e62a3a75ea630dc1e7f6bdf8635596c5e6f6b80bd46b7f32b5619ed7e9116e3cb3b74e65b479be7b618ac6f13804d5b613afa15f9f1cb22d87c3add619ec7909efdc66375)))))))
(br 119
(br 155
(br 125
(pk 7 21 0x1a75652d25fc8afa7f15652b64d176d300da124456245b5582456bf1ac52040ad37abc7f8e75f4529f0a6fc3c3ddfcef0537e2e3055f4522f8ff42936ac6b0b8e85bab830084acbc2b1cd7e55ff26287d1cdf45f14894a133f23591c2e8307e74d712ced9)
(br 146
(pk 8 33 0x1223a6f8f1dce61878a77d47a9e54c3738a4b0514efc6b2d23ca522e48f732ccf9dd07cf96a7cb365a6f19b72631485f97cc991e47c903fe44d3f5d30d1f7a0d77e0f0190637c9a2214f35e87a51fe6f14a1d5d41b7442639d09e31e3a2e00a537becf720c25cf91f2209290f07c0b512d3313bf28e199f2cdb349f7dc1e6f7f6c55f498ac3369e87494a0fbdc15e50bd9062f79ba144148a339aa9ccbbad67148cc1e31ffb4c5e18b97c97d9d4f997124b8652f26ce4b4f1564e60e89b1d3a4de1d8d290ade05a885dec635b)
(br 174
(pk 8 30 0x9fbf2569399a8f33e43616512653fc9f24892da748453df33ea29135e0c430a492e82495995045ca2ed5d848845decfdfcccb923ff3deba21e4bcd370222be5a41f5764c8958ba4d00ae7514fad4daef30586389f96a62389629d71746b7e96d0ba631e76f4f96217c1f16f492826bb31135f8a47fa14bcc61e6758ad8c9b4d445e8f1d63a048f121fa4dff1ac862b1b9a8c6159749fbd17c26525bab187f22fa744b3cc088522229ee7be1495748b3eabc4adff759335ebb30ca409f98309a3cff23f2812b9d6cebbf16ce58e6ceb277dcc5aebd02c88ec8249f1598c057ea2de305f95adee63136933)
(pk 9 37 0x1a6792da53c09e40b1fc6717672ab5e8174e12894d35432ad1413371cc84f3c2098727d8c13250a09831073eab12b6e83c98431ce9a53fa6e01ab1099b06854919d2e3b3872eacb144f896f0089978f9558bc667ccfa1ac9a8c6e626926f02c3e3183e2ffd3e4c302b26a6344f7f62f54c418bd0e86fd26906bbc974942b145d37df93f94358f8a7c962f84bc145f3a3dc9c7ec25bf8f64cde12d362fdaaf0dd2213359944d118e4cc25aaf390f4a170c7d13cd45f17f80896867113b5e1835a1a46fc335f93f3a7205c78cd72dd0b8968e1cdfac91d5310d867363a3dbab26a2591d7a174ed74bf01957b0c1793594919fc91c2ebf35ab1061e55e4b17d8e171987fdf4c354f4233556fb3d83d6d88cd43379af645e0f888d7e24b23727884d597ffd886a9b29491e335ada12de91cc60a5aca7ac2fdb8cc2f7e26d3dba7cadaf4bf85343a46b07582bf85d65315e8d6725b910c7564cbf55b799442d08d6b28369f74ed1))))
(br 159
(br 146
(pk 6 23 0xad133921aba0f9ec110217f6e92c735fe51d8a79b7b04d0890b35a125e1e9fb078f6266f6b91d8fe7027e62cf936d8e33d7733df53)
(pk 9 24 0x19f25dfa3319d8653b6c66c28763aca14674947008cec67661f27dd98f7147f79e08c7fd85e57ca79f9c02cd927062cd70bc4fcc02099d17899f3d99be7d06239bc972e83ec48bd2bc976ed839a45590bf4d0add07d9726e476311ffb00b0493c4c5cfd5fb80925a79198c12de66879af847f2f0dff2ab00cea3e0a73b372ac8e0fb89167b91335564bb98275300b35567a12c533da3e7788f8e2af47c31ef8266c4b234dd84de4dd8c13a99d7242fb6c474b9a7f204f93f978f7674aae861867c976cb3478db6ff912891c581f2f84ba1c727f373a3f9cdf2d4c119fbe6e48f3585e66244df3e7a39472ac5edd9bb9f40402eb0ddf2dd8cfe631a766e3fa7f34dfbcda4b285f8260ea6635719b1ce5656a0a65cb6693b2b759515d1d3ab58d7ee42bf5e6de66d0ec13765e6de50100d5ff6248131be46fdb1983e0b26b459b1d86330cf77480f2bb62bf45f6baf449798f3a3316ed85e8a61d0899a7b4c9d691e809caac9922b18c69d55be499095dde7293c39f31631c192e0bc971efcd0e058a12837c9caad1c47855911))
(br 175
(br 99
(pk 8 21 0x182e99c4b431e0ad79d6a602256cac10d6d4efc8e43256ee7402de693356b19a666517b18c6e038e4e34582aecc61e01fec9dca76609cb2969bbd64c6489d60a929b8cc039f12f59f60f17582aed7e62243960a9d255f9880a358ba241eb2225706ae2c6dda9c6b8a591dc7a498b942ee0876e47b316153b04487662732d63e98a24d94863f61211312d609c87f9d82bcfef4fceaf1aa89c9ed8237c78f7a47b4a6eda444512e92cdc9b9464d74aead37669b9f391)
(br 91
(pk 7 21 0x1281f6850c69117f685c27596e4b3e4072987dcc2c41202e469d0b06d111607ccf33f5ea26dd10989e9efbb4dd259b12b903e3dfdce9eaad9b07d250e9ba8a15fd93662e9f6f76fdb0b15347b8e44e1253dcf47f65d02376632538b37846692abc71353a4d681e16e6944bb9d04a75a7a13b0f39d613b16fee936402ec83e7d81f4b95d25a48f12876f)
(br 83
(pk 8 33 0x135449a633537b5cf913e6c15274e85d850f5f968e85dca6d9ed7edd60a4a1165690dcb6f15e9b65a01c7847ea7579fb012d404debf49d3a1ebd60d3b9c1e33f88fdf32ff03be76455e5d08c0585793a7fa1f4c147b2c596c8a574350ec5f991183c1d4a7a8963d160eaa6447279165d491c43a1f03f6717f27b763d0889abf9d07d277403fd8660df46fd6b1d38af5947a54ca566a4e88bd895956cc1ba49d63ad9118b5c9a9202ca510f4784deca2ea2592f9cc135353b4dd6fd61597d9a991dbbcc6651218c5b78cad77600e74ab7b1ec338b1ed283f23a1)
(br 125
(pk 2 1 0x6b39)
(br 35
(pk 5 23 0x76de87d633a921426ef26b5d0f27655ee4d941e2ecc0fac52dd6b09698babd)
(br 76
(pk 7 25 0x14fc166c86913c92e6235639d0ea3d371aacb53058d74cb34e07c9307b328964d6de25bd438921efedfa9143b0565346263d21ac6f4d5a1d8ff887b4a1c8ab394a726a4a6e457691d6b5965439744e9893f7)
(pk 9 27 0x218728f17692ca2583a9d5ed72298d7e127a37e5b90c75b165608854fa993ee104b1ed9e67fad63125af4db6f4e8f6eb4dc3c243f14976bb363d23a481f8327229461ca3bb651349625317f6456543b4815acde04f9ad17fd68b07cc62137b49157addbedef223ada9bf5376ba49698da1269e5918c7d996e3edbe4e49e7f118ac597116c583da1afdc8a8726025a66adfb26c9c3f597d4cbb3f4c7cdda794dcebc23377ffd9274ddbc251d39aec2ee518930f3f49a23e53cbb4fdbd10f3bbcebfed077cead6268716213fd493cbb50f3a3f62561af4c9d47615ac5cede4b146751e57fad24eca5a31126f03c867965c4dc13ad3b7a13fec233b093989da9f5318b1877373c8c4779b6149438c7aedb277b3657b9156bb210cba432547bf4cb878232deb609852776c5653792e0158c5a8a25899d7da1761dee1c890e43e889608dda0ee99bc8e37f9cec9db2b5a3c449ceb62ca7912c8ac2263d76665fcc738a5b0bba13cec964847fa74eb8b03f76bd6ef)))))))
(br 166
(pk 0 0 0x0)
(br 187
(br 146
(pk 9 24 0xbbffe7ba7c7a477c84fb99d3bf321cf74cd749d2f23de77b2743572a2db63638f2b48e33274f5daf749b21342f267fee53e26ce926fefe202cf39780ec79d239e61f6a6255a393d3377e0f75d3e933ea6cc9d574b288c04c7163ad8d9b5fa9d271ec7724925e3cd8ea653816f3cd3712d94fbdd16d75727586db09b3bf2fc9581f9d6a631b2e31ff6851979f72759e72561d0ddbc663d0f15d1177fff2e712b1279df33cd1d656768735357132b5fb88b7d132f77b18be6a0abea4f66d711e7c5ce92f75fe46229ed5d10ac9e56d5179b5c8ea72d2ba14bf28db729ba14ed8ac76b95c4bb97b80b63011ef1ec75f4e735c1c5e36e6b32e677e9f06d0147a509b7e9d0cd9b2cc16dd03e68039b6557426e6a7cbf4a774f12b6decc539685a9a9c421f0c6940b6fdb74f2c7038bc3bd7769e795ee336a764bf6dd1c7afb)
(br 174
(pk 8 27 0xff93e7fcc7dc05cb5312b1d9d9b2fe6d0982dec713526fc0b1ee63ff1d965bcd6655e673272c9796d3a0f4edb64e82d22296d9ab1b926b36ed3b39f0f5670a1d257e02c72fc1f23973b1d3f95ee3ff972a51309db6ef332bda62db63aff04c13fe0b452fe3eba00a75643d6feb078b1cc737c7bfe07f6c1db59a564a516d9b5339b90137a3e7789f677baf28e5140eb9abc5fb0fd05977adacde0ac80b2f4dc3b496f4397e3d4e816b9e42841eae7ed0bd8caefb8e5667c7fdc9ff1d3c96c5e88cffe532a747a5b7fee56a79bcf30a62aff07abf31f9a7d941e25b6848aae33)
(br 188
(pk 7 21 0xc7c1ffe2b5318d62e7ca7b304df25ea35c30d67a45b89f34f05f746ba9a447b9d0e89d106d7cfce65c925e0f30d3cc3d4c3a3d4fa45c956661794fff493cd4e5df6a792ba577acf3271f65e7a9c5ee746aaff214d728cb24858f8170f79b2ab8f592fd4d328f783ba65608d7ac9a720e4899df80e5adbceb66442a7b29c6fc839d47)
(pk 9 28 0x7c98a8e8b4e8ccf6c711fd453399e76a7a86e29b1d9a331f6939adb6915f45f7e61be43ca791de7071f63dd9dd0f647d7491ceb09150e07078ae8bfcb6cde9f24b043e5751cf376a7c8b3b3797e1e1dbc40f4d27742276fccb979aec607d1605bb5255d3cf06c91f62a6eaea1e75aedb3ed8e3773b164efa9cccde197ecd838db0eb5172fcf38b69591186b162f6edf6db039660f8f07da3ec79db23062c6f0ffcaaf0067564d45e8e25d0ace07d6d88e21d331e92c3b0051c65f53639bcaf5645b56e831ffa27bfb23ef1834889129ce9262db6dd1ec3e43cfa23c75864753d8a359cb6e0fa4df4f760a68738af828553c1f629bd0e6317a4982e4a4c11bc63d6fb269d80b2cac04676249e4957fd9267d24ab8840f4ecdc3b44631df4ed4d5df7e4e83e9b8d65b0eb74f60589773640f2b8911d03df998471d02c9a45ab8ed84de334ef44f2a10707b753a7a13a0b6bb0bdc88cf375a68ed15f161bf367d0e867712d69d17d65a10ea38cc5e72fec1e7bf943))))
(br 203
(pk 8 23 0x9ba8a455d39bd4123b72dd182d5d41754cc13f62187c65cf373f2392f1f60e357104ff63ecd63907c6b3890afb7b0bd44f7947b36c433b311763fc526dc1def93057b3899645fdc9c963e2722260b1d7edd0ceffb37362f2460afdb893f9489e6532cdc9382dd8ecdd89e1dde85ec4643259bac10971f9b3045f9b2712e3d6ecc62217b1c53f5087f2f5725364dc6ef9249cecbc48fb42f65c970ecbc4bd6e5f7dde24f78a6e7b19a2792c3b32b33f2c463126e4bcd86649c7f5096df034a250af7dc71d8f61f1a9b695f2fec963daa61adfd102ff266ed9d63ca2e43f65fe7)
(pk 8 23 0x4a0ff99f625750da35b6e5b19b0c1ff7e118f59b4fa379ea5e6dab9ea7348cb443be81d3ea0c76ccacc47a11f21f1ac7ac7ae86a5b98fb280d1ec8e7c9f076097ade7da9b6a6bf79c5a885c12df4bdfd806a21779b90060f51e336ec5cf9ea9408e3e85bea5f3742fad76b0d8eb61d97895c9ea2e684c7e42f113e43ea2fede68e26b0d458222d7a60d15a359d44a53619943fe6252f0954586ae871ac9b7e1356c91450ceacdc799b03e95f6478b97e4a174907dea7db908716492df56dc738a6ca7597ce4951e0f8bd1c66650e37edbcd5153ceb19fa85c39eba51c33d4f44bba7b9ccc37a1f2d99a8e6af623d5cb5fa2f396ea7cd48ffdc895d1d4bc94f7e7)))))))
(br 155
(br 103
(br 172
(pk 9 25 0x59013e4c302b2b3a9f5c19f5d140fb1a3cd40139d722df80fe1b75ccd70107dc4d761d76596ba0d7ea79219b3565c67b0ea3cd5fd8a3372ba6e341e67e4b7d732c38673f35ec9860442925ecf8e422eda753ee74f31c53b394f5779e53de7d6337e644615a3cd5d6cf7f1671db7488a57e83719a91180b2e33fcd7e294ea4acb6d0679bf806451167d5c6610a7e3401856c6b4d75e867f33cd6b1449437f656230d3c678bf2ad5f83ea73179936671e2808e58c7303e6ad26747b0dec62ebe64dd6d83e6acf32e62728f23e5a2f7f1c6159cb1c3ad34dd4da775cc67f5fadc71bf9f888cb995f34f6d8751e6aa71796bdc2d9f179aa9d9973576bf1e6e63adce6ed790c524706ed51ed359c661a91fbd479972643d4fae6bc7f64025ac43e67c3d676da356b65593192311cefc7119e9e5a71978bec703)
(br 177
(br 176
(pk 4 10 0xe36aab1ba751e834f96d672d)
(pk 9 33 0x36d1e156047f2298fc5659a8b3c5e8d7319ad1cd155d36d8cf3292d626cc74ecaad639c5ee6bd63aa157411afa6308a3d9e9d6dc520f9f05ad4eadcd7abe83ff40f026d83e483e074662907d26ac7383d7db39567979b11ce9e7b0cbf22ed682354215afac55e9b622cf078b689dd6c08b256ce6c316ddc7900b0f5cb6a739957b2e5ebb87fc8cdf95f6ce0440b5e299eff4c6abe336e44b25771af9492236959973e4cbd9cc4f60df6e5b57550a75a91a5f41e5b3fc4ab0219f34a2b45ff20eea630fc91bd6d763806d7abb3bc93e4cc01d385bf9078ac17b055b3a7e94c92f69132bcca32226c5e337b90da8b5564fedafaa79ecd6ba7eb28bc5363a4486a6d7d4e96b11445fc78a6524cfacecd9663b32cfe64eafb3e369b61ebd1987ea99c7e45994c923f576632cc1e77ab153a73532b12ac4411c529f221f3f63dfc65a243250ed9f20f5361d538a5fad4d250efd763a279ab3d5d14cf69107cd7ab2d4791e6a07a3bd451e5bf2e6398f25dd4240c1f35c5244297320673b6f06574865bbf45e210e9c4e65ac33531cfd56c632fcaba0229a9cf30fa3da9bdd257a6de28f654cee49a21e1d1ee44f326ad3532f7fbf))
(br 202
(pk 9 29 0x7ebb617586e712d8b3eef5f522f78e765dccf781f7348b15066602928185d3a3373495385c11b3b6e0f7f60ac377f3346639d1e3a7bd03d087f9d47e39ae7fabc24f58091faf3e2f1cd68e77fd5dbfb089dd57ad8ff8a4915eaccd0ad6e0fe4521cc56531fc7ff9dd037d77f6633acb422f317def5adb714d5aba17c33d8ff443db6d3bf2631fc3ea2292d4716c5bab62316a0d7cd3b8091ab48fc77b74f65123b88b7579b68bf20d98373b83d8b50be532883c53c7c06cf5ebb3fc4f18b19578b5fe9e668b6fe116dc8fb1f59c3707a06dd31a278a6331fd1efa1e7f37aa7619694f1a7b7303739b0c9f5b07fc90377319fcf6299ef3330d1d13d562be33427f3747b8cf7df3178a41d477d9778cc97ecffc62467e21b91e41b4d9bac7ce71fd0e3f83e7743befaff8bef45de0def60623f1f018338cfe8f97a47df4bdd0b98337cabb8f87811718bca720d7f07e285d9e71e7b2d1ce0db6576fb23ca4739082ff363bf)
(br 122
(pk 6 22 0x5932eb6ba3307af5861714ad6a79077e7b799f68f5f44d55995fcb54f5fbb9f21d1980662a79ec9a0f59818e6597f9dc716a062b19f03e3)
(pk 9 32 0x17a63013ee7d4e39d82aaf619b61fedad8fd8231d313bad60f4885f48fb3336f1e3ffbc8f3897f8bd8f8fe916ddf43eccf422d47e799e6dad9ff289f655b357bce21f1dc22ca6a2f85cc4e6c281b0ce22deaccb8bda147ebc47e983137cc23fe5945e92b66873d8f9c4062d0ead652652fa5f7ce3c667db3cfef6c370fce652dd493421e48bf98c5f7e7bcc7fe5e67d8a62919b75257d618e79d01d2cb1444fd5faaf14f2bf93214f1fd227f2b56182e7f32c96dd6738ce3ca1d329ab0d6c45fdfc9285ba663b3119d07cbf513fe783abf65471842f11ca8379bfb31b10459506ae8cc42b2477caacbf0f98dc43367989cc59e853afee3c65aed578a59a35fecc7037b0112dfc8a6b6b34997b7596e7107d56920ead089e876bdd693d1f403046b5c77a9d7d1cebd1783f1cb6e63532dd276f1f16f0d1e156d3b69f53c5fe7c4a9a0c73bde3ac32da3d6b17c6d1fddc9f489ed25fa39de6f971bde77cf3f4ee75f582a3da15765b17c1edb71be4cc20c5a42a779b9bf525bac3678bebe8e7089ef1e74298f78e54c73b759a0af61a756b71a06837bc662e488be8e2b)))))
(br 95
(br 112
(pk 9 27 0xb4030319ad5385cf21ae3a5b8199dab6471cea6fd65993c5779bac3e109fab527a745bc6d520c3f952acf340c3b641f4c84281df85b373da076b2caa60d7ff6385d3a7f71b54335a4b334335a8f13ad9ecc9e55666ffc42ae9fd0a5afd1df02dd68ed5b8ffb16b8c85abaec1fc65fccb73a6efb2795f80b11fa2f937f65b0da9d6791d9a13bf40cf64353d138ddc81b5eab26e19cb7acebab0cd662196d1c436ad55380e6956c422c0c42f63f8c50b575d83a2140cb6fc21dfaa63335744c721a9d654f4ef6780a4f2a6819aa7547fb004d6378c7916642eee44a2388d67b955933171ad11c670f907ae07d778b67c9d027e3f92b1cb748ee027fd8be3b5608c1d9d1ad674684d0cab7f09999bd6a779ec7b4a2dcf10f8c2e1fb3d1ccf2507f4b14473d9ce062b)
(br 140
(pk 7 35 0xf22ed39a932cc9c57a1b5ddef41a7cae6a9ff5efd614dd949bc0cab6a8add6b2627b1ef7465bf1977b8acfc0e9ad59ec7e81badba435993cd521accbf7c979aade2d63e78d5726fe335e21023f8cd15bdd690cee6af99d0bdaf3db8c72ee7be5a26abdc2b4ef19d9e2f5e8098e9)
(br 175
(pk 8 28 0xbd4fbdd648add7b6bc2b47b326ac28d698518cdd4e15dfbc93138af55c3f33b3c67c2856713537a9d537bde6311fa5c7bfd1a58a8ac8cfae35d9eae5e6bf54cd29d8bcc0802a7e6bccf6c7394791f17b3d658a3f2a6620153ce56b2e749ef367a9ca998b5c92de3f591df0de5e9f3179b5ec21f335ae3f61a3d671bad7eecdfaffa9cf2576a8092ebdca6542978cfa3cb615815cf8965b7eacce93be608c43e3274ccf719b1dd63cea9d9a697a0485c7895d9d2b854e744c566da3e9ae92f53ee34fbfa39a265657cc74430573ede7987e4df5e15c6432b8bdaa6f0175c6ad06d23fded7214f3098adb6f238fbcd7d382b9d47fb815a18a1257b55e6d7ccbad7a6bf295d95cc5ae049384436f77)
(pk 9 29 0x81827c562feb47b091f63ac82bc524b3ba064c39db5a559ac2e6aa265523c63d96e9056cfaec947e455395dfab3aaae83b6d1de342181bad84c479d7a8a6ef30b5f29d2aebb1aeb836cdde4beab932e35915dc68a65c2429f9e76d0992c8ef22a3cd4d725b3c1f0efb55ef10b089aca5323056f3ecdaf32f3e6b9e40f9fc0c3f3cb1f723d0375bd87e9731c4d564a9b8a4b45d616579bde7b75bf545ff2f18a8b7b98b427c0a9eaea15653ee6989ec5e8d6b9e587e4629d7246dfbfea23cb7bcc798ce03bc5e95e577ae9d07de4d42e92e377239ae958a860e6afb3653d90c2e15839f66439ff70b67cf645d52ada8b40ef31c6f15b5e7b7933f8c719fbdcd7b9d10fdeed5c50aeb4c7492bc3f25c6716fbcfb5e265880ef6290cde8d1ad289957665c8be632ae6b589978f74a1c8e95d4e2b12c0c2e35b1446a53f27facc477d78b71d440eb95aeac39f75eb88daa5e16aad6bf7435931c3a77d3af67))))
(br 99
(br 159
(pk 8 24 0xdfe9d67823479c86aa073e4326abd8a033c5ee21fbc253992d037b1ef4c4339da5ef3a268d3f91cf6c30bfb71692c1e5b40c5ad68dceb67b79e6ae53bcddc9f4516fefc81efd07ec1f43f9399dda4aec7629984fb7fc895a3481878925facf57693b8d633e31bfd1bee635e985aaf33798e1463939c631a1b08a118d32718c7e67ec55b187ce331e0a7b90d3702c4b07bfe6f01a73cf2b147fddfde4dcc5f7ce807f6bb24e02d79c7fa22d775b0b3cee71ce4a9d5f4ab0f81f7b6353b35f2d4d942fc92499eb5f2dde30b44b7f7f673319dda5564affb79d6fd53e2bde1118def7e9dd27134ea488b3e210869c26e3818fe2204ff)
(pk 9 31 0xc66ed91674c5f12c1fc63ba8bfb67c7a4945c6b2b45a1f1be7c6f69a39c7f269ad95c6626d2f8a466cabea9b1acc6396b9cc046a1fe1f6303daed7a9d997be53548473255da5618e744d2b575956994f6a260d6aff8d626b63ddaacbe59e1b58e2672f2137ca38e7fd8054ebbef7492d8f9d07eece903efd1a1b634d43ee437638066f2bb5e258a6130f238867c87df61ff64c5cf6e8732528e5f3e660b44b2134a62fc8065b512d9d12b1ce4b601823512d6bf281f3ff3eca77517c83cb4ccc54f809bc1e25f3bd275ba5b23ea2f97b169ec2e88a8a7c63adfce93293e938bef128c734b63c3dbe48e57beb42a20f3ceaefc5b3888e6a868fa3b92c25a51a999674c12ef6d65e87964ba3d845af12f2807f4cb7e3572392175ed31a46ade37f))
(br 87
(br 110
(pk 8 23 0x1b67f0f6673defdb5e9bcf9cbf44418bee7eba046f44eac1fcf98ad2acb4ff27e7d067639919517622c7536454dd7a5b33fb3f5763fdaef218e5570fc22de6bb191a3c8885d9941af4aed7909ae66c94ff3ecf4ef1ff4c8a02e34ecc4367379955daf3dc91249bbfb122bfb17fb298e9c451e5af3ea7378847fd6c698caeaed53153536fec33ebd4f4dccab43a928322fb93e332b3bd822de267208a547b10acb5567902c4fb13f32ae71be7d07f05ad9213be2254c8fbfb55b165c27d8ee8843a26abd787f3785)
(pk 9 30 0x15c4e06574fabab5a41f631a57aeca26d88cce56ba3ca9a0cb77ec637918d14ca4237ed8c529b92a7cb718dc7036b9af4da3e9c6fda369d3710a18cbbcc8a212dc44a7bcc8a31c68854e65cb785332573de06850894e87af2066231f742885a631cf83e117ca8914675b366c3189d5a7f0f87981d3b488d5cea753e14e3a205d85f3173f664553e5f708e113a5beba9d372d98848a53d5c3ac23ffac4f1c2ca9d766d7a9b32e2fa0653b1d4c7fe2676bfe86265c6392eb83a4da914a75729f0c4275877e9ef7637cb75952ebd02ca721467611368d7f17cc5954f679328322a072426699f252d5e8a2f74ed7a3485920cec7fa6dea62eb7815ebbfb399ec4d9a66729faf7b9153725c39bdd15e89edd23bad680b0fb5ecd6b92e6b98494f6d7f66839263e93e6f47332e834e91daf6ea6f445ce6905ff66bd3c2ed167cd7495735c971127cb666ef6b97ba98ba696f624dc63fdc69ba19cd3ff8d228c5293e2d6f638dda2f7244b0329ed22246b180b3f9bb24226315927ae146bcc5eefe457f6d70b6f67da5a64be53f))
(br 159
(pk 9 33 0x2fd6bc0b55a6ea73e52e1b85710819f5e6a27a5cf20499654e69ba19d71a23ff66bf6129147e7bcd19bcd563fd9ec76ee0deb44f0dc0b2b7a14eb7cd39a27bdc998f0bd4df34fc3e44fc266c28fe0f4dd676bc96285db19aeeb338959bff03eded56907f26db639377bb99f87e5dace35d377366cbbc284f2aeb1c3cd9ce6d71764f548615d06f7d71760de49e567b69ae4f12ec108ef9974dcff093c5837ac7f6132edb06e4d0604922fbcc866acf163b5d85d6b699c731ccfc734ade4e83ad76a8ae9b81660acb9f9371a35a407fb065fdc059ccfc9b8c2695a5aa02c6309091c4b22bcda6b686eeb06efec080634d7cd7fcf3bd379fe7fcddfeda606e4d8e2998e1f93fecd792ff92bf9fd97cc77f6cfd21f8f3aa2588b8e8d1375b98e6d761e30537f1339a18d7ca9e536b8dff2657a9243798ef9ab6719e9e31c0fead045c292c8c729d719fd9e2ec67f233f7ed853a2f931163442e47a6693fdfa6381308674ab3b4c9dc8d1a3fd32eb5a34cc24c675a3fd5cf74dcafe64b9ef28b6736e90c1e5983e8f574970da63638cd966aeb37fb492657d218a6c346ace2cd8ccf5b3988f1ef33d83c9b14df03)
(br 175
(pk 8 24 0x328f39b496bd7d1f6044bd64dc05ecd3c53151306b296e264b98996fa7e4d009f66bb172b3cf669251151ff94e5f72a38abfb8bd2df06a29f27be907fccb5c4e6cd9e5247e3dd3a7b4b945a6608a5dfaab2d8ca9748976a54cdda2477fcf1822792e3bc6575f356046765421ff86ccc5859b4dc1f62a4a181df725d3a0fb4b1f9b4d8a54d3aa7176d5228c45d60d6502d8a1f0b7b36562ffc5b7a2d020f115e73255aca9114c1ec74eafa227b1896a4b515623c603d4f835c66a0fb152597ac32bd9af14eb4d414c569ecfc05b8e8b90f2b5fac569bacc49a02be8f67ea2d210ed6a3c65b2d6ae18b90f31cda1e58b7812c74e4727fa547d17f84d2300d7a7b1998a8bf422f9574f25b8f)
(pk 8 28 0x25084ab2adc6c601f7f372571752426cfb325cfce31361264676ea9ec57b9e61ba57d9b75179cda3e495d61107b4cae6a5bc7947947928fc8e6293aa0eb78f67fd2806f937b1d1ec1b9e318c6b5aa79332a110e3ce24744f5b3cc72c43e1741d4783c6697483759ce6dd35078ba8d6911bef95aac71300c3f5b1c87c735646ad1cb1836b5ee210a4b28fffe252d2db4c79ae2ea6956df950e2d4f9d5318cc861ee366dd65b808fd7a1bdf65b8ff2a92f74a359b40887b903f0c739e6ab29c77ae6a2799bdaa115df7bc78d51f823137fcffe6cd5bd2198dccf79b51ed2b19b8d5d3780a4973ad07ecdb5f8d6c43471cffb9d)))))))
(br 159
(br 103
(br 146
(pk 7 28 0x2d1ed4e39c3ad7669ddcc5e3366c727bd061ff231d5c5c2f358f6de179c78c73d4c918b38d277986e73388e7f955f16c23f62b80c9d0face0714c5f68522c76a62f3d9be72c34316dd747)
(br 125
(pk 8 22 0x29f9e3581d1ed70b8be737ed5e61691868ff3c6639f28fb636d1c8aa6c2e331ac87da12a3c59c64738b6c860f99eb51e2dc675730d1e2d733d83f5d81e0fb75b67b47b0ce2ffc54da566644d32baf5992dddaf962b78ae8b9d11cdef3629cb4b29ce8288b1fe9cb710fe5955d8eab1ace5e47c9c45d8cde6b73cb29cda4de992f462ebf19e6e3fecddb2177414fdff98ade6e8579e4f38d1cd228a6b91d3a335057fccf79f92bb7c97407f9a345f4e8ccb645ed2f245c6331ac8648e3aba4a3c97dfdbb45d38dccc6db45a9f27)
(br 118
(pk 7 18 0x1687c7bd28f19a0db647c58e7a10bfce178b45e8bed199ec54c2f5a8b6eb4b9a773c7317b6da69327718f67347b423df1d5997531ed1c5a5751e9e693cd94b31997a1d3a7121aba0f96a0c8ee46d85d0edfe5b3a66cf6de2eb28179df79260c7f419bc1186d21b88f7c60dc868e419bf426db9f9)
(pk 9 24 0x1aedb45aef894cec355e6916a76f5421efec2462f07c66db0f03e752766d2734f2454f9ed789dce8aff917ce2ae2537e845bb929e44f96db0dae922f9c46691e31c6deab19a6e8f3976be42fd77315c5e29b1c5f6192b1f4930ebb398ae1fc203f3e8317499228cd868b0b7576ebcfe433726ec9dc6f7d3cdd867faf32658290d1683342b7274feb3a2d067f8fc99fef0f7e1cf0cff58297c694eb3c0fb9dd86d256699f4db372211f619f39a2c4b9ecaabd67343ef79b4d3cc7ed376913584e8e7955d863376bf47f7bb2ee108c736848bf93cd2c9cc3394e9da65d5dbf45fcf0094c9dbc48a57046398bf2248c90ebdde7a82b0502d37229cb5d1e9d3b64a7f1c3f7562299979f21b8cdfa1d6d81f8ccf4f99a867e90b1c11a9b489cdbd685bbe55785d06c73e528bddaf79bc57f34314ef96bcf8bde6e37f6cbd6257b397eb3d1cdb690bd0ce435cbd68e71fa503ab5978d165b3358ef790d565b3949e334ea3dcc573cd29cc3c024223feb1753))))
(br 95
(br 113
(pk 7 26 0x32e65daff34dcf3fd6da441e2e231ede57a678baab33d97133fd8c536c7957c9c7da71c0ce318f3f094e9704714a6e489f73d955eb1c632eea941422cab1d7a31bc99fda7f1df35253760ab82d6340c86ecc2ef5a4c29d78a69217f67e1aa991ff4d92e4318fa48524d21ffd64ba067ef99f38ca7d292044c811e39c6b69d37d658a76cdc3fcf2c59269f92f)
(br 92
(pk 7 16 0x1f98c723926fd5a3cbb8ae04739e2dc11c9793e26c12b87cdd85c3d9162a4f3d81c2ddda6e25a453e3f0b9ef1dbe18ecad947ea753c5f7680a51c91d259e3ff92463bdbf22391d5af7b5e4f81768df771dddac793c19d6feb041f7cb1749fa470ccbc4c958a258f222776d95def9d)
(pk 9 27 0xae8778988ce648d2895eca98fff2336181c11b3c7f6b8fe4cc9d275c54f37749d2620ffbc33b35b3ac3e17d63432daaf00ff6f7b2caf3df65619f7ec0f80f995d7253d5d83effb3595ab673ade70a65c56795d063cfa6dee8d21874a6f5c27271f886aea48133dc9e8b61f818eb3050e4ec56796fe51c14cf4e466c36dbf58e63bcc1d476d9aaf18ecefd2ce47c3ecf11f67acc478d2627dfdfdb7cc116e5f4a3056ecf61b6fe4f712363732747f23f274da3f55a4af1396aaafdfb167c6b43fbe41f3119235f4b63889d9c925bae866133d79e7a387ff349726ee38fef9ab11c9963c79be7304cf4a6dfd988d24e67582ab7c9fce6e35aee2b81eadd8cb6ca6e83ecf7f4729e158a40d0ae3039f9cbf5e6ed7c9cc4421b5c27e6db9ece4d71d00c57c7628441183ba115e74e39118e5d7f4737c5da4abd2248b976b2a061ffef1ef65e4e4effcff885d0140d653f8ab991bdf65667c69ef9b8cdebc524e48d36b2bf304e34479133e4e73c62a62bad2d8d625b8cddc8be4f7a4d78ff112f)))
(br 199
(pk 0 0 0x0)
(br 99
(br 146
(pk 6 20 0x1f24db712c7b9d1f24d6c6629b340e7c83c5fe3391148e9b9e4e4661f11eba07d8c6b0e3677f638eeb4d241f608a69d5a7199ecd7b32edd9101f5b8e3dbe59ae63fb4743)
(br 125
(pk 6 18 0x18ea6d2759469e5f273354bad72cadff6bebc93f9b28e4372db0c5f696baaf148a7fc7ff69c62cead65f2de6bc478576a188ac50132ef96ba5)
(br 118
(pk 7 30 0x29decaf9efec4b1ace584f28f49e0f3543e9d5f42f8af2bc67d22d4303ef6134ca9f76614711f9e661ff563cfc90a7f65d1fe0b24effe09f23de7f181fe4ce635bad6570ad272fd61d71edee336bd85c663e0e500a13d7f7873ab11f5637c4dca77e4c737ad6e8b5f39e55ea567cbd99af94735e4e3f8e626939ef77223791d3235ebb10bf499f784f8ccf30b97ce9f3)
(pk 9 29 0x6f69b0b8df2d7bb4a76edf2fd76abb3221025887a7e73c41ffe74d9e693a6f4e6ee7c26e4eb39bd0215fcc509e63ff5b5dfba99bddad349ce5077a1f46e70465b07b08bad7885829febca89fd7f7b2b3c7b099a74b8a12c1f4fbdcc6a991a57050a57a189bcfb796d54d7aaedfac167c92498a8f219cd82d77f7d63db1b3c6ff9c43e32cac09267887fb905875b3d82de9f6bbde4c2b55a4611330532c149bea8df019ab9a9230b1e1433f981602eb499d2387cd9e49dcec1486fd6931b78634ceb9e63f66fab1be8b3e391ac1f6ebf4d339ac9e601b1e3b05aa6ef2957a987fc91fb56de3892fc91eaf1e5ae021fec607657f6c108c260af3c499955375deed27239bb49e7405b76e4ae9fe0469b9cff4cf669c8de7f91f4cfdd322488bedd016ab2661fc81c8fc6536217cfdda69f49da567353c112b066d719a699f7ad))))
(br 146
(pk 8 23 0x918678ef91ead2d9ba35cf527a460fa3d867b35f6e2ba4d0ccf6237c8af822dd6c26e51c7f6c2b7360b5e792e4fdc8fb6e93da6dd46816cd3775c5b82c5b38ecf1d9adbb14e33d6f3e43c436db2fce6c73886661d10f74fc4430730ad8f9cdf1887275e2fed9e29a9b59d22c78b067acfdc0426de29ffdcebe5686d0cecd4333cf4530096bfb8f619f2e45a0e7b6f872dd3f619ec6ff973)
(br 174
(pk 9 30 0x1cac7e05875feccad7898e747fa9e728d0988e7ec75ebac63577cb3693bded3d71179b26cf99223fb99b2122de5fab76516e044b6dce62fb6c7fce874df7fddaa7bdc5b810cef26d91f0cf7bc5a62cebc6986473adcd4f69b1e4403fa005167fcdb5def3b97ccbd55a4bb5ef671bfdfd8f513c42ff9f928e58ce6938cec8dfa2df5d25966e7ba28db32e4327c6d2496ece6396da769e4897ca7b894ffd198e6c33d18fa4fedc9280b73cf7687172ca2ba6e4cb0cfc47d878202912614f8bdfe07619c45f39bb5eefd4887c6ff2519e84371361808e6e7e45b43e79f2b6fd8fc7f6373fabaf3213fb9b8962cbdca2e7d730649aebd02657b7361999b26db69f198615359a4629aba1343472da4290b2afed5d1068ca99d1ded7cad33dd973df49cccf6543e0584c1f4efc136e7302d15ff279f6d9f0843aa22c4b71acff245e78f58e6fa44cf7cea87660bc12cf9e1d37ccd59f54cff34dd564ce326e02fac980fa0eb3b551efe1da7e91badcceb6ff654ae7f8679347932db3fbc4cd805a46796e9f88834e6d53ffec76bfb3c9fe915c6905b0d9b3f428ce7376e112899cd673c99e25d5ffa44678d3fb1233cb4b3dff105264427e33b8d8cd5fd6f)
(pk 8 24 0x1ba7696e3303b6e1f1e6dedfe31dbc1f2eda679a3c4eccc7c1aaf828d0ff5cc193986070202dbe3751ffb3fb0f06087d2e6b753beaea2db613f9039f28e1362304c3e9183d873a61be5ba6f9cccd9bd2528f46f7b305c6c660e29974699c93946f12e768abf7828b9d49cd559c51afecc3039b00a9e4e45017373fb6308e075c4707c8aab7198d231287df2dec303aadfd8cd373ce2cdf698ba9171848dbd1cc665d1a671fc1f6d96dda47931993a1e7317c337b3b5270fcf69739a511ead86334fdeef36b80fc81c2fb5d78f18f384059e66f44f7fd8633e0b089409841c03c66102f5dfdaaf36ae7c83e5b19a77874df1f3823753c8fa344737924befed5d13d1671b3a18f25758e71015bb969)))))))
(br 152
(pk 8 24 0xc53180a49fcdf3a01ee73b8672608759e298cce6c366d2463aef7bf0bdba61b786e7235f05243af70139bf4a014921e1307530cf94bf6ea4b34de6bad9987a996d672ccfe6ec9f444eaef8bfe52bc66299cd1a7b1f8b931808b74ec937b53657730aff34cf746b2cd3a733f13bb2d1088739fcce494e8d68d013796cbc7e2dd3e2793b8be334359c3bfca9f27b5323e2992a465128b4ac5f457809ecb7867f910770f0b8d6db5f48f8e70dc66cfbf392dace2f9fce67b011bb4445c43ddfa8d595603c5e6779ac874048f8a65fadc44915fe18fedecf0bfb608be22fda13d8d665cb65dfdd7e99cb6619e4f1e56eab336c842dec366daf443f133986efbb889f87a9e9)
(br 172
(pk 9 24 0x1f891f44f76a6e1df6a7d69275b9189c8a6b386ed5ee24f59f6b26ac55399c7c709871f3046bceafd6ec26a9249d4d3757336e276875258fbdd5d982ae71021c8159c19f0c939b753a6a93de97ed4cf97c5aa23dd3fb09b6e20ee959a653f31a83888cd691374be3d7cf3c67b9accb6331cadcc8fce8676a63f8d236cad0b6f4fe629d14d94f3d292a72396c665ebed64f6d783c29b9629799b18ad10a1c76c54f8cec201446d2b3cdec7b9279d38f764b3af00b36fb18e96f3ac7e17b998b9911fcaf52cad389f20402f99d34915bb4f1d9e19aa75958513cc3aed1cf96f332d730e5bf18d945e4759378fdae02c444bf0b302cf4fa491f0d94b4c13343e74bd234b7091c5e6617bcc3ab22dcc73a6f612397e63c3d780fc3458bc8e8d6ba7fe42d1ba4bb47c5aef78b39236ce9d1979f3af35a833ce86e45239a8bd99493e67deaf703)
(br 177
(pk 9 29 0x3e23e37a11014b3559a7d4f97117b7fd601f72fce62985d319ccc5943a59edb3d56f549ddcd77a9fa6bd7641b1488e922177ebf8b326c770bfc8377ac0cbf2bb77f76a35cc58a03a4eeab759c48ea2922d9ccfeceef24edd86eb5fb5219fbea28dfc0c6a5fc9f914607ee5e7cb0ce6f5692ce9e7c86f24fed79ad11ce632cc0f65c6b0b9473c0f2997e0e2fc3f0c66515b29c1d0293fab38cba49a8d6290b832b4f114c40c0e19c5672d8cd0c6b2207d581fea7cb0cfc748d4f5bf40d1c0f03fe443633facef52cda5229f1996e9eb7093f214da8dcfefd2dace733e41d3cb56240dc4316bea39e190331f634f2bb3189e0ea27888c7d611e278129e117a80e501eca7b03be4b75f97f8629953113c86fa419d7e31b16a6be921fe4d792a78d51c33f577c235618cc7396d27923559cc6592c4eb3b9af03a251fd3d4846a046207598efa753)
(br 202
(br 105
(pk 8 20 0x6abf0b85f9ac317deaab11cfe23b349d29b51e4eb02dad1169fe2bca2e6668cebd0b9451fe4d2b14cbe16edd46ac93df27317c047e39a5aab14c1c5fa3f87e62cd456d8f9e6fd5798fb113654c8fa9d5991f53c5f2d91632f7e45cefc916a23f17cb6c523e17de4a655e9253d153f0ca2e62afdbf86e8fa2faaf24f5987033050dcbb00ea659a4f14c1c35bf0e98fa46be96c5f39d58786f247f2477a38a6711fda9b6290b96b188dcfe7159da9b6b585cfe7159dbbf9a23e7cd68fe35170706f7d177f6cbef502ea7df8a6472d14bd70c6bfc9bb456ca7c5446288dd56c37a8be6a07c7791f4dd1bdf8a69d1f3456ca7c53e51f7b)
(pk 9 30 0x3b96dea19c5b77634f8eede622d6da8e11dc1631b56293e9eeee04776bcbc6aa3a9945a9e54165ce446db2dc75bbd5b95b1f179154e1c46baf63ea76bbbee8e293c09ec6b98d3a023a8e47c5baff34539da676bea11e8d3ca23335f7ea763edb59cf715e0eb74be01388cf861e5efa2c36d91d8fb6ea791f7a8d994e0ebf88877f5be8a2e29d6d91fe5f619cc37a92405b157689e02ce765405ef6a02362b30c5340a2f98666879f6f30bfc9ea47388cf4f398e9441e733dbe53a89e2f23ee86765c1ac7f20c3def1d37967446b9a292d946ac5b2f16d9717c7f0e9981ee629956dd473d83b1d818e7eaee0781c3739805298cd4d8bd673d9971cc8f577d03ccab5c42a79ccdf448b4efc99bea2ddf46a07299ed8623bc0aa28e3b979971b32acbf5df684370bb0da9c4def3127bbcea9ef908bbf0b8a602e55f20bf2b3a079ace629a22dad4eef9038f8476a2bfe7586332dadbd0c4c6de4e97c93a99f63afb4af84f5a79cc3cb7fc94e3d98c92f29c2f1a4faf95a31a9d843f5a7b2bbeccc3ae53b5334162f6a6cbd9))
(pk 9 31 0x51dd66b488453d1f33fb9d53c5111c23c81123920a6f2f95169664b9d9b66bb91dea27c5e2202867fec1147cc2eef7497a8ee59da85cf889194c9114f492344cf8ef1ea83d0b337e26587e65f8ceaef71f1baf3ba7f2cdf25fc57a0cd32266e4f0ba747f44dd4705f9ed4cf2cd897b8a250c57a0d22299f8aa62468e118b4a3e3f8c41724636595e629ad59a5f38675a748feb824e97aee69a23be528bd99ed459daa88899701cd4a9f59ac5382394ebecca20b32e173af363f24e153c6ba5ed1b64eb7aadca3a98dbd2b17cd4e34feb45a3e2225b0ea4f66aceb585c48d670eb9bd47bab30aa6fd53d446ade66c6e6791f3f102c1ff25b99ba991c7b2a78646eeb88c33523ecd14db6358f9cf4ef8a6453781d9ac3510f488cff99d59c6667b18b399b0cbe1cf3e4733c8e598cfd4c2cb4f7b6a65b93b7f03))))))))))
(br 134
(br 127
(br 154
(br 167
(pk 9 23 0x4f8ec96a86cf63f69d6dd06f300ca984437d10f2af4a3a0ee93f33e1c7b2f13e623a2f53a1c7fd18090f5b649ff4f81eae132ede73f173c397ac4a76ecded3438f3ab3e87e2167b42fd7fc0b43a9fcc9f314943d18f7eecbc27d8ebbc5dafe24d9bf54f250ab68bddcff9dc5e6fa8bade71ddbccc9f9e41e9d3b9dec12d31dd5c6fea8f6de00f760f519465e519d0bea5064ac12439f8dc7812eed57d8b6c95388289b0da9ed5428ced7b17dcdd89a268943c93de8cbd799e722a342b5462de5fe2a0de77b9f9ee5ee4494faa6f50e7ac3f7094199f0e575fc8abf3924b54248a5e1ae79cea90984a389922878c45cecc991d0d88e3dafd16beadaf3abb6edfdff4ea1d0aae15d263cf3e99087fddb751ec7d5292dbb5eff9e8353ab6b0a1e7cf7c533c9d573d0a516a78ffd6ed31f4ed053900c73b743a0c4d8992b99c878565439cff39e647b69fe5)
(br 179
(br 177
(pk 7 24 0x10ef08b144db54ee9d0b806cd9f59bdaa3f7b86d61594a59d5336e5223c5b1f36f5d3370c3bbf63a3ce62a6bf08a1da8d46aa9e919b33346c91d10bb48a496a4113da447eca1b2afa22972b6ddd693d7e174eaa4ee8ff38472d92e29dd2279d1b0b1dbb19)
(pk 9 25 0x192cce66a92d23f3ed84f61e8d68afca651b5de0b9f96cca0db12ff0a41653c6d5f9ecf3afe4a8e88d99e77706563fc889b11e0661a56e842c5310b9f6d50c9a86c77d240f28ff1f07f64447f06d3d8fe761ba287d638643f8a586336492a98b226d6818290decb5eb69fcd53a0f57594b67eced1d7783cb681a458525527f6eb0c6b6a929a97c4e814323fb6e76ed4f8be0332a07ee8d079ff9d8d6f746b0d18dfe0283ca996c2fa3a8cfed345164a7e0fec88944dfe7f356923929d9bfe06b59a6b21debdfa797695c0a6668cfd54c77c700b1a42fb8443bd57d8e8175fbb97f5287d2c852a2765f2ce28052fcbe0de8dbb01984f6571dc0c446cc80a35aa4f67e310bfefe1c6f1106c8ef7b76bf089667384ece1db506d132a46efe518a6c51f9ae91b76102c368ffa21106df7bcc1762372b5b4b6291363a4552489cfe706c769214ea5e74eaff541281a7436c56a8ff37bceb2112cdee3f8b8f))
(br 175
(pk 8 32 0x21a68a6d7bf48e6a3b62a349c5d2aa9c753add35176314a93bf442b69554e338955daf9f24f0e25121fe10764a865537a4ea30fc76a35703ad75f2448df649ceb4371135463ae3c4b5747abf37ce21ee4622b9fa4fee497b10fa1e26a355e39f3bde913ec92a3b247cf97e7a54b8d128b14bccc8c377e89ce922cc50e2206b12aea945a159b3175ee54979866d046913e2512675cfada8efca628ecf2576518c2ea9aa12f7396103b8a76dda44e25751928c97e1917dfaae8ba625b4f7aaf3389f62181675a512d39d6f6d50165fd77fac2219785ee4ec550741e5b692579c0f69bed522f3b2b876c4f2876ad187672a27a1db554f42a491d6d4bf65b64e722f1e89e577)
(br 183
(pk 8 23 0x135aaf7311d9f60d87694bc06def32c714c985edd8c88e6dc9d918e509eff4685db9d94a5f2a625a77a0c528d3db6ec761a88787e1376f52118948db23887864fb516563ec3570ec8e4a25a34ca031287935bb1f964f4ae1ce33950a64a49cbe9f42fe64aa3d63a8b0daf0c8070e318b350d097e4e7b00d8fafa62f7479350e47931f89a5d91f1ab5df952cad08bfce1333219d78326257fa0fce48e958f73696b17d743b36e4f421780c66edd86be8f42e19872bb274687e253d0f23ee3b9)
(pk 8 25 0xbf9a7fd7da326b422d9785c4b1f4531e0ed1819bcbbd1f4a983cdf39b0da114a89294cd4353b13396fca965f391ebf54a9b0e9a953670ef2a887637d10daf735f3b54a99743bd217c5ed2a32a7ce570b877166a47096ab1deefb2a5977623bd91e4a5745afcfca9075f6ddafc6453c5886628e0f619ed95ba1d6951b21bcc4f6c346974db8bcd5e73fc1b5fc3864aa25b2170bbc5d028bc63ff30ec9294f81a350e2112ca7bb94464b287473b14e5d21cee8c870c87487b3966a32906c553ba06abd222f26edda43c47b49446c942668f9cc2f27e258840b539d7af0cbf4b3b76db9ec5219f73ae8d94d4cb0328ddfcc81ace1721f5abce218cc5b9)))))
(br 161
(br 157
(pk 8 31 0xcf3b9b760aaea8caa35b7c1edb2d89667e588f7e0183afe1fb75cc023b1933ce70306ece654a6eb1fb4ef90d414cbb08fd6b9d6e865a569f33c45ee594d2b8a48ecb59cdf00a88c3f5b518b339a50acef72b911a8dfccf39f9ad2743ec76db0edfc3cd65ce679ce37cba65eb33f145b220794b096d46f728dc9353e1db798282394525b0b93bcdf07a46db250a6fdd672f702654f80e58fe1ff4fbfa453aedc155d19d9ffaf732e4a7351b8b5)
(br 160
(pk 6 17 0x1fc5bcf3b134dda136c5d22724e85e06684dd269143668136d6a750a3b03b5e01cf16bc9bb4e3cdcfe93bd6b22673dd871dda3)
(br 172
(pk 9 25 0x19e68503219a85b0f3399e5b79ea11733c5607ab8863f912af1cc76c748f427e222990db7170cf829bed2b49c030ac3111ed02b03bfab82233dacf31fc88e87e7305f3c2b8af18b3d1e365edf84d0f1ce7f07cdf05f749821929f53c67538498b0856b6bb80891f03022e39c27e703a9e7f6abec39b582b737b8b754932239e78c62bc929188e7255e0e0be856b03f9e7ebf15fe0f2b930ec2b5b415897993262ee4789afc9a1140caaf7590ec0bef3401cff3ceb573f84a4e619f538c40a48d72c399fad6868af19ef3b1491ffa127c630aa76149a783b7e07c9eec6690cfc226a9395c961b14b3d4f7b85693915da9fd53927d27083642553ad68c313f2ccba740c85770cb95cb70dabb6469bc7b54cfff9d93bc76e23b8740e6a715e215bb307bfe9b93564aafba3)
(br 91
(pk 7 30 0x36c25c791ca31c64e685be754323c1c7152b1a9690cbfc1f8db788e38e6594251bbf666f2bb429137d9e9d5e2550b8ec59a18bbc8fc784b47168b6769e218dc55770964363c578b339839bb1123e6e21d75241bd18e886259300b1546ca2d6eb285cfc5a4b1cf3c12ee8500ea8ac00cfdbb37cd54796fe1b)
(br 169
(pk 7 19 0x2740e8f03c76dd90e4954371f8baca0e9b927cf5f4ea2d8fafe0fe1e076396e503c9c437517fbcd789dc74cb994baf714a3da87f1541cb4361ebe8a68295c863b87a0676c7c226f1ff15847f0207a28fdda2bfbeff02444bd3cf3d7d2abfedcd7a4edd9bb7da68fe3fd3640d549a29261150a01a77afab6bb44ad4e4d2bbff1e49f749c7dea83e0fa3)
(pk 9 28 0x2c8e5ab2896570ad3acf32cf8bafce60a07f42b812648dee26b104e28cd0f2cd6748bddcc35ea9ff5ee509974270a13471cf4216728081c42ae222b83a1e15885dc11cf10f2c684227765aba49d6b22ff3f4055cc431572582e2239b778ae918abd5c22cb95793249cd0ad54d1372c3ccb0e9741d3be7c78cf8f6d81112e3c8a1e2ba3a758e9110ce4980e8f08e68af4f3f33c1e771828110888c17f87c9ce4eff43b3f00a6bdc6a9fa44118ba3b62b5fc7b9ff927732f54c4eccba07bec0f1db938856fe9de35b5d1a062740f5eb53ec6aeecf0ad8a1fad18b998a0e117f3887c1462e4310cd67766c78b36a0eb99ee0ed9f6e59c9632c07e701f1e37063676ff37abb9e2687a8e3e99e25875462b2471c35579d1a930d6cd983b9663a198e36a3c044c1c4791d650aeb2dfd39824072b147ea1c927d773de8e4effba15c0efa1c79c4536e81c3f1119d9426c45d14686ee6e8ef46fc4b3b98ee24436a0ba8cd42b5e21e5180aa86a1ea35a0ee78265dcb7f265be1b))))))
(br 175
(br 91
(br 159
(pk 7 31 0x15c17eb4312ad44f5b50a0382d529b9faf5ef538af85ff34f48ceb3b28deee2da552732976fd629465ec8caa53c2f5a1737bf43add8ff542592aa967a758e4a0710a4806f79be1ead131f810aeb6cf3989a74c70e89bccae772558aaa126f19)
(br 213
(pk 8 24 0x2a83b772dd8a9d6f85ecf1a92bb429d1323c4df021c4effe339f7ffbd5b95d8e4a9ed24ee4575b147fa9ea33fe76370980a15d6c57ee50ae1df65d33f3adffb23f404414ec69de9fa3bbdff3ae8d941d81d53b8cec49f47e93bfe552dc9fc6147dbc91e7f95c63af53bf442923ef54227743b78671bfa552c14030dc329f4ee245769b2991c92dc7a5e87c8f10eea5ff29e673b3910c974c56bcc5437ea509bb021dea8777f119d9a872a7287764022e51354e9e85fed2f63d80e391f2413029402196212c33373ad243fef)
(pk 8 29 0x18add192559e26cd7139a508b694a2f6072caa4952a9cc6cd67351fb2cb5a41fefb1fb76ae952f6f38f1568c62bfe4aa76caa5889a9d65bcd0e87d254ae7b154c50e434edf425ef678bec75949ef415577b7b1d7a172cfbd443cd32a49a9e3fcc5647e5a1fe7b943d8fc7fc7bde5a17388b69596213f776922a58d193b4f1e8fb19019ba8f0a98f66ada1a1f4fc48fa22dad3285d46a3a45b65b2c76f8b66f9bb5a4308bfe017fd5c8e10dbf7d6ea88f7e5cb044b401e5893de7a6937c95542de5acb7a749b80b2b89d6115147b4c9cd32bb09dd3add808f467425f44b3895c22770f8a27eb5668dfd2713be508803432d34cd33f6ec43cd32c99465fe7b8f1768fa548e2df658457a57094a93803c73de320f8f45bb25d)))
(br 56
(br 186
(pk 8 23 0x5e21e9593dc9fe65a23355dc2ec0a312e8a74b9a48a29a68e698dcaabf32c7eddb7996df4e922a737b76b3a4e852295688d596ca93a89145e55135bcb7141f8175842cb9bac8167eeed4677f31e473cafd7581f25d4177a6f992aa3178c42bc5b2e9be1fdfd49375f85e031e7a2de5ab39e6ecaa7be2b544b0889ade7b3762ed5c929393565d74e2aa15ee9bf9924fc5708a14c4bbd645592c53f569673faec92ee21896646ee571fd1801aeab8bde6d26a75594df2ed81768e4ac884f22f3ed0a2b9fbce75e2b55944abbe25a95f9cc21aec0b770bcf60fa249ea3a439bcf44951959a89a8d23334d5697e6f2dcf0d64989bd9eb2f3539e4fb6928e5753b)
(br 159
(pk 5 16 0x7ea4954933707cde09771e98eb4113f22ac8dfa3067143fd2d516e5)
(pk 9 27 0x22470792689ef5f9a1cb2389678d71545e77b28d92a527d528b2e48a3a4ec923b024a10792c9427e513dca1bffa1068f40f28552dda1495f609596c89b2eef8df65a8bd9bd4ec53bdf432628fd0c2f0c95e740d99ead094fc8af78648e211ea9caafd154627e576576dd966989548ba050b7a0fd5cecb23b42bcdb7270ffdc0124e8ec7436db2d522ea9eb3a15eeb2d233becd39e0ed4f0ca455dde899347a7931773485d63aa334090d8edb1f896f787e48c9b5457939dc7ab43dfbdaa3daaa54cf3dada5afd6bc915fb51e80e51fab38d7acf276f73aecd18bbe4a9edd77a65939efabc7a5167810eea4bd9110aceb2cb6dc91d2499ec462cf3f24eedaf33fdc5fc92a8bb4651979257d121dbb895f6110f859b53763f3dd110d6b3564aa3d5f87ed3a732d1e85c648afd221a444d9a3592a3d0f4641d25a6e1712ae69dbe8d5299435598953c911d074864c312f6f9ab4634b2ded443c26268eb78df07a8addb128bd46d781ed08746b4eb4a4f457df947e70c9d85e7b1ccf6f3896fd3789ad644324a8863fa26dadc7096435183d3a136fb487eb40ed7845bb0fb9)))
(br 63
(pk 9 26 0x312b9f8f58a4d2289579afa2679b12d127718ea957bcd674c5759f703e4e0df3c3fc62f7c2a7a3006a90953acb4e481ea304b4cba5e30bdd94d7cdaf53bf45db15aa79811ea4e5fe0a2f49258ccb4c7f848ccc29741be2bccf33f2f43e25b14dc9a7d856939a60f24a54d362f3135e62e31d5057944ba3fcd52568c627e31f71e8c4f34d1d03c3e9d724591007c8976049a26d539a9ef7493289bdd5d53c5ed52dd5cee48a4b13ccee2f3101afd6554bc552693568c94770faa43c259525e12e3d3a7b5908c25e4612c0a0c955372280de62e8aa4cd3f38f20f627e989f6855196e3fc7aae12c1e9b8e43ea28500c9c49c3d69a6a3db80466fc2f34ff4a317d381e8a17bca6e1979927551331c1a2fdd06aa41eb27117f96806dba1f55796f3cef7ec0b0b882a9ed789b798ce62d522874dde3ec35e51f6761dcda20af7571f61f074b7142599476af7a2daa5972c893cda604492a8e98885834e235856cc83e9503d94cb264a8666e2b9ddaa5a2f4d329efbc2bc93b85617722c56bd647ebe922c43b15d89cb4cb9d8a13e63d9f69a0131556f)
(br 70
(pk 8 32 0xf62d723cb14ed3be4399b467e758feba134753b7d2890c98f36abf4aaf7ad494a94e3f570ecbb6390cb62103954254ec29419d2e2a7544c53d493d9bef3abb641cdfa9e4b14c593885991b303befcf0956dcd0ddc43d7d87e2b15584b295ca0de4f0fe6e079be93a8c0ecf2b84a491cf615a6ef399a33672f42ba90b5a6df28c3cb2762ff1be4b315971bfd9856334956892c8496ab84ae5cb05c64cb228e6445fe1112c1e4a9a6ece8caa1fab863cad23e631f785d0fd5d467604d76323a0c8975216cc7ca7e2dc51db7668352751bde8e90ec2dc7384e6142b39f69d5f4ec4d93b0bd62558b321ee55b4f24d1093a3dd50addca324e76f78765e9fabb54e283bee20a12e6e37defcf1e67eae2f4bd5b9d9f69d277de15bb84451ad2cce293955a7761f)
(pk 9 25 0x79888efe2ca6ef323f6139d10bb34cc999a34637ece2ed370eedf0f8ee9baf42e190ed482fa393811fc64ea3d33ed8357a2f4fa1e76159a765220bcff1f96a4fb8be9fe3b12488bd0eb2bf37c3aaa21cba9b57ad3079aa0cd12543b1721f7637c76a2437b24fbb0abaa4d54d18346bcac54dd96242bf787ea4fe63ccf626bb1fb5e051ddea32f42b21315904c90498e2964cdc52f3cc62f98e9be920971178961598d49e6922f057c295d99c69bcd2a552bac8bd7a136c50b942d262bdfbce9b90c1df0f9c4652fa915d88bf8fa30aa5ee47232766990b676d9352708b2d2242a54fdc54919f54023b612fd2717e532c5ee6191ceec3b077c49c42b4ddbcb72fcfdaa082abb3dbfcde72624d49dd70a6aebc6f2698a4e3f5b50ad7915ab5d8223bf696bc2b7b6aa5401eb03eb14f4aec95a33fc79893ec5e358f45fbde51ef553a1d3542bd7a15bb87ea6a4988b39b816559e65c8a47ab8ec19d5438336447d4e299e3d771dc76e21ed2a2b0492a670ee1b55cea5ac21ac9b2d8353e8566ef5932e6e3d43b5ecf012656dbe51698eaa42d1658e6dde90c8f6ee5fef79)))))
(br 91
(br 210
(pk 7 22 0x3b3b9646cf68f6a8fc28c9eecb506bdcb21886df23da9ff548bca93d9ab971ec52f4a75ed485d34cf7d844574c7763fca65b215e90cf245a3f2d9544b1486fad67e5bdebe9c4cf3b0c8567a327d9ec2e25a06c307cf7de96aa4653dcb219c43d15996d4c415936387b468f4734c7e2cd883edd2a91f5226f78565ebd90d44cf6a9295)
(br 203
(pk 8 27 0x5f5b5481d3a4eb7b3c4adac6a17cb00cc1b3e89537edd06505623ec045e85699bcf63f4d05e0623df6223ecc45ecfa34a37f92b788ed46b41bd9edbbfe63788a6940e1726844370da0c95b25b4423b011f90d86dd2d03b7fa0cdf0763c4ae5a76f46ac78442b0d92a54cb554a7c9d443f20ef5bb3d9be176d8e7355a8ec5e517d98a0e17e799fa15918888b62bd23b9bb9d2542b2a625a4e2556a8b88594a89e90ff3c0e9d6280b6f947be749d29685da1d39a6e93a358a3f0fec9aade011f8ac76a33d)
(pk 8 29 0xaa49a36d92aeb43a74def33da354ea6c84775e9d98849d64d8b45f32d2a62436da74fc21c2943f3d04b50f5e43dca1ed112856550718f961ce4d9edb16e84cb0712a6f8acf616e56ba4137aa873cb6d44deb212436153bac64d21334e585e3c53048fd2a54b7c4ab523f3c4ad90774b46076ec560bce84715a0673352d0b935b60be5b3d44952f804441fe98719f46910ac9506f52fd154be9dbd08613dba510e7411a1d5d356792ae238a74aa9b8985cfb658aa2b6288e5a4a9f51a15a0d86c92a69d185e32e76ee322559e916585def6dcdf3503bf42b178be9d2380e528b3ca7e55054eb424ed9519462b2829768d3d5b)))
(br 84
(br 160
(pk 6 19 0x3992a57131f62debf3d7ec36e946745b6792a26c3ff93acf2bde969ef62d4873b62fa330dc5e68d3543d022b0085f082b77)
(br 203
(pk 8 24 0xf79168daa3913298fd946eeca57d232e3f6e6939d4462e90734cc4779e1103e5f0fef4d2cf6a1f87f529532e74cca4e264d276f4cbb6da463fbb0e9971f9356b1cc7073439e67b1c9a938fd7d1118d19374a88673518ecdb1d94c2e0dbbb12af63de39a107737e01710e74d90b498ac72654551141a896db70db4aa4e72b15251a2b9daf43ba31f85f51b2ebe80436a37134a74236417d9eb51a2b3d)
(pk 9 28 0x1e713254c2b79d9625a8e90b49dac72d2cb90c5a13cf6f994befd1327a0fc9a68df0ff2746268e4992a2e348ed7d0ad3af7cfa83268bed7bf42e43e5ea87aa3773cea9921f89a89af81a4e3dc88c68c222a44c4b5e87cb04fe9523feb1c99ca251519d9e97ea2076936e4dbc59c98f51aa32aa4fbb33c9392b7e3b428968d12a223dca0f9c4a361b21e8ac396edda62b23d21c7a4d75a34870a1589a694cc19f82bf7954defd1dad1972c697fe8d7e7611419344d642bd501f33f1d1af3bf51a0cb5ddcc256ebfd3abeaf4e21587ab74916c2b7bf49ec7a81a8e78539d219d4edc2516d96d3a3d3890ceb9a057a41c15e5bf54e65b516eecbf692551e5a01a15451af3caeb1eddccb2683e4aa8e4b98dd8be857ff29e764bfa34e83e710acfb2631f391e36ae1aa3c22bddd95c082693bb516986925746b23b49732f)))
(pk 9 30 0xe4c244b08967cb5f4cbf787e73826a4cfd790e0ef390ecf3b2a80eae67d380e2bd22fbac8667b2d3a159f623a45c89b520d969364662e99554e95fa252184b2c9314873f3d06f9fb76b6cfa766c5d6292695caa7d8567169b5ea77eb086e439ed19ff0dce464726850a43399d59a393d137d6b69a1d799ffa62c70ad95dc67e9088961df9c9512a2d27942b5495396770c66eae856322a6730e1d817ed8c9e255e2176ee741165bde771cad12aaa0dbefd21c85a3268567a93aa17eca0e5b5491f2c659be2ea9536555159da422018bf1e65bed2723c14d4b7c6b0786e472a97947ee13f3952e2b21aab62722470916e0def79a4e2b147285cd0afcdf12de275668a71e47f586e7bece37df66bfdc031ac27e7239c43ab2d4510a6fc0591aa97c5373505d29ec7f894571e430fd6ce2e6b224a8cf71eb2b6bacf33f389f6159379d2a0570aa77ea34257ea2eb61254ee321324338bde1959c0e5b685cd8345e2567dac8e6df3b4501))))))
(br 115
(br 159
(br 160
(br 105
(pk 7 21 0x2188ab607136ec2ea724bb39f0f73da4e46bacfbeaf0f554176eb5f6ca7571fe4f499f595e80a1261572a555fa2baef2d1970329f49094fee7087b4c2552b96bc915276ec22c9f792e5396e554884a9b0bb79612ba07aeb3)
(pk 9 28 0x6a68aa95549c8a1b8df26076787fd95f43fc69725dc685dc8ca757d71beb22f2585e1b85ce7ff1c9984baeee1953d79d27b481cb4414caadd553712c7fbfe2f5916b9db01feb417d30ad7eb9dd840ef212814b37e9e5a9b099a17257eb536175d39de1ca7492100743d719c0dbb17aaeecc2bc3beeb655fa571beee19a5db60589b4dc5d95723108b6bbe13c9af2465e7d7fc3da943b2e7c0dcb4434754816d2cf852469c6fbf8b5cca9cb1b62f436959539fc5372dd884d281bb94e85d4c4c8bc8a5767bf4a9cb35e35a4aa20aa702c42799fd30aa22adcd34dc7a48da45ef28510c9965acb4cfeba48f2d4d6612eb8f4675226c21e9b32454fbada7f4264158f85e6bcfb1f1369b8aa7a79115a76497b68840b0bcaa26b217adaeb2dcaa20a5de9f536a7c6e058842f7969c249ed0b6953eeb6ed861fde02d8495d69df12a9cb712a66d2ca93bf6729dd657a6d875cabf5e49721745c6f9ced8f2ee6bc0c7fdd890b72269a1cf2fdf787a4a9b8876c87d27bcffbb469373caa47a8d699a796c36b9520b9fd5))
(br 157
(pk 8 30 0xdd1d3e116596b4ad6577fcb29fb69f654f59b6428e0cd0dfcb3e5a4e53dacf22be92dc112c5540dbe9bb085a5919976f73a6e9f67da4fc6bcf9bf9186daa8578fc285993ece67f3c9af9536e4e1ae8fb6cf5710bac4b35e4bb5ff598527d1675adf2e85b91028953fc629c02d949c5db8c8effeb9fcff35dd693af5c67f7fc7f8858211720a73339474dc1bf5b0f5c429f2b8a66f9e4e6199cad718ee554b1a29ceb2d3992b919a07ae2acf8dfc8dc67f8708f52b2ed43fbc16aacfb23014e44b55ee36db0daf08b2defd5)
(br 146
(pk 0 0 0x0)
(br 166
(pk 7 24 0x32c7f977dbe451ce0b762cdec53479b6664892ccb0734d96c135d0aee944acb618a633038fe7dc637c37dce7d57b05046e3198df72dd84b05686fa57185ce44a533dbf836b7ecec14f892a39c2e298d67b03b8dbb19edf7f12ada778d777331be030abae3f65acb09ff11722d12664b28db3aef9e43be214fb09aeef4e3a37c6fad0e97b9a7bf7985fa72d4ce6797bd3725c7e1f)
(br 86
(pk 8 28 0x2abd899c8966993e4755091fccc336edc867c6db30a4c580ee6861ddfc3e3adbb4355e5526d2ec4157af39c8fe4b39b3dc6490fb6cea07c1618df9f554faffa35d69bb4c9543b6d6b10c5e26e4a94bb3c1f14c2f9fc53121b77722c6ac884534da0fbb4aad4c978b116ee435702f3eed2aa7d15c3c44c8a5b849b7ae6de78af1629e091625f6d7a2992a6bb95497aee7673eed27f046f87c730e4b167ac228776aa46faa84b8d4da75cf91f0910f070cebc21550e26cf47a2c4dbb4268bc12b8483eeec39294a98df3045c6fababa0bc7b0c8bbc42f8e983526be9a1c6f892556739cb)
(br 172
(pk 9 26 0x718728a7e75ad678dfcb133aa43b8cfb2a96d3db62ac58218b7695cfe55758ff6bda62217bb8aacfc20dcdf16e987dedd7a05766595a28be699beae2b9cbf8fe02c38db1b9be8d45aaeb9baaa472dab5a7ae26cd7a6c179b8d337c0faedb92d1a6b84b02efe071367e6aa14dfac5545ad3f29b211f7af1bf0e2f05d822f922dff843d3a922c4b2a9fc7389b10a1c75d3782ee1f842ee17d51be0760e59b61b89a567c9f1ecb6d48bb2f74c3a938b6145959796ecbeb1686d552161f5c25f5d244d9ebd2d59c13ad96422dbae432aa4e0f87437458bb3febca969eabffef1368abd616cf088af4179f3350ceb5b6fd8e7996a9f87f0ecb3b823376bc0fa7dff617bcbc8da90ee435712cb68b390ef8af8513c8affaa5bf6e562f7bf0776197d6b265815859576b04b6a6dfff79ae974689b4395cee8b1f8ee421126ee4cb92a789)
(pk 8 34 0xbe8f3959c5379c5e7b3af5d7a475b9cc2bbc414e6799f53605885a999e8f47d10d1c55d75e9fb5e75c90fe1c0ecfbd93e5ed51ac4fc7ba84224c2e5fc7354c72871134ea45a8f26d0bd55bb7180a0f91d24423ad1d9e33496be09235793f16fe359d4e5b68d1ec4824ff169fe1c216bf55dcc213fae9b5daf779f1430b8a61d17a4a1ce67fc9a4f0cd36b7caed51bf9e2d8b6bc43751dea433111ddd61d1fad6cf6a96d1dfe1433d693e0beba18442552359d4e5fd24a98387f960aa865bb760fbb5369d6dd85fa6b44205a1daf7f60a48766d7f5a1b2a25aa752a6cbf7853c3)))))))
(br 155
(br 175
(br 177
(pk 7 20 0x1f8e9dd4f4af59d6b0c8c78a55ad78a6252648d15f85ed4c4a7e1f1dfdc9b977e8f1922d77bb535dec2efeba57598a8826fd9635e32a8eeff879245e1f1d6d52e5e985df4dee6bbdd6bd4c62d73bb2f4e2ccdb479cd0d1f44c9f43d1deaeace2991f278b6fc3fa2256a59316bcd72c6a51f7e385)
(pk 9 28 0x1c59e096e22fe69ed291e6612cff7bc5d0cdb61b8a6cf5acd41f6e86cd6865446da503c96126d99a8d91ef8c7719bdea78960fd48f73e515b06b1edc6a4370966647df49bd9c33b212f6c8f6a5ed1166b53e60d179ed6c27dc75dee321aed6352d0f8a971478901e4b7bcefc686549dd46fc25bde911fe9f60adb00f2cf304b35a3e4315efa38d3c710f8ff6d84a7c25df9360d17d52037bbda60af1347d35c6ecb4fa3fdb6b2b3b9d57b8d828db55b23b8454adb198bfcf335a3bc1193f968fa5b7df5d520af34cbb0c1bafa7aa264b27ffe2ac9096bd87093086ea6d82a1486d4dfa5525cf6095af4ef22736112d82eb9848524bd3f352f78dab7e1f95cb2335eeb8bec14030dc33f73d9e6aa05032a2732d19a3c5a39a18954eba153e06eae85c2377974bd4b8167e9084ff67834dde73091acc1a3be8f3cd541bea669976c245177acbd0cc90956ea9ab0fef1d))
(br 160
(pk 7 23 0x1cc12d5b24d997785e5d2c8dc2943cf90f7a4fb2fde199cdf8e53fee097d8e5886edd1d684250304ece68232a565fa6b335230e2b254f0d0a8d40f08667347ca94359c6d8e8cd6986899e7d8d9866cfbd04ad80ef99cd69d7454e93dc8bda9cb0d6737e0749e9d7)
(br 166
(pk 7 16 0x4facbcc4bb67b0bf44f32ebce1712345f6a9122e79e67996123a915b0b4a425b13b930d6f5c77e0cef4b5abef77777359c0f7be5bde0793099cd893ebcbce0749ad8944544279e03a6b5b1f43e2e6b396d445c1dbf8f)
(br 189
(pk 0 0 0x0)
(br 210
(pk 0 0 0x0)
(br 69
(pk 7 22 0xd62ff35a87496a62a7a4f2cd7d0c75d64ee255aa71747fb8cbec3999ba5a251d376faa7a1d1f9e10a1e89ae33b5807df9ada62512e4790f80f4a1bb3c63ff496a8bc5d2d19a8a9e5fa2b8ea53e1b11ea37e14df4e5672c3306b0dfcd0a5519a1c4bef1fb56fd651f)
(pk 9 26 0x3e3414c3a95128bec1ee353d0edb10c5907e3eca9662cf583cebca8979a19e183b0a7bd5dbbae19dac292abb86629179e72f8984c78dd47beefc26171f626a50e3ac75a11ad1606cd6da7ceb711ed5c1f5fb743e266cd6e83edb5fbb84581897526a68609e35adcc26308bbe73bb54e62f90da153c5e1ebf098dd0e12b5b105c441482597cfc46f651affa1c2403317bd22b5964cc265d5fad0111a85db63ac31b98ebad79e940b89c78bef79681e2f618be17516d9ec4ca48fa900de70db8f2c431a8b58dd77d8607935f87e2375a594b81f27b3cd4123a975d0e758efe6d7b32a721d14d4cbc45098d168d66a1aefaf20e8997d45b2e612c7ad6db3db8d44372107c47ebf9c0fcb0d8ff89a972198d6713d80f8f1747d5ac5f27cc42e875cc0b17c664c2fb0c6e54d74295fa18bebe3ba2fd169e0ccf69df17c370f668d6cb54ad6ddf38e61f0d8978c2f8523748b2c36a95ac2f931ad8f102d68685f18f7932c1f451f)))))))
(br 167
(br 118
(br 105
(pk 8 30 0xf2bbd6cdeecf1eafc9aa7882a6d6465ce213a8508f27da6d25eb6a63cdb4f34c81626c5d769e68a6292377bdd8349a9f4f2d22f2a7b41eabb5c5ea9eb1e47f210a15b54db4afdee4dd31c7a6e4ed1d9d4cda4c8be48b69ca89a975891e60abfdb6bf62f85089baeeb099783afe798bc0a39a0a719ecd5d4d371adc4d39d63dca56e7719664769bace379a70bafe69db5267c7f3b34f80a3d17d4141e5badabf8b8c9f057ab8bda74eb2b22b2ab62442fd42f77668b34d5dc626857d39a6c4f3e73b31fce41e5aa7cda25695eb2b646cabacb73cbb42176b8d5ce3d3fd)
(pk 9 27 0x647f79665d63fd3ea90910bb4125d6bb3d4d825625e5fa2bdb4d35fed9141187f32da069204ade4056d9ac2daced48a87678a75e9c5b76e14bf29cba4218a510b3cff2db3e0a6ce7f6ec88c6f9a6250eb65f5227f258fe5d8fb9f247d45a1e4fb12f191e995fce2b85d0ab3914253f171e611143fbef5cdded4d9957769cc21926287095b5cbd3ed7fb8017d457d313edfb4c496ddac8dfafb4f827acd32f04c92dac534dd1e70dace7f1fc6d8576b324471eddbf42570ec7c3ddf71e21494d31d51ba25ee1b3cace048e723a14b7251367d67ebbce6ef6ec8b26a9b549cdea26c8beeed04b3c7ff581659e484dd79f8f3ad0abea49746be967c39248479d55de014075e5995f5835954aff3d35b5fa7590a48679ab6c15f2225245d0169dee015eea96641e454d1ea47148937d6d7eafa459f42f1977f6ed4f0796c5a5d8514fe607e9badfac37e6b875ea295ac5e10898721c5faa098b3cccaf59ed226fbcefd6ab5e95ed31ad994917b7653bcb1065ea79a692bcbc7bdb8df856ede7353fdc8f5726a7b1cef3b2317c7add25e3))
(br 162
(pk 7 23 0xb6608ca3f0a2e090d448edd6bd0e5b096a63a6547e436e9ed1ed7a3e6afbcc3e727fadc67275df9a9fe83f5ff9b5317b5e5b6aa7cdf0f3ceb25743b8c1d5b3049afc8ed4def05d998f6bcf7ea983fa59dcfa9ee622f5ebad37439bed7d391ef39228ea76d9be078b)
(br 173
(pk 9 26 0x19adbb8f23e77b117f8a5d99ae8f9f412a56136f515aa31f705d0781cf68575af47f079ec4c4afcdb6d5bf7d8637a8f133c814911492c8f5b18f9c3f87a6d1acfb014b66d94de22fe3daa259f7da12e7c1eb494f18c53fef1a7dea27b4f86b79f4daa076d8f77f79d889b8d6b17cbc59cfe6b3dcf702978f61760addaaf7bc3669f4e65b62a7a7ca56df16cdf4791e63e2e7bd2ddbce0772123a7ae05b5335cbd24d30297fb626ce4b6620578736d3cb5d15e626c52b62132f1e449e78347b20a1756ed375d385d2af00d7e48b91e4a56d0fd6e4517bdc8fa7f30f5a64253c914ac4d293edeebf39228579031eb2a726220a921eb53a7189785feeeb006720f1452ef080284154f5b7cf5d248a63ef03d97c996cb544a7d37bf494f25e703a06ebe30fb2f1164f696d10b0b6dd67922934f7e9fe8e317e19fc1)
(br 52
(br 228
(br 213
(pk 7 22 0x8ac1114fdc465baf4415ead7b4c8f12f65a66a7af4916ce9f5cf76a73735f08c7da6137ab4c7ebbb5af42bec3f0af4e3f07c921249eba9885affd1ca9e1c10e13cf5c7e92b2248f1fec92e72735e864bda21205934422bac9fe64b2bd59d4441425829df61269cbf442b430c5c1c5b672466de3c47bf30fd60661dd93e9fc99768fc8a7d8850e92f5d5)
(pk 9 33 0x85825cea0aa6cbbcfb6fd882b32b69898416fd4dd4e60d513747be6622dd145d438fb12be9eb031fe3f4ddaf050846d7d9bdde93cb6620a9bb06a77bf595176256d334f3265cccb11f6244a4703882fbcf5819ea5f64b6c2eb88fb2beb8d4dafc0e64782b693442971eeb34eb68fcbbd0a60fbc131ebf921a9fbd53de7bd2894bd0ed2f54dcfedda14472d12ff4c47ed547afef4698c7fde258a55d3bf64b57e6b01c0345a3d221ead1302fd91083b05ef17a77c6b148f4aff2d135f522019ba918c63d29aa087652adfa8f5d5dd8571325a2cb3ef00cc4b424c16f5fc5b7e1e0b9abdd16ddb9093d6c8f82379f5c2edd8f45bd24fa322d80ce635a89eee47bc8b1ef35e957b96ec8fbead635bf94e425df6ed22295f58f8e71e866ce4896def5a0da435756d295885bac7c4c4b7d59ce6ddbf47a192cad5fc591e728edf))
(br 213
(pk 8 37 0x2bace0bdfcc6b6468b40c5dec44ac7dd3d1f4b28a45b7f5cb27f8afcacd4e9b1366bcdc015f69ba5c5779174b225da4d0b70969175fa9f5f65a26dda3fc9b840b309085bb7c9ae33f11fb5f8f463ea570dfb237c2be3cbbc125d76c91eb3c4fc8f8535c5b8fb9e2125a76725ea9bb489b29e9b53ce62142d976934b2d7f7613d4fb53f532c9fa518de82decd3bcdefaf005b2624d5e8850afd084fc4447b159f54c3bb)
(pk 9 26 0x398b704426a7671f048ca14cb988be256bf0d433655c25bfee80e0329d03766b60ffaed49abbc6b073c7e8de9825d047f1f18fadcfefd256bf757e8b175031fe85d71ac215b32efb0aee3c14b8f79359d5d00c4b3f8d6db49edda457ed26ebd706fa6e84b76853f3d412d4f5cf47d04930467b1ce255b3776e2dc25adbfb4aceddc78ffaa316a84b65845ebf8f10cd6735748fd2a22da9f7a125a09bce6239d788d62f4b8face253f679c294a3d5f9285e78b6a679bb7d17ebc095b5f50afd7991ebeace525eebcd7f9dda35d6cbdaafb3cc8f853f0ffaac3bb3b3315fa9ecab23015daf360d611adae47bec5fee47af12cfe753c6b01b7c6a6f8ff1eda45b0b896fe3f92ed593d16bf2bfdee3f6edeb1eb599504bef0b98a9c4af5dfa2f6a8fdbb7bb7c5fe3dedff388673176b39e5ea0735d92f78c6bc89688595c11b3)))
(pk 9 25 0x3e3e1aa56903c7966fa2bcf8b3730be6b1ce8afcb4ddb481f8cf795cc4414b5fbbd6569de256fd11c49ea5f00d4407d20ba8f19c67a5b820960eeaddbb428bc4205882b5e9f7e92e60bf5bbc2bf6982fa5f51adaafb0f40ebf93c9128f196a3d7f7a6098a3e932b2bfd2844d77d6b12d7e3d5eafa1287d7f169221712bf71b900fe735dfd3e122ddfaa3822904b14a3e83f19162581f4fe263f5a15c4b175159cbbe0e122f6960add96afb1e2ef895c78f406bf14e2ebf696ecb5c878c5820f11ec4ba02af46b2a134cfe45f3616094fee60d0f1cde885bb42941b64b2c147a17f4ece48c1a7536853ec42923fdaf0157a991d9d960a689a623f512c934fe4ce9b2302daf5ea4bdd82b6cf9a7aa45965af62f77a914fe9f167cf4c3dc0a8f1ff4f5df62463c0f7e1053de9d64974fe08e6db359222fde9ae7dbad3ed3608fc6ba2ae228b7d740d370ff0db6a6c8f8b3d7f457c13d649aed7b04b3478d62123e4d38f329228ff1358b5e4c7d8a45f7eaf4e5a764bddd891d)))))
(br 171
(br 105
(br 118
(pk 9 29 0xfeed5ac4a78af45ed3a72ef0a3ae913df988296ea78ccb7396e7087cc439b6bb19af69c72bbc39cf42f058bbdbbda21ad0dbc8424d9e60d97ecf2396a8d767149cea242b896b97dea4a26cd779afcbbcb4b720a3d3cf4c3c8922d3d9717aaea732eecc0b1989b69a6d10915bb53eda048f8bcb2ebd29daa231e5ecd069ca3e96a896ce626c4cabf6e337f082d958bc2679e9d57f687d9f151399e56d53cea20a29bfa28863d3f9cc12975fac0f5a495475cb6db9c53f35ebb372b6fda9e26cea9b40b35d145e2176e542ef5753af56562f29d149ad2ed399d82d7fd31364d3ec8a1d548feaeb2b084fbed085e4a7b6b5ff408b6b7f2dd7a3da7655d72422bf4b5fdb7595af176617057a778755229cec7dfe96adbdaf332b4f1362dbe7ae13a994e1293031b7a13f99eaeed9f074fb54bb53e333989b595b2a92d3f7)
(pk 9 28 0x758819cade4cb903a843689e7dada9f105f3015ee2f29e8a3afcd13c245f65ef27d2d16bf9145ef75921c2ed30848cd7feb6ec057bac9a882a06f7ab8affa10b09d93f7a10e4eb7f31fa7c4b3c9d5fcb9ca9a06ed59eb6fdadcea6c471760b1a1eb3f936aec1f0d82f52f70152e7661207f5b976a79cfcdfa2dc4f5b9585b8ca87f9b354f432cafcfeb4a0d37476eb6567893c449a72bc43f73cc4147acf93da41eb3fcda5bf6a7afa4779c4144d2bd9a7b7e9168ab8475ac2ed2cf1ff6d44791251751276d9e9ccff8bb31054fabf69877fafcc7dada45515b310d91f2b334bafd1d3cea4377cd50a27a19d4aee883d6e77e9472a2eda5534d85a2545c4693b2a3f5b54f69bf6f4175fb3d7a3d695482569d9bffbcc253fadee575b57a1303d715d85712f281b48b70afd735ea476f717816bd4f86dfa9b457ed61a707f45eb76848947703612ccfb5d4e75d4c9))
(br 177
(pk 8 27 0x31f6a07ace48c4c717f025abce881fea9b50fd61e9e6038cc92536dc3db685352384b798f6883bd4c3e1ed77c6f840ed287a5c2ed1a7e7ac3f58d71f4304b4ebb0f6a5a43ca192ed5697a8d8b212f73fdd8a9f31fe4d178d77af9a9c4db2a332d9e40bfcd7fd6b69e5174c69d3cf227b630f9fb936c90761ea9d545a3465c8dbf873ade5bfc4d928f5b5cfa6afe3fcf3d088a5e6ddbbc3ce9e547f4d1145debc9b64a345bb4276228d70ea66dd1ad7e64f52de794fbd2a4d42f690f679532dc8e67d1d707445bf07e1c4bb8f3d7614959096a687029ae114480afe36faf7e1ff847e5f9340546a6d6547f221a97efe669f8959015fbe60e83e14d72f03aa3223632e7a12bd511)
(br 87
(pk 9 43 0x26e5b4414fb2dd3753d4e456dd9e2565b06e1ef59f58fb5e753af3279130162d5daf409b3c2e35bd40be6eb576919711097cdb76dbd55db48f2ae3cd3b3d950cbe69fc474c3fe9d1087a66a262d6eb6e450b9977a87ab603938b34d67475181eb9fa3cadd3e5122a7c8bd727f1a79f8053cb06a27b4a7c4154f4fa65dd67f94fd4dda2153a1708478b30d3c6cd7d51bb8b25dda93bf4f2450ba14429f27d65da411d38d1977aa2dabee1a81cf6270307dd6d5519217dae2106f4e8190392f7134680a6616fe70e129fc1f0e83bbd8f9686c37136ee2c48336d80bc0dd7ae6a65d8850a9f6146bb52887246dcb6114a073f47d073eb8d5b65b4a92473d09486174fa348e5db89aeea24a1fb84b2716252d1b27f554541a00aae0785bb54779d48ad316a5388e4abbd44af5ca8cc9285d84b7177d36afd7ae75cda6b95c9f48bd607c9768775303a0f434ba7c4baa6ac39a4863685f7824854fbcc053535ba6aec87f7903921b34f541f2f)
(br 95
(pk 5 18 0x27d014486a66fe9f3b876fc7a5baaf59dbb4f80b7d0d927f52d8ff38debde8d)
(br 108
(pk 2 1 0x4ff989)
(br 204
(pk 8 25 0x699997b9ee863308a887f2ec22cacfbeccd8dd716a067d9d876f2177369ae09706eba6d2ed8fb0c8adb8a595bd54877da36cb59a7b29c7deb88976a92a666d135e06dd89048fef33da9dda4b3caf5bb14bd5ef2f0d7eb40cfb7bcf6573ac6e6b92cbb089e5da6b9fd6e1099d4f63b76ea82ef51b3d5475c1f39b54b4d5829b74a1de147d0dc0f2f55e0af7f7ba6d34f6cd31251f30b898ba3d77)
(br 110
(pk 3 5 0x17a3b8edef684595)
(br 120
(pk 5 16 0x28ab92b5e1b108af4e856d816ed1ea6ec28d30fb9eb03)
(pk 9 38 0xd714552d3ae0b6ff5da494d77d8780a6bd9cbf3bbd4d4225a02b764ae62ba5c42253e075a37bae4bbb34dcb63d1345b08cca269bb89b7ea6e10f5ef5e4764a4d3d4ff7abaff28340b616ed4e8b0dab8fe4ab4792112a9c4a2605f5e642bf5a5ceb81890ecbdf7d4224e4d13b70773b69a44497429459a6ae2208e956d131741e8ef01dd75d174141d6f4f21140f5c0a0f7deab8efb72d9a6e5a11d76ec4dc25390a068a2689757851afdaba7d3cb6e3d288f5b7bd9f0971225b3db76ec229f3df50ada3ac28ae37108f436a902d03b2b15f6cbd1e467a46a37a290b8f3b6261776dd71f6421b0617dabeb8ff49f42094d4291605548f277d32f5143c9dc376dafe24d5e89bec4ad161b3b2f4520767b0c4d6b6dd4f6da2da6456117acf1486d5db602915e7231fe7d0afd612bd690d8452e0da2e7c0de9a2cbbe616e777aa4ed7a6e696a05adce456defdef428c7d5c525b7bc4d0304d1619e7b6b6bec796644d9e81b6d6e72ef3aa5cd7334f86c458cdef4fadbd73f86f0aa4422e85787f2fcec578b6789b2377ed0ffafee3a098d35cbc1204df9d896818f552a742a7c1d8e95fb56d17c9)))))))))
(br 179
(br 87
(br 162
(pk 6 20 0x1179885fad785ca9a1dead26dd17bc3fd4c73982c4d51911fdcc1a713faa5e3d7defd4dc483297)
(br 206
(pk 8 31 0x9f799f6dda147e9f35d70bb4dee851092e72133f6ab760cfa833278df1ebf85fe1e26c4bf5a4db41b77419066da47f3869ebb55eeb5bb357ab4a9d247e93c1edd79ebb0987c62577ab762d198b34bd4b45a7b44d292f3a6e18fe34edd8853ef7bac976aa2c1fd78f2721229698858fb55bb1109c0c7f7b2065a1231b94d9e7bfc74bb074be55ec40e8de4e53c683a2214a7cb4cc265b16199594b74f60f39a1f4e2919897f1116f9ae6bfd369cd3e5a35cdc5a359cf48b340c5c1f03745a4e3a0ed5ec13119971785ed624f5783e33690762d6b5f5b69f14e842f45a344da1c42f7608fdaa5a0ef9a1525ca5)
(br 217
(pk 9 26 0x250c85ce62cd671b54eae8945a1e83e8c8fce70ca70584836eec458a467d4923f17832c7f5c0b818d335fb4b6b6ef08c381cef47835ad7f1031d93c0ead619be334fa3c2edd9c9fc521e5b9dec7f0cf9c3dfa842b68859d1ce4640e7b574d4e6398b3f8f48ef1adb9c321b50ac263f863f10a5479ae5ba9e477ea15ee12dd8847eb46bad07a3de717cdc2f18cfeaffc7ab55ff6146a7d283d45a617b979c7abf8888d7110ce06f396b194fb6c722e08bf866b4c3bb1cbccf44abf8b046b59cf623bd5fde9f2656260675cb5ea2123af5fa13d4cc3ee3ff3188880531506853162d62316b05bb0907a2dc8e8117ab77e73930ad09a25d8322d17c1ea73985da66a73ae07fa833aa5140e487232c424f60748f03038e75ad27bd4321b4f6c31a8b8b5c81ed51110a516b54119edea5e45eec8b1ac6a95eaae8b465fd1e3d5ec6bd13527e7aec79a52a61f)
(pk 8 28 0x7ab90462f5d03064a53e7bbe4a34a28d4965d0f6d7e97788295c6b6989b5363fdaf3cb76854faf5258968ae69e1f719712254b8a0dd516bf84f9ea1d970e99802931fed65e0f9e745af41f0ebde819a4f463e3a5b4a3d88895fc2dc59cda51f45f6d897deb439acc2e2613a232131ee4d3bffe2f83ca5d601457f37fcffdeb1e22979dee8d6d9acd73cfff75a8481852095a7f4aa2193745dee7935776df))))
(br 105
(br 103
(pk 7 21 0x54f534d3ec426b8ca4e4b882bacee61d3f34976bf43ec43e62f0bb4d7ebadda132f32584c69cd0af4050a4bb5f5d6c1a196998ab96c75312d7d66bad2a67b3d46dda6ba5cc327de15362268c96b771653badaf03)
(br 175
(pk 7 19 0x1ba5a95fa8f1b56d613089ad54b06816131e8cadce206d246a90ce0d515b5b6c21b9e65fd660d257b1a4f6623d085c5ba2199b427c9adcf6f3ed16e191ecf60ef1a83e8f752888eee172466283bd840fa7bf393689a76f376ae7)
(pk 9 35 0x9fdb576a2625bd38a7105314dd725c0df0882884fd7a5ce93b4c770cd3ebafde7511895f6da13d7dc719de53a68c69b16dfc4971f94edb40cb4f3572df094fbb16e4205da685dedd3c9248cbd3cfaf4b3a7f4c06e3a5daa4b57ad34ffe8a702fc46371d015e659f4d7e3d5e9d9b63bb5335332ec57e0eef134ed3f4ed35e8c7ccb4971ffb9c4a8f19afce51681a7ce21e1a1fd3b40cc5264e2a61fff85397facfff07c1e5a4d377edc3ba68e77929cfd0996df531e9da7c97ffada4979798ffb48b29de7b63b7ea7d25d25ef2d9fb3e0dcfdb760d5ebb4f36b7580f2dda74e9f40c32bd0e45c3277f343bcd21b2db426bbf5ee0e7a79f4919bb87adde3be0d5e9a40cffd167717646a6d25fabd698a9cf8efbb05cbfcddec1af7b10bb35fce884469606bf1d1a9bcea27da063f0d8f432ddb0ffc425b8fbd33779e6cb9ff3b497bd3e45fea44ffe46bdb582e79d7eaebd7906e779f5facf7ad62cd241e3db38287cc1d02af5037bf6a508b3bb87c768ea7792edefa0e528a76d44d41f0a74837bebce5b6edea9de0f2f)))
(br 60
(pk 9 26 0x3ac2c31947a9e8d6aa2c2dea7033567c819794fa279cb60f15db6170155dee9f698cffe751e8e83a0cdf8ccb6b39ac9fdb83a178d0efacf32f2063df9c782652330f606dde79bce3d69199bf6b002931d2891c5fe6f39ed531471fbd1ea4c3745a3c94477b12096966aa5c87bf56e9a47a028649516ae2ff1ba75251dbead68cac578f7f1863add79cdd8b515fa3c2689723585f844b031e88eb8a77eeb97eae1953dbb7a860dd3d75ace54e8bf30d73685fb49c8bfffdc3b46edcddea96c51ffafcd75769899d50a56c736b3fe57f77583e9b5526fed8e6f4171efcde419e9cf8e5b65e4596745a35ee2f8f6a6ebed146fda4d34a4d1be912b8145e5fc7a2dfc53934f2f32edc460e7aefe27919b6d2bdaf469e7ff26e98d24ae45f6e86cff37c7992bd085d9c8789dac2bd468147aeba3cfe9df4af5eb5e5e5380aa6d1a6dcbc846bc0ab6699e5af3e80539dd8cdbec58977)
(br 175
(pk 6 20 0x5f5d5eacd0270ebb6ebf23d18f6e835d13d2ef5ac710f83a01a503a947ab68b3de3d6da8894cc1d05a2cdf17b0ad191a5110b695ea32f384acb45eae91d9add246f793)
(br 69
(pk 8 25 0x1aa771f87624a7922e4251e1ba9b5b3b7de5f9761ff9b531798f83d033df032d1b91c6bbaecd5239737e9e44987451e49dc4096edfb4a3dd438e0d6f872e632264d7894947979441294eef61ce9b389432b63aafcb39496e5b252d40c330e05aaed4323a873779347fad66f8cdb71d844b67bae1fa37f35fb88c4d95d4f6ed242847b06e947f95cd4c6c4d891c978ae7e40c440e8bfce9c35ea8bfd7316ec42923f6abde3b1ff4143fc2861c0dedc5f1ace63fd4573107ec7fed37bc379f)
(br 204
(pk 6 20 0xf5aa2736a8bca9844df1484acedb0ee956c13163b8d61b92a89cc64191722f76e5da9f)
(br 207
(pk 8 29 0x4bf6752ef12923d07b4e4ac7ef766bce61db4ddaa799d8b4b306689fff3ad625750eeb8bbc3c0fbf1cc735f891488b900fae73351a84fa9ebbb1e8624e3c91bf1c998622f722d4aa281b7619198bfcec1caa4bb17faef49ea252571b8c5a494f51917c8fbf40c6ccf314b6d7ed2130f1d83e048cd11a4bfd033dc79e6f53dbe9a67505d84ebadadfe3f6a8177afe65e1dc69b7ee09f508b93cf23bf88d77ab90c86d252d7527b3ab75445c2a639966a9d7088e6f33d16a53ce89a485cbd43253c0f1f10af3088e676e5c461ebe6917fd2fd9e5c8f5f38bb11ddd45f1ee0d17e31f54282bdc95daa0b9d833e7251e5ecea177b7368f30287476bf8701b8ced8a45fe57646b58be3d5b2ffb5ef)
(pk 9 33 0x2e531ce36472cc368beee733d8ffafa470daee73699eefcd4d08f6473996d524ad3f031fe1ff0e45ed8a3ea736be906da444db4d348065e5117eecdb5a6bba85b49b362b58a5aa61a6e05973a3d0a766192b1fffdd65ac873b69a6d6aa3d861bb6c61eb80a2ef5ce7949e61adc1f47ffcd27e61865ea0fa9cdff7be8cb8efff268c465ea8b07e84f3428c34d99da3da98f3d77717dc32560bcda3f7597607864db256c3a212b3161978ee1d5489594f2563b2652bdfa0592e0cac199226de5376bffedfe036c742938a121c0a188f2eebf66df6346debe64a74d26fa987abf42840bffbc833a9f98c279f323885778fc4aff312b5afac1ae6b225dbc8a662fd254dd25a9884bc790675d274dc9afd1fbacffa6ebbcf58f43dfc4770ceec48f761ffcb9cb737cffb0d0a6aaef8d1f85bc3d117badbbc3f1dd5236c65aa3b5de42e919eb8f43fdd8b5add3c1e3576e2d695225fb176d84daf6e30d1e1b2dd869c872569f4990149aeb4da211174e09b17a3e9dafead2bf1242849f90e120faef6a88b9))))))))
(br 177
(br 118
(pk 9 24 0xc1eb6253974b54db5c4c3a53e99a5ea8f0e89908249b14fa68a69814d317aa8bc24b51f44d89a1f4bb28349ad360acacab578c7dcff84c3936914aac1a874af2d7bddde6088a241f60d136d969aeaaf78b36c3a15e6db7c35320a37c959f6a25e170ea1cbbd7ab2b05d17a7d7fcfb7b934f25bedeb8c41f368c4f23af5e080f62c13d3062c5dfa27b1ac5b2e268b7a76bd9916cde45a95f369228abd09eb9af8b2fe89ec4f988ac153cd3ff96ebd47d2f6d60f10ea7d0bc26f234e451466a2bd1253fe982aabf3cdb6df115831669fbeec4560d43a4a2cf663aa37cebd3015824534cbc9a3db2e624fa5b8bf09a6663af083e6d35faa32ed3a71368f4cda7fa17857a1cd3439d7854e5ea531121091736c908a0dbfba669c28cbd39a64acf36bb7c2fc237c2bc87787534c2244d9222c39e67ba98bd8569bcc8a4d6116e42bf6a90b24bd125de63ff3b)
(br 136
(pk 5 20 0xaef0a27a9eb69e7c130aa9aaf5ff176d7a6e857b8b4bc598c8ed4efd51)
(br 228
(pk 8 22 0x636702afd275ec399700a25d651f560b4c8a1090a37f5e1c4343a29fe6da45834535eaa83b160f8a3ae6f8bc242ed5edb0f05e51852d0f6a82bc24052eca2538c83eeb4af2d45cda0a65e2d0eebbf5847ee232dc4bfa9ae2444c22f43865372d7e825b10c85cd7897166a0ede9d463875c12b3aebb084b4e9c19478832424dc44fd1fbafa685179856a9b2dc7e298251e221ebc736f8858235cbb23c7d43f0ff58cb929aad67a429af0e5acbcc424d77335f0b044d8440b10fffcc2df081e6be992c7a2f609f103de7a237df651212bb6a6d232177af1161daa167ae12b4d7516097790d0e21610975c67fe12d822143bfe6f9d632971cd44323d2890bfe25c93b)
(br 217
(pk 8 21 0x10684acbdaeb22d7b62f14d4709ed823df30bdbbc9a309f8ed245e69b10ec95af411a466d1b7e649c3c74d78b0bcc42bc20d2f4ec4fbe7854e6fb422f59377a888449171e1ea287d14d1958f41f1d8996cd5b719823057b3405258211f891111441a3d610cc25eb97ab72ef613b0ffb251f7608abcedaaf717b04c4bbe48221d21188935c2297189f83e5acb58c874240b0b9ecc423e7ff)
(pk 9 26 0x43126b864866bc5aba3a21c9e298e68f4b84baced647d116f244b7a0887c855a0c92b5ebf08ea91fea2d36d69f10b9d4666aeb857345997091af4e221343512ca1cc45e4b0bcbb07c5a430f1ff07dab25376bdfa25eb0ff4c25ea41a1ebff356bc054dc5dbdc9a5559f5ca21e5ad4daa7a0cbaf0408bac5f0e5feab4c3f92c109211d60dab76c5b6710b5e6d9050c836afe88254f36844f5252dbd2bb2996b098b1d67e1f35c873f9b9a983e8b34c87b687d32e25afc226bb12ecd73db5ffa0fd6cdaf7ea6d07c859b8857a6d8889bff9ae5a7ff6c533df3021e992ea63df312cdc15e75cda252f2cc7bf51fa32fb1089b41fa9d3833ff43b5e25d50ccdf311ade46ba53553b5e79120907a2bccba1582b3bfe210ca5c6085cd50d451959e4c5ff398f4a2420231d25c93bcd)))))
(br 213
(br 105
(br 118
(pk 7 21 0x352fc1f2aad68620a21155ec53d49e8aa451b4631679cf8bf8ef3ad6a3c0b41de07d3db49e6248a8b571edb6d2ea3de9c054fbff149caa570579270f13cd14a71253f6a5155ff92a7bd0ef9fad4ea35db07caeece53ad9969ba284bbcbd213436b10501f67c2eaa894ae452aa7d3f8d3c57f32f4433aadd4f7e914aa4aabfac0f54ad69f75c93b)
(pk 9 35 0x39af1e5394f7af72dcb9c320c96d6257d7ffa7c8f20a59615e96e26ddadd954769f5de51a7824075eb4ad6731e8996c53576d97f444140b3f42eddbcd4e7314c415a466bb06515e9716d1951925101d13d7e4aa28635dd10c97132561191423d4641f3752a3c84126b8f55de49f254f16ecfc6ab69afef1369df7bb4cffc578163f6ed3e213cad0b7d701d2e33eb04bfe3b697b0d7ac3220a939344d8cdb7079552bb5c4659bdc9e35d9e5cac4154f4b9b7253e35a735ff4433f09465c44a433d0f568323d21ea636ce3272d6a66dbad3e5d9b688da43320ab383e2d3d3b33f16d3d25578da257b0325a935dd13cda9ba9a984bde95e4ba4e4d1f9e4a7f32daaec4d70c8f4ea2aa8afcb5b76841f431ffd793a4dee683c96ef74bf6190beb9d6ed312aa5c7fe627f1f78463d3ac4b7fc9a26ddaf43cd7ee7c19dba90db195f83e5525cf2ed1f8855c0b2d595b769fc4c49f10cb55c1e942ed07d2e77596b1212fd98afee62bd75a7c7e7907f98ae49eb939faed595a9e7fd157d6853f89553ea73cb0bade676684ecc231983fde37))
(br 60
(pk 8 27 0x15da691136ecc05229a7e65fc291f162be12f7532fffe22c8acca7d057bb5af3db4bfeee368646ee769a077a2d7de898ee36ad68b1c43e47610c8829dfea6e3d08bef04976975b477459d44b1ebb5e4edf7064aeaa611a1c1bd6f78f4aa8b9f30d912ea944960f3caa435a2df9bbdee754f952aac20f51d2857250b86d3a92c75a245174aa54e11e4f40f1bf594584944843f7d91d7efb58ea25b7cebdb306a7c5d616d82bdff59330d0a183d9ab5b7522db5e2219a838f55c67168caceb1c51d5d96d27847259ac2ec221d159d16ccb6c8cadb643198991784260e03847ba26a7d2a8ed840edba91923f4991866913ac337f834bfff80aabcd0c5a57a7d15de475b6b6cdde664ba488ed34bd3cbcda614339f0cfdddf5c23814120722347d3a92f16d3646551eb541f11)
(br 69
(pk 8 27 0x1528f7bbcf61b8e77e21d1769da4422ea6aa2bf7d0686d12b251e8fcae2ec37f34f90ef55e095729586fef0ba75550f5f454a4ef7e0d3cfb35056dd077844be0ee3c0ec8c0515787fbda4aadb825b108864b57d2bb0503c6e475fbdfae219ecb41f44623bd51457e76ddafb414f33f358256c7fc35b109088781eaa0af769d7ef4f966753337c8f01f670ec3e860781d41422452bbb415ec8e4e54aa877bf5ac7fbd8ea35e91ec6fabd5e2a50cb41f9f0fcf4230c7fe6ef4a112b60af312d5784591a7c056ff5f5443bbf2a95cabdbf0e3de0fa84f7f9a1ca0db21be1f12b5399d4f791c1cf7878946e8f0965a11d21f9e88ef62d8c84b079d688eb2248d4803bf5c7631538661da669e461107bde663b9527743078ea0e190dcb45d37c7b7fa1)
(br 186
(pk 9 29 0x113fe17c36bde9f5e7649b34dc337b5f4767704b77d0a7d2896a4bede20f0bfef3da52dbfa07bca1dbb0bf0a3f2c82dee3b3aea48b7703e7d0cbf8988465f5834f7a5e4417f99988232b8a612b126f9d5efd207f16dba4edda153ef769a18230dd345e2944b097b6d548bf45304636f4a4411a7cee1b8ec3c4a9a8fab4abc91a90780bf78eda4256b44b0882335952259bef79651c868fa4c259788da6f9b6b441497398eed426ad457966bec592302c3e28bbc45fe25b420f02c441182448c9be9eb9379275a5c3ac581d6744f3bb55f40fdfb164482d0ef72a5e68b3f0fc4bae2245ad43059db75c7e79d26d8964326098fabbc1db547d14cf6a70eddc25df43b332f1f78535a8bbf1ae7bd2a93b95377c865b4412bbb5300c8e2ed0d225b6d9eda6331ac91bf1ef4895166ab40f2660a2ec7762bfa909c7d1ec91a91eddd77cb6888aed516975127c5886df2d066f7a4ea225d)
(pk 8 26 0x5df098928b53a937c6ba5046431d9e6df131054fbb82bc55871d426eed7e68b6a5f7323ed3dffe510ce1c84cd0cbb5eeffadafd23a5cb690ac49baa7596d167d981d0779cc5a4b7a916eb4dcaa732da665b431abcebf9bde192aa1cc4e6ed10882a1411ea6490cfb9a987c11d236f5d2e0b778a9e9294fc25a3e83ed21aa5074fbde25abc7e55fff0dc3c5b3a2278a9fcd3e9422ecd5828d496f7914995bdc25ff19930444cc75425bac22a2eb64eb16aaf2396c0cf6693a4aaf2dedbde266b9892ec9ef1761cecf54f7d4bdd7e7a3de6bd91f8a683bc2587f9b051d9dc11b232880cf7c884ea443c8b2369335f9e637358767ae9f7990c113f7ba8b547b64eba96469100c6aeebf7b)))))
(br 105
(pk 9 26 0xae095fbb9ae9fd23f3127fac97353741b6886412db07388f71e4c7b59d2336d456833844baa57e1e7992c191ec67a4b6d65ae2ceb0f79f31f73915a693927d7154264966ee53ea65e26dd48ca9e0b838fceb5ac294a2eb25d7eb59eca3a469fd777522d9a598981f5785c375e2127b03cbe49c47b3914537bd579ef4baf432262596b07a9352a4940b53b086777275df44f5e9cd57afa5748b0512d9add85c369c51e6a0fa248dfa18ead4c554a21816f2c2dd2d6433f25d25a4be8387cd4d4e2126d2dd254f848a551576c6d977b329d8776251f87e63856d7e87fd6495525e7c7bd5cb35481fc149ad84d79893bbe9a7f4260d0d7ef06e854f02c8f755b83c54e45572bb790a7c1a95e2f10ff742452aea6686fac217c900fc1a75c9d7d57595a7d8524061b8bb768fd5bbdce0fad62dd6c974976a7d84b58c973ffc17fb4c2fdac4c977bc37078e8584d09050ca7ea50ef3b1d6775face5fbd89bdedfb0f2d91c6d89b523e0761dd07c25d491e92f77ab4de66a48cd7571fb533ad8b74dd917082eb7a269191aeeba26eb5c65246d3de1b4aa7b4bf9cff95c4c5f399ecd584b45a1e6e9d6577b11c99a9cc1e5a862bad8af457d3d)
(br 186
(br 165
(pk 6 15 0x7596e45a2312594492f6df15ffe7715401ed82edf4a51bf01dbbf78bbe94d71112e68238b0451c4af34dcea073dc82bdf52088ed2e459a93)
(pk 9 25 0xbc25bb437bc9b7068ed7aabdb73bd4a1c368ee21f4cc0355e9bafc14d0cdd9ddba5b9df9119b391373937f7bdc4c3bbdababf48a5fb7bcead51fa6e41497a949e512cd15ef7a1564eba4d62cc75bdd0c3ba86a5b617277c48bc4d7ef36e4f1307a506b43ed4afcb3bba27b35644d50bdd7d377b32b696db7c16d9a94df330467c557ace8fa44629a889ad3159eaf07a52d690ba4f5135afdee871feb251596fafa75ba9ff9f4886d6d92c47218a625a8afd5c6ea19be5a258bfdb608c5351079ecea228b047ccd6bacdb37ce2b3b76368230b8373591c533aa4f3db74733081ce62639c9cdf8b26e35aef92d7a5a45f5986f11ef4c250c2f699ec248622092b91cdf198a693cb6fc4da5df1b76c8e298962cdd8dc1b8b82302c6b0dfd2f6094336ece3d888dfbf24fc2ee7eb5cb34921b09cc91a279ff754face5b440f8bbfebd96eb6b7685614bf61fa4bf5d6298dcedd8ef77d0cb3931dc88c828995a463e24337def614efa501c864b18bdcc2950a21dfb77371ec4b4bd481e62553daf15d7f80ef6e825a545bb8ee21d48922310c4d6845279537e6ee8acf9ba1))
(br 204
(pk 9 24 0x1aca27a37d28dfd53d8d5d43587c0466b4883ea4a2d73b8927883eff93c56864918d77f8d4eb9aa951085ef421acc5a61429b8bb3dada7948c9ceb3aea52e5ac35a9fef1983cf7f9cd76fa7d0d6a784486aad507c6fb561cfd0c8935dd71635d6e7c263590ef3ff9be9f621766dffd2e22fbd90cc5e797fd166fa1cfffbe104319a27b23a2c9712bde550795ca24cd44b16f386697dd096df035c57ace754dde722bf3599d717bae7bcf537dd129d632972cef7523746bd706688bcdf111a74443699983db66a07b6dd44b918f4d3f38df9f4f6ee5392898ef27106bf42247246556e92e1f12b7755f642261747d2535c2ed0ccc197314db60f0829875dbe6da89beeb23e6895ecd4ff867aeb41937d53aa23e998f6fa2187c6f89a4f575673a83e7b35f38df11098cc86cd0cc462c61ffb356c12d70ed0cf6b6a1516f3bfefd2cc1ef707cd422973ce37d290ce6a936eb666a388e4c7a1318a1d108f52f6135aee5d)
(pk 7 19 0xb6cd238d609f7859a19aed864eba2cc8840fd9c35ba8eba26bea253d28f9c116dbd8f64ba437d0c7a7b11c3715db7d6def16ccc0ef53749a5032dfd22d90dba08c369d448cd6b385c7ad24b3d4cd49758bb19a1b486b3d3a9ec1df3fa225668963dfaf9efa07c95681f8382eabd287a4daaf507d78df4d75a1233358b)))))))))))
(br 155
(br 175
(br 103
(br 121
(pk 7 20 0x38c4a15afd3bd66adb9ccb37b54a18d42b17bfea9920fb497ea969258f18f7a42352553c1f28e3bfecd712a41f69252630a1d3e02eb38afc426617e38995de6b4332f4ae92db81eb4b35486d00d13e8a6e269d0af2863d1e354b4259b3c953a2515aba6a65c7d930b392c2cb1e25717712b291f3ac4d21dd6a44563217d2851e0fcb)
(pk 9 36 0x31005c8895c577d8072c2568f26efbd700908222f10bdda6452b816d7b2d86c84d64af24d24a3226e04428f6b83ea9710f68f2cd0da42e92570cf4c5609597639e30ada6eb014c5dc247ba4ba6e2f59014b30bb6d9a6bf483eb3b3ce25b4e8c2d5ca3bc335a1fe36a3c71998ac478a6599cb3d6b7bb768bd97e1fef7960b884ae5a337e810d5c922737e7b2635ee4573fc062d8f67f9a444b4d30f30bb8f7a10ba75897ea260b96019dc7b920faa42ec566dad03f3b777e50a7cacb62059b64ae442158e4742fbd01dcbecd82b34b60ffd36208c10d133438572217633691f67f8c87f98814db07ad2bad7af5578866dad5ea8b93db2ec996db198b87bbd3919f1e2964bf3df1856262d728f02c0494fe9ed4741eca47ce2b392edd1cbd8bfd57aba7347d2cc1f17c2b47aa5a436b3d3a14d289884727e1f80c724ab43269aa44d3fcb0f6e588cb7ecf0071e2fe62d65f5f51e17d2b5cb687d39af4eb7b9f))
(br 99
(pk 8 25 0x6299fe9a73e730c896019c8f6f30e5edbbd3ec4f78645616e9b2c3225d90b365339d429a7af0f7a62d47813c908f781d4cee658050c62ffea4339f0c9a83f24928a75898675c0296b2d0a2ed3e05d437b616231abcff88959afef1afdc02ae6d9ec8f72be8cac4475475ada79629f27e750ad79a996fb84beeabddd4462e98cc640f4e857ef1eff76579856ae07c86d219798575271182b1e64a195ce5e6a70216686730adec4dd3ef6239a695ac3661596b35e7fde3de53f5c866729dd5e3)
(pk 9 29 0x2d262fad6fd5a770c9f6a2660fc373b865471f4daf065a7243fc53db2c35e3fc963593a6267b2a8d60c9753b6419726beaf1ee1d4e2df30143947898be2ff0bb7467aa7992cb26b34efa69ada1de62cea9d221fdad521f83f9d25b2e7d887e38b13b865446b14aded963fc050fdc80c1f6667b9fe321812e495464a25a87333d91e720321daf3382596db49dd4d0ef174b22e6bccc7ec45b61ed63cc0331398507f28e5653ee3693da3c729a257950f63a0ee985f2c9f3ec9af371bb98e9f2a9e63aae1ac3aabdb6214f855b27bf77965f6256d72ce512cee877ad6ca8dca723d4f7dd4fb871ab9553a23dfa5a864a66548677f8aa031ed1e424daff888664c267ecb9f3f7cc554d014e43f62047195fdcaa7979bfe3f4fa7581315edf9c62e7479996d7daba65bd9e5d66aa69d7241e49bd69983432cb4785d90abb0ddeeca040667cb409dc56388e7c049a0f3ed7a552bb5da643ff90ef7c521fcc8763ef)))
(br 160
(pk 7 17 0x17ccc135b1ad8faa749656b2c6b89669dd2812e6e49f591b8e47317f705224cf17b395273f7af515b69f75b3cc4f235ace257bb4cb3575c86ec527f540472b7246e8268aa5cc52f32b8d65a0217bf)
(br 169
(pk 8 27 0x19adb8cd52cf2d2647b4a5ea1899e69a1f1e372621af7d61e39a98eb5ff32dad50aa5b661b90da066beebde9cb6d5286cb1303a37089c90c726a548eb2ebbac41af644f288e8b878b42e42241ed7d618e7942ffa9e8ef14d5d4ef89aa43c1f175ee4a35b2c2f241b9fb551e3b968fc8d72433dbad961fabaf4c5ff17da2dbe390d1de4bc6cf3287c73887baa928ad149b73b968ebfecb1300d1e678f2a72572eb10aa5ba3332f283e8f46c923eba07ca9a3d24e486f638dab74f68f172fa7bb90452913c5db67bc79f8973)
(br 172
(pk 9 26 0x692cb42a6e42d4c224faee7bf5e1fd3c6aae10b88425e79a7c8693956c9ef131582ec24f938d3531f9c8f6159caa53c53ea342e3f92a7e98598190845e64327e6e972064b9dc2b5ed39ef7b806336bd7a7b3df96d308ea90ad784e6412094b85625bded7a1585a99dd3c4134f2a9c8bfacbd6224fbda11aca561760a01896cd71bad1a55179273b999ab542662c51982fb13f0cc4ad6091b867a6092f066245e5ad5e309acb2ca67c5ae43c9d103453b8912c86cb41b557a1133f4d0a57357de0263ff03d3719899897a5e8ee00a66e3bdf79ef65cdd7100c525f32c5c7100b7b4f1ef0f620bec63c624c2d25fde2b0cdc896a85b8ceff82bd3e7d94160da9892a824bde76420c3d9e26b589928717acc91e3766ea78cf3306a7177a5d847b2f52fd61980cbd00bc7e60a100cf7f58ac5ae4cf47a9e41b192244bcfa15cc236ca74261e018ba3348a7d52bd62159ca0cfc1fb969a0c7312573b90c04fb1ccbc3fcbf7d7)
(pk 7 24 0xf7eccaea2b5bcd0e2596d651a2bfb80a4fb15a6b8ba0d967b0cf8ccba914817b3a6148b79e7747b1ce32d331dea4479f9478f2c014a4984c2e112bbd8efee24121ecbd3b99aba24be93a15af7e80625989559eff84de49fd50c72fb97877125aff83c5a2b1acc7c5549886636351347af72c47e5bd8135a6394f3abef)))))
(br 159
(br 103
(br 160
(pk 8 23 0x114fef30e45c3584f4267ff09bfe5e1985de63fd06f7b4ebb075be2bb175730550e788630c8f6582599cd373c886b4e43defbb2975c7f53cb2f38a16ee9095db5ffa199377f023df64d7e2ea648b3c2693a0d4ed76d91ce52b0d03939a2527c7448ccce42f521ef4bba395a10e97718e91798a6fedb00ad9cc77eb6181c5b84c33f9e46725ef608d61b4536d8cd3e4c815429d5f4e67749eaee7886173bd493f965051337d96a90babacf72679c9deced3bb)
(br 146
(pk 0 0 0x0)
(br 166
(pk 9 32 0x6bc2d79a780e1316673c2b473c65ea9e9fcfca608cdaf058f2cbfa3911595fa2eff9fd9a335eea6128a1a71bb65bf5afcaae0dd531bb15ded1e1799867a6f289e2bad9e7af395b78af0643c68b63cbda27cf95d982ae8f2d79e516cc7f71bcb3d1ec2d32dd969c39f1b768f3d80a6f0ba9d321fe9d3e95dc7b62a5c679c60e01de8f78203e551e333900af78e85f9113f95263963bf81e71e545c79a4584050ce6ed7b1d075da9d3e0beee7f91433a7e9807cb0dc07c13938db6b4fe71e78ee664b8a1304fe07679661700c1bd957d7093c1cbec3718d61d479828ef3349a6e870143a4500a4541816df5a03ad9c8ccfcb5f1bcc7ec36afa8f60a776bd3beae95c2efee2307c3a5b4ef68522db00c0fe08e46e4c9c69de91658060af0dde61f87c7fa7d0e97cd7938cbc64b8bb1fe2e932cbd30079e6f11)
(br 216
(pk 4 10 0x759cd5d2d8a68b66b2d867b1ed96c343)
(br 172
(pk 9 31 0x2e5705f8d9e6db2c2e2d21af139f18b42eeb50521fbc8a5b1655c65cedf3679cc5ec5e319fafef2296c20a4b9b6ee9bad6452dbc69b05c979f2bce91f07d86431fb5e25b71aa17994db2e875491d415b7065f15d1e6780d069f22c89ef15c222edd2d67914a60895ceec46229a12fa44ee9f34ceef780aabc3b78b2c536f855e373b97cb54f00c5315fb44bed9a1c5a070bb9914ed119386f81e77a6f746e9154f7323e835aa9238b5263c5308a466f24e178b305ef15c0fcb1bae31bbbafa4fb3e65ad81edf2fa2c5301f2a3041ed66ff6f2625d1e4523c45c8a707b0f1808cda7925367e27ddd6527763ec03bb2af3f43043579ba4c5f1d29bf79953bb93085f437b3b42f079ec9d913931f8d0d9e9f169329eb7d63cdefeb1fa5c638dcdf17c5c8f799ae97185cde71676e993b4f178be2237f9fb8daed796d8a92173d8b5d7bb48dfccb29b23e9c0443cb2da7cc33b8b97c531ef7793892cd478bfdef23e3f2fa1cde024548cc11f6ee2214e2ce7)
(pk 9 28 0x1c6179ca2cc71fbf467952ddaf6791c8f77719be263ae7c6083917277655ede49470ba2255e7e0feaf49c8fe607f1f9a49f76b5b1d2359ccd7227e49be8b39916222e9ca447460ab86e2fa4f079c8453be5be31d9cf999bb19bb9d6047848abd07a1fde86fe6693eed79a6ef7af149d1f0380e8a6f9956bb39cc1b4b390ccfb7f50def6ff37c0b17c0e8f59f763f611c78e9182faba6eb26f80a3fc1b8cf8de607fbc99ae19e3e7863818b10fcc03ef24eb76a6c56b80fc61b4de133fabc5985f430be9186d379277348a3defd31ef2f9cd578864dc6eefe45899be3fb4d1e0717c055491db6866f3585e26c1552473bb5c5d1fa2d0e4cb6d9ec51fccdcad3de8fcb11e684077e8791e7322e34317ce6777f5ad962e35e0781fae3f0149ed7a18a6c710cde8e1533e9bb5ed337a1eff33cde9180f431721d53ef37727045c66f89b3cb3014cc3e31e7da9eddbb829a1b97f10f2dec5a33c3308dd90daf261fce9dc5a43e3698435ac2661988bf9d40f19b90456db61981f16cd1ad8f9bce5be3adfcee9d399d4b6cf49f7982f6a96181c3e83))))))
(br 91
(br 157
(pk 8 27 0x60b3a48d0c7ec7fa940db6f7832a7eb85fc3418fe666f9879e5e217c19579137d3a7f4dd1ab63db0c9b2c2d92cfef79ba7fc113e30b6951f3ad9660a1878473fc516cfecb4ebf44cf60bbc113388dfd1c47e33dcf0e0f4dd1ade0c90d272ab0d94c462eb98f2252165b3cee7b078e7c7aa0965f0ddaa6f00c0f60a7552cb2bb54de4b82a1d15e3049a3e0be8f8744b6dd9e322189bf8fe2a9994ccf48cd76f86f49f3dcccf475a05f5a1e6b8c83f018cdcc29b3f8cf7a465e79958637f5b558a059cd6865244310d668532e7f33ccc4d86d786d62a39ab1a6bf5c0e7a96ab751c47ed7b1ff67)
(br 175
(pk 9 34 0x132cad8cc2e0f48c48dec7bbea278069d2d874e2871fb29b911ef421feb9ae5ee305c6701537ba491f966fd136ba3bc5e25df6bd15f4d1c02177bcdec2870fc1e9717988d7a948f73431a14307087175487ede9bf58bdaf9503be4dea45d22a9cfb05dda2648c0af513d84e23ff924ce86399782c022be998325aea783e2f659385d2dddaa7a6eaa1a71e4743a9cfb437ea4ec22f53e15aa22899a657bc4dfecba9e6f6130aa80755da03e96fff19c03e8beb3ca6ab2b984baa26eb26d33718bdfa63866c24c08050cb5e087f1e6ab7a46b42baf45b8e59aa4aa07dc125c3792fd6ffa2783e5996e332ab767da19d45d6bd376a9150aa76100f248a5ed7b385a4307d3d80f105a4e2f10ada6ef55844e3c479758292940990a74b9c368cf05277e90cddbda9e6233771e71a39676ec2e2f0ee98df27adaeee174333f215aa07dc701f5ecb68cd14de0fe934bacaa470e8fc5a0b71af51e48daf3094d96c0fd6554a25176a9ef1463a5488b607dda74914eb3491d480677d27aba63d9daeb26844cb68e733566e6abac42b3b6e876ff0ea6d62b4c7ed84ee9bb42d737ad183bbcf31c0bfb35a4ccc0eea85cb36be919)
(pk 9 28 0x1df4ab4e2dd6dd030e86e339dcde1f9970ebf51ed79d755967b23ea4739a41d3a6a8fd9aa95b10eb6322d3311e94d2fd00cf79e1b94dd4a74aa07198bc33ae37f81fd21935776eb65873ed4e9e22b878ab4d86e938bc5ae3330aa071dc651f569ec535e25b092aa5f2b92ed51fad63ba46c26eb76321f83a51c47ff3306e0fa385fcb03d64e6c32d9ec7c5dd1e29865c7a704d53099eb9312b6f160ee3696d7dd2d79d4f6cb5380fbdf190c538651e9bacb5e05a7d46874df27d603c938e44dde1328cd25b73a9edc79e4b9c7ae8b23aa4938b6708e1b931f85f0dc7ecaa8549e196dd864300d0e94608c83c03d0a344bae2591651df4b8c4b16d319aa45ccd0b70a56b464532dbad9e7b23e09371aa47fdae47266613871c655265b2386e8681b2d160460eed1669e300f591d522d80a1cebc15e84dccc14ba540c5b6a94d95409cda567658c967690650ea97989b239d56d2529b9382ee47a1cb4f30a1664c71e9cb6553aa96bcea850175e5099d6194bafef)))
(pk 9 32 0x1ef26cb00d3723a0c7e41a755c8ac71daae25bf8ccd71f806a72b8e9ef553df3bc25c68f21fb6fb54e836bb7cca893a3f3a8d6bdffc515d8292044a073f80a74e35767ad8b30e96dc80402b6ed49cff304ed67bfb78df02edff7bfe6f25cb70cb5c8335cba7f2dcbbbd663bf1bccc16f7bcf46fc534bde19d78ffb38024c19f37bf7850817a626ca9cc7f9bbc27bfaddad4c79a70fdc2b29271419b2314334d96ace724b08925dcd3938df2dd53de5aed6550a113bace72d549ccdfc1b866fe4a26caa739b2a7742aca4eb984d37f55e0f76a459e39d96c7393de4c6bc94a10ddceb39a56508a06f6a71d7e649fdfbbc11e7a6013fd15b62d9fc65c0ff7b98ee3faafc12466f61b3db68ded0f78142bf9fe199edaffd01e7b7f19bf41f61a77a377659ced37d362facadbfcb6d74ef46a4e4c0fb954f18331c7dac38e93dfdb6722d6f9530c8ff12e28f6f79330444c1cb3de1fd25e8b)))
(br 167
(br 157
(pk 0 0 0x0)
(br 99
(br 136
(pk 8 19 0x4ffb8defebd097bdfa09c27dbacabc086f7ec961a745f03b8cb4d5a44cc688e6f7542543253ae4339fcc385497e877dd6c28f6f8c7ea13979093967b1d0f1e1f64f4b1f4eb8cb47da292864725d35faa2f8e7eeee1cdfdea3d449eafe7f8ffff3d7b4292637f233d5eec8d9579cbb4ef00a031fc964dca0aae9e287f78edf7b4e7c797bb12da3ff69a5d44573116bbd50be7f7bd3ffa097b9ccee5)
(br 160
(pk 0 0 0x0)
(br 177
(pk 6 17 0x37dee12c7d64a6e7acf114b6d8249fdcaf371aa5037b1e6ff2bcf76dc1fe6facc1e437f32efd457a1503d32d)
(br 80
(pk 7 21 0x3de1e18a52cdbed5babebdcd0cfb572bcdb66f03d28df07b74d0a5b2fe315fc9ff7fe8fef7c89aa3fe52f85fc7c36f61e4b31fdccb6be9a5c7670dbd8097fb22844a992f169db2ca1930f3c7b757d23f42fe5b6ba7c73c9)
(pk 9 31 0x22d364791c869e22f9ef6f91eaff7fd5791eb35f5fcc147e7855ed57d47bfde9eeabcb3071ef7f1840eff2857d3051cdf4e99c02c122ad66f5ed491eca9913c6af0cf4db5e94fd4789d958f2f396d7a9cdfacb4dacf8f93e45539e46847eee9eedfa85ff144b844aabecac19e4eff3de261e00a24df40d4e3fd3fae077ccfa47bd25af37d42f3317bab98ac1d57abfb5ed576bdd95438451f45d8be2ff79afad0a7db60874839ef471a9379cd2527be7789794a6deac19d11d3a376460e5548b634d7603f2bb4ee25ee02c55f7de60b798966fe6de3e60abb4a1286a582bfc78bc41edd67a7c5bbebfaaf148ee952267e3edf1fcd7f7ffc37f3c2dfbd826f7f7eb5d7a07d245efca875fe0957fb552565b6be8b33f11ceaec1c862dbba063defe6f816435767762ace8e79f1f18a53385f1bd31cc1ddbc67e9f797c3625878986092fbf3cd79304eff61b491fd469c179db76e90c8e07699cea423e5b07e0cef181ad9fea239496c8f8068f3e2f3acea91660e6dc609ddaf2f93f94b68fa01b3260e786cd57e85e737c5b687d45b6640337f49e78f1dc6f926b099951e27a1f70becf1348b4acdfcaed25284f8806d347bcea903a65c6f6c7d0a733ddad1)))))
(br 171
(pk 8 23 0x39913ec923227ad8781eee71bbd6de9d03cdd48c741713bc45ad096c535797881d1f01ce715e953c544f7d9c36a93df94db51177d474ae4f30545672d47c1d5b5928a237bcb2d4f62bb31f4a10be544f3051dc1594dc2276a6982ee70d836de290f2ce0f2d9cea7484a692923b053d8c1d29d6ed677334fbcbea26f0d90d537a182dba2bce62e60934a3581b6d3a63e0e5abd0db2acf164584314a38ea4f06c3b9e55f3a2464759fded2268782e73a9f530cf673039ab9)
(br 136
(pk 8 23 0x1285ea1493458c155c5d4596c4dff29287289b5e43399ed0692ae95ec9532509ac3201b7c5ba533cdbd109a51ce07342ff1e310a67ea4f59d0ff136dbcd3e7f418bbc05bc035e8be8b4d0df3e0a52b9a7459269a8b1ac0322ef4c319067d71f27cd2de3fc8a75ff2282fb7a680f16679cd29068b170be378ce848f2462ea45a69dec357506d2291ff3c2e1e47bd5fac47f4ef1e53a5b594fa4b79228a4c746a39bfad60737c323ffbb4b9)
(br 108
(pk 9 24 0x177051eff8d67f7a96cd3a0dac8855d037b9158b8207b7c573fc4aa920fd67dec267f4d157e840a3fb43a66d85f0caefc7b1ed2a3d6708b6ef5293429d25045fc277f228b132e4591d01cdbfa94a751639b91fc5f6dc0f4af721cba4cdf80707df9302fc8df922523f87ac965be079fdca74072ec574c91ec1275d6ef3d494ca57458a7bd888c847b295743691d17ea4a255fa1e06195983a40cae7c5fcf00b4d17c4dc20296c429bb48098a8387137ad3e4a418bf64b28b6f9829f7f2fd0794bf27cc2f5c55fe080a4d7389a2ee0932db55edfea96dc9a8f23fdced2cce846b37c8a31b38cb4dc5a740bedcc40337d3a25359efd4d08cf177bdfbf99edb7fdb717c8a9b855f8705eacf2f46c3c8f026f8f522a6fa67abfe50a4df5981f1de37ffac7d438b354c2f88bdc7417f4d173e5f9fcc56737d95699fe2f7781d1de457bb9f3)
(br 199
(pk 9 33 0xaefe47478bb6969b073ec81db6834ef6846a6a0d4d3052ff108bea903c4708d93fb3cdf6da2f1c1d191a41e2fa2f0526684dff336efcc1132b174b29b9e47ce62f84c1caed76596f9a8f7a4269f2134e84f539b42d34a69077784647dfaa4a40894b2e39934fe8b22d06f32eafc3ac7d0e11549be3f66b01f8e34313c4d579bed203e27899fb15fe32691b23ea104764684dfb2fea95b00c32e47c59aafd0ef3cf7208b1d038bfd3ec1506b4232eb62f9cd900d323d48e918e5f89ccf5d239c364b9a8a4df256de4414a3f3c5f6845feea2c672da7c8fceef7bc08dbe37da9a10f7f00a4c0f0d78f9b71374235c7836667227a647f131d3df3e3fc57964be94bf65a9348d9a586cf191a9fc32e66e0a67d221929589932b3aebabc4c1bf27e3cd0b2e418788fbd41e91594c9fc2517cfecaaff37c0f65d6c5b27e3c060a63d16cf2dab9066795323e78e097e1e624f18b0ce9f5ce4fa0d8aa707974eb2ce6e9a2c94ebccf0d3572e99f4e6ef37cf2437f62b6e29418bbd65344d4512a64b6d08ff3e2f9678733c64029334c02d393254c29cf4ef4599e0309a52ce450fc11d11ecaf79a9158e0eabbfaced09eb8f96cdf0caa4d623967cf0c81cd5cc9)
(br 192
(pk 9 30 0x1b72e8cf243667d994be076907ac9cad37e2f9974f96c35b7c1b3ff9bc9a2f644b3014df197d6af7b9f6f36d9bc75fc3385fbf6903e3e1349df26febf2ffdc36669c7ea4f52fe6e9908a2b9357ecf61eba9f371fc849badbd53e48d29064c9529a26a7cce67e525c10bf6ef694786b5f8dce831495de0cef8aeb37b922119be3424ba7d5c7f80a0ff554b3c22db8cff7afdab495fe8f312fc75e69f54f182dffa966a90d6df2db6dfc2252b30cf977284dcba6a5bcf7bffe5fa649f4d1352e985b2fafcdf5e2dba74046c5b0ae5b942072382317f95fe43e8151f44c996da0f2a3d8f8fe2608dff078eb429de290ce9a65110bacab15b6f741a7c9a2db7941af778ff8e5423a0f25c10a871f426526c7c990797c4717c6ca6cdf17d4676c892672a19b893ea0759f3da6a9721ab1d44e4b635cf7f06d7fea6520d1e595f637d322faa53e3fa388fbf4faa52332a1f8bf9cceadb1fe795f8a5bff2a1db760a0d3e5b3268fee42578467328a13297dd724599ce5369461654fbf8e7549ce977)
(pk 8 21 0xeb01023029b39edf398446054f137939f49f2fa74c1d084c7faea75bbc3fe0c885f4a655745f48a64914fae43fb77a2d3edf827445f0ef3efe3f1070f1467d6723a3deabd459ca44dfd2b1fc9f57e59a69473d8ec34ef93eb1fd47f7a8793e94df01801b6e6ebfb0f3c5f079bc8a8714964c2e53487db41a7f5faf5f83d995988c7ed78aaf61a8a066523faa6e658f0ba9f01a74d78ca1dfa41a68fe0557))))))))
(br 154
(pk 8 27 0x12a34724d64aebd473ed0cc72da37758f88785fa93c611d66a35faa76ba4f6e9c5a86a39c6e73b911ace1b2db1f430f678950e0990c8e95dcd5848f964a6dd7e99813abbfad1d4ed71fb76fd63eb3a4f2755c1edd4354c6e9299a75578bfc2e54d67638a6fd3510d1dec079364361730bd389f68739eb6bc4f19e187d9b9c5343b6e332cea639b93aef4f233ebc234cfd61df3db3c570f63e47d279cc431b058e42614d28ee9074b245b04e45c0b4b8f6ee7305de5af12f7efd6130f98673f0db762221a7506358cc52d37b96d86f786c29e95ed496b1376b09f89cc7b47ca35251986ed31fe446c344f49e13ed1a89b0d8e1135e677e0cd29c53aca1e5e9a90d86c11fe4b9c4e709d9c43a912b0c4bb549fee0ddec3d932fccd13c2fbb03)
(br 169
(br 105
(br 236
(pk 8 30 0x28a1d76210a66731e77d94a995d85f759a8ef67886e45f1ce0f95db759acaeb2d0703addc7d7ec8e03a77f0ceb2b90c98cb5d81e6dee969fc4ce75c414cb25a9bad9a0fb5309affe2078370e91cb5a9a1bb9ba8197a81eb88448d68445aee948ef2d6e83e81a9b0b8e76903b3d065778e69f592b144240f5331f3f20cef246ee1ca0a689e2f862b9ddd64c0791f610886ef351d762884cbd6fb5de250a89cbfad6078bafa39c0f6d9ca4f8ef23e123a2371bad73c72940f0fbd8eb6dc42dd7ed1651ce0f81ce495d4db86e2f93eea626f33d8e71b20d4e1b136c2c5438847e5aca21c0d27dcc7ca99d436911ce299e64d27b3c0e1d8b)
(pk 9 27 0xa20bb3c5f1ce1b2575b6c6e258b1970f9448423eb429bde8b0db730d472a4767896f4a6e2ca2e465c1639098e88fba9d5177f31df531fb471c4a7247e0647d135386e4e9d55c437717cb5fcd7798fb8b391fb4cd4fe2201da2868b67b4f983b8e5133045470c5117cfefb771cc0c8f7d2442e57477b6d9e39d7d397319735510b88fa86dbc0c8f9cdd64308e3895d5a44ae6278cbb42ee714e5ae8c18ea1e272ee22e505cea4a3577b7382ec71b5f493af108b2ce8e58ec33aa886d3a088be78d76c836532ab99606fdd4c72258198a21c73b90d4e3710c5afcc0eea5148c57f785d842574e33696532ae58efd0cd068a53c93288eb85769390f10dcc5938d40945d493cef96e4a1774ebf9b744f696bbf52fd83e29ad69d3bb6c864ab43c6a9df14b4b0db6cf14c7e29df3e2c303c7482327419c9a7443ccb3a0887ca721a502ecf390f13668fc5fcb73f5b48e6424710d6b0f8d52bb84cbbfb8d5531474c942e8f8b5a57b8d877a2250cc0e93d111c5f74c7f494e3601e8909ee1f628ef9e377b))
(br 96
(pk 8 27 0x45794cb6ef34eb6c52cf2bb75618eae64fab46b0db958e7133901f7a015ad47f1731cca932d692383e359d5cad3725d5c03d33954fa2e8d7debf94f3919cda229af2e89eff114a66dce62834cde48e51398dce6543db76d9c85d3a261b23df40799a88dce942766fe3725fb20d148679eee02ee6ef1639199164cae45818d7d31afc71baffa63db4d14d7aef0135c2560f8f8532957468d7d36aecbb31cc723abb779af4f33e7d15c8aea1ae1e475f5ed3ea647f721b458888b7723607ee3f8757353ddc3a3d87969a72703e06088d97c697b5117479d78999f4bd93bde354dc974468d17aae8a4fb6b7b8056a0d0387)
(pk 8 27 0x1dc3d033ec8f86e8b188d6998a4bee39ae75219dc8b48c48dcc53686751ad16f3b72d6358e70391f1f86fa43be92f8ef0e06baeccde915f8ed2177ba68a61b946f76e08c971ad1f45fe573ac93de83b4ad6515a3efcce65ebcdd45ea1cebf886dfe942644cb1f690f23c4ddec22e9a6eb7af72537fbb9986691f69577f1ac2ec32a6db929aeee4c25d7679d40e9d2f9e70e8d1d35d0e48da4441b9da83afe8d3d8943cdb87bdb3baf58afe81b1c0ddb7a21e7335d291d0ceb51c321cffa407f9b4a06223d9a87dc8a2536d95c22dd7ba1c4c738be7b2d251b)))
(br 166
(pk 9 30 0x517f398e759d950994c29c704637385b820b678dc31ce78229d146b5f82867e0d15ae446b2d73bc1afcaae13d72d6786e8acfef17a73a2661a8fe3a7bcd650d13052b1f0dafa4b878ca7bc17b98e7e6bda98a7ded7664362e078c382946b1363bde5f05d6b1ef4a5f83328cdae2be64ea14c6de68d93c1d1a9d11b9c91ace7317c6b1bb3c668d079ed27a2bd9a750daa60f8b4c1275206d695dbce47bf04b71753e8ff418c179f303e7319e1daf0e5e6f4d4cfe2ea1c666f10a0d823a3cc69af3b0a23be0faedda351e4a6a23a15ebb0e9336731c6c3f97d972bb265da2173099fe7692b08ff69a0ce4e7ef4e148cc079ed3e90973e0983cac7b5b0af829915c67991db08c71e6dced4ebb2ef334bbdfd3c54dbec7b6089e545b6ff3fcc12bbdec272d7c3e5395af58457cad7cf866335ced61eed64d609ca46075e54ef89d584b72bb4a54c0fa07929fe59c668e911b5679535de67d1111ad2bb1cf2adfe77aeee639fc1d6099b3db61b0b8a70cc5fcb826dcf86d7d0f7996b03dcc5efd488ccd41f72390e725ce729fe1fd9ee40a19b056bcee1b39d10be526f11)
(br 172
(pk 9 31 0x49c14eb87e2dfacaed6e0803dafb1bd9703737d5f9959e73bcc133388de293fcbe21a295dad8df3e8b0869f3896d22374ef19a2c5b7b4f27c6c4eabb119da352fa460fb108ff046e8bf7063f4db6e865ff78b527ca9829f5a568d266dd162e2d07523497305dc80bb093079c4ddccbe22af7c53f7d1849e3e35c9c57a74250bf91d3a5b199ca35f11d1366081e3d653b4210a9efe1341fbb3c1d337d9dba675b07533dcff03c9fc1920ba9f86d65ace77a0cc75bfc9197f95d87fa1bb44c7f9355db4cdf4e3b17a49cdae5df4d983e61367dd9584c36f76ebdaf5af1f6e2c21f6446278248c4db5e92c22ff1ade8a4e7bfcc16b9fda68719d4e6f39b53499386d8781e66fb21e3e5f1118a5b7351363e21468a6b5dc3ee9c4da9b53d37490371d3d9bc520f668cd954e82fefeb374fca77205fac6d2e35c2e713fa5d4f29e3da5f04178b35da6ee5953eaf14f4f9f42f9cd4f79b0d764580f8b6983f1f5ba03cef0ccbf2712fbfc5765f6f1cdc8fe394babb22f5d85bfc040529bd34ef379dc527f8052725c7e362219b0c0f1985f351de66a3e2f239a9694f23f27837ed3dde475f4de339d03cff1e783ee60bb54f453b9e64d1703)
(br 146
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 93
(pk 2 2 0x731677)
(br 175
(pk 9 26 0x6a0df045f0f39807eb8b13188e741ddd5f4dd8befd188dcc91af16ea7527e396c298bdc853336d91f389d66bc99ba37bde4c9598f279affd21ccc7bd11de9d6e4ca13bbe77d6bdd698d5bccab932ed983705edcc71a933deb9b75b0716a0426918cd9b31230f111b91adae278047eeddece7340266cc7148f1d1f42f15e49277c9d9cea2ca4fe8afbb698fc3ed5fb4ddb91afd99c5db14f275698fc0f7a608742f0272275d977c040e7569bdcbbcb76842f9a862dda6170fe7d6736fb44def4f11f4e75e13ca7573a26bcc70eee83a60b446b1317ceb28a23ed4e9baabc7e29bda19af7599863feeee510fcc4b89c5a39e638f5b5e1f1118cc43477b54e843a23a5df0f3063ea2c2e5b63b5e02e5fb66866fc46ae4459ca8b5730987c8e653d97c2e75767e2ca21393ddae9e1c4e62fa1875d5ddba1d5ac1196d1f5a67b6bceeb381f0525c7f8864b99bcc6b12f1679d3cea6bccbb73aace770b81cf60f25d4f723b87cb39ecbe354599ade33471131d7a0983b8e88d2851782132f81610ff43cc1674b603b984c1e223c273a2304bd2d8dd28511a2ce62fa740a07d8e73512de9848c0ffd9f40b5acb69d1c499cfde07b1cd66399ad)
(pk 7 24 0x5d997592bcf9c9bc6606bb352d9d163b0c7387bb3a18befd02cf3731ee755221b28fc3f826560ae7127c19f47debc435b01f63d9ce61d3954acb0de4714ec5889e02723339a1838f37ee08cd940537ad))))))))))))))
(br 140
(br 159
(br 166
(br 127
(pk 7 16 0x8faba53329cb9a7d86319ce188825bdaa774fa3f3ca36f8b6006239fba61319e786cad52d84a7c9537c3c0f8300b745eca128f41aba0f37d564c6e84a3f3d079608823560e67a7c796f2a8cf9f4ef63b91c9fe4f9543c73566ef0518e4e0c2aa3ec78f19b3e13c76558280a0e478881b811f99ee50a7700e555849bfcc1bb051c92ecad)
(br 155
(pk 7 28 0x9f2654f1bb0551a3ca32ef8c96d1e29b2b0c1e6bfd13cff3e9de572ab4c5f3b9c7f80acd83d1e29ad6b58299842aadfacf63e371fe8fa874ef14e7d6747aaf79cb6de3df6d9b14ce6bd5756b489f8c185c331cdff8d27832b3106db1d015e76bcb693dba5985dc6d325857f70bb0565592ab1d1a0f12d066f0dcd62dcb)
(pk 9 31 0xcb4fe787b82a308a0c4b0a6e487731c89cf71be27461b41d725508b8c3760a3c2707ad1839e8f6db056996c1186d0b8d61bb8de7088909bf813ae30448ceda19c9e870b99eb3046098d60a76f19fa4fa2411b6d8293f0ee346896cb1d073e655574375ab2b12b46b051dc0acb0f2f5cac9f773f75c8a8512c6fe580acab0560bdde7d33051744e1756c26e3034034bbefef700a26c82f8912ce4aa1b80d11c70df639344f0da18ea9b7cd3ddcf1ce6780ccfcb1bb65b7d8653244967379c266b39b7c4de73e2f5fe8cac5f0dadb36b8a608dba5df89e39e3c9f63aa9665b002ad2ad1b90e736068d7814dbfba25eec1183f1d13c6b2cc6f80ce4e68f2bbf8c3732793e37f765701aa3071fc244c06d924f6085f03b7eac722468f044f8c0f038ee767ee93eb4cff7019cf9f87d13e19c71feb58bf508132d1ded78e37e1f774e6918e3c72dc1412c1018eeb30ffa312cc772576d99860e3bfe2595c047f97c44bcd3392aa3585828712c0ce09f8842479f81f5fe7ccd98e15af27c0d19f8e22393f6065cbb4b66fb050a570931acc6b0e59ed34ef86e0f11133d07fcdb8d6966d31cd82e43feebf406a1d672cce64ce79a6db3d20d6cab2d8f776f)))
(br 151
(pk 8 31 0x9f19938bad1c5305f6ce612f0ca99de0188f07ba0f6687e6f9d11c98fe37bbe7b55e703d2de1aaa74d32599edecdb1c35e6bce23932a5cc9f7f1900e3ba3ee9bdab6727c4d3a7f0bb344b519edbe179bcaaf38f66f01cda9d0e12d75df07a19cdbb1ffce9d41bbb3421bda393e2e29b0c8311d3aaa321533e2f4331185d0ad549ed766a4586f38653adf11c9b1ca7070fc443d8dc036391f3e3cc37e8658427594fb5d947e5ba9cc6a3429d6f8acec7daa036b8b6c2e7f41e6c4c8e7f8b3daeee01b595300bf119dc80b393b8feb626b3a141e73e30232f37cf648c13d0a863d5ad27874b33985de763b1f28d6c4c0eb39d79a54c221312e7477a7718fdaa7fab)
(br 157
(pk 8 27 0x71db3edb2a8cf876f30c6e6e8447eca13c37e78466192cd099a39be059ed50dd4e7704f37c19335ac4b658d67b13ba12aa1c11ad60f526aa9ec88ec146a1dee08d969b89c01c367930787729f051cc63f654dc2223e5977b1f6640b6a9baf74605c322f90c0b19899c51ecef721b6d8208c9f910884e87257d18ab992dd3f821396eb202a146751bddaf6670c338312c9f6f15499ba7e177f759967ad65b89a32b2db6771d74700a741c13071fe333b9ed478fc0c1279dc3679fcb66192c11ca334702d4e7723e4ebca0612bdebfc0896332dd1cf6e39a3bad61674781936a83d46e4618456753a3987056a9dc0dc4dda8e13acb1f66c0d6b30d1923e3027a9d9a7161b982237f58cca9a15469dab)
(br 160
(br 174
(br 136
(pk 7 20 0x1709de7c0382cc8775769bb7ac1d1380b5546aca1cf74fb2a5ba4ec12444bb4bceb4dc247681609790f74c30a0bc0b7ecb74f875ee058cf02d1f6fdace298bf0805c953790e225bf6d360a1cb7fd1b7639f12b973b0d9add9f43aaf2a9f8e5ef52016cda6e6f8bf0a14ef461cfeaa4a99f69a345e850951bdc2785d1fa0c852fd5)
(pk 9 25 0x3329d63ac9554ff737644c2b7037d76a8bf3651cef85ea33cbf48483ed3089dd63987011f9ee24631f84f28dfccdbb819a3d865f6da19cc3a6d9379d63b7c2fdac259bf227bb1c369be7334ca6d0a45fcb68bf3c33470ff8ec1478ff22cf51e687e0df36b3b7fb04956f3dc6e7e02ab8546b2ffa7d0912acb83a1be69ee63c8cc20770896131deb7086668e0fdc1dac0ddaa433f6f1376f849bcbc779d1bf04999e3cc8866fe32e4c339de19e393ac7277e6cf2eb43b7cc237d9b199fadc0dd0c4dd67f63a3c67a4567446df4e9cf5c02cdb5d82733b8bf343fa1ceedf6f72008bd8e4d3a128f09f3e28e14f26fa1d3a3caf4aac271479cc5f3fb1cdf4ea77d6599d737bacc60277091fd5e1ef3e853f804eee4669792ba6835927d542602df9b3cbf4c6c154b7413c13085c9145d8bec19f3deef8ba37aba77c4fc3a39bb6421d31b63a9d00d2a25427aa46f893ff3))
(pk 8 28 0x9e1760b6dee1fadd2bd99388d0ee9998e426ed19864d1cf26e91f223334dd9a3f0a609337963a0d8605aacf3b9ba4c3f6f00b352bcef9b608cf264717f9cdd93d8fc78c359d0323e4d1a2988eb612d320643330cf6d3a2380cc36f3c8e843eb8bfa75be1b49f51886954e85e13c35e7acf5211f1263fbb54fc55d698be1d0b827aa477a3cb09f7b81332cd713e25ba8c7166a32b130b9f123a750e09ecd9b1f774af8f3f17265b3ce4e2a973))
(br 146
(pk 0 0 0x0)
(br 167
(pk 3 5 0x1e79d6fb8d9e8b)
(br 175
(br 171
(pk 6 22 0x3b81d77d564ab09f8e3a8c5f31c3a358a6db3335ac338b0880ee62543c2e5b3d8e28e599ca4f)
(pk 9 27 0x45f5391fbb4aee814779f102d0a5991f14d0c1af36dd9f1239e48fbb8cf7713fba4fbba1b3346df6ed3a0f311b7477fd5df28d667e2db316f5d027e646d336aee3946e49183ce2c3f3629a8d9ec72387466dd931c55d7306619a444d3a93cf891ddce71e47b788fb7ce40ef63360e7bb58e2a980e7766cce51bcceb073d8f6954896cdf66c4d0a73a783b9be3bbac3680a1a4f47cfd6236e8463c8ebbe714ef982bf124666ed654ce6a7e68ccc7a1cf2cda8f55569d722f1ac5f38a3c530786e9109275be258dfa32d7a66ec27a1f40e37f3c5567b4d271343eac8fc08e1c3a138e52a25827e38dd93dd23c7163a8dbe9125413f0502df3624c7e602d51f92a09ec150eb2de09b7c550df1c2aeef3c61c7773a3ccd94d27489a64b274a7934a8950ff080fd602d56c666cbceed57eb783a2550dbb0984f178bb6112b8e4eb7b4c1321e6b7cc7dba9e29a444ac78dfa3733e04f27c13c132727f1e749d6f80f9dcd93e3f177086e3599b1e03d1833bddaa25b1c13cb79f228baa37228dcf3e2c3f460bfa8625582dac43a317f4cc26d98798edf2543aaa2b90ef4ae4663c5cf93e45e0add83d1e2fce99ad))
(pk 7 24 0xe300a5f6f8fd982719de608dc17cfaa8964fc19c9ba2fbe238cef8247527768c79f27cbc24cc9df0efa3c4168c9bb98ab6f9cb3cee76e9470fa3f09e28ce23f3e30fb6b13bf8e3f438740b0705f55e93abb8ec339cead33fce8b))))))))
(br 151
(br 186
(br 118
(br 164
(pk 8 24 0x2f37d48c4fb4a94e2564c265b54a6cc1b4ba1dde97793aa9fd31caa25f9c1cff2c7d735c29c7eb35f5ee2262fa778d625a2783cdf0e96d9ad717784f6385cd50c359be27a49d66d5d85c4b66b5d279a92ac70242bd82f76e6c43556912c3e286f929669aa27a4f10d46df0d78e34f1d2a17f9c6f2dc74a3173373a6bb1c2ef77e11048bcd53ecd92ac749e0f0ee58865de53693c081601cca14f6a347)
(br 154
(pk 6 22 0x3d8a7cdfa720f0ea34c47fa7c14cbda69cbf3ba30ecf22ce9de73d84f0ec5c2ccbd1d8e21ce94f0a1c979545307a1cbbc88c765189c23d7f93e8677d6219edbca7d5)
(br 214
(pk 7 30 0x4af191363e1b4861df6bccdb98834b33d99bbb0762441ab6827a1cab9900a2fd8f641487aec59927e650e6b4d9f12dcecdc28f886709859b4d987612cb21d5fb33627917364777b33a64d9877ccdcf120ddad37cad986d066cbaff11df59364f17c55da342e79f7666b0db4c30a61871052e704f5b99942b5e5b82c123514adcab4e1d9c50faa0be9c11e9c4ad6f6d1056ab324d4faf4768731a3)
(br 167
(pk 7 19 0x76443a6fbfa4f513de950b85351725130a3f8e33c4a1e5794613c762dcdf7ea15bb0ba0cc4763d8135bf01d47f3cdf33247efc032bc2e4a1dd87f9d893efdf12ffd7f9ebfdc888fceff1199d0bde25a0cc50e12ba779c767395fb088cf28fa7c04f6a2ddb37522545e9fb389ddfaa47)
(pk 9 30 0x25911b559ef9598c7762fe3bbdaa53097a4dd9cecd2fda8b3f38b74ea27874f2dd9ec6b148a66fa77ce659c7c5bc4b538b71f6f8b3221314fd18094e7602f76d5a92a104f69932135fedc1e3b6d9530fa5feff0b9f2952a8444bf3b6cc6ecd639df21d2d9e62eb392a0da13c29e398fe76107d0435bb76f935ceea59e54bd89537f1c5baa4b359cfe0fb7a04fc827898d67b3980966db39e23765b81f6a443cd8a65f8741e269d4fe3b3e578739ec3ddf92e4f0ec731ce59a4f6bc6b31f36253e176a8ab461796e171d84f3320423a51f29c6b6b9e53a59b3c6ff39cdbb3ce2e7b29d0b77c042fabf672fda266cde1ac51d39e9d126ec6ed50b84cecc7e1c273e4e84f51946e4648ec145247ea53a9de6f9abe5278271d9a31cbfefc5fd48dc13c10d483d4ecd3504f3585cddb93b302c13c963d9ff3c17f9f1a966bf68c7b018704da9ea4ecbf11277d8e5b9f166d1374f89a8da1af5b8162237c6a422c7354310c73be4f68e24ed7816a751be493937e9799bbd1ce39ef69f6a0c7d80cf8063413d0e621337d7ab3a8b1c4805e4028e323c90f99d571)))))
(br 160
(pk 7 22 0xcde965b1f574bb6b9fd0662435df7aaba7966891d9c413cde1ad9ebbe26216b9fa74d7eb23b745b12c03148747fcb2bb8e359be4abce9d05ef8b1c7e39cb369232bcd0e7c7d9b7213c304ced1c099b1f99902797c8623724ab3d27b0dda47d5dc7c79cb00a399b85d5)
(br 125
(pk 6 11 0x69d75384ef388d870203fcd9448f5cb9f2fe75967e9bbe53a01bf5979d4613ccf7eb0a7de76f28d3a3fab)
(br 167
(pk 8 27 0x1703d6ca9df3990daed7b1f7bd0ab23365ebf0be94f98a3fbb39abb10526cd3c431033759136b695fe43376b2d782ca3ba49eb7428052bdf1aebf40bb37a7087604f02c71fb0b98b0d394ed2b29f488278fcd753aba5e7262fd61a30622f428488567482f4ebbf46eb4fb1c53b36c7d395bb04f244953f1350e122f3779b1673e4fa54d7d7bf409ae09e6233b79036988de4b331ca64466293f540295ed751b54768e4287b02f23e20b612cfbb2dc9b9d8f3aed417eb8fc5f84f0201476382e0e93c070f31d2a07b5ab026fdbb592c9d8bf47ce56763b765e2165239ec6ad7d38250c31f5debfc42a709f4e132f5a89aed53ff5)
(pk 9 27 0x31e8f5cfe6147c277e8bdd6c4f643096dd9af388476dd0f3ae2f10699b5b99a7659bf4434e5cecc9fadb327c96551793efded2a7742443ae9fdaf08f9cecd6385cd44dbf79cd29549edd11f0f039fd88e241a1e50e86bd66b1c5e7f0befc0fbb1af52c323ed2b30266ca3d76641e5b23a74fea923ef38edbacd9b6ecd3d90cb9f2acf2ba9bbced25773620d00c9e2ccfd9acafdb7403faabf626f997e885cca7eb13e045e871fb341ea379df2727fdd8f68e009e046b3dd48bc1e8731dd8b379008b91d46f9007afce6ef35c4cdf51479b1f97f8e72f3b35bb7eb756e31f4b3795a231173e6c86eb025bcb104f2396e0b2aedab2f3a1d5d6137885998517a7aacd9b6e94ee6ddd13f5e4eb7c5e7076dd81289c69d84a7cd805a5eaddbe212fad89879529c057383bf0aa9c7d29e2cf7c9fce4bbcf74405ea4729c07f4bd7c4d7e55ba39dbb0ee15e713cc8c7959376a2afdd13fca639da0bd5)))))
(br 177
(br 194
(pk 7 19 0xefbadaa019edcac530395323b48e3eb6ab080fba5ae69cabbc678991d45c6c5a9ab671c74732a9219448762319f04f5492a132550ca99d6118978112a75b1b0b28bcdeb3b326ad5853e4a7d10b81da45fe7)
(br 154
(pk 7 21 0x2e6a9bed59a7f1361219cc3a35a29d199a26b7e2cd0e3b9db8d85947e7321518eddc2e3f6553c4daecf6103ea74e63bc1d499be729eb3a9c77476a81f4e6c2323500b6b978f8b33373cd4cb6f873b34d47515e27a463616bb28ffac62ca7710ced9b1f9cc9b)
(pk 9 29 0x279e4a2ab8f85d3a6f79a9ec25eadc551b5951be5b399ed854416852fc95188d952f1d9445ec63e3844a907475ddd37354cca9daab696dae7f4fbb96e63ef2ca3f0ce383b31cbdaeee0fa09eaed984a9e5c61d02d9b17b88fc388cea89542f9f3429e07d63179ed992236d98ecc39b7102cf8867bbed703b28ffacdb353c7c432a2bf7709f6cbf1b7bf67b1d672cc2df8c744c3b26c8eee830ed22d5d735e833e27b6148e56a309556d5df35cdef2ee6133a0d94a310b1d5d81633adb4e3f1bc76d477eb48bf10f213f1b2b32258bc4c084da458e027e28344f20e77a89469de0af136d5013f1d349e5bbb3cb0fdc62fc71ce6fe5843370cf67130bf6c5ba4f95e7c40192cff132d88d521cff22efd742977da8099732550db2f6799d95419fe293988c9a269f518ec05aeee19668a66582ecd8fd275ad3f8e0ff1d667f8988c55298b3cf1dd77c1db5afc02a9a2bc4d9a738d4cb1d658528c532599a3be3fc829e5adc7e25df6f8c82e87d65acedb67d4bce918d8487378ed7e8519c5171632457fae26cbfdb772eff58e2fe48e3b6ccd4cd8c8fc7347e02cb43)))
(br 96
(pk 9 27 0x29e6e3b010487609e13a442dd85ec7a7133d8f3f253f740f6f7f409e41a26711b4d0e7610a54c37b02797b7fbb0f476f2dfb02315f9f3a42f7f79d95cd8c72543bedd2ae93f29e090209ecdaef1ec5e1e82795fea7e919c3b2159e1688d7542f1fc7a97d19452a263d0b8bdc27e3d4ff2ba4762db3d8e13c54d1bf31c2fa2259a49f1999bf0a163b8cc403cf0cf52ca8eca2df6d8998e291ac4eba49f67c7cdd7b2ba3f133a38037bc943466bf324a16f89663e52833de4ce33b5f8768e719ff2ad40bf32a79dc287e3ba1fe94f8381b5eb9faa1af4dc425de0747c17d1cd89b8933867e5666fd4cdeae93d91e579993161356992ae30201519c6d47397b9e12e56a7984ce6ed38b3b394e533d94e2cda838fda3ea3166d4e02f89a450876d73da8c299bd531fddbce59a669d7a1506fd0270cf95412c4d3da174d6b2719e8ab4154621f5f232cefd98613c0ce13c2547a48e7e2253ca730eec48fd2bdea4742bf5afeb)
(br 87
(pk 8 25 0xc4aac331bced7a144d4e29277e790cf93f8fe333a08839472c2613c3f1892daf6b9af868e15775867965442857bda6d7979ba63fd1bfca54ed704a54aaf7e137819c3718339e21664f3aa9f20b11df2e310c29e409e7a730385f97aa36d1c4c0e31b57e4429d08d59e71bcf2178ce38871909e13519e84cf909e2f10863828bf1d4f4426e31bd8e3e0f5bcc444d50ce6c2df3cfe1142b8f085e3f418ecc5ab9633def2a979778450663ae30c65446b0c73d6d060dc7f259bfe4cfc7de71374fe3b3cdec3e30a42e298979695d24eaacdd84a7e0c129504f768bc12c4760dd54a2d7d30b7cd82c66f77de12a9d669ef19a7973b5ef579d992aaacfcdfd61892def1495418d11d1f73be5b7c9544d950997aac4b3f91d3bae4329c450a7bf09bc5338b5)
(br 69
(br 222
(pk 9 28 0x8afd67575520e1727c6a2ee3cb1536314d9b1abd8f67a711a8fdbaccb9bd411c32a5be7c465b523ecd08a192a2912cee190a45e4ab0c09f9661df8f79a6f039c6d24a878e6dbb2cb30bb7f9c513c42776ed9b14dba195771d671efc76938f051e46e2580fe3bf6a2a6a16b8f5279c4b33507b1d7e866fd138c5ea92fc673c97fae5f9eb0bbb740f0198e0e71a547e38e8b74e79a6ebf70c2bfd7e599fe2a712c2ea3575861b9ec7a3ad4bf5104fd23b8c849fa1dbb1d67693500c3a196f98757f201c73df92add0df54f1c425531fde712dade3dffc13d5271bfe4dcd98bc12c76bdfa1b586f504f2890a7da5ef17c2ff3dd09f2dd1edf4d2638fd535480cf936f44a4a3718f46390df888f66abe9a4d4e29906fc6719e8a56666dc6295104f35dae58df1c6a4673c17bde35bfdfe3b6b8ee9f551a9dc76cd61d362ac9c12951ad11f9579b14776a5ea7c97f450c3d199d)
(br 194
(pk 7 19 0x3194419cf4e96c7ec951f1bf07816688f8e5fa8f19a93aa9ab1d74f61559e4de2f3d90dcafe56714c719c7e64fefdb09c6221b409bab3aa59b2fd8e92a53a1b5bacd8c804ecdda376817ea9e4541b429f312550aab1da8c279455d71b74326b0f4038e3788b52fca3521937b36637ca8d0c07510f6fd9b6e98ede6909eab2544abd94686678c9af67cd1d)
(br 213
(pk 9 27 0x95770f3ae62cca0dda2413c42db31c70e13827806fd671bc1778c954ff996e247171d1b514686762acc7e3776305dadf9cf1d3e4c8ec7aee5ba4f21885520700a3e135cc69f518c8866f5485d440e09e3d088ddc13d8db663b6640beb1a8f8d492af64196751774eaac0e67b5254cd1490c66ba6b99ec65ba0dc6c7439444a74f209c25109cc93a951dc1f477dff4f6598e616392c43f79cc03027949bc29cf37ccf149e432c700f2cf9519ae952afda3966f639b8d960e1e80e1ed774254b69bb0b5e2476a7668d63d04ae3fcf1a743202cbcd88e6ef1cf66a35a3658ef9b7683385ba138a37709e7eb0b7fa9f2d70ff4f32c27bd487cc9bc0233ba05843cdbf559f8bf2de581cd71fa7cd76a354aa88c2bf12044d4f80e98f789c1426895b05dc2c6137f3d74392bc733cd4f4cb3b10e4caf1dbca30467cdd625b255067721d061bafade3b1ac27e9)
(pk 7 21 0x3186d5110c658fbacd2a404d66ece816733d9a8d54fbf13ad4a411ab0c79beafe9d37d9ee30a62bc7a3590c0402cdacc766dfd45338d1c6ae37a96602d13d588fe3d1912a09e43399aa77745b377426e9ac1e3d046e367a74a7bd8b3b3d4bb9526f9b743558327fd08b7508d6298b6bfcd9f3ba63f185feb584486ab23a6ec27c59a023ffabda23))))
(br 108
(pk 0 0 0x0)
(br 60
(br 119
(pk 7 26 0x13ec7718e83cf2be96dd9a6ec7c02011d66432ae9ad10093c365922fe85418310ef98100df45f373ca349a2f655d643664ec022231cb00bd9a6638f9a7850a012941ee8846702c61813541afcabeb19d849ab3838dd1da737736f569)
(br 204
(pk 9 30 0x45795ff4477ab26cf1fd0c77bf009e9c78e71bd8f3671bcdd9790f361ab8dde8cf3888a36ebce8d0bb321b4df440b7e954229f5b5c63bbdb1f6bcd7d42189ee9e42e3d04f25546d7b3c64773de103dcd49e8319dc659b5ebf02e8b1813f540c9e4bf3dc6793ccbfc860f548fe2236f71933ae884363bb86e26da6cd2ceba6119c6d4f8eef624aa09114dc6ffd1080dbe7c709d49553708b3cb9f74338670bacedd2e7ddbf47a59a8caa9b8858c0bf367931d14dcec6e9798e5af3c0379c36b74488537e5601f44d8e5cec7c8a26dbf633bb8dec64d1ea8d4e554686d5b537088effb991e412cde3e4537bf53e2108aba554ddd619d8c160eb8da9e63374eb386d12cd7e954229f5b537ab18e5e3b2aa3757e4308100ce84be5b65b51b3c67dd6ab2a05b1c4cb708b5e7b7aa383d0223bdb3d8e0ceec9f9d2a736318a1654221893e3167f201bf356acd5a335c3)
(pk 8 25 0x2fc76a7bb5e52bcee5b379b1c0479c3575d661a3876c7dbfc42cdbcd672558eeb769ab4adcbf6300d59573a7999c3b99d566adfe5cec32dd84956f12b060a1d7355366151d394f7e19e7c76ee777951b5ee31753726fbcf782c778326ed2c44d1dafde67930977b43be13db8d56220caad371db77d616fa7f433a39fa776eb0bad8c1aefc32e31df4b2cc2c53e99067a6eeb2d869b98e13e7acf9ab5f9baf675b768e6ca21b40b613daac0ec323a6ed7bf4d5bc5f8ba4df3255af4fa9c0891d61dde476a7ada634dcb70c91daf75ebbf422a700a4a9bc08904facf233e6ccdefde6401471d92baa17c0179319f4199e053d76e6346b322eb2a014d1899c4cadc955184f)))
(pk 8 32 0x190de673d8449963e1b74d2bfe5990658c7afd2abb8841ddc7f2fd5b4c54f6309871bc1637b762131afcc5c605979f10f5530423d178dfba59b183cf6142634463bb8998a3bc4d86d63eb6d5985bb460669cfe3198eab3d8842fd654eec2fa3257b11ebba194edd66557370776ed4427e629b6ce63590fac49ed4e9b8160e7137e7cd1885579b6bcf9237f75431b8cf6a3771de89cdba53e6dabea17b1c8e137f28aa9539e4460f18adb6c0337c09a64f1022a8bfd7ec7cb737be6ac28546b3b55a84dc6cf5faa4951fb63e014de8ace63f9938f74e65b7e4eb1425b7366ae5409d1dbb25546f963bce5b8c99b3d98b8df2bf31e109b5c3))))))))
(br 127
(br 96
(br 146
(pk 7 26 0x28c7aed091b5bf094eac88e76db361a881df27b9ea4a31a8eefcf73d61b0a888552077ce3e35654ccd1c5a9e3dd2a93bb53ea32da3ea52bcf29d27889b639abac9512ccbdce38aeff9038d72d6d1791ea3ea67a3ee91ea21db93154adcec25fa3c29afcd308ec0fe297ed9ab6a3c5ed7ed1decc885d6c7d0ab423d49cbdc20dbf0837dce072d133c81)
(br 125
(pk 8 26 0x4f9a6dd45e7b2c5a1feeb76c73d8fc73e7bce1efe5fc4b34dfe9ac99c57c8c7afd2cd18ccb7d16b24cb2fb487728314fcf15c49fd46eb4fb11889ca7bc954cc8ce425f8367aa6da4427ee8522f33953caa26d0ec746a0c832a9687b16d33e2f449ccdcd3624dc4e04c35f97ffa5a7369311fc7a72739bacbb5f2a36a5e87f6933afc0e4747a6efd5912792abb5474e851b77e7587f99d88a53a21646552f)
(br 167
(pk 8 27 0x2882847fa2cf1facedd9527a9dcc945ec1bf7afcca9dd67c51f6179d3ab39edcc53391993d53c4d1ccf071fd3ad4dd539ab76077916c767a6ef3aa53a7c48edd7e2697f477adbcde7397bb753bdb745afd529d13091ebe89469c4eb1f6af647137d2364f9e99cd79ec2f00a6e73572f4ec244d0af7657325fb5758fe3c03d744267a399f1ed2c7c368676edf8873812ef0dea94e6794ed51fbb06562295e14a703bcfd6ecce42a8d2a45b3f549d3d793086722985739f9bbd50d9167676d199e5e6ee743ba26ecdde902b40d9aadde7ed7887cf758ce09dfe217b1fc5f6e884bc47bfc58af9523fce69d1824a7b32d26751bb7cc6ac59e8df1341a77bfe4528e2d8e9df70af1669d19d93bc3606d17ec741b171eb74dd7b377ac6abbc6af896d1f5)
(br 157
(pk 6 18 0xfe768742823685220391c0d167be5a6b2d0a15cad955735fee7bd18b39f33f4944cfd27ed5)
(br 165
(pk 7 20 0x112a5713a6f44a2fe132ea449be7b1178cfd30a19d73807958c69dd66ec79dd7b8bcf64a97e1b2588fa2df2e71ef9591ce629e33d13fa755df97118b4b15f91f63aba1df0b357023f29fadeeb3a74c7f768a16d663a88ae628f3917429f11d8bdcacdf6d899ef0c2f75bb476797b8fd9553ca30b991a4db37b6ed11fb95a9fea01d5)
(br 90
(pk 5 16 0x12572559e8b22cce399fad16f6a5798554125ea74dcf6d78f6d7ecf738da14e6d7d1)
(pk 9 25 0x6ce29537c39f9bf010391d52f54587efe459d8fe5b2f87f3b2fc557f25408765e3fd97b9993f0e37e36369fc8e2635954e52bd3c54f48b768cae9fafeb23f0bb4601d7b134bf5e4bf0d8fcce6e807764efa38b08fddf18eec8e72710d9e586b3b74509af12a6257d3952fd1e7f0db74b37b1a4ce3f332d06877c5ee9a7b340e95e693179459fce6c3577e42bdf89b75671a67787f7e3126451b06f2a31728b0afa516db89aa4676ebffa833916055d4f04a55ee2be983764a7fc8508fc33e54b9d7785fe6436ddf3e257fb35676e9778ce2efe93c91ce53a7b66bd46c6bf33bb3322f1df85a221cfe14e153a0f0fd2abd114487f3e570ce5eb23b73e8c6238b029ddfb83cfeb28b4eaa8aa77859966b54cf2aa2d3e0f376a337ed9f0a8bd50bb8e4509c9f2ab9598de90ab29e2c213a7d7390ad5212fd16ae3b3a32f188927d9f1af30ff312aa35da49f55cad7a9f7e9738bccf6d21da42e7dd885fcbf2f8ffa64a8117a7eb3f33aacd3f1264427ed972b105178fc445a7a35e620a41a6689332b2aea3442f351338258891e928fdcd24edfaf45e556799a9519e1403ef5952b9069f808dad)))))))
(br 118
(br 177
(pk 7 22 0x13e47813d73c33ae77593e937e4f3e984d67e99ede6c4f9479aa5410b19e69c5a3dc21ed9e079eaa9e6342ac3d184e45b629a57b325a0cac9185a328f4ca37b558ab9503f7fbacab635f809797e197cc0cab1ebf4f24d419eaf961a35b87f2ef13617552747ecbbc3aa7d12745ee23154b751c2b4d4148f271747f9f16ed8aa2f2645c18d24d7a93957cc2fcb3b)
(br 186
(pk 8 28 0x4b7e9cc53237eff4f9fe2bbe95eccbb4aa06d4cde8261c93d758e30bca9f4cb4a74398eaa15af09988bc3ceae94f86fbfd7b3663c9ce432dc5dfa7575e62f6bd3e7b3989ab1e4c5778a7f9fd0f35ba9d2bd993d98adbf2732d7abdce5ce857e867ac6134e9d0e9f122f42bf5da558d05ce83bfab3f8100aa4aec04bc7dab97e1768432f3aa5a75ecb00cf8d7adc5e4cf67587febe143dd77aa818b7514f17ad39d784ec6a199bfaee15034fb5e4d0bdf642bf416432fd563b2ab4e9c17ed84af4de6f23f8ed9e17254ab1a576d7c59aac42569d16f342882a1f08111fe5ecb6dd7e9f2b84ad54b59a8b79db4d546aefa3)
(pk 9 30 0x2da1ef42bf6673d452bcbbd6d136436ff12359a127d6216bdfa5fc3b54a23de64ecf369ed9f217ab2061902357e52a63ea2856175ace18bce9bf4d3636651aed2dc422bbb4ec2dbfe843b519d3e754d354c895279026e93202952a4f34fbad4e834e896a8847cd13b1fc089df981953ba3db77d46bb63e5fcf9a91ac4d7e32e2178388979fc8d6f2eb04addda45d3b5efd1e771631e754050b9efb0634e7f6bd99355595d0e5af30667dc453bececbbd174600a7d0aa751be4c6837d8ce871af7d9d9e954cf33ea53e0cb4d1c14dface432cdba3b0be849d6a5fd1952b4bf638d69536ea923969bf5666b42113ca2bcbf47254abdb8a6cf5128c64513ba92a64e07e3876579d0d6ae7ca90eefd0e7afe0493f0fa114b48a6a2a934299084f79e7bd3e446d229419e93e2e9a19d3b27c271c2be849dcc8f5524cad77d21cd62ba7455cf0f0aafecf6f1e6049969a1d347d9e7549fb381e17f3d89853e856bdfaa72a96c4b549bc5235885aa874a90a799dd18e893d13e73d3e6562cb33e40a4fe933ea451bf7b3568cbfd333f1cbf1ac529f0110a54318fbfdf91acb5e6a97a9ed46d790da6af1fbd)))
(br 112
(br 177
(pk 8 26 0x1fab4c22d5ee92d61bcc4ce645bd70a518b7acff870471f1779fb5f15e08bac5da2c95a7177a37763ae7d176d7a2d1b3e46977864b5a6557b8100a5e2d196a0d8af010c8bcec0b35169fa76f71fb0b5e3384f48b4bc262a97b50bc179517787e8b015a05a4f19d4e2f0f21cbbd56c32d0a145816d36545e3b0b4ed0e029f55d5095eb0c867135a35a73374984bb014e84c3c550589bc38fe7daabd0672c032709a1cec0cc388997e78332d44e2f50cbdc13ad1f2a98712beb34842b5ea472a9ecd5ef846afb0bc2fa3d50c7835a7e1ebdc0c894e135a47079a8bd9eb205a2c7a0266808cb2cf703)
(br 87
(pk 8 27 0xf6077c9a92ad23fd4f43bdf3c855529d163225a0c09193d93cc906fb29e1e53de832a73b1568c19edaae53aad0c112392b032db3e19f09682bc1d3844fe6f015160f0469e5a8d518b73d3e424294f3b418762751a35a6ed6bff4259a6525e66455873db5eed766f74f9ba5e7dea82569cde9ba1de6c3f27f4fb0c43ad1906cbc8b0b90c5f76bf5af618bfd47bd630d3dbf6b69ed3730f984d73b34d2251a264ec41d3f5e46e64d29529f469f3f)
(br 204
(pk 9 26 0x195faa43683a2b381f58f8bfa2f389b7683ae9030de787acf2da0daf3d2f9bef3ace4327dfc243b2f136151afd1c12b719dea0da53f37e4cc8ced4557e8067cb699cbbcb661423fe6584dd8679feb1680f2b0ee1cab009d8b9ba5ab3908fe2dd0f987f93d3d065fb0c3640dabe49d5ac2377c3927831fd4f2d7983ced5ccf40cbf12832fe1c9f7f343e66bcae877996e9bb42029de68bf7f111abb4c76ab32e02a0d869cf3064ed866a67ad14d1de8760c8100d3bdc6717b5e7b6d89ea9463f8be88673cfdaf72897b5ec24c517f6396cd651d38fe19171fc84f53fa39f2dfe478184df30645b433e3fc88bf7f9386afec3559bef91d9e89149c5eff5784ece0940c938ca88bc8198467dc61f9dd9bacd7f22c36d5aa0dadcf2e8a7351f703618ae25577e615a258fb192aa8daa95)
(pk 8 31 0x17e0f17cdf01b291796b09efe47f9e1ee75e60fa93058b4f99f8ed200b9e8760a2be853e2e679e805a3045444ce7acc5fabd58aa9f3ce6faffd6fd96e058ceb6850876fb395f9b0ab93201a740d8e1f9aafb0b739efe814fa0451f07d5a073e7e99f0ec23b0293f0b7adb00930647a6f90f3ef92daf1175b6ca8d6bf3549c1814c39573d4f9900bf5aa559100a54b6fb89f0279cdca78941a15bb1dc694e3b2d1fb082e8a73e1c8a830450eb3a0c32ffa767db6917b80b8d132548454c39a1cf34cba6abed16ff8fd851b463a02ccf024fc3b958ff5f80a0f27d3246d3d065514f04eb3ad073ed2bdead7805c3571564487cc8fe9504b34990f4e85eb))))
(br 110
(pk 9 30 0x5fe78871dd207558968f34ed88e8363923a425edaadc97e0f7c4c37aafc8e8ff3836272bcc7f91fa59c7f94aaa43daacf8b5f4ef782582cd65de8f7f3de1fcfa3d64218527df73c90a6ef2f00fe8e4f205a7cc47e31fda321deafd136835fbe5bb2ef4f1176710a14f8fc2f058edbd02b9d68fd9f3c8f30a2112b5955e1f6c7de48d39779fb0641e54f7b76f95fa0c7a294eb322116979e57aaed7aa8086d1e725a4d62d784fde7bcfc8a138329efd952cc293bfe44239a37ea4e019f664c7bd3c84c739fdaf664f2217c915553a3d8b0ae6ef0a169988ba4cad391f917463ccf8aa4ced7d8f2423c9366dd38bc5a0d884fb558500dacf6d79d84d7e8bd3e874ee3a9c6e9fce51e7f9e2773c87572650663cf97af73ef6e724d33cdbb92f1fa87c7be97e8726932a72be3e45dd83ff3e8c7600dbb6ea9c8a6a7f3ce76212ce4d46f78b1177a63e0ed27b9616a0def10a788e7d4fd6d18806db1e3d665ee1ed393ea7b25b599458169f47a7d851880a7d54ccfc80b6bdf255fd18e033e80a451eb32577bbf4aa87790bf9dd79784cd7979119d83ad30bd54ae3f766bf29d89ee798b2f5ff3ba319)
(br 102
(br 177
(pk 8 20 0x624c4293b5e7f1f8333e0f0324d83cf4f35587a1f0ef13f56952fdec256bd1e577eec5508b5edd96c688ffd50543b2cc45d3c84e7cec13b4d3a2ec0b6bc4d9f2a9a444d0de93f962640af38bdbf07a54bd2ec18f3a659e4afb88e1ed113b7f1e073d96c0c09a8362bda4df353fafd0e55265a63b2f04433d6aaa0daf064b45365bade42ecdd4fbb27cfc277b91e0cb88a60f3f153c9191c5c19819e77b91)
(br 186
(pk 9 30 0x7383fd2c28d75bdefd2aabc2208aaa2c744afe97edf6ea88950e8854e93dba6a6f8abfb9a699120e74070f49c5e0770d2bd52dd079e73c41a6189accc2797f332388f7ccd3cdc3e2ff2bc0e471a84e9c4293cdf7edf8fb5517f376797b4e2581c8ea6c43a63108e197f562e09c4cf9899177b42fde80a7ec9da61fd1f6e979a57a93c18ae432d23e8317d2fd878cd79ff4b9d86bbcec191d6fb2abf8fcb4195a45064ab0c7385e5d3504e4d573e0c89b9c527df8b85f86cd1e4e7079be95e075496c0c7c54ecd5e81fc58620d57681896115155bd84d4df4a0d3aa6c2edd17fbce2f8c464b49d0e4df6e02cb7ad8e5fc9e31195dd22208e6952177c425b2c91fd17c6f12dd7bbf84c223b6ea0d56aa548ba7f03a742e6a1146b1d9a93a18c469e2ccb0ce254a19a5697f275de3f7325ac71ac1e59b0cc3d2431fd114d8bd685cf8b6d44a37e4ef9d8fb75a4dd2637ef339633bb)
(br 204
(pk 8 26 0xd35ce5ec5a0c95173df9e49b3679fa7f8b257745e212193aa33c44d8f4e2e7355de79a7d060b1fe4f12a7391639d2bc4d8e0a78ceebf91dafa39a512559e26db3137c73d484c1dbedb66d36d9bf440ccea6e792d9e83d8e299231ce23e7a2d9b0319ebd239a8ed06433d04447cf0787b450e49e05bfab88e4c5e4a92b0cd53ee9bb7a274527aff761eb3d524ae182ffbf40c8ef67e99e7b3d459a87bcfbf418ec47263615c5edb096c5a89a7792a0f1cea923b0eac2f34262bbecf1910a4495046ab3daffce33ccfa267df9ea2de72880ad0a0caf37131784dea68eeca2bf6a13239d8f69512b5637dbb278abad4f6bf1317bf9742f5485e32bd4e9fa1e75aab3c2f264aad)
(pk 9 24 0x6583d0f7c40f8b169accb2f8d566c70ddba6faa53ed263b339e0dcd45c9b8852a5fbd93b5667a741c04efef21de6447bf1fc987a0508e229a1dafd1f0ee06c73326a51799b891afdec426eaa77669a543f816ddbb499436d95354a7c7acb4e846acd312d3ed786b5576a778849508e9085fd11879682314bb5bb17e7f0fcc865a55cd0c191c2abf8fed432d283619beb5cf93ea35216bfb4ad61ff7e1922c2337f2c60af8afaabc15e23c58a45c37acc8bd0b4d0eed55e62c708fa17fe7f3c7f3d82e3214aad0e137e6f41a5461a2d5c1be7a0cf34a932623b02de9bb00a524aa44aa31f31e8afb64c9373ccf60621f71d0afbafd23932818854eab1fc4e3b419fbb679a68337d07e7f55dea54fd9384c9be8b548ff9e831d255b61961cf9999119f3e5b48f68cbab266797975e7))))
(br 101
(pk 6 11 0x1a53e7b26cb699372d29fe68b55d929f7a3135ee4a7cfaf5ba53e2c774d979131096732be93ee4a7e120e6e1e698f1667d85ba53d6ae7)
(br 166
(pk 8 21 0x679c844af8527b3546c333d8e9b8b75766a8ebd9920e9e1339e67137ed4d2290667bddc95e1c4ccf89ba0c955758a8ccf9f51134445d1bd6eed2bb329b300b793149ef708a1d9912549878e55ec343a7f3ca7d1376b628ae78f3de9f05915ee48f83666f42544afddfb3c16c349e7261f719ccfa78c4677f4fc6bcdbc951ea7d174523fc33fbdda79fb9ef5ba8c57792e73ce34d7cf895453de1289e7f5b66e51c38cf05977882b0cf799cb9c7a08b937a0c9520e7f0d9)
(pk 9 27 0xc7759cb0c24c56d1768d7988741bdf854f02eaddd6e67c4192ab3e151bcd4da89bcaec45715cc405f9a7d07e14ea9b72b37a1c43a54848775d114f9f2e77231a3bd29e87f71b69145b112b136780beb109738ba457bcaeed338f20336739b767f19c9182c47a7e10cf065eb10168f0da9fd6244518c1884a7fba8cdbed4fbad3b1a3afcd46a7b76bdccad114e57788d72391b2bcdc4fd3cc5bb4dc7a267f75888d9ec343b2e9e53f1d3755eb739cacce831fd969547de94f190954fdeefd93743908dfb3b6c4c743be5ee651bba31d794f33d6a9b1ac8e7b17c4d8e174e89d5ae55d254314199c4a894f8aef22bfbc6c02d4f19c5b85ee31a38b3da355d7f22f324f94f6149fd69bb5fb16f46f726cc9f1056ebc93711c17e6308482c77c2da7e19e651cf4efbc05e646446848cec34ff38c53f56d7d9))))))))
(br 155
(br 160
(br 177
(pk 8 25 0x1e4b76d7d0dc85358b36235965d1a0cffb890ce6bead7ee5517a4e9de256613bd199710ea454ad3597d626f3cc71f79d3351e1bd79844e4c5a911fb5eeb53d0341bf10799f34df237a314cb69d5153d0341ddf3fe13a1c092851ded09579467be6ed8cc74c7a7227c788fdb2191eb7598f27193cf316cfce8f886eb64ea3cc45e6f1349edb9665323c86298f3f2d79670a63b35cc793e5de8bf9ee13773f10dce62f2dbf)
(br 87
(pk 6 15 0x126e94907a433318db1c4b798be981733f73dd685bd3148dcf73365226d59d11f2c13290dd5466c4b789f690ce9d5d342b74d57a744c4f936f1ade6557f05cb4f26f4fb1)
(br 186
(pk 8 30 0xf2cd8fefc053be93b75f2d54da5980a25a1d3e82589b7ee7bc191f547ef378577f5529ca762b6469bbdee8316ffe1b311671d1e50e8cf355d31fdf22cf3612c9bdd7e5e419e7ef9d20d3be5997fe62731cc466cb009a63b7e2180bf9a6d79f95d17a9c6cdf7a01784ae4366b1f6ea1d034daeb336a375954a38719bf5af027cf4caeee2101669f79f9a6c43fdbcf769811a6044ed504e5b6dc1aef3dcfd776a97791b9927e77947960bb1269e6aeeb35e045f97c39467e246f17bc2ebf9b49b9ef9b139bcba024fe5b6db3f363acb19a4f074e377cf2c2c34656c7da436609a0c0312c6b7bf3646d1b1f6698e664347cc40243a25167978cdbf90d6623e21bffca74028e0917b491c6cdefb)
(pk 8 29 0xdb0cdfc29552fc42f93fc394ec4f7f785faaeb3780935065f98b09696e6f138872f66d5cc1af709dff61a1db6eb2dc5f3e0dda4b629276a438b1fc71de7d77cde575777457408d8b70bd0617f737e6cd27f139fa6eeb98c53463f9ac1d0131a8d9bc3106ae8e8d629bf18dae61814306b2dadb47966bbe51df63f0fd9acd8be033ed0aaf4ef418a71cde13a1c1c53b6bc73f890be8a71d957fcae9d1d33239afa90a45cc4129f51311b0746e6a9fd9ba331c537e5f5ef358f7e3afc2e519ac0286168954ce94637c7cbf0fe772c659fe12835bbd))))
(br 166
(br 167
(pk 8 20 0x51e50a40529177b83fcbef3df8e5baba655a0e97c1d0bdfd13debf018962d35db2fc524c51d1be946698ebf8fe65a31af1aa4624d06b62cc1d31a351099484cff52f786b0ea4f3c8ff6d9adf977ff4cdd749de0ed13f0251f5b8bfa92cc47c99ce57488dba732cc5312def078f8a3e13a7c5c148ed58ab120f0be3c784cc77f38cfed425c785ff70996e7784fcc27440f3f8bd9)
(pk 9 28 0xbf47ddd569babb1e13acb0cdd5a12f297e6f79a0def1d234ca837bc0487bde37cace3fbce4b1ff74527c8e9afee6bc7802f947ebdf829d7b5945c73e12f959673c7f2a60f47db7de628d0d996e8363ebf69b6cc63de0d9bfdea7c0312557b90f788aa9a652f09ce3c1466efca4db8f2fc3a0f358258e8d6121ad8a0c1d3347b4229b2b48f0e97e1e5afbfd72da6aa2cc8aedf6f24d23cbfde613cb11e67d1a632fc08fba712358ba559f31f0eee3f8fcca24335a21489dd0e5514a0d1eb78e1986f9f711b757d654aef71aecbdeb59462f5f46b7b86e65452be8fc3de794f762574f2c3d78f7d114947745c7f7b86cc1d1687b1fcad79f6172586a3aa37e1a9ac52298e75f5af0bb763c51625add09a928c624b5b1b63712da56b59f613afa1731f9024c45e0213d1f38368b73ca14de1cfef47cf962336ccc6711e3a39ce654d9a7fab772647bce9baa42efde96d94ae623106a3cfc4c5e47cd7e64de0742e1384e52bfba9c620433fe9991354b1a27d1354c7de553099e56e2dd742fb2bdef351964d6f4cab33be6535873358ea227ee13ad1b))
(br 169
(br 119
(pk 7 17 0x3d89ae9b0aa46a5ef966c2401d31d428d45ee366d06e469b1b7831c375810cd6cef8d72831d3d13c9ed84a7e690a2612875a29ea7cac596ab66c9b98aacd4b552049bee7185da605f29bcd40b7ee6e546a2f669bd868f53c25fab7)
(br 115
(pk 8 25 0xd7f3720f7eb8d9b0dc423cf5d1f5fca2725e3f76c6d03ef446bbc39a163e2e10f6c4287c230dc9ac355aa27bb1ca078d66ac611569f819a066b28e50f28b9264791f45c624a753ca7f97b05fa29de173da066b9603cbd1a48aa95ca9a77a1d97aa1487729cb6523a14fec15eed08e70786ef90b8cd86cdb3c4cf6d57bea42198e1da6cdbf4239c9acfeffb4cd58285c14db50e5d5e9f27323a8b0efbae7be11fe344316b351a25af4e5829abfe6b2edaa2d05e06c21b487ef21cfc0bba72fbe71e7edeb286e52b684494586f62d23dddaadb9c8b689ec272cd3e31d)
(pk 9 25 0x818a303d7a14ffa345563624d215bc938bb3601770bcdf7a53eab2a1c58d7ad565e9881bcdc55c2fca3f1b6cbf287130ba44025e55cfcedb2c730e91b58d7ee0de2f95fe40332b8e7bdb79c4d96171f3b69df3143bdaf0ba778fdfa27e6686445235c78d60cf3178c72249ca6a417b1fe47ba9078ffde17a718ead6b2b85dca8d67b6123e6e40f2b2dd65a9f477d523cfc04de8314af5c6fd1d0c28e331d0a47e7ba2771dc1ea23ff7b2c3381aa41cddf1c7143f9099ee9c5f71ddcaff2a6d063363e7b668e70144f79614ddaf48b4d1a35d9b5b804e7f3337d679d363cc39e44959ad393bf067b10dcc74f9fd1a1916de58ee1bef4776acd3da35d6a71d1797ba68197794803f8add0c3683b8ea6d06f7bdde9df669edfb44d7ecfe3cb5b6e9179b6c7be3cc6fdf94ef8ffeecb131f99645d31486eb4f9107f27b138ff38059919d961360d00d6852bd5069e42df95f403132f0ce2ff38e6f6fdca1681ef3bd3ef6ec31ce0dd1f1681075fcc371669efcf19804fbdb0ef46faab3df189)))
(br 178
(br 162
(pk 8 22 0x1e369ecb30bbe2a7179bdb6744c616b28e2c69e6353e68a798d566fcd85087793d9557a85a78ef956178b5c89695f94fb2ccde175ce0bf2fe824c6318bf5863c2e57e9bdd7991d6b4e35d16a1fde2d1fbf4c6aea3c8e7b2cc2f843f53d95465cecc9235742e851ce7b2cd4f9b3dc335a5b6d93a4c9b9559ba3188b90b997ea9c5a5e8f37ee885f767955c69d2d8bc5f0bbdea32bb9594ec4defd616a1f9ef0c6c9c67d684e2f42bf4d4162cedccda3698a3ecfdcaecf17c27ff5f4aa7bcea9d7a43fbc2faa5388521cd43)
(pk 9 29 0x38a18beb5a44dd3b8f63f2fa8d87c6c4c7b23babac71f95d9afe8f0e81751b151178c74e8f0da7721b42aebdc3a4b18922fe5b0187e624c9f6eb7817c70daf7478999b77d518b505f13c1886942661f8ac944a221776696e7b1ddc5997f41f184b13bdc874340c6feb619867126e43cc9af5dd863f2a75595659ecd35471ee4c4e7346abacf078cc5f47d484cfd96cfc5a5677095e8e68d8eb2db075fc1bb55a30d0c213751ec37e9cc4a8cae871d6532bd8fd7acd35145fccf773d8961743e384dc7aa3300fde5380328d6cc466fec363e6a8f17c7712c5c7bb938afa4cd5539091ad73b8e8fcdb126f2a81d3121bf8723a0effcde4c8f8c772db23e6638d75671bd7d09d8f1e63890997c2f3ea307a15d68d720195d7a6db1574b309e18724dc5673de3d3bc3966db7506d38e71c5f0b8aebfe84d427cc357b8be8d5a5b00da18304dc51e333159c5ea300fdf5613e4f83dca34032efab092aaf46613f7b2ad0fb2ef75885b6857ed5b544b4386d4685db9265859e551cb193ede37abbb91cf68190e7412c4e12091720cccde1f671d929f45cad8896331b9e722f785766d36a3c5df0312ff954426337a15ddaa73e7))
(pk 8 28 0x144a2fb0869f65bbb3d3732c0946cb1b47e65eac79bca23728d9e9ba9c0544b66f0dc664ca97bef72d9b3117c672db6d9e553786e332a4984dc5a12385efac735c05aaf6ab10c777137988cd0fac71671edd67a8b504b6a4753809d6e394776e866054f6aa14deabcd47f95d7d659d1df34dd35b251946d515e48d4f2dc4caac7398ce71669f8b91dca39f09651ad0a6f7bc77623bee95dd62591f3d96eabe31463c8f39512db3cd42474aa1b9bdef36dc4dbcd0863a662368911bccdeb5a8f8cf79a9cce8e39df353998f1f4aa6f0dd5d0da43dd1c8559f378ea4e2ff19aaf09311acaba32da45ef47b2b75449ad)))))
(br 119
(br 122
(pk 8 29 0x95b9662f032292d2ba06bd1260b118f118b9f2a6ecefccf53d3cf4ccaccb4e14c153b4c7a7db32c7f95813bb26b4cb69786e578b42506633e60bc8bf2f4bc429f42b7ed85cacb6cd3057fca724fe3876f203bf4985da75a9df6d262853cb1f5eacd3ce5667ca5ce61ed26abab28d2c9798fbf609eb04c9c2e70b9fc4ee88402afcb6665f325b8ffa672bcd53c7a9f3ca17b30caad36e3262c7f36580eff73296eeb2fca49a61ed5e8f4ebd34f896c8ca78309b95946a14758bd6b236fda9d89e54f9b8f25a04de6addbb129f1782c0be7c2569e5bc137206f051e5a8363f683224fe39699783617e9b13cdbc57698524d962f63a8b8c199dfbf1ba3fa9cf21778499cf984e06698d17453aba68e67db763fb81)
(br 112
(pk 9 28 0x38cc43f84f8c4932bf1da34d0c391a6f3d1877436ab7a9a81ef1e1a57a0c0b10aec7dc74ab0d86207cd06852dcde33a6ec33e63e629f7aaae9c2f90d687ba4026f6165c3d17a7a017f1f666ab2f732a72d438e83a192d2dafcecbfbe8ffb6f779cba938325e352905ff479e8b13789673e3558cc5e664646f79a0d3f3a1997ca3525a3f90c1ea786c32ed79c4b4e85c7a1ff4c36c8c2ef399eff1bf6dee10317e36d95c29f56ece36a01b2b619f155bdefc17cf83d22291fcbe1b7bb6d7ef3c9c46843fa1ef5b0acad528716eef8cdfe36353b49d069d21aef1a9fc8d3d7ba7ca2c4fd93987d61b612dc677a999058fe32fb257bf53700e196e33b09a9d7992629cf42edb55bdc32f3d9dc4292fd8e59c69b8773e1c74cbd0e6217a7ca7b1ebb213aa273189dad2ddeafe6a4fd3874630ea7bdc622f354ef18999e70231f7611ff6e619f47b873ac3b6202c2874faf70edf93274f4f70bc168d16edc0402d252b53a3682b7f8662e028b746c3806bf08a64d26a5ba896aff2cd3350b8ccfe318704dae547f07e965f1b9)
(br 96
(pk 8 28 0x4197ec426095a333d9f73f859953808babd7180b373e51dd681883dfb0ba2444028ef95e5fe085ac22208895766a88ecc93a7cc503767373ffbb1c5d7193795e873de34eb53bb704514dc0ab9c67f11c8c4dd7ec51ab2ddb1dfaa7a14112644825e19f26f277ab35443c93988d68849d85de6a0f63df8d5c8a45af71b177b148820ab52740dafde081bf3a82f185dfb77f11d825a35311b42bdcba75a076d0983d8e7384cca14440ef895718bddfaed5acb503022e740c81fbcff994e53a4ec4b9dfa7f654ddad6fd8c129dcad8995bf377eafd12dfe6742ac8853e3b2f)
(pk 9 25 0x6184d0d27536258cd96dd3fa3c8fd25f9db44e57565388982b4e4aece54e51796263e5b52ad1e1b106b7424efec5a51e9d12cbd33148a2c4237e135a72b72cb6b371e5373b137f38188a134f189c85f7598211fd30678f9bff13cb13069b18b912cc1bde3343273751e5e7ead11d4f0338cf24d2b8f466bdd240c8345ebcf8ce3a73fc122fcb28294145e5a4565875fc7fd24d3bd31fc7ffd1fd69a73be089fe7ee5a744c84639a78202844bf8f65b55e9670615c8ea2ae96c889b0c5e831cacc45fcc769d19066f33d268a4222f4e865d86ae86556c7de67b7a3aff4323cb118e1a062f7214974b42596c747833d30c89aa544e3f34af3090a74c48e1dd7447eac473d7f4189f795b0c8ff3130de99f186c453d1de73fb49323fd1eae9f19a0ccc9096b1ca2cd63b74b33dbcf0320f2c57d327cbf3faba4f693cea53a5a4d46d585de1f7))))
(br 115
(br 171
(br 99
(pk 8 26 0x12d53712d033f80a71310a47163e6f7a44656de3f7e18f67414f7aa5b7a84db6dec8dd62856ab0c8e25b2319b32f78857f3bca987189032d02c8a2d13d7121340ea4c666f54f36a09fd428c5dcd65f9fd971ce35a60843360bcb6d0eeeca8191f6686af3ba95e2cdbabff501ed6ac05b18eef5d561bd8c471bf3e72888536934e7b6d56071ad13133e77944efbb1441e4f09d485f473492f2cccb098dfa599975e516a62653151a732f54cb05824446c7932a91f91ffd48ec30d93bda8efaa1fc3c4ec9ab0e353de5b9)
(br 64
(pk 8 30 0x32c17fa077e7f65bd4284fbd7b52381d4f1ae1b75f23b8ed0a81bb48fb2c53596191c0e8760e16d9fd1ac281bb565cad4f12c81fcb32e287428459647c536181d576d108d57e721a9ed384384b24d9665e0b188f9457e7c5ef6ec53477b8a446b3faadeacb2ce176966348e9f18febb182cd73cd96b38f84d7eee7f1dd96d31ac66f7a4f6181c8fba115e89334fc6a6091f1db3537515f97f993b982f25f9f967f7935ead1aeb4c3bf04d165aaf3623e1c4469d0aab02ca7bc85f5fad7a8d72cfb30e0b36fd1b)
(pk 9 28 0x32363799ec9a5b3091dd6dc260cf8fba70c276fbcd8fbd54394f66436d2f7916b44b21584b6fc574df0532f545b918aeff941b60afd84fc04b5c115c2eee45c11fea96bc053fa344b3111424e34ef7eb9da7f4fe461e6723dd76a1dcb30cf360a7ddacbd39b43984bfd27642b2cccafcc54ed729ae6be11105f89d765c103e9146b30736b4bf393f0fc24dfb39c22cd9146c9f2bb0c6b0ba1cf8ad654cb663d7c9fc4b32e713beabc8b59b538a4b6648d99237552799751799c8961142a06870ff04cad4c1473058cdd61d70e76364713e46b61bd4ccbfb487401efcd6cabe8fdd9ad6dba7d82473d2df30ed83da0a5ae599e5f9acb6db8a46665cef3166f230f4bf570bad70e15cc75d9bb232ee4722cf2f4c33f4e59c9535128b2da8cd645a72ab3f05c6e609ef17f91e9dacb7e2bc38446c3480b961b66cc177f31fedd96da6337bcfe2451d25a1b8f5f212870f5f3e677a9bd)))
(br 167
(br 162
(pk 8 25 0x7be651f4fa77c739666beba66de40e49f4f0bc4d5da73d91f28163ca896bdc117c527b7ecfcd2073db18a247d65facca4f53e966c6466cfbd27e26353ccdbc8fd5d3e293c6365a723ee83da3cdf79cf664322f2ff6faa1f853d25a5b721f74e5ab7559aa635fb519748525f4537a72ab7b8b38f3b62d5d96ccf265cccadc29fe91f869d2799e72c2279b1f99e6a7b1354aff54d7889948bd5470bc16617eaba20aa7816d5219aadf5)
(br 169
(pk 9 29 0x4534b2914739aa1cbc646872ef47daafd6dd14b75361167b371e6b0bc65d7a93b2a5888a0bcf8a29acd36ef26448256d31e73352384553da1be549af6d3408473a3e1b63c5312cfe4735477b3d5cdbaa677916170d7a4ff2786b1f1f30f0bc696b9792331887cc2e3f26a4f76b3617b4c3cba31f2f1bbecd9ee3c8647d39ad1328a0a2f291fb07d49a81d7d0d79e6fde8a2cae98761e3f1363cb134e5fb5e87b0f7c418f9e9b3fdd0ee4cf2d1be7bb9b932b5239f607bd81c863514d103cd4f66fde8cab6a40737c4d46fa35818a1066ea421a2ca2dcbca4c68500c7fee73cb0bd7fe085bc79958243bc4b4e45f0794ac2926d13d85251134d28b9399ec509aa269be285118a265698ffa0d3d9be73be995848f14876c1653123de537079532191c47f4bb48f7b130ee88aef79df7895d2d52b5ee0dd7ecf33dd89e4b726fae1bf65dab95df32ddfaedbc4b48a1287057d0508f9764de459e23b7ce41e7abd9ac655a429f1bd29f36c21f96fae7b1825a45613126c7a1ce4f6ee5d0d71fcec7e8f86d2648a29a2cddf78afa60d722f83c8f5056f8491e9acf0a123c285ccc1a4d1fb2d11f123fd5ecc8c6b8735fb43849dcbb991d)
(pk 9 23 0x722ccae8c9fcff8f23dbec1548df16e9ab43fcba59c5a4c323d3f966dd7c4029c9fcc5baf79ac26298a108f97447d342225a2c7bb61be6b731be3598defed1fdeaf62d7a9a4a42e61726eb77964986b07195ceec073d0d66b8e7de50bf8b42912c25d0e75c5d5b169c9dd4e762d0b7c27914c781c6fb94d0b3f5391eaf1c130b1b55a807b9731cb98f5a48b9a3e87e92450d65b62607ad8be2d9226225e9dd11e01fab6c4b7bfb309839ae2f853226b35c59ca7d5ef4dcc4285b7521cedcdd5b0891f766a97f177ca5527b1ab92dd10fe14dcb3f4afa7b2d8b7748623ea2733d8e72d911c7af4b75589b7c911fda8efea5b17fa0608ee8ee8fa778cbe62477a25398dcac6bae0e7aea88feedd9c9e37da5527f2d8c979651eab1fa065debbe21652d16caf0ef4594532d0ae8eb5ca4996c777f03b4e873167a9ed7bf47eb2cad72d8b8ef2799442f63b98d660ec775431acdafa848dddaa323b9ec2e6a3f5eb55566fb947)))
(br 179
(br 162
(pk 7 23 0xa7875bb1bccccc2935bf6538a34faf2dcbd82f73cd54a72dff41142aa6328962652dd5c11c229fd7365166de426f4fa27e108c13f7eb2e68b7dfb197360fa6ab45ac2fd0882c87173edb6e8f5f4e2174efd517a73aab2c121cfc2e6a9e47e9deae96efd865d8c852f313ed82aed39a63ff7873a8f98f2b70902e0bc2617c9be1b40b6930ad4dd9aa39b19)
(br 169
(pk 7 20 0x46eb8bc5db6cbc2f359a8936f766521206ddfb91e2f85214dbf75de553289c38e37a53e09b617726db29b635c78457afe46f6826c4737734344a20e7ab9288c84d86e21ace639d2fdbf4e413cd8bc64608ed7595a47f1e1ee3d875223e8b4ed87181b7c72d47bf9f31a82f44d754cf6cc864edd5f79f214d18b)
(pk 9 29 0x34b04e2f27f65478bfdbaf91528f02ebea1d224dc7e452358062991e3886491ad62126b2cafec33991ec3d20ef22fb54c71111e586e40e693c8f2d2eed4a923f4867d70801eeb281d676dce2727fa2691864ddaf954201bdef503e85279b966cf3d7079aced2a63c48e30e137f01764d76a0cc5e15a54872b424df618cf48f373eaed0cdfc35e89bf9b6196b88b4777382079c9c53e39db34e0e3e54b4b18e41971d528b3681847283fc715ae41af4a3688efba37d94e2aebdecdb77327f09becff88a06918e4b32a6a20f3f9bedd093896b51389683cd61cb766fc8e516ad8446d0d09fe441bedd49550e337bda7e409359be8196b6c2750b6e6ef6508806521aef4736437dcb52f0e24cb6a23a32db37d7a818be172cd4f4781f47a613cd6a06854ef8331e59a8b5eee2dfe5863b96d743f1ebf9f25e2d6a59dd29e47d38d6fb1f7aa66cf2a38ee149fdb63597bdec37b)))
(br 169
(pk 8 24 0x14e266b39a2c4b66df2f57710c6513cf993d9a0f04dde891ef9ca19933359f113516a15da93c8869c13518f218bb1ebbaf516f795cd51a5fe7c8d53bc7b6d7a0189b7efa1be6bd254c1ade41c1bee26651cd14c5daf45fef30d9a2ca3b6f95a08627372d1ac43bbf22bd6dc368b57a4d14c8e43157341996e128ef667068a6aeed6dd0e10e368999f33344e6e5e93676136a3ed1e19b55e9eb95447e7b6a867990cfbc7bda9ecf443389ac58e9e6db0dc2e89e54c0e7b133e63cc431cd5a35a444b09954e69b4dbd2db81cf61e66a3da4a66d9b6ee3f17648f989988ecdbb7c0ecb44a2911d36c7655d5355ab9)
(pk 8 32 0x16977c75f2551be665b5aae8d6f5651524339d71df371e2106774db7316f4f18b2d394f2784c88d5d5df5ac12f3a45ad202da5cabad7b3639a7cdc7134ee96c7789bb4ad110395d7b0b7773d18c08e9336b859aa27b83c9126d3312c728f350f1ced91bee6d8e66fa103fb4e66f8b41c0727862d7a06e3597fd5838a9da7e6b23f6465b55d2a58d6fba53fa9531e7cad847af50eda852ef2db5e3b773283b1e4cf56aab6a9ed1c69a1425840b0a11c878a7f5c5a2262aea4f1c56b0c6a54e93cdd19dae6d2a4984c3c5af1c81f4873eee6eb18e46b477989f647f540e66b6c29a3edd54a884749a6d25ba6e0590c1912112db22d6868e47952e27212ccb54b41f7a6a1359393ec0e38889a91eac47b896cf5ab7b1c81f54e12cd9ec7b6ab108e52f)))))
(br 167
(br 99
(br 136
(pk 8 24 0x1689c79bfefd4491a3e37df6658ef3df648f37dfca2510cac6998dfb7c5b599962bc0efdd22d1686576719b267f4319432b1d973fa995fa673cd44b7655764f3363edbe66dfc2245438ed15e93ddc3fe9a731b54f7001bce271fde139d31c273adf09b1506852d332fbda9ef091efd0823f73f74cd0de96cd7ea9efb23ed893a22f3b8cc79503c0fbf0461171b3d3ee4cf0a566136f91f7e47bf802777d895ce97ed27e25a33bd4bfca14cbae4bf63169fd7ebe9a98cee7223e47cdd0ef3539f163e433503442e99f3faa09e5e391)
(pk 9 24 0x17e511ccc63c2fafda9a77a26dd4dc9bd38775d0e6fd440bd8d3f50db74febd7e908bf72dd633de048ed3732b7ee56c16a47dec429f7e98e51ef7698b040b12ce5edfac3640388a3bbf575ed676e9889acea97eb723f487eeb9dc0b4dfde3b9ef177f74bed7845524dd2022423fef47d48aa5e61162139de1314d5e3548d131c9673c634fbc624d68f5c175b54656fdf65fc7826af2cd6b09d937c5f5391e8f86cb4042df78089afdee13a937f49ae8f5491dd6a735b381efe37c1e4afbf73566bde6323d8eb47de6b701314fbb9ef37141a763fb0404f5ff7f4e023294dd3f846defc766234f966f26bb339536f571e0cde95db2608bf7f60aae3cc12f983c66b8bf64cf72079e5aeb68396d3bb9e90ef7f0318f82d7488ef45372c936653a1b3dbac047f8f218aee97334b7f746553ed7a6e8199d993c89afca27794f7122339cd874bb98bac040f72a937c369d3dcc5da8f39a6ec25cf7ebd655a0914d89613ed647dadaf3a7ca72f73dcb9c8469cbaf3c944ec8617c4daf539afa2bf218675d5655966f605bd171aace74e5fbce0b1f1db0b325aee085af820bf519f7e6783b6d8fab9b))
(br 64
(pk 8 24 0xbf7874366591eb6537296bcf2019f6fd34b18d98edf1686fadf59d10cb314dc607138b3ac511b1da7075fcc3222f5874a77c7ef514c86a766efc3f866ba7adea397eab53b53b89155a69a457feb93099fb25fb0f05c7e03459a4ef9e26e6de73742e3f1d9abf84c27a67ca2d27f48b7ccd9fd661d64f36693fdd99f9b3f8828e729e0687776b9aec4666c5cc3a69bac84cecc7de5ba1b23bd4059f8c99932b57fb1e2db4edd039ef5a1ce5f9fe9698bf572f8d2776ddfd599efff687e8e6a1dd4f7f3a336a74ec79f8aa486f53cb740b238c94e6bd7764575f9e4cfd0a0dd60febbb2f3a743c79bb44c273eb1f481fefe31ddae9a69719f679239a93c4173efdc1)
(br 71
(pk 9 28 0x1359edd2fcfcb4055d5ccf9b5ea680a45525fbb968b51ccf1916b997ebd6ef1ff6c1dfa0a2f535bb699dde45fdece8e97a9d014525f3360f1db2e2699e256dd865a45f686f53205c637ba78c1a4a5f63b3e0399b1b239fc987d8ba0723b1cddeab0d932028eb8d3a831379fb4a70fbcdbb47f9e23c0cd2c7e6e76b53ce7619e5799b5afd3b4d5a1dd8054199f7e637a6ec090315c0a9d4f790a46b162ff19a67f9fca654cd85f3fde2695c32175763f6ecd7fb4d3ebde4ca2d3fee04d8e73516dbddff2fabba4f7cd988c22e136a351b014b315c9975bfe02a2c036bb1137ddef79d3a473387f2bcf6655d61b5491d3af7ab768d39ea72d2788ffdcf263e9bb44d4735276ac1bf38c517c7ea6900e6e7cd719c104ead6704eaf4966192acfda66be6dbb0af7e07638fdb3c5cbf7b9ac45bcbf978b7626bcacedf2742e3b5dde7c4dde836db07b4608b9a9829966dbb0d7da3560e783a115af526dd3911e53a1e664f2d31daacfef5f390e0289a52f38ff4f17e8160f7bda6c10898ffc7f43a1f4996dc226ac7246fd16cf2e8f20ce0cf8f7afdf1265ff4e9be62cfbd8f)
(pk 9 28 0x16d93c93e1da7e789157e47fbd4e3773c7296ac84c3b5a3b8c8b776aeeff1e78d6708bbb7bc79c116cdc22d71d8f39405d7749db9b26eb23f6bc991f1ae95dcdfb85fdee953cd7a9e7bcd816eb207da2cde48fdd8fba70d983b8f7719fbfc2e7c5d69f5e9e5bb6966daf97d70a5791f9915c7e5a63ab32ace65abcb66cc816c15361753e0931d1ce7308806616f96606e5085d06b6a9045fcdd9bb5f4a4f3daac0e8ff4b74f6ab71b760e399ec0b536db5581c5f3fabfc0efacea88ca7302cf607c2d2a2c11b32c8161b1fa38cab53aa6c8e43513daada65b341a060dd3df8d36ec73bf55da6e93cdf2696ce50a9b5faad64c617514e91da8b3772b99c3f6bc175fa7c791bbc3cfc93f765eafc09bba722cecbf7b1bb8f773057a7b47bcedd01cd9a51e0ebb899a8edbb7efa8046708a7b9966d7b748722a7d6d7bbb57a110a1d229eae9aad20d2b9ecd34e76afc0e5337471f))))
(br 162
(pk 8 23 0x29e7932e9559e6b4f302059f3fa2f102cb96ccb704d68fc45cfc5a60e58b35ede011fb2e10b74b5e7cddf3f1536ab3891d3a7b49cd4443f65f51f2b47e66d13109aa6ab3e205b5e03d65ebcdf15a7b4778097b2786757668166be9cb700bad9444657e80d1b73b0817aedeb823b17acb8e7e0116f2b62307cce24e8165d577e5ad97de0bf5bb32ab1bf9bde8330cf98bd4fb3769ecaa72a68d3d94566039b)
(br 187
(pk 9 24 0xb58975ae01ab5a07054f1da6e1379b7e8b583849a75eb8fc6ed6a7d79667cc2a6dd8ce7ab1f99db8457cc945e5f60cfe6798172b5394f9930bce51fc636efacc21fe080a3345e5573986f97a9abd86b975e608c46331c68eed16d73f8c47bfc3dbcaa4e66375d59473631196ee8fb3ce90ebedf33cb5e5786f7de645addaa4537bc7f3ef1c663ef49e799239e77e8b44635d799b61f520cecc128b7488ca99f10171198a67323aac713780982f2cc8cda967f5305698749a75e997716b0d9308d4675386bea9f66acc072bdceaecbaff6335d6cceb6f32e37d92bb79818d7983e6ee5a256665ea31f355973b51ad366be6e2d99af71dd8fb3fc291aadca31f31f3536de17cc11bb1c66459f27cf2d78ff7e80ac2c32e74dcb4c597de199880b033d5ba7ae3edd9d7566ea3e02bf61bd9030f34ed2c4b6c979ead275ad3325ff5a8b5ed25d0b7af04f2759afa56aecc6fb307f472bc145a6e5ceb2d79f7847cf995daff04b9cfdcc82c5a61f33f079db5f117f045a1bb88cc5fed789df71b58ff35fef458de6a2ed11be0629f05036943aadaf2d5ceeeb7)
(br 192
(pk 7 25 0xbc776a93b3582dfa3e81e75bb2ccfecdaa54f1ab04305dd67cf49e7c48ea9b591f31fc823647e63e2f667285f440f11fe4f8b2f58473fbb8ffea47d65bc6a1ddabc9bd7d23e0732bf91d4774bfc30be4759d86b26dcf8ace2fe14ef96683378cc0ea2cd3d5ac0c9f6ed036e81)
(br 197
(pk 9 23 0xe693785c8e40c5f7716ed7e42f97f99e1754c1702ef8a063f149bcd387f2d7c88cc3547f5040e7d078fce08448e6f01148cc7f95355b0e747cb8875161abecb6f919b5e79bb8fcf2b2c595fc9f7c98b5e6a7f7aaca063fe548a34bc1981733f9baeef9f14891f40d9b59c2fdd014e9bcdd71619f38fd127789f8b07776cafe3f1afab4d06331487efcc7ecd6d96d0fafe73378cd8f9c5a563703db7228cd4db6cd4c50fb823f8fe3e99635228723ad1b787d0d628e3e7ce9f33fde81f789a57891c5366a4ea21fdb72997d54ea237617e91d27a9d995af17aa3e8be39ce6ab7101cbda2cb9b123223871ab09c4c1a2f553640f285d3af08a6022ecf3a638adc65d150e49c4460f98fd4534c7cf30fbd173e4dfecb8fcf238bec5f1a6194749973cdbdd67732e166945a6f25b9c556f523ebc76629bdbb061c6b2fa2ff66d1abc488dfc777d98303f33d5037ee5091a881ca2e6f966f6f06609df3c512eaacb703bf48a79a7198edf84dad27f5b846abd6bb36472da75dc8a5f8ee1e7dadccd916887f0dcb35b5a61e3fcfa61058b5cc2ecd03d738335bea512d7aabfc176a6108c8e0530c39a75fef)
(pk 5 14 0x1e6336917c5b1a7db5e17335536daad860740c7f3137d1))))))))))))
(br 146
(br 154
(br 127
(br 167
(pk 7 20 0xfd814ae3947a6c90ecbe1d89c38bc1d83e3de6ee1d84a4436e9a245f4c379889a1e4b75d63b17dec8f3bd18eebbc2f536bd6bdd66a728519c8ea77d946612fd4ca320defdc9f3d798ff37c2ed7a757881e0317d0e76142654cea0aa6c54d1fb9ca7c397b2fca2d759ed0e2f63)
(pk 9 33 0x17e4a5f9795c9ac7156c9c8e644c659c549753f245501476a486a85ff17faf11796cdbb88e7422912ce9d872a3b748a770c6f9ceff6384a729dcd518b28ca3bf29812e53451d4afc529d2fca70e511ca776f64996728b1d6495af79aba6304f6ec33e27657488d61114c751c9f252b934c6873d2fc7a08de67d9440f4aca5a13710dc36b0c8e08cb63d3b69a8dee5f116a972290dd8e29896fcbf9d00c8f2f9af51a38eec654d11525fdd171ce08b8f5eb28923bb55da8c8bf737e49f8a14b31eb53055265751899737e6f96d3e07ad239d81ea25e334eda12cd8ef723a1c5ea3636993a0f0bd91ced41729ed4ca94e9291ce54eee6ed912e3e4d22d3191258f9aa7acef36183c2e3d08a8cb663615381f5ec0eb93d95dda29955462fafc0f46895b7f7628ba7bbd94947e63d9fe51b19a88772d33dd557e7a37e7c25f7625ffbcf798dee1bd907a73eecd8b0b8051d6a72ba547b2c9354f11fed32c8891d7e24d4cee321483a97ec9af48f17ad8957ba137f974a701994f41d9d32a3e1ca9bc44a59dcc278643df864739be292385d7896dc84a759ead42b5edd5391d94a78733464b764c2a77b3bcf))
(br 119
(pk 9 24 0x5af38ec574a6ba689704f31209c704bd80f93b1c9466e4313366cbc6f399f16a38c32bc9191c89b3594d65288bc0fbf36e8e76336764dae89dbf26ace6a3d7b9be7d1cbd9065f2cafc165f91e3c31bf76b2bec1ead632492aba7dacd38123fe49899a6a66ce81f251e765985f64a39b7bf9c11dc8bd66498d4e5de7d8c9303d273ac166d6426dbcf98a4f2cc27a128f9d1ef71a97e4cb379c5c962c5fe6cc61b486c7618651e7bdd314a6c33d6084d6ace139213aec263748a4f0784bdc1df9b5317e505a91b53299acac4c88d1a87619f77e665240f3dce8b80b025e73a474a7ba78635acc9acf10c7cc8b49b1b1f14c1394c77b1090d861753f745a49cb9b1940b495e86e436d98e92a9e1298af47422f89c48b1cf9a87199ed27b91647b2679b95e9ef13cfb21b04b3c91ef2b566ccca510d3f19a9afc92034e8244d7e1ef711d3a7a44f0ef5d8c0f719291d1efb1f68af618ceca4a6f35c3e9c17e2d749f51e2d6f5f9ce2c6f7bcb)
(br 115
(pk 9 31 0xd4332653afd281e532398fdf43dc12fd8445adc5323ea63a08e18be8749b341fe63593c13128b0eafde610a3bb811cd6b896c332edfb646f323bd8d4221d3d83cbe09a39283d162e6bb34ca77c22f5b1688f961c6a6bd4e4cee1721b367bdd10c4ea417b42489ada8257e097b2da88d71e1d6dccb0e4fd497f9b04df63254de9efb26e8cf8c79c4e08d7057da731181f5b66730d9b1f7bd7a5bb95aba2966a9e770ea2c5f5f8664f0d6b435a3924cd14d860fbf1fe17d391cb3877097ab56528f3c79e77771b0d654f09ad23af5823fd4c7bd698b8d16356a6e3b2be928ca628d7fd7d66c4c66dd14c8e6bbf2a4ecb219e5871651f04f73c1d1ba6b4e8afaecaee4848b43c292d2396ef43b0eadc5ab316ea6352f1f138cc4f78b12c5214dfb535e8e5b6465b5692b365fc938f5327dc39457729956d3c2daec1e0b03fca4f88b3d78f1799fe75ac5f7197e23b1267332ad9b7d4ced53afd864f19e94b76b8797e19dd23c3a9139c5bb91e1aefc86d4cb44dbfd9b01627670cb0c5fa9cb)
(br 188
(pk 0 0 0x0)
(br 186
(pk 7 23 0x3da39a9e61e5a6fb753a69a69bc5d8797b0f386496edd4ebb82ecb6479c3c8e9189e59d4c5b8ecb339c57f7548b9daf664df6e96ea9799f8de62d32f1213b3c5bfc49beaecb553ef1ecdf7bc7b3f134bb02767126a5b4ebde7276591705f050f3e09b2474aef7769a8ca89dd05e1c916f8274d8ea6c7ea9bf)
(pk 9 32 0x13a5318fd9d278e714f1d9e06e4d1c221dc9b3fce1aebccb929dc993322fdc35330ddec9de1e6dea4263dd3b95af513c67ba1666f3dbcc9a9e0f54b770c47128976b941e658b34ef402e6cdf221ae7928539d198bcdea9c101beddbfc524c660f67ad19734cfc7de6c1268a42ec301ddbe3ad693d829d6a69ee8669d5a6389729b0dbb9b05c9f72935bfc999634712d238fcd36a223538f9efc6085cdf6a1d399288eee71de8fc477fe32427526ff9d32d3679dfb36679dc646acb97ba99c6de5b93a3b0cafd9b1ed3ac37bd299b0f0bfc65b549e7265e0779ee31360a9d6772b3997395fe255d8847e3d66d52c353d7d0eee9b71373c73c10befdc63d239a96c124ccda497d686dc172d258b4199fe733b7f984de5b8bc7f8145d891bfa6379fb0bc7ec2ec40b91cb4cfef3de6fc4f5f49d6137bcf055d8a7a4edc7ef28f6ce5848e791c86c31994a746b389969dbf55e259825f1e96c4c2752130b9ab233d80a65e2b5cb62f88ea9f766a0c4b4f8cd5d8fc7b94176ff6bb7caab30e33c67695edf5e5bb525d4f46a2bd508066f9ed5d1d32d677733d6bfe678dce64a2a79a37d9e27228b179b771d498f9be267b59c3c26662390cd675e712191eb9))))))
(br 157
(br 127
(pk 8 26 0xb3a5633346546bf18f2c7367ad3325b7718d9ef24889c63c5876a693b420f490279f3ca0d845f275bd372a85f6d8ddf9191ce072536d1d5c02a8283cb72c59ad891ca72ccc3b5329e2aebccbb2a4e922acfbde2cf4c8b0f00a9fed11dc96c59c3a348bd4f3c081e4f122cc65b5e2aaf791f3c5d7fe27da828c6df7bda9e78e8353ab62f40b162de522cbacaa1c52e2b2b28f2c714ebff3e6543a8e4e21de8b00c52e2792db42574fb2afc5c238df39d7ed4d274f96f3dc93b7d1e54ec2eb6a64732eca31c38ba5b2ba7ec93e273b04ea0a9f629bd651adfeca9cd462b0f302bb57e796345a0c63b2cabe8a5270b5edc598f423880ab807a3cab2ca31584fee23bdcf78d59ce60f227b367d4ea9378ce2392afddcbd61cb36c8bf72dc904e7937bdf0eb2a34d)
(br 119
(pk 9 22 0x253045b964a927217475f83c5be6a208e05af3e014a2560bdf8b321135aeb7128e4df3e19b10cb1b144b833a654e98da85d91e2d317f3a1e7665fb80e9f3049a8e3b379a92c9c5a8b09d8b6ae45b9452330cc560acbe2d3f60c8b88f961c9d9919acc4ddf71489a3a19b19befc99ee170b4ed03ee3b3529dbd8a65eb6b9369857a9978896ecd16722baddee54225c88db7514708e4babfe1f54d9e68b305ce95897bd438563a17e778ec0bc59aa1d82c14b73a148c689ecd6a9d768e74c92970dcc6341afcc3cd3004bed7621b9119a9358a313b0d7da6fdc935d8c3b17d6e87134730f1a652dc070529c31f3c131a4a1d97defcb2eb39438568d4291beea729f97531fb17cb754226db9cb2eaed1a4a26cfa9cc11b8ce017269b249fe17d8a1c2fa153fd989ac18b6fe3)
(br 120
(pk 7 22 0x996c8e296daba436eb5ea735f8ca971bfe6fb2a3360a1dda5ba2608c9c61e43df8b7962d98263faeb41c5b6bb9965ff1d9bef7575dacb536db6a0b7e3b2913989afd963f575823b8ba34e98267)
(br 115
(pk 9 31 0x253deb4dbf18a44b1365852df38f6ccdc332eba771ccbecf33fdc52e3135a6de883cb6873dfb564260df3eced79ecc1a729f6c15bb9b6b31671c9e38b3d2853d68bb715f527b6ceea93e266336b72c76b88c81c7138ddda86b89ad3bbfeb310689b6bcf6a2a7574c6623b3ed82eb7681c420b0f8b2e44b491d7594de4e124a279be0adddeee325355396ef35496e1b7473968a67b218becabb4d544762df37fc15a4e91333076e55f6b12c573ff6bf79286ba92cb7c526798cee6a61ada88a467b60ef04b75f44b1ac2be31b8b7966b9314f3775c566335d9e719f33d86b45a2216d682c19adcc582cb4e6b9ec5bd75dc523de2b7b9ac19f333c99a9283714a779ba977696e35db8379f12c2238bbf18ee3598dd6191fb5e8857cf6ddef54e5d9d1cca65608a45d66f6d52555e26f8061d01bf9eb83cd61becdf9b06f45a63e6b2381f2cdbff81edb14988d16cd8645f6dc4d7d038cd78874dba937f428724e6fb6d1ac319be544b4521d1373bf)
(pk 8 21 0x1866e9ee3fe9d246f5b75b28fc051d273c91f3041ccb497318db617fe7d4924869386447f954887c6c111d5c470705d1f39eb85f19986ce6f5a0dd827349191cf6e9da92d89b2c48fc9cd4d85d27132d97d6714cc324f3a39730dc4c6661a4d9d69f3278b7c6617b2a41cf7304f363f738163f013dcc16ee78ccbb4683233938c8ebb242ff199e2a9c8ddb749d1ae3c31a1556ba18c64c075a32b0d3cdbb3d964bb419f3da10e96de217f8c635b8ff0675c1d27674736cb69d7c8e67edd29d0e7b1fbe58d7f1668bb153227ed1ab27cf18c64c7ce0bb9838adf3e17cdf6d9b722574a637c5f5770c5a4d27952919cca97b0f)))))
(br 160
(br 118
(pk 9 30 0x37d9c57245e7e2bbe4a634591ee6ed79d7e25a949e4fb7cbd479991f3add304c68bf905deedb479ef1585ef721056248f731cc2bcd9efc159dc4db4e98c2b37daf47afc533996d9235a3e0244caf67179ce48df7bc4c9f15bdc7385c9507484fb22c0bccae63a283baf1e93dbb96574ec925b0bfe57eed45adc66eb929f123f1f5ac476faa53be93c35d4ee295a98a69215b6cd4d1ecedd574124a15fc97d25668a6737fc370da337c89c59962a97e0d18c6142089362dade1c391585c526f84b046b45a74e6c705f2c5b29b7567790e24d4613255f6dd4797f8eed0ce757ac1a214676028bc222a9ed323a7cc74e23db4959a790c6e41bd38e5899f16a31c9d9527d8f2e59e9d478ec0da998b023367c0547bdef367a3506a323ea71c978ac9e2cca5f90ed84f20ee9cf2b7b38f2e617a8c5ba3a7d9a79d784f)
(br 102
(br 119
(pk 8 22 0xcd0d62e2f09684b37c9282ee4ae0745bcedb2d85e94530bb5372f388fb1f7e5fe1aa129d662ff0d3e2145bb51ef3bec4fb97cd13e4aff1dee856472615d2ec2b4a96db6172cdba0789e5fce8bd4a9c89a729d7ca49306e2b37627bb457c1aec72aec95062f5769bfc8ecfb6e95cf9792cf35865763bbf0b7f23bd3238e6f4262b4ea2784f18f13c89f3a279613be951212e6efc373cbb5828721d822e04f57336ccfb866f9d71a79911fcd8f213d891ac13dc57244a09e761fe2f988b709e5e03a747da523b0dbb97ff)
(pk 8 27 0x9f449b3deeed5eabac74e84b6c2b12a574278b9994712a7e6f8a905d4ab909ebd1c45613cf2fa948fbce6f98fcefc99a17d123ee83aa2471485cfb6eaf4cf09e795769d79c6db3c57520dcfc793bc311cc317cb061a38ac98952f0c766aa67898f992a5e506f7bb7e46a7414ec27bce54a530d1f96666279beb6022370ac5f2546cf8cd377bd9b21cec23a55ef79d6b17c974ca9cb07613f5e6fadc130bcfa1d966f98c93dc7224b7494786e6fbb4126f8911bcf8adef453366793713ff8055b996ee700b13c89e9a13d2467827c790dba3f0dda148a88eea1198f26f2b847344acf93889e9a33388467e2c872d9a73e09b979dba5991cae876bc0e49bde87719f5b85fee63039ef9915abb2bb12cb12a7e8b1deb9ef097b9d8e4d2549dda0afcda99bcc57e23ff23bc1))
(br 94
(br 222
(pk 7 19 0x11ea239b91ce596634374faa4df4aa2cfa3154c34a8ac0e510dc95c7157ee7e75f246b11d82f39cf229558e0bcea8e0826a25717d9c26e693b4dda253f17df262de3c8f88bb056b37d3a1b982875acdf1fea94e9fdf9445e3b63996f2b385799051d769f63d4207cb489ca74cb59b343746be5462c39895c68bc4b3a3b4f8be170ed11b2d5d03b7e5d16e2fb2c132ce45627)
(pk 9 29 0xdb0564a89c1df6f8cde77c88f52bf23cc74737d7f9609f36623f2c2b61164e68a55cc6f84f3a65aa4cd254ae781792b138df659e65cfa3e12e552d0914df5f989cc7659bdcb39f96d2112abf5b4062557f5d3342b4798bcef95f86f22cb12e78868fb6619b3eff92acc8be25da54fbcc57e1bbdc7ed783e8c33e1dfbd6c15afc0e8f7c91d9e4acba30565f96726e4739e7ce11cb104e8e9d6596e9e4796c270a112a8f7b84ef396c2e1b4df51b39cf5c1c89d235b586730da0700c478ace60706ede8639c7057e712b9ef2379eeffe5c5996721d05752a29d2e73798afc275192e08272559b0979c4a84aa1aec09f32c14a7301d275db4d3ee413abbbf274952f0565b7cd193a45a76bb27d6ce6279625567c331c07d89e0ac9accf789512a7f5d1624b3fb9bc17bf1f22b263ddef1592a3711f6d2f2749a1584d2b1a60a3c968ffe0a5b6c3b38e4853a7313a90447eee4b69787e295a312a7dbc2ecd895bf2cf35f1))
(pk 9 36 0x173adae433c8eafd6b49e9117def310ce8b7552388be6894e7e4b6323631b9aef8a54728b2da1c41a856bd7e731e586db3a243a5664278954735f5312ad79f66faa7362555212e077972c30cefc73a98954fdee28d7e682766fac775d2c8b613c7784a99d35d9a09e214dd867915d8da9b159ecd9caba2b03a77962bb353f834f087464ee6c0df371e09d1ca3630e73d467667bad2e0efe3813c86fffc95247cb16d138c6b29d09e2dbe52ac10acd4df263430e2868e04feb10c15b1a5c472a52ec3cb12a1591f1c6a64387743758c4d55daf71090cfb3c95fe5b84ab3c4cf2c6c303a5c4bebd82219238f2561087375d84a8f7a26fb95f82bdd6bc767c839dcafd7af28709e255cd467e2b3813d52c12a457865fe38f767bcd424579991baa4426f219bec29d4a576c3ae8dd1bacec34bb189b3d4c39cce6c54d9c275b91ed4d53978fd386395d73993328ed7658374b81c969d8a95ecd89e3f))))
(br 169
(br 119
(br 155
(pk 8 20 0x3366b8fb6bfb8061c09fff0dcf2e2263340c78d704f8d66c37eb3784a0271fc8fbf710e8899bd1ee21ac06c4292f05cf97fc74cd93198bc49a617c6a7d37c938c1e09f8fe63af3b8dee01b53122fb1f1a24891b43df8c4a3da85f49e6663bdc4d1e5a2e8d6ffa4e54a24699b8c847b9c096e6c8d098704bfe8753c6b65898cda9eb825624bc215f61728e366d5d4939b35065f4971f0c63856a634d0620df310a1d24839bbb339b17dcc32999b916b846a539a27c93df371e47037db313644c761b8d237d335a9879ef2fd833fb86efc50a438068f0788613e6e04f0dd6899f2e648d76888d1d7cb8dab9)
(br 171
(pk 8 23 0x78958e0162877f7eda9e08bce569f4ebd4d9b03d29dab7123fc41e081fbf66f17982ae3fda6c4c13ad8260b10f00a18ddef2bbc48cd62601c3cc3db83edb23a8899ab9009bf78e857663b6b84b236a795ee32b137a743a721ac61f9d28e5950714cc72f94db1c4425ca9d6a7662fed98f2cb995f7126d9bdcff3ac7205ae3fd6e79d8c0efbc299425efda3ce982fb69e49762bac25ebcd99bed35fdccdd39ee0f96a9c5ecd80eff1e6894e05bde141dd3c9d020f9ae53dccac18decba141f7383e62dcdf0e3551044218719dc9e7c74f166c378d01d441b9223aa3ee4cb32794e99762a6e6317758be9b29f94d3ed374949d03eb745e7881d9e288ca2ed7bd959a6016b8166357378ec5ecbbfc11318d7ddc894076ee19ef44b728c28179b1aa77c0f4b1a66ce43efb)
(pk 8 26 0x393e43c7ce532a46944afb5df12342e68334ac7e77c7ce0f2b2dd444a3a6509e257235d4c3c92338f0278473a1de59f204f73a66dc6647479f6c7654fc546441783e75b70e9c806f38cd95510479b1c8ddee2279cb755d79df29151199c4914a1e3f635896fa7c8468f45827b6c522e79c02da90a958f9a210ec3e253f6217cf9b0769b34d6e81db9cd6384f06e09e4b1e21e746b44a39b2a6631c878b8db83ce6256aec9c13c177e1a8b2d8e247fa1534ae6dd8c076266cfd86e3a253533b330e26fed656547f866e566f22d976216e998d1aab8b72117827bec0edf5e74395d4d66ccdf9a4e0ffb93)))
(br 127
(pk 8 27 0x14732245e771c59e570ba6e46e389d2dcfb639830a62e32fef12499b9f60b8996da759e2f98f37f9248399fa611021e1fef797995131232f85d0e553b194ee15e5eea33dcba0e8ff6841e3e291a1586a25f0d7b70b91c8642c39d8bb1a1bdf321f057bb1ca3262fbb7044a4ba4ee5a0c2951ed82efb8e2047f90e52db2d094a8cca1caa9bbdcd3c76ff174426f84b6a291dfc8d64765a744c22cf1793a2ee58c2344b5ec2f2a6dd6851da6e65d1947eed4e3c2ef4d51836b6c37638d6d488cbea743b968fa51e783b659d51b3f6e3504b7c941eb583e6ff9d512636e760ed1be58ecb078b)
(br 115
(pk 9 26 0x5c6b5484f98c1305d6e23f2d1bb368d04db75f7cd8c1324639b78cf7ed0db26370949ff82625b75e2557fda138c5d9b7c9be5b16097458ef5c249e511f10a334efe31bde8636d824cd9ef92f4bb3bbb78cd7266baa5b6f9713062cd7ca5a1e618d5a1127bf5c5e92d4c685108a5ef9eff9868e1ab0c533deb70b89331699447d6fc806359c7866344f389576c6ddb782c37b84b79c5954031ac3a1f1c587520926b7c2a85c7452259f123e8b23b6d5292299be36e2c3e5ac3260497b0bc60732fbbce35f6a517bc70e388d6ed0baba4bb0d44a9a2cc7ca5b6dd1379dcc3697a5e94edd219af9a34bd8724648d44d688726520d6aa8ddb866a51791f2d6dfcc6be301ed4b513dbbb7ae3f0b59a211a82d522ad3c86a771630e30dda8cf5c48716acd2d23e12f6e7576eb0a8bdd1a5543e50bf36952a59ecd999450da7c578bcef92da863b516d9ae3737dda8b8f178b3d1f664f889a6e6a6f9d995d13cdf2183cb46f932f1cdbb4edbe81e2c6a6b09a541dca42f1e4bf79e6f8981dcca91ac791d1decd9cd83b663cb)
(br 60
(pk 5 18 0x1ae372b89ed8846e719a546b23e711d895cdaf5da8f4e99bc1)
(br 155
(pk 9 29 0x66c5adc65e8d07b948ed89918fb915a671b8aa4d7dd3361e29bebde1ff3983dc8f2dec71319b37b7272fb508e6378df6e6b81ee4e692a9199778fcd61f2c63f4914b8efa3a71be51f05bb60fd7ca1745e02db91f22977a690ecaae3190d247e79170fc3a176dcdf1e37de85e3fcb0b5c875ba3947bcaba277d66cf7c912ad79c793fcbd8324b37b649db92e2dd4dd6e62f736cd2917b269b0f25de4af307dccfccc91e47bc969ab6ee6e225d241b8eee5e69e61886f973c63c84e3c862e30e38e4e725c93afca418cc12e998f9833bd0f1aebc87c62507ed81f1959a6e6357cb296a9ccc80a9d2cdc0ef8064bf225da80fdb736391cf9f767b918ff2cd719af6eedaa4868f82f1e69a9cca4d23f9bde3939cfa5b9f31e7cbf123eee3cf5ea7232b3be507a0d1eb9c0b9d143dafbd9226e2e4f5c733c85c8e266b9628fc8e7179f107c8626cc1bfcb0ce22fdb32ec7335cc47f77906b44ae37e27ca9c52d791c955082367874f9cd7738c4acee83f711da89b189)
(br 112
(pk 7 20 0x2e4ae2cd9968cdee8b43886c331dcb74677d0cc6e396f1c8cc778c3366aa5f20197a745f12323be4df516dc0337fd3c171167897ac2899bcf8c7479df61c5f445c82ea27c4e676f4d33959c78ed4e6a29d0f24739e84d5e769bb88e71822ae65c8f8e9d1736f829f13e407dc71e3a9c427c494f9f744631f8c0b0b9f8ee6601abb822436e5d19a2cb48ff193)
(br 95
(pk 4 9 0x6a17cb26ee4179d1349caaa28d)
(br 103
(br 93
(pk 2 2 0x6542279)
(br 196
(pk 5 10 0x5f03e508966e2f15f07cd8e2f6a69f44c5db32d7a6f9b)
(br 177
(pk 6 15 0x865dfdbc107874c17b80e6b95a23736e220be3839d254f82c2be8bdafc365806aebce269d)
(br 186
(pk 5 15 0x24b42a94ee0914f2dfed76bc4cd5371d9f41ac15369a3f)
(pk 9 30 0x33f5cbc5c48ac15a982310db6371c6fa127a501e67bfc9a1712df75cb5e72291dba918a64ea3ec335ce2d4e8994c7cdb8f3945d78879aecb4417bcb6f8bf6352d57f9d9ae71e5b732e2e8a73e97dd2b328d9825db8785dc47e2fe3b71fb3dbfc8a1735d5c74dbede39ae49d2a8a9b0d990c63b775d3ac35103e5091f14c75ee65cc7d4c715de07a2d3d9b03c07bdcb433ceb0d2837a3e66f4960a337b7610f51352233b8b81f3f15fdce20efad3ddfb65f47f9b3315ee7be102d1f493cc1e93b6f7a5eb78f247cbc3cf98bc1b34a777b9ee8f9a8cc8f4de393e8577925355e9341e68bdc950dd699239b75be679ad9819597a4eb8918e7576c34923e577aeb9c6189e75e69bcd4839279eb99bee3317b2e652bbc3a98d41f03f948e07d118d774b9d252f821285c6bdabcc9a9d23e2fb74861723a47aecd9ac4eb5046beb054885c3ac2ceef14c32ad528d41c869ddb86b7b990c1caeb93af89b9c3711183cd665432ac7ef56e665dc3ccc63998a6250bb076e6a3fd82e52d69160a2ff6546b2dc3719fb86760932f76bf5314faecc88c58d08ed9b45839692305da91f2c2528e536e6a5f72b17ec0e7721c59b7790cf4ac3bc60f4eb3c99166b5d)))))
(pk 4 6 0x973647bb914d49ad7)))))))))
(br 172
(br 127
(br 112
(pk 8 19 0x59a7e68e7eb03387fae1ccd2f850813d6f96a43c68672f7b8b719d0a55438672f44f54e6412c5212cbed85651b4e1729e1dda2f8bc4de9da8cbf2b3ed13d9b8f90e0fd1855a74dca7e696d0a6a8b659d85cea7fca8ca38546b3233cc7cd658bfd65eff966c7dee3b5a6193a7db89374ab325a1372154df6fd8dac788be7b4da9d4596c5b45deb1fe43b89e044af179aacee24af3b43a15859977)
(br 161
(pk 7 20 0x114d5c4ef3f0bad6934ae2d6295e9f16894dd8f81263944c0526bacce5bb959bc1f0ae76ee392286ac726290e96e7d69591f4647e589932e8f299e5ad6ce4060bb9403db0fda8d89468f39418cc9dae73119d6d617709b7c93296d10a8c5d5eb2c92dce2eb31378469ced13ec9cd2db6c863fc02b10884cb68f9b8eecd67fc81)
(pk 9 35 0xe7285b973c67878ceca47d670444bb45f1374226845bfcdf2ace99a761c898724b7cf8fb651bf7f9ff02abf2c2165539b78e2598b2c2e49025567a5401439f69b8ff319f34f28bcebc5769bdef4d89bcd7d2959f6171b9da117d0edb65933ee12ae589370f2dbb4c79f1d93743a36740f4f8398ef9b8ed8e9f26cb17c490eae20df2a7cdc57f742bb48e3b290c5240badda8543a9c7657658ce26e28144aa4d901d4a8159268edb657768be5bd30b41e92e402a3c8e241dc76846b61bb45f0bb6c1dcb15d27269ab6f3a5b04c0af7652991099590a40a3b9d42b4cbc01cd75b1dbc4e65827ca5b2aa28045b651e74e3b439ee755026f337156e742cf825141fa919e553ece2f33ba31867d0e621425de7da9d673e4491f42b28ec3b01f2bc671da1402f73ee209c9a6c0e894513bc4b9f22b292acba31c94f3bccbb8723b2ba4edb254ab2401fbacb3c92b346519791ede095e9550a2db24de9b31da6eb2f324d197798cf9997173)))
(br 155
(br 119
(pk 8 30 0x6526f9a857fc034ebdf300f18b9c9ab146711ec9683ec44f933302eff82e8f71f66d732e33b14fa856297c023a594fc684f2a27589fe18c3e3f65e098bd658c9149f21739a1d3a9de3fcca5253999353e8bbe3d3e313916ce4c19c64ac737a65097d747b553db6659f3466c52dcc6eb49328a426373902495a312f9b86592e6349b8b7327599c9a0fa7c9de3fe0ce4eb5b97b4f1cc953e6c482fb8ccd9692b26339d3008c64df60e9370ea7d095d900c19cc02e3867d30dc6b7293c1d59b42171c9a86e5ab283e31ef2de7099cd8e66652f81d8d59653153befdc4d24896f)
(br 112
(pk 8 26 0x35e9cffb175b354f19cd3f709ad130953d0a69adffe8337954e234f8bd0ac5ee17999626729f9ac251898ce5ba9e19c7433df50fd65194e525cecca7c4b378256b5e8d438bc84339f86701f4d4b775b35af1f9bd2e12f4f77ccd5ce3f115f3d68efd93ac59eb62f73dcbc42c29f7daa47b14aced083719cd6e30ce3a8717bdd1f56b0f94f1ffa33ed3ea9711090fee3f6584c88fb048b387dae95e3de692e07adeb2fa7bcc93efb332666fa7bf72fa2dcd25c5e42078a4e631cd6bcf6d725cfc98278c5ba6e49f27deecf0965932d0207c266af742a0c429d19d67712f85e1998b4c9172877177)
(br 113
(pk 4 6 0x1fa6b90dc77627d806e3)
(br 98
(br 102
(pk 5 15 0x698bc6bca95ea76bd0665c865b8b671e24f7a0e749bb11696f5db2c7e87)
(br 217
(pk 8 23 0x2d3cd1cb46795b625f26649636f4c8a6b174d37d9b79185fc55fcd547fef5884b2a98cf8543a15f4ab7a5197b6e35a7c5df78aa13e704a7c926ba9024a4aaf7a7c0298957fe5a924cca099fc51e71784a7f2fb8a92fbf2551ad8a4dc9957a7e05cccb57889a48a4052ab5e8ef34e9b65613e58b6e2ddf2c2bd0b8ced78930b34c7ece3597796acc12d32f0bd3ecf84cb4aaeb79b5e938a69a49fd9)
(pk 9 31 0x29c4b0f17db669de23daa5791e27b5eb5a4f18fc9599cdcac9254365b66beaef9cc8f8ef9674b9af712db4f7c82ec9a92ef45781e69a9c3bff1ef2af7913f2c93c77de68af7c94e491da9cc88aa7874b473b26a5de2df3cd0bde619dea1cccaabb82fbdf7ab2f96d8a12ca9cee2f1fe0cd8bcd3ed314db56b17797d22018bbfde142c20ce6a2dffe659a1716e6a833171b1d9ef969b34cb91cd7978cf2552277de62ee19d2e3be134c5a1f4fbd12092d495ac5f7caa515e29e27371459c24e6b26a8f19f346b9917a9d8bd636c0f62aec7391c4bb2cf1999bf2a93b9f6e419f32925a7766fb826135a090f59f31982fad2f0bfe4b38b824aa2f4f121c245feebbe8fa70be74333476719bb94f19d2bf0e539581eb3b1f6be48a3f7926ceb725c672c85f325ddf0e60a4962e473ee4fe53f)))
(pk 8 23 0x1f0771d1de2a477dcc76a492f24bb96d71155c8e54693cd5af32ef33b82f7af79c45f9a6109a728d67ac22078bbe3c1dc77df7a3df7a2e7997bef0239ca8532ce6ce7bd88c5f6392e8246e4298ace5e03c253af3262f32cff53a9e62d3b209179cf19960e92c2e01955efa36587312abcd50b1d06b2b32e57468486e2aedc8ff783700c5c2139db075528f965f6cb01f79f)))))
(br 119
(pk 8 21 0x26e6f0150a3359cd0c5f78ed70bce7147bca6ba38c58a76639bc67e7264ef29b03f9b35e31d81f912384d3bf0ce3db1c6d45e372d1a89b9188ec62e67fcc266f8b0b588bf2c1fe53b1044bb26f8a2ea7cbc33171c85fcb3a72db93099ce3914e19146ac3f38c537264bfcc2f351993272c56b80a4e08b6deb053e9d53a3cf3b9318edbc262f1ab91cb7a747b66ccc26b73ce2e22c8ed875a0fcf8c22f38cc299d1da38c57991db7731a01f26d43a59c585f37b044f2c488e388e25e728f128d64647b796f4c47458b722ce47de548a47629658d4f66fcd9bc679dad9607d6638fcc082ff1b1e4f1a9c68b07cb326cdb1466cd53d8e718171f7)
(br 115
(pk 9 27 0x30f980f32775df03afa2104caf30e18a73c1d389acd747cd7332d99ed792cd199d7f389be145053ae155994f177278b3660b5928dcf1ae180f49ed338be73c91af12aa367cd7f38ee8a099987cbc35eeea7716b8a66a62330949e6975df618d6cb229f1473322f127f3a766885e7631dc8f3bf9c583549cfbd2ef0fc3e0efd92d9a7ff228e31667a2ebb33d270bce2e88fc7adcc360a48e24bb0d1c73b2de766d3c0bd86daeb66c4da6ea78848f13897a7bda935965da2bf3c5b75ffe2a16a91263f4794f1abe75c669235c145897941d89e388a7341c4bc6e3f7fd6eb44f1f7248372d0bb516b88b7b52bced49c3c232936dc1ecab045367aa131bb52e656f475ad7c9672cd22cc91f7beb8273603d239e9b8cf6a125dc91afca1f35df24c2ec6978e2bd6dacadc1d9ad67b0d87cd4e92c16a0fd766105f9513c3e3f0bb5cd64f328bbcb64f1b3b882f278e2427988b328b7701f92a7a279f138991bcd2e451f8d75c223884582d77712ec68e122218799899285a978751693d4f0be6f18db2dcc6d7539870f3c0fde81f2dd231676198f3e7892e1df3f3207e9e67be6490d1e6bbe236dc7342e4947a9)
(pk 9 25 0x116cdfc96e1d11c711ac58d71d9a3547f903c67c5c17d7983f2299c5da8345be219ddc1f669681e9e06ff27f9e7612d659be51d9a92c4b5999b715e7c979bc33178772f6353c63470ff9f419bc3e2f6bb34b522ed79987959bd5da9e59cc68e17d393ebb833a38bda86f9f64e08c6b70d75cc7af2f85e9e723e54ff99bd82d5252e014c71a18daef6c71c51d94db8b22db629b0cb3a388f7d1abd9166a1f3ce8a3937cf9ae5ff31ec3a65cc31acd312bd92fab386e5e07cd587af0a4de5a77798df3e837624541a2d664cc134217f1cb36b8ff48bb7cc8e5b8bc052fa66b26f1346ce82f99bc1f7b29bc4fc7b04ec636b27f8c8a630c74537b15aef33feb725f7f8ce32e0b8dae22b2e6f874b71f85de74d982c671c59244cb331a2cdf0e97ac16f2e725cb754a4f23bcecac1eecfae8b23c4d3a5b8e722b56198c3a47cc916c1cda9e33d2704df314ddaecc91f1663023dde5f098781fbfca7a23084064523fde59d9b39a3cbc0f6ab448b318324bcb417acc2fae02630e85e8e6fa2cb3b5f7cb)))))
(br 159
(br 177
(pk 7 27 0x186beaaf48b04aadba4f00fced303aa4de43478dce68712cb60901565a112cb6071553e0745a0da102f7178984f3df6dc6038b8274fce93bd8625a3db70951be6a7405ed804f7c557ec366db3457b6e9d4aa49b6c6028dce1161aa68727c06c145b1e2733f15a3796bcedf09f4a931ce8b6d81d86c109cb68f218069d439cda6a933)
(br 187
(pk 8 26 0xdb48eba3c5e3fde6f78951712c336f8dd0e830cdef31878662716b78df5b28c920b96666e45656938928fdfce5b669f109e2c49d829bfe707caa25969bc5e8704a56747103d2a550c338a55552219fbd9e3703fcc716fa1c331380b6f458df3a5b5f4f6179f0cda4f161719a8deff39ae5e6ba548b850da7b154be45b196de6874fbb8def7bdd3e73867966f71ba54240512dae83277de330cc4e8e17ccd6f7bc7ed37519be8b09e04f4f83e0ee3)
(pk 9 26 0x13c1f524707d4988c9182785e3ca987447334337c3776c156fa8e6609ec34337d9acb4660e6c0b99ab860a3ed9b64be30fda3c13e2d9e17c08e8c8ecf71ad9a148827b2b3c2723ce85f2aad027aa45f0dd465a1771b360e04f0955ede2d98c5b0b82e66be84e863f0907bde549520f438f6d8cd5b6df180f8f5a7bf362d6f67a752af382faaf7b875a11b92307a0c3c808075dc50e7322be4f2a4e22a811faca1d6fde07b3cae83f347d05f7be8de60f1703dee48de6174f837a308b42836784f1bb46ae82f5533693955ee87f7b1e39e798b9e72584e9f0e8be09f22679aecf3980a456cee755eb599ea35984b028b62e1568c5fe70978284e0f0935c6be3e8f04f4dc121e02c57aff4391f1e48e4b9668ef39eed48e61f48b3d5df7a544f89692cf06fae8e7be0a139e48f9cc1e60b83b612a2f92c250eed1a65f93a7c91b3603e3747c2e138912f85fdca3cf07a0f8cdd0709507967ef9d013ea41e576f8956f7b)))
(br 155
(pk 9 36 0x48a1ffee58f9dd28577cb326ca01b751e4892efa133323e132f8371cd22c5669677d3783728df5778e6e23323e2f9f76b55e09830962e7fe8def066e65d2345f4d27897d481884f0dc99ed1e47cfa15ae735172138312c5f2fa66a30b84c2fef174ae312f0f30c4e04d490c1b8be841b9cf3c0df5d1c01b6440a7cb36284f188ba8c660ba8f09ed0b5d9572010bedc876fa905e0cae3fc5e138beb639c709ed85b9f518cd9ef316f6c26598784eaf027e841bc579cd96c8f6f717b36c74695c250e9109ca30ddabdec8e43172fb958651ad82e4b05fdc9df0e07eb363e376d9bdd78a350fb665b5b12fa93cd4f6c7726fe30625f63f19cc032abde333918bbce80f72abd0625954de2ce5424b2338f54b29bcb3ee72c4ee7195506c14249a8f12f4c6512263f2d9144b31955e6f72f873579f69d6465b398966f2a8bad36397871a4a9e37171fe9de01a3d91b364523c9655a31cc5d53c1347ef05dfef1ab919914727fb8c48ba7d9bcaa398245d5cb723e7)
(br 127
(pk 8 33 0xe58a24370381fb3ff957993217123b2aeddca7c654498a8b78b60e26949be4c134d08c3a1bf6e6f9dc373165d0b4ac910158e3b313ba89ab6c4d5b6843aca1e26eff245ee031343501f3534c4df24db9d9b77d899cab140102b193eeecad2b9d1344fceede4e26a7c8a1bacbb4c544db72046d4462c0781e0e2716f31ce4d21a34f6ae079799b0e1a9303d18f8b6c63f349c0f9f7bc26b30baf117fbdc522e81f4035e81cf7b6cc40faf700c37488e9cc8b5236f16028b752296ff08e782e19efb4fb0cb6a58d3a5f0769f5b47)
(br 121
(pk 5 9 0x9f1a8ba1c7e471b83ed0875da5b43b6e9f7b)
(br 193
(pk 2 1 0xa92d)
(br 119
(pk 8 21 0x2cacc1cb147f9a7d5d47d172da6b931245b12d9cc1ea20b6a22dc6b24c6e2efc8c6638c6eb25e2dcc11709c797c2f916722f6a33ca130dcf34e898b8cd1c7b0cceb6a5993239c722177b519a1d3acae43e23dbcb693ce463f1b54e9b72f09d74f68707806c105cbe9119ed85f59478a5821b4668b72b395a017bd4887578bcc497f4c573cc13f38baca4b365b90ce51a65d0fc641cf8d43e17ffe4d38e2bd9a33f7)
(pk 9 35 0x33d8e63c598ecbb7fa1f41772bd04f1c2edc5ba5a06f8e29db94644c12f8e2ee19d970bf7a4fa2c3e138d1aed99eee4be922c71be7b0c1d0052fe3bce0fc45c8a54dae59ad6db321e0a2d446e29390f197131c5c90cf881ea708cb8c64c7b2f9ab1c01706f42fb12f01b8b9c71d1abd1ce2fb3d860ddba2f7b8e76192e7f883e3f7b45787b63a446ec4cb84ea4075b83743277e6a0d1f1496cb34ef6bb42be8751e7366896c3db8c7e705fc671bb8905d5448bd9ce3ed6e2a82ec498243e5a2d05fcf6436f9e8f1fb12d4524ee4e2c5a1733039ae33ccf046abc5c6e5b2c87b0ce3ca4c4b199c65e3be697a8fdb9ccb5a824063d9b77703aba0f955162f9ab34672786da336ea31a84cd4f3357b496fdf1b2309adce32f1aef7522b91de528a3073e7ccf0f82e4b0da2faf686551b9b7510b8232a86d5b19a398eb217cf3c7c1133050c8e5b9e7168d9d0ddc13b8744cbe113531192351591362de69f396f0522588ec75492e372dc47f23350e9464d0630e3c5f1a3c12b52272019bd3a33db0993bce4526f6b9a91c5e5be387))))))))))))
(br 127
(br 112
(br 159
(pk 7 16 0xfe5bd31f33edf34f3ccacfaf3cf1fc993edf2d81f7b5501a16aa9c8fdaaf7a909f795b566398effa40ddfc266712d56d5012d8e751c584b54887165a05b55a4e4eacf0734d467396833745fe70ae45e7917f2d22403a62fa8dda8d2a8af062aea80d11)
(br 177
(pk 8 23 0xfdf2c35393251e40896a7aa47fd625b39d74607d7e5e7593eeb519f8fe5e3b0aa1e1fcee8d3e19cbdd66af275810bf55682707008963f1704ea31697aa1264054285ef4bf0342f65547e70b4bda5aa9f37a2d4e4f9f80bdc272c75e69b7a22121754dba233d86d02c0372ca3e71ce6183996d41fcf22c07c049afceb2eeddaa0ed330a657fe1339c0e1700c5dbcebd01acb4fc19eef37d6b575647a5553c4a7f94fd5156fc913f65506a311)
(br 167
(pk 5 14 0x49fada02aea715cec7319de44c5bd620cff9f50530c0d00879a68c9fa9)
(br 87
(pk 7 21 0x67611f9e4fb0f95c7af3a8882a6e16e78f47f259a7b69d4181f8b0f28741ad175273ecede74de9edfb1f675d3c1fd788479e8d381f154ce796bdeea78fd4e67a9e7651c6e640ceae6834f2bda74f97ab50a2f7683bf46a2ffa194e6bc3e9f07824afa61a87e2dd68d419541ff9f0ea37690ecf45a0c991bf1a93d3c33a9dd64579a0cab991e888552fd52140d)
(pk 9 27 0x5fbce6126ab2b8508fecccaf5b4b664a15c220467f99289aa9d64b63e15c0cface03e961349d8cef507f80f5b500557dc1f6abec7f3ed52cd7aaad866a0fa1906ed19ccfc2ffad0ecfba30ffd6214f96b5e794eb3205b54aad2a91f944ee147d93e00cdcba55eb72b21b54bcff9a1bf2d86e51a92a49639d5608eff33eaf128b90c33c59a128d5929d53a5990c03527ff54ff8ceb5fc7b7c96c2e1151092ec5b7cb3c53672a59e67fcace0680fbfaadea9161b6e8b5ad5d690edff0dcce1babaff86d4fad3419ec95a67fe44fce9e8ae527cad93e5d06e9f17cb64a2eed5181dabbccb5fc52c363df9226b54906a30346ead3e494f6c3022e806dac21fe245a1119c7f027e2dd50ed4e11cc8b516f554f59999d1ba3685cb67b1ac845b1486e9d7580d2da957e9fc728ce56b6abaa4068148af39f3c744588a885f9f0bd6a4599692551aa71fbd)))))
(br 110
(br 125
(pk 8 31 0x6a2d8a8c851c44acb63e5dec36944f339a6f44a8563e070a13fb2c9b479ee72cdead349caf5172bc359e2837fe24d9a578ffa5ec7b68345b9cceffc57f15e977a0cd2ead34ce502d4eab9f13a314fa162c99ca25abc6365a42b215fd4f5729b428ba9a458992be5229738568f3f8e68cfc8b4febca34f914bbcb9c2b269cb5ea6cfbfd38b4e78bb398f41f0c81df25a9dec3559c96cc6b596656d27e9e4d0ad060357e45550e2aa8b33f3239d864d2645526b0d9901acab66f1560cd7cfa6be9c5b622e813f4fd5f9a895aab0e4e32d3ec4e4b4aa715e9ffd4bf35fb62e8a53ebd0df9f35eaf9ef3923962a8acbf9d277a77b316deb9187f814dbed27c94b5e75fadacb0112b2bb12f)
(br 160
(pk 7 24 0x7c84e2cff9edd00645348fb1e5729ba3189f9468a2dc3894067c71418fcaeb245478ac874e86e8f22857ee15d46fe5e4af0708b6d0daa74dc034fd26649bc79686d731c53faf19f7ab28f0ad462f4fe1db59b344f5ad5dbd7fa9e26c2859938bf4e68ef1ce3e47ce8161b52797b5251ad4fa9c53f5)
(br 167
(pk 8 20 0xbcfe5a724d0be8cc50e570ce3ee6f3e5ea48bd3e0342f7287c7091c796bd5eea73143925fea49b937354a9d3daaf2d23fd49181ce4077a9f9495e9b9ff4829a4f016a7ab0e3cc39d28d671d07528969e4f9235a352d4f8a65bd214cb5077bfe6f07a4f7f27ce4579e07c7c91083a940e47d5eb39f693cfc5a4cfaeaac8fc7c93529d0ad4f75128d71f33caea6d6afa63ee5af51856078b)
(pk 9 32 0x6b1625873174629acea6d6b478d5eb5667e922c9a949d51ffcf53d68c064ec389a035f2d2261f7564ad2b64cad6cacf51cf99a036a454cfb3cbe7aa2c9dab03aa41f7c99edbd2a6c07d7c51fe733c4cb276edc5724c778ff6d82b2ebf8be3f5daa0a450a1922ade8fce22eae7b68577ff722d8891891cfa9a22af61c876561b6c8a8ba31147a35bf50ea3132a44d6735458a7ea15e3e199857e977a9e1420b22f29d90e7f1fd739142b14fcb462aab887cf155fcecb681f9524bfbdc573f2d935471667a2d8a5329672689bed2a9db0e6acd996cc1352af6150f9aa6c761baa51ded1fc58f967d7ed4f29e29e95ea02c99f877c4287926bf6672cea7a5854fa65339471de0f7fe295e1368f731764d329fbd54d82fd93661baa420d1df0ff3661fad99a0d1ddb9ccac4549f8a10ae4daef7ecf85f268560295c158853efe078574d8fe627e0ad32f702b465d948595ea0aa6dff5fa48ab6d7a9895d8f90aa986d539ec05af33df67535f372f))))
(br 108
(br 115
(pk 7 16 0x8f3ce9758df54de97ad32bcf90e050743e69d908adf158a7abc5857796217415a46b77f9ffed2ce4b59585cf3d116bce5259d272b8f3df291a3fc7df98e111ab2eb67ad3108b0d7ed2d7b9)
(br 179
(pk 9 20 0x79c2235eaea901affeddead2197bc036db64f62b9ec0343b11d2cbfeb63df2b31c6b5427b4e83c112ff01aa96ea4c78672bb8fcb1be1106e057bc566596932b6dcb63b43e532848c755cdb9dbdcf58736e879f21c0a0462d3e2b21c760257a6cc4210ac0e02db1339bdc640a128b16e76921b30ef29bd3e62873d473d36036c8053f8b9a4cd7f010ad52dd8f2e85d492fd162577af930d68f7e1574f7651e2de91118102c5d82ee1e64dd8ef1fdb726f3d1124498a14de9f2dbdcf2f3b936e7a9886422e40d9d3d6c068f3129f7b8ac15adaae45bddef1480d7a9e5dbcac02d1439676909ad659fcf5118f65c1cef3b90645608e5023a614c3b7189e4be61169c92864b9daf518b549bc0a7be7c0cb4b7596c4b59544ec925a2fb77d4bf8706cfdc9f3c80b01a32d2f38b445971e99)
(br 187
(pk 8 21 0x1a407b482c0f8d6c7f341988a6c86367ce95e034256d3523fdf85f27dfde715847cc5af0cd97a816c7c050a7cabc58f30662d323799cb6013cb0a689afe311dd0522cf20f8f3b70589903fe72d26f5b923c15f9b4b1f2c266496816027f4f9e716bfb0d8fa75169364691ddda2164afef419cb6eed9f105615ade71d85aae5276c38417df2b96507c1e2926295e3f9d95c04de9f2895d97b31a63e1c0351f8e4af291c8af24163f8e68b1d0e2901a9fb202d96c731439ed6c7f39158e42b02b47fe49597165d)
(pk 8 19 0x9516a6cc40e5a9d3780d29e0efa96d0a7fbd16cfe029f493ea796ff7fe3c48bfe903c8b9d5a0f513d81dfc793fc78947bb647a2fce07e95f83387a2f2c34c7935e5163fd93f6479162b2ec9d5f97effea1fef42265ffd241f1fe74797fc1608bcec81ed7c58fe318b34fae695db1c8b3fe6985e5ff1591e629d19ce68b5fa9e3ddbd0ab8a325a1459ea671ff4e516787023bd0aca9173ad3b34a0acf48f020f87a0b7c80d2f8838717694599a15a2c931e7902b8bffb0a1c92de7fdd764eb42856c287658ef805a2e3845bd2be57f2c95384cbbd7fc06a74de9b3e1bdfdd67fd4d922f27f7ba15d6929f03ec8853435e676901494fa27a6cd343d15ecd01af3932cb88f51136435acd4919c23ea4da3118cfc8a15eeb239cde5d1db9))))
(br 102
(br 161
(pk 9 33 0xa21aef4b36389d176935b75ac6bc99358fe749ee25eca1149896c7f6507022fef392c7f1b3044991e8a58e6f96db700c1f7d15faceb388458e13d7afb3a6533dad741103e3e7584492c47a12b25b91fc4de719032e2260f39654a24e53926e58222b3f45980372c72507b53f62bcfddb8e41c9d1593b6b76aba1965a181f5633ffe1c55f344fb3e57418899fa561ce69abb43c721df259ff7ee6479088ac79eb1666da231375b1f666ba3f444d6ac9b8e2c70b9be1d43265ef14bce13ed2d899cfa27ffdc5b93b7a2a84af55d41b92dbdef7337ce12c4c565d98f9286ef763a2bced5755898575d8a788b7ef28fb3fe124db6074f83d7a11097958fc89a27ff4fd1384f8b35415daf7316ddd602a9b1d8ff27003bfcef40b75ab89a93ada626ef135bdd626f68cbbd574fa5d29b37deedbbb5ba2b19f7a15be4c53e028df6396db6b70caaad)
(br 175
(br 63
(pk 7 22 0x1373f6f4bdbf06bbf1755c7e8ed5dee3735934cb86b0f1137c9467d4e7283bc2f5ce07d5f9bd549b957de1786b2ed9ecb2a4981c945311fd249de415af47ac21d37afcf3ba9d28b32ae4796d68c80f914fac8c0569b3caef307aab3e6f3cefc5d11)
(pk 9 27 0xaabd15444794d511c896bd0882bf7a74bb7ba4afc3b0bbe687260aa5d9be799f154440543a6e5e4f8772cd36bc0537d0efd5fa6e55664d4b7ac75bdce3b3ae9d279ba910ad0e229214cd50de408bca23176cca8b2d13c79ab1df09614c1e698ea8947de95e9d9f55bdd257e2a93498158ce7944ba0ce91a67f2ea49393479e131dfa0b08cf8f29bc3b325fbf4dec25a2ed464a35eebbc3b4f833cac8689e7103ebac5d49176ae7bcae4f83e8babf1ad3ee50b55dbe4e2570584d554395edced7ada7b2571278cdd25a4683416fd2d9a5782b4af2f49d15976b55d8ae93bce6815d77bf669337e495eecb93c792a99ab77ba1c77c7c45e8e8563b12f341edfb65a1ea49f1772d3c1760b17a1de6d795cf203bd4f5f9ec5a2583c57c7393da7427455611cd0163be37afcdf4e9cb506556fb15c0b0645679d227fde937a24667c79f607d0e97cd788f2ed5c3bfbf6390ae9cbf93c0791e2b2bbf35a9b8b732791cb53342b1df3d82ff1d511b4a22bcaf3c9ed9689f241d93d4ffa0be9225bdd0e47e3cd24ea69b))
(pk 8 22 0x4ad24d3fec54dbb4c75b85f57045778118fcb55bacdfe760895cab552dce26afb196e69c9d4789bc793293968fb55007a6a45acbcf33cf4cbbf16b89b765b937fe52fcbfcf01a26e588bc8ae7595d8e0356b0289648d5785c227229b48f3962b1cbde3fce2836565a745d2366e3b29b87638aa2a88ad6ed6685562119b93acb89593a5f650473d0ec75ebc82294bb195506f8eab01a17752269d1372c5ee7b6d96129d137be1cbd69dac54e6b0d0e9d76b1047ac10bf59ef789aaad60b34b2c94b3245c8e59755d390e43e79d89b1b3e1e8be08d3b09778ba61bd30a7c164fb0dac727c597046ac296f32e3cca762ac6805bc8466fff04596abc2ed2833915ad85e266f53952cf710674856a3e7)))
(br 94
(br 113
(pk 6 17 0x3cc79e4271e928ceae212d8b4f23fecbe5a88773cd310a6e850a15e97463162bb32fe79d1abd9391e571746787168f2c6da459fc0684cae85f3a1ec872bbd0ea25726cd650aed9f)
(br 109
(pk 6 15 0x32bd9fefc035753e8aa2b1fd0b4f2182b65c7b5b587d4c431512b930ac4e1fd559ea22f7aa36c99e13ecd375f55795452835165b918886ae016ba4d2bbe713406bf8b)
(pk 9 28 0x2ce664740349bce9fc05b34950c27526e9f154df9969b928961e246ccad8f26e7595e5eaaa2c2d8fcf0f6754dd3c5e42753d16c42f4f8a124e09a640a1ac96218babdca92bcbc6ffcfcb03e0ccbf39e73cf9ec5c85e63f96f50071eaea348d571a9f17b038fe8b5a7fe2aad7e51be627f2d3503a1cff1e7ff2cf6292647d37c5d852377bcbd63fa65ba833e5e78059a98930f87f16b503b98b1ca2d975d00726136ae6d617516cff38262cc8b9d6a67e58e6cb0f4dc0ec31687dcaa621df45a8f09d4836d5ad6bd4f84cff9e3f62da8e98fa3d5c8f3149c62e528fefd2d2dbea2db5b5e7549c9728b48f4acad309b1575af0b9532f891a15f4dfb8fd78166bf6f89afd932a50c4782daf723af5e4307b744cd7b924695f9a5eb51cb2ca94327c9aef188b6602e3dd986dfd0a16e9ed9465f5e2412855a09c4db743934b57aa7a7f1f33d1e124d2b9ed1a91078f5d5868857613db5ebd7f148f66e74197a3fa2edcab2f9afeb30f9c274e4a53b2ac6c89466d9d16b4e5a6831fcb4bd4acf02bce2b)))
(pk 9 28 0xff9417cceb465ec9d06f794496572283c4c22f5978bff7b32d379cd40e4a8f2ba0fb52bc00efa7e7a57bcc275acce7fa83c4de717b2d65e6c7e8a57a151e57d79d8e4cc9af53dfcedf53b16deb2bcb427d232fb4a35a7f7599f7b167a909379f3237ebd5d67f49da1a7ac90b1a53c829a8bc5b99539da7dff2b91442aa3ce79fd5a4d44e8896255a2f69e9be54d3d79af573fe5e9f2f62c6a27622abfe227ff959961d9d4b6c287669549bbcd668b5ea151e7fa328cb73ccb5729c45cac421d8789153e93bc8ce22fd82844a299fcb3fc850a1f499c13f5a4e7c9ad1188ae222f8032b9fe8343b4d27a734a88ebf24a4f15de8fcd1444e939bef7a0da6e56795e887745cffa105109e42be64ff613ad06b9d45a4f9ae95283267597c453cadbbfc5e80d89ef1ff0efd5a1f6dfe87139fc43d3bcb2a95ebd2daeca731d78933ce5527a86745e556a6ea0a730b62d899f4e65484a329f649b7fe14225a6e12a0afe4dcbc13854dd14a353d4ef24590feacaa0dff2ef63e4a21428675a0a14547b48b9dff2c696eb37cebf22bb30a110a9c24b44b16edd0e27146fef54dd86733c84e45105538845f27f7))))))
(br 99
(br 151
(br 118
(pk 9 25 0x24b5722dcd688be22df97e8f845cbb58598ce6a4f33639bff923f74a2cb261e7e44cf9a25b5c9d5b7e716d0c38ed99c9e445d7af4bfa6d0e6fe31bef38ace33963e430da359559ac76d9be298be26ff8560291f0f97e2635e3ab27cde79dcce995bf7a73c6da9f1147795af7ea14f96ee11d40a37d7ed36a80a120fcaf43b3cbf46bce01832b7e895b285669b7d9555713b34d98e674d7a7cce23d14d41f3aa1d9e15a76488f7db78c2fb6bd0a33a9c47ef4860f9aace92b7114f915d58fb29c73e6ded79e71e8716e051f74637f3c446cfbf048ac75a7c9acab1cbb17faa8cdb2fccd4f881157282b35ab7906471729d55e0c8466a395ffc84c530f9f214c3eea323db018eb0e4328b75ecdd36f44d7ce66eac7259e597ebe8079e678affe09b52fccddd2ccd42b4ea4f8fa6dfc51276ac76877f654052ace788db68faaeb34397f0fb1f1ecff3741fb3b3cc4c7ce37e3d9ce0acbe6fdbe7cecb63)
(pk 9 27 0x1c6bf37a8dcbce15b959f6797cb0896a7519c67cb90ba47eef9c8fbd12b1fc56cf02550c70272fe53e6d4679bfeb13792f979c76a3378a108b7fff29bca8040ebf49025f9de5cd894473244b5f925bc4e5b4e42b3ed8629b74f99b9a9d6f6c2cf24dfa9dfa1f33d4584fb38abac7dba395b4f27db1f38a8efcdde379957d41cb17ad13ad3b7e4ede827e372b07d3e69bc8579424e53b3ca7c86ab72b317c856a3850febfeb1fdb7f97ab759af3b3c38de97fba63440e31c7c7fb2856338c0ef5d50f89cc4e3c0fab5b54b693cc3598c3a38f91e7f433c98c305a32248c865b136d98062f9fc0faf363e59a4ff514411a8dc925fc9159a3c48b7f54d593c9204bf2ff136a7aa3eac63e525172636a8be25a4899bf8c92bf3f9ccc6d507cb1c9be9f17f91f00c4dba0aa6f9be89c8100dcad6527b55fc5f7e4e58fa9b47e39b62b145fe743fbc838a62de78fe47f2c8f7359c2bfd1abd37da5644601b2dfcf251c71c8ac7fcf167dd6783c9335aacdfa99b138dfc319))
(br 119
(pk 9 26 0x4d132b995eb49d3766564760be9bb110b18b7a729cff16964bebd9f0c58c221960bc83bf0afd049c8c433829ba7ceb2417f04661112d0a3fcc6c8c567c86544974c2633a4ad69169856739617bc6db30da8f0ac2666b581f692d11044b527db275c6db300c1f0ac9467e700302a3d3bf2ce3f53912c8c76854fe5145693e073dbe527a741f48b340315865fa398cf256d0cb4d3707d857af3576249a7eb7be4f9d2e415bec924fbc9a7d6fd1ff640c8965a8c786bd67622b4c76a382a727c333ad68b66ea2d26f538644b2c779b0338eaafc46796dbcd274fa6e451e53719cb402af5ca4e4dfad3e1e271192b3b360bfe208c7d1312cb12d0a3fc76c8f2bf83d98e0bf54fb61329176492e99beb469f67124f94c1f3249fe4eb2bf4fb799d8ce0fee5695d8c39d31fe26a765cbbf)
(br 115
(br 118
(br 175
(pk 9 26 0x6bca48ffdb66945198f65521e08f32bc8eefcc92a896b24ff323fce2ec6f8079e176bf35820be691be9b6c13a9541e0fe0a8f8aab6652dcba6232d6a25b00d9e20ab48f09bd05acdbbe752d84de61f16dad46446646857929bee45367d97eb747ce4ec2a936f9bc9b67b47a8ffd7d67b422ff1e7ce4a47cb5ddde7c8dc3592cb60af1d9bf578f2c106cd6f1829ad29d94b310571844ff12d4380ef5361b59947bc9d495a86120adfb3edd9b541f45d37daf49e8d538ec8b3e2d887279bebf0d9a2bc5b47dcadbf6beb55af666ac914fb8c568a7d9beabdc6d51da82a9cd78b67a7e610a6cdfacabd155e73e2ae793e228da01ba8fb3cbf4257af3a9c8bab72fd275ead6d365c9f158d34579f66613cc38f2f312664f20505de13ca9cd322dac1e2d57667988a1c333b34c76cddf82495b3d3e3915af591ffc450ea1e36b251d83c9ad326cc47f753e8f1a0dca853cd69ccebab6fd9e52bc95ffa55c171)
(pk 7 17 0xdfcf13057962ab934f99a78cc22266a4f19c29bd9932bd0ad5655ea9a676a732af35532e8d9f1e69fd2f3a8ababd559a7c64b4d8917234dc9d50fc6bd2aa29e607e7af50e26eccf339b7d1aa37e244d33e53f9c76870ce7afd44948bff0f76aae9c49e6f2629f428f2a7ca79a65957fc7fef45655fe99e0536ced7e55c1))
(br 122
(pk 7 23 0x5f84d3954f23b6144f4dd9924ed376a28dfa6cece7cb6ae72ad9b5deb3372ad26559f5d8cfa2436dcd3e65ce0f46b75373cffceb3cb116e5fad2e73ed64e289ed7af5bf6ff98882b327596b6e0f67af4f3c61f16796718d3142bd0925cb2fffe9f2e772b3894f821ca7cdfd27148e54cb158b5fcf32ab5e9b9f66fb2faceb609887f28b337cb6bd71a7d9665e53ed9531d5)
(pk 9 25 0xd7b15eb4d0e51c137d3702869de4b9d3f94a73569e5cb1d914aadd0253f94b753653e091688cbafca8ef94e218537ecc66a7f22b05eaa7c27184b4ec46e1e725a7cac7d1e15b95e68f2a983e766790911218640272ae79107d7e1df5a34d820f37d0a53bc969739a67c1f0488e50c9050e58c8efe303d2bd57e26211699b56212dce2790f8251b9bebf63133cbcce5eaa6c7f18de6b43243655da15e69ec2287e563043be455f844aaa272b4f384cb9655a27c9e17f47d69c18f4c6389e5d9970be25ee753679477791e28d37c3be0f8ed4f99eb0028886ebd0adbaf5ca2969b05ef31131fe893befccaf338a9c3bee56cf0acc422fd85011cb9f2787cbc96b05b627943e42aa67ab521867fe114c69b96cf626ecd95552158bb43b8d02337ff8df871fccb176bfccd39372a8aa3262cd08a578c52bd9a11a6dcc63d7811d79dacb235cdb7d45a62cb0ccf9d980acb698953eb26202a1dc6bf2ab2d6bd54e25e5d5)))
(br 159
(br 121
(pk 8 31 0x185e4669d536ab218a6b2cd29b4ff5af595fc99014e573742896cb1dc65fa032fdcd9ba77b3e4812eeeb32dafd8666e93b98e6097f07dfa19bb91fff8a6c0a790f24b3d6cc2668f2eeab4da2ed67ad950a9295efdc11844b05fba465fbb4a6ef349c4b2dc383bbcbf87c96e7a75c6fec3c2f73a9b49c997eb5e0325dbfcdc33ffa1c3bbc8f3377fd3eb6bd023b9953f8ce7dd4fd4fada2edaf1e7ac9f48a4e32bd55)
(br 109
(pk 8 22 0xddff1a645193a93c66e37d5e4be419d2aec414671bb24aecc9cce467a716a7d8242adb254e7dea93734e985ad521c16315ddf4b557a453e6f98c099e792167f28cf3df24a434e99b3f6260f112b1e64379029e6db0af1765380353e78afaa334943e08fe5d31f8c017f750be9d3ce1bfcb8cc14aed38f233f8f203913cffe37cf3c119e7c27e9fcc67318f979c2e5dc1934e98bbcb)
(br 110
(pk 6 16 0x2d23ccb80a538f04ea35f697a57d31ccbb3937c5a5d1693783bfe5fc2abb9150e02aaf2bb8c98420277db34c9bcfb0c6422cb)
(br 103
(pk 9 27 0x30c2d26e5566697c73b6245fd863717f04054e0fb758f1cf114e56c0f17c731f6740e3fa3ce72789107dfddadb3078f1c47bf8a6cf31db67c5867314c6e39c0e0da5f3751ec793e509e7e7098cf0786d5af04c138bbbceff98d27a7c6e65c1b88a53043c9c9f8bbc881f491915941095f04f233bf568f327927b1a6e03a460b2260a9c8a9bed8a62eb0d9ef319274fec72db3ce45d01866cb5fda4b6a0a450c976633a932db3e46e7767bce029fe48bcd9e7252b3a82ef042ff1e38abc1430bed33f60c9b9c5b01b2af3a6e111ff3bc0fe73877f18ae1f8ecd7ca1f53bc777ce78e3029327f04717530444720327e7427b6661ff4cd78d37703b0f3cb51e87d60a07cfb6f1de70967cfd87ed9eea7c9b75dbf66ea7308eef207815eb369f7e865e743e80ccf98f4cf27ed4f279147f7980d3a3c98c0322c883f6453abfb9115e64dbe0d65f79cb68f03b8d3a1113cb)
(pk 8 26 0xaac66ffd31c60f7747d4943f6b2a07f0563a4effbb3c11fe678111ec725be4b67b23ddc1f1d4cc60e6c679a1999cf32fa679e79bf53f37d31fba6bd3bb2ac1550cd81d32baaf2a65a2a915c49f0af43ac81f951570527ccccfc8dbe1134c4b9e2a9981c298cf233770582a4f7c8c93e48dac02f355019823f73afe1233eab2503a49686625c783e6f9b671a7c8a12d77a69c28ab9500d3a0cbe40e3fd3b2729dcc3dfcb1845fd9ee49d3041e202b58cc7fbac8a25a6ec70e36b63f6613be47fe1bb1c8a9bbac4b2f982c79d32a556f806367cc1576593053604414023273f30a1594dc775765595dac15c633e98ff4ea145d914ed9205)))))
(br 93
(pk 4 10 0x772280a256beb1f7b968447fd331)
(br 167
(pk 9 27 0x336493d756c892d5c7cc67cd51b3115f65eafb7e97d7f759e46a6a8d4b66e796bf32a2c61bd7d63ed33166ec97d8af7bc1e915fbf748cf12ec9280693c4adf3f965bd3a915f96bb9c00a7f02295899dee37f4c17cfecf3533d128fbc113546ccbbb27a9fe2be50809dc89e923bc8a2bc77079cc2dfd4579ecc745671d74bd5fcfd9d0f2929124ad7f5758649f53b9c918af31806114edf9257eeb0103a2bdee4fc892bd8de7627a8cb924eab9b92d23e5b11f01bdc5bed228ea4b7f638fe4c52c3115be3fc9e37d88fe5bf787b39d1314dddb7e7fd67079cdaa6f988069b7ea4f57556c3aec7f1f60327b1ce66fafd56072d493959167bf67c586f2250b55fcf884ecf15e095935fa4674d7b54a313c1e6ffac78598a53bd9ea2f31cdbfa637c0a09fbfbc2fffc6fb97e85f623b4480c264fb7cc5ef515b048df12d15ff7bcef278e447ddaff7e2288f929326fdfb3cec311df3ba1c054dc0779cdbf609cc8854ee334b91b77ff701efc7f921ff49a77ecf8c780f33ad2ff36f2646f73923ebf6197e765b9d0d448d4e5ed1e3dea98fb4b6e211edfe4f29d1f0e5a8a6dfe9fb7396827a73653e123f5e09e94e969c9f117cd50f4469f99dfae5)
(pk 8 28 0x608c6f5133ec753fbd73675f9b6e499ba199ed426e4a724f5d10d58cf3991898f48625d8106e79e3e3fde80ad05f60bd4f2fd2eca98198125bd538dc33b10ceb4020ffbdc469c15919c72b2c1637ed7675af4eb5e8d6267f19dfab479ad9f6bce5ea7929d8e500ad2f3113d15fccbb5e6f3119c33cfbd54d88bd9149a7910567982d47b294f98c4acc14c93f4d8ccc14a3fd84c1bd19ced6122e98797b6f1ef4982305fd56c7536d32fbdc7ff982fe0b11fdf2e4f3639e74d98bdeca4cb396d75b19ef791fd143bea6c79ab197079fd3e3fdf2624a338c5cd39a6c1799c98a9dba79cafb095c53e73af77)))))))
(br 113
(br 105
(pk 8 27 0x13d27f539d55232f5d8ee4c794fbd8ee051679d11fff78c9f49cf33f0893cd163b513d2492c27953f444021129dddda3b2abf59e856a8f534123db21e56b8c76f353936fc3b9c63c8beeefe4a297e89111ad5adff38ea413ceb3c4d1f5951eafd0a01abb0e133ca4ec36108b4c949909d3ef527d8daa551eafd650afb15603e5adb4f897f5053d4163fe393e4c771104fe6b23bc3f18ff16017683ec32d7abe427d367b35ff1eafd5c323f)
(br 151
(pk 9 28 0x2a401078fe3b418ce0202a49ccbbddd562462c609112a4bb271e43b7f872a412191ada10dd67398baf5269910c32113faa41cf5cb5faf4938647a0f82474c42247876fc112907567b4b3962ce59c4631d549742eafc32754c8bf799dcf1e726193fb0be4d57ecb539f6bd3183e2718864a3240e8f6a9e7db28b514d9ebd33f6ec307d7e31e58c67f7700dc87b5ea2dbbce29c4ee9e79231bf8c7f4e2c22166d063f6a8e2bd028d1e4c68d1fa82b37e63f821a73cb95aac6707d8c7f594dd06c262226afd18c917be6bbdaf6aa361c7c9ab15176b0c294e923cc38ff4db54f3b146bb9566a770131e58a76313823ec6c27dd38b3673e2f3a6e07f955b0d9b1fb55fa438149352e8dd0eb54efa8fb469eceea28361798fc052736e0f83c4ee7912357f73c605f59cfe753d8674caadf6ca9f2c6c2a23b174aaee49f550614cab62cb0ca8d918e6cdd1baf2ee8f659550a4210879778f872c82ed77ada9bacb8c4c9087191678fcb4eb8cab241f3f03fdb9be7f8f31e89669d23c98f552155dfe433b161a9cd59e51e30bbdfc4229a0d867b0fb99f)
(br 108
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 69
(pk 7 27 0xfe3f9eef91cb3945be4372657d21c16793bb0d520479b39327309c941ed5cbe72735b5e683185fde5af63086cb363fc9e32446454c8b7cffa2c99719ce7e937d45d12ca9541ffc6d7bcd7f17fdda72a0acaa2d889257e3395908864ee85539551ecf9399e76bf)
(pk 9 33 0x12573106cd8fa7cb23af938aa5442732cfb2d2ccdce2a7b29bb2ce29f655b72d138f236aa4996615223505997af1f784139db19548b00a79129f9209491db5e190dc7fb3c7edc8c4e40158d900c42caa4934f453a4b32193b9ce6cb3c729a7db7ce30937c13e58edda21fd1c6f389493900db72d6550a110cb3c6963edf0ce13637fd9e099f268eecaa5a6edcb32cf4ba318fb3d1753e33885249b1a24e2fb1a4df8ae22c998de70896b4a4f1811c4b3c70e798e3b398c05af6ebecb4a2e41e38b9bfe928b6937c32ee4936f52f3bccfb2741e4bc491a57ec0e5a7c4162ef13ace4fe6c49319e258feb9621c9df86e2fde70ca88855d3dc92fc789f1ddc968647bcb664c2ca816cc864fbb21cb19f6cccdc38bbcfa38ddc4ac775de5a13b36cc867cc631ce580ccb3b844321373af0863c8f1df8c42047db32762455ff4488f2c93f1f96658c892e726f9e59e323f5ebec92a93f1a09877f))))))
(br 169
(br 102
(pk 4 10 0xcbdebe4f6fec35586f9771d96ca628f)
(br 119
(pk 8 26 0xf58f9e6c3b53fb7cdd9b1dc61165e51db9bb6924161253231ca4f08a949f05146703e6e0c52591932b5a3d0affaa70729740f71a68c3274c0f7981632d326276eb08865e44926e0c39263493885a68d4388d09bce8e5628f32e21e34ba665530987cd2fe10e6cf2718be72b492324d65fb9828f611fe035a62e82324c8a1cf2713ec19e8a6e1e26e5997da115b80cfb8ff4c8ed82bad567f6380d699a69d4df8cca5d2898879241660c2885932726ea9b2c234e29f0b4b34b41f6651e3fc5220a058ce6a93bac2dc1669e4d4c47fa707c4d9902c67ed1c635a69bb2d0e1392ae0cb0bac06b8cfb34d8b2cae8d79fe866f7006b12361d9affaa53a26058213ee8abb8b4b2c26e36dcfe45723b63)
(br 115
(pk 9 26 0x144cca4f0af722f368f0c9dbaa113d50b0e51479a1c1439e46bca7bb08ecc4e68f6846b43bb8eecfcdb09681d1e4daf2a63b842cb8688ee0b3361b54e9b8c84412cb7cdf591eca61a2f649ff46535991bd9537a96844b6665f5479098d7ef0e22307d1a7e43b558c6eb8bfedb691d9ec7b6a5a343e67b016717eaa61932e76efdbdeef8ee6de97ca3c6d07c2be85facaf77692cb680c3b246f10783e25f9d8704b6de84b0aaf731af12ef60c3ea8a47cdff4da650ee897612dbbc6fde91a22e4558cda83e5ba6ec25583e55fcf58cd6ac62128e935444eb79757f329844f1cbd62bad55e0a6e7916fb8affa2eca98b78d1acc1633cd9b62758fe1c8b21fdf5489eca227b96e3d9d5ba264a736bc26f2e235ab696512ad30588d6d51e61d3bc798d77e329e3d81c4ccfc33575aa13bbc9885acd9a9adcc0f7ebad443b6aae98afafb329ecd479e5ccadaebf5329f8d5ea5b7a7a87591997d51eebf89ad14629a66cd205fa9ddb6d5399be4d358f194ec9a6a137722974f78b0e4ecc4d58f2c75b187584e46eb1adc1ecd90ef2cb18d883ba3ea6a39fd0ee34727e3bbf5ba621112d274ddeb1e3fa9ea73ce5237540d)
(pk 6 20 0xe3cf38974717b574cf071c71f1c5147f92ab18c3e4d3cb2dea626a8f1263cec79ca65d5))))
(br 92
(br 115
(br 211
(pk 9 29 0x949b4ecf0dd77cf61b453ba51a79f35d654e3036abcf17fc9916e2e72c6538828c82bc7c75adda8f20b65697683e77658193be9bb4458b2a4ffe579f6676948b70472991ddeb6e7304776ee9adcc12f872c1ca4510c78fe3fe0b8c2b65932728bcd84dc165c0ac9a177c997793189bb36f8fb34dc9dc660af26a3d9b24f2e8f794a0dd087dadcffbb8140e57822eadf36795a05fbc48b54e7732bccf889ea9650dc0b6df04576515bb4ee9b83e8d550a97905a4f53deadfb2e76191bff02b5a05b3de75b9ff47f687f19aceb4216bc645b8f8f31aed1b8f8bced2db686ba0acdb3f899539eb44b690f9d643056b4577f08f18aaebca390ad9eca8b79f2cfcd269a2638732c7dd394ec62e82705e68742b102eaabf9c80a4fc5916fb00b969b8cbdba6655a5e479a71de1c8f3ecdf66d3effa6ea28b0ad144f8ad4e8b515729e53e2e347ff2b2ae3c12ba1539b852b96cd68aef20f908ca908b5dcbbcf20fa187f5a458acbbd968f105768ba5565393f05dcaffa5783e5adb1fa2cffc5dc6b6279d448f57f5f7079d346d38050f955951e8502d4f6466207cfc0d)
(pk 9 27 0xa266dfceb26a97bf3f073639733c952e3a78a9158a6a2df1fe2d69b66368549cad26c7cfb6bd27b19d418d4f2ed68c15a7da57e510b5e94a7889ec211fd539b430b7c7c114a853fbac75b1989e422874e75994842229a89e63c1b9d7f213ca627b61928c69ed7a9ccd9d87c516e9893089bbb6cad742d8bf50a6433937d5d3e24aa28f1cf0cc4767db5ec7c643ce3e7c436a4f7ab5e753ecf6ae82c5b016d7bc84172316cd3419bfffd4f0cf29a6a7ab936c68e4a47f5516f0e223eb2ce7516fe60599554b499399d8253e8ac12c495eca9de8f1f73c5c615a1da662799f7716e30565fcaacf65797a98a15956589b2e72ef5b47232d76fe62f91368f01de85174b9c9a3cdb5d63b6fdabaee4a3be929dea637fc37c32dac33e21df28efdad13e67bcbb87177eb16f5d72b6098dea4a3be93ff86557d87977759555db04791df63ecb59479682da85bf58443262048b775bf9327b71a1ce6e2b68e5e4c5dd3e53b19972ccdfa81a3f))
(br 119
(br 112
(pk 7 20 0x313adc49f07dc88a624d4f18a9ec8e9d0a1d067eb2ebfe8318ab80d0cebd870ff16d272267d80d1ea0d4f2121c9f62d222580d418ad648b15ad3db754527bfeb27d8ba53d5d3a1df350869ce56860f85d63ee1896bca154f3b)
(pk 9 27 0x720f9dacd9c89ad1170476f5d381645c927c64ca5229cb596a394ecf369b9157a05ab8ea2bd102c22ffa9de6cb0cbb47fa7cbe492be98fecd81a25650a2da27f506493d29c0ff58af94e3e361b6d6d429c69d06fd3ca3d8e41c9699955d2bcea05e08e72c57113ce06a7d88aec4a4a6e2580d4fa0cb6b1871f88986749329256d3d1ad38527f5fb21477cd345e58f63fd0c26f3e567907cfb0e34cd3ce5241f47b1cfb4fb4cf2c4394cbfe9f0ce240349ecbd24fb2e18ffd5c934e4f8c8caa1532018a42b699fc6669b2e6571c0778ba087cda6f3a48cd06a757348829ed1e723314becd3cb374a2b4fb8b38c26486176e31d6bc9a5266e539e4662eb8d3ec73632a1c2eb2673d8f38e751056951539973ecaed7dc2d1cada579245f58be93cfb3361b704796a3fc3d973c8e99cadc44b231ea1d069a094fa9d960341f3535fed27f49269e4077806059e700d4ed2a919b2d3a0599769b04fe924d0f4dc5d49e753b))
(br 151
(pk 8 26 0x1247f390ade6e3078471df2557593e056fecb0dca3a78e0f7698f1e1e67fcc991ca68feaa051a6246ad67637648f5942b71b0d27d928b6ec60eca28f41b362161b2cfd48651a1fc7fdd47b0c529d34c3d06018fe5f9f38dcbac0877ea19e07e5bfc0517d1e11468ac3bb2624f94dc407778091f95a3223e58cc43fe63b5908b2b75da3f92c4dd9a7473ff38cf43707ce6f50150a8d2abacc4e3876a71f9c6f845a91ff2d34c63fcf9524cd53a3fa9d3ef914c9f6a65c5d3bb0d8edfe08cc37ae78c7d60e27ecbb26e4a93f878f927dfddc3e336fe7202898ac029c88b2211f399e4d3c805f569a643b89a8ae5371cf583cc62fbce870140102888e72d3af5e31e58e6a02aaf66d889)
(br 103
(br 159
(pk 9 27 0xcaf35a7b2579dff18e057b5dbe55382548c9a67f8c65d2649de19721fb5e174dd7a5b3d8ce33e318237718ba4c9974c36be5278d62d4a7b39cf38c2e8ef575f25a269deff91f770be7fe9255900c3fdfc6722b2a19b3ebb79db665dfa4fb94ea1c05136f9e625cff780fbbbe5d44ffbf2cf33078d9e33a7d39174441687bceaeb6c539d5eb8d9ecb0892c58e5ef6081647f9c668b538a654d86ed23c33336fe7f8f3da4f165dff3366759cbd5ceca8163fb95488fbbad16d743389b0d9e757b129cb3c4461e096cee7367805b399e1e0585ca9805e79edfcc12199866e4438b08823e7f927d2effd1839e260590ce51a019b9cc2257638cb8924cb864262f967433d9dde765864b389a6eabfde3fba8b4e6a70c9e444a7631cd5d6db74b42e4538b04223586d658fe87173c49414d6b6cc0beb40a57a3eed59d377bcb68b307ac8b7779d96608c983ffcd98ef396cfe608dc5a5d806cb3ba57803719fc37f308a6fa4138b639970c8efc67be784fcecb08b991)
(br 171
(br 211
(pk 8 30 0x1f4dc7fa273492d65a9c22f305d99ddc0b0128e1b369b91f3996e925bef7eb2c227c8bb5ef39f1fcb42baf594b7df3e664fa5311a8d68b741f256503d68efee93166bc77173db1f7bb0d4e2f86b44983e4a3f631c4cbcafdf501e5231bd74c2ef77ea7cc7496722c5c7e8d69549971c58b1f0b78e9d198a6c36596aa4e62f98f944cc4743babfbbc8e6618221e57fb4ac87f265caee27bd4f92d4aa93dcf25a4c05bd48654d86f65efe80b625ec9c1304053e6f4c4d48afd2f56e5ee9b3cfc525eacb7bb9)
(br 173
(pk 5 13 0x66f6e38d119af4e4532759e5f5b9c77f7288bb4b2c71f5)
(pk 9 28 0x2cef3a2ce62f9683ecf07b6cb594c26721bf98024c6b3316994ee5b55e1b98d4eb39c816339683e89d47294028d3b9996bd79edfc23ff2264a43171164c43936513e935aa0d3dde94138bf319b3ca2e4f6134592e59a6337e8897a79132676216e53db3c3753bb4c603ee7bccf62430897c5a08d3b0cb700fb8fb33d7604d8ce2f3914cef7ada28fe205971fd16f9198998b3c5f3cf4c71f387f7167916f25a1b3490efbddda84da433c933d6fa9ef16af4bd0f3da1d5d9ef38b7ddb7f795dadc23f2576bd0285abdc19def515c576bfde4d243c9c524b55d3e81e1e2cda35af7a9296c4e2ce568b7a98cf7d77da4f9db7a6acf399982ed9404c67bcfd5df203dfe2c8b772e7134fa33bcd1a873fc6181fd27ca402b13d471bd60a2de6d793e87982f7aed1a24c4f608fec8fb5eb114b2e69357c9f2ee1d07c6b45c82ef8b7f0b899f62efd79e73e9efbd05c88ceed2c68d15cefee76e98a45f7e5c8a72dd1189e09f2113b98dec92c1fd0bede8dcee7db12ee398671639ec8fbe5ba2187cb57a66d2917b7044b4d53c5f25f1ef95e4f7998fd5ac13ed279aa35e6bd6e9edfc659e27cb88cc86c7c1f66cb52495bfddc7ff59d)))
(pk 8 30 0x7779577a997f7879576f97f1622e80f6871d471f0a4f5cf9f4291d164538ec63438eca299f0ce774d28ffc1d078d5be63bfb907f6a5b958f8fee432cd874962d521779326bfe9b8be1906b3c49a9cea29a4f619321979318333e4a733a388d169a6aa25bb95ef664579c9912b4eaa41e5767b4c9d3ceffef17c8bf71cb7c8f4a768ba4b940cb9d2177a696eed5e9ebe64cb2af1685ef32bfe5d0288affa2da1261e49b127c5d6391)))
(br 183
(pk 7 28 0x76eddb63fdda7345bf5063f9f86586f7b3cdf438feae1fe58fec63fd48ce2e77722c5d379f46860ad0c9b7631ff1ccb373073c67ad8b9f0670c9fb2cb05dcfdc3fa9c940b37d1f31afa0f2db2cea113b9ccf68d3d07f3e43934ddda8d0ba64cfeb)
(pk 9 39 0x1bfd822d9e55a50f3e42adc9f795e93eaeaec7f8719f1346b047acf2a95d4f635a93c9fa702cf7cb08bacf72a8c88619d319e47d16b405aa8aaae2df7658ce11759f92255d7bf42afbad654d168d3ed2790d7a110cb95bac7e05897da0fe3971082a2f2bee3899e7d1abd1acb73cbada6ee2a8ce756bd37538eb0645459bee30150af721f2cee5727c1f2ba3c5d90b4dfaed92196d33e855b7ddfa0584432bd769f6aec0bb6d5747a4bbbac0dcbb5767e0efeea7cfb496d16bd19cf2b2bca7bc683ccba6652d657ecd13ccbb2a929f5faaef071cc8c7e8f42b75167d8163f71bb33ca0da6735ac1e7b5383ed2f947cf85de6ca45ab84e7d0e24d8ccdc9e4575e09dc3fed1fef380a9918e3e248837192ec0b0bb9428f71ad67549ec715c415065b88553ee8bc1305164b2f76e07b7c5ceee7fd6ce366c7121fcb48b722ad10e4f3cbf97b0ecb9f02214d301ca2ab7f8c8ce879f72b3de49d987c1e0ce542a814583cdf19d372d9cd0a7b07dc60b49e678167baa81fe65b26516eeeb6582e7ed3ef0322d719f69bb42e82d7a3d49ecb08badef2bd9))))))
(br 71
(br 190
(br 118
(pk 8 30 0x122cf0b755e0a4eca96d9f69977abb7912098330532bd133947a157824d17c94e74e71f704e643fdee3d76aac378d43f19550a22cd225e4c1ab47982dd12d163589b88cdf47bfb323cb04eb94aa55b2fb9994a6e81a87a3305d6c4ab00d713b11483034ae055d0cb4f77def311d8f273034ccd75579645a9c06896f7a14ce0ceca535b9d44056d6fdad28c07dc594b5fd6d65b8c673cfe8c4c18b00ce372bd304e72537d9edd63)
(pk 9 30 0x182631114c373e2ed18e8aac8645e329d94953a432dc993ad24a69512a63ae8932194e0be300c1fe4d958ee49a65a31238e8e79be5199776af47fa6e3d428e2267b67b4b4d8394df7f289fd54538895cfb2a61df51114719fd8c4e09a74f10eff5aae7c1adfc9a9d0444c7a54ddaa3e3665a59ef22bb4aade709da7cb824d25a3c7589049ff8cbda3132a9c613e09c74d877d1eb402e27a74dc7fb4c727a5b954f2c618b1e78829be7f4696877c0bb2f78cac53e0f95c01582d36226cf27d8069f0efd393546cff7027092ddef76a6e4da4864d2bb3c437f6fda7cb9cec65a775c38254e06800e9ca74ce555969ef46452dc19f2896f7de934f54fab9961c120b01e9d1313665c9aed2ba7d7b4ee5605bdeeb7932a8cec13747651f963eda5eaaecf20ffe9163c81a01afedd31b042281624aea6cc6c13cb7ec7901abda722f2cbbf278ff56c343f181))
(br 167
(pk 5 16 0xa2257a7b1ce72ab09c7bce0753c3223c9bb82b2fac9ef4a3d)
(br 151
(pk 6 14 0xe404c6a95588763a8bf932a7d47322ed18deac4191bf930bb7c91a91768f9daf503c18c40e1e0c9ce78f563e3)
(pk 9 32 0x27cb495e7f719c7fbb57a9b80a8321dbe8b6bd1a110e3f92d00e779225aa316015bed7aa4ca9f4a72243981382ee2b0785d1662a2f3e7bde9737ef03b2aac3a4ca6ecf2ba2c6779d52e2301506723fd1a6f81d0b8a7166396ea9684aecabd1680d1663823cc79c957ef13d671fe90e43e0a9c64015bc933cff33bf05fa4f8c8ff7ba6e00d5cf7f680a38def47f1e203fde4b029f1898b24ee4c1623ce2b7bc2f9e2bb7c085d83d1a872bb1e202bf57d319cd06726f9e81739b74f7f2d78654f1322cff3058c5bc60aef41179c15ad07cce137022bfd056f73c8d794912f89fcd80adf0e4571a6e9e807a2f04568fed1bf0e45b04ae3fe25f37cc64b0c1cd80f5b5e0f7e85d37f797a9afe2df51d994b66bd2b994f400f2d3c5ee5728d20cec72b02f0614624b2689f568445f1feed12d0aa7a9cc4fb9f04927cd95c9a9f0c8963d9b8b59b79049c80ff9c0f97d8856c6316dc5f015063f80a8325a3c244ce09532183e7932e2126b36192bfb81f2dab7f44e1695d4f71b6e8707d8d9e7f3ce7f46fb8bb3af36059bed7bf5ef29e13bfee3c1b2304eb2d010bc38acc4cb45656a7acbde3b393f))))
(pk 9 26 0x1d68f8fcfc5251e72ae81d52c321cc6920166e0f199262c6f936bf9e50a939b5a23e48c894339e3f98c5b927507a6e72abd9b49db68b258cf122216d947b1f397a8b2269c37e7ce516f57bc9cb15c63871f9e9163fcdf19cf26ab6a7d4396dea8d1eacfe84cdf3b19709c9d1aa7877247f9d70a259d70ef713e8b5740eb2c392324fbcf96111162b07b368d3ed5c3b2f44bb5ef8209c9c938ec7f87fe89c22dd9f58b73d96058ac76c9e6e0cd121c45ee3b021da1d2702b65d371fe3b7ac967bf5820ac0fbc9b8be0ee487325fab2bbce2873cababd24e089cdf099f9f602f7a69f2938b73c4c7567a4fdd14c878f7e808ed45ef1e934d5dc134382347bf817e7c9752071af9c727f1909948e58eee0111096293991008487b3c0d0757754bd7ac06b1f65934aec06d953d0a925926c637926f1afd2f409f2035560f9abd46b23529824c13af49658f57b4e3f3044e6be1c8df7e3)))))))))))),
(br 139
(br 105
(br 183
(br 137
(pk 9 29 0x216ab6a50596ab6ae3264962a78c69b5761b24a5129f896fa7be8fac9416131074d18b0b8c7a26f6e28045e83495b9c7fa039084c5cb68ae0436ffa4e2117a48fd87dc85bdc54c2fd53bb31985d642a1b67c28248ad5bb60d8e171ae284121679c91c151b11e148f8a9907ba1b7eb3c83074899e73db16d59b68e26ffc73153d35d4142dff2b81692833f3b5645d8d3dff3aa956ed3b4c3356ed92cd9e72476549dff39da4c1b2f6daa8cc27c62be5d7c070a75d82eb5d8a7ad46b3be12f19998ab331405caf7f84c675748e73a3c622ec32e71094fee15178d64e5164c324671096e2dd3d28be2635c542b0c04e31551054d6ac538396c42cf63e43af85b4acacf1fb5910a77c4ab712c971abea202c3ed1cd9b1e47841dd0cd8bdd0a47ce615678be8680abec35135598d5c8d4abcd1b7507586171cea26a1309b56e852dd4a23eea0261f9c4be312b910c0e424738d448edb5f5fa2a79d243c515acf48a6d539bbb65562b1cf72dd24c58a94921e1516a39e83b1f4b)
(br 181
(pk 8 26 0x6ed16184d280b6a770940c2f8d5d63e8f0da35251b2a83cfe71813c764ea6e8d9dce60f7a9fd8faba8fc76d9ba8e010dad1d526fc5fe4786c39c01b54ef8038f2be36eafd2be03b53f811cc84dbc70739f8813561d7402ee2ba056875c7f1483f5ab21a1b2514c24d54b6565b916aad4140d24fc2f8ea04b4e31b239fc946b968af435ef8fd03092ab1483ca7384256016b5566debe47556d892f7553bcda42caa4d80713fe8b4aa26d762abea771d2c1383dff5b5b6f7c0862fbf6da0a3ab0de9efe51275532e853bbdc033a8148d6f3d)
(br 93
(pk 8 21 0x57492cd2cc586751e9bc62654f4a08e6948ffb8f50ddd18a14b71bb2734e2be0d184f4c76c0f6caf709bcee57499387eb6bf7b4f7c9a04c226dfaa76b8086d5607139855da48cecd3b80584eadfe5b9c98d3a4fcac01139efe1538ce76aab2a2a9332700ab8070c63245535fe93eff39ca61121564eb6b1c7e6226c677b85dd980ac1aa72b8b7098fcbae333dd54b14be33db25914b938dfcb226be7fc271fabe7f2bb0dda12b303)
(br 60
(pk 8 28 0x9eacc73bcebf21b2c950335638b6527547b0c2dd9cd49c2e1047adb19928b4099b8675e300abf56590d9fa7a85f5009d5fcab1d72cb33fbf466594a3a9e8d75b812bfcac599361ebb897087a7f19a0c5c3c6a0dfa80a15eea71d4f4afa0dfaf562b749b17415e4ac43d5aa8898bc4b07b1c86c3d2b79cea8f16a56e8848ebf3fd2c14aab084cc3ea7a623f8116cfed4c2bf2db7714cf55e195f12130d8f424fedb599dc095af3d2eba0d5d6ad867f1d44a257e7f10f19565fe172adca9621696d757d8a42e9c04f40618b354e3176813f616756ef19c8695ffc274d217da8541a9d8af519cf47fd546b86ba1097e5)
(br 49
(pk 8 22 0x20c08024c0f658084e00dcda56aeb53fbd6ad0a2bfee6a855382dc0a9d4dbfeb6b5d54c4830e45ebef73893f8794e9af5137f54bb2ca15426ce114e02b3558a58e250761a960dba9037a90f1824aa859cd7e7f71bd44d8066f505844d4aa5a06213f0b7ddea7aa3b2a770c9bce57ecf2cc4e59954a996c7ec2832e74ef7e91e217654ee656c87827098ab6dae9663f2be670a41c59ba90ade5af4ad849b0a49696036522741b3c0b5b45113d2cc285ba8ea053780c83429556e769ea2737b0a1675e33d)
(pk 8 24 0x184bf55ba8fc7520d53dfa593a89167962dc08eac46edfd2cc2334c75d4bc50d80a532e0612d93ab2c370a0ce621b613d3517a4b2a57ca09772c84c48d72c7e2a9e9962adfb1c423d47b74e4feea166befd49d554e138f46c2ae5709caf28eb4b0064bb83f6149559a852595a7abf3faa808a4be85816fd2d6ac5093fafd34dbdf4af84bde454141e4c73860701c72276ca2c77e84b0c0e271541bc24ef629eabe9161e545a41a4817730e5308f58edb3f9357f4bae8fedd1df2cb236f5612f008044e659076d0c85d56a765920965bd4327f0b97f80484dd3f1c9993684e39acdfa3985c1deaa58ee83ff8eb953d32d1edd2d1fb34bc06b9ccb29602753de3))))))
(br 213
(br 171
(br 137
(pk 8 23 0x309a9849b2dd9a339bc4d492162df0f4aac62cf505676a42c6cb39a00f5e9c7e0174f4d826cb4d6bb6e6f0953616eccaeb21783395836b7b58c584cafe8f4df8a2bd7c92fd09d7dff5153c3b2d4db35067342b1cc52b5cd7aec3be02dba16355052088bee51e10b8d495ef0e7680a16af94267fc526559b5b6ce52808b676a3eb3884afddf4efe900f674332d11ba7b953750b1baac36ea35c06cac550565401b6cf6e832c9f8fd0cfda6d98078a24d37ae12f0ed94dd421df36cfc87ff3dd5cb22f4b)
(br 115
(pk 7 18 0x275422942c252aa1697ba1b841384b91053116eed2d228fc5bc29367fcc5453d309a64db7a062b84d7c03ee90ba23d5f84eed53649d73f98a4242defa424d35f753f5855f1b3fe57576a0aed3ab4d24e5270de5)
(br 93
(pk 7 18 0x24a286e9cbf0253acd2cc144d4b3d006ea5394ed5fc7516e9220d3f2b04cab8f564374e6f6be930c9c49b220d3ab6da70b1affed2967e1dc673ac2c3804bf3d81848dfb5153d15032822d26d86048ba73f4ce22c2c872062467c243e7b5c69e18ce9239c2c73a2251386cfeea0161538ce8557ca228ae875b989fc1b75134fceda586a8a5b8906f2b5f)
(br 60
(pk 8 25 0x1a7ae125a26dda1b1090b024af0b8ce22c2d5d9d729bca717cc40436bf69c216e7344b7f4a7ab007fe1394e33bddfac20bf6dff952710ac8826f6bfc62777ea162569384e122dca3be09d97031a4b709c9d5db8a6582e42c9b8714771b09ba7049083be950a0bd7c1df31a5984c729aecb4d986066531097530b794d82f0b1336441659bcf4c255d3bf5a65bbb442a6d0303a5622b17ea4e13a6544ff90bd2afb2a367fd0d8e6522f6936626482348d93623c44deff30eac02d76ff5396eca9dd56ea20d1427618cc86cf8fa1dd15739da42db8aeed6dc2ea34b114aec09881631d721adaaf997fa2dc5121674512094d42a82a752cfe93b91d5bc0bd13539638827a03)
(pk 8 22 0x41ed0dd2837b58c7c362651b55a894f962f89b3a8138904aa641d5a9c4110b4a3f57654d75b9bce57da4c2d637e7fd650e6989cb7379e98639c918be294efaac4d7e5b9884fe82e85988fc6236abf50094e7aee62b3544eb4b0b74d98bf47ac2267d43626967c57a86daed7f877cc27e212efc38b6ea3fc577dfb0b008828f74253d567701536b402dfa402655dde99186c5ead44ce132e9ca2c354c01cbab09c02ff953559cd4ecaba87a94f2c8443aa64a8ef53aad275b427c70574788100897e895eff32d0e139e8f5fd6f1bccf4a7e43b909a87d2ca84e0222d7c6a1bdfb1ce66f3f837ea134eb250eafbf5ee7a629be4eb9cb35b7a92afce66a1ba1ac8d27638cce44d3d3b5bc4fa05876e4f1ca7f6d9043d3795e9603)))))
(br 201
(pk 9 26 0xe550a1a0aff7b226e1c1e4589c8bc504e5d2c9765b7b4dbff8b6aaa53d06c1bdbe78abe71989a24f67650f9665841c7c312467cb2a8b71b12154542ae26c8ccdf060784f7e2539a5b28dba765807784e257ae7ff28af2bcecc84ecc9b1c8ae0eedaf8cb070594eca3665c532dbc8b3fe7aaa05793e93435963367a48861dd45fe994b24e1f2426db68caa576790e66659f924b6d18cc7a03a0d96e47f6413afdb6cf0b8fbcb0f7f50fff21643b2d67146620afd2ba48936c2f0d20d47948509c8b1728f2c257a3f1bc2391e8ee4dda1714bab2ad6e76b5237dc17873b70d0b072c906877224ab1effccddd1c8273d5fad169f6e56ed6db0ce5a57e772ac3f2ca7169ea52bf9e350481eaac2b9c131a876588496499e0b83c0c5ce929f42ecb3eda6125712b4c3f299e72435f666041b3df2ccb62a151a710d9552acb489b568363a1af39976b6dd4b32c695bed83d0d59489e80ed466720579c9a76cb396337fe1ccf0da25bfedb43586a2264a0eef28345f97)
(br 177
(pk 9 29 0xc40ded8bc61eac662662f06a48fcc1a7fa320cbb2a85b345003c1b061b5f56d2aa48fc48fe60dd0a364e43b97abcde67a70dd5e272ab06a4e024572ea6ccaf665ad262af9a5fcfd61806073157e1c3fc29fed9b796518936e0651947b78a349536184c6c037aed8fd3eb973bd582734c0fb65b6484aac2e3f65c582742d9613940155afc875d0d92b0b2c495ce031f989453e9e9a6fb72f069a09b16e5c1c243d0f43916aac36952d962620d918412209330661d31240aa603e580e4209cf573906c4133e93e9989a0909d13edabc68cc76783d3ed90ff154d0641d9f36632dbc751395595d9882558904d7c6cca553f5bc4132894191f563bd2cfe09ccdf6613a80bd412428553b069ea36938272a451bc82ab1e9fc0629f6d6486122cb6e9d946dbfd0ad78d0b9da68d41a489766b2ca8f4de853f2af6df2e5d)
(pk 9 33 0x306d4b512eef6a25350700eaee78cb0c6deabbbc15e7513415e94048a52f97217272b90b8761e905d8d9d63c5b0bb1b5a138481ea33bbd4073d653ae58139ee8467bb4ea7aa59151e139cdcb9742565a4eaea9b10a8c1e8fa552ed4b57cff857b422e9ac9db59182b2c4d3d4356d1f47e8498a160f2be7a4b1ce61ead28d283889e95d47e252cc64cb0dfa98eaa1e87b962703e971628982b6c1e7a8b37adbb32b84e550947ac996ea0f52908b636ae81e6aabdcbe90f74cdba2c94fc7fd41a6a6f435f645e6aa18322d0eb213d58a3038063d6dc4a15e9de1bb970f49b5b67aa1397c75dde55e5d619554b558b89483869300e6a5b8680662450dac77ebd4376eb055f42da1db76e80c4b9493d0d072a7b6dfe171f90c4c0afcb7f33cfe66296950e17219b6ea2d1b0ca3eb1f3370c289eb4ad7a452b83da6bea1d46175bd234d2c199e4c5d55a3c66cb9130505e446b16f539923a55665acc18b20fcb922664182644131609d1e5245166694b217a59170d098634b8b7ff39e717494071b698fd467f01e2c7f419541e29a8af50b21b4b0c4d9e3376ba8f50ecbbf))))
(br 208
(br 171
(br 137
(pk 7 23 0x4abeeeb342a1b882736dc93440b012ce9197b51f219864d90e33838ff1083b74957c4d0ecad4d2151b022d2d0db58558f650e7ff2ad141536a1f6ea74d147dade352dd24b620b29d46b8661a521f496b246a28f8d5675123b88ea361072bb61042095c25c8b6c2e874cb5c15e6132e1d197d5ce17f6661968a5ae2f16e0e33d916b0dbc15429f867726bc9cb)
(br 115
(pk 6 20 0x30b173c0bd2cd137fe26d3647cd23be125de255a69211c5865b0a435ff71190c372566bf5ae927a492d2ef395b41c05c0c26ee49cc5a6f776a4e5053dd69751d6be2d651b)
(pk 9 26 0x3520c6ca7f730c5d96753b9fa05031fa99ca04ec4eef73a929e867349048416d370fafdedfdfdf50d9dc77a720fb4717535c49fb94f5627e9f73c4fd0965338b735e9d94c69b1861f5694e2d8b7682f9e4d83bedb30bbd4ff033f44d09c2431cecd256522989d4a27da78d388715118c4a0f6bf44233a9e1cfd85169f9cca716e1228c5bbd9a77651a533fa6165cde5ce53b6e430b91d446743477ca8b149bc6d8e09727eeff18ba89506213df496ea59a81136b13b49b0937973b1c524af353f8481656ff208c494fcff9bd4e5b9ddee5e3fa10729db4b1f68a753d018ea41b5c83241735d9700d950e19ab8aeea69211fb7526be0873d6a5b44cb74b4e038b74d4af76a4812d02e991b09b038b46d0e9233e501c8f8f58e136b74827132b87bda4c8826f32e1ed2c5ba52bec4c793b630e9c277bace13b6067ea4adaed1055f16e9a26b0b1851874eaf86dd4654540d0ed312313f8d026c806becf2ce11cd2c433d398252913dbaea61ca39899098659afe9349fab46c920dad693f1c9ccd74c5762b0a9d0a6f698852594524115)))
(br 165
(pk 8 25 0x14fa44e8562b4d1ed084e685d6d23a45968681fcb9460f52d8ed365c252c30c71b6eada8f48a1ac252038b80f964c98e94a3578a9e1922caa5a39742f0781c0f4a0962a85b772e661485dd93f16be5ce5509864adb9a8782644f57d80f5d12a388f0d01c8fb755d357a84e4a364fa0fcb830a4b22ee5d96910465b04998fd479e7f05c2faa83cd452b596c3fbdf1cf64941ccddb947a6138e4cca3ca00aac928c1e7e23e51839dc05972c576496bb2a35b47e33b0b1d1ac557d037aafa1b3b8901e4c2f4b8b)
(br 177
(pk 9 22 0x2db0928062f6999b8636cb4532cc5e6890be9608306ea09cb04e285312a1b9ba408f24bbd4b3fc7e68ce7e239cd5a58a0e34879f6ae8e2040317854ea423101ca24c781da6be5a556790cd51626a992407c5d92db8402522413c151629071069201aa72705224bc0f7501cb62f3aed94e924134c530e2d7a7973f999856d2dc672a84bdf7e82fea152d1ceafa146ca09ee83858bc240b0497642cce250c9fdeaaea97248af6121ac5cbb2defad315cba498e68aa6f8516816622daf8d9ea73811909f84292afb5c2772e6237e5a8836ea65979540753bf8fe660b8a557a2d8407d306c4ecbb26d9fc2737e688a24738bc4932869fd840901ae709db60caa61790965cbad9efd047bf162e18fee6b282ee16d20f8a3dfb2622165424367e491344eb27750426b4db3f63ae596c75d23f652ac2d184fac5ee7722a4f0e26c290a525aec8cb89b0f0e31aaa65525bc4db646967d75230e7d83cf7e352742e981f4621f4ba966960de501f4ca366db42170701f490dae07d2cea273d)
(br 175
(pk 5 15 0xbbf4617db5dde2ec7e5acb5900c2a8cad1608c5ad25bcd)
(br 201
(pk 8 26 0xa328d6a3d24371fb1d0d542a26a538dbb50ea852546c707a2f3c24b48b7aa06853f1289c4a666aa5d904c19641715d243335d409261b0b89b354345f39bf544eb6b099281c925b84b266433547015b2471fa9692331735669bc1e5aed5af970df46173a986d6d26a208cc1e03b60bacabec705e353f88bb12c5a7783cb4d242f1448c296d68719048fcee6a5ad2b00da43f69e5c1eed09b85030396a82d757d0a095b9de8caf8115f1324b5ba87e69fd4909016f15d272e588e3523a1c15d21b9de8302e8376acb2d1d4b3adac71330a5dad964dda9119ad1441f4c1903a504e1e1a419845439d29543c388e7175fb7d49cd5444c66474186ca565526a1bb6690391cd4369110eb499643c4a2e413d)
(br 176
(pk 7 19 0x22deadd19a1c2e151167ab4dd4a65cb30ed82b861e9a8390624cb214ee963d0d5b2fa1967b08fd5f01c54dbad47928c7d4419e9170b2a9ddb64ca7cb23c48d84dcb88bb59e84957424a143)
(br 161
(pk 8 23 0x659e848dd17388a63d44f4a251e83b1c07493f3bb350d2a94e0b84d7d060119d5fca3616ad9bd7895d5f0918ed83e961f15b42cf8a538d19f6c7ceeae8362a538132da82316cf59a556da89307b7d5e2868952355e13a5a4e552ff17d4358eb64a1e83823669979e2d9f8b69655019ea5a0be5046a2cd51957423157cd5d40919c533bb35ba7351351e84e07136ca86ad955b6151328ef133)
(pk 9 35 0x10addf53a8bc15e03a4867123e7333e8bdde2083d07b625b0ca569213aca3c2e14c3225b7586a20e7cf264420f6595c3d0f5342bda61234b244a2e8317ed867e941a483d46b2173d86906e20c8960e3cd56cdbad32c9863e96545e2083f6c5fe9de4300dcb9d52564274785c4cb4ba07b9e0f09c4c2eb6bc45ebea77a3e806122e8968f65c88959f578270f413a1ba68caec3b1c5ba5809284996d2c3457b1c945cea1ea1a0f0963ec760a7565b98175b1e969334b29b62ea255639d51959690419c2eb66a92712daf825a436a59558e7500cbc546dc4d8e2ed6b07b0d68462d21b9e0190c5b0612b2abcea4a3fcd1b6b623d6c538302bd0d00ce701c643f43714cbbe83dcb9fc4dbcd2a853b26a0ae19b686d182aea31a235261ea1b22abc5d3890d5ba10b59f0d1040e26570933))))))))
(br 198
(br 171
(br 137
(pk 7 19 0x62b2c5ed2db0ce695bdac46937ee9203d7c6ba89d50db585fff49d8b4b24bfe9a52ce6d32845b0aa45b76389b6c20d2f12b26b2a3d43df465a6a1d5f7ea8f28a6cdba5ffc674a16dd0b43f6a891ed6330ab0c4c0e69cb26b1d0b65150e5a8b3d22c332e5b17187644dc402ea53f6ab84d8a42d2728cdb6fd16e47f4a1a71136fac32162af715c5c824380a494bfd6f)
(br 115
(pk 7 20 0x7ae1942cd69a73b9153499587a4da061ed7c1bc340723a4f23eaf8cdb6a2269ea19250b2512a9e9384483da76995c3d6f1361ed7c8a81df4c2a71b3354425c44b8609d8aa76b84b10122710b4d271795d9b34a1b76a9b49ca6d81c2a1213a1a47d9586a27328bb895dadb618cc2a138bed709921b6975)
(pk 9 26 0x3ed5f2a1c09d45eb2b68fba788a672829f54fc23eda6cbae419f833cfa85b4c4d8e7a72789db0b613de1c2700729375cd3451fb7792753d7394f015b8433f12d3d65bd58ffa6b914ca0485babd5dc08c919f88918275a753d23b88fda76f27d29d889b52cea9425ce266f7ea1a71c54909b484da74a16a1613fd068a50d1b29c368526c67d9c30f41c47c621ee3a5ca5046394a74d691fb5f098606289ea962592a18b49287cac330a576676c2ca28643e3b5cca362d81810061ca0a17da43bb4972a42d90ce2712ad94eca86b89bfd0c363be9758d04d9604025113a1c673b4a7c6a2842ae76eba0f294bfd1f84b85ae942757e8fce38a920dd7d03122fa4c13936122f49d645900b512b68d49b00e96185303ace2f21df72cc31309afd66fa94d249260397d509dc66a2ea3523e25a899f671b0be262e21cf4eae205c98f4ea1bc4f7e94273104670d0f6967f15)))
(br 165
(pk 8 27 0x260e5b678be7335b5aba8691c11b9748b09cb987065947459a50aca831b0256bb28d694a2591171649abae5e482619c9bb2afa6d6563c9c4a072f33c36e5ce5d29178e08c8fb701d9e31c3d295fb42663a51381e6aed3bbd415ff4f10b5cd4ee2eaf8905e4b2e59077e01c9b2adac2253f7f3481dfaa2cf434fe25629fa4b2e98290729d4f5050ab6a504e796c4acf2625454357e59e5c3609551abfb4d1829cf5f8370733)
(br 201
(br 157
(pk 7 22 0x3b495ef89c155f91c0e02e5f422155fe1503dd6c81f2265a65665c52b8d6d80e8d079dbb603e9dac8d94259208cbb30e295a1d65549de4a26071045f2c276850fa911fb41bb50e65dcbacb1db76991d2857edb46a68ae8a89afda60f1996ef11ee0e4726a77aca442a03932d3dd7f789dbb72afcb1fb168543c39cffadcff8af2f7d)
(pk 9 34 0x11d8fa88641e046a316950a1f93693bf55f63ea26a858aa9d4b653bb496b236d84d94f348aa17095fd730c59961e7bf44942b60bffc13ed95413e52c92bb4aaa72effbedb653783f3cef462698a242aa2ca1952caad237017b3984a6a5a55424ef839864e51be22da2510383db6d4cbd24c35cb32c4c785a4a459f9dd0b08da45fe1b9459e47cb651b06a9577eca96ca5993a456b023db0df4ca3650970a6956480e23f9e4aae86c41024296700cdedbb6d462fe7e683f3ec6f3144d1e588e420ad169826482a4b04a8ad947b626c9ccb02550546d4b43146cb1347bb4d4ef77c363f43df967197b2a7cf699befac8d2751b420f4181c0348b6e733512c584ec35ac3292431ae24042aabf647c918273c369100cde7765cb19685d969246910b8061b2ab346edb5f9ce591fa1c2a6a4348b6ecb5fb6c15c38e429669dff669463613a82836506f082ba62cd3a495caaed53cb6cf29ddc2a138cea0a4e836bb2a517da3d28701751ae2a8b3ab6edb3314e26857bf426ecb4a4e581b7beffab95f834946b2a8c4720ad62e378fccfb3b732c9bb6236be930e59cd32dfa21014957d4b41f68cf97))
(pk 8 29 0x94d34629c8fc59357c69b259c3153b36926a29868e0de517da3e5c134d9225a5809b60a7eba48e6959db97d267a67e68cfc30549b2c15d267e6b6e52e2d688b5a658a915840545945a7a65e184e0aa3c1845c7a552c47151707f8a5db458be47d44d42aaeb0c368f7511cccdb94b48c10a5a09b641668642a2f5119b0dc4db310cb1d642ecd7f06c2a8826f07a9c88d1de7551135fe93d1cf340e4c3763b17ec1e8cad9e6a5b31176c2870385586436dad0f464db3330b6c3d1b8b3490eb4db3345b34fc8316c585467641b133a8460d8b8b42bcb91cff0d))))
(br 188
(br 171
(pk 9 26 0x2a48c83048a8249a4d8e8183bf5f1fe3945bc6925faab2dd06918132c2a6aa6d5f3f100add8b27025a4d594b47e9283cb72b6988708c346e67de500d38a565368fd8a1514c7326e17b9c422d0a62e710afe9b7819fa0e39d9c02b720629433d0088691a4b0a348d3d72b3ddcda6fd622d692ca9d958a9de919be9652cb4d4cb254601ed283ee36e975f008ce152ef5b8054b432be43cb845bbe3f4963a826f0ba9c2707b4b50708d6ce6df2d15e1532f0c33e510986070a28241a015b924162dd418595f5de52ff443734290a12a59237e926820740d8b8459d0ad4e7944252dddc94f32811f8fe90a7e5dfaf8854e1ae5338ca6717187f5645ebf43a0dda106fb9dcb759e166deacb3a19fa5b9164c0b59c33b5311fb0890ce8591f2d996ce2a3659d0a12d709b4b9877cd22a49772bfc7e28590841ab38d9a408a785b0c04fbf739861b06c0957a5aeb70ce8686ebe5df36f874b75)
(br 177
(pk 7 19 0x29673833f898ea5e8b1040ace8b3fac9cca565ad5cbb2c753f8ff1fd150bf094ea3218b6c885b661561653542c6cb62466a353a9c491edabaa596ce63ac19e85e1b09cb62d52cea7a2165c287fcd3dd5424b6325accde5d9643e132c49ee66153f)
(pk 9 29 0x18fb606c0524eabbfb79e1ec1a3c3d3301c4e4345c256491261309b08d896a587ac4db01b1c5e836184b055df559d6af19e368f39b055df19a062dad090c85e2c8605f4e5881ad96b0cd486268e352db08fc6645930bbf82e591fe5a2c542dbaa44e2c3351d6fd8e432d238862ba103d155b1d68d77c66191fa4935ee472aa964313355596f2e21feaaf1ed9a701348386cca9d59cc7e48d0a0ae15df2163204cba2e9215cf2ad258643399dcd63bc29f3c6d579a0387a0728073d33099ac58b71f61bab3baefa3d9407cd69b3c7ea3bf05b8fc9b0bdd1e29e5b3cb633459077e2bbb97fa6b40acefa48cc20dc20546c992614d47e42c665797e4b3086280b5761b2254ee56f749c9a856560a193baff2cbcd269ada5906d24191df96d226b7398b78f3ec153d246ca856787b8466ea09d942cb45ded51c0f16ffa8712d1de2f1372b2d355adb62bb2b15aec23d492682adecf1fad7960b906328e0ad2c57d6e2dcf48e3352fb7972910b02e0ed23667f2e459fd92396696ca732cb973301e484e19df9a586bf09a32ff1c3b8949cb01d1e173f139d5996ffe7)))
(br 203
(br 165
(pk 7 16 0x2a94bab09495199784a5f2e52176d32f028f198e2074a25be96babd77cc7038d8944f2c014a1b39b5c66272e8d3b27e488b8cd4a3b9ad5a1aca353342c4a3203dfa06039652e905d9655b91b830cd54cba17cf09bf8c44a24520704e54344a660171559cc1b72357f52c6b038b)
(br 177
(pk 8 25 0x1962a1b2d5f8f4941e8ab3d9a5ba5228b5ad0d26d1eed9bcab697f2f169e56690a8825aabcfe1bafd22be9bc45db2672eb262c365a497839c55a4a3db199a59aab7f0549b0546dd49b433a4bdf3df4542d948b6d064c995938bf4c2f34babb946d3ca12e96bb95afd06a857d0a9dd94aadb26d6f2913201553dfaf9077a02a345e4180a29ae4b952add40217d91b88303cac2f3f3482a5572b5b57a046c4ac4d722e988b94ab6f31466261921b485c421b6540527086615818365599bb891062f0da735046b89b69893233b1452a71346d5b97612d8fd273fa063da580701ab2a619f5d965a15252d8c5c3469260d3d00e83d364c7ca538d98652e0d0acacb47ace299fcc34a49a320f496c7aea27)
(pk 9 28 0x24738118aa821ac4f72ef7db757436d346bbe02770b78f28c558e776519d7d170fc17cb24777116e699edb3333dd4751a93199662db6d27a3bd2cbf0d8e72d03a0d7d5ac7e5b19b3c7fb2693d0f42a39d58ea66c3653bafd7ddb87515c71d492d72d8a8cc4e4786db6331ec58022a7f2da2d9e3fa5849a796a1441398befd5f4666f678a82366b958f5954be5e1a690ba0de78cd069df12ada3cbf6ad08b62c41aa8844d8a873b4f287ed7ecfbeedc4b132aecb975b92a4acada568f542cd154ccdee56d312e12dafaca265e1effc2f72e25ed1fbdb28ddaee45ab8b702b56bf3ae9428cea0968f415d772b253b8ded70272bc251e501d47259e179fe599e072bd2ccd020bdfb306cf7fd9604cdc569a8c8b0a9f965a6a367946aa360cd2e140c4b94498e7562b95a482bae69896532f09b7353d1562b4b048f43694023dcd01cb6662729)))
(pk 8 20 0x1b65185c54ead302b960e0ab89971e250a546b62ed96682a66257f0f61a1936c2a03936196921f3466693d32dd473350a90deac3046470bc34850b8d9a5fc2fcae4091569669a81cea7fab1a9652862e9a3c257614f2c8eb286f2feea37e9dc0b55b345ce5d976ca0808849b9f5af2efd6ba45962f9a5cce217b68a3db8230ddb601cb12264ffedbb4263402c2fe3d50bd221399cb839dcd5562a129a85e9f5c9fd1ba457ece85890148c7e81238bdea214318acdf553bf45e432391f03aac04fe7162135281cf45394c8f95317d96ab21a1a471be3)))))))
(br 99
(br 133
(br 137
(pk 8 28 0xb5997519a1455fa4334ebc2ab48aa16d7b74e711f560ec2db2acd35f72cd0ab568e3919275e64aa50cd95bf6991ef7396691cb326cdba5a1992696df8c729a0ea675f022cf1ad9af53c34ab7beb220a4a85698ccb6e339617b988abaf35e48aaaf838ab0e7e1f8398fab23ec2d36d81c975e21dcdf9af5b053261abf894efb135b7e31ce924b492ba8bade01c4aa44cfdde6157680d434b6282fbbccae9b78d06bfca2510c0f5a47252f5562665daf2549d85a70ec1a37d57e6db5f8a94e21176abc0e2795128fd9b6f3d226868b46cdb0f21efd44cd432160e3301eadc97e1ad7a337be8694ffc32b9db59b58d7cdc9be557c5bae65a74da1ceda295f0735ede5935f193465e322f6815876d82ba651cabbe330389bb49ae35ba3)
(br 152
(pk 8 32 0x1657e4a663499b929e670c0b75ac96e47cdf388e616256acd1c908e63d254e430a6fc0462aaa1319ee8ddd28507bb486cd5ad279be8f86867441507a3146d2c30e86bb40e836f01a6680d113f376d8ea2d760aaf90c66fe57c9674669b7aed18960348fafd3a36199284ddf09bdf2a907b731095f86ed36d8ccd3ee775f4e26972b398f91ed41cff5649093f815d35f0db5c0891333fa1c4d06070a9bc36929d5b)
(br 162
(pk 8 18 0x12a87b2af9bcd2059a6ba5bbd48e7e09b8fdf29a51f1073a6172a2472b90673c64e91d54de243dece683852699f94a548a0972ca6a6f9f66f0fd89c7e6075a524a91c0e8f09356469b9be6f516521ae44b152f4e50e8f3ed96fc265939358e44b08e61adb8e56c47bbe69bb5ba5b53a1a9b78cd790bf37a96b788b7f462d2a89da77b81ca7b25a3f2bb5f2972b6648f37bb94ec5c64539ab)
(pk 9 30 0x21a2876da0cb659b5cdf07b1f61a3c59f8cd781518d75cfe2163e23bd9a79eb8878d5d7aa16b34388686d6cfc67759246ae877d9a0cabe050e2163f44a21e0b3e13341bcdc66f1f8664205c2ca7cd30c0e901da63c8f616fb92a92a0463778db75102697f5eb2a3c5436866054d5a655b28f5e9f6431986409becab44378cc211709b6241387c6b583d5f6688a4269026fb92c80e3e2cdc51e09198c985990a8851e027e69015a55c708ef6b6738f325a8f471a405c9fc66ffbb6fc41f186466d7238ce0765799558674070d3668cf7ca19aaa74f312bdc235ec839dc7e70b7be2ec118cd99109fafc3f71b74e26ac4f36bad0fdaeed43b6c85e13bc18676bb4db6bf19b8cae715190ab39c66e93b2914d7fb885cacef9a2ab4d945b0bd6646832c90528d6cd7aa0a05b5d7e7726907372ad397a7d8b4fdbc03e7734118e4991f7e715f58edb69854fe5933469f65b1089a3339e30294577eef5ab))))
(br 154
(pk 8 30 0x699575e3cd375982defc95b4fb0db48828fc2287ebce3fd1174c33eb49e62eea1a22a829ac72aa7f3140d6203d8a59b4d36923f7eb2a4f69ad76462aaa0784f3066cb652bf5da4d6bd9943915377180acb5ad03d738c52f30dffd1a1ae59af4a25626f8fd9a8f5596425962358a750e26e5b91085db68b6b1b1fc50d3156ccb384ca5f92591f8d98425ba2fb2ce6268d2be917394b4dd8648c73220aecda596b4e30da8ddfdc7217cc4fe339dead06210d96cd796693caa1b02c1b63e1efda30dbe5b6e4a0cfc72266fb6dff6997483537c639711cc9cd7bec71c2de7be494dc3621665a686935d9c195c7fbf4aaeb469f6d2d7a061fc2b092729e7453b84f)
(br 183
(pk 6 21 0xc4ab25435bc06b0571b281eab09ec2fe837be8d6680d10795471bfa191c956181c6abfab14b6c36cbff8feb63357c73b9709)
(br 98
(pk 8 26 0xbf75bd6980d6934e52697be60f3cd0ddb76f2e539548edb5febced01bef86fc37b32779280a01befffc0f698cc6b13054e76dff01a3732b6defdac5535eeacaa2476dc324a80d5fb6de624133ab95f90d6bd8b0e3fc2625da09b28a23fe732a57bdf130ff122fca5d48af3e58ca12ff9156882bb4ee3fdaf02c069d5e685a4a6ecb40f09a4334abf40dfc22857b6ccb034247fb0ad94e69dacb5e5e308b7e8732aaa5ad38da3)
(br 137
(pk 6 22 0x152181d77db66a53ebdbe2d87b4d18e4cc257789e7c62f68d36a9626afb6dafb5827a0cfb34f29478a5746947e701)
(pk 9 29 0x7275128969ceabbe37d58cda8756d83928ce3db740cb437d1a88dfeec5d247ee90e43ebc67ca3790b2d55966e4db23c7baddad2dd17565e7651be9498e36fa59c66f5736cdf2b84f099c64b46ca1c4092fb8063de704f199b60752d9aa27504f25466b7ff06fb5ab2d0c9664afd1fabe3a9c8160a25b2bbe09edd6119bceaa28d6c13dee03b90fdbebf65cb0982a1ad86df751cacdc461ccb3720e53d92ce288527b93bb49f6a7651d68a0dfff7064970839f77337c6b332b8d7d11ccd2eb465ad2b1cf7262dbf12d2c75c52ba0f8c4972ca247668da25a2fe8dbe57af8d356e31ce570560f2c4184f19d57a33dd05da301a7db2906036cf9cab71acbce04e32add51f0d92215237342795f396bdd675e2a9c42b204a350da36bd8648c58b7acaa59d40506b68a39316dc95615fbb455b901c8fbfebf2186aeb56799a6afcd6de8c6f6d93617f28f2c362284f1bc696fab2bb0b0522812c965cebe61129119afe66bbe519ce0143413d25da57616bd1a7e3ff9cbd3ec24a371335c885373a8bb52d95656d06290f))))))
(br 165
(br 119
(br 103
(pk 9 25 0x37790646c97b9c4996b8ecdca2c3763f993757c3740d3af352c5cbbd94cbc607ab9f64502f7c06f34d56d49ef7c73562e094d40bf66f06235d7560779b8c99059eb5d32ee879b91feb6706ed228d6e31ff1aca028be00d72e305abacb923322efd55a9efb0e6e69671e0d622da053aa2a791de659a88d72bd467832295e48e5963625713ec4dd8a57639748a0ef9abe7dd5997749909e5106eac292503b541de476ede8eb1b01af53991d7e2eb2bdf29e8f016e84f71909c63947e1e9008055d80635a4a74290f12bec4306f76e998e3d202bf10a963362a4e11aefd625b5f8ff1371a48a466c28ba3083798146abb9265e37be3f78d8894057b8cef7d37a79c7a432b251b0633abb7bed775932d2bf175c60b1f76d04fcc47dfa968b7a9cdc64783ab14b0242377f59467238d80e9dbd32b0d6d1fec517c6b1096c8e8d14afc4dbb5376ba4d191e130266254cba4678425529a867bfd44cd09ee3ff)
(br 109
(pk 8 22 0x835b69c1ff6442f30265c05397be4da8d0d5760bf980703c6f7c6700f17650a79e18d30d95801e3079d2749d9b8cee37bea3256c515c04aeecd7d368b2e496967993b4b46c92148db2caa4ea0bdf00c1b080a21003831c8d8ff51b2da4ff3727436d2db3536c300c52cbe3228cf28dd0da0e35563fda58546cb3f91bc6b2b0144ad4b19e46288b81bca47c0e03d12603c79c75628bed5693960dc3461b2d8ce84b87a48f470148f38c940a49984a4e97ff)
(pk 8 35 0xe53ac46b4daed0795d995f89da59301a2909956b20eccbb40686439a28baf8d601bf23c180389a9e96c4ae9b41e29c7027bce349396011b234c7277dce2f813efc09ce8b106bac91865fa4dd66f5625ff68aed5f5f817fe9601ca7323b74428526cb2ab0db3226d918148306cc3b22bba5d5bd58807f5b72be5241ab8331a52fb50a419091ef41b39f7c01027a96afdf8c5fdeaa273ab1091b24bf4524e52af2def91cff009c86f480e729d3323451ca9ba2d1ded457d22ca340b35a4d6c72ac6d957af191a38e6e93899f35eb6e3341ac8b38bca66d2cb7186c69da52847e0f08d5a58fb2f142c8172dd7fc8e337192b0b2d8a8d491c604e5efe9d717a943645693139a3)))
(br 127
(pk 9 25 0x116dd4914b03c594b5b22c673faf8afc5bf937a6ca7b0de62bc5ffc130d937ea1f89bd3d4404fe47d22c57e0290ba6e5c4253e0c8aa7d23f9ba0e8b6909fae2846faa2cae7fef831587d588163fc9149bb160245ab9a69bbad7e83853f2dc67108c6ad4d9aa9c8baf20d160394cd22b32023f39478b9c6ab672290de4924e257665a63ae6e3a3384c59b51ae0d14ae3396d992dce6fd2386688d64f075be0b98bdfdd12d3cbbeae8d8aec53f8b22c02375622e932b75faeb094e74fb23384b9a8f6ef2b02ceb6a1fe64c541a9ed3678cedd6ff920ce95ef9a8c73ffe20fceac268bea1beabf3098ea7d6dc955fa8915ba9d26f071a53cf7c7fea451ff8448ca722e9f626c52b6a9e3fc05d68d617be25dc130391d14e4362924ebc01f751e66b7e4a9e2dba74e595757c92046ed9c20fed45e6e250cf646c07ab8b06cf88ff246715f75850d574fc7fd27ff233ce3401e190612ca3949b265a086367499a4dcfe347f450fe4a3b8462b9abf5f7)
(br 115
(pk 9 27 0x2e95eaa7814faa151b0bd23126c3f6bf2c8acb642aa6d617586dc65731b22a90a0661caf3123150310abe92551240f080d3dfcb53bcc8a5d11645312ad9c8c1ca6f6406a1aaeb4a89fbb5962e91595fc63cb832149aaa853d693a34b6e37beb5b5e9bd94a15585a42ecfecbdf2dc99655cbb91cbe2f68c40d6650357cecc49d79659cbae1c85dc65b03bd5e6cab5a52289b2357caf8d9ead739afde69224fe0346bf5c272f7f8618cc2e4aaab3de6f7cb6073f916c82ecb3ccfcb68b6a539f31c8e7cc0d157af5d0334c06d3866b68500d7f333940e4562128ffd731157cc8a72d23591d7e07e5c5bafcfe55af9e60348a8553abe377a719441be9875ea0bbcb2901c52df26ef5731fdeb5d997862b9862dea4cd386bdf3d4ffa4578d57d96c87edd1ad41595679329b452cb5b523918c51a6a776647ed2ca35b231bf738c3cc4b105e3cb69b8c46dda1998d930949afa72c90a149386cc72863af1a945b45838cb873c35a2f2306c7e0be555b0c66d235967d5243aa3eebf1afc6ca7316d1edd39e7b4964ff0ff0f23afc4d81f973cc0d184981cb6d2ffff)
(pk 9 23 0x1c6ff894d50d51cd38a1a730bb4cb2e423fa71efacf28ffc3fcb55bf8abf38360a65c88a436e6dd2aa0c8e3f47a8a1a0146b2c5f26ab3ce4f981ffa9c035746b00bed5f2ba7fdc70806355c4b8e352b9555d5581c6b251b1b717d334d85c99b3bc3fa50d8cc8a35b2dbe08fba959624603931b37437279968f847dd710d61b726589b3c39c1da6c70d9cc66731e0b84c6c6ae6baab32cb71feaea3c8f721ff84675595471936103b28da9746cc58948f3a04b8f9c5877599478d59e5f52aac0e93c83b2044b1a38e380147ce24c6737ce66b0300735c85981ae8ab83651b8b69127983a251e283e68f1fe4469bb7f9be26cd79fbdf09cb0e3ff7f32eac12664e83625c906625569a37231cb743a3353c7e6bd9577d85411e6b6725ba94dd66926efc7997566ea1636611667e8d656e86f4d9f5f7))))
(br 171
(br 75
(br 119
(pk 8 25 0xf73a87fb4c41f745bd47f95f2a4884cb8aed7ebaca3afa76c9ef4d8060f7dd157e7bc19a70e0379515244824997ea6e3d505bad37695d65918854e928762a0c2145c26f30ce48d419ccaf1c4844b7e39926192c0983451aa497641843256e43e46228980320d7c833961c9e5f9ee4dbc35e565bf68b33886ffa025bc06219d0dfe68740c06882258a591abeca92b253df8179f5e7060dd17741ec69f681e981)
(br 113
(pk 8 24 0x20799692578100feb0bb58a167710a14b719c39f5eb1a4d2c40584eee53e89be2bedff3a8900807f60cc5177f59dd85b71061a35013989b2d42a1a8bf70ba7f3ddf6f37fdd74e3f50bf37ab0a0d4146718f5a4f1ff6e2ea9d3e87ff6c69da30816e589f8b403b6c0b5fb0a7d3f76a9b627723884051afd5387e75eba08ee7f1b63b411fea2a74186341395b4e619c95d368d72f0e00d411f8fe04ee0185a9ca080fb941015fa9d06f78d9d1f6459fe827fc0941282c4fb10b147d89538a67d72e42d4130811f9048b29dfd867572f0d3d4f5629d3d72ce631873a9c58ae5c4109f7dd)
(br 95
(pk 5 14 0xeaf53d74fdceea229570975b080d7ea35155f4ef5fa0c04b6d7)
(br 183
(pk 6 21 0x65b2f2e8d39701afaa79d46ac4752f91a4b18d2c6aae3d0157c26a5bf8e5ec9d5cc1b14d3fb96daebf)
(br 115
(pk 7 26 0xa0fabf50d35c7a9b64a358bb32340a31b269753cd2565159186c46eb86c05bf075c9160e25005a9e20df35162eb3bb93eceabf0d8844892c512bf1fb232da1aa08b7651a9b47a852094e02948b3ae390340e1076e6bedf2e5935d88c44e987f8839492750dd7c8d1043daf885d6d32344adc8d11764b71ad86d35753b97629cbe532c20f9814627990517dcafb97ed)
(pk 9 31 0xcb96c459b3200eceeb10b920ccd72171b30cc22e6e73743aeb07145cb5e4755eb682348b74991de1b256e994966e1d8b1243b965f1378bdb80730c0e0335cdcee45f6545b6eecc8286ae54f2d71195c916c9966283026defcc25202372cb3141e2ecd9b16710122f28e7cc5365652c24b6c6ac8ca24132541451169e18a3beac426e4c48118bff18bab1c67593945bf917d98271a2f9169c53e36be050890286bd885d1a12d46e700ee50d77cc34a390201ecc79b909028c4960c3665936e83f6736a4add49e62eff0be0edb9378d01c0716592920fb8db81d672d954698a1a7fc41450826be5ce5c4101616ba9f4c92a717475163fba80a1233fb9af256bf29ca5a69b4b6c8d06457e9e7aeeb3babe1b6165282027152c5212d33bbf5d6c2d7659f479d05ff0d9c634f76ff009fa778967d8a59180a5fc6965b6bb29c43fb6baecb9757))))))
(br 93
(br 137
(pk 5 19 0x3cd9550553d4b7fce2caeb7eb5e3f57c050d76a1cb6d759)
(br 119
(pk 8 31 0x651b3cdc9d5bfc3a7f34825e1ca65757596d925b8a0a4fbfa875dafd189d4493702dfe7e98a8caeed23bf87acb951aff34b1d71fdda1b5198a280c75b26529fdcdeeb263951a9cde029401cab281a0cde29dd00b5d6d32c18ff53bf4756f8706ceb3a1301267205bd58ada457669d3dd0c7ed8e7329c046ceb12c24adbacb7f984928b9500b75fd0e034d2f50150eb2c779b286cfffa6113675851240afd654f45162b24302c8a1ba36b8b8b21ff4fee7f21c09bcf37112b0940d97)
(pk 9 33 0xc22629046db6bd65b741b7f8a59fd321b1054f50486265b854e02b6e619d104cafe104c2db80ccb9bb1685a56646220db426c20e51bf3002e19badaa5891fc634b41a1436a0a02ebca71ec9f724b0a2937015066140c4a4a1a7e076963f014b324e2ae36e7241539fc7b5f14fba8590d8586d2ea3cc7f9bb6ec8d6d4fb2bd06b240f5fb57d4e6ff2b9053f884bf48a04297e652c9a7d105a709e6ea12059ee05af22bb96c09aef505a5fa32f4150b0d9d53be61ebe74b69611fe5d0ff9f54e35a0db722cae7e3f9d40d014ffadb783f6f00bff68d78ff65f57580d76bf544eabf41a9d5f2d809161dae3789bd50e7bbf80d76994ecc0555a4ebf5cd7127c3ca0737a2dd402a4bb342bb6c9ae7bb5ec30edb7237a1c411b34b5e7e2ddaf4fab2eb5051443e5120b9d5a42a29394380d653fb5d25ef5f0c4cfb34e3f01a456540cb35f57a3)))
(br 137
(pk 6 24 0x9b6b932e601fdc829b4b76bcf714c9117b55f52d0764d23735d6c7bd196cae017b729af3f24fe8ebd603b2810ca210abadcd412da9dfaafb5e83011fd9871d5eec53a6f)
(br 113
(pk 5 14 0x798484e13c35250a735057afe95cf3769cc25d472a0f5924fced09f0825af8721afb)
(br 81
(pk 8 37 0x8bb202290cb8770d7672cb01682e5665136414b662109e97b9d41436c553600c8250565148697d9930a1aa59cb2d415dc208132d3cb35f11604482af3922b9bb16ea79b4caeafa48411d4ed3fb8075cb67b94b24c34e2698121ae47367cc86cfa4fa6649c52db5d8bb50e590cc1b7dbcd88ff0086c66868a84172f5654875b8fbed69a1401157ab286ff4ca947ee5923925d721f0b141b57d2556d2cad725629f6ea5b436006e42636028be29208054a3ef2cea282815732bcc41b23ac900a339d00a59208afb803073459ba4e579816b6804ba7d80362244e6298a4ac8058b0e44801b9388157e1b148bea0a868f4c48231434fb1989b6980a9975a9c8bc261938410221be6eeed43ebc35f64d7f988213eeed75a1cb6d73f)
(pk 9 25 0xf4268c81eba6ea7136ca1b693ec9976a7d57c8b4df1d5f542f328cfc99727f43413bfc3a393d6460d93607ee16e5163d53bcd2729951627149947fa6096bd890462075e6c6fe29d091fb5e04d7c3893465b76baa9627d5e2258af4bdfe2be143425258984ecf638bf919948215250998a3d38729624a33fed3ca33083b728e1a21b0d2c5ad670edd3b312520ebbfccf2939d2e7412d4b19fa84e5f55d3a6464145b134c271306cc24757daf93d948a41654d387082c4209fccdd226ca69d3248386d6669ba8e74b1cc4b92964dd958acf297e694eacb1e9bfde6e5d98663926270ccea5f3cebe628cc35d2d88fe3fd2dcc360d8f61a3ab5e5a3572dd09d5f87195f79534d1419e160a17082baa48f59ecb3d5ca1a1b0dc72520d9c9055f18e5328eae46627a31df7))))))
(br 177
(br 75
(br 213
(br 115
(pk 7 22 0x45a288a3d0350b1ab2c2ca6bf9916363ffbbd47e59d30c3d77a9cc0d7b87e17576077bf9ac9aeaa1b65622d3dc95e58ca4baef7e5c8d13965e6eb669d79516d7613b8fc5d90402d8a2c411f837d6555384eca884ee8d6f8b0da6e9f48aa6c422281c8261b0db4209ac8b5b157f9e68f5c50340346f1beb00d6122fdeb8dfa626527284eaf9dcafc6ac89)
(br 98
(pk 5 14 0x1675ef3924a8955a963d6982409dcaa8d72e3f)
(br 113
(pk 6 21 0xfd96873fa06912da2d8a6ac2d33ed887e021f90442c3af3cd169d3d1b67bfaca9ea2402273bb97)
(pk 9 30 0x33db6bea6d0a81a9d94aec671ad4b176ca24b6baf14939a0264925149482ab831fc41082caeb251ce26fd22fdace73120e104843f9074cf71b1ab492e11fc7f1492b0ff65495ea9e55211ad957e9e68aabc5d80d45baec9562f58c910b4d4b7e94bb3ea59c87733d24ad85fa741959fda86eb32422897e90c4cb33fa7d8d65813162e468c89204fe7da52bf8a012d25c2591b06f5657cf493ea850095636751e8a50fee21597dc94bf12fd615eb4e9627248829f56753dd61b2dbd47aee01631eb504c204129dcd3dd1b6d2091b4f216673fbb32ab2a10443bcc821058a35d9a96c255be90f82a9eca8bb55e8bb243ad9840d1e9f87e0de56919d4d9222e1966b4905563f2dd57b6ccb035657e24f7d353d0306e9cf3358b2da3f6ff0380d19c5db0af516ebc53dddc4cd2c26482451eb0a9e0c4dc8204f7658d7665bd78aede6c5faeb6513730b1f51219bebe71a24bfaaa9c630e40d06f3027a8d8622463e71645a35d6fd10a0d370da1c248d5baf9eebf5056385c8d9b9efe6ecd0e7fc4373367d2af4ca2365f9e85db2c8cfd5fd2d7a8b139dc279ee1320aaf148bb01afd4195797))))
(br 183
(pk 7 20 0x1e8bdb4f4375f0dada244ec21ed39543d6265a6cee66e282ef5ab06c0813dfc09ec5313fa9e3d6680f58277ab78de7f3d6ad84f5171e94f39d1a7e14c121b3f510a426c8264abe66b7afc6f3d61b2d564123587972ac639ab28dd7)
(br 208
(pk 9 24 0x29678096cf37bbf50a4504f9222a1d3712034db09627bb7c3dec90714ee7b802cb89c412c84e36af827cb248c9a6f7d64fe6220ad80d03694327f8b1716ccd837e83784c2275b599504ee0b847ea02e2482772aa356dd772e6f149044d954675366282c62ebec96cb33e9bc870201212f137e124a0e1439f9723517b67a969cd2584279859a09efe4fa09e1743d7c06b5cfca71fcbb108490d35a15ee1b36ebe57c367f12c0763967706db6c8f298436cb109883624d27e1042714c30a0dd7c35e52be069be657f06cf8a4a1a3206d4507170fc6245591293a354e1feb8362737b973ae69a40fdb77d9f0c6b24758b669ea7e61a518bea327a909c4ee070d9cf466d8c72a9c7fbf5846a3dde27db029f435c39dc0159634c5e746655b1bc826d9f9b7067bb48b8f313b6caa8b09e238d65adf0072a28f313eb80d3d)
(pk 9 27 0x282ea09f9867589353af0a350aca1b2dbde8cb30e47d58fe0e0d8fe0e0352286b5cb648f2f9a759fc873f6f16d86f7335560eb26ac4172cb5af8d73f09cde044532c5c8f750dce45cd613dec82e0eeb0d99a13d0361b3c985c62aa018fe954b039371205ada49d792709f9eeab22810fc2602757f6f32d06175b117971376590e12942919171a837370c91c0e2972e6b3cdbc07262dab4348f7f21d0d72ecb60a0298d932c0d2096557ae2382498659e6bedb2c3aebb51d596fe1041c6f2ab97290d75c0d2fa0356e8dbe477b6cd58413d9a20a9d9513c928a7757d46859d53bc2e0237f5d162389c069e86684f435850a13071397f465f94cb2324375e7bb7c869f827b380d2adcc09e8f5fbf8fd8feee668244f4b0fd07ae3fe5836d4b60093488fd8062137b4c5b838ce7160a5b0ca06c2cc86c7e5b16654276ba1ce6837665b6bc7e016f027489cc52d48209f4cf77736c0713ba9160389c27827a58d436069ed1))))
(br 81
(br 127
(pk 8 26 0xf122d3f8b09d137ca78e80f56a7614ea1a872974f2d3cd8a1c4abb0d9aa2cb3fbe09b2318693efb87e3206c4f5925643286aabf4f7d4b43b2dfaaed0d2a90e37943fc3ea28c59e87e2a80a81969a92a8ef5143898d22c8b120492ee094580a87af8ece9604eac489b7660769650be69d9d7c4b3a07814cd86937f7d84cd872ad4b87d1ce4f07527dc4ad28f2381cd4b432b32964a89a4a75955fb212b2d7f256d2d693dfcad35054eeb614383bee26d6714014494b01aba22cc3b1627)
(br 137
(pk 1 0 0x87)
(br 119
(pk 8 28 0xd26843d3a53c07e953d7def565afd0b39b84d68d95f26fa4b54e4ca750af7daef7dfe7be949d45b51e6c46a1722ada3389505951a877bc90772363fa57e9d104b65a59a2c32cb438549bfa96e494a4df2927dc93918c6db8a31350e96ee2324fba97271d537539092594f7d2f56692a961d2544dd9296b686d4efd435674c0953b37277d58949c990cacb1698ab2d038ce290f4ebd6afd8262ca5d143bdcb9ccca594b4a59a342a9f5a5ae43aca4a345d078b8b30bc34c393c150cd10d5d62c122d26c06b29ab4b1f6183344d325b5ccc35c3e9604878cc5dee0ad128c5bb3ab0943c9552def3a0419fb9683d3a73315162a1deaa5b5d27090d43aadfad21d616f)
(pk 9 29 0xf7ca85efb2ecb321d3dfab379049b80c8a92254b2aa1a4a8cde64aa7527d96bd5621504ee7aaa9469c32b6944aa7e098d296459ec9116be52da6a71992a8b65b1003ca926241f71569225af1fbd4d7cfa331ea82ca86ac9279bd411e8cd0d59d30e458821ea2888cccee9259cad7c217a859f9145d9ddaf69a498a0ef45827df1747a4122fdcf7d4b1b9d0f646f09f353d3ad7021d4b28b6bb4c36620848337f7c033ba489016122a34aa4aa96868cc3c079644c5c118b66df5121e4f05f5c171d2ce65637382e0352c9512d34358525164519804f56c435650a6ef5e20af6544acc33a458ba3441f71be6b4da7bf960341e5b24c3b5d32216cd4dcf7eadd6210eb4c7e24031e8decd2d251ebdf3192a7611bc0914994692a86a96332a965aeab0d9147a3f5380b0a34aa8698932338b058018965a498b4cee4aa1aa593255198f58407f4537b6177ebacaa02264a8d6cb0ea354f27d9d0780d57c8a79905af27))))
(br 87
(br 115
(pk 9 25 0x30c361acb838ff0e86ec8c952dac2b2b06e41f31be86eb87983997257df7f9e7ae9b4b44d8855366a6efd61aec65c4106e2a6b06b6f9766bd6c61f71fefd4931f7c69b681a6bda5efc287354da4a735941a4ab35ef878c307ca4280696cc42761656569c0e458d1ef8b6b662ecf7eda6255257159448aa6a1ae1acd5ad370901a8710a153689b6bd94b6651381d27ac3dcff859ab4969557a13bd4b6034c41eeb16baf2816362add59407d25a35ef449571a55aa9c4cb5b9a4647523c1e2cf71ae93d04105a3bc47a7691bafa1655a0bdcedfb105217d669d798a69f5a7863a44dcf11541642d1ccf42d875d00e41b5642c0d35d6e711891ebcc5552f5fd1679fb9af2ed4f01b24c5137374695d1ed7c5543850c281d554a80b459ef4f1b3d4fecb0d8d6c32da34d2410ab149557d16b45542d85d69202893f)
(br 137
(pk 6 19 0xf7105af1fa965565216afb2d56cf2a839f8a5564cb2de6cf255ef9546d3afd082055780d62bac1ed7)
(br 127
(pk 6 17 0x2ac2f85af0774a4aaf3f21c6c27d6a5b289940c49560e53c54a847e0431c529e256cabaf94e33a6e292a89b2a651202c58a5810da754524ddef7dbfd0a237df2abeb6bad8a27)
(pk 9 33 0x3f2fbfef80d1f8cc5ba28666a457be4ad41048101e24a5243f0fccc2a02dff16248962692d42d26dacaa154e32a35150d4556e254f5f646f3209efc34ece961ab2c7a1d1ff5f00a7ec151b610101c1e1b9ccc524cc13160ae54627ea9802a7e05315e2ecc99229536ff126aca86ca7e542bcd0d20fa94b1047fa657e34aa538496d42c580884b6d2d955f3122e9e04e62d28bb6f983a599ab49be0e0969a966fa287e7ec2284e2ce2fdf1b21aa5876af1d9fbe9b48b950aa4565596f3f53fcd30965aac7e7bfea3f608cdf1507e6602070d85483ee09c0466358a47e9504a9f85fdc07511fa355ff307823348a87f96010ab29040185bd4b58a3f0ff083c3b16fd0553f35f729c1d94f78b07714f71716d7c0b7e856499a2a9fa6e20a9d94935f0bbf5887e02076bceaa3567b8fccd8280d7f00d624cda5af65432a779a34fe868fc836d52f5c1ea962a8b01ab62290d136f34282729043102aba59be3fc06b5e3f62957ac043a637fd4d3cac8c3f9f7cdaf2fa6b35e36c14f50389abe2a658d2fa9254d946b291d4d31513fb886854fe148bb084add596fa0d2166b21b6d19fb8fcf792fd5ebdf2f16202905d6d72d80d248187))))
(pk 9 34 0x36cdbf53d60a08c73b34ee3fceaa0aca02c1a3585fdc557f6bc068ca613f7ef9a82059dd0d6bc047a415389b882ebf322dbd4ed7c932cfa5b3dc33bad413b904061c874500915fad226c5b12654a9946def80d19d0e21c0d3b08054e8dce0dfbe7a79a4b79991d4f4b5a6870edb46f819ef0a270957be151e89cfe09f4bd4411bcfd24ee5543b2a12a58273cfdcfe870952ceeea0117515afab3cf5c31f743d7c4345c0e3f01a020f2db5f971e61b45b28f5af6130faa7df70b8d63f7cc0915ae035d7272f46913f996d12c249eb4fa1b43b3caa93937759e6cd93ea8182f0a4ddeaa5b5ebf7ebac1e7a09d6ca73fc34d3d568f0d81dd6025a875e8cfe6927e77156be13c6bc054975927d70b9140ecf07baa45eaa79322ed162fccc86a8b95afbabdc209fe6ba505535bad7f126cf5e9dea2a6fe5bdb35e4567bd435adabf8bdf55badeaafed9b7eec1a7a5381b516be029740eb286e5b37d443243479fd2bc8ef5d7034035885d6bbac0b513a89c6ef0dbd4b4aa853f8ab6d01a5b75e12890b16de439f937490d94fc277438ff02caa451fbac8bb689a3))))
(br 183
(br 185
(pk 5 15 0x3d75fee620183c0eed2d80a58357c137a7bd5b3d7e753fb97)
(br 81
(pk 9 32 0xfd24a5d93dd27dcf413e6d3ed1a059b7a08e70b1ceed4a0ee18be868e6d429b2c1edb0a6aa1284f1223d2d683a322a96824fc6c1509ab12a8248c364749caec285b11251c5fd492ee02cffd05bcdff5f0124d056b81d7e149bc37fd598806cab77ddd42efd75b082f95ae02189faca53cd84063437f2c949a7123a1af33ed993a96f683f0780b6d2a4b051be00c772cb462755745271ab04a8ec923929c5bc4865c9f73123bdf38a1afd2686dd60ac6b2b5c0495da4b128135a25e64d6bca4e6034d44adf0a45c5b5662a3a354e9380496097511f5cde939a1c4de9b54165d794102e23614352746df886d04d7813d2083d47cb27fcb81e0e70792a02bcd6d127afbac86584c648046c93ae470a90d12948b9962e7bf4fa7dbcc2a470dd7c150a44986ea6186cb43b964d00f8694838869480c13c2604f12f7cc5fb7e477ad599a0f7e9cdea5b10a7d3edee47798542f4b1dafdab1ad1a470d96c32737ab092997eede27)
(pk 9 28 0xe8c43109e024add43ebfb051af2e1e8a84a95432268690595398c67797f89a264ac2521483ac5a569f585950afafb814a55553bc4bdf05455f5028945a0e35bac7e7501014c4739cc2eaf855cbd2c1495d0352d5f17626f462e5c4b0f00f09e7eb657c1df76ff268545129f7c12df4dd25f7f32ba5ba9d03619a96c1c2a39cfe17a58c482272ac0d1642e09fea923a6f4fa09ea5fa9f81d4f016521678995f6c217354a04fbf06eac8577091bd6d035394b2ad7c378964360a170aafaafbf84ba8ab62258a47f9bbcf33f504ee35b5eca377d3abe155be614cb6ec144b09b29380f24a702bf2094e3f3cd691d22db2da82b3c041ebf2b9bf9718ec3ee26488d9d47ba969f4d441f5290a4546f0f3deac068ff40db70c81d4e02af95f5b5f9e95605a9dda3d014a7f7dfac2ca47b28649b247fb2655b2ac54c27f2583a24f71d5bca462ca13cfd0a84df84bee6dba8656586bf85006fe06278d0a589ec806d78056fb2dcb9543dbfd7)))
(br 189
(br 93
(pk 8 26 0x4ed34dc2acf23a1413c936e8d0e21e8dbed78aeff90b160350301613f04e412beca0340a7665b4ba367b6c056901a92afa3dda873b5be20b0c86c73fb4d4bd70f4fe9bb35ae2081d16ea017704ef5219fcea538db78526562cf30c59d47ea58903ad7d142784f065765726932d34ddff1fb5d9ea7acf2e4580824547aeb164279fb9710415831962e3c51897d89b4104bb87a59e2dbc3f7f24d38ca1da3617698a49d54b72e831feba5)
(pk 8 29 0x48f5a796a83160753a484e13dae45a960407cb0fdb2c3c13ba9962902789ceba4aec3813c7be13daed2b39b4a48b80a138fda96a742a1d28c73c9f5fc0690617492d0dcfe86a1d0a09e8b12d4b2968a09f7da62a330b704f45a1a6f80d41b3ebe150e34b0abdf41813d21ccbc566b3c04c58b6b92a9c7a333febf5cb59e3340d844d935ff03cf57ad21b654286e870f7f167d136d79960680592872b9979436a732e698562311384ac2455da09b7c820a99606a5412a076f898f4827f38b0c06b4d7c16f178a13b4a4af4ae5acf43894cc424aa154e7be8bca23e686e1b06c0d57cdf2922cae62871086c06b2e464585412b70ffb5b0bb42701ba627d8b45a30d72da349389fe12b4bac36474281e8f5e12eba689b3aa9634daf0daba9b9c4c5268c8b945d80a0f97))
(pk 9 36 0x1af56910d9e85da7460a82da35553b2a0e268f65a314ad6f7d373bbac7e26fd011b6bd84c5ff06f6c2e209ee8e2dd78b1ae208a89a77806c8c8e25bcd06030e35e36de51f680d05d2a574dd0da3e8067a3f0155e30acc548b0f7e916e6f326ec4326db796696c31480d23bb50ed39e0f406b298d1b5c041b8b41df9eeca8991c956967afd5f01aed439141e20e38c21df37f0b453fdc6de6a5e799e1b759bed42a430ca0d568f1668ec33dc9882ed01a173ffa85a3fd58e70a82a2e4c8ed35f82b24a7a305f0b5d0a271ff7f0fe07afa9ec36901c069fefda69bb5ec22ae56ebff46833b4c4b30ab2a877be855189ccc82b7eb38d74b1c4d8669dd759886ba28f41bcf5c2fd942e8f758a64fae7f31798086c032bf3c5faad996461ba34280a0ddc8b1179e42f4966624313d70ba82b3808827aea57c455f42ab580d5b0a1d37349f957a63fb7d22294192a559fefc831fd8996fd0a751391d9e696523fa8171b8068314b6d7ef53d73c64155f8fd371b01eb4f4f37709e5f9bf97))))))))
(br 133
(br 119
(br 159
(pk 8 23 0x2a48686badb612ca07cd9cd852bccd81a2be85cd82b640688bd6558790b8577cc7024344b57922822aa942a1a2601ae70dc601471bca38bcb1ca8c6fcb0e9fc8ec553c642f5b40e058ce9ba15d653be20c85e4bcd71b2d28f4d335d5f79b8d29a6bd32c6a1524d7a582ce968b921df73dc08e4bf362ac6bcd95303bcdc62a1fdb6e3d30f3dc6552699e85eb2268943552f7d0efd011eb783d738a71e5ad1295c178a81d86e32f5c8b6950b9b3983c0a929cacc0ea35a2ceef85b954e93cb72dbf734c379b140b3119f88844b05f3c5664d991f3981d77c1f84cdbdc64cd931e94e739666d9757a46df9a4b2a1dfaa709fbabe0355647693cc54f70947ccdc31ce28df8443128aa495354ba82a255b1634d7cb61a1f)
(br 171
(br 87
(pk 8 20 0x128ea9e8c955dbb50a46fb896be7bb795f02768dc369a1dcda3f84cec9b32dd676814de26da67a2f3d58936627c4428d07c8fa9c33f762a8d0a2f57d25baa2d7150b742ed999730fb8b74ccdc3e8a485c716fa82a6b8d99bd28b4f46f28e1b961365b916a8b1c8fb14053f49b3fb5d899b35abd2317698af75a573b4b55fd29b4cb1732f0862cd459aa50f85d519e8e6885f0d03f9b4930cc33329b5a3d149c8c64811694d817a8de5)
(br 75
(pk 7 15 0x945419c81b3b09eb6b8e4bda68b378cb127699624ec576f3acbc7b840945a6ccbee2ba1a6f17bdcccd3a340360cafbeceb61b912e502145bf0c28078b148ca770a3d64fb8cbc68bc728b01bd60b4a4ecf4dd692d0217a9dbcc22f6551a17657119159185306af9b)
(pk 9 43 0xdb281d86a91362cdaef97e043ee1a729904fdcdcedfef309349a9a46ca2e4dde171881a0721ada691fb12352d19c868d81d368a8139bbf0e7360510d710218e540689b4355c060e40b155f639325776c35955fbce829eb161d949169405933b708aae625f09bc2310240677b6ea91519cd20691c6b04ce90c3a7134a514a5486b36726668239122be13edbccd95c1207dba2a667ac43a0852e203d143402ae85173295c12e452362b98ad66c05ff2641f66adaeb628345b0953513f9a90db75040e86bf43629395396ed37ba158a3b02d46d7f83b01522b6d1b1405ee26588055cf75a9d2621a12d7fa82cab4d7e2932a5391aff852be918816c566c0ea72d2ba15410165c176532b13d3298b0ebc693e9f6caf306c94ba4a8059575c69972355cccb78a9f722b2a3b2dca9afa14de1df32e4d90ab6914aef7137479190624b91c5d6d483ca69a72bbfec486a4b2df8d4b680f23095832921a75b96f10e146ffd3ad9413a7088ad34641995f342c68c74c66f4b2b09d90d664247651210bab76981dd604bc02c22f54a6d4286c09833371a03945b6d20d0a8a37e59960b28cf4ff)))
(br 99
(br 183
(pk 7 22 0x491ce071698a561952e654add45d6473918bf8066af501b29539c455ea6ddcd5894fe666dc0ec27f19935d77e493cc48c97e7f63b08ff5e928569649ccdd7d1a52fac7f907e6f525617be19653b2970a065525b063fd4e4d250d9f6ab0eff44cb11d6f564bf85616f)
(pk 9 30 0x5130b37a493e643454bd38edcd35d8b694bdbbe338e472ea0e669fe0edfae4c72847f4998942b521c9dabf4b1bcf322b1468ff108e7080afcca15a5891d436a77d5d2183ecd66cd6acca652ba0c777e21a2afb1d61486e4647017562cdfa85255a435888515a91f662ab5fbf9560285108d608d37610edf74b328a4cc3a8a8fe761499bcc873fd95efa8d91d900fdb9a9461f14def82c05e692741b14381eafd2c152d8684dcd55d482b44a598a89986794a721c9a76bf8947e661ca8d0bb126feb2c9294794c58615c9318e557d1e19833f82a292626ec4cd44bf5b8539a419ac835b176c8c834cb4c2953b0914ff057cc9bfe824850a428ce8cbd435bc6f31199fc7f8b7a67119ec934cb242d155f83ed35601a5a54cd8de31cdd4865a41266c7c0cf9baf9fc11a6e196681cdf7a538d82b940276018691c5b98744e68d0468681ccd6a61e923a14d2320c8a8aee6c6c93eae40d))
(br 177
(br 103
(pk 7 17 0x5ad41cb6b68a44c5d7989acbeb09b241f691344a4d96b4a2439b3ac09e7b63ac9b2c5feb592226290f36ea59db6cf7a260b958332ccd93012d8068765613fbacb4541306f9beb69046330a81a1373602034667546210bb150efd229fceac2ab49d6d418cef44cb1)
(br 75
(pk 8 29 0xfe519d885fda6d7597bbc73bf452bea1c35a38b41bdfeb1fcb70abd3df2dc886e3500b141b1e83f5f0f59b6683c1f5a1eeb8e75239d5f5946b328c28520ead4180807361b038ce874a758d6886f164c519dfa82597f0d7a9348b4c94eb7f6b86ba31fc3c5c095d1f5a82a72163595857b950b3eff582329580686b95b4cfeca94ef5354de8d22c2bd43b785926b7dc868c986025a928324fa97e86b53dcd45c2ed56d25afe03925d62cd2323fa1e7dcb09a4f07c3a9166d45e61dbecd30a57cf57afd468640d)
(pk 9 29 0x774b22b127d02f745a149b2d840285016262aeb116134a76c4ebc2d2191bdee15cb699b7ab9390d5acba2964c0e6f3f109fab4bac94321526f96cb9b2fd0aab6854158af57b92865968b60a296d8541eca2e1ea4fac8e0deac620e5b0d928d54b2d86d68ea1e03e91b72683250cf2994d3aff587b44ca26c36db846079fe1a1cc98381fa590607d327348c90d24d5b2a962a22e1a19690d974f7c2a86e5956f5079285432cacb17b221b4b3ed0ecb690c855ead37b90d75855973617910cc4ed7e1a7fbd1fcd2fd26bd53c63e6d36b9d525efa159634d322b2345a443b22b324c3b921b7bedb49cb30eb6885e60d9eff5d7c75cb2cb2f2997ee6f348c8f3b229bd54d1946438deafc9d3695fa3b22bf47962bf465d0ff477a13cc8064427eea5aa597c366cd42e7f7586486473986e1514883ae83af45d4dc6633a88d3061d238ce433fa885499c5ea92caa5aa58a65c0d)))
(br 183
(br 81
(pk 9 29 0x959516f33b4950509e2bdf24f5f18c8a1d521da6af403c9c8f4d6f18db44d52f097e49ced96ea658642af55e90853676a59d43d6b32a968b5757e6bfc2a7fe4a34a77da824d0e13a95ecdc1507acb34b50ea926af4def5ab24e135a736181d45220182a366f7ba2c3f65a01a45efe584c365b56015b752d96fc938c994cef5cd80126c57ba6a445c3b7b8084ec9682a02f7ca2cf5d2c4d018938154b2d05af4c44d870c8461964e950ea94920efcb00c5d488df5649c6541493d2c7ec158b22ed617d084ccb3b5748e078da34c432e4e4d3bf5098a8ea2e3ae391657efcdec70cb2deb9b296152385ceb661a54969eec5f532dee93ac988ff4ac14a94dde65b86147364e9665c5941014975558d42e9154a962979b25628ff261b53bf49a62e143ada577dca081176fc3b8d4c84a5a6391f25e6d86549ce258ef7e885b762a885285cd2384b92019bcc3cb33632ab4a80de5eb45bd57e026ab6838a54ab124e5d0c8045a1b04626d37174677bbd1def5cd82c620e74ac9ef402dbaeb17dee17cd98b354b5ec891e4202ca394cdbec367638d58ca2ef5ada05884fb315eba89)
(pk 8 27 0x21bcc49b6cb6428767a5b0c8f526a72dcb6af8dd76c91b863fc354696c86c30db75964dd4262a12936181d3e8bb0142a3fdaef36557c3c15bd0df64cbe6951892a3bc1424e4d6f4691c7faf5aecaafd92547a524580cafa34cc0f1349dfaa466c94b498cc2e1d2daf495a59ee86c5bcc955f6509c9c2adfe5b07b052547fd907891a662ec8680c5261bf5eaa48d4d52f14f300bbf2624124d91))
(pk 8 29 0x25a54de02ca2ec9932ced6d7e7bc8bcd1646e388a025d0b25a7f07d874a55e633219322ea2ef48dff80a96f4a560c5937ad8cd16bf571fc3fd78ab84ba37ba45d40f9d42e35aae969382a55d2c8b3a85405488ff013f714cb92af7e3483d0b2c02de0ae02b6a2c51d8aa4e4cb1146ca7f86b5cc556af9bd96a58e8c50bee4c01b5fc770d267bdf8b69506c061b8748b1aa59bd969a378ccf4153137b4ddaa30b8f46694f50176bdf69b488326a3057285c66712381c94836f26b231dadbdd163d295490e57d46c5378ec754cadafa4580dff1aca3cb1e8baf741a4e29db11d56317f0341b84d889))))))
(br 115
(br 159
(br 157
(pk 6 19 0x7196fb6b72d945b8292cd07539c9c4fe0a6b52bac071b81b56f52770b614dba7575250d3f8981c428625af8b6ac60d3b2abe93c0e5b47)
(br 152
(pk 7 23 0x30c1c8fa1a1f155df11f7f4892330d74b3389f1129bf9a4301bb05282339108a9fd6745a4a1b0b1860785a451686b98e2c321a1a4cf73052a4d60739151fe2cdf132169527b6d871e3ecc14384bad2b2874534356711f0ba7cb0870b0ab5ed77700b8fab1fd53)
(br 122
(pk 7 21 0x49a914c4ce5fc714ae365a9ecc8866b8a92b34199285c33341c43ab1af96579a5aec7e6e1575dff1be5eb69afd6a9492dcde457bad02a85055c89b2d99a7719281cb416658b1d6b7213b3718162e9c915568b5363fcde4310b081ce3f70f8d702b051624c3690d6219692b8ca40e25b59b772097af96db36e1f150862b0d1c9334ddf45936bf9a40b20a0aa5eb66f5f)
(pk 9 28 0x37dd66d8163a5990ce307b2bd30d5d0a5b16b145527b5edbb6c7e8621b9130ebdf3df5a59128b609ff59abb30c5513e16458b70c2e850ab6e93cb6d790ece473acb45ec210abe5a39d13c545b8a619c5d7943e0b6ef85d9496432cd13d4e0da2a39daf23c79d6a76283a4b16acc5b16072388427ef10e4f0987c85cb9a944754c4a39c2d0ed71c72bb8e62a10752a37edb08854f652783e4cbdce3572f75eed056160a8962f2b8848ad7c2a579dd291f5759955e91868f2d16fde66a3a827bd50a1709dd2b48c885aefb0537a1d823f6bbdd0c8f9369c8d78617239dc4b1eaeb8d26a50d349a4b52bd37265994a29d3259d77e81bfbd99758939439bc7e85859a7dc17924924d9217a454ee252c896521a141d1947b230555d0eeb049f9649a5775a154e876f3b937f7d79822542c86d286d916b0d22df1be9a4c5a26e33bb29c8be9217434db1d8bcb))))
(br 171
(br 99
(pk 8 24 0x59bcfe35e95848a0ae909b261ca8e457ece9998360f26cd56125d8a96bdaec22afb29c972a17b695eb58d6cca493667a9abedff5df3796e2ebb556ee593fbd5db0d1c86c26fc1b3ac247fb2b2ad74350b67de3af5e150ee95efcaa909712c937040db7454e24d0543eca4b9b1a61ac10a4ff2cb8bf49b7deca9fb94ee855a03b29683ecd2545323b0c351521749d7948b647175931cf3239a91afb2c20fca85ba76c4bda76a8b5f7e2d0ae09661a1ace53797)
(br 118
(pk 5 9 0xd7cb323c257187b49b1a26cdef735f5e1de5)
(br 105
(pk 8 27 0x1bf2f17f5a68d57dae3b30d38250b20d3b49b54996c21424a9a2595e2ed9b04c9217457e7f10dc2d7176a6c25ef1db36210dd5f35c256e95eae35253921a3ea449f4986ea94af4342e93cb894c254c932a9f7f492b734a5cb216924aa72ddff469767f3d1286d8476e5d2bd0b54b4d4153b495c544d49851a96a4899ca8b4c2a1b61ca65bcd0acd6e8847e4aa21b6296abe926165e5f7)
(pk 9 29 0x1e67675fb2597bd4ea2cdd7883493368bb0d9bc0abb5af2babe57d283bf244b9a37bb7ac4aff64b385e62402dafd710bcc41a851761b37a6dc8c5a19b666e922eb0885e6254117649eb32f5e85379f9654ec2430aa14deaf877dc4d7868b4afc69362cbdea39a868bb53a155f3349bc3234d73fdaf37827f442f353a15845d95c8586e91152584ec076bc36139909cb72ea2d7bf4ae7db7f8ba7bdcb8ff1d15ceb13ae2bb7857b3918264996e49f5aff335dc43f8698a421774e1523614ed613b8587ef7a9c7a86b0a15e66be4886e13b66caea0b97ffaa4d735d5f8d657288b3b129ae7bcb85d1a6be9bdebf1296bf80b6bd86b2d21ba21de11f6b3da14bade67e30f6bcdfade1fb5dfaeb2daae8d4966c76f3126b8bb1cbf5b36c2763f4fa75a4e2a9d1ae4cb12e6d6d6bd6614d7077db96ebca593f92b0d9b32c4aa5a596be9a3fb4aa58a614df29ebaf32cfd5f32cecc2171b1fc6fb2b402c6afcd79cbaba15ff34a566cab1b32bf968bb397ca92515523b15f7))))
(br 155
(pk 8 26 0x2156e47d4f6190d4569dca4ab06f4e8f2e5e2aa285226facda4564bc1f4295693e672e1b4a777bedc646531a5917397b59cbed8a95f06c554af7b0d56e5d4f2185cdf29359a49b0bd4932f2e6929ead4149b2a794b6c542e35ebc250a90f6b07c15ab76849cbfbcee5e173319bd2d08a71b4538d485489c2d5d4fa520ae94af07d44a9251b0b95d270924ab5b2d47054472d5b50455710be48aa861734eb82b9b0ff0aa54689b1c6a425ee321adfc516915376486c3669f5da8596b6f2c5ebdedb6465b72e5e1b7985d413fb2c0629c659606ece91d1db9b09bf)
(br 201
(pk 0 0 0x0)
(br 167
(pk 9 26 0xbe9acd70735cfc36c2cd96dfaeb1febe08c4dcd57a2157d4edb5b1c96aa10716df7f48c27ef37be1626c07f73df7501e2ceb1ae0eb7948b2d7a8dd91cbb7c757f0cb4b3676014b24dc85d9f713649e77a5e86e9b806915feb832d30ee45d9dc4c7402b28850a26d4e9b537ed165520733786d285af4cbb687721d1ebdf0d35d5db0a1d950b6dab860d8733276e5257a577eb782a32a6fa556256bef1aadcd70de4bdf23f6ce46aa9038644c95a5daabdba9a35f2432d2cc9742db52462e91c36911d8064579a8ad01b47fbc3be875b55ec293aa5efa445d176153a9140379c2c910b9fc376e89928b7db1d8e99557aa10d9bc8a2edefaa58f874df798ec039f4171afac580775bf127bea7176cd95fb26de5308a99b2ebccea26842eb246d86cb6e5223a929a6f49d417689b2bbf42ef52d6dd44c2f5c51d61586137ef308d9ef5b06f2c343bad99ea36fd50407c22deff397c5799d9ee927e5b4cdada443b72f7855b6f304d352754b0da5415b6d7ed5deeb7f8fc1dc9c2039db6d5df55baaceb9aec554afdef9bc7e915e8061d176caf349c5d3ab089c1)
(pk 9 29 0x869688d86b5591fe0fa3db709ad0bfde9b591816b6abb21a51db34caee86a8b05220b8a8b326c5a4a150468f1955ad81945acc868398228c345edb1fef3558dbeeca218a8b36689a50d71f40fedcdd3dcd80e868980f16c21dd2c2d57af1687b7e8b7bd7a8a251308694d693914498a2d96e6dee93b5e47cd50b21a4d8245559df483b023db5f522266f7bd16b28514d7a35152ba0e237ae8967c1289090c03c5c7c349556ea0d5447e8af3d2675a501f59b6ea243850385cebca69f73acd30dc21ea1b5d994cd978a80fd91c5d784a9a490d455713c5f97b4adaee219dc64b20769bd1e617676b285490babed7655ea34b37bb04962503f6b07a27894a6598bfc91bd0a884a9b056d39a2ddc77ae84b078a6850ac348da20bda8d607bf0ef4e1526aba54d1a6ab28fd2ab750325be62dc57e88544d47635c235150572897260808c35e969c349aeb685eec1466bbe1707d564a071ebab3645a9))))))
(br 151
(br 99
(br 113
(pk 8 25 0xc53a3631720dc2885ebfac1f1fc66cb320d9f9af3fc30f8f5e7f5e91c323fc5410b992377b49ce39a91890f24060d965fc7fe63b35f4b0b2e7486d3aa90a843619ae68a64bab90d9f149edba32b60a51bbe08c950da259c68edb18e19d4a3520fa3c32fb164df39aa5a734e473d6850c855371f8aca75e90f242b2cbf91dc60f98aa5a47f562bebd991754ef30ad0a8302db7e3056074dc2b520ac3e54de82a9d758993ae2158e3c756548c9c6e42971e73cd0a81c73a1d3766556e342cfc72e31b2ace44b2ba1a52c55d475719d8e48fa3a79713664dc5605aefa3cfb5ebd4e31b1d9d708058e6889b0a6f523f8cb0c4ad586c1f1ce92ad5cd2f3549e6e5890d30e907c37c617fd4256779b)
(pk 9 27 0x4366d3712d4e150cdf9bde57127d8878c8fdd30a39b70733764ecc5454ecda6eeb09ab8958e6f40eb2c724b56181008c4058f9c89d218b5148840edd63ed21f0486ba907c1de95966d1ea2e48f433494b0c0e15751524c89469abcca93b9d03385e900f1a757a8f86885a38ce31d2c7c4d0499b95393702cd96e28e947c3b66d7420a026a15868e41c6c02098f66c560eaae2452d364662450924d6d94a896cdf0d98ced3079b71856a738d5b9714be5c350fbf80aa41dc98f23c6ce5c368e10fcbd489b91408938dfc9aca75a2719d75c61b1f330d9678d0d0fdb957749a45610c548e9d5103944f8bab329b81575c32ce92fbfa5763660ac3e1abab897afb23cea1b36253a3c6eac2bb1e5e95d9914ce72cc55ba9b8c748e5255648cfe86953a577dc65ea693762cb441fcdd7ca923836d23f608cb3106240b4c7607646e5cb8c82ad2a90080649a66e1ff85aecc8ce010dc2c08ebe7a998ecd7f9b928bcdfc85b4f181bd285c29a50b1583764ded481d3719ce59542b328690d391959719efc2c858af97004a3a4775d7198bd467cd8d20bab3f))
(br 103
(pk 9 31 0x1fc729bb9639f6ca7c51e5b07dba832a66a365b8fe33ab261cb28ccfd9667c54b7a8233eea427a43926a929289a83e54d56473f86ef4394d4da7f55ac8232285da641f23b4b2e4e91d2a41dac2dd5809d4e4540a90c8e7f260fbb52556cdaf5232716c6691c6cc53be6bdeb9b1364e339119064c74ab4a4e1d0fc67552150c839fc3c19186e5b60fa4f9b07aacea75b7a962b009be6aab1fc0e4ccbbfe1518a546bdcbd4d41e1555a0ef411a4f961320cc54b7bd6cabd23b0463309856fe9157289afcb0166c4d623532fac760149a758166e0cb3199fc034b349a86c73966cd19fa99699054d58b910796cd80ffc737d3ac3f62031a20f2fb4cb7a9fc669d136b9c99683858855f1af8307d8794cb9b5b4570231bea35f61d83f79b0183229d6ee77669d7682b1abeb744d577fd6e27d3f632cdfeae9b4b6b102a0c67d78e5fc720e40a8317f5f9675e1348db51fd96b30e7d4fb37febc0b5b8526ff3317f4aca21b1372cc43d1a250999c9fc54c316fa41b3294a8e69764262b8090d0b76bcd8b4476caffada142734691c737abfecd91f083e62ab711d7862be3)
(br 155
(pk 5 20 0x38c7ebd479bedb3f93b9b0d8364dbde657269dd5f54b2b5cb68d)
(br 159
(pk 5 15 0x43853fc7b0c3f19549c6e42a7700bab36cad76283e8d)
(br 116
(pk 7 24 0x2dc661ba44dd61549cea4d6569af6ca9daf35ede939d5569f4b6ed7182b4eca6ed3ec9352bd996233831e349ecc938d0e923fd4b54974151eeb89b5f1369fb08ff43934e3eb175ae71e5136be14de996f569b5e479380eea23a1bef8e362bd49d96293ab7aa433ef2c8171a91)
(br 118
(pk 6 18 0x6c75009341c6b2c5049aac2a571b576fd6130e9018d12b3cea5ff3f7291bdacb873b1743bf78cebd)
(pk 9 31 0x32ebe29d25bc36f516c023fe3cb6558426f8fdef7cb672a245798ec7fb4c2c1dfbdea598a5a54b69b0a4a687f0e938768583ed2fd3aa4ea7616be1402aee5c9a0f659d90ba4ae71f98e4ae2564b289cd2d8e3955cebb30ecea05490b676e5c52015c836ae45877be71e9d7c38ebeb71fed78a86972717a915a6eccb6c326c349df78c8750ffde157ee5864ae8749d7651950675ee319afde3a589b6960d7bdbce302d71c9d95d949aaf96d8d94af21f3204d8142cea470daac5f42b4a1d95613080a65bc9daf8991f966bea58751eaddfacb13695ea966527ac2a7601dc8c8fd495bbd584056550a2fabf2721aae1ca742a4d250b71bdf52daf3ed6cafebb292588635f4d830473363f72f507d94907c2e3d19855965b52e1aafaa522cad7228baf303d5ef42da0fb7599136b6e5c0b7fde6452686defa7432eb616bfde7bc05ebd4b3f549c99c4284db8c8e505cb6f32d32a58375d30bec9de5c69e33d214a47f876b6d7b2bd03dd47bd4b6beca6aa5952257ed2ac36476907bf5c6719e90c5b95c8ed32690f974dddac257c08650b8d)))))))
(br 101
(pk 8 31 0x4eadd3c4b4b9ec964fb3926e6d942dc0aade759bb2f32e731651b1ef13b2ca62933e8739bcc9d62692574c96709efa297fff1d63566bb43bf656e6ba290ccdb90d7adaea9cb3acfdfa29faec4b3851a739a217699aae71799144d1a2edff4579530aa27aa5faa30b1ea152d2b8be335df3b4a4cb01749fade75a66c82b859b311b0c50b79a8f686d1a267215655d6cde526e8332d8c9e311e27dcad9cb1495fdc5fc96922300c6b3975126861caaa0b050d)
(br 155
(br 99
(br 137
(pk 8 29 0x1c66514e653ad75a5527498b5c5293a4b32bd666a38b56ca9a894bab1ac1571c34a5b7c156beb59b53bdedb75b4cae471cefd2da4aadc66f8ac4a25e32d686a4aac4d9ab42afd2aa1924e3f74d277b4e35966d9576b35563596c864d1f8d8a74a35b2a5b14856bd75a8aad4b02f5e0a8560415897dcb629011915f86df88322b4dafb2ed1324ef7ca7ba9daf250a89b0b15e9fb6b0cf1f7fd9a021315afc33a44a7123ee305619695a250ae749dc309a38ede3a20aead7e71b0a9c6fc91fafd574b6f)
(br 122
(pk 8 20 0x1c63ee9c321596cc4551e262d9d2de515ca483bd0c72cef04edc5a6604e919a3d8f13fafaa7bf0f3d7c19f825af19c1f1fe57490ffcc2b0585df58129bc1bb49b98fb813dd07a60c87f54c929f483e5a0b7b9666e596bd52339f624572161759a58a57b7824a966b0d992fe4b2a1aab8353eb8c53702ac728cccba614df9532fc2b0d052ae8d1597e4dd2de96b4ea9d56298cc4ac5c686aa46c4a261b39b0f6e2b98f856a90dc665989314349a875f)
(pk 9 32 0xcf65271fe43389f6ca1499856250e8d798d6852749b8116e96d8d60fb747386786caad643afa9c4553f69ef53b787eafa17dc33570df67acca7121a9659128d055ef15967dc128a2cca133239654b9d5af8cd71f9b7d20ce9c65d6e5605b320985ebc8f38b1c149fd9054564b0afad46b6c37c716e69558fa3da64e9f95dc2c12dea96271bb84b1e71657587e096db0c739c52bcc4b9aa73142cfe25ebb2775143486114fea4af87c86df93005f1aca74e3eb10c5662017bbb89642c675df3f1dc652e1155a45a7753a1ad32743fcccd77a2564376eca19a74990d98921c7e4c868333afb0cd6c1f83726a23fd4ed365199be1ed795f616575a1aa2673ddf61ff98328e23e332183ef323a8b6e93a9c56c85a253a4a3f01378672d2514d90a50c8fc642c66125b8b757748648f1e3663e4747d5886d4c9)))
(br 103
(pk 9 29 0x32c65e5136be0c5226e96344a663f5587f1e4e997c68635e4d108a4679514e30661551e319cdf13ca6517478fc32ab1b0978f09e624e386c94674ef6dcae41e5e5186763c19cb732e5569532b86734452b9f75f1f60b107975c5bb2a4d478640b13799fe4190e6c19d2a16310556f2dff66898373bc6fe5130da3bd7d0e95dfa4765292280acabdd96db5a12e6a4885bc5a37129982afe0f906337bb5e6f0eb141b6bca4dfab1bc521b05736ca85b3467a437adc4a388ab2d0b498300a66ca41b2f5e2bfb866feca95f62b1e32be198159b228c72c69a4339f695d60fbb58457026f2648f9241fb82ac415554695351a5d911e5b0da8bf455e65548bdebe9651c472932ab417a910c6ea59fd7e239079a94cd06d1d441e0ae545dbcc6fe5a5788455f7831b2367f52dcac5da9b628856cc7d53264373f015b2361b999b72c949beaeb5ecd5fb4a96c7eac54b352b88b4b2948e6f8cd57aada57e7f5f46f3fdef7986e571d2969a45bd23da4d71536dc65b6bc2abd176c2e56a6c42fd49e96f73ce35ff02b4bca3374b7ef5965545b8a66d96452d808c9372d4955b8fde3de052db0965d6aa54d9b26659978a5ade2b)
(pk 9 34 0xe338f4964659193b446f4dd0b00d0d1538cdeb56b7fd1a308dced78de2b3975517451e32ad3836d7d9938c6c6ed9ca4343692ca45fb5f83c634a0b07ee0db4b0ce34a39722fbad29f9b38da4dea7cb275f6cc8ba15bfe93375adfb0a719bd52a596456b5882bfe02a35a78a11cb51a859c7a4afe2806e6fee2acd42d294e33640aead9b718ba4d7fde796d7bf72a2ec4aee05bad7a292d8b28dca86e956b6eaa415b1c64db86a44158aa0d47dd918dfaf1bc6f87cb17649bd277b45232ecad81665f190fd6575258a859efcb9351aa7b5f8442c328ff76914816e35eb5ea91b1cbc38845db5e1b76b0a0d14a7e6cfc17f7883175a4b6fd1bc842ae31be49af87576a6ec8ff0b8cc5da355f7bceeca6bdee5b718853c45da34fc0b5c9ba1d3c5fad7b237fd2bc7ba4a8d90d9de9c8d8580b46e298b7a0bb649b3237aa8ddf947be1bb52bd0b493b8fdff5e8138d352262c189d20a5569078ad69b5da8df36b9951a01956bea97bd88dd51dfe21268996e1b5b52bc0b42c20be601846fbd9869ef997fddafd6465b0096d0ec4f755759660c52bd3bb2b5def57)))
(br 159
(br 103
(br 167
(pk 7 19 0x7bcb529947e059b59cc36f874e36f01e2ce347390ae063d855f65e31f8984dbe4501315bce303899bfef38defff927bd7bfa4c366defbac2e47910fc4a0ff7935ee726f8844d0c59c3a6fb0d9b4df486d239cd4f137b85dd643ab244ab27241f91e459b19)
(pk 9 30 0x23c2ee322aa58eab53c1f7f0ae75b5cbd1b9b305bcfb4dc7efd6bd0b1519b378abe219ceb648e690e21fafa5002f5a5f78ae1793c55c5415e366812be01f368feb7ea1defa4ec10118ad942c05c8971433bdd4f42cea0394ab6181ccd4a5592b373617813ccaf6b3368a12f587a1ceb4c99b938158f6181f3a72a969d0de82aa581b47fc608d77cdbcd0580d97fdda13f7c5dbacafc9c5bdf4fb651fd3b7a95e2cae965e6f4395d2aade66389b2f4ce570bc924c055455ca92835b1ebf377682f1b89b83ae1bf24925f9a2baf69b0cea84aed7014dd3b65ff54807bd13794b25508fd7ddaa6e6e7e0ff8ff95bdce94ae43246963fdb42aed49fcfaf360e23f00d671487a3c2a9d14dc6f343a5f7ad06d8dd680e5a726fa744c73a1db62b5f01faccd909cc2effbdf669865a216975bdce9bb34e7563f7e8d715e4af4d7caa9e2119c93371364dcfc15eb03e73e6ce6fdf36291d533cce342cae4763e8f5e8a8e39b1cd74f7ba99b75aa615c5408741592055c9f927c5c237ccdb903d3be151cf8e391733642a92383f6658f96d1e1ebbe39c2e5710a5046b261c50119))
(br 99
(br 122
(pk 8 28 0x1574f8253bf873c781c04b454d2fc439e4aa4c33385348c1f2ad0c6f933f88f152d167294319c20d0721adf34d52fe26b307e22ae5c4ce5529b5689737af8051e4201c55a729a60aaabcd3761539b7cbb8c2864e2dcab3321f154dda677c3fcdc036467479f886aada6db03b08a8ff5e2d4dc6753663d9cb3e0a3c4207d53b0b6cc1f01669bd28575aa715cead7a4aa4547e02c24524a9fb34af4ddb7437dcc2ca3fd3f68b761b49a0d19d2730649270954fe3f54b5cf7023253855afeb)
(pk 8 26 0x2ab8d9aa70febe5537def90f9af37b80b42defc2ad07d1acaa74a5e9c764e71cc90e36f165bfdeca9527eb2be2bed73f18e49cd29a5acea9155be769bd9575955a6fdf3718dfa4afbf41c04e3ca4dd3aaffbd68de73f2e07f8a1a5cd59d5d52d1e9215238ff5e719508c7e5d864d57932915a6f854fea969868e5c4c8fc6d7a9d1e71ad8b64b6c4a4b37cafbf9af1511e1a72e8a37815711ce49a47c5b823f6733f11fe213f9e6953be077bc66bdfcbbb473b5e7e4924ebcf7810aa770cb2f3f71cbb9d23212d92461aea094540b0f9c7a55d42ca9a49a61a25986328f3ae10943e152ab054b4353a6fb5e1939a3da4b5dc2196d7d8f86d6bd7a93c1e9109b92db8cdb8a9cb80e1f59439cb795f0ab4dfb827f7bc7ed277ab))
(pk 7 17 0x1a4f55f0eb5e171ec9f2e1a8f0b9ffde570bbee1bf2f424340eea7bb90f66e34c88f6ac17150f5ee027e4a252c8bbee02fd491bcf4f7d7bde170b4f50cf71ec34751c8b808a8e494b43e493a8f5dcaff593)))
(br 103
(br 160
(pk 6 18 0xa161b691f81d86dd3333a9f4fb49db6152d8929ac10bbdf0d95c039b6e983a43dff1c982af65ef)
(br 171
(br 167
(pk 9 29 0xca7265d26ef32e257814ba6bccecd8a9a92a4e7ec02b9c747d55e4a15b0cf95da3739329de32e8af736e457b92a0e7d2b8742bc1b7d9197a91bd8e3707883585b9655d68fa17594d02860cae1d6d247f7985bcf7ab9346cec96532b128e83c5525f3de250a874997ba4936c932c9bde6c21dff8b3da72617db10be1b32d8b03f69acab116b47398b3d261656ae483210b7831089929ccb5ba922ec370788bb3bc2cd943665b2d43a4a5adb8b24bacc58565bc0959cb0d15fac259629a26a646a1e26dfdc019746a62cab3078a0e86e6f35ff9b71a4d6c83d5252b1b9cb46ccc40349f7fa8fd6be91765772b5360ac1984841f70bc2945769be6593f20f3619daec35df695806f354d7cafbf5a56a900de6b4edca7eb790b35d6ef702174ddcd80bce485a958588fd61c5379855d95da63e6de66261d7f5c1)
(br 122
(pk 8 31 0x861f1ce4b97ab7436d209bf35a3120a6be6d35d5dff7a98a9e1429deecd56156dd8e5bb0dba72d726a8c92d99064151a26f0431729b9f906fb348670fa4e126d0541666c97fcfb6bca7cdceb0fb4d9137eb2115c9bc946b04e4a6c7dc9cf3152dbfe02b115f09a4844d84d8b6ae670f362b7af289ac11c525ea17d6c19f6d2c262de4198bac4210adc9932f68bc08ae830ce1b0ab6ea59a68a2d1b65aea93915f28e649cac0b4953d88ae7241979f68d136c1035f)
(br 162
(pk 7 19 0x1645f67f55d37228ab5e1f7fa3a2b9761423f164ae2b851a20fd5882dc56cb087714042af8707ccdb9ab9288db8166e4c8bde68d09b65bc15dd3154f595d82aaf940793a67651a622f114ae9a469f8b58e8232b8103c88cb359c265f4ea2c030aafefa3edbc2bbdffa2f0bd8a347ecb8200bb215fd2500519ecd7c8acc9f6cb8a22f9ad)
(pk 9 33 0x3a0aa4a0c1180ab21b8541dfc56aa955b0d4f10c3e330169620a9fe2193702ebaf82a42e439eb57de6c51362139aac8e142e233892072883caae0d5883ed2f57226ce2ed2ddee3fc05fbcde65ff8ce2132abbcd779673de04670a12bbecd735d9442f72644dbb4095f04afb3415cad27f7bad02cdae6877d99398540e0f49eaed560f96e31d2e4b47581710a1592bbddda33db4cce541fa4abb7e9148ed202e58a316cec565ff60b7442577bf0805ff576d7a9eeb11c6e62b099ca7e503fee1f713c7e8d5953c2a59ff9d66710b16162efb5c73d68635d7966620b32e647d83e715b90b377acc7d42be1e91efeb0740a6e3f229c8851af362e684c95c1e48cd6ca0cee71efb24c81f57e48c88c032be68aee22de500937cac4b30b799ef6f1aa0c2a5b0dd6d57de6338ffac5ce624dfad1a05a167bdbc7ef32bf825e0990f0119c5d8ff229896cd8b9a153b9c3beaf9f601ca27467b25717abecb5dbcf5d6a5))))
(br 189
(pk 7 24 0xae1bc70f66cc43aff046a84df37bdfb22bc900c4d06c78b050b8d983d0e922ccef0df1ccdb7bdf00c7fe8469152d66db7239fd528f00d2532b1f615f0525eacaa96dc3da56d780728426cb8c16c9bdb717c3737d0fa47695806d78bb3f8e8fc66e0cde018bb3fb5e9aff84dc1599d182d9db39)
(pk 9 27 0x269828b677362ff35fe156ff5905f27560fd9fdca3cd600534b5c8d58537390147b2b325b3a31f6547ceddf1839b3922d942c3c2aefd82ceffc07b91cd9c95b615597fdba6a00a6aacd46a0f0589b7a72cacc87eb50b9d23dfc5f0e70deaab03da89b0b17ce708c66f044d357ab97fc4cab5eb1c6b0d535c84e16f78f029c89ab6c2ae59703ce415f6427ef2f72e841be2d7f9172abdb619e750b04dd285bf5d6c39143eaaf6d92899eb3be64e935afca3adca75aed79d70b7e8b72d051c93b9b6bcfb0213ff93b65ba3a60ac879664363a2cdf48b28061d14dba6ed3cd74a038117a533f42e743f66dc87269914db393af559da4d5ef4c982fe5d17f5639c17fdef7981191eeb0d691942cc84ffe5abdab1cd481e7f061f80c2ae0ce5ef3d4fe7523a12ce5275eb77c37dc9a8cd97f1f067e2fd1be3fb24703dc8bf3aca738e556fe7ab042689fac18be60bf84ecb747439f5015eeafafdff35596da4ef7a664802e48f91511cb51abf8917356cda6effac92855ba2e57))))
(pk 0 0 0x0))))))))
(br 137
(br 105
(br 183
(pk 5 18 0x8f9cc73a1afd51597196cc42a0a9d8973ccad556332f1efe67a17)
(br 157
(pk 7 18 0x1bc982b5292cf1f9b636133b2a47eafb5c1c2de1a3b49356ff7686fcc92cb86b0d3896a489ffced2a476639632b52ed079ac9250a89ab703f18c49a26d0ac1a86bb4b7b20aaf5a4a9cb0de538c2aab5935697503d5493a161c26db698d)
(br 115
(pk 9 34 0xd5c64bb6a22d8746fc6f7c995958bef74d3a9558353699e71b7b2be60e955c625a6decccb869db5beef04f8ccce30f5e29de064b44d1f76ea46dadb58dba53ad95e90ccf1354af45f62911684c65077b366373b6cc1ebeb6e2590d7a5b725738c61f1aaf48fd8352bd0b492da82fd0160e552baf552ca262a55928abffaf40ed22aed3fe542fd1d4966ad60f1938ea4862e0b954372dc19db0173b5af3c9b2505ea4a2eaca25f9c718cd9aa678b4ac030ee926a3bc8ef6791d1e070dc3395398982a369a90d8f89b2bc26d6f8626bf426c54fd1914e4d2971979c74159312a75c26e11d1fc2cca0a536a5c7246a150164da4f511fb5d249b567b89ad29de6c524e503d6952c44d3b1f94e8a53c29928f4296b4b06932f7216b6671b5c279bb5bfed67bd903c5bc6ff7c54d394e939564ecc1fef96abe451d90b6f1fcda495ba53dcd4f7291f9a52af42ef5cc360d150d70f2932ab35d6eae0a987a5565ae4617e9ccb64d96cc7ee30d9aa48bfcf960c82adbaa887c691130ff2c9b0d)
(pk 7 24 0x95255d9f81f92b5b6939246596a9159867671b10eda81f56a2391509899621ce153b67b354bd2650a454c59519e2bc655cd82b679ef9dedc73678bef7cd432dd510781cea55316dd919a1cbc2e65891132f69a919b8d1a4345c0415bb73ca9621222b43a14ea337197aac05442eae0564d2262573a83e1b6ea889b0bb6ed64ef5aec9a984ae2a34a4ace961df7))))
(br 113
(pk 0 0 0x0)
(br 98
(br 93
(pk 0 0 0x0)
(br 97
(pk 7 27 0x38c54d447fb8d6b54a1a69190756bb3e710dbd3575e192b4facc96b8c7aa95fb4e58957181a36f3c98d5af250ca3c0ed2d342d34f371ba8dbcf55a31537a5543567268fcba0ff2a92afd26b5f661d3aaf9660c87ed01)
(br 89
(pk 7 27 0x37c5ed30ead517bf9e79d4832432d722db53de7aab5f9a5b66d83d2af7d52358a85e3d799cc3467ed93a333c5c348c9a92a1b46bff3965efed7fc0c97a16923d76b48acbd870f7f9f3d91aac2a2e8ff52defafdda4d131d8bc2b5700e2b022ad2b3a83)
(br 102
(pk 4 6 0x33c0d5faa586265e19)
(br 115
(br 99
(pk 8 29 0x2fc0693c5296ed3388cb4aaba754997a6f59505fb6d97a5d02b0bc8c64637fb3cb388d62ed53ef2f7df2f61abf00d54b93cc9b4db4f5e53f58cbd26929cd57ea925d798f83b363cab4a8951df1af594ee20b35e3de4ad7f9686932d7e71349447a542dd6a27107a1a5212d3dac6b19b4c71a9376fccff399ee4920b3e26bd0bd2321ca1baf75acf199b333efca26b56f392947480be33af6cd217ec4dd48771996525b42c358681af3928b726bf54ecdf582a4a599ab4dc82aa2dbd22efe18c8cf8689895715fb8d24526aa27569ddcc97a0ecf4b7ef5f7b86e3596da6ee567112f5a1a8f04adffbd2a7cd0e6bfb33ec057e8ee9ccccaf6166e519528fd9c46b4355215439c7c465e8c8b9ec8e34a15435476c8626df9b6e40ae532a54a820b958fac83ad)
(pk 8 29 0x2b8cb99296aa4df1ef98c3f3bde5b8344d6560af1343c05699142aca9e7c6873ceb626ed97a068bdf32d2d855b6726f9150f91826e6ce0d6f7915a6a92d8ff71adaeb1312d96dbf38f494865bda3cfce5d0cbf7b068cce293b6dee75ea51ac9390ff0343d751373ca7170ff2ad34b50d79f4c5e9fee3151344d034eb7500d723d5b87674f7ac8dff2af4bb4cbdfef3b6c152bf1ebcf7b4fbe0fcaef8cffaf83f79cafaf7bc8a3fc85f19c6b7073b7d35a7e665aac94bd72eb2d71a5429e95656ecd3e91f19bfe72a26462ad34342e4a80d6dad94f69f39efe329dc72d90376da3d1f5ef969be2f83a5707dfa696ce33fc52ed36fce079bf963d0c80fdb65933ce2e5ebcfa4edca153b))
(pk 7 30 0xe6375596caf5f2f3ce8a9ea0806eed2cbdd7bac7a150cafc01a4a1955bf40e5a5f96658575271b531f5901ba5270bd4b690ac7f8a57657ece5228251595de552d8486cd2f75afcae3d32c0d16696c34432d7f682f4a924563d01a1b54432b2438715fab5faa5c6ea1f9fe664ea62d2c3a291fa747f9d8192f33397e7))))))
(br 102
(pk 7 34 0x640d9a1a9d01b5f136cbbacc495b2ecd85af2c976e56a6c27aa5e71fe214da12aa5d7cc44a9fe210ebb53a7dab91b94b396274f02aae3b38a3ce54149976c18c477ff18f183f696522e1a16cb478ac04f1dd3d345e87)
(br 77
(br 196
(br 151
(pk 6 24 0x1cf18320ab9434e20a6a57e72939662e81da71e32cbad46ba4be8d6506498d37ca6a59ad31fd1b8d7e86a9e6a0f2ef590ea344283ab7bc2b768cefd65)
(pk 9 29 0x32869277b936fad69136f8c2fa907b6c4d68ce0753d4eab868ad3bce3a27bc2c657dd343f15056ae7521fac0b38c3a6676d0d216326a575134b955854f7f7d7e549e817960570aaa17b115cecb6bd41bce8d0987e28ad2f5ac95168cc345abbc4a9485f942f4d0fc562542bb20acf43f0af2cdb4dc3f2d8ad4e3b4a5385e3b4be7329522bf7099541c15b745b4aaade70fefc0e3b4dc7b9a7b9d4b659b0c9452f381d96d417856ab66bcd6b2885af79d4fa426bf0adef7be621515f86aac2b2f79c4aea0acf425bd17a4b4b2bcced373ffef9909e1d5a5369a8169b96d0d5ebad56db0c856c9c6b4e338dc9d9e59af8689734cba9309d475a71feeaad5f1ce932c15d7c79995ab25efd1575db355429e1aeb2f61999264cbb42f870b92a17eda45eec2fd1f8ff7984f216bd7beb2577ebddc69a214eb0d692d9544c9542c7fbde1d2ef624ef0cb495dfa5547b0ac928fd9be70bc4dbd6934c79a6e42f85b097bfa762a454152a48fed9968d6a21d5fa1b96750b8cc154ab6dc63fc4b641555085978fe3c989acb2a9ab9144e72de7592a8cbdf1ec9a3))
(pk 9 29 0x1d9c63b592cb7c0e6a26930ab4d18ae49a3af9e78315e9633b74ea4a13cb5a437d6b13a304796576981b92c7996869d4b5444b8ad213ea4a5c1809edff56cdd7cbdf39a4cc18d3abe7552d0d350342a4ae23484f3b34dc803483536b2c323339054fec9af6db2ce78cbc8f10d77390df39795e34504545597b4c3a4ad26a41ad7bf5957fd242e4c9347f8a92f0e85d0629db5503b9d554e330e80d136cbb24730dc95cd7ffe8dc626f3a0c9a8d52d2a57c4210a168ce4b30b9a92b2c1bd2258ea7626ff85f06d7bf42f8d26b8cc61c0347f954a7c69885ea33b0eb8fb437dc8bc13dda7ffce33a962bc1af5644d9d4aa4aa1d1b849b85c2f3b2543a8766e521c76d348a0cc4aa8d133d29647039692b2da5af6165329d61cdf31075afabc18544c13caaa9f799a0be49f955c6572550e0fa162b))
(pk 8 23 0x79c2bc35071a3ab5ed33a1501a622ab5e136b73da42791bb6fd30f0d9197ed027e58b7055b39e0561af3b4ab84f7fdda762fa5f7cf41659315da4c78c4e84f0388586a9132565a35069a0b73c2789a0df604fca009e76a9575a7deca8581a9179d06278a558648ecb0db4b296554cb932ff9352a3cf9462af83b5ea9133cfa416e365b64cf4aed157646cc09e7a1d66b0b2aa44cc5568c2509eb5b4b3c068cecb62932910c89935c6c2519da9683722ba1a491965a160f92a2b))))))
(br 134
(br 115
(br 152
(br 98
(pk 9 29 0x32da486dd7fc946834924fb67cc1db6b137d9eeb3b8cddad349da4aea7deb5e25f7c3b2f5ff9c07bf8f57e4ad2436ea684be7218f57e155b45e52391dcae978c01a151b898f5c6d24adb49459cdd69bc687a2f550ac5b85babac9caa4d06bb4dffefb48d06aa87acf155e8aec4b66aec14384e313e6a7857825df23dfda473b3da11ac2e3d5f9c43a65f1bfe7195d1679dfd1e3d0b9561a7192c661500f7a2b5490d1c64d254f59d1e7f0abdf148508f424e3b5aa72d7b82254dc5b706c955af0ab1f7957ec89eabf657fbec0fa25c7d670a147977d6cc4baf1ae916cd6646cdc03bc6abbe25ddf7396ceda2dfac659dd4f2d9b4cafee771b05ff4690dd6457305ead992b5df0bace93bff11fe55666dab2c321b49ccf3f5bfec46e85bc7e3eb39fc8f9cd77c1554fdceeb2183d38b753daf66457dd5b9d673f13dcf77c3beb1cd885e91914b2b6626cf0820bc68f269eff39c8ec3beb3146b054f18d38d56cc508b77dd1)
(br 161
(pk 7 20 0x767a4a0e86bfe0b323fffd0a9ba345b72f7460bff9cdd1721a8deb6bc6e92c9469530ba7db2390dff3e5fb82fd13f07751e94df59ca9b35ff46a1a3d291c9dce657658ac15bac484b6d85d9e1bb3466159ca4f3f8f4a9a1a7159f8ce31b)
(br 105
(pk 8 29 0x2796ffff595171d3a4e0dd3c2a1377a5b5dcb69781b627394efb2c98c68c7341daec79d880ff39fd6739854539686b35c74d96e22f684d670563c5669ae715d778f7d3ee12132c48b68bd669d54bbe5ba9e05a356d26884fbdfb185fcec0a6fe07f8db71ea28439e7996e0be8a02b6c50934a9771dc744dbd157a8e5b6de65ba9e215e937b318bdf53dd99cd6b6dc8a9b452bd6ffff87e239cb3b696ea7dd7f96d615e80ae326ffe34e8d29dbc93f684369f2ec84de31219aa984a6fb4dba29d88f151e8ae48e35e98bcd9eb6aaf01648958ec12ae26c9ad317857c365dbef)
(pk 8 23 0x38c1e1510bdc0e75a6b96e90ce2570f6c8bff7cb0ed96d4e365892a5971e54b2c762612c4538bc1e0689b250be1b7a3886a07478d3770937a56103f8cbc75b5a2115372dc837f5914ae4b091d74d8f5374310a1def2ab0d91aafc860f999d28cac0e17c38dfc61d9e85def610ec341285114ed779a5c74f1d673667d21a4d19bde7dbdffe669ab3c2aa28f23e433350d7fdaf2b90c1c2fc150e536663d1bc74bbd3e88a254f5dfbd3feeb47d36b25e1b4e2455f8ee1f23f48b3868760f9adc63342e450dadb34a0e2dc8af77b9cb323cbda5c7442cabfd77daabbaf66cd84d37b9c44c1f5acee17e5a3e2f48a76bbcd34ff3bf80396d2ac7bfbdf2f1161ce38d0e8861f6197788bef4fa75d3c7a2b))))
(br 157
(pk 9 29 0xcf00d35f6c034c56d645d628ff8d389bc4d167f12aa8db8d1448fae477e78cea4f32665476c56f9af0e18d4d3601b6454eb8fc3caa137f1ab7894d43aeb2386d53ea138b7235e4cb436874fa3b6153c8b8d7fd52d26fb748bee131a6fcecfe46fb9eade6bc9b08b1add2d7680b52248ea8b5eb637aa7de8be330886a178ce6347e25b26bb7c66f7bdf06cd6cb3ee7bc5954a43fb0b5d0e14f666f89bb243fbe599e0b6596d65620d50513672331317602932db22bdd7aed1de95ad24a2c2db23989c64c3633391cb8cc73ea4b389bc64a7202b3c9949d4d855e63b1fa82de497696c8a38f4d91fc6849e32ded9c767fe719696c1e65cde724afe02cb6ab822a8e5aeb43235d6f4bde92178db6355293aca27a77a9b12fbf0435f2a265b5992a3894b37f05788cd2c159ce2cd12b9c9e7bd1aa71d29d8254e28850a818b4fc5b2712c38fe8faba7195314d0b675b839c94b6cb7bebd19a1a6f8ff01a87432d40ddc476940f5e2a635b8d9e93d0d2d2539a6ed796c3aeb37d0ede2b)
(br 162
(br 89
(pk 1 0 0x2f)
(br 155
(pk 2 2 0x1481aa7)
(br 154
(pk 7 22 0xb2fd1fef7d276f32f150d4799a4314d0d23b1316da095704a298fa1a1d47c6a1c4beec11d7e67e2521aa48f8a6fd0ce11cb05af468fcb64ab30ee94ecdbad693dba1779d1a0f1d8558fa1a068b3006c34a6e366b1463af390a8e71f92e9)
(pk 9 30 0xcbc1768841d91406adfbde67bc4d3ba7bce79d932f6c5e53f8c3714f5a94268defcaed1fc1132cb4511455daf7c22dbba9b16c2a47d0eed3b4bdc64a6f7b84b8476ed7b86ebf0c9bd7acf4d49c620696f4e1faed1798e9a77ba1c2527307de5b86da6e09974e6f536457682c12068848346585c1765a6b6c8a77195cb4c8552bcb75ebb705ee53f994ede628701b6d11614d253c4cdc33d6442f7c8a5729ebfcbc10551fc226c29f803517327bcc2250d5b50e6f0c8bc2a63d63140d14a9d64def7ebc171c9dc4b5e158b2f54f0b3cb32e7d17afdee5baf4ee06708dc2a6112e318566150baf171bdd1adbbce8a614b82ed429da453f34cdc45ccbac45d7d4820bd6575ac9b69e6f0be9d374588b72ff9f9efaf22ca45bf38babd63e1140db27f8a7c12c82996e08ccef8429fbe916da67e6fa15d6178fc0d0b7a78ccb34f058aa6cf33f37ddabd7180d2dc48c10754848a859e99b84d4571e64315ca2bdea737acebd1767))))
(br 167
(br 97
(pk 8 22 0xbc3561855cfa91e4539d413dc5f64f70e72fa0a37bdd77a9b22ac9ddd6119e67e921ffeef7387ebbdfc72591d43473838e67d2cbde9e046a77bc6b1e6e75ea96650dd708f0e92ab3b226c2fd7b49dc8af554ddf3320754b142aa77bdee2e356ec598ac245536f783fb3371ceb9ddaf6e97bd62f40c48b6c8caef7d41135412bac9f8bc4d54af52856b49dd996d654dc9317f45709d740c39e9f042f268f7e0c345737b2337d8345ef36da8d91efc1c7c868e9af13693d042be0fb8bacc935e9ca1bae17353bb088344dee6bce4bc17ed44be9ab5fd66ead988a7e50554c79ea4d9faa7c13749552eb3905fb516bcd79fcbcb663203b0ce472d44da2c4f33e7)
(br 82
(pk 7 30 0xb3ae475acbc075de359aeb6152cf185f0e038ad8ac22175aa7de5917bf9a4647ea5ba6d0d6f127d7dcc8e9e17a28de6f8565b7bd9183c5d6122bdf8b2cd049a7be1581401456e337a065e979fc15a2b75e6257e21dfc8abd6ba8b93df16e4dd73f9157ef7172cbdd4f22a2cf74d1d)
(br 213
(pk 6 24 0x37d90269e93a4a6a502c4d9220a5d805fdc26f2b8969c928a017b57e7666920aed54fb8256e77c115c24fb60d4af264b7576fd76a4e775feb8568730c2984ff5eb32eb)
(pk 9 28 0x5c54f1853f8fcfdc3fc1a7b8148a95e25694c899158affa10bcdef9140560d0a84dfb9e65d92b09957938992e84df32642a457be28257faf72f21a79d4c915d52f7c574d1781f2405b2b0bdc60589b1052650331456718a89ab62e88bfa10fbe5764a150adfafb2b8915325eefd49c7dee92499125b24a9c0fef8bbf4eae2e8afe709b68344add6542a2f7b91fea572116c37b3c11cdf82f0284bd144da2c5d2ba1b82bf43bb4054dc06a147f847c62f3545bd41edd148d65b0150d79def89b4dd0a571753ebb5d6871ffef0bdbaf73055f231efa6aefa50b1f60d47bac6b2d8bcd2fd176070ba9e457beb6b8d412bfbd0d07d97b8c2ef7fde2b45afce5e76460375c25646872b85fdea7bdf22b7c7bf5d85826bcfac553a14d7ed00759e137da7dc49d8aa08fd4f82ed32e02bb35ebdd347bf04f7e9fd34b79ef61eb12bdef7609bcdf7ac9007f7eb81a01d2b8cde7f6080d79d0d39655c4669f72f0c117b79beb3136459fe8753daee30bfde57158d753dea0acbbf7837ebb5b7ab745e8a7aa6ede17fbe3f077facf5819ef6085d15e59bd447fbd822ec6e2ea068b7f23c6a52a24737c11b1f3781a24a501add10a07c66288b82e44d9))))
(br 172
(br 97
(pk 8 28 0x17b059a939dc76629415ed76852685f522e941c149c17d42f38ba89fa4f78966b0a871f387466cc84934bb1d9ddfc592cf9c54f9c5367debf91582d7b32caa2e9c03a3da59e299cc86152d3b84935fc4fcc1d0741c9ac7d7d61ad626cc955950bc4878531213555a25bd527855af03e863f67c4776a0199b8f871cd49ec7cb4642d4d17a3cf8984a7a4c112fce0dc4d7ad27763e8b1d999e6437bbd6b046db1fb60abf37c4c2a191983867862696fbe0cd4b92cb4a827353dae2f1c8bf2a858d02a50407f39fedd3893423fce7fd48d6fe0fff3c9ca0b4bdce19219375ec330448b71bff01f49dc8abe7664cccdd8639268d3e2b58545c3f97b7479d15551aa9697fdef4a8f7bfefef587)
(pk 9 24 0x1c2bd78ff2a9794daef0e9669f4b46997a299feaa7a2ca70c9e77a07457ef2f64effb5e9bb8d6b67eb9aee3573d525e7354dc52cf3ceafee79a6df7c30fdfafa4f7057ae9a14f6b9fad0cc69af1c7ae0cfb5fd9ef545b1f24b98840b38f5fef24c6ad6723f7bea78914e285ae05a82caad625a9e217bda425c64fa55571fe08ee0bceefe763f7b8762f8d1fcbb1deef8251aed438e85e42bde2f457a27bfd91545e3f678a5a5ee3be2cadfbe33d35ef95513c2b823f99f8273520a45ba45f9e25a2d7ed78ff49ffe048374d2ec5ac1aec3b60ffd0a392f1cddaee03c93045410b9d22691a0e71a8493af35fefc61fe6e8c9dfce3dd1a8a5de9f42ebbe1d5b58a3f1cf9b75c6f7849e7aef3a545a07c5ab314d1e09c51bad68d307fe4344f3dfef88752458b884c1178a987c646b5dff1d0be9c455716bff0a7715e1))
(br 92
(pk 8 26 0xd367bf50ad21929eaa53c4313ea26433162a98e0d24e2ec7e9bb5efd3bebaa6034b686a896b050467762a9da6859f4a967acfef8569a8719bce00374d73a8276870ac953101e9d0a75cdcaab68fe34f5798654f513b975ff6d03e7ea7108550a3379e49a9da1a26db515fa2c0e7f3ede602b2343adaa08842a15b5c7fc61fe921584adad79918b315899be8734dfcfb7ab5c1e12f3452f0bcffee3fa1a0e8cb2a31a23b2a8feb42b0562a5078f04d2d7065680b6550d4dd545ad52455857ad9)
(pk 8 28 0x378eec1d734a3bd4fa729c233146d3d62c4d3b04df8245ed5d6cc816b683c258dc6f20d2eccdf529fdccdbd60a62a9f0412f34230a86f6a15868aa438eef1cd0d17096070c96bf441a7317b05af5d835f9badaf21b05dc536d74d53b4a6eaecedfc1bb051a60d381d16f38ff650d61aa4cc264545bf5d6179142ebd5b48e5dfaf4fa8d136fcf7a785586a985166f38651ea94a8d46bea0be1a9b5101fa41cdf3d46e6bbd5cc07a79eb16451757e3b1fe15c7c6bbfc39a40bef5a10ba6f5253e9350ea2ac8f34d19e9aaec775c4d9f453a2a1634d7c8c735112c8f4f01c6d349cefc070f83b1f8dd369bd1af1fc45e26d9b353da7ce79c4da9090da434691c3266cc8a5e69a7affd40d)))))))
(br 151
(pk 7 24 0x7ab5e93a3ca991486bf1ba2eb14a6e717eb28bafff19a906297738c08907636c47abcd24497a1a38ecbd4276cbfffc031d9cd7a39dfa8314b7802eaf7c03af15c6eca837e8ce9b96d84738cd4ff390e2e79dc78a1eb95bfc95126f2bfde75f58fa82bd4798809ff2c7515801e37f3d34afd8f86ccb3549a8a51e1d65a1c04ebcd3179a75410ad0d79c2e3dd7)
(br 101
(pk 4 6 0x1d7640b2c80785242afd)
(pk 9 39 0xc11729b3ab04aa59e1d2722b4827827a1d0b8ccee0c81caab5ff4e91c5307d1e8b228231ce5b275250c0b4ad79531fe06a912e11fcccee151dc5c26ead2245a3d0ce283dc103c4e58ad066680f9cc12bfde615377a1cfe018d6d7b1f6655dee1b0339f6f7142ffa6e059fcc15afd0d8958714a985759955cee75b797a2d4f35cd732cb291a0c2fd687184fe4db2ae65e54420b82c15c92cebc730ae5a5fb2ffa199ba52bf56b53d5254c4a360d9672fd4c2ee1cf2d4f0ac9a33039f11fe69c2c17e96899ff29823fd9457b05246b5898cc2b5483ea7b2982cb25d21b751fdaf378ce6a34e0e134ebbae88ea34d955233e13090a4e0a0c2b15115eb4b6c14a9899fc2aa79dd6b7eacea248dc44893ab9dd37497fd06d7bf5d77e12bfb09dc363fdee8b53deabfb6851c26a5bb7f9973bbb50e4d0ed77359b728eb25834edff924430615f492bb4fe65cca376477be945c4c22a599b8284560d996942a15bfe4d3bad7e9241626b2857af128575a289a8359229ae6f4dd0e6230baa48a1b5fa8f5a1a753072d417b811ef185e130a42b2f51023297e58045d9184d34cb07c1996c54f4341297885944bff12a286a9eeec579c3695))))
(br 145
(br 127
(br 119
(pk 9 37 0x22c98ed9a152fe4f3ac8cb629f24b72da03f9b32854dd6454d5e60354e4ca3e0d89267d1480325e779eff2beed4287452034fe9d799fe55bcff4a789beb24e113acd62a701b946286e465fbce032adf6ae66e443b0f03c41a66758ec8c0572a920c2bd7d7d61768ff14806a0a2e9273b9d01aa942a46f479dd6ae8a22ceda556bd43595e76ff17457e0da503ed3fe2a0a9122b23766a92de2893acb9d3103337942e023bf572d174428b23b4bcf0645adb09d9b1229fd56d350526448c59723cb6a0d3a55dea065aaec4343d5c67af8ff3ff276101f372ae0cb4ae338af6d61fd2495ccbb355233b7787794fd1dbec0fa759b64c54919d85373ace71fe49034afa6013ecdde4dc051fe1eca015c8ae11ac957a6c2499d623ac2862ff8850375b4d7a7d8bb9a24bc2bf560fb292bad9ac209021d646a972950e57e17254b68b6917aa4fe247fac8b6a96280b56bd69bb50a9a1524ac36e91d77d459ad2cb8a3ed88ced32f40d0a5a8b09f9c2fbd646654d1cf36b257f7ccaafa9d0a81bace686898243cabc5594e87404563d)
(br 154
(pk 8 31 0x6a2f21aa586dd33529d65fad6cf12090a141884bcb72f55d5dacc91ccae670bf5e310917b5e4b9921ab257396bcb719cdf39d58351262c910aa607f5a3dbaaec5ed7fe93a92722f5a75924b44e130e95050a8689977ada4a432cb2e0f6bc8f0a4d47a4937c710a5ad31a21b1b257aae79c49650df78c4ff3df844210a4a744c8e4a33a0c865a5eeb16c58a7b1558bda71441b1a08b4a7c6bacc41e4341932c5458bcecfc8d4ebce86bde4b0ecaeaec4b66f29165fb3c48f45e5b50566064691e0b24a38ce555058e1dde91ab493b91acb615449a95f82e3d8e4523968ce5e079bbcfb46b1235778c6da0790cf42feb1d64d9e574345f84ca9a1de977)
(br 161
(pk 8 23 0x35fe7651fb229dd8a0f01077398daae81cb566749daf855bf37c522b879fc95563f22326f33b05b3a772703e1aef4481f93f7ad9bfc7726920f19d9196f6c3f79c1f22592cababe12f33779f60f32e556209351ce1b898d67f250baf5fa1af354e02aec4d27b75a96e0db1e665ccdd2df3605d77d7c597fc499c6a1ff393a7ac8c47f9c5d3fcf0fd564a02596207892d4d049ef7be8f63b36ab5a25b142a2bbb824fc3f262b)
(br 175
(br 56
(pk 7 22 0x5a2f3f5742bcecd88a7724579d1a9367d9c87e2f9bbcc75770bcce7bc562c9d9dc67a08938a9ba06cd8cf942f4d0be9daf0ede70ecfd0366d4e04c5428ce9215aa9d616de9348adb6bc04ab4f62bcc15c0d1eff8aac4f77b918a49785dbf17acff39d89)
(br 63
(pk 8 24 0x35f9cec3a91254aa0f2690cb615877247739a065a43255567bdfab6150ea74158ec3c48ab3b8683bca1d078549a86a068553955653ac424e6c79a8c43e15b49fb560ac774f0e8770325c50bcff10d3b6e83c139ac15370eafa431dd0d9d21af3a9d3702cd92a4dbf436345e9107b5e75e28ef3a9f5919258934b63fc42f785eaa01158ce9bacb364c3bc34b64d168ac7f932b27a214565b4e8ff32e49572696ef388a5e1ffef3de99109ef12214c7ce135b9d82f3b09bf3f)
(pk 9 27 0x577ce77644a1a8d488ff2aa14c50379a9d941e0972654a840f3d36bb34ea1bef79a147fa9d9456377cd3a93884cff7a1a3b12b6408b7260904c6a69d64d12736434ec7faf44751253ab3c0af5b57759e752b6b4c95098d24d38b63f5395cceca9b89add3d134a3e7f782eaec5b245b338fc7f8aecf3b1761d95c954ea6417ca2d62513db201fccd2aa33a9c5ae6a9314dd448ef3d5d7cafacbdf9181512623b79e282ef340cb57e256ac26638ac271a2dc8aa481ee83ccd8ba5786d7cafe2a4e0571a5b590782bf7a4e3fc2a6b12a81e6999eb15ced918761daf47f82323e9166b1d5fce1d5e7afb15a64c8ed88154bf75f21a15a3de749e44e69ba06eb42b5ecac25e57c159758a359320a9795f1219f085e42a085e765e95fce0828acff15c9bef3f1b60f1fed7a6856d0b4d8a938ecf51433276eb0953c6ada2126594672d8f3f5b0a9c672dd258e26fd6eb7f9556d2da2b232680155d769e7af79d62b3177)))
(pk 9 32 0x3492aa59ef39342b96c69291b9ec8dda2560c66d5748aacf2615e349b054f451553ab1d348d1e899c90d562e2574c6655cfb5ebb495136a9622188483dd9ba6daf8136532f7c69f38f43affbdf54809353bef02a71be755ab8bbd36aa5419b9da4dbdf1093255fbcf385494865add5f536bb3468844937727e69c211c96cd3906f3e291a61e6b1cd39ec51599b010ae061f8be15b62149cd2af0d31d9a2b2afcc8d711e90a76259b94534058be0c86f9c8dfd0ec5e3feb29faf61056240eebebf0951ab69264940edd79e3c256be4cd04125a2f1e8ef285e123d507df11ff795f10ddbed0900d0a97b100d17b759a66a540e8185cd5b6a23d6979ec85e074dcaf8add64a20e1a7acd98aa82b16a5527abacd4dcb36e8ae4ab0e931d1c00d4dafd48afc6e2bce4c8d2120ab1ab768a4ab03413e703c565ad7b0978035e707aca6e12178f2a61a46a542b16b14545aa90ae9504fcaf8ae259f96b6d28afef21a7ab68a054ed7ef7b09885caa0a88b561d8bb4c95318d268f39d8e7257fe1d1491d247a72228967a742b77)))))
(br 119
(br 122
(br 155
(pk 6 17 0xa9095ac8da64d228c4a95a54dc8c40424a98cdba17f75f965fd8e4188aafb920c55ee940f8e476acb3ff2744a24567bb786b41e9)
(br 187
(pk 8 22 0x40c664a5a151f70d20c4adbfc0fff9bc01833ed0a0b79d039d03de7434d653b2e2d54dd61956cebceebb23179eac05ac8ac0f05528a4c1f701aab79c035570d3deda0aad8b5537beeb01dd6de00fbb5c56618cc3fd534349e21f511683946ade7b2ae3788593a076594cbbb47f9891476ccbacb6fea93901d5d49835b674bbdd603b78c4b5d603f3a717be5b5d25b25496e11c74ac4a75d4a230fb75ce9befc9dca20d88781fae7bc880f9d48b2b5d6d32e9f40e4eaa6e492eb614eb5c0343d6c616ba9e92ca53bcc0fff12b622d8784155cde02cec92b9c57399f46effcb68385c11bc6fb22b4c857c74638ae74af87d685c35b763c2d1dab01a3d4193ae4921e1827ab6893b16513ab09bd4e02d7215f752eb4d)
(pk 8 27 0x1fd37056dff6ea4e2991759bdda3b7be62576caf4668b3422a39175f8ebe7548af95c1f252d9e0aa401b9759bd7eed3118d979c773a57ce6d7699bc7f8be6b1340d0ec3bbd2be81bdfc11e77fa2253ff692762250d7e77be3355b4aa7fe1fe4ec3512a6d2ab549bbc8a62be9c96c5406878d09535f9656595a52fc91aba7319d8611932f50f711ce8b6b44a9a8b55b4aa59191564eb73062648f8b6dde939536eb6e5fffd44ffba8ea39c9390bd60c751b8577f2d4d198e51e17039fdd6026f0a916a473bd03e73640fc59868ff38aebae9116ab51c17ab74159d6979d992da0d7a8fc710c0e03e915862de6b063a5c81b0d)))
(br 152
(pk 9 27 0x78ef041e35aaf51025cec951f393ab7070c10f1dceaba35a186f1dc913109f70a73098a84d6da63579eacf3c780f75a9e4ccb8e7558081c1f0ad481189aa5357a2fc3d52c7478c15bfea5bac307de71d935e9f613558a8d5ccbc0718d5a3c4370c1f55b4c240e76e421e6af43a49c161bced2b3ece4b6d30aa5153011df806494341e75168f37454f3ada45b62f553722e289e78b265b4355603f3ae6c80e4a7ad2097d62af8511f4dfae1a736ff3ac1c864a3521a3a173ed5d53c874462bd0f0a8f4c1436ac639903eb66d98914030a82ab6c8c9a0f60ab8b6e0c8956cce91e6c55f3edaeabc11b29346707d0a099bb0926c95fd2152f7f03e3907896b3b74860fb4d8a142abd28273ab479a7a451ab61652196c1f1ac9697f2ac2ff39cd487672ab07a683501a09c9fd0df3854eaef56728c7b75520f8a44b2d90c740d)
(br 157
(pk 7 26 0xcd0ac8e29b1c95560f9116b50bb6dda3b759bbc4b4d16d10a9881d644705344de1cd7457fe39f6638ae74a2b31bc548a75dacb639358cd685cc18b3041d6fab079d7524c218a40f8216c9ad0b84ea5957591c6b51dd02b0f2cb9bd69)
(br 172
(pk 8 24 0x12d22c32545739c88c1f9a491d5e832b5df6841193a9538b0c1a1939b3ac13fa2dbbd89738952d63b9db257d82bf54896db14bce39f4ac17d0eceabfda560f61917cda12c9ad0672f3931e73a7243254aef3cfa0157d4e911ce4a93a72f3b16983df65b1ee1d605869107f9b2a853dd5d4ec5cd57cb724561dbdde721b04245d5e83c92c4ae5b257088307a75f625b6e2de2a2cc5db34ad7381c73d69f42f266627471728b613b15)
(pk 9 23 0x8f5900fbf0ac9de67f92a0a592cbf82eae6f8b2d9829a4947075699729c5a1d922b11cfe6ebce81839097e621d03fcedb12c86156091c835a76246470acbc9d4a815ad2dbce54cc17f23c56ac1da0cbcc42ef760bcf526eaa506f73303c86b145c24b4951798a66eb49e75d996a443aa955abea92be9b30385416a0bf49b4c451265c9279d495624cb906f39d6991e732d153cc0d3ed84bcbc58a3589bf4aec1f2f4eb5d52bd614a84c77384f1f399bbd24bd7d01a3ef6c267665da69d330ccabaf87585d9e4624cefb89225d999703d6d9d0e84d6c7f0720df679e99562b82c479c9b5dd9af10396d56d213ac61a3b7f32ed32be5e314ad903da57ea927498fed24a89a740fbf6140cbdee206fe278204cd008787457e6f51da14b33543473899cdfa1583ed2170eebe75d5806c8770362bddefa6b9)))))
(br 177
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 113
(pk 8 26 0x1c4bc48c258555b12ab3de765e71c7ff158c47604edae95d5363b9f50d0578238f377e3fe38c42b6160bdef7cb6956b5e7753abac366556c71db98be3fcc17505671a5318b7e83ac5612c78230240f8d825e93bf5fd84c473874765de9f59b459309b8405f5a4bf583ea17807596a591d2184886f9e3c6ba5d475e31fb365599ddeab09ab86eb2d2eac145915c0b42916ddd4951ac7457c23af1843b39b009f99b1af9c4ffc6986afab390c1f6e8fc2f26cfc719c592cffcf3592f67b8dd49dcd8061dc6f6bd452238ac0d)
(pk 8 29 0x26e836112b36b0cd5c6f32f018764b35bae5f9a39cc36091454619659a02c3166995a2443d7b14afa2917efc638baccc0ac5bc624aa9d62bdd5f4a802d697b0aa41e33719312acd2589b9fc2a5164122a3fd5f66541e312de7135705793abe4aacbcd220f6bd0ac8c4c4b4a3a0565e6b560a9d85c832db0ac81aa241b3cee59c2f33d6d5dba09d090c1f21a119878c1e1b8d661771a810bea4025703aa567fec503477c1348a860e94dd8586b3c72745812b24a1502f8d14570d6ceb9342ba886a8a1b563338875bafe857583ce606a759e15239692bdf6293ab20fa1af3e1228b67e557bbd516c1c7))))))
(br 127
(br 159
(pk 7 30 0x450656c0da04f34dd52c52b915af468951bdd4eb747c3a7e2a0abe0da1f3b988d77d9939bf8ce2de58aa055168d95fa57c9629014fa72a6d4f1fc9bde33dbec711765cd3b9a4587bdf5a132b4a77f4e9dd5d012d864e2433d1dc02fe12b2c307cb51c021ac0fee8b03fef849148e27)
(br 99
(pk 7 19 0xffcd152b62dccd86bf8555a6bea2fca477ff2fdafc8c26051543e67e58c5f53fb1a303bbf07c050d296989c737a8c5fd9ac202138483f3716d53945a7b94efeeb451febebd65a9b0109134244e57f28b43ef5cd9fefcfb435af2aaa54d865954e0f96cd4eec50efd67414d69543b7f039a9dca903e683ed7b91548a22bfe9d5df09ce2c3191cecaf523d9)
(br 177
(pk 7 21 0x512a946355f6191cb4a99be6a151e9940ce6d34d42efe33627d402fd4fe767be29138beb53a350e3d57c2716e522c084e8827473ac64af99deec3b2759164d52c30aad8bf138275f8baa7a1ab39300b12d326b2b5e7766c6b7bfa9ea0f3d44f64138a81e031356c66d9537138552a7abdcf60cbf07)
(pk 9 29 0x4a93d47a25bf95307cf7bf4fa0f14bad6d2387aaedeaee2bad83bbf592d89c05318d21a33d1ab67a6a0fb1f2cd86a91495273ada2d867369bd7cf76991dea4d1e88eb706cb0917ecd8858e9baf4fe2700b961ed7a1d22f7def2ac9c1207dfcee66d5f8d7be47570656c7bf069915fcd84e9a2fe350d419fcf4bf2ab15ef7be5ba6d9e32e5826fc327f23aa5225e24d9e5716d95050e62d79359bf59d2be434bf49c6f966fe260f865648e3bafb35ea4a9884e9bc6b2dee128a2fca7cdc055f0a88f44bf07375cc02e6d8e3d7bcfe5b07d22cf54ce8b87a1757ec3388a45e9368a2ae640e435b44da2b159e472d83e63e335f1375fc37d45fd7c45c2ebed113efd3761219a91c2a8f64626edff85fa2aaf4fa2986bb5a69a3335f5b53707dd67753b0c38aa7fb5e57dff5fe51eb99f70cde553badea195b4b6473fc344f1acb014c68c4d07605597be152685c032be2613b15fd9e079ecea4546f78b))))
(br 121
(pk 8 27 0x2a4f4de3f1db35babd2683e8379c0b6116e65978b51e1983d526fb08740e7726dd7f51618107ad702c056693c1f6ea88741f826a1e7a0b058774aa7c52bc2b669c55d07c5e9ead635bfe266f37c1e6a26adb4c5eb68c5a0f8759a331ac4c7e3b0787ec16581359d1463f2f1edf847f2d6589655c34cfc095c9af398a543d03d9764ee9d7b8098d3cf3853825a9d66805fc661d3881d7f79c32339c4532181d52470ce9ec2c30bb4d46b383e733b8ac4817cb3f96c7b8e05d4796bf4e804571623c2abe8f47e1937c8e5bcb419fd5d609dd9aa082568271d0e17c34cce19353a55f5)
(br 119
(br 122
(pk 8 36 0x19c0527a3d15ec7cfc59ac3071fe2ce4e2d30096c555f3123eb6a82095b1ca86d1887cca82c86f2b0cf35ef99ba64e8562d667213aed96b5d6146f7f2b95ad75a77e141302b68cc6717bac15e9b2a75231860e71574e72180e665fc5c7f61d38fe5a61e5b9994242ac7c5201c31ff9599a0ed339d101fce26e8d00c78b704545ae303edc13150dc52e38b03f34ca3a2da247d384d91f4fee16f19fe1cd7d94bc5a4189d33287efc1209027f57c9a1583eb714103b6d9633aba73c137bdd3701c08031a5aff9338cff276f4a7158b7ada65b9e94e072be2b3f8e215b355d512ff0c08b7758cf963209acd4126dc139f5)
(pk 9 31 0x3c2a0555d3aafabb2462e1b8ff17bb424b68d2633592d02d30664cd5fd460b7024d0a39d5dada6bc6351adf87cd72d3557546f349edd07de74eac9fd1ca2515a8f79d6611e23e1a788bdae47d4499eee56129ad302321c9d8e491d11cec738d1c1d93f3a2cb3591997eb4a46a032b72cc9a57a77c86618aaef8cda66233f12d020e0101d46433fadd82c34dc19bbe01bf39374ce4718b516c3ab53a35e3cb0cd0afb8133449cdefa8c5607fce31229fe936096671eb82c3213a791ca7e19467f82795a82c49a5072fa88b26cb7a874c5eed36080459229d94fee4c0207620ce0f6de3665225f8c4ff2bfd46009364d597a807dc4719271a0c6742a172d81c9b14aed7c07021994b0527b90539d2d8655f510f16ef4b20a916bb017b8a6d683dfbc633bd7295d01c740d64d46335995375abe72d35a5ba741e2b3d))
(br 122
(pk 8 26 0x2dc0e5b6554af564fc51a6b2f3990db70baf69d66bac7c868a85645b897795dc1659f116c8685655698481cf773542228abf9a794a9cb195fe2d6a9b1146e96b050b8749afe12e56b7504c4a73885d6c7fca2dc163f1e36efe62303eb6cc242b16f1e7c55f1365b0a57a2c644a9bacabfc1c308538bdcf444ef839665b47ce7ba9ba9daf3ceb73e2c3a791af72dd373e2c7d6d090ef884b9c5b82f3abacc8bd4f02daff50eb5aaebfbd5821d81cf4e6430ce681b40e16fba6eeb6514c8f934ef85582fe173890d7e1f)
(br 157
(pk 8 24 0x184d757cf53b538ff65197b78c3b6543a6f57def273b61cbfbd8d11b85165238dae3b199bf0d7be2963e717ba28cac6b118f9b732ab6aab371a9cc41e01f6cff5271e501ca7047ae0bdf2c17ad56a9ce23f575953b91bea719d9be1a0e9c56d45eeca639900f1a2a83a554519a4f5acde6f83ce3a986886b6192368b2d6e08fa3ff5d668532b82af9835d215cc339df16fef8b76f5a31fa0fbb6cb6430c8668ea7278bb8af15faa775b098bdf549554f53629079ccf7f56591c9a452d91a03f8b8efc520296c3fc64e662bd7be4779b2f5c2b1febca2071c46b65b8a862d579cc1de6cb3f7047f83d69c467ad471575e2d3f9314984e21369183cd7d7b2f19508740ecf65aba93c865b6d8654e476bc56199554f799c652c110b2fad9)
(pk 8 33 0x399694b8d278dd2bcc5e70eb745f168bf52430ba82f728394136e354ad037b262d52bd943af3a1a4cf55b9820e132dcb7166f8d40e2a71bd70ce379c8607618569e0ae6415a705ed4055eb5d16e37ba9e17e675e398545a4c3a95e86a2c2e2d5b90d6a2dca0ae1a828ef21b32f882dc12dc738759e86b28985d8652dd504c4cff39be8b03a9f1f35d4163e8b23fd59e61e09f15df238c8f52f665dcc32d1db04c4cff735d6e170ea2cdfbf2c96b322b))))))))))),
(br 183
(br 137
(br 124
(pk 9 35 0xa781f7caf56d7fc430d768cc536ea3d861707c1b15399c91d97aa8d3df923390bd7cab88c3b323e3a59aad7e56468ed4b10b78cd3b3152dfaae2aa82d752c3ff7d2776bf50b8319b0a33a4eb6a9e7942dfa215b81b852d882ab2ba4a0da86f92a0a4eed3ecd493aa941dc92e77eb958ba4db4f42cd44262b6a4fd60fe16590f989977bef3b5c481b150204ead96f3d04f2bbefd49cde8d7590c0ffc84941a78cbee956765040941dfb15cab918ae4286b558c57055ba0d8ab564ef3387db7394967a167e01c6d1fcacab0dacce3d715f2ca0b8da99727127adbc1d9ff9c7bed7b4654246ce4b3963d136a096554c57a9389bce657b75447c1e7271b9d2ebe679550b493952d4f1db5f2996eb13341591556ee5621478f459b551c630b38e9e357ce24afb8d0d655e954e5f22a0a66a2f98d967b357a93a1acaf7c5c05a823d7cada2777d3daae33135534b6634a3ada9c741317e9d6fded24ec6506fa4d4791fabc5)
(br 116
(br 103
(pk 8 25 0x415386b5655fa8fcab47ea12ac2a6ab4661fd052ad327cc88414a7a8cc2ea593247c4787d35cd0ff3c26df92d16fab7453a84bbc661b486c2cf0fd2948cd4bb619d5d92b1847f1cafc1f9cf96dd4b0ce7e48f9c2a6fbe8b92aba1542c215ad505ff4996eada3e6acb51ed503b74f29dde0da5a7ec23ad7cb39e66b9157d7fce2dffedb1ed57967be21a58796c26070a85d9b9c2fb786d6121b74ab6ab5b2c7e65eaa16db52e27821c2f3e5)
(pk 9 29 0x2beab3a89b26b2cf3657d19dcad9aca0f110516c9c253510a68541e75538b297544bc46ca5572bf7cf7fce7bf4b1344d135acfd56dfed552d6d2abafd43d310aa96ca15e7bfff12f19aaab10487dcd7be1efa9c91c9550b3d222edb6cb71b2b5c53ecb1f707ca6fbe85a3ea085515435ff176836d905c6a7abe0f157af2a0a81e7af385caacaa58989bebfa6bbf465e542aa7b3c526b64955f5b318aaa59d55d850be5c62129663aa8cc5db8cc47694719ead9412a9d55f6aeb8a5e68edf62ccd5cd3ab8dcacc5d6f2b68b5b744cf63b5387bc468f4b9411f26daa4d72b3cf4b6e8f2413db2acceaaeea11661b4ea0f5676d1fb89e504b696c41d7591c67fe27baeb202aac4144d8161427dd7665a712e46858834de6b96d6eafb52be7ff88dc6d5576c62d5e997539bd1eb2059ffd542c3bf38a74af39989b57ebda14e9a2cf5597df2cb116f6b18f19975f3b56c5b97cab1dabeaa593afe805e6be5aaaea9c8e21a58334a3dd590db626e5ad6a5b8ca6d8b0b5388d276e9a941a59d479d52565b19b6cb591769b7dc336a92aacc5654b61f52f))
(br 87
(pk 0 0 0x0)
(br 96
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 109
(pk 5 15 0x71d76fed5d845e20a0746a6d571fffcecc843f95e02cb095974e25aa55)
(br 112
(pk 9 33 0xfec5e7f6ed07eaa67c722bc6bfdd7c618aafeebef531ab6ec33a53989e19ed676c68ae19ebea760d5ad1a8f105e3b7f7562119b77270aa0701daa9ef92d015b443575d82a3317f18ed551f8ed8348e214d554c1735bb1d8cf2a62e30f9da2fa4fe70c8d95556656a850a2175af6ace4dec24779c66db60d31869bb7aa8b0c33839c8091cb5e7379410171d5a9ffe719c6d40e7f6b493e845f9a21057a27adaaed273ca9d0fac28512d971c679a3b732b509221edb10a9b78d320aed6d10b896ecc1e7b3aabbe2723fb679e896722f90c2af52aa4ef3a390a1f05f0a4cbad4f3153b42939c99c2bb2e94f3c3451572659efd19caa830bdd63f7ea354f0adbff8524b8e20ffe4a9b42a756ddb6cf5ddec7379ce0da59fa3b2aa9dc623c6abfaa2ab74d5ea62a5a34eb2daf9ec2bd5eecab2d03db7af989d54b833754e5b4f1794f156be7e52dc863d5e6b747e5a6ed7d1daa63b6e3352cd54edfef382e4ca979add87c21c2cf6d84141a9662d5610aa512678f5566ed1cb)
(pk 8 29 0x915ddaa2cd46d59b73b004b7021eaec41ab72b6796dff42b2a72734946ba8243e3f49be3007b4e3753d2491a920f93038842a49fd938e326f08ab5ba69dacaaf123c4e5ee75050a5763d4d1d884f3aa1e8021e0789576ecdfdd5875022a7349c5a4d9561ead3aa1b5f2be1f1c66bda3b53a3dff17c242af907f541384e7763d81bed3b6ff6eb7683109caadd6436120c4fa9b76aaac245f392383db621ad0572dea072bbad84364d2f0a0acdf22643759cc5efd6853680f19db4583595613087c9af7cae4daed7caf6be17dddebc4251f4b09207d855b7b467419db4e46a691b3bcfb2ddd6152b906240ec220a53acafe17fc4b5d882d5493f))))))))
(br 112
(br 103
(br 87
(pk 8 24 0xe333b14c452112daae1425b6789bfc1f20a5ceff8b6d7e9e4faecc051f92bd4d4ae2fc21fc0ca7f5867793082f15d540c854d8a78a8a41b5732e63a9e2dc3e65c15e553c96cca0d6ff7fc3d5f4685d27d15fb329088ccc5e367a06a6edb4e388c41297af6815b68bf7657d84976a9458a5f3e07cc5a73ae9e2deda3f15f0f8b9c5cf4ea791deaa59cf5adaaa1f9794ffd3dc185507941acd2bf5d2e73d98c1a35fdbb4fb7eb54f2114f81)
(br 167
(pk 7 24 0x2d12302dbc797753daa17e282aaba75faac6dbac52b92ec3255f86d00c02b9dea5aed3ec5e9f5b8b4425765a9f2cc32d51baf815ddc23540a6aab536ae83dee7b4ef5fa64773d92bd47417ad3f39)
(pk 9 26 0x2342b9368da348f8e191044a66420157a57e3154fc9d7f8fe0caecd52138e6d2347eed4caa120d5ce4989fc71bc9b1466f77b1bc8d79c955d39d3b55dbbb0fcdbf90aaaf0b9edba0fb8cae0855d7b3697bbb09904ab8410b9353b78efc7b932aa02e0dc6b6d3a4442ff86d768673edb05776c789ec6f07e0c15e338c579f769976dbffa562db4e917fdb61b4f6ed10a0dbb2ff1c62a33755e8fe6d0821b4978d39ab0cb8f3d5ef7511fa067b246aea7deaa58655c9f613397b8a4fa5c411ddebda3b69d571d07c4619c7687d5417215763b3b69aa420163d763f39ab06c9fab76a64722715e017cff63907c112abb506bf1b357f603150b9333b5f6227e3a7c7e6a436db3c9976a2bdd67d86f8cb696baf760ab4ecf6bfddb1a0175af833e3b8d9afd10575b14ea4ac27d9ff059f2212af15105dafedea192975d9ea1526d5ce4cab57c6d2198a94e448d562099ad07eeb0fbd95db56ec37f9084e0d8af233bb8e536ea97984a5d7c1958fceddd95f2f1d9d39054d9f632f066edec4ce2b1)))
(br 145
(pk 9 36 0x2672ab57a8557dff3d7673e8d7119d4f6f732e4ba9e43354189abb07cfe168cf8e26cf3da8b8d1a4ca9e7e27f8c1f07a9d89c7e75f9067679c832aa150fa4cc43ac7939458e0779d9ec31ea9dc7bb234cfffde2171068e5360bacf3c369541f9e88358f86d5052a84dfab31fb09838be7ba22148ffb3e2cf88cffa19c68d625193bb3006ea131d41fa1bf33cbfca25991d9fe737662133b3a87c5a469e85c86750a9ed7ef88520f81c8e431360d0b9ec2b8e668742e2591c5d0daecd3e19f1ceafe2dd8e296dbb33a8bcdd87c3d2dc752625b548e2f7a9ef8cffeeae27cddab8973f6dffc279536f1c1f9d55d3e6720d54733125cf4f59b476948307c155071c695c1874feaa3343e762d639e82a4b28223aae182f85d554e43638a4fe7ba243e85fb76bfcdbcf862973ccd6781f3b750be25753d89f1d93154ed57e8bde7128a6cb9)
(br 124
(br 91
(pk 8 24 0x38ca0d94af7ea9b7cea8162656e03a23652bdf29396e3fabadce0ab94299c19e820fb350d46e39c6cb253507f7ec72b20fa1ac7c8c71e3b78cb156dc1ecd1aba88efe059bdf27c909cd5d5b2c9198a4edfb3940cb70efbfe431cb2da95ff964619282de55e6929aa1fc5196ea10e69d8362f71f7f8ec95540b66abadd5b59e0df68470fcda8dc776695e83156f40590bac9923c4c5ff658ed64fc1b02b56aecb592dced551d81)
(pk 9 29 0x1d8d5416a83f3bcab236ff283d62949c07cede56d55719d60ad0536ba8aa3f7599c65d5f505d64205d41856a88829550097597d995ff7386c540b352be1f72b5362106e14938d615d4591bcf0377d4711d56058ef8cc1b191adf9cce36ebf83f428aa4ee331759a884ce6562bceb1cdae581f818fe6a8180bad7f9aae6ab7ecbbc4233867154af41af8ec3bf383796639f90af242fe988abcac1df3505a06b30840b6affc26b262a6c76cb40cb620842d056573957ea9413f012be059da06b3216bb0ec87b43b4a3a8ea2a47d5d2c8ce6247aec47c6cb63aafc94a099d0306c7e3387c260b311e9c879277b1547a19c1fb22dc17b703eeb397e988882231e37e9973949ffe27d2539239edd98f56b71d908989410d9e5fa852396dc6ab1ce2f9a9cd5c59b79577f9b0628356195f9c928829edf293bac7abd71b9587f55aa92b7edc633bb3a7816212cbc859bb37fc1f0baf72a832aa4ffa623bc5))
(br 152
(pk 9 33 0x1e4e216f4f3bfca7d44cb6a109bc76b2c7516780e6aae2bee87686727fd296ccf43ef18f24a5b71b6d0fa95e62bbe1f18a4f7a36e599ab2e364af3feb707d0a790dcfc68ab0383e59b3cfffcc68cce4ab86b2ccd6b8607d3e178da67282a2211d9bd964a026a1ba6ca57ec148fa1a7161a45ba8ef2197e36db3f11fb3e74acb33e55e3af53be60ab33762781b45fab513538bb836dda82296381d643e0fdd5a1acd07d13d3bea2436e9c4cc1bcf391669f44f510390d8e0e8cc3efe66a348d6a7a036d4369ceadba0761e584cb88e7bb09a3e9f7ca50f2f57e3d5965b8c1b6acf973512501f5f890d7c87cfe2ccaba6ce545bb0da54c7add72b219ccb6d46ae22fc090da707f0c5435ab1573ec219f8d41510d8441fc70f7fe30a64f24ac45046f2c9f0153e185fe7183c1f616e92b2f1cc49594452bc455cda3383b1b79718afd5f5cfa26d65a47952ae34dda503dfc8353dbb42a9b5053c4bc541c1affa5792978addf65591f0dadb39b7454bf0a874d70c3776e7429fd27ff96ec14f2abccad5c44fdfe2f1daa85e3fa1b56cb7203)
(br 110
(br 99
(pk 6 16 0x127b249e7ccb8657a02e14e3bf27d54db2ad763c94155250d9d9416242b2caaae2cfc8ec0b5599555d04665962bf2bd7caf98a55153c8176d17b0a57e7dc6215fbdd738afbb)
(pk 9 27 0x29eed1b7902d4ffd2ca643db5837ee75e90a02af78c1bf7016c8dee6f5ec9c6ff32355659bfeca9e141ba09bffdd5dcacb2ed1e46ccb49d6682760ee8253bc816e33f96454b38e72f772b8d0eca75507282592a817fa1501495f4f257b9d77876284a0b2337ff68457aa70f4b21f7b9d36a4eaa42973b7a9b72b46db4a082a76d04abfbff00ba0b959644c5d1b6db10cad915282aa0af6daf5da33054edc62caac7d39597ce567a635f29cedaf876f28519dff213ddda041157dd9b2a2f855369cb3ccfb2f7316699fff428ef7657dee7702c677a96dc60ff64ee19a0fe850802d97910af54e638a0d8840467590bb7f87a05682b2338dfe836326835cac3d3d9b60f8446c0e8e0ca51e5fc3168367fe7e9fa91e59960c838cdbb357caac9442e632c367ffd2822e4fa320f15b18b414af5ebdd6b39b2cdfc62838e05a75fe6bfc1e29b41f2f78ca0e46b250715ff2af680b26d33a4e7ead998e284fe76764a0ab867a7af90a504ceddb10b7fe89eab6192b99f26d76a1476fd0164c2a1daa9fd9672c5bf))
(br 87
(pk 9 27 0xd45ce5aa7c19ec94a7c9d8e2de345d2acd46d169fa4f5f30d570ac14f6431cef90b90d35dd174aba6ccae2a067f01d28a8b4522aca936682beef6e9cd829ec8623e039b9c6d0367bce175fc736a71182e52cbbb4a78a52852661f03e07c15f417b9cd527056348d7d82af261d9587f36b3c5df70b9ebeeb3ca06a6c084d9ecd41a82055e46e8bd04d54d9fde7615b87903be14afb2a0532af6ed00c9ca795dad07de7c30f4cdee7253b0ec2a506da0affccad7d1a766ffb2acb9ee3255e1941f38ba2de0c2eef41add0aed26cf20c74cae4619eb16eab1053ca0de7034e62a1528457833da358f8efd46e94dad261759726d6dc1e266a9f45eca904a7ed29ccd0311a52570ef8bc7ea6c6620ac27619e0c1b5396a06c36e8e767bce337c9fd86be57d4ea6d56333940c7395cf28379c0a4eb3)
(pk 9 26 0x24e793b5277a9daee53daff3b3fadaeb2ac0fcdbbfdee76a51db369facac1f8a9bd1a93b7f9271dcab88c1dc9f2315f0ff2a93d583bcdadd61a824ced6565e576661503a9f955df010e898a57778778fa20f6b3c15c8c429480f95db03f033b55de2903173b45edb7b00c9c4a6613a7c728237db45e023b3e4fef539b34fc1b4331c647ce38dfda173531c64fb290ed2cf8054f5f8b760a0f46a7d0c93106c2a7c9dcadee7468375f0150342abacac7949dd79516d26fe2b86a2a4f0ced3f31477c4649f231f2364b3e334c907ff2be2cf057a9ed6d06407ab2835f0d941f741cf9066af503f686f9f4a282574f6def72de7d57a45061501d5d5d8ecedaf9959de6e99ca137fbb476197b9315cfd4fd7c9fc72e70142e8d6bfda52197077ebf3693fda993b47615057c68edafdfbfe7a283953cadaeb3b9a80a9ec553a0cfedfe4c8a44d1aafb9)))))))
(br 102
(br 119
(pk 9 32 0x3b7b5ae5737b0893964641cda7ed36a08ae55c19360e44c1b88d91b1ef4fd939574f04c695609aed89ec837ea68cb157687f7562a1953d416176c190822d77730a9cc57d4684fb8e5c70309b4e5b9dd4f49dda7a093308696283aeeb16ffa971bd8ec27592282227eaba9c3dd77c9d4769eb8c4efcc8c671e505eed70f5ad1082b2d44664af73a8f4f7a7e128327285157ab4dac8d2725ce54f50451150895c3a194ef85e0c9a7dbb4ab6a75f2b1cd2dee5fe517b965b32ffb7ba0c9a75e33dcf7f93539587baddaa5b10b71d96a5bdd2739c21d49b619241998225041c9726591af5b7517b9bccaea92711b95a6a9cfd5bbb54b3daf81126d5d4925d5f3da964d539e4fb46823036bd93ce4b8bb6ba8a9d4b03b346625b744bf189bf8ed5054da9ea20afea482d414f67761b2c03c9d1a0ad9388d6ccbed3f9aba897171c4785411da7b1a7949d4eb2cb41a6941ca5953b0b2854b54f494a14ceb4b05b3aadfb54b49dd683d73b)
(br 124
(pk 6 21 0x9b2526c9914cf2c31d8cc7bcb3f899e309bab09bf93e557fa2567b3586f93fb2363b6d96575b9f57653cf5cacb24a20af7384b9593fc6333955a3df2263d7beaec857e4fd2d6d)
(br 118
(pk 8 22 0x1b575547dff6eeac4d928a64cabfec6ee6dbf32df46b4b1ba49c3d949ba8f6a21b2d2546a68aa92fec773e3ad2b5cc1774b70ab5636fede7c71af18aebf0daade71d876dda6b8f230cb8ff216aaa53d9e525c6bf6b904298438eb629626c0b10a7d5d7e4faa899d4226f155352732ef7492dcf42643a5aeff2b8d567be24b701f56ea27cee4e585d0aaad7e4d2d82736f19c7ff0ef069c74b7f1545554c55836589ade49c6dd620b9)
(pk 9 23 0xf20d89bf775a0cf74ca9d7e2be101ce4267546ca7babad07657a53adc75af94e7b7fc1b259b46e77f6beafc4107a35544d596aaacf25ba9ebd40d94e57eaf890ffaa6e4b7fa1acfa9d7a4a2090cb70cafd06afb0e58f91569e755f47b62d526fb83c577f78ee37e882af9e8dd93e932afe9d486eb7196d91a6432395b1c42ae3663a5392be412be3b5bcda3f454326a2debe4b961566de2315ffe921064e3c2112eef1c3575ab719c6ab575aa7b49cb3df66a0d456c47c6c8ffec07006fff1bff68e30a84c3eac92957e299bb1937692ab8f23cabff2f17cabebe9231046cabb738ab26b5b8da86b6e75b17a2addff66ecd5c9f34b122acb66eb25ed1b7bb40f1c2a16600f77da264aff854abef975ff0676d2c41fbe3be55d361755724a5d7cabd09eb78c224c5fab27be5d7))))
(br 92
(br 119
(pk 9 30 0x575a97e1efe5ffbac22075a05864f46226c254b63e65aeb6d64fef3e394499c66a365fb8dd41b3917215c61779d368644c6607136126deedefc930c113d3cbd5ba3b591349a71887c1d648bfd8e03646bd2bac86cc45749c9926af476d7caeb2bb7dd043b7be830926877f2b275c5077958e576b86506f55e96e7a822d535645a6bc67271893ae5928c4f77665c5a94b9d64ddfbe72217e8eb24b31d895244fe46a4b4b28266711de9f20e1712891f2ea1f2af7f31c644be73285c6c6a07596e9d72c3c711935ab76a2f53d70d5d2387cb1dd35ca35071e7927fa59ee6b8a29f95299541eb1aa48928236257186c3ef62d98796dd8b4f4a20e357b491d9960ca5d0411496dc9b07bba2e6287c08e57a96e2dc9b1dbf46c4aa58458a07510d9cd910ddd24839bb656a4a0f9fc7236ea2a3153c4dbac0b2dceaf7c4212a707dfab23b8d)
(br 87
(pk 6 23 0x1ffbedd2a17b3abd4fef38fe1f1ed28ea7b4d1ce182432ab8a1edeaf7f2c2ef93539b76c33fbcf5d0fe1a16a178a3f42bf5ef9e9ef15efec3626d3ea968d49)
(pk 9 35 0x41c2dee7e1c934fcb9d6a82a74fb2312e59a9d47213465e731078b3153f89a4d7e550cd2994b7df3f3516a50f41bac427b313ecb9c4b4e7f574d5ff5fad7f2108e7dfaf8243e39a58249b13c0aa8929ae5aa12a1aeca2c442077d3499fc07d2bda97c67c842aef8e4e7199433d43f21d3d9aba95d84a9bef9d8629a1719864f39fc3714850fca29a246ca081901e9e2166750728ef140b57c4da9dba08ba86c424d9f1352dae7a18be432f3fb87a9abf7f65b3f929f61507eeca0934aa096592afc9a3db132f8d41c532cc67caee4e0f8434b315d50a1d48467fa428ff5cf73aeec5e9f9546cfd3b2f05d0b0ac69bb7b87f5f3f9295f55469d55d24a702c7aaedbb52dd63f29dd4af87cfd3fb8cf64a3d4c9e54109b627bac92be0fc6cc55a7a1d07cea0f336839d9edbb718551b4a3db90eb0d922a9c9d70c753c9ec321dfcb1241cafaa99cafd2c4aff3e658b6c4f54325d61b227eec48b47aaedbb2dce4d57ea589a4efd0949fec26904aa0fa354b1357620a491293ffca74907c0f5addfbe4f94baf90d57c95d61b75850ff9e80ef5a4afd0965a4e114289a3f09576f56ed4b2549cd4167f3aa9d41576f)))
(br 97
(br 116
(pk 7 26 0x671faadc64f8148f8824fbf9075d95dfe83e75fbe3f33867a79975764d52dbf63fe5239b791afc42cfcbd56e304da526814eb0f94f19f5417d9fd0cad5f1ef969fbadc6afeb9d6dd07c7a57ecb55c6eab6a9ccb594fbdd4b65669778e54ba795d472bea7bdf3d3ffcac39124ba975db745b6bfaa1ee9f3d353fbfe1203e329672f6079672d94bc6a5397ba95652cfe99bf1fc3efb)
(pk 9 29 0x571e816724a01e33ec3a09d4a6df6bf1874155f647dd7def966da5063485d7d527d25818960ccf647943f13eae9594d61616d4d6576c181b39a9ebf3f9f83673817074a4bab9f62ea7d1a4684b0bc6c37b9415724617236be1f6a6e1595dadda34ba7238cf4e494a08d8be7c3d2519b2d4d9cabe9fdbd50975b4edca078d049deafaaea2bb2cfe4ab3ae53617591222395a5c1f4fbdc25bb3ed4f3abc97e1112f413779425ebfa08f58c303df8a82f75748f9c5bbd53cbadaf4e35d1a7f2441d054b0fbf7dd5412d6ebcea719c8eae85ce5970609db1983675e31e8fba5d7c0cade4f7ff46bbaf5906abec9d6d7923aa8b6c738ba12939285d4dbf4f2eb070275cbfddbd826e1634f71d43ce33ac6a82bd4a0caf282d74a246bac9283d67be647255da82f632f8cf693062b8ceafbd52bdefbecbf7183e8379c6aea4953a52fdf67b7bfbbca2da7975bf4360b20e823ec36cd4a3ed258fb1dc69f4f24d94bae8d634ab0f823952e27))
(br 87
(br 119
(pk 7 23 0x2a6eab76ec3c3bdd288383ae59cb0507de72d0c87c185dc7c7ba7bae6b2421ab32eba09757a5c49abf923956e42e7f4798ab54e0f8a996a0b75e73cf241f7185d91bd906282ea4dfb8ebc50ba821939f50767ad7a5839c3beb5b7df3ad6ef5098a8e3bb315683e41c9646a742bdd287a927bfae5ba682a65aacaefd2392b1c220f9e52e36283eef7c423b8d)
(br 93
(pk 6 21 0x7be4fbaabeb6882114b8993d7fc052a897818eae4ae8527f54eebe3395cb6725a2a3d2beb70eff49f47e323752ed49ff7c94417f6f51b7bb76a7)
(br 116
(pk 9 31 0x20d05d7ef83e7e2716b879ed6d09b2dcb1068f58612e68dd03878656795b5961507d2e0b7df0aaade716e583e1e6e75393e0796e583ea77d8410beebed39551ed340aa53d8be550145a7a0fa16af9f6b6ea85d83e15ffb8c557ba7dd609e6bd8f62d3d7cea99af266ae70a9356d6584a9d5f47c0977426d59a4a15a3d4eef03e0ccb7d8a55f07c2befad8993768203e8205b35f223eaf54e40cad2fbe177ff1ef8cd51b41f7527ce320bdce5fc1565fa9fac16ba0c954a2ab2a8fdb7c7c970789736e4d037a8a607374be5a14b52074d87a324fa9b47bdc4117c32fb1f70b2da9b967f14142dc7961052ecd19a884982ad0b83e553fa195d695abec7c170a87b900f19ad517b9eb751e1eb50b91cfef383e3680e1555bac4f196d5ba1d10c3b1e17668aa8e3d4f4f5cd9ad0be36936abfcdd077c8b41396413d49611fcb7b0f4dce1ea89340e17350e8a44b66f188f9ab8dd42099956e45ce4f9e8c83ef39b77f2ba7ab8cf73c0ba3e6a2607510c90779044b2a9fc3d72f3e9586b56431d44d661225a7ce4fe0f9ed9e190bbce1f5082a47cb4d5ea4316b9678824f8c86dd69e83991979fc1f096f6476ebcf0d)
(pk 9 31 0x1da7be7b830b8760fc2968bced0710695c17af93459d75eadd90b9f7b9f8dd5055f07d2e5af5148b7f710a4ea7aa85703e672d7b9fada5ce818bdef8855f12506964fc903f0a0b03b2c50555bb5f1b53d2e4af56edee259c8dba5cf485795117bdf4f8ec4baea583d559217d69a8abf4fb539d4f90c9f20285c533eed6b836243dfd02a7acf7cbceab730f4ccb6b90e7f5dae30d8672c157eaba48ce61919b761766ad81f7f282f7d56350cb767c522ba3bce4fb9054f4fe0d94dcff1873effb9c116591ce6e33fb3c3293839c607b237bf954fb5cece332e7e1633c2a0f9fff9efdb49f157bfd412a956b683c6c76d7150b809b6e57df1ed7c4755be40e86b341f16daa3ebaa5a5c0f0d9ed4f49dee12f7caaaed0a19cbd6d6ed1e8596bd52476940f5c6cb8523bdf496b9d9cf8668f127dcd0b31dc9fd2e0bb3eb68e719cb5280ba584bd5bb3fd5))))
(br 152
(br 67
(br 224
(pk 8 21 0x15f76bdf35634c53da17aeeb7b857ab0d9ed9e2977199aa76a35bdd724bfc77c9eddd56c36db75c67957dee4ddd9d624b7f181d8aaf8bc03c788fef95f86f2924dde39b73fada0763f56273ac52e37be6f315e5aeca92495592f7e8f24a58312454b9d3e9559aed3ec5e6ac6a162555bb897c56bb2b0cecf709c951e7755e584af96f19b8db62be2b96f712ef2ddbad944912fce3aadd6ee4c894ecc765c57fd8f19f1f21392c938ebed7657bb140fa2a6eecb504e365ee9af0b3d)
(pk 9 24 0x2adbac347b5c97678ebab0f5c6deffb77e4ed0723dc846c2c942c976ba512e52da435efb2adf5f3e4d5ecb6aadc652cd52e8317855d6cb7e337f46a7390d1edd05499dc0ec707c944e12bbb1c1f3c81dc7ee1ac93b92ebbe433903b8c943aab1ee3f2c558f67cd5fd32d2e35eb3540b5567956e5ba8591aeb4a314f6fc4ceb86f9f1bebea7a0dae85ab87b94dfe4da42d73792a165fc92f3143e6a8cbd5ab3966b750685b28d8e4ae3e24c95da55e3b29ff75c942dba5589e58a625432adeccfa220eacfb6550486dd42d77f34136deadaa3613710e2943eee1eb29e8bfbaaf896213d8f7bb47857ec26d0efab12930384a7e22b8e19d5f2e8d60c2ed06e457da90683e3f4834673c92e36270f66be4a9a3e9c71cb327c0ee63b4348d29afcabd3f5631c3e075fa18e741513d80fe3945de167b81da81f151a89c399668d2644b1989a1a7b35f9728f7f28259a168503ddceb9f39854e4caf23bfe87a727b479a96d3cbad94676bbb72e48f64c0fbf13476fe4da5e4fc69d662cf97f252e37898d815435bc362faf9f3ee41))
(br 157
(pk 7 22 0x1416a20a5fb14c9a85b2affa2794ed77bef76aa4ad64ba503d544bda57f4aca09a882af92e078d245b6fd2aaf1cf0276af6253b84e6ff93143f6d5aaa09cd1a713da2781d975663e1fbabc3006cb6e8b7e3104aa00d29f21e6e9ac9e35af8d616c34342b578d586e4ed6aa9da566f3daf5064bb148f9dc6ed055c578d2a8ee41bf)
(pk 9 31 0xf90ee0323eca89e54d8f8fe2ac3388a6dd07f8ce68f1f64dabc4556b25d285ea08e61f7b0eecbf28f14c0e364912e773ffc9f6aa42c36410a7c7d8af71488293d862a9f769ab3e9fc273eeac507b4278d2af7752c3e8f03bdcb3093539929fc6a9356264a6c714aa10fb7be2485aad5f6a99c3c771338a6f151fbaad76553abe8307cfa2aaaf2f31595efabef7079de823bab8abd3c5c7c466230a8a5411397e47dbb1a8531e59b1eacab1b4b602c9a94fe3fc78c930b24b1cb37b837f2a5929fd0b559b4dd328a9dbc62f0ea7dc8c1382556347f23d8b564d14c824c55ff27db3d22259c41393f0d61a44e2261e36f76c36a0bb7e3a7c904531dccc8683d4b7ba7c66cf14decab93cab7f096278e2bbfab1e351b42dc86b4edfe925b638be1041cc37314c862142dba8f3b8991be484ed71ae510875ae76aee3ba18eec77b9046b8af62cc74929429b9cb)))
(br 124
(pk 6 18 0x2bacaa964a797ea9b04f971cfd112a92484afc9c929a05896160a85d0b08a6d52c954d8851a55d527d42e0cedc5)
(br 119
(pk 7 18 0xd72065075c2ac357c077ad0a8a42e85504ee2394eb059e46bad57d86173ca9ce6966ba83ee32ae7926bbfeed8d09fbe08a48160e4ad1aa732fe96ef73c997acd79277505378162614d2c2af7f6e3ac9b65c5)
(pk 9 29 0x2ae2e2b75bb108ce791410aa9e0f3f5a85cfa34d5d603a96ab27fb5bb1342d07241fbb5542bccf0b50b13fd5778a993b4aa15216b3ca52c37937dacb5f27dfaab4d1c6c549ed0a9e59754c51fa9e656482bd3e85b6faf936eae844f9fbad9527fe136fd65c1567d52c559fed0aa0d2746b2cd54d3cabeeb8529e647949a05a34cb955050a92d5028ab5526a9e0af250d93226ca4fd2dab4e5075cca6f35f55fa6ec03cfb7d7d4e5affe769bc7f957585b3f8a3572a1b1fabeffbad961473151132a7e9553edfe46aaf418442a7e4fe543f79215f6dea791a9f859aa15ea718faa73355380afec1eafe5217fe4fe584df59dbaef5570ab95ff1ce7df226f549dfda4a37dcf50a569ecd71691f9b7e429969f65b6ba4f4f1545a4700c4dbfb9fdb85ce9a15d511fb5994dbfff1849dbfc9a8a6940daab2e7fcae136a6a146cb556bb0472d555e96e8519dd6b9d3eb5c8214cb5c62bffc996b7189df90b098d616ae6f7be4199cb7253c97e0afd5494fe584dca271a2d6ba82727b3e2836dc1edb6395696378fd9f4f2ae6ab2c68df4b3f444b719c7da0c975d25d67c99775abb0157a92f7c9b4f89b7e269058b9577))))))))))
(br 171
(br 158
(br 137
(pk 7 28 0x11bf2869cc944c0e058bb19db63a8ddbcaeffb34ffc2cd47ef75189b10475ecc858b8eb6435a34d1aadfa59443c693e75468cede0ab2b0b10485ffc93f6657c1643c18d50e76355710e059f8b95f02d890b6dd0eecceb649f1d8168588506cafea8d946df6a1ceac697)
(br 152
(pk 9 28 0x1276f1ec0cf76633698cb714d9d86abc974ef9304d66360df3c93dfcc33fb1180f5f157b3dec667f311df92316612c6875184e777b8b3db28dec6d25863b856fcbf7f11f43588c4356775aaf1b6d9ce05413ad8d9ed25876454cb348c4fe3af4771b518a5257e152f3dd8e7f89efb6648c984b37643577e38a4ebcd246c254cf6506a0cb6c961b790daf847d7a39f1c037b8be7b0ff4d92cb59ef3c5bf6b6cd7e29458f26325c59c5aff6c5e30e2ac39399a6dd9c1fe45f4544d0a92076a98d9edd6ec973f923a082a6f3ba9b3119c6fc71fe8259c06506be21ac46864948c371ddec4c6f71188efca3858034bb998e3fb79f61d59ce261b589bdc87f93134ad0bed6d923195852403dbdf8fb2dade271bdee00d8cc31509c88c5fb199c218592f3e9ff3fad676b7b2979653696b3ee162f3b4276f25e8cdda9e715f8858a7b98d869d0b25daa92ca5362a246f09c4559ddd46f93125daa339bfefd95863528f20aa5d8f9f377c94c4fb3d8672f18d390e9f1d8bd654e8f91491a4f7bb35463ce532e18971489c5b5be1633f2e106f1bb1c8ab221af84eb721a336daefa9e4badabf5045beeabe7b31d13f0d9714a719714ccae6f74192a9c2616d53f1428535bbbe9)
(br 162
(pk 9 32 0xb38745f08f6f9e4563313ec22b1ed89629899da87c7388df56ecc4529ef2ee11d51dc85d657c4e459b71166a4ea08ce85b6c4153ecf57c5989f28fd463bb2b4d9e3f6dccd13b54414f9bdda9a15c4ecaf767b1cc784ed43b2934a44f8896e45178f30e13fd27e6d27c84cf3b1e7b32d64d8fd06afbad840b09cafd1a17640894dd96a816aba718df6318dc4c65d894e423f3786302c5ebe08e52bf8477278b184ebe3f2d3de7d656cabf8b044c48222b08a59abf17bdc22b3a9b4f882d5639dcdfd99961610abe3f31319be0c494142a9e432c9bc2a5baf9f3672be762138811f931854de415852e73d7fd073c1bed99e7631bf2c93d51aab338fe84f34afb55646743911a393e88f8a8ed9ecd056146203505b6bf2e70dcfc05856ac05f3da89ee83f4fd0529b71fd1b28c44e97)
(pk 9 24 0x10ab2eb137686e13a9d4f0bc247354f11ed64826f00c76bf0270a2988dca0e6941d5136ebc51356649247e973550afb3b843e9caf57d415648eb58f23396aff3d41141b2221d283ff3148e4c7b13db0542295e7f0cef694b2ff9415723a1c5c7919e2c69e28796fdd8821719cddcf94fc2fd037796ed4e9918776c4c3646f5fb76c29f4a2dc676ff265d601d7c3380b834f9f89282c29f37a1d9e253b42abe0596e67ffd9b1a19dff6d8486e48c866f5f82a8d57cde33eff2be8e46aca6462941557c4e1c0aabea0e39892a0cfc792830688c57e1cc5fa033f4ed2ec614175e2e11fa9c2a612f6a8ce928d25c2209bf3be50c58a8517a9c2fca2dcaf270af944e42a9d7a938ec26f09be490b2f53514c263a5da7731a504dc22f4a38e55faf427379674bf4f2ed57f1f18a18173ed8c63a7bac8f118ffefd40cdd9f99a4210c930e557cee24429bd9ec67142c4297a3))))
(br 178
(br 162
(br 124
(pk 7 27 0xf76d3ca9b66bb5cb9f68d02c42b2fd33d6479879f1328e31c54482edb9d8b613161484ed92ea9aab26f0a882ff84a350e33ae70555f105672c85484c63a99c94e5c5c224385d064a26dbe69aa24db92c33a39abb66afeeebac7c5a417dd38a9b3f484865adb7cd7fc410957d16830272e02b2b3a0c417598dab2a8caf99719d942a3281c7015648e27)
(br 176
(pk 4 7 0x1aadd375c44d8447e7709caf)
(br 174
(pk 7 21 0x378bef8882715ac5b31c4ad6eb47e1a5b14b0a32b36f8e09ed19d1dec621823a76d94d5107dce5e8cd5089f1b200d22eb7e9533890c91ac8163b13824ca08ead9d46718b1bc9f63fec1531933b8b312c5b5146b31666a2708409464c836f4f94f6337edddcbd1)
(pk 9 28 0x1fa3f5b422cd512bf851612de26eb650fd8914e247c3b023eec85d4609b74119ca7c67638969669aadc121c89b58fc9ad513595f4410bfb8077833ffe202bbe20a78989c9ee4c54daa8d38dd713526cd9aa6dfaaf809a0d5b7558ca2095bbb8043b312b7c7434f63b357e87b9433c5bac5275b88e39a4699ae24a6a8b65260acf113ebdd67149aa8d6e46e5db1aa2da541565faecc8f8081777c7177138022cec7b666a7ee68168bd57584ec23f6508a8a8c23e2737a6927bbb6cd533caf0db66a3ea77ba8bf56ea375a7cde08eab29ddd44af3ab78267d4f7e98914b77bbad9508feda4f4af12b429bbaadb312cd4dbcd631ab6dd989626d26f2652bc9b847e31c18ec1ff682c13943fb21732a34f77513a8c59d7d45017ba4e25882637710f94a34680a2700a9d673549c4102ddc1d3bb7ac94e01756318cfe88046f1be7d4f5fb6c63d3357b81691d575b089b1f8c624a731112c8b8c746ca31bbe79463559698995fb544ed1ceaed8fcb22e31b559ebd310161651fa0c491a278b79))))
(br 113
(br 137
(pk 7 23 0x52db7db167fdf694b2f3943546123cd059ec48f3f6cfedb6ffaccffe191ce463a2c2758513f0b0ef0a4a58f76e6d66ccbdc72baeef0a84345ec36afa6c47e4ed2720ad9f1c94d492bed124f6699ca870528ffc4fea9c9ab4ff621ab3badacd275ba9ad2c8e52c853ddb872bb04f1ce4525b257ede1ccdc3137fb468fc8ecf7fc0a30517edb1cedd241)
(br 157
(pk 8 27 0xd575abe8ef53afc33e2a8895d7b4ffb3c01edc939a33b053bbfb076a1088bbc06883ddb5456611db871b7878778423fabd3ed34b16ea8fda0c0e2676d113687782bc9749d369d4162376c973ac599e9b54bcd984368b3e1cf27739a517fd90a67c25b515ed502ce2776692e8e21d6610d59c3929ddd4dbd19aa0e3f7fc8f112b631b751338bb576156133ea17f6ff81403a1157dddeaf99a03d165c75c2472db864b80a270d4b3c3db44d865b749a62704e9f49c16694b8d528d587758fd8c43c35d4dbcd24eee5382a273b81c7)
(pk 9 27 0x136b92bf0efedff2fc4e31dc91f23a8b3e4b74b54b1509e6bb2cced2ecf628930a84f1e1ad3491fddc6baaa58e448fe228b22ce5b665b10528a20b3f84517ff67810fee550b4814639cb7fa9bd53bf11969c9ed86a2256830159ab5448ec36aabe8353932673affb0040b2dc7cd985f8b31c74942832b932fb9e2434dda2ee3eac3476ea882a24341d425fbb6d6610824ffe2384d2efe0bfaac545a509235167b6f919faaf80898550643256193b183a24693da5aadd12d66a84aedb97d24f509368befe4d668ff3e57c71c478eaefb40ad7663b0e1aa5930030afde3a9623f0eaee508dde39c855865d8274a69598e26fe8d09e2c9fc4fe8309ffe34f1c7993ada0522c279a245b64977e4eee5f42486edd473dd425792ea6d4e8d5187c7086e39ff555f3bba86de1f1c11afaaee48ea9190fff2af3aa7d53899235152cb5a44ddac45bfb91aaf7b6108eac746b182c876dd25295f3189ae4970984b682cb54ed227157c93bbb4c7d63f85)))
(br 106
(pk 8 26 0x5c970bc59c527d1c5f50b0f2e5431a57315d43f111d4c58afe25cf45ae5daa757bb15d70e65729abda39a316b7524c5a4dde5ceecc2ea339138c57e2eb5df134af2191f49329d44e8d6a9c4629751acb74b44895faa1c890aa8b0c97339d58c32eecc4146d42f7031a4ba0deea722b5c26f154b6951652691aeac22f18c4459e5fb31d68c8d397ecc22455056d806c472e4100d46639b463026dc9743a967a51f684f0d0fb12210fe487e22eb09d97fb)
(br 169
(pk 8 25 0x477c77e392b902d9a47c9182557d14591c4e28dab77b6208b4fc636b0e4c5292f8adb80efe09d27698ae6963125d8baa2d3fbb812bc4b7c71048709724b8ec15939aac4d5768551aff8be146defdeecc36da1f2329f0b199ad28b6ec050a70d467266bfa88944e1b6fe8add3190605dc2a244545f046dd31125eb7586db016692e23f0d39886fe7b1cca71c0465f63e7ba8208a4dbd328c6edcf6ffa1a5734ff62fb09fd8ca277c4c6c728b989b43bc8ddb35c825b8c60ed09eda8ef6b3d)
(br 118
(pk 6 23 0x10e338913769fcae8766896295ad4693c2aea23bfc52bc12a263adc76fd357131e49944d928a5aa05a4eb6b6cf4fed694e2ecf01)
(pk 9 27 0x14efd355b8410949d6775e282444a5eb867bbe51e530f54b2e5e48ed4a5add48ec70fc7db6e32e3b0d9aeb8a3ad18904482091e755fa208ed8c75335944ae70ea2098eca82a8c4b542722a7698e1c756a96bb28752d8fcb9d63ab1f555cbc35722d65e870e882431fbad4f539edbac68d7f0446ac6dd1711b94244e027b9d4e4d40b2d7e8936493ff653a8fe8d7a518b94f6e96a491dfc72256e47c5bbc98efc442f77ea962cf2aef9c4a27a47759cbb528b3db61071c59b129ffa47355dfa84256716969bf577c248f82ccab7143d02356298ab4b723aa142bf5cbb752406bb27893c569d516476d9aed52bc05299410d38eba45e9b47aaef147e3152b3dcb8b8a789bd31def65d67fdb66a7345a063d3aee82568416e89bf8757ffde1c7b4749338153967d189bcbff609a75d3289affc4acb5b70d1e40748f47b039d6a12a143634ae391242a51467a876ec2ec7cf6c7237dc5a33b6d2bd16948d229fcae0402ea30fffa728e7fb0f51c4e3a8773ad239e4416ea9e17131fb0d0685338037f686b1f23ea84e34e7f63c249313f755aeca97))))))
(br 213
(br 137
(br 167
(pk 6 19 0x6f6799f864b90c520759397b8b607c53144ba69bf6cdb9ef0b2679f5c1725ca6789c8803ab12e3642a169165506fed94e55f4f85c3744c363)
(pk 9 31 0x4bc2a82bdde5058c00f6b798dbb22b0c2e3f505463189792cfed6f35534a6fb31f9ffa33985d448b0a12f0ba13fea3318de97695b94ed51f92e731d98c6637d122a3e4fa8f0ed876ed8fe83aebbbc57f706dd43feded7db27f08d7df155691332b26e3833a4a4e3b27daecc6eb6f1ab0d2eca1b0ba1b5b99a1b752caf230b3c173cff88bd1e806df1a6575d198f8a1aff6f2561dd594175c8bb70ae97519d41bd52376e55e29d9e384b976d562b1d1a73264769a5361b1d914afda7fd8a4b88391a472a35feca966bd6ff12b25c0df6e46831be4e4c9db44eaab6bbdd8a1df7662085c8a3f51b295ebe09fc50de3b49d506ca37ea8ec8bdaafb7625d5f6ff6edd991476c5b73ad64fe8577785c7ef736ddaaf9bd7a3b6dc97a3264af0b020e2afa4fb919cc7a6783aad952bfb74b87a08ce499618cd9198ea9abee572492f4651bab096b1b0f534dbe39b7a5d92578d52e57dd59a166eacd6da7cb4d416add8663a34b00a680e6a729755b78eba46334baffd945aa0b2a7519a9662d3aa353aa88d8ddaa1489ca35aa6a352d51655427a25617c7859ab64cbaef787))
(br 115
(pk 9 33 0x92cb10b6110a14eebd314ba46220a616a4cdda2257ba1550a82ed69911dc6c1bbf16b352693c4b14d0319b3d0d399fd7abf69afd10938b3d0322336d6a4f14ce6f5668ccc7c136d4e24c36946a26f2336e3e806a857e7f1b82613138425cf26db776a82afca4c2b2cb57d4426d7c6d7a8189c57da9ccc420a55fb42f709ad5e9fd0c24c2d9ac54a915fa2bdfda1aafa8e1812d4c2341b965776b6ea0a2ba2a1b0b0704d7bb542f6c6e75ac523f6b2136d89691388a659b34368d14af4c6af50522c9b65b3dc8c5961b42d2e00372f723edbb35aea2cb149979192ea6c4ebd49d5f04e36edca3f966fed0d0dbfe85492bb78366f65927094e8aaf8af64cb2962aa15ad94dba0a67df5b715c5b477f2b6e0efc589a0b038af64eb6f46af48af76289c610d9aabb2bfeb59bd8aa0abeb6ebdd22cc94c52e32b2d0b62db49717642b7a3ea3bd4e45ed3d0b7c225139fcec591145d89a57acd4dafccfa7890b3b73afc167f5055047685630969cd384d7a2ed42b28ed5f039b7bf37ec4e216372cc762cebf243359ce59ed2ee1889def9a4918dffa75e8be05a16724292fa5a10390dbca20725c4beddfca22948a2d9601a1acf23e39c5f3914c971b75)
(br 93
(br 112
(pk 8 23 0x2be456afeadebe9f4dde4c9670e16b1c4e15046ef55bcaf804f3ab27099125d31e06253aa1cecab43ffc4cb0fb8a24fb2787313b7fef3bdd5c53ba8eb9e22e9f5413bb08a063b506c9ff7696e6f0dfabfb3e3361e14ed253a85cd5bd7b96ec2a2fe4f8998675872ac4aca2ca7afd2bde96096db3d3e3d6fd87b5f5586ce59a6f3f1e556a7bf53e4a61815f95feb15e82252142a0697)
(pk 9 36 0x1a4050e756386ecf6d90c9499577da0af19cf24ba4bad0353a143ab770d3502c032baf5656a59aff6464323c415edb1d6bb7f75f3900ffdbd3e57c37b257c4914baff62768093e25ff55aca16ca85438d8970952e367e4fa3521f764a3f10597b57a2eda6572cd3ea70fffe5ddf6b0fe14d5cab5cc485d9229e83612ee44ba5576fd39bd54bd5438e6beca9fc024cca9e915445c37d7dd6215059195cfe4c9144c7a75538edfa0293bfed742ace17b8971308a030ef579ce42e6470a45e1133ef946ee56121c0ba83dcab4c97fd32bdcfe856391565a6d76464bb5fe39bf49731bd10e3bed593953807f50aca84fdd848a9a65313a8cebd10bd4b6681aac9731efc483bc8c36d7eb05dee6275924fade2710ffa6dc4e3281ed12d3c867f34b932bf57ecf293f56e76904de01a59cc49ddb0ebf37a9605ada4c3fbb517543d858a5d1697b96e42e9e7bffd950a63676df9fc6f439ceac4aa089dd4260f49a2bd279ca2c5367a1d828d8376b3f88222c2d4b398b8a75b8977))
(br 60
(br 236
(pk 8 26 0x3dca4ab47681af59189cb66a7592dc615a65eee284d30dcac8f4eaed3ce2e930b89af9a34fbb1cb5fa392604d762d3613041c7f725006eb411a7152e4f92e4a913884ea8753fdfbb97e9f7fd84258cca516fdbbbb3679d585aa104446d80d47dca7ab04f64ca972fd8c6ca775a7d85eabf3925c0224a09dd858c07ff8c6fe435d47e813f449d6881294eafed0d30935fbfe2f8d8768361038bebf25c4e5b6adbc93ada13574f9693f6b7eafc5f3f8ebda36e4de77a9fc5f75b76fd3ad91ced51baee941ebbb28d8860e2bbf7510230d2a5c129371c0a06c5418ed274fbfedf0b)
(br 225
(pk 8 24 0x96d7b723c49a2568faf77e8bef522a898b485d84c3955fa961aa02deeb5398b28deafda139da9f2b99795b738271715f5dee7a31d8d95a53aff595a06ab5161655fce401a09bc9a831054e4575bf5955d9416237ed8fb8975c139bf767bc2c6337bf827bf189fd3e2092afc1126d4b37bf4c787fe15cc7ff25c2734df9bc36ea65985a86cc67714f87d50657f766d8bede692152ceabf20c4bb7a5009bc8b0b12a7cae2ffb89)
(pk 8 26 0x6bb137b6ceb6365424eacb7bacb4f9c73ace7fefd508d56c4117c1b5f8be93882a8547b462d9b597e353233a8be2765afe8235c71ad423be17ddb7d04e4acab59d5dac531838cc08c08f1c272ffb52712b542cbdb80413d93a9446dc4139a98d8b84753f46c6a2bffc272519b2c738efbb76cc7353f6fc36b73b31ad9af8bf69e110a0cabafb88c08db7c7077d8f96247212a85b64c98c3bed49c83ffb7c3e9da09dbceafe18ea24daa45fa2f8824bb540fa7140d5609c6c630dbb8c72663391e9fd27af8b82edb8ed02756f6157d9512eed4d0449fd26f317feed669dcaed5123504d7dea3337b2cfe4a7513de9649ff75fb1cfe4a3d3a96b25c446a043daf8276d414ffc9c767babbf412de1336402fe7522f6907ae04b6ffe1b7badaef0b)))
(br 225
(pk 9 27 0xc67a9aadf0a61a17490c13777837ee0933216e622b49872e88275c1c8931a4ed7c24d1dbb4b5448257c1c0dc28490efc6ab1d58e4de2cd2efd2da2175bf58d9620b5c0986598be25669cf55a4e6f1d81c8613ba9ae75542871cd135c23016dcb476eda5833433522b2adbaadea256d25a13bb4417f03c41bb4bd53fc4609f73fa1f1cd24323c4c6b436cad2b692e756108acccf06fff0a37be2d73b482678c70f44d4beb93fe2438c7ff3b5345d846cac851049a2e2ffff9505d5789c4d45114b2b09c8b6d31b09db95256f73d07a1e97c63171358c391e20b98a0c7a4d2567206dbcee43b1afe2b2bcb199b6d46afd5117c3625a0d0d6d8cce4973a89d7e7edadea1d411c39a9cb2afe10b75d24a6a6d937095789d7e1dd5dfc57a59b6c6250e76a2d01d2bf2fe9685c386386c566a78a8bf4ca4ac0e7552d5d9ef0b25d7e7a0de593edfff07a9a7f7a9292eb2b351dedc0bffdeedb3f90409b6f3d2525c7e01858c482cb36e638a1eabf2709b65771ab18ef4bed076b7e38427e77d2711660e431c9db8e63314a60af88b65f18dcccb63bf41198c398e4a1b576d4af8e5aeb95f832bf4b3f58b0b27d87dc637e267d)
(pk 8 25 0x5ee504df9cb3d969399cb596f563e63e97bbb53e34efcf5578a628ff7e1389b4fadc4a0f7171dd413d9323cd062944c41c7106a965add68234aca555a5cc24f9e9f9417731c5731e1f74992fddc7681bd49755b18c6651384497020bdc17f71d4b17c0291aadea7f29c98eced7eba96d077d0f8714c53adf96d9f048459e3d7a8f2ea7740d8cd2971fb794e773953c2231f709c5f21bd57e1d931bdd42d896318ceb5609ec9ba971b036b361b3556630919a77dea6290e0498a62ddd06c4d0c5f3f945c9baea611725dc43be93f929c8989b8a6289932eb7e95c4a7c75ed0f52e7b8d8eade0536f0396f1cfe8775b0b2a0c5f0b8edae9f25c09fa9e24ba1dd61b016b8ecea57b30b))))))
(br 198
(br 137
(pk 9 31 0x1aec22f1081c41a3f2dd777bdccbbb342d248ab222d7cffacb48af5f26c92caddb0a69aecaea29dae4117a1debc53bdbb0b89b083648bb73b4ead09dbb5cacf29122a0cc4052cdee1717a7dfb940bc9ec7d265e119641217daf77ea1acf316da69ff75082cb95f47c03a54336d7d5e29de17216bee5b49a6be916393194822b8a3b6d74b0d7fec60bc68eb0e42c5e26c76dd5f768a5f6899b2afb2d4f6ec7b6b3998f0e1bd51d9d96dbb55dada793fe646a7d90ab4a444accb98abf8a4fadc9f1b2167e6da687f0e62b190e760aba86bb7c70d46769505fa4ca9e1513c50d8fc822bf8bae35fff4630d1d4b768e7638a633389d5ae6aa331c6c05a55d2e2d6376181d672dce87289c49f71f6e2ce964c6d8dd672d6793546a5d9599e8731fc76a67b9a1a27d657b7ff21e1de63a1a9f2d89652fff7d10cbbec323e712db34992e4a7352c579de4680a3700bff21ceab336f3da13d3f5d6791fb0abe7349434b5444c054e41002a506ed616298b54eb33149647d9e0dcf402d1cb19ec5db80b6c67edb6eb361167ff4390efd7fd45d7490b5127d5f4da52b3531a9b518767996e60164e62b3ea132cbc4151997156f)
(br 115
(br 112
(pk 6 22 0x365991d86f56786c4d398568fcc3fa3af598a5e3ab115793af9971667a2ccec1b4b8eb0a53b515e827f)
(br 157
(pk 7 27 0x6deba17ddea6ca79debc5fabead6eb1068844da49dbb73ddecbbfe76b796b65cda6bd940c85379f8572d8a4766fdb34ffd7aee0dc57b35f3096dd742c822bbb4eac39426c57c2628d3ff954daf48a9b4972fdd4c2de27)
(br 167
(pk 8 29 0x30abb6e59b3cb4f6fec91d24cac5726c8e1fa4b14b3071af652e7512e362f12e7b9309b6aaf86dfd8a0a5d36e93b324d764babe4a1fecb307b598536bb5bc452dc36d26a177711d5f1ae1ca05f942cac3c2db0b854364cad7a6f3df490491596282fb37f135eda5a8b3fbcf2efba9bcee81987285ec5b624511798b85a8a4b314c6bb647c2fe78264f04c8896679a8a9edea00f0b1ba524b79eefc3227e925ca7753085cd4ec85bb90b1d8d98925410495f092eafe5c7c57ffb60ad34ef85cebc26b64d6bbafa9b10a063b2ce29afa643317d46e0769b5da2324abec526c6f5991cfedec2715e17ac8a987dc152ccf67348ba8533aa53155fd2538d8c5b2973d54db10485f85ee20e5216eeaff)
(pk 8 24 0xa8a7a2ca364b8b325bb65751d402e95157f14b213a2cd466db0bb349b3feb213fb8ebca751faf4eb61acd050325c6b245715fb6261335456ccd48e8192fae0db081c665a2591c4d92e7b40dbb6292a18ebda09cec2be59cda66a5288a6858cda935ea068a3ffb659dbb2aafaf42e1b195c2639427369364e137f5b25c367551314345f54209dda4549cddd92cc990ce640fdc291728a17b6269472ada5b1364ab24bc280e651b6a25c8589152fc94966da4f47d0b91f7aa82625b57ce225a06bf25cb4d59bae617f3ce942beaa112cfe8af66afc86db3d8be2947d514340e8e5accc6e09cf))))
(br 181
(pk 9 35 0xea3a94c733d1398eb4020e63a195092d27b0cc64a2f13a92b39882ccac38b0c061d2285b145e42c57c7516f7b8824c439394207b8f0f1f4912a62fa8882bc6fc2637027a4375f9cdd45986e0e17d68c307630a6118c64118e07fb2066f0dc0fa93d3e4b9eece1cd144d285e8180d9126284b5e96038274aabdff6926561b9d4977d1bc271d22ca914c613df4374a13488aca16014ba4f3aafcb617c967163e63b521e1a8faffa6d149d0694ac6c5e38e915face868250d1ea8cef43bca56939a9cc522fe780e52f3c5c13999a48f9ecb331c4cf89499e47ca63de0a7309d1250b8532598e47c93ea142cd41cd0a44138e691fb6786d1f7a85f4f8ed7a8360a413422607a2104e7a62511f93dea1b4318e8f8a4a60dc5247dfdb4bd47384129bddec16a12f1105eef5b1cc85a5c5f25ca10ae971bebe6b9045e10529cc4c25c2cf880eff8825f0c4653a217c6efa2cc971ce9df6d99cd9e6a17fd46b0b1cd0d8621d101c5c7542c9725823f50b4217d2a25249e941bc888f8de3e5f5221074929cc296ac3132fa3715fe078586c4bb3e584b929ed944d8c76427c77f)
(br 93
(br 157
(pk 8 25 0x31f6d9e2cec66aba814675fa77b7a88eb4b658724f84c4dfe8a0dca5a1b0e991bc97ffb78eccb94ac056ed947ed0aa761104c48a9a1d50b4ef5b63885daca4374596bcf295ab83f6a92eca86c386effa2c2bc938fd3bf2a115b66387166b494a7a3a2c87cf00ada1bb7afc417707620bb915855fd71fac27342abe939276f872650d5f9898cae69a7798dbfd1f40e86dac43ada1bff1373d170ef1bc7f3e1e61d2263678b89ac743fb95f42dae436ecd40ea2f7459d42ec245b200caf3a9b714a9e62beb6cedbf61ca922549694b994971cfaef731c6e32e0725c5d1627)
(pk 9 28 0x76c3a8d16392ec637a6a7c636bfc43816b8457a4baddbcc6772bada9f75a1df4122d1cd5b2b7b8cb98c8fff1ed7a372fcc68a22d1f2a76b1091a89c13846c8c62e2d3f29e2633b3dae8565c2015f9413289cde63c7082531c4536a016bfcc7470fe137a1391c6e64609e82c4d27e67b5d4f7b882938098cdf84116796e9398498b862b6290dc4d8f65285fe3b55faa0a14b363690b844974fa4bdce2ed596519ebe6a90ebf32e4b945a8a64c63a58961b94b6bfc7e475ec34ed091fb2914eec20fd6d37a54bc2c0177288ed8d0a31d7c7e31f700b78de4d8774561097b96bd4c47f94858b8ee4d19da6a789b1b9cb66217e84ca5d6b26f1681138cdd29716c2725c2edb350dde763ace94264a6a88222105dc3721d8f7a379366dd423bc2c631718fd46b947b813169ac9bc5ba689b138952ee236f6e430b86eb3a38d84c139ce88fd98b4c858dc29f76192e9f2cc6f25d4139853db283b763e945f83bd9446cdb343928dce9391f45aaf1ce859cc4b4fb880e87bd12e79b761acebeb3c73bf4e64331434f6a2b6015f92ed57b9df48ffb7b5422d1771bd2f4b75))
(br 192
(br 231
(pk 8 23 0x44a623eda884c8f9e88f8e2585c472fafeaf2d81d2a89a6fedb3985d578be2a64c732f166267f3b9d584c625bd5bc631f4abc29ad81c5fb59a66fbf12ec30ec0b2af48a818eb3eae13695f929889870ae4b9bcee177aafeaf208c54b8dd2896d66f5118e9644075990c124ce67709eeca2ea59c5c2997cdddf8dfea06e9422bf3b8bea26f7fecc0478a750b8f44e9659c5981d1f5b760a5b3d14c2e735fe78375ac24e6abc4b3a86d445f177f1f482726f50be96819a67acff7)
(br 194
(pk 3 3 0x2fb1d2791f)
(br 258
(pk 8 27 0x6521595fbaa4af9250431d059622298cca0e79969f6f282049df4fa4437319ac0d2e6d85cf3afd66d74b1bd85244881a5d844bb7b7ecee2f03bd2e95edb36dc5f1981c86175fa486e138977f17bfc425d2a0d0aa5f665fe92fc997eea11df13a8a6db317c4dfd8d8bf070b9fd1f0ecc6c2411257f858e7f7b8823f0886cc6a5b4d104e113bfa84c2497657bb55bf67728ba80eb8eb6bd90914dfa3f52e7753c7e1733b2867625acc6fc33b789795e09c2d247ceb8a14c048e333f9bbd52da942493eea2135f84808cd44feed63e8a5fba8de0e0ed2ef53ab76f741d9197ab8a0ddbbc30b)
(br 249
(br 60
(pk 7 23 0xd26329bc518dab7af73bb2a5fb2bb631b17b409db94ac4e2bd42239ae587a1b9abfc4bd536de19dd980b15fc02636acaf18c270bdde788fe1b65ca2bf0db4b768f8993554157766c5245fe276af5bc1b12971e4fe6df2c8ec72088fb57fb19e1bcdf516c040519c5e9f1d9141bba80448448f8efeef512f65858b0b)
(pk 9 29 0xd33f0dd2ef732f16d675513dcf411bc4c4f5c7542335f8364c4b9978a33db0fc714977f314051df696b017712e33941d5617ab19b71387e0da5d4117bad85ea01770458d5c6ab1afdb63f759060475028c6fe49c20185bd463338a0b1a5cc2276f1dcdeeb25c7e25c532e1313f8ccc56320883aecc2429f319ddd69269af4424bbac09958a83016ab132867c540d074f1225c4ba5136153cd5cb049e715fd91f0fcf4c57528212271e49702652178abbfee679ae27f50bc758586c1bf5771414b86dea2f51615df62b18f23ca57b18ce49dd585eade611bdd4457709e490b5049a924b94fc5012efbb98c821958760cf6424c7154485fb98aea18891109775bf328ec08ea7977023aa7a3c9d5448f8fd0b3545f9f08b0bdc6c65d2bcfef51362a8a96dfb6163134cbb144e1e4c60e7cf65b4a8247b6b230142dea270e01504ec050ecba13b0899124299cfe61c52da6301eb282a6e7dbc12b27f31cdf963331876d74bafc82dde3b41bb690e976f766110159506c4ecb097f642cce01d7651041385ea613f3b33a88225f5426c83d13a2947dcc275c5197aa95e2f4380a9e818491585449f33b184d8e20bfae7))
(pk 6 12 0x36e5f0736e4c8f86e48e68963e20754225b5d7fb60994f488fe39a40e35cf33282ea8af1bb6e6369219f896bf385d1decf48d1)))))
(br 49
(pk 9 26 0x6f350d9881cdbe390c5ba584f48a44b1a9fb1c4be0dfa91d7e37bb5950d7bb1c77ca9892e3f1defd64776309c527a52c26d45c599c40eea2ddfc959609accfef524643250b86f09c9b4c87844b93fff76b6d6d3d206ca4bb15882ebf259b6639c9190c8e751eb6d578465af3c755fd2c4752c2f91c4b070da8b184d8625075167e58cb6f5952c20e385c24fd947defa31570963a8997766b25bbdc27aefd35f4c662d25c7512044eb5882858eb34d3816ec256d0158ef540c674fb7894f76aca8af305a859a2f8967f31dd4c54b199c44b7e86e28c564fc4a7142ddc651d6176d34929a8a594ee04771b1defc973b4fcfd9f21b8413b292ec447b213f73d12e614a26a0a258969647c47513d12babd58d5fe08396f50a528de7a25a96333aafc7e1b25cdba1a2fbd58623e0e1725d4b63314c6f76bb1da97d7706cee0963fecc22909d04d20436756d9bc94971989f1f)
(pk 8 27 0x6f61b2c4b9fd1ccb5a26d10be9e2246ff512df945d43bb1497c7d249cae0bf6a741ad641d93d29d06771b0ec043fc4edff6375ac827c2d71de9cddad7ee37a5c770055bd38900b116d7730b192f0620d8c05aa360384f03309d4977a96b4e2b2e87d26cd0086d23123a2076eceabbea59fe2471d6fcfe0ec4e950d1ff13b2cf47949c976f35494ea3d7f61bb23aa3e25daedfb53db4d563082eb3b84b5c112f62ada6f282c6671298a4f0e9b31c948f92ec159e6f31b34410bf86868d41c6a35b5d11989436eaa58367a25d951cc709bf0bdaac5d709b58f1dfef4658990d4ed53bb348fabfda40522c330e3e868f3d17130899e8b8024cea0704b50d85d675057e33bac94b6ebb28756ddb5dc6a97356c8d7146b84264bbfbd409264abf769fc36028b0b)))))))
(br 208
(br 113
(br 137
(pk 7 27 0x3b4f6886e2912c2a877b4ad0d5b54e02a857d1aa6843ad3595e4c91d6bd53fb439caad8f896475ac9b0d90e0726476835ad2ecf31c373967b0d36a0cf6a23f2515f07d011bdb33c0b2ba7d0a25667d7cb6b98822f51b0e9766c516c05e686d3bd442a6de90ff14b7fe09b1efe9cd841bd19aa155f0d98cdfe04edcf4925dab965f4cddbaced2d50dd5082a36cf75)
(br 112
(pk 8 26 0x1ea138ec247619fda96b4aa21f6ae5ce4cbd43a0cfe2a5b50afd939c464ff6ffc157206f6bd33b5fa9f2bb7f9c9e9fa32efd26afd2c5a6a28bdc886c8fa0db6f26143bfe52e9ca5810d9a9fb039f412a2722bfc9bf72c5aed7eabe0e49d7a4c855cadbfce54e65d4b3b7ff1a08b7fd546ad0d9aa444b55b6d86cf01f2d44af88b150741132fd208fe3b67d9741356da2109628ec7f09fd21b1f02d034b8ae2f611da4e853fa828da310eb4fc1ed12539108167759d8fb54fe7375)
(pk 9 24 0x3b58a62adbfa850951882436bfa469d51b40dea433f5691acb3b61cfc7fcd1d52e46b53f4ab6584a454e832ddd5dc1eea867a7133fa50d57692e7a7b1305529db162f46b6d467f09b6c912776751380b12e3e2de4a8c02932b896a4fbed4132d69467e13a850e7f249aa8c9b1ac343f3d1c9fb964a1f9074815123b42b6cae4d35418fd0e8d133fd7c6aafff65044e7fe9643442797515fd20a8935429d46f09bb3aaf49aa6daa2dc84ee76a1c4daf54b2509c196e2483938f2775365b8558692764f1c23ed41d316e904df6c69565b8a6924332c1d8609c9996b489fb6699da4e69ed3b45713a0dbb3d20cb6f6d04ed8d52ca77ffd16c0e246b42a7f8183d32c545b89fd7fcfd7704c92082a4909c99fdeec0e7f3a9fa5ba426fd109689b095bb2d4baf81)))
(br 162
(pk 9 32 0xb04d15a939350a9f32f68269d9a151367b2d4389d952bc76b28d0b9ebfd991a12b2ed14dd9fea4e9f0257c27dc5715f05894fa824d62d52f45eb18d31b55c46518fa57c063b34ac13c69e8270932e9f6aa23767161f7165f1884bdd641505b0bb317dabff049a84fa623825aa8247d0d514fa3d3d8252a82dac3ed6d656a63253d82ab5279e765cda30ae8d0b8545bff2376cf612090ba8c5b19341394a751e11379e43e8beb390c5343855d43c8aeb5a67b1d89daaffa345f5ad9e09f2e9334c64136e3dde43daf6c2a26d068a03ee791ab7558fd99479d20445a301f5a5d426cfd7543132ff9d4f6c60d45376a0de59eb691dea4a26d969c053e24cb208995aee7693499559e50633a7c4d8edaa6105bdd0e7e133aa31af96e651f75f138845cf84625a7e7913f964104f561ed89ad90d6bea24adb633553e32d0e3f626b0a294184e21f521c276a9e853753b888226a025ac7a7c41bb3dec4c8f84ea8d50c6a72271c56721b3529179405b1c42ca8301218d44e11679d48f8fc2f5f1ab97c7d4697)
(br 106
(pk 8 21 0x5226c64354213b6d952472c7f2c5a0457e5c5b92edddacc3fd96711c98b8c74b0ceca5b325c521549e4320825fd941139844403941bfb8e63485d5314c76d21f9709b0c0ea0b2b971374614d0cb2574189b496aa350e9710e092b80dd9af5cb96a644ba1ec8978d6549338974391a876322b091ac5957a0200fb42786b5002635190c8f18d18c048225c77da86751abb2bf82a32d696415e5a7f3393ec71411f74695d4662a8c430d1f6273dc0b5748630efa8d285fda1a51e3e714696b50ba880a967f818cfd2e5cc6a35132e698d3f8849752cf8a4b55b666194ce2431375)
(br 124
(pk 7 25 0xc565c36a435198d031e91f253a8fc6a852ba8c4d8ac6d77e8fcc3629217a0a063d3552b2a38f8b542ea31f98ceadb03b6cdec2bad66201af47e875f427315fd94d56181a085c7a818c581a53ae68fbbbe212078f86a267c5ae43c30b9fc8f86e3d3ab1cc74a39d77c427b40dc418b96d54b4689b971a905284fe72e638527c0886827275ab09)
(br 99
(pk 8 28 0x278987f594c59a5a7d8f7aa85493f405bef4c1fa4a82c529aae63efb47fd2b2d9576ac90cc522bf4f64a92a776821cbb2ffbfb12e6891dd1842b231114398aa0a551fb924a3d2413555cee2d0b708fc480ba0825dc57699edbb09d51dcc5d544652d03150174643bb54546fda0a419058ccbda5bbf50abd5f56b130aa7cf28319d85ee4121a963f492d65565aa31cef4395f9730ceeab63e260ce77246a36de949eab513f89ddf21a77a49e4527175)
(br 92
(pk 8 30 0xf725aaf4958f925689c24413ec229a8181c3b9b46741a7c261648b96253e86af44d628761b5083cba823d7e92e29bb630b9c48e51ce23d08817ed8d27908b7dcb6b4c0eff93e9899c728e8d1abec89fea819f1257f604b53e27961b1d8a9f69844fb2ba35354131d38c512dd8ed3e1739104fc35c7c948f8256b0c6749e7104e38821126c2641313ee854f83bec5626999dcb9fe2bd43b56b8849413a1f57a3f72e7f43adca27dfdb5c169e2fd063a0b5a749a59d463e2bfb43452cf5429f46ad648e463b429a8ff857d183be229df14ce5daea35a51bf69ca352d8bee1056ed4e09def4794f3bd4fccb6397cf5053f5c528cfcfefd208c5eea3013af0ef138ed3ea77eb99948748a7691381)
(pk 9 26 0x1fa8aa3268e22bda7c94417732f681c7ee3e90d55d4e21c9e5ca32829bee27f2a96b5a8c0534b2c4fd3b5e5cb6eb9e4ed4569e29fa20813f5da4772e738709bf9fa473cad66a3b083ae8d2ba1c41a9364a7629150e33b1dae0580b4b11ff3b9fd0e65dd9a1682432dad3a72da7dfe8a7a0d94698ac4b6a1e4809361fd6b49890b46927e768e5f158f4160a733101d50f4c5f76aad6571fa34338fbf7626539bb83d3f469fc5b96776aa39aa774a225112db476a1f1c8d72b02cb02b8e638157619947bb6ebb48992b888161ea510cc51d8b414da15c9b00a6adc03d98ee024dd3116ecda741690ef5caf644e618dbb5a34c5ab2a6dfe97b2235cb0b9b6504d3ed05c771baa26236825affb2dcbab8fd1c85354c7fd4fa9e2ed6d9d047e0881b24fa8d8729cc5a0add4620b1826c6419fb5d24cd4a24d248c5f497664aed4691f6ec4c8669cd75)))))))
(br 188
(br 145
(pk 7 27 0x19736c257b7853bb7bded66a5acf4b625a444477e1540c1b3c321d0c818dccd7b6321d88a0b19ed77d255f10b48fc5c72f0e35dbab656b8b398c3e284d3492632f05b35314972f0f6b72504cf5b64856bb148a3f31ed21cb3b918f34b515e6f23eca929f5a42ab27b7f18d855f121dd7fa4c6298a4c50edb6159c4d2565ee79389a6be4375)
(br 152
(pk 8 24 0x1226dc9b5c7a2981ca0e18cd068b2d84ece0de1055ae77730ce73caaf85396d3e6dddd0def0b42a2d96494622bbabe6f10afcc693bb0df24ee270ee1b81e77c071519a163d2d8129d0a02c7d9a29b0b5d955f4184e2cb692dda7dee331e9cd23177b2a57f87724fdbbe9f7bb08455f7f65cd45418495d4e058379116e0487c777216b60bbff5dcce17948bf0227216f71b3c99427a30ed0a12836f0cea3c2434f714d5a175f00abe73c3329e404af89d41d70857e79684b657fb0a8cfe0242fdc2729e9)
(br 103
(pk 9 29 0x9a6edbc99014222f698fbd2152bbfe8d3da063ee7c8713506de57d03246bd6ecaf853e7915c44afa0c5bd3b769ffd22c537205776d4c27908a7ccd5795e09eed037b15fce8d0206dbfcf62602db9d25bb4afca00aff8bcd467c293ee0ae15bd7cd54d8069da68d3cbdce692dd83794932bcf68189d16858bd14350da49e4b5868195da6ffb4b2e1a319708bd0353c0b19c8af75365bb7692ed53a0f5c00620a15a7011b51a7ce6dd9bddc7d816a79cd4d9e400ebe92a7e169bf45ec44ef90ce692bf39c2156ec6755bddda834f9f8af969cd19ab76c73c9ed034fa0cc42081b22167e247c29f7ea0c5e818fd659e1878424637518a513f1f6aa78a65de3f2442e4503b0f4a2bcc25a9f76a8cf24761e51f8bd88e2f3113246863cfee5afd9a7710e28771a9316c0c9f60cf61b46bc8f2bbd3bea6c7903afc853e0ced6bec32be833ec0b4af1096a067b29dbd3e04c7c2ffa10eec3c89e3ee6006b5bb3f63)
(br 112
(pk 0 0 0x0)
(pk 9 27 0x10e1381619cd221769a9e33b1c378161b2af3a9f4e5fa28458a858a0e99fdbb9e90b9f1787a09c0e132c7ac437e2b09cdbb10d1805646c10714de113f0f4226f22989a80bb41be54fe13d7c0581bf6b2cc7c55e7350bbff8a02c09cf971ae6bfeb4d3eed39a140b519e87b519f69f46746d0708ee410b396869caf122d1b769f46d7c3d49c446a86a1d1a7f6f1b6870884e8ac2d34f9bc6c7daca37dc3fd1bb5fa9f49c22f73786ceeb2f21e8d2ee3beed4e432672c740cdde1827173b5a8fd13c937613e104fb5a6b23609cee2210b4b0cd5fa832e779c8a17afa7c13fb8103daf9ce106d963d40e8d0acd3fbb525ee7e692168d5f4976a7cfec46edbc6f6af74f8ff970db31fcb1f84fa46ed359d8679df885d033b986a0989233ca1db613a2c0ed4cb726584edb1fbf42e86bf3f887153445b5d14451b7b9cc174ef0d9affc29f24e02cbed32f0cc2c4f7617eafc2a9b53bd1a452b8896b5fbf4c2e6270e1149bf9475f15d8402d7c02af588776ece6a36149318dc8c93ff3f4e56c742504b55f3bc28e5fc87f700bfeedd71382ea343a15cb95d3e92ed3f9f9cb93f84d3ee13c7082c312d6766b13891d7e7f3910baecc5ae2e5)))))
(pk 8 19 0xcd7598ad46ac662c3125f6827f30cf25189715d70b3784d989e4e712e698c1cd703812ce42c1c845bfe885a56599a423d5b541f530984cba36a62b101ca0398d4153b0eac3df0cc407b27f135bca712d4c6a78fc0fa214715cc7e9c766f1b0268e6d668dd27ede5c945fb261138a7ee59464242f28c29a22617f1416a1b8be9155bf586cb2a688d1a62996b38374b84dbf2e59ccc39daa1a35a84c7213f8a8d47252c53fa1ac717c5bcd088f5fbae62b107e531b0840e900749ece243559cc8e6377)))))))
(br 165
(br 161
(br 115
(pk 8 22 0x5ba3ad9248e9427411852c89bae28fa2565c7cb691d532496d12777212b8827efb5698be450e83e93d1f55647eb049f91e5056117defb5558cc1cca0764e5d7c0701e3c661724c6a4eaf8279a9a1d07d0d32c0772d476ed23c2c17ecaa84aaacb6310b621d5b442ca3f0396ea7955412164ac7cb77eaba3b50442a7a4a283e9757708fd4f49cb77ebacf92176ac8166504b8d7c12aa711859be4e5a74e250d6303caa9b45d03ad6ffa1a62cb69bddd68a3fe25dc12ca8f3bfa811a389a0be54a3d72cecca971b)
(br 60
(pk 8 27 0xd58cee4babecabb4c5840f8900a6417a0a1fd8d5c726a616ea46270bbf06e5416391e2f83e3e42abe13b28270bb15c8ec6d1f38e07d0859634793db8a2e4a3bb0d0ce59710395f3916e0e7f136caa5e39a604aeab47bfe094b844ee1e0ed65aa06dd2d83e6ec1c3257e3cc3f39e0131bb644831ae2b6e57597583cb60fb75da1dbbfbe46abe72c509dff2b8e74c76ab473de162dbdf19c22ca0f038c69707741d535616774a3555f2381c2ab558dfa794781603f2f7eca6d3569c63ed04bb8ef5626c09ab1384d34afa5cb3a609ca59f534ceca755b292ed342ffc6cd32b98ad53544591bdf09c0f64118763ad2bcb)
(pk 9 25 0x319977fc13bb8b2c2aed7a023633abedd932f7d94c701138911e48ec13a6094b8c61222133909d50c7b3318e449abff3bb1c6309c0b4c09f73b875a686b3dea59a08d8edbbc85a4b28ec4cee4b81c1d3779cf9657094d49b0aa143556616300ec6aa55a3df2f7c9754f9ca42cd52e351b18c08c5bb571972b8362596ee313bb76e46359938c6134b09912132274c63dd8ec7e09c565463c2cf3b72c07dab8a65b53561602af86caa2fd914ad65fc69d99382696dde69849a7855f1c4371f4ae22353b55f1b124cb38e41e992bf28364d84b1acbdf4947bfe07d52c84663b9864b226fe59638da49cb42c556aa5cb27e32e220ef2d2857d434e28f2cfbe8fb8a0efef8925dc8551dd9396989b93a96b9c3cca7726a489b7eb232ba4eed6a914d511758ec7eaf8053c995f7630c64ad5465c2af8fdabef8c6979378e54348a2eaad0332c281d274883d9e09ecb4d5f1f8258dee57d2e57fb4eb7f1bbafa6b119e3f47be495224dff76bdf2392f4b8d)))
(br 101
(pk 8 29 0xeb0a7d9f7c05959a9386edd4aafb3c1c4b76497f77b3d4b3f86ec66ec9e315972de163184f7e319f9daee5f978970becb8647e1546ea293be45d7e4ad2cab2b17b5413bb8d84ac972576bdf52f9718c27a30f05502ee5f86c1cd46e7b60a20d60d2396d953f8b74b9140b631dd3585461640b0a6b289c238b89a513e89fe834cfa58ed636a9f9dbcbbae3411cbcb6c64af7d2741bad46e5c3620ec808bab8a21b4512e05874c636ab6e7701f9e139dccf476dc6c95aec50095daa072686da626d117c8e7be4d72e08cf6a34a1cf6a09838e984aec51fb9759c8ccad52f314af5fcb)
(br 81
(pk 9 28 0x30cf7cbf92290f268a9eecc352ec89da609c481cae08c8a3dc3e8b61f04afd8c0f51092b82317cb60fe8472869540ed0bd48b5609e5cd25986aac4b17d0fabfdb9279b75ac4b0bb213852d57e66c1416e5512c64c9652941dbb08aa2bf66623606c4fb8c77e920907daec319b97253f2c9a95d3df6bf2923525bf35f760f806ac4a288ced6d49b9a43406be25515734ad946c0f31120d985350ddb89c6ed56d7491218f05db8c741257beee4c7cdad7e09daaf14718c1fb4cc666f752cf97757d7e241193219ab825343f7bb0e191d0d9115492d55f2be24c5a84e5d152730543e90fa66c485fb80fc5c216d294e5bf90eb74f6c2e21cd7e44c29a57335eeaf8101cd6899aa2d342caa4a362bb121b52c4a2a92e5238e0a25a97652272c6592bb4cb6a5b75eec339989ab346a556319a16d21f14b66b19cbe2895b76689ce51c72ff941a65c7e1fc2da609d34f75712c89658d5f112821b0089ccb935efa16ee2e47c53cbac0585275048f8e76ddae722f39bd494f60d89d0b2a1113d5a69a28355f1d2ae4426c2cfc72ee6987f8b94aec9cb)
(br 51
(br 221
(pk 9 31 0xd705d2ad795960f816abc54908444f7d2e65139fc7154ce58e10a9cc5470b3778f7cb776e2b5cb2a3ff84ea6d0b40c95fa51e52ce99aee556217d9cbbc9ffd53df0265770134e5b3c2c61851ca3f7ffe7785027213b809c436b7594f64b7e3fbe6be1323812b59c7745d8e32ad91d1ef642c741f1cb83f14aefec2765f932ebe86893bb9e257f3b8d5476304df9caac6249b231d1a1657f2c2bec7656e65fbe2110b721d51e132df3ba11f1426e4992bf2ea98c6ab32bbb550b036d2da42a97644207b903f9715d0aafa1a225ae8ca3559fd84e72c04d190e532d0d31e9936c9214fdc5772f36e0f2ab2bb4b28d4ca6d2dc1568f2e129f272b844ca27155f35f02fff09e5c6eb3c4d4f4f29e789c9a95497e56ab09b1aa5c1603c73f34e53d59edcac55a302c5e4bb197e2161020a4c7a5b3d4605a16f7ec9ecc5a64c844421389b650f8279204b1bbf584df285aadea4bb2c4b8bbad84b2c2570e9c845228fa2f5fbdf7fcb35daa8229a08bf5322ad19b7679cb2d7ef7c5ed32bbb72a9b4af93608e92be27357285e7c81771b)
(br 175
(pk 0 0 0x0)
(br 211
(pk 8 22 0x23c2d872cd34d0d8e748454b2a863dbaa658132ebe0bbba34ed0f9ed559551aeec21725d5f1bdb996c3953141dcbe5dee469542ec2a5b4d8c1b8c796a5ab8f91b31a8dcbad8a3cb2f374b63dfffb7472636d65955578aeb28c1634d897bdccb10aadd622518da49dcf7daea7610d8125cc557defa49e754c55385fbb618d46c8dd31e4d708cfddb4f74abcb1568d8c7bf8a57318e7081e5e02dbb497d4a6ef7462b6254b9f2572cd1c6eefb9e6baaf2c37cb89)
(pk 9 28 0x543467b07c5dbf50d678741f8a62814cbd72a9aa22852b996273546dbb0376a1bafa960dfb8b59a6f665d183ed2caeb36e5e014ccddf9c504c913659552b8e5746333dac89cc525a5a34cf251104a6d5184e57f728c22360cc4e12cf13dde10ab6d2d99a636dd8ee13aaffe0bd3825bbc17af89b0d6469394b25b253b3fb4ab25cb1325daa0479179557e59ff83a11ed3558b3682e1b26f72bd9619bbce6f53550555a6d00b21c246a53d98fbb2a140dc81e25e166a119afa4c3cabbf1aa064a7bcb1a8bc366ef4da1765e9890166596ce69e8c12eb05d55fabf25014b86a0e71239c92afc1f4b630b22625978a65d1af1434097fc43cc5a59ef941aa342c360299749cc6bc45caa09570d7df2ba1a51cefc5fb2da344a5512f64c6f5d51f2c6c77bfbb2a10b9db9eb2d08050f4351b1f797))))
(pk 9 28 0xa09563609c07ffc1b51868fdc8cc13a38e57d4a26d054894922b38344d4c80f2908cda64651c8ab8bc5bed03c734417472455c5e0fbb48a636b164c4d5efabea5b0c5c97013bbb73cb38e0d9541ec615c39ec8bf2e2295f2a135888695eca6d09dff0657d1b8af4b72e2f9f28ec147263c4e6a10119a88e5ec13c9c63391bb0c13cb8b82be3899118df20396c6fb461721b3d81f2231f11b2323a4e8fbf2d61718c370464ddb91d221fb280b0d64364763c44a8c17e5d28f78695d4b21a274882224b6c16779485781b0cc082d5f63a1495f9425d62728c2c12aa01d706cfc55f73df776a8274b85069a8380f15e0f0da376254b357cb2349deeedc73dccc337105e15220bb96302725cef8e1252b695a16550ba52faa0a5709c941fbf04d17bfe15eae0f3947d4daa5bdf4fe3cb949479edb930498cee4d21754c394c30b15e8cd53f12e13030495c9ad565098b83deec8ebe1f85f4d28ca7504058ecf4d3bab96ce465a307493b36ef2d60f25c221398def645e09a5cee3be5ff8972c88ea83a07ab2ef2c76964a4725923e584fff1ff48e5f2e3f6cbb6d603ec85caa4d31766cb9968a178d72d8cbb6dda6138a7f)))))
(br 177
(br 178
(br 191
(br 103
(pk 9 28 0x57d561b4588a7397d9f132aacd3b87ee0ef2958ab415462ab4dbc68515a669b78fd1aa306d548fe26d982ad367910bed1b5ceec1acab558edde83bc1ba0a9117db69de7fdf15fb38660ce5efaafdb55da44f7d4acc602087dfc200dbc4d9eed74c8339fe9804dfd61f81e0cab0caa6015b31c2746ace59e0f3408d7f29dc59aac4ca763aa100defdf4627e5f72a0c6cba3779dcab25c5a58d3a1492d19d568b669ddee4a661efc5b086cb36ba95882d45f6ad1e6a630ef4bd08fc377e351289cc2a56b380fa41b6ba7c64f7bea3cc25d9ef8278f5adbc48e103a7d1f1a2cf5d628fc66627547aafab2d77e31174ef4bff86af78b3df45b1f08d56ae62cce6ea57ce730abe0487f12a63fa59ae1390d9a4fe29dd46b643bcb6ab5128d66433db34db37528dcc7e39e449253c3bd0fe22161130fd8dd9cabd8a116656de7bef752c951bcb8d6fd34d2ab12eaaa1314956994b71cc531115f84c6cd36b8ffdcd36ab7819c7669d544c7e5d8c624b24337705092b52f)
(br 119
(pk 8 21 0x63b080c6803c8c3d5b9532db4d4b14a0e96abcee1b50fe2fed8e7f0a9ab1e28fa872692dfabe52cbbe327f59cbbf7d342d44cac1c577b3af8f7c394078694b067dc1e870181e4ab76b2bed3357fd1a7965618956896964baac74599dc2ab580594672d3cb4fb91b8e51a52ac8d8ba7054eaa32525f4ca765c86878d977c1eab63b14b525aeafafe3c57f089a059ad226e392ea2c36f)
(br 63
(pk 8 22 0x10ac66162fd49c5bbbb2b5591a48d5873552ec2928b6f1dfdcfe62eb8aa8df7c8537b0b148fb9403ef92e6a9beac25d86dfcb9efa3bd54c21b9b4d262ff3e25c3a771fd22ded310545ae37e28d5d63c37c79fc3c41b7ad6209ab27078bb7e1dcb56e2fe9c97656bc94fa5ad3234e1f7479845d4da616fabcabdae756462925d274da452ecc669e5cc245538dd19efb0b973166a8a14d57f0ef47d7b86d835cb8c4bb0aa298ae5d47b328c82d7438f77ecdad71128f4c756318dbcab7ebdf19aa934bcc34b)
(pk 9 28 0xc6057a7cf78d41a48c67e0da3755a1874da25f4c21c3ba64ce2a0d0ad72a86d1b844d46b545d1118ddc2db0ea986c0375a0c2a2e9cefc8d21afecab6d2958745d26b4c868d97f36a0cef2716d275f9a63d513bb559ac720d4e049716b54ee5b3d8fc4c958e1c4d7d82b1a63f2edef7cd5611bd0e5b3186d06f7c83297b8649403b5b972f26d15d3db97868547bc34d4954bb596bb396c11fecaecab1a37b97cd60d1bddca7156fa4a26c995897d32da0c6c9b4de5f0e25cbf75136af932f7c508ba21ceede37a5c5ec5497ba6b2ea326d699885c4d4b4fa34de1e1ae7f2a70d5df1e41c4cf66d329580297085d42ba13426a4c9b4bcb70e628f5859198e551bdf209eeb6927a325daa22c9b0163db6a0d465523e954bcb6b352ede131bcbaa31d06f9f5145bdd947a758fab68bceea33df7bb54973ba1d56fa078b7e161b34c3ef8bd4f5392ed7388f553e84525a6f73b3753b9e5942846f3d4d03daad34509ab68f5bcf2d7650fdaafa31977575915ee6ac389a2222bb87a21aa8fd1f54ec26f72e871b8d15f0d96c8ab6b06c68aa10eabad4e772dada3f6f0d54bb7b096f420e8df3e8d20d12fa647d2f12e41632fd869795))))
(br 175
(pk 7 25 0xc9d74f16118e8065b7583d0d356344165afb34048b558fc4462c2556309b17919dc1755e335583e8c01c667cbc8b57da626710b9dd0d668cc1e5b55997139840f169c5b7873638477d0661c37d7e3c0f0ee79fc73bb3466c142737e931d4bbf)
(br 199
(pk 8 21 0x14e9263b2bac7e2784fdd28f25c4bea9dc7709c08d386ba3292d85aaa5950b09edfd9303b5248d7161cff8610fc522a0ce2254687e5c2969c302547cbd594e26c626d5c549398c5773aa155e901468ab33b18671134ad81f866a61c348775ff6ca6a98c7e59ebb160955a1a8fa303b5d2cc5b089c41af84cb64b8061549ed5355f1638f8acdcb9161e8f5599a8f0da0e45ff60912c03615195314bf57d47aac1b40b073e2fecfd8f7e7c650d1b)
(br 119
(pk 8 22 0xab2cfa42a6534b296b38a9674a6133008cc64a25f71dfd8d97d690db3524c56b0a6c9664ebc43a0e52c1483c9c66bed425e245086962d715b4ee14ba97e04ffcda02a3c2a478d98742af9561b5f891d5bcd3b306488ee36920741801d5f566a4525caba581ea85250e9100d1f5578a98557bf70cc35a47d258abeae88abbea442ed12d63df8a997f0e2af910197e0e5b352348da2ff88b56bc46caed7cdd9a854831b00ad6f8ef0c8ce1a8b5bc8c9012d3d83da556559c735509162a38eb99b1e61ddb140a83aceea5155bb9574b1ff597586d684162cd34a85c4855a868553ebfb3db50e2b3efb086d067b1ab34b4f671d2b4ac33df039993)
(br 103
(pk 9 34 0x4622ea1b39321b0399ab67b06def8bcf6ca731343bd169f48ae5cc52272fff5f83aa7a2c4d8d8a6f149ccf626677fcc48bf7c20bdf7e22ccf7cfde532a9fe561351306c5b1d034928c88a8b3cd001adcf8098c36b731528c7575664a15006fc40fa733975b5a311dfdf4c26f6a844c6bc45ecbbb0658f80693c7e29399ed1e59a88b7a59a2cf7d1b02fdb78e2738362aab5fa958cbb1d1634f1d16321e21fb1e58ddcd2774938abebf55d2cb30627f5516beb3524075745448d6b2a7a4e6267e2dd969bcf6bf18882325fbbd421899c4cca2477d5e2c7f7cf7ebe2f0674aac0360a65a5854c751479296aace2eecd5fd5e1e0877838aa7d6b0f52c91806714da6394a0d2217f460dd9bdce27b3996a7d22191fb55ec7a87428704ab58afda4aac7e03f2e8355e6a9fb0e9f11280ca5626712d690fc31a4914a31a84e2ab7fc4c3d1e8b5e23ac7e261ea56ecdee6689f1043ea1e5cafa650ed0999efa88bda12cc0471f71e26245b1934b53e8cd0e153d882c32db5)
(pk 8 39 0xf44bdaceecd7be8d176a0a6f575cbbdca570d17844aa3d3b9e7c5d05d4f9aacf8a95ecad0bdcde7708cda03c336b08c9f4ca1de2d69b71c7a8f352da842e9321c365507a97457e6398e59ca45df7d496188a1ea58e24ed620afc993785789743899bcd4a236bfff806715676943aa16ed454bb5bdc2364030972636bfc140f2d690c86d960c41d14796c036687b3e4a7b9107ec3d229b4973b998d346b970dc354bab23eb97ca8ea19eac588a08ce346104598e72aa3ee398c07e5c951e13ae96d579cc29b3a8a961b44b15))))))
(br 208
(br 119
(pk 9 29 0x49c2a731f6596e29afbb10ddc8bae9ec04c3168a91d78bd4271604603a3574a56f5fe2a7bb1ceb3bb32d010ea1da88f1de2d352998607d74b4f48bcd9866cb0b83d7d32d57b68ef61ddf04eadeeda3798c781254eda3201d24a57d56cd21a8a3db6516f0a9e965cb4581203192389922b21909130068fea1365b530b7661d7c52bab3782517241dcb3d9ef8655fb377c474a0c9aa5e0c17157c9699357d4362c5a94fec323f6d4b18777a4abf2c498f25751d4543ce9619a52bd85a32cb2103b5f02489984a2a5185cb43b16a5d9015ef6cd4352432338734abe6a358b09075a5d4de694acb245ec4a97831f1131a9768b0bb6cf56c926580875bb696a6280a4e38d52e57c643592de335aa39a4f46f4aab070b70203d5995fac424f73112c5332f6d6109b8557b2366af5272d02cde454afa30c9446113475f08ac8274ccdd257d578e01046bea34b8e2ab751b)
(br 167
(pk 9 26 0x3fb4a0c5defb2349e4b8069104b79a8bcf5245a91ef5773897ca31bbb0cd33be9148d2feca4c80691418ff65ef8e7fd7f6f616dfd82efef647618a6b27f706c700767148f66a0e61b98bc544b98a244141844defecc6ca5a6a2faf88bc547845278069117b6ce66f511931c6c42f146714d16cf4af511091dae59f0c071b1652faa43064c7d4e623e16f521bf90b5741e05b5462973544abe3cadc44afa7c2a4ba16ff823428bc73b55bcc742e498662b4c67e61875b39ef4bf4db57c997f5e2291cea2470d90c1071c1c1bc742b677b8925cb6ac3dfc565d30154142abe917be244b3dcf8ad77aff26db381cc8c753462bd0af30976698a978c9cc601e24baf7d8344b0ea959efdf431c883663134fcbb5ad86caf75f40ebd49cb64134c41b248adab26331723490e9485d12c13ef96c0e290780aa0a4e647657bcb805328bb152f3f4757909b8a24af9e5f6a08ea4217c925c1bb196c1b9f86ca77742b78b516756181c4b2dacafa0f0abdd1437a686b6737bdcfa6b58a5ee6314ae4e16fdde0f7bad7cb825150abeabe4da41dba3)
(br 175
(pk 8 27 0x991550bd229e2a8b1c1b63ccb0e2ddbd24a5a181f9ad51547e227725c076a54f6c073d9c5451e433549253ba34979f02fd27bdb4f9bc975757d388963c03217bb4951752af36dd6ac3517fa90d5f0781cea4ba8d8c5f67c1198c6f0f5191568b66f2a64b98d565a019a6af35022be0478f3effa16c8cd4b69b45e87b27eaac05278c2f6172d0157d67859c544e64b98c868f35150b51f4642c4d5a0321b2790bcd16e388fa039f00e00d9a36a3bc5308c4c66d4c242cfcdfea61127b507db13413a36ecfc5a81c02de31fa83d538b)
(br 191
(br 63
(pk 8 24 0xa644610c2d281f2700525195b2a50705f876b7f68691f6757544df5d6aa4e453ec425de1b51de1fa50124f071eb08c8e2e60a694547c40f4b2efd58474354c42d6c7e42c64859e94741559efaadbbd5490fdaade7716d8c4b4bf508b46d2b5744b46898545fe1b9ed68319b505e8714185e16265c3f628bc826694185d1a4e617ba28a7858398bcb9945b83b51578aea42c5faa0228dd5dc72e4113346de39a16325196ec56a91f86f73ba44d4a7a4c8c3a8b7f61759c226f5ac7e4fa5c52b26378912f94d5f72ce4bc28c63c26531dcbc916a1bc973f53bf48a322af775051693b0b359ee5dee3f215ef9497a31b)
(br 55
(pk 8 19 0xa990c85d1abe773185f560e7f57b0196ff502cc6ab3f335aa1fc2f0c830931875a87a0e7bed53b884b6ea2be3dd1e16695f1153947ae5184e51bf5429bb977d84abd57b9e5d4aff2fa4ae92a8c22859a81cf7f4bfb0dd94ee8b8f28c7aca471253bab54d52f63089470b2ce866994c3d771dc79a3d21fc78dfea42d28ded4669fa8c64630c8f595466a970f4de25e8c7ee5cc6878d1b)
(pk 9 30 0xf7cf7d6d0bd21925c3f627501089dc478357cc65d05d639ac727cf72e8f7d6fd4458f49be9cbb4c04c6de0ba32860bb8e6efdf8b3158422629757d37bdcc67745e0d16d77da4dde0d7739a6ac026f11eaf0cd4f7d9465a391766f74f89b419a9158eab1b2fa197baa606edcec7685ee46571ec1a0211376921b6f24f638cd25148f83227b5318380dd18851ac1a95e3396f220757cc53f6a92ec7497b9dc2272ede6ecee05066903bd96752ead341b03885ee26d5b4245ad9a1dfe332a89b0626c920c9a7e37a4a8cf2629f8dce6ed54c67bec4cd3346844ba4cb2e62a8c8f691913616228ba2169bdfdf41b54d2ea926f3b8ee36633dc4eacbc6f57c04423d1ef0dc5216498b94970feac86b1802b6aebb8f51954c3f1eaac837e2caa247072efb5189aa9730b78087aee37ff6256372e2f1b87)))
(br 199
(pk 9 27 0x315284b1f89c3a48e10d3a4e0a84fb907416ecc5669e81ed3450f6ac5b07c5a496dd530d5d329ea5c3f8f2ba61d27121b35aa928f0fd2eafcf90b04e1ca824d38bcb8240805dc54c86e18fd8c4311d8d9af51fb3b8f59e191aa7e951629b4a3c6c7be8b310f5e9348a08c5d81c53c58d98c5292cd0e835373cef4625cc70aa2f541ba7117abea0eb3667b6103eb5d9e8f2a78631a188e3de7e828bcd18d3e048f45b08888f243b9c3629a1d82bfbc7076bef7c1bf739e93151e076925c370b3df09a326d29129ef9fb0d562a7ead76eda50a69af90a2242d17ee921fd1b1c07239531512e115b010fffb318043fcd07a1dbf67c4958e45e781685b48a636cbd910b5052a4a8d9462c5f7c2178a970829c2c1d4b3d9463f6bb2a829e242cce14ecabaf53de93499487d30b3d28c7ed74917601a7c4ae2f5e5c7ac5865a5bb493dea90b0223b3429b2c2d2e02ba616cfc308202ee214fdaa772cc1bdc6c5559c041e868cd854b631cb930107897073d9cc3ad357ff)
(br 223
(pk 9 24 0x1cc453896d464eaf149c567399bc3cea0ee396ddd90bd099e2941b973ba8da13a8774957b3deccfa27be7382767217a70c62e967d2c620e2d251343353481d06f70e9a8b79e36174d33ec3350d8bc8ad0a0d237880de7df5ea6a07c3bc661308ce6838b2af35424996392ec3038469f13236351106dd54b1e8b3c2c527149e3d3192e11128d82344e67b12e19d43c07bdc7ec2d752c9899630834974503f55468fab2b4f8a5cb8461f47b2d1ef1d9a8312cd43a87d61e934b0dee1d7a91cd44c877add09bb0650a737be466a8899722beaf067df12e18c59fd27be1baf9164c1b257527e96314d67d2e25921ae2d1e7d907f9ebe98293184fca5579aa964a9106f972ba4ad202433555e91d34695d06e0c228d7bb3da6c9cbc90cc26aec1a459e7a4fa0d0d51357b87)
(pk 8 25 0xf0a60f55e9f63803ae9f8967c308da68cde7759cff141de7e28faae98cea734781f4586f5dd9ea8fa736196c0303b1c0f63f2f9a692efe1bd51e8fa738c4c6c2ff96d0667c7e62293181f762ecf7d868c63a634dbe4891193a98deb163137923995aaf1b9d864cbf8a7d46767efd9cf0a648ad8dce877b0b0d578c582e3a2c86737bbce23136f1d03c2ba134b3dec132d0fab03d574b0e65b0d3187a41090e8e70c70d23ff60730d0b43478ea111b01efe203faff0f73c29f51231059a92624b84875829cf1c1125c1dae8c8411ea34a98061243038743d26624b99e32abda1b3815aba58970c88205794a587)))))))
(br 188
(br 103
(pk 7 26 0x5ed084f76d58eb22a6666ef28850307946818c8331e150bdcb8068ff52fd9a13b1c033147a385e9f63aca45bb1989bd568d73c8f7b6182ac3149b6d43396618ceaca35b16c1e33148751f56b4782a373537632db03f34f7cf0849838f231d9559dc2aca3609e29962a336ec5ac619493f2fcee819ab3d65ea5b4b)
(br 145
(pk 6 22 0x20c773de147b5ccbaae0d1b7eafb7f81deee5c7e5ad8d3eb26d9e94e6a3dc504cfdfc5e5b)
(br 152
(pk 6 22 0x17ecb1e9cc2a0719a2cfe771368c27378a42a634f882cf071f11b43841b26d9eb5cdda49dccb882d71ec19465e14e58cdcbb51862adb3bb77563f9238f)
(br 191
(br 47
(pk 6 21 0x378ce835ac36cd558f48a770f535cb98bdc6f111fc9ae5f14073feaa77b2b32e58df0e1e904dffd987a4dd3)
(br 189
(pk 1 0 0x37)
(br 167
(pk 1 0 0x65)
(br 40
(pk 8 22 0x851f9151e24b5071784d88bbe4d685ec61ff2e4780c07ab04d8d51930ab4d563fc5a81c6c0db8a3db7a4436419ed46eeb5b973196b2f00c41c7883f316ef930ab1d1eab3f8bd6b0a68a868060c83b4c418af3d4366eda81c6ac6328d811ad751e0dad01cee77f00d1183a365addb05334644d773b427b5589afe4d0d00c496a0e09ed67fd959f1bcbcb59140f0e353990cc61522e98831f43514d947e367342d0309ad72e01a3f1f)
(pk 9 27 0x15d206d41c91afce64348995877b7f87b06c78a1c03fbc57c69bc1b852d356506f0689bd9a0daeab3fb424c552f0d41f4c290f236d6208ca8b266a8f00c020e0590c116237f2e63098d8c64902e5cca379a51816453b969a98f142a2a81c020db0b958350e8590dd70abff88c9e9ec5af521a3eaffe2284e020a88827af9fade350188a5e04e044121b1e2fe31c5314fccaaf96b4f2a0e8b7763d0ca4f40d5d194a7d455433de10981d97977f88078f2d2fffe4306e430a8da1cf542cfe45b541a1c2ae5c1dae99569eda1154bc864cff81ed63565d31063e8d47b8da0c7e2f3d98c1d873781da1559309bf84cfeb45565920c9ea378dabe831781c9b4c1e8f2d72f95105118867307e368596afda1261146e1c3d15329375d8e7b10ead1f8f84c0e194790cc2368701e49ec13d598c632f03a3d5770b34fc1be5c26e2b10642a03134276ba1ce6153d8bd7ec76851eabc7c0ef)))))
(pk 8 33 0x1e440a36eccf6ab1982bcc5bfd6b1a83b4cfe271f96c5e04f17644593a0acf07b2d862689185b9319896d4e6274342689fdc7ec1bf56b8bc7ecf07b97293d4b735111944e69fb8bc3d1107acc184d3583871ae2717ac8fc83cacf1fc1f7662b0d94d47b3e30dec1b3d15156273f8360395dc19e28452506c33b8f5cba4452cf5522cdd8089d0e3fbd827a36780e6b960f247970aad6de4384ca5863341b3d460f63)))))
(br 213
(br 87
(pk 8 26 0xc56931833eb96e5c11914aa8727c3f1c318cb882ed2361fb1616314ecd9fa4999f38a169734a7d9e452aa1f235184e1ef8f9e0f60a7142d46f7784e94c8cf54b0d92bac5d3fc5eef4778e7b584aba3b9f2a25914e620a8cb5a14384ed47ae291e20f08a96fe5ac6b50bfb558a6dd90ce6d2b6847a7f7bbd4b65d5e323cf388c3d9626a64633f14955463d1a89e2c8711e28fa972abd5eea59d4119323de59eef13060276a1b3a9ff146fbbd0b10499093f8cd9ebe93)
(br 75
(pk 9 29 0xabc57c4e871c67c521ac5a962938d42542322ec8cde41df91636e5c13bab34be8228b38aa11709ab2ce6f08c13844ee2ed9522a161bc7248fcb6837fcb57e1b6ec7aa32646b1687d559d5cb82355ecd91117ae42c7ec712026f0fd4ac630ebf23c6cffc289f458b9e885c39531d0ec314bab9727c37ef9e1a746078b7e16abdd249776613346d7488996d06ecc1b4bba96d7730e0d2af142a9d45d08a2e1de938ebd9b1d91b0b15068a0241b15899537f2e08adcf850673130d92e8f3f57c45a312fcb947ae5b5a80a495fd535776771bb02de42fdc6fab12d2c4984f6752d9a71657eac36459d5ae7a25dbc4e3bb2b762dc2b4c62b554cde09cd4f47e2db0e846a0e49831dcb6a3419bdfa198f0fdfa924b80989acf94ec213b548a1236141a0306c8d4152dcba1d1a0dcf84fee2deafffb60d5df6d24ffa1c09867cc497043bd33ffc261452aabe5b31a31d72a6157c8a195589c7532a8f0a165d3fe6f654fd7efe039ee135f249de161068c756f13fa709a42e8192ec3477aad1ed51cef73f30b14273bb55faa76b953491ce4555a3dfdfa90be5c2dca6363fa18b9d461b23f9722a480bd4643b9750eff8963f3db3c7ed8e83bfcb)
(br 63
(pk 9 25 0x20fdf280bf47e920dbbaac251b4b98c1aa5d1fb602ded70f7c31f452a0af11aa5cdf46542518b8799e8762aadae4ca098cca2687c2fe519fc6f8b2474a0cc56ec7a77db3e2f7016bb2c2cd2629bca4fed742cf41abc72c653bb547844c6d21b25cdea0a0d2755b2c52ea1ea333e173b92e264f8d95db542d1aaa350d8fc66dda4a9caa4f8cabb53c8afd1342f5487bf35c7e1aeab6d312e8ce37e98e5eda3f657e98c7a1cb3a285df723c7e7731ad626197bc1985cb833ef3e107ae8a2153d3e339bb6f2ec8f3b8fc75a38b088cfd477e611b2feac6585a9d5631b0add3e878d12093f71463a092eaba58b625f7185a96c29ec4af7070ccdf1e37896590a32ab336fcc212bfd703cd4b42ed585d8b4b14b0f5ad6768522298642edb459bd965b8f52e5190f1e3627)
(br 51
(pk 9 40 0x2922d9a75595c2932b5df2a60753da155b1dee338ab07956bb0696c415b4f41aa0a2969ed808cd9fe5c291109becc55cf52cc48320c7ebe885656c21fb0deaa97d5fe9bdc030b0fc6c83e5c696f5fe58675eb2c44f769afac71bf2a41d426abf52d1b414c4354cfa6bd34c6e775426a1b5f955cbafa8decc0dcdef61918cfc63bb199c45d806115f9a86deea85468db586703e0c991ed21172e4a69e39557e279e2463e58db1defaaa2de2cd4afe8462e12aaa157fb342c83626786ef4d37ae58949c5c0ce5b4aa164606f7ec8dbd4609e5daa3d32fd494d4cb621152ca0d2aa4e8d13bc48a314b6d3b4d3e1b2ff2abe2deac9f6f128522a0d324f853d7e7f06bf98429df98464bfcb2d04bbbddea685a8eafe09171141983148f4d419bdaf87a364691a37946a5a5f6fe9627)
(br 219
(pk 8 25 0x984ee5caa17488f584c591a1f57d55eb2b5e23f2db6c5db6cb19cee13af11effb21f56c93b7b9724e415f47b314fac2bfd332eaf11e201a0ae5e44d3b2b20d977b0e7f24ec39502be8ca38b106072ded9fd7ad32444cf86fca817831ef6c489f932a956ea7f683bc48a558ff7f9739b66631d9590724756f28219f0a4cf8f6db27e4ad8d7978732a1e32b85a524eae5cc44c628a831a41eac9f7121db6d420d0509df9b65058385891b6268d1620e48dfbb22a8d163d13b778d57e9fa4269b1bdcc4a5e5483bd876ecfb078dd838debfab36d06f6bd07890a7232be0674dbcd4d50219e16ee7cbd65f2e699b607128a03c58eabc594c422e5c8abf1064e3dc4e7a45d1e0d)
(pk 8 28 0x2321e8286c4cde69a962ec8ac7ecd07789913eda1de3f6f731eaf1573c55e268c1ebd5f9b7164789a82bad91b3e4487cb116aa877b8826dddde09d35eb3d96bf48e5421d55a683bcb7b6fe064fdcb83697104ddd7cc4c25058b976ff6edeca5c934d58de7b3e3fbd42d639f1c1dec8a49e85a649f0199e08cfeec4c873d31c4e197a73e6f5b1fc525d90b8b34e8c8752c522ee457e2d89a8c6ead8ef567a965babe195f9bc4c1e13887abcb20cbb72e8d6460beec834533e2ccba33364e104cc939328752c4c8a6389dfc6a1287488d956267b78e0d))))))
(br 203
(br 119
(pk 8 25 0x23bcba156198ab6c71696f423add5961109055bbc27594b34150222d2c52cbb6214c6c750dbbe0d296afbdf005d58f0ef31075b4ddabe4a1bb2db085bb17e0e111315429ddae4b90ddb57ca5b11977fc4d77d7892fef875076f2fc06ca1b938942992df986b69112c0cdba08bb43426320de3d5f7beb2559d595228f1315244deafaff499a3d57c6eaf542ef4fab130bb0b76ca55c903b421919a57968f6abc53df1269af9af032be02d38f01475b223dd46c435d494eede1183)
(br 103
(br 231
(pk 8 32 0x2ac053bc2e116ab4d8b5d2ad0cfc524b3e1a06cd6ed225a48c033db3c5316c0e137644105dec072d3dd5964fc599f37e79aa3f08eecddb42abdb04e8c0f0efd20ad5e2cf1ec73f148b098b3d036685cb62c51e900d9ab2abc522f3ab76c73f10a969bdcc070b8fc36a459add8e70ff0c91806819ece6c60388583e2a498c85a5c63cf80d162648cb4c7910b4fcf88e71b06da129a50fc63a3c5e5d85e05c531a066a8febe4fa174149f1129e4914de51836db5a7bb1beaf1906ddc25cf6d9ed5f22aac6315bf1cbe287ec662c2dda06934b)
(br 99
(pk 7 23 0x591968f97543efb558ac1466b30ef0157ac445c1a2098ba66f1a67ec754a371bc6cdd8fda7062a8338a7b6eceac7631d436ee2cfa5cbd59b6250718e0e27562a6d929c45339aaeaf150e2a3cef4b36c337e6939afcfc4b4f60741a7cee19cb)
(pk 9 24 0xddc88b89aba818535a39ce2eb1ef96b8a3c77859bc534aa84e60cf4ddf28ebe0b8a9a4f673cb05d377efc798748a4e5e7c645b0663c6c51b9702b35efb550b31318cc327e32c0b7e2a16f1a5118de85930bb226242d163cffe106702a0ebe37a168623c660613bf3088b8f85a5064920f8e42d03312bfaa7731e0d2fd1e4ac7c305c7e9f0fffe3610da59ac3038ba06294faaf05f3dcb9efe3c6833a365b575ef1093e3dbb492467c4ee91669c4f77880fa56739afeacaf8fd256b39afcef4b30cded2cb5fbdf2521debf199ed25465fb78447fb66dc2c52caa45db198fc0560b84f7cdf3ec70dfedf0652315468ac422edbdf5b524c47ec142a9fd51efd1914af8a8427e62eab1c4563065bcd34be5c4a2ad2c2b57e8469f7d5f0d98ca7a56b9548a858999705cc7161d67f2dbb089efd19aa6aa5132a86e525adbbabca794fd50d95fa71314dbb06dc4cba8d0301492d15348a4b51e7b3998c22710d86e550a60daac5c548a19c19064dbb42d1750d9)))
(br 87
(pk 7 24 0x22d78b1f4936c2ce22f3aad603c582f9a5b8a25cfc432633d9741b1dff5507a2baa3faf10a89d5e1834545efa2aaaf1b04b914571ca31b0c968bd0b41e58b58d9c4aaafa1617542371d7760bc0a1ab8ba68b65506c22f9b44a368d9f0628ae39c70d6b3546d84fe5a75630bcd585a7d84b4c7630dad62235d8a4bdad5f38aa10d98b5d711844411e9a46e0dc998e2a5529)
(pk 9 30 0x5dc5968547aac3f612a9dcff88446cfe1d749fcc3631576d85bb3f4f415bc5bc62ffd1e716850d0ab2772fb67fb2b0df368a59525cab8e72e298d1efb8b1e964da1d5beada5bb198f42ea5d7cc5209b6d518cb6bb9bcb6ea0fd570bdf3df331d5bb62654c74b1bb14ed8cd368aa7e81936e554bb2b13eded5923a91522caad6832d0834a5b7a61f9d46c7ff6d656737eabe92cab2cd3770de52adbb493ab1d6b5e2af9554b31f2e379fc825e0aa2c6f613de5afa3ff945d6b6db3ccbe5c7517e29bd255f53c8727264050d3753d9772d9a2d8b1faebef8eb2bc753b8d927bd1e916c461d39cecf216af8e7170bf979b41723fdf42a5c156fe1717485c596afc4de2b976ed5f9b522beb2d1a8a3feb89b522f7e1de9fc42bf6e5d9eabc055dde6dc59fd9ccf6ab6ed86d22e55f788a4877a2c5e2a55ecfbe9ef9d5bc2297af145a44de4b8a42a55f7d0af10498de4546af452bff92e02b3c8f10bb5d7d65ca98432264a4354ac877bfb7f8df6d3b87e7a6301cb4946d788157bfb65e506fa3a9fb32a2e0af2ecf55a3))))
(pk 8 21 0x8e9f1f9dd46f7d0b4a2e8b86c339115d19073a85314e91defc85a3cd546074882e36d2d0a1f4ea2a2396b33353dafcea13508d7234f497235884854cad72d88797d24301319a47aea170fc432104d19dc8363215d43f4b98809369e8990fd8bcbc7d217ea9485bd51e20d289574ee757b32a38d269ae9fa8d4ed7318ced8ea5df0ae91990c2e4baf126bf866a769ab1221511558b2249a7bc734c9775397d70ba4d0db0c7e072dacd1822a325cea62f7c9ac78df46389db195d67c7b77cb))))))
(br 195
(br 157
(br 191
(pk 9 34 0x6f0e90efed439cdea4344f2ad8f9502d6d6fed66bdc1c5214d142d677ab0da1d243c1bac768df7439b2ba70682fb7b2e638c836a980ddbd8eb33e2d0a15aef539b0dba7725d46b669dac03941ab2463f42c322d8d8dd6b55eb3ffc6aae9cd5f25c6f15a581b598741b5b5bca98e77aa27bac7e91246b39c486738b72ebf1b75423618e36630ec6b748d8b877b14221660e15356e8a62da6bf6c5599e83497ed42e910ba68c1d8b3af0a8b794b629dd951fb098a144b8d8b376c5e0d3fed53157dea9fe5c65dcba8d17ee18f4b45f6dac6bae47d17f8be54c373ddf86f6a619bb5d25d4f350ea50e906ef6730a8cbc683676f76baff4cbbbc770f9e19186ea5acf48541b8b246abc6fa2378cbdc8bcf14b975fcda7beff8786f30eeb0f495307badff31f93cd40f3b953bf17fda6a87292acd41c48dba37d74ead73ba8d22c325d6dcb8c62a98c5be96aca16526a8c2a2af2e0aa5cd5db33b82977bf2facaaafdc6c6ee949318dfaac37b92e3194b42d719f914687bf039980e6a773acd7e5ea9f2db972a641)
(br 95
(pk 8 35 0x2f17bbcb649c031b318fdd64bb14ea4683ac9da7f1db92737e394ac6dd7880ea10ea03c788df562f877578df22e5c1b7682a51c8f1d0a49f88cb6ba941adfeab2acf8f9db90463ade99448de5d8a912669558996d3e208b82bc3507083f200f6e29b0cb4a415639995d72e321d9b7a20714d9e93b1c66d748df9a60bcfffc00d685477f90c9877eab19bff063788d14d46fca53e911d28966b2d76388663293a92e16acfe4bfcf33decc720d660e2ff1dd67c5aeb2ff9150ef488dce5bbe87731df96c6c63e5c6fabdef6b)
(pk 9 32 0x31d5f0d9d5eecf5f40fabc5aa3513a9ab8b16dd99f4b20cb61bf4b7eb8daf951b1569175782bd86c7d22c7218d6fcf92916df3076d513d80dab35acd61a8af1690dd9e9f1d8388b6f48aaf14a7d7a85bad06afafc6f55f8e0459bac52071571cf97541ace4bb19165b62953418fcc64bb4913f0ceaabcf6f898e67a2c3ccc1de79bb1669845076b1a43df35f07f16c601d6b48ec998d22dc497b200d7e1b9a4a4eef575aaf2099533d546f4d5f58ee568355e91166866adf97e5201da8ec525b1fb2a4d852abd2285abaf97eb08fd95d235ca45a0c034b8528b25cb3b7a4fa633d6486299d8a5578dced2be8d41a8b1b2cf9a7ea771b0abc3aeb057ca10396c76c33ba8d6b48a620b970eefc668b27b7123a64f8e96cd58b1044c5c6ae97c96a453ea28b518b58ee569f69a4714119bd7e3215f7692e0eb3a89de35060f4daf5619ecedf97bebc5a4f9bf03ccc2eff9beac1d6639f879571aa596f6e35f779b771264dbe78b38b01d6b7445acdf2d26df3d285cbb746dffb26f15)))
(br 137
(pk 8 32 0x5987557eda96f513634d54578a778820f12edb53c38e753d27766f7ccb83d1ecf15179f29a192dca7a304bcfed864afd19372af77a8d8a31b0af14636a28f7b8de8f36859cf951b3c576d78a77a346cc67307a454b7aedcc7ab029f5f5392f46caa7d41edd9ec703cfd918a6f723bb37fc56c81546874376b9ccd4414ba8c5c7fdbc6f31b762a67d1a1d22176bb1d4b5b08fb3fb677385c776b169a80654d789edea6f0b837472da8934db1d6e8838a51b6c2eb599820c393)
(br 152
(br 175
(pk 9 35 0x60962f80c3744f2cd27a2cc4756be89b3c07807b62689ea0df848e2c4d018ec22873ac9b56f922d0c4c74018a83abf7b01ddb079cc06267b0dc2b5793e0dc2a875f80cbc3b114598aa7c8bd53ae3e916e2575536abf3ff9f78803209ae4ca2d13e89d6af8bcb3cd98a61d89316264c6cdab3118ed0ed4abbe8c478e6ecf9ab93dcad13c623432ac5546208390e6a8b2a76701c1e01a89671e2fc3a02d48f59ace478553eb3ac8ecb35e2867b51178830b2d8f663fc90bdd8965b6ac7b7c9cc5322b35643c12fe45366b4e4f1de88821d2ad65f2859bd0eddd5e0ad18e6f91dc84f629844b6d1b4f6ca330b79d9f24bb344fa41dd049f6d99a76858383ab31bd3fff3890c2129863072f2c8ef99b6716f486b2731eeca086e8fa6220a5fb257ece659988dbf611438e91196d3e85aced4e2262f49eae90d7d108a607b683b6117a7d5f37b15b66303845a9a0d14fac2f31e7d5f09c01ed8b6762f8afb5259b6972be9f09d7793e93a1dbc2ff3adb611dffc8eb8b0dc118d499e83442be9a0d25d9edfb6db481e8ca09cc0e2a1f)
(br 169
(pk 8 25 0x23415e6977f937874db20a77c49fe48add3b082c7071f2e6d4db910c7f9ed2e927830b739058daa1da5c93e290f83419edcef368aade455e22a46bb5eef5f5bac1a9b5789bc0e1da30c460f1603854c23104033bb4b776c3c02373876e8ba8b082db5f4efda9a3439546afa6237bbd13cdebc43a916bad619e95581c523721c66734183c371176d17441ed56021b51eddb6201e1c071526156d2b0fdb46a969136d27518aaf10e811dad166f1303ffc432466235ac1f30e14e229b75412ad8fa4abb738c7dd6a2a60f7b20f6c6a53778a34deb5b750e0e31639f3ba8d5075c55eeda4f61d07c6d20cf929488ed8e1b51650454bc43e87eb3e46307446a1d3e28507c982a41abe0e3392eb73b0b28d89c45f698f6b4da87cf)
(pk 9 40 0x6dc02beacbfc69b214a3e4789f1cd252bdd0bfffe7334adba1b63a2978882a30d932032ca6560db4b78031a68faafab2aca5ba89eff86d6183c2304e34aa10f6a9edd9a346cc62f00ce6bc4419426ec8f00eacf6372c84e7b298d3b709dff14c7608c13a3e73495187c1ed1f1671ea30ddba6a360f7ff3c543a17ed61d80cc6be9530a8e76bb1dbb4961b75f39ed09c58352848f9cc8a9b5eef1045ec788a42707803abdb12c30d5359ab2bff28d3198ede0faf1678749a2f5ae960376af95f4b3948d98e8f8370f7fcc4e663eeac8df4bed06cd68829219a84f5604f561e1ba160fb759e07905daa2730731cdbd902fe7b6fe4cf6ac78bb44b0dc6c6f1382bbb219cd259ab66786e916298c86db2d75081ce2209985187b4ad15e4b8be43311954deff8a953678068598a44b60f8a6dd5109428f6deacab1d6a93d9a8583edd59c918fda4487b6b59cc671601b8747a2c571c7f8d58d7fe4894d0b12d9a691b4ab0744f19bb5443ab593)))
(br 162
(br 161
(pk 7 21 0xdbc698daa6387afa834fb4d6b30e51364b9463f4d5f8ab478be4d136cad49731ed2c888ed457718dbc6dddac6ca4d3ba8d7d25da676519aacf0385f1ded3b57e972fd34a3c22fda7dab3a8bdf345bea17e042317fffcab62769fed80e55df8542e47610b3c346b227)
(br 169
(pk 7 22 0xf909e511755a41e4d32320bb8fee1c63db07b504cbb92e21f903eac4eda2dceeab0ead6071b9b6d32f03c4fc266fa36136c836a1b81d9e9df13ff9a4d3209b6c76f21e6d5e23b6783d462b46858e766b1cf6ab26bfe1541b3c0e262f49d0e3f25cdf9531d1aa70e98ef93b96b75a476298109b4d13d91ec7cd088a28b94f9c2a31387bdb7cb1)
(pk 9 34 0x36cc36a3e340ff1caa9deaeb95c6aaf13537b710a7d0663ee8ab368c75520b19b7771dc6355b7ea8454be98ee1c4b9bd849b1276355e1e12b7674625c7e2082c1b7d503c3fc83e3b51bdd672cc6ed18dc5e3782da60fdb1dc0f55ca277c3ffc4b81fa38ed85bac603e8e8f00d2ea355171bc6dc1abe2647468ef6eca2703d8e132c61b41f6e83c236990e43fca5dee22bb8d34ba0cfc5e22ffcb23710eef944b89cb3aa222d859b60f0e7db8b35a1ba77bd50b114ecb61751e9097246ae9aa5565f97ab49a80c38771a6df2ac7882b285ef83d1f49fb58be9b4d2372fbff3e4b30dc01598c9db1e7cfb837234070ef18fd4edd27c8a859b78561ced43dac1bcda7c966290ddef6c1ea47cee8592e191bacdeeed4dab5a9f6da51f461a7777bdca56a8545b7f9690e8fd8bf3bc7b1abb6a3639660307a77b121c76c234e4f3ea331173b415a843a506bdf175995aaf2371e25b17cc42effc631b85dd318e7c1bca12a14f8bb1ddf41b87b1c3dcfdaca851f4c45f357b8756b55e23673c4b)))
(br 97
(pk 6 23 0x59296767173ea7228f70f165ac338a8bd586fa191046659268348afcd52f1fc5d8c8b1397f948b26c9ad2a3)
(br 112
(br 199
(pk 4 6 0xfe5ad33650e070c93)
(br 160
(pk 5 19 0x12ec36ab4cf7f914a444f1cb38f897434ef8e70da4f92f16335f8ed46f5)
(br 179
(pk 5 16 0x1eeff543ea207d1d8f90f860725c5d8cd46291d87f31d554b0fedb6e8b)
(pk 9 29 0x38a7aed8a2aa29de1d1fefc1e5f9e5854ef53b5ff765597691156aa5d1b6a76283c5916ddadb95074157f9f2dabf210bfd56183e1561dda891f7432f27d302b1ad3dff569f6688255b783d6b6dc85aec7f8b2be4281b0c8ebf6ea5c6a0754ca6c8b1b48b01d1b562ac2b5d922d6c6f156ed6fd55f8a58643edc79d30fed30f43d92fed62096cbc43b78821d0541f0eaaa89db1645c68412f2d9b7438854fbf2ff4c7fc221554b37cb76a084585a65b4fa9f65ea7e12ef90ea3ebd56b48edd7e87332c8b2471512d57a45070e07f0caecda0aa52bf7bbd5861bdf43a9b53bd07563fd11563b5553648d6775aaf2a65b516ea445e87418820aa778bc91acec366b366abca9b77543bb71980e332cc970aaacfe2fc599a6adfa2ed6154ed578a449cbe0f122c5bb3104661565449d55d9d95adffa3262ba2f0aa89f6fe6db6e3a711878b2ff2753dea2f832f6b8b6dc2abeb0dba5a938a522a0a830e932cb6e7659ffafe966aa4f510781c17fc8a5415e2911043a1ba8898760ed341df85e6298f56aa9de7f15156c90a6a7fe563fe130cbed5a38db9fa58db8ddb859dfead8643fc91dda13aea5c876db6ea2b24bdac1551abcbf337b))))
(pk 7 26 0x5f452a7ed2889cb716abd06dea782bd834653fdfa8241a6bbbb31045f89ffe379fc6fdd2ce1cbf7b111999ba3bd58a85c3b41d92ffdf2fc6fab69512959bb6d2dbacd27388214a0c75642e33af9167fd504ff245fb97e97)))))))
(br 189
(br 167
(br 213
(pk 9 26 0x2562a8b97c503b4ac4baa7745895bd5f511f6b4073f1f71e1e8791de633bbfb21d771c44639bdb9707a8aba430b8bf278c7924a126bd8eefb31eca8c5dbf87a3dc3a50a4f51398bea30ba3dcb9fcca7f51abb175fdd7f6e288dcee2f8ff9dd94af3ec788959e8976d5f07ecf7487a2e657b05f8ba30de9aaf8f5ff2ec37a6a4f6ba3cc48aa334edb2fa8defe030c5464ba55755fbc49272e49eee73d3106f85647fc6e7e0f4a573e031bc373fac83cf6c718892ecd3caa37f79e260af9fe16265d344f49e7751a8217483578031fb5c2e7b59653b932b830ed1b93e0761e153a4b54a205b74592e2575354eac62ddddbdfdacb29d8dea31a7970132d198c1eb27525c14c1e3c273b2893e533e2dd19088b9f1cabd0ca2c7173751ec703cff6c852c9d41e0c075103ea4f3e2dd3b90c5f2cdecdbc58d93ecac527dfd9e03c58960cb2221fd7c7f5a6afe98a3fd328969e913dbcb23627da6fe4a1b419bc83f51ebd8756f7a90696495786dae59abf460ff97491ea8d788dc7f2287a95dca3270b)
(br 208
(br 186
(pk 7 24 0xa30aa4f39d9dde248dbcb92c2db766cc36b3c13247e5aa0a8b4a231a87995230e74b86daa113b8c42a273df7aff06c4e23911a5219dcfe2e36e018b84e0f3ba4f35b38956d24d198aa568344f7fd41516f2be1725c270275)
(br 240
(pk 8 25 0x21777c3601f406162984e9df5754121639d46360e28c1e06255a42cb7d4e62187ee88c873806d23cc2d413a9dc05bc29930531fa8d1a461da16c330cf377c05416a09b61d36a355e2114ce65aa2a092303e94ac22c24a819031a9cf67cf10b177f0e713619a806ae96b3cff8e3483888d673c9cc9709cd4544519dfccb030550cd38651f506c971f90deac337b549193057fb115dc93da50b518edcbb29bd8404ee95ec0813b2838a456142b5c7e628b0a967a3148878635260dda5d4c635139034ba1c9b60cc70e76a377ad7fdae37c2c91c4f2d6c71a89c976141e57f621706db773d)
(br 231
(pk 8 23 0x76412081c4c07131b7a9ce1cea5613af9681ba3d225abc264a5a919968a8234d3709843b1b1383f746b5e0a5961505a4367718ea9d4049f9251d7fdf0ed94ae1ce88c22752f36c0ecf50545a4630289b84274901089d5bc152549e6517c73b0d1185f7709dfdbd5ec7b3483e3814d6b7532f56949ef7794784776a98c97c711f6c63e989c4a862d5ac13e3838a74d09b00e91370db9d4613a1d2513c4d028549731b550a753bb79e82a9f1d9bc772ecee723abe89e1bb6c4b7f)
(pk 9 30 0x1969c50896ef5fe4b84e7729d06e5c985425c6d0b59ebe5741bd20e42c8524074340dae0a8fdee8b9cc92d39188b12070149079dd279cc86d2dbc711dba49b381d28416a76603892f24f238d4e5c6c1123d9153b95791d8c15d706fd4472980eaf90d278b884ea6b8101c64f559d28d60635dd01ca31b1a94c97488b0714c8e293a98cee02dd3513c739c1ff2e51edc76c54580f458e4a92755058405bc06d8c043fd285837b2c8cded3519ce61921da8d358f9e079a6d6c78911b5ceaa27bbf42dbb3cf7eaf0544c91bd5ae4b0978e4af6516dd0b105650357d16b451476dc4d829178e23ed83b20b6e1c520bb20c18ae2a23b6fcbb3c685a8ec8fb6c528321b050c9233aa4f3d803cf2ce9544970f14784996dac9ccf6436a81c9749e7569b599e470150615596b87ee8c94978589a19c029b6e744f3b89978ffd24d2a566102985d427062dcfa44f9709e84e5c07546ad56310d2ede7a1d8fc4b7f))))
(br 198
(br 186
(pk 6 21 0x35c52bf9e62a3b23179cbb54ec360b888bc6c89ceed723fb9d16c14c51736e47f3665de3ba461390d5f5128a162a1b67d181bd97f0ecfe044a139fc35e5c55bceac7)
(br 249
(pk 8 23 0x39d1676730100d254115618b14b6e77246bbecd9806d70dd18643f14b4ad0e72d8582b82a887629088bd8a5052ec14c6d50450b3f216673ba5128968cd45f4709b4809290b9ede0ab4bf83602d72575178b236af77afadb239883dfdb6e3289b5218a6d6c14476f055cc15a2d214b0525deef2230a89a16b26f694a0a97c77656dbfbd8db7bc733daaca4b90d6b2b86ab33e4325c11a2312ed8eb0625bc4758b36eb5949064c29153d)
(pk 9 28 0x1da94b43f0c8f6dce208943db73a5c2f8f5b717169d88f442935151d9e3e918f6e7261ec96dceea6de48bc6af1cf9ea31a8bea2cf518d52e67d7d0b0a464628e23853675a1aa3b3f6e51979465a4763ff61484bb4e6a34917bb8a35a4a156972e612f6a930bc7a1575d72975150a73c99349f83dd2370f4be3ab4a68f68625c84d0b98d6af1efd4321e98e88273bc583721930528e1759189914568c151ec18de633a914ec0d8a9d5458e11312f054157514806afb092326b1cc5b751920a865443f7b73172e1b89b48b985416a98e4c92ea4b94f4735616418ca50f4eee5c2ed1a06831d86c83453131ad028d42712baa16298110bb54b8bedbabe260995fabd5d6ac1441314ce4af778fd9ef97c118fc530b8a99f44a3191b77738db89088f4a51c1b8235a6dc220ab191c3213a8cb46c6793690898dabfdd92c8971b9dcc7d2a36d89bf8b48e4a132d0daefa23056be7311c644da251e92162d23d1dac6939c944e518544dfc0572948534a25c36dc152662e97b093ca6d6db87edb899cf8e1ecbeea4fb6c5f238ecc7cf36f16bc48663b3dd44c2a7b7d)))
(br 188
(pk 8 25 0x5dcba8cfc8a2debed717f4abec714c1e1254f1436ace2471e1f85d57a0ce6f505d0b15db98c3ce9020abb95f02070df1c5f4f9dc1e193995f152461b5670546cc7828c7f503a39065bbd4c6c73ba1648c3247479cd67290ee2f247b10b1512863de7877d220ad1ddd403abaf7861ec91b3dae54c7fa4e693c2a6f2387e9a0ad1ace5951fa8f78639b28da026577318deea433d)
(br 203
(pk 9 26 0x1296b1d898a546d4a3152be1b3f0be16015467b3b9ca3776f12ace7b3b9d55fd70079e253de386a8db4a48a92300d8e3d054a6770411339c368f4866a8c9233b8a63b4a218647bd2219ecfdf455ec76a1d97a8d7d1eb0eef87e6a3d5a170d4d27a94d46d25c9dde06d6aff13a95323e858a95fcd9b052ca820a9e8671b1792342d6766cd82d74752543349f9a1191addf0d4a62f42c25829a4be47c3626bbe435a32aef9d475c508b53df4b9dd0b6a8fd5fd7095a96e38944cf88f56769218bef625d0b1ae960aaeabe2fb6eb3864362e35616d95323e1914e0621abad27e229aef9a67d674934bda065a638f676d429f3e1508d96d8a6018b83abfcae80ecf0884b1c9493dec531490aead43b00d855f1363a83862c9ce7b5df01818d41b378144f53854f208c530b89781abbb6612e2ec145f6dd677f6aeaef86df1094f7efa64ae908077b6dc5f44f59c362137856162160e322577128f7ec81d9e1b6a0a9952ebbfb3bd18035a0a56906c2d42236aea26171a90c533a885b70b8a9b74b98632fecf417a56386c6f42c32aeea9f8d989465c75745324625e4f173973b17abe10cbc54a3fec26de1da4813b81108c298b8d826d569179e758f)
(pk 6 19 0x631e814073f3dbdf63b782b9463b5af90b1b2ca3a15ae1ce178f0f69c3ff53f87a02ee1f9dcfec2b3a442ebe853af5d94ee63a3))))))
(br 175
(pk 9 27 0x34d64764b99a1bb52180676a0b1c663ddff3b69217c9e22c2cd38453067777b57c4dbb62235073771e354ba883b6ac713965c42f6f750cc637daba23fc8ecde7ce14918f7652c7485e53080cf63f355dc8d1bf4997e4dde1493dac874c47f6d0bb75467c1fa7c4119b371d687677378118c76319f1903f463d83e2a6dc25f6e1b441c7695843db55e1b44b446d2070b8ccee267509bb636dee964b867db98f579ab24b2bb26ec6d0fc966d999d4ee0dcc8f6cec76e3b6cba263a638bb5917476a5b5cea6a2089c6957b4b5c97a3305311aafa373aaaf51898ece6a5e78d227dd30b3537899d46e8d55e2094c622f1c45f8a616a3120b5c5d866ea4b89984ec357709c0e507eb3ba773a9c66a36528f0a06f50c67c4b19b542cee268e6dc1b80a5c5417a2331ccbb64b9c4db337b32b6cfcff80c69d0566349f4727c5c2ed181772e38067512eaf36d579d5bc2e9dc82262d98823d93651f9d891b1cd593ce247a581dde17155987e6a89b192e1382792859ffa30078a3151e53766f31ba8971a76cba6da233313595d63f51b3c453785546373b082263b2173e9685d254615770fa5)
(br 157
(br 191
(pk 9 29 0x7c8b3cf1b732b4b63a16f548dff3e4be7114e2c474b98fae75250b751a71653e475458e6eb6e52b2cce229c5ad60f134a4eb6721de3f7a11662474b43a7d8e865117116b314b343aa2c540c1ed73aa96d090e820de4ba46b36ed453e17190df4b731c70ccd7c8cbd75255f3371ce61761838972088e87332886fdb8d8a84bc2c138a639d9e85a8c0cd183e8275dd0ec36041b42c5d037a90ca5fc946413091c361763374975398c0e02dec500fa6742cf94bb15eac3d51bb4da82652090c9aee940eb5546deca4bad677007b4ee456392e15311e4b79f519a6627ec20b43b141ffbcb82d8af7c05841e7affc05c298b2a82914cf870a6ee76a53168cca972962b7d0094e3627134cb8b703bd8ec5314ef4b0ad132ba11829dc8d3795f3da61ba69ab8f152c94391b14741a2ad0928cbedc13e519c8895d48ef07be4367d84ea325c2e332fa2ad0d7c6dc6f4d59a8cf88534ab58820f148cda12b98c2cd5217467709c87afebe9135ff32e2da65da185a8b358a518b318943efe3b783666f038deaff1ff6fd2a26376c3bc52b37b8ad62520b3e6d)
(br 199
(pk 7 18 0x47c50dacd8e7335078643f491cf49a897dd4fa502bff260cd7d4b10e9437aa0d9ab16c612e958e9f6e9040d89e8847a2c762882b390cd5030731c5309d22a589a1d4474ca4a6352c41136977)
(br 119
(pk 7 20 0xc754c6d477a77864767b37855a7e58663c3bd4114c3a1745071f069835a96d6f3e6bede9de7b1300c6648ca6c30558aa714b898a6a366253b32b492e365f52c5319a57a4a06dd90dbac30d99c68836d232638e87a1c75e96dd64fd87a353bcde8778542615c3099da1c3a4d52d28516b463d9d410e8398a8b47)
(br 118
(pk 2 1 0x2821b)
(br 63
(pk 4 13 0xea0c3d16077686edda96754898d94df6b)
(pk 9 26 0x9daec92a828235e2cf458540f43876875112b52f3c2ac69131cd5355fdb3da5ef9fd9dc6b142920a4596d61d0ba450e8230aa4499b2b33f4c4af06a7c3b1341b35bc294d19ac757c5b56b50e9c43c0f6f16a69a41c8e07b1c6c5976809dade761dcf34c0f29580a12b4512ecb8998d1bd3407b62ca0a342a8310add80ac7ed8363a8a3415eeb5ac1a175291d842ade57ed60d9de22086c13873f9121cb686d5f3e2757bed56f63882033e5049453b0cec04f2505694e17edfa15036df3eb6ea8a6c1bb3ea9aa8e2919a0d23282eaa58cfa6e1d444163db80f228cc0e6a5a0ae9b576e470ee840a4f926c764b3063b0dd22caf7dda6f570b75910415e4bb2bdcee56f5148576e65caf4615ff64e2596331cdd9a4364bb742d247e710ec2a97b21e08c65d326abb498079484ceec82320811ca11f378c884187348825a942a5abed50da1e7c6532e20a50ede8c0deca2d46ae4d21ca5602b4ac2ac2d0b7cda2fa46d90fde296d0dbadbcb34122e77965322d0db1c948b914da4ba9659a0b181e5f62d647ef4cbeacd187615e00cded3830c6d4cf1b23a8997518a88ded6382bd069a131d036df3e42c67a100f478d920846e7df61f6f95))))))
(br 161
(br 172
(pk 9 33 0x1322b2323806d2b091ef9144874763ef4c7e7bec524634601d3652e82d08124ec88ab226a5bfe631ac14a6c20e1645b2294da147efd36a567fc41e2c20951e99bc3d7885f43c16dd8cd95f637afafc4ddd058a1292dd80b5499f61b0898c9717f9dd94118c633e466f5e39e37d2c7606cd762fbf654b5e3b7317421d1ef89b3d4ad7d60a8563874b3505a15e322090187e1fea9bceeca4b848ec3a59a5c6dac49f7c97389bac5bb3769b52c044e023a6a30f6463f6d0827264bb29ff152c1e2e23dfe638050b236820f611f9f2c546011b48cc7b634ac3ce6dd2c839ba27218a6c8c139c6cedb1518bef98a133f25c0f33b112fa67bfb700c1debbecc5d512e3631088124f08b542692214b806d2b0460f3f15f595188969b1db71de53b84cd9631ef937fc258f8461124b8086d94b26efd53b8b6897fcb71da4e99a71a83450924d1d0b48806d56959cc97318e715167df2917)
(br 202
(pk 6 24 0x1b26d9c4da5b34b3b119f21bd2b06e3dbfd641e09923f9be862eb4541098b8b33a8abd41bfec530c9cc261537a8b6ceaa09cda12cd4b25d8c173335027e5411307)
(pk 9 30 0x19a2a1f4a138a4f6ea8eca388f22730ce0e4bbb4668f0ea8b4ac6a1e09cf02f8bb3d9ab2b4a138a3ace93dba736851e1d07eddb626d940ba26c663fbe13b21362af8951acadbfc656ff51988c9f6b6d6751f904a6826bb54f3ba4f04645a32fa1f1231823ab6413443a0f02365a8d56964eceddb004150bbf58f157c4def876cea8b716e65c778f19cc7b34eb2b418ef3ea224457bf36877d5f779efa68df828c6c402d335518ed7d55e97048c68f289a6222a95ed863a6c014cb9dc037bf4e31afa0d3e0545e3c4877656dfedb34ae89bcbef697fe418fe6f14fa0cbc54626d6708d904e5476dfedb01eb68838d80ff0bb3a36a81c046d7a926a99d4b0fdaa976b822db1981d4b614186d452d191817737b17fe1ab6ec8cd3c7f909d925c5f098a8cbad39864aed2c66270e712e1231448975f71d1a574fb2a4d0d49d916ccee925746a47ef8031104aaf630986ef2625919efa46d0b78972dd8a6f2bffcc500d24366fc20be377fbec35d0a89c52d062f95c4e0f0aeff056be3bb1e89672cec5f7cc6c2a2772be118576fe54175)))
(br 181
(pk 8 22 0x28e162f844b6d0e38c4f0892e4fbb808ea26de1d4826f0955ebc522b38dcbc4a6efadbcf03c8a1713802e2dd07c2f652abe6aa2295b057c8ee6f2be3712e976c7e17db741ace3f1493397872445ce5dbb1ef085e167cd93e4c326271d439c99eda8ea03d2048769727f54dd07f150e139bcc5e5ce5f6c2220a16774aa28e1d6a5a3b082e0f8e700ce2d5122f43b6cdba970a0267bb9f2ea49e0e95fd9aa8b185e3a946e5d971272e1151870bc11e4625428dc125f76f3c75679670bedc4b2620c3c858ba6d17806c14c66dc98bc44a2947444b0dc0a6dc8aa3252186d0dc1e0837d08c2e25c788a6dd46fa270fc0f09d459e11f9197db4293e2e1768cd7fe25ceaa30bd8c2fe0aecc3712d4475d24a5ac8cdb9b73b3567ca56c154e766c79e5388d91b)
(br 112
(pk 7 18 0x13e4baaf0fa77808746e772ce250e3b14adbd292339709356d91d5f282323b5a27c3f6ecb23a373ba517c4bf2af8eef104bfccf9d428366d70a504fd5f5194d9d991aaf4885f08c52f5136da8f6e27e9b12366dc4a62fedf37d60a0913c7098bfea134b896960919518db8d93e50467c77fed76678964320772e736ed1)
(pk 9 37 0x1d4088d66d7cb14c43a628769b267551a5e24da9c1b11512d1788dd3bf4cf9ae5d997b58be4d27e965ac9abe5acc14373ea58bedd8a6570ebad9314eb8433b78119f02647cb803141b65c46d72dd0e4f894e5c5f9fb38a6280b3693bc9b0503ae5f546cc56155ea29dec154b292164a040ce2b54375f0c5b2d30edad899706c2ed91106ede2466bdf0d92e1bbfb37df644594a6f0d9d8079c714fb14a506f220196452bea47230fdecb2ecc246c2fb17971aad1652e02898ee167669b44c768e768ec093e3b0dd7c2964fb5cb805cbb2a08d6b1b84c3e06f97c1ac2de596462287db85d438dbfbe25dc1b09f405f2dea5a4a68dd848dc36f92566577d6b9f38bcb89912e3bc4606d8ede856547b5437a6f2e11c8c4f11b53b0a8293dbaf56656a2d23f6916bb2a4a8d3db154ad368d74d0449584abe767cb894972ec85eed2536a1d890ef3b92e2ec3704659dedbb7527c75a58973bb152866d612e9a08ccb8a5995b4dae756562bdf60a575acee0252b3bdb0de9de0f3bb2b4e544c5fa3)))))))
(br 167
(br 213
(pk 9 26 0x47a16bf4a02c757ceac26ed9d643667c4536dc36ab5128bd8f45f2a6479baf6172a6917f6260dc27bb6717c17f76896749460df9706f84f7574ceca4a7b07837d37f66f5f98cfc12ba28f07b0572e51479d95d519f927d30331e88c8fdb82ef6133ddf84ece3d8fd47ee47e38de7855c7df8f5eeafb0aca8c1833b605f59bdd65ae0f7f64c8ef3e2e5c1e1b5fd8daac1b0942d77dcb8a31b4897d5783e887aaed426948bd4a64efd50a6948614d508bee659d3e8f5449f5739f67307b3f1cc73786f6e28e470cd2636ab0da77e5df8f5a1bce6fedecb51e5ac6efd5749df1b1be8d50946b59efdcc7288db3668186d5398c050b190653e5f18edf240e7d236d0929d8b3314b27fa5cad8e935f1ec235642d8e2f9ccf65a860238fba5a6236d9abaa372e7a510f485e9b4e398e3749558f75d09c37d763d477e3ecdb307b746e7b72e09eba59837463d2165f26045475084e631355b423d251707)
(br 208
(br 186
(pk 7 26 0x2b8b2af468741b147faf64afdb57b465926cb6a233df575143b54b22e4942d2e2413ee51e990b6a8d9dc2251e46490789cbbe0f938a86c813970781e04ec57e8d677fdd9a1c976ab6d414186cc53f28e16138772728e4a8a2c222169b782a6aea357b)
(br 222
(pk 6 14 0x1369cf1685e8946d4860a64d284d444e62e384cf4739ec2986d032ada90cb222d505d2ed08a9a546d6db)
(br 240
(pk 6 13 0xf5fdabe5ed4530c8e75184d2b1c157b6db51ce07bda16299cc4cd38ea235699e85c1ca32d1ce7bcf007d365030e60f0b72e26633f)
(pk 9 27 0x2ce0e365e08c4b60ab380693c91b1d57b6c3cd25f684a3164e70fcf2afd493c270b4a03c1dec83911e83608d6740c7e87e9398f40321b74f62a1fa9b2aece634734201864e62e37455a4ab42d0ed58e0ad10c873fa906767b55e23a8b4e79ba7b4a13777b95d14d5792367bb5ea4b928658fa61ba2b67048c8b84b8a81d44f46b9303b05678fcea6791deaeb5150b86415d2ab34d1289071627250981f1c6bff6f6af7887eb2abc5b676ebfb11fd45f494185f3b1e8a668547b66ea3e131901f49b647d5789693d8ad22e23a536c446d9ee382ee67f6f675b598a1255b1e9d0b1d8fcc2ab504f7a463b1933b98f2485a829731439cfc9b34c77aa3508b09ec91a8885676975308ea119ec5dcf054b40f1cf5605bcd215c2b788ed5f63b4d56699e8382af8aaf2466eb1ece639eed6046261fe39ed9e48dbcdd0d97c27ea0fe163b55e93c9191c93e8d280edd1901c3c03ee81e2a5300e3d652507b1c869de4d578a6b491046abc918980eb9c1ec71eaac2ae63d5ffc2025de011b679ec2ab27531d13b343aaf28c231ce01d2570e77b34d580e1fb77d))))
(br 198
(br 186
(pk 7 27 0x28c9564862f53ab8a3bc46dfa92836db14084b7a72cbd4f2936d2c9361b2baf68cd27e87123549ffbdc3f05d2e3b2bbdf544be4611638ae270af65d4596a806f7ca3e5db6837fd5e4e1d45f46af8eb25aa3b516f3b885d9646ca3ad39ddaa92493f48b1c77a60e73b0884e04d7bf)
(br 222
(pk 6 17 0x24f14c29bdbfb219f1515df6dc6df3dcc11b0c3b85522858a15042e9de7e2434a42c65b669516a0ded63d)
(br 231
(pk 8 25 0x164f6078ef5765496abfe477b79aa5ea794accb4e379d8dfb6590a879dc071fe990b238882f8a91cb46c4bad6cf079ee7ff836b5a648c03639bcee8fafc7b2ce28be1b844b74fbdc2a06e2f98ade5ba6854230230f28f2840f2a166fa308daf080fd546561b9ddb62697ec532d277e8b4bdc32b204d50db1db6470540efedeaf65a62b1c9883439d2351acea2c614c0728378a88aace1b8f73ef72f14a2ca5b58b38353eabc3c9fffba9644388e9a2c11abce663aff6c075b88fae752fe89efef88e15859a6735a459d899a61ee5d5f3d)
(br 249
(pk 8 20 0x49e3539c1d9e771aa230d80eb5eedb298bf27a160efecee13d25df136a1b2bede7c42eed8d75b0a1dcbbcfa3638b4d5eef53bd12c81d7ed517d9e4efa28e698e701da9dc8ef563d741b23847c232f48a49a8eca5635a8417848fc6e2f8bfefd8e0e73fd0a1fc5445403dfb1f2a3e2f8c7446709c576a23f6b27c3cde2a261b4a5639c91aaf6b9f14579dc5f736dd9e039872855b668af4a131b3281ffb3fb477b10c7f7a1152ba4b9cd828a62fb6eb583b6c47a203a3e48d7caed196b01ebb7e2fda9331d4422b4854f98e1557b2b247973d)
(pk 9 24 0x62e2839bcc693afc7665756b80804eba41517d901da9f11ae84d719343b60ff48d8abd5d176da39b70391c36026788a484f4425ca667a562bdc73b54e681a16a25f81e944c2769077f6d76dc26076a0bbe23992e8413a3bd85f5a28c2c65f73e2a2d435c20723ea21757d0b1536eb442ece78b5651cca679364de5cca75bf6d922859a8eb7e55e05679ae033b9f10f0ee3bc1adb176ed57d4e9b475b59795f03f28d8eac642cd261c5d7536eb35ca86c9ab49f1a72c936597bf033df6bb4ffb29c6cc2c67700b957a61595709c494e4d28276c1a81b7d18d47399fea1ba2dfd865673a8d76e01e38d50a8220fa6343a6eaa334d2e04eed2564703a0d3e87ca3b80f3bd34c7265fb6cb4976a98e4c29ba8c74475655df2d175aa4bb4a8b6c2e0e2be7e5a9a7ba4f06ae0d44e3f61cae5d650e7bc1a9d3e63ff86b07792e92db03a4ed304e2ae5d467ffb49a57ec8ef3e5e3ee3bb2b3d)))))
(pk 9 23 0x1da2f57cef56f734cde7762b3c8e2f4d1368c7e7b82ebc537093be4985a6571dc09e8b6d64186ce5cfc222b89c5e62a8e4e3b3ba48d40e5349a8544c8e2f2ba4d91bc0eb3a7deea751845aeaf95d85956b679dc073d7513be29b6cc29b6fa49b5bc54864d239fa0e0bdadfdbd8ee6ac653bddae49652ef4fe12efe29462759d8f8f6debf319dc26040db5695f9dc690702abeac2efbbe8e3d98c2f6b1576405247eb47bd972e03d5afc7e733dc7891a9670d90b5f91e0e6a7c68c046fd508cc1b9ec724fc7b3e180b1f150dc36a77c48ca6575ccb3c921622db0ec95a8d58fafa7303aaf678d58db6c7011fdf9cea22c9032f48d195fd269fd1477e2782bfed0b557d01d2ad36c0725c30d96a3cd5467c09b514d290b36cdab483b3ccf48c8f1b23ffb517b1ed1e6dd196bb9644ca2916a4b9d507789446c97136d523e2be186d1ab5682629dc73884ded5d262abf67357fb06d5330dcc633f30e9e2a7b6d8bc5aa5b8e70ddd42725d8e57748eb8a36ed58ec65f5680362f2ea20f5623e6993c918066a9114aefc81df4c294f6db3d0f))))
(br 179
(br 103
(pk 9 27 0x982fee92bf1eedd9bc5da3467439353d7aedffa8da6db28ced373df5834cd99f209b1de292a376b4e6d07986fac1a6f0284e3c278e4d6b826628098d4bf90466298f0686e7be63dd8c60e699bd25eefa124ba8b02630e9eea130a68cc2e66ce8c1b8986da56c569b06a8db736f11837b716e288d8a8169f3ca480a9b7b8449453646adc1ed2b0a850b19bfde4fb016949a713f5089c2d036b897762d53a9e05a16dd895a4adad7690125c202a374e818151bafd19160551d29c714af82ac631b8a168bdb88ea581c66628bbd82ed841eeb6ba525c37efd916d13602b7aeef42f49556776929f657b8b3a7142a03a527c94b736c06970c52553fbe02938ea3009da4d015451fbb6f42f74a3eb09b71529f8a9a8a3d6d7c8fdba47d91171ba1be905d27559404d2deeb1fd7c5f550b6d0b66d9dfda8969ec374702fd83c599f2dc7546a2cac263b78434ef71b3050a98296e03c2cdea3d24467bf1a4fb9bd54b1bc36b5ae0aa50bbd66a9fbdf6e57c4b858f97)
(br 95
(pk 7 18 0x88086926bf0768f8d811f844c2949f1bc02930eb77b1cc7e2363beb7604676513709fd934067c665732ba8ddea569df6d4da0ea7e4e251f205c8c057ed29de5f7ddafb736e2b9d8cec77f652bb24ef0eafc1b1d92e636f6dc1ddf508593b0eddd97236a10eb6d3e0101a445c1d646bea7782adfff)
(pk 9 26 0x27d2ec50883e36d8fe48b0242b5fedfe08998c7bb4924f469128c95ec571bb4d919d431d4262e46d7323a303611c595082345947d675713235193488eafc6307eb3193bb4c97576a31359711f3f24c57b5fa2c05bc1e23f6ca237078946fd21b46be4478edbf6e7fe8f970eb93974a3ffb4d8c1109bcb95d1a63dbc8c6d8edf2f7d4b3e7052a8de5db17972fcdec65706e95a6250f5e37d1d4d21be5cf51f9ec946e0f89475a79b32f15b75c6196eeb6f7c929efc5b4c976b9cb86c66d33d9292fb701d8c092702f682b89a63f7458bb4cf77b4882e360165c1b8f4951afffe75015b70ba1f3683f4a7312b752ef90a80837470fdf27cc78be3662ba991d7c151cd2b18e68df70fdcbad11f828ea2c0dbfecba4f199cd5f6991c1b0761a9632e970aa161d13ebdd4b269f478cce623e2a0de90c86d42ea1337141d11037b70e81d4b7b26d6957c5da2c37ef8365423a62ffc8fcb8b865cbb09c5865a41b4b85df2e750eb23a3b272e323631372f7dc7)))
(br 169
(br 191
(pk 8 26 0x1e9fd9bc029a54f1d06638d84c3c079ec296d52b0f56bd72da11cf6fac22641178abdad2a24d7bec8cb44c4e9b4beaba35835d9a1c93c1805bc3d2090a361ea8cdf17ff1f27a87185291c9b15474203da10dac146e743afa7fc8277f903c984e960794c5f753e43d0fab095bc224ba886c038f14e94266ef20dec0a8daeab127f67f6dd9b670ed42527829a1773ff4b3b46e7fddb7d0d57c6d79184c487edd93ec3a34f78e6397d7cbe2223ffb42267a31fe41e246363d13ab63)
(pk 8 22 0x4e7a09cdba555885fa2f2e9271d4bc1cae1200a037440e5d1beddaab43d0f6881ed6d0801e2349cdde13edced3d3b5d069ecae5a2f1513141da1343563fdb8079b47ee8347a76ad3d97413178e0771d3be772d1e84ad6d08fda0ea1027011dd4b4ef84e5111014ba09eeef45ad78ec2a32b9ecabc4df4be97d3bd2b18342bc7ed50b426345a0cf9938466381b52b13b88c540dc9fc6155608d50a9581da568b41b422f5f4c7ff0844ad64a090ac1a96c6921975ae0c9b6ac08cbba8a36bddb88cbee4601f7c175ab88c95bb52cbebab17b402a9ec2837f61d104ec376de3f629bbc277be816c8d36a689536d18ee75dad0612c23f7fc1ea3571d40afff95def85506211da75fe64649834d35fe019b47b6ef0956c8d6b6ef0681e6be1a31396b1d415fff268eca56d08bc3b631742b270270e839e93))
(br 157
(br 191
(pk 8 23 0x3420397436275425068bb72e315f2636ef72ec30e26f7d4611d2b1d5d061325cbefc8360e71ff8f91b8b31c9463a3eaad2855d75fc8da823532383bcd74c6cb706f975189b1a16e36ae63e106f052fa46a50e3acc08966a335ffd420be841c268baaebed7ce2858e8ae8d55750fc9fe2c3759e4798d4a1685ba26a09c50b52b15e6d15d038b7dd55a3809ff6a796846ba44771374a9c2d5f12bb904d0956f903b758fffccc2cc6ce20db50f)
(pk 9 31 0x6a17d257e1c3a87d5a16511b1abe5bb8e6e83bb46eadb581e3220a2c3a62e10db55360e47dba271668ad04fa4a6e44323f15c27c724eb58aab61f47563d0528a343a9a46827b5f68138da458eabc7e1943edf4c7558462dc822d16dac8dbe98e9a20bad8a837fe1ca59bbb21e397b583d4ac59277df44e2a296271f876b4a9865a54141827070a8e34652b1b4915f4a604ed2ae7b0aaac5d41b75dae5c1eff82b13ca56666985859e68b93065166a418c6318d9a9ddaaa357758ae11a82978c3afa0ed0d8497139f29df560bafa410b31b25d560e6298c273bbac2a6ab4631aac89fb4995d93c89fba8e12e2e732d14c8e13afaf96e827c70d9ecd5860776a2c3a94252bf8f87b496bd52840d950af12cfbe7ecc732ea864e0dc77946578d7549380bcba0c39cfc3c116469de6a3b57e7c03150561c8e0716ee9343bb7))
(br 181
(pk 9 23 0x6f5f41815eea2f24f59d1ec34a6392cef8953bf8454215ed4e2fecd50fd8d46830bc446c256386e9fef87394c1b495f28319a8c631b355a62946509a562536f56370467ec39a5351ceafaba1fb1ce25590d836dde73be967f2032b0cf6ec756a84ab356e9cc234463208a846f4e3bfe047063fb0dfc98b56635e231d11ff133314fcaec822b9afff7c42c5f50eff14e5eafb2b14de26d0b51176177df3c95e8c543ffd2b0bfc3f25c5046356383e5c48222b894cb8a1b12c2a2d25f5ff5e950b6e5d1dd1a4e7fe1c3f0ff2e2507c36c62531811efa2786d5d47155458ac7daed549ab06f4808445563b22e5f4a091f03bfe1107da5446c94b44a1b0461b96ee9ec034891c4e23b973190b511b15fdf08e173a91f7bea3567111c1185c1f1b2ce94536e8af8f7d21d22511bd25972e63a32cb9725696ff31882557fdd982bcbc1e007975751e89e5f1cf57228d2ada8a6b383eceefd099a3caa39dab567725c05efb49bf1ce5d64de83d2b15371067d30b15fd2c531e111c5c6a2cd438e53a0cd5f344a22e85b28d8533e51d8e9448b21bd213bc1e8d593bd66591d57d1b418ff8a34de91ff879444805691c1f0cc36941b6bd9c47171393)
(pk 9 30 0x2fa8f2635027531c771211628fb095b58e9f52da6de5f426d609c259c4e62d93df3790dbb512cc3693610bfc6dd52784d1824060dae23dc03b63693c03378274bc700acb1d509bddabe95427df09e117f8fdd742f9b76d25da669e3b18aeaaf5ad449896d37be31ff657e96b3967c24349e0186d17f902a607275d00ce22f85c177dfce840efc97d2ff52f6e137be12b2c71fb69879bb31a8c0349e2faba32f5398f7fe45f3aa4f3881fb75050b0cbd4270b9991a33518061987abac8cea1474d93477806d34189c7edb7911ee8d106c6af89768fc770f92ec5269bdff3089c33a326dba39b61369583b7d48826d6fb099fa4ac8044e6dacfb87be0713b757d2ab23769bdbb1db88ca560f3dfdb09263f663a36dc04fef9ba04cb8ecc64cb2a308c030ea445c09b656afbf6b1d9bc24f7ec8fd98d22db8061d6ef0ca124fdf14671262e91c362759078ee34db09def9ff598fa475f51a591748b23d32c8b313b6e5df48ce23f49e4700c25220fa5a507d96e36d0927ff807ad460f57487b65f58c13e2a7788fb7d129118ecad))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4.result
