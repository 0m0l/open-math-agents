import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4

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

private def cellTable : Nat := 0x10004d800561e879e001ad000d5800711e478cf2bc5000bf3c2f01e677e001950008680011400072000150010c800879d875e0001e759d580006c00018e9ba4751d13b2e81da73e001ca739cd3b6e61dc72ceeb950009b392e440029600095000d138ae21c670ce3b84779c18005ec000f6001e300100800811bc6ecdeb7500026800169b86dcdcb6c6f9b5800661b46ccdfb65000bc8005f4000f0d7b5c6c1ad362d64001620010b0002f8001c1a869e001ae699a5352d21aa68e0015d000b1342d01a267cd5b3c7019d80073400220cdb3500060332cc4003be0004a6599580010c003a4c9b24651918007219063e0019e6398d8005598c62ccbb150005a8006098861e000ad000a18006fc000d60003300010800881805fcc0afd001042fabe400080bdaf460979306bc1845dcc2aec61975312ba400196000cc5c971800684003aa0016c5b96d2deb640034e00093000f88007916859cb4acc5a9652d6b217058e00175000d48002596057cb0abd000978006395c56caeab4589592e6ac19c55e0016f000c32aaaa40011200065000372a2a815253e000e25394d2a6a64002aa000c6529498003e94851e001470004e8006714450ca2a8451941296a0400282001904f93d8002ec003609da750005080019c00406000244d93580085c0005499a650000e800001304bc98a5c4d12d26e9640007a0020c4a929256944003a2001d9000f98007dc0044891a444912124a9012647c93a3c4e11d2728e13c46e00197000d22328c4001de00193000dd22a8a11644c8ba244691127e88400186000f10009121a8610e42e001c1000422128440011483a0d0007620a824000d2001e900024202801023fe001343f8fd8003a0fc3ec819f4428f980036c001c20014c3d8f51ee7a400166000903c8f180046c001e4779dc3c0ed80062c003c20006c3a8e9800238e839c759cc3b0e51e6720f838c879c4558e18006240014c6f9bd0003a8003d8dc36e000590001b8008ac004446b9ad00011800020d434c6a9a500116800838d033c6899c360cd800798cc32c6c995000da192640da31e000b8318c51ba6240023e001b700028182604000f85f97c308bd8002f8bc2ec61975000168007b8b82de001d62d8b5800180b42ce001242c8b18004f8b02be000f9000f68007a8ac2ae000290010a80082c003fc5394c2a0a5152520aa28c569450008b8000d40043a000462789d13e4e4000ac4d934280991424c4003184b92c2b89580054c0018849925000548005c09023c4891c2508d1724640017a000810004c112444000e6000522188580076c003860006300017800098801fc408fc2087d1063e0841ee001b21e87910e3c08a1de00167000c2800230741cc3a8e41d8718003f4000fe001fb0002a0da364003f8358d41b8690de344001d4338cd0004f8006f400278318c4190610ca304001ae0016a1785d0be2e07016c458b5000b9800294002642b8ac1605580034c0019c298a41505180043c001542789d000e78000ec000302589500108092244000602388c130458005904410e001b90003b082200420fc2687d000738002bc003341d8740f03907a1c0500de001770006f06a1a4002b6000a3000e38007d0300be0005c0b82d062160320ac19855000b48005240010c1384c0a0258002dc0030200083000fc80086c0002c0f83d000078000181c06c0e835001130320c4004240b82d0001f8000101404c0a825001148008181003c0881d0002701a0602002e001dc028090420402201c1180c090050520203600c2c80438001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x110000300040000000000000000000000000000, 0x42069625c04000000000000000000000000000000) ∧
    ClosedState 279 (0x110000340000000000000000000000000000000, 0x42069421c04040000000000000000000000000000) :=
⟨(br 135
(br 158
(br 151
(br 113
(pk 6 19 0xdda61e13d1383e82e07b48d78d5f96cda3ff9408f475985e634ddcd4b744994b669069eff4a90c7ebf299ccae72d918f27df2cd91aab61657)
(br 126
(pk 8 26 0xfe622ec1144e239a4b97d824d20718fd78d0b9b4aef26155857eb233a689ce8c677bd6213a6573ad7369562302e09e4aa643e448987faa559f985aeeea9c3ea973841afbef2a848bf0d423698feee89c0e779fc46a504c9d966d03e69a27373bd5c3f8277b9827c9d7b798be8738377a4ed77ecaec775a352ed710989b56ce63ee8fba9e60f95c42b63775986a84c290ceb98cd8324270f9c907fef34a276d47f0f2bf36deafce99b536093d)
(br 91
(pk 9 38 0x13cb7173f6a6aea60ce77782ded38ab5ccb9bb7e7001ef4b31e361d211f41ce7809ce4bc7061913cdc75c19a5dfc329a8dddf0b80737620d3ec1ac2df813b4efd15e96eea4aea6a793183b4e5742e6f9601b099d8334a541a5ba24ca9201821ab7edcdc37f1f61601faca9756fd2a0d3f86a921e1f69655a041aea58ec23712c6eca32f7c1bd8e737622fd6582cab45afd752a6a653ed6ba2a5f5fa239979c76e85dae84d42b40eab418706eb57285fceed8f7ed2280956f534d138c9dc83c614884dc27a160d3110f65a49ecc43e07d9604e074083d9e55bf5de7e18da7404e9b3c641e5ba27bc0bf20f83e8fc470ff32d6a9a9fa0b39ad4813b395293a632890398eb7e70dda639f9acde9a0221448065b84f6fc0e8595e9ceae7dad7524d27b32bacc48c0df9cd356b680facc0b6bd3a6cf1e84f65852777544a49efc8cb18073629acd81fe71cdfcf6d752ac77583e9b3b6ae0d7efd9cfbcb7449944267a355696e216bba9449d307d07de9dfbf3cf503e55b1ddea93efad408eed3b1a167f09e07449ec8ce1b15b)
(pk 7 28 0x39c6bb355a5ba540e893d8fa2ed1336ea5559fde090bfc806e1989e75c95eb0e9f79cfcaadc27521a797eaa41698c3fe7b617275db4a952c646c3e6906bcbbff60c631dbc7d65cf0e0c0b57e85a27069a5de799b07cae65cb1e6ad6d03e41f6cfc63c25483e8136bbd9e835b))))
(br 145
(pk 9 37 0x76d45c373f317ea6afba4b7ed74ae74d9e13cb7038b4f67db1e883e4607c520e139e7c83067ed51541ee6ff231d41a8d92098f453f2225bf43608c3cb355df0b2cc79d6553a88d0bb3cd6edf595f1c1aafc1b40b09561675e22557b2a4fe558f09eef518b01e462aeaa3cfc7da7cab66460d2a4fefb98f441e63c117585dc9f03c8d26cb0033a0fa2c8b078bab31695293d522cfbf5020d9fc9f4d83c8de42332d36ab8eb3a215304fc0d16aad3bbeeb33fbd89855afda2ebc752b11349fd0b4783c0fe69f4919152935546bbf5c550b99ffd638de8f42c5bce13cd60f8aa7399fda2d7430e0e4e13eb01f6f2ae78fc5c9dd733c7ed7047866bd931c5ca8b5c00b7fd6647ef27fcb2e5ed4a01fd6666d1647ff9fee1b18fde51724c73d3b8cb820fbca3cfee2b458c2c74a8b5033e0f8fd0b3afed4d4ab0161a896bae53adce948f43c472e52969c5a95230f5fea8fb8b9223e4e3fff1068f48d54583e92ea40b1957e85bfd0484e2b417b11355defb9ecebc703f3e13cc2eb42ec6fbb5d2e8142b25bc9ef2cef233ca555f835de85c279ed961e7f9be7e5)
(br 159
(pk 8 32 0x3eb9c418b250b248face7724f1d8bb34ab85d24f198ec98d4536fd3ba7c1e0fcb87952bad6794bff06926edbc4984abf3d86f367ea9aa0d228dbad67b5ff5246483c73773544b11a28a15cdc0e1a9f88346e5319160d91ac6f0b4a9fe79e754834837f34b2ead11f058cd73f5ae0782e72bab22d4a9ae54c79043483819cf366bbf8d754ca4c6b345651179a6ad59898cfb209febaad83ec79924eb8ec7d7fc51ed564e3dcd9fa75ce5b0470b79c9b93847a510986b694b3ce76b594116cbb46cf6e322b9c5dabf94ab545ae7faa4ab79ce7b315e166901ffd3d926858fdd69a60c6bb9c1ff28942e6d541e9f4a834a2b4483c74428ab71a8b)
(br 163
(br 119
(pk 7 22 0x4e9296a502fdc73ca03609f1f086fdb24dbf126a1f7dcb69524dbf4a4d6463ec8c4f3ca1be511b7e91658350213cd367a52a6a63f5d50dd85bf07df6c475d5d382bfdf0987bcd3f6ceedf92b661b89e489291aa9aac995c0b35bcadfa55fad391805e38687971fac2f6ed02a6a94bb6b33b88eacf86efe3ffed858f0b19f84fe9f89e61351)
(br 126
(pk 9 28 0x27a4e2340bf56df6073d988dc94b09d61764ff3e76ef1ea8d3f583e768d1d7575d01f30c3cc21bfb9025ce3b5d03e13c0ecb3e8ee7df6373fa575c93876e70392681069fc464b06fbe246383eb6fb1b98f5476d75dcef7d8b78e7b3f88c6ffe553d1845bffc71ea52aa0bf4ed751263eb98f9e7f016f637185030f8efc831fcada9abf4467b34c1b3f8dc1fe66dfde65f5b5d3134a26083b0f8c74b20972031de3ecf127cb9df4a73e72941f081feb30c0f9088d6c9faa552db103e626719de1b85ed7e7639cd88ab3d06c0b09e63bbb2c0f9d9fcf70b1de4b9f43e2ecdfcaa1631c9dfa13ea98fec9339cb6a542b6ba37e45b2335f3c2dc9d0b557f06c6fcc7a3b573aceb3134cb70785fce7744856b5d9e3da23fe895cf6fb0a5aef2a54120beaa80669191b912762373d901f7d28ffc9)
(pk 9 35 0x31bbdcefdac44ffab5d69a65b9968840365d5aed74fae18ec65a744fe84f412bbc81a1ee639ead103cf458525cc1ecf03cb72c9bd2a59ef3ff9cf62ec3503a4e7d62eb4fe39db09fd9261ecae76778d6fba0799fe42a6a7dd2d2939fb60df7a67369c0b1906f9d34a54d5e9aad24ef0f4f9a70f80b7df089341b320bbd8d3c1650875d13fcf1f93131925ff07b4ed74d359956bdb5de437e39ff4d4ab7bc69fffb673e4f3ad9689b9ce03d8f5aab4e7137fb5d2731e10c3fa0973a971bb995cd6c1bf973512dacdfc7b1fa1ae3a05e99de77e9c3c595587c0faeceed747b3ef8ff64bb1cee6740c4ae3bbcc7d7481a7c1f535ed87d7b3a6cf7ea0bfd56a7e240fc667b1bb6238ca7c1e7655affe4c46b55acf7dc1294bb6699fcae75c731c13e52688fded8ede37de0ac85e9718d8efb9ec0e9392c3dac0fb139f39029333fad39acb1f52cbabb6fd622a6a9fa27f5b25ce19ce6775639ecb7de7535a5255bb6934b807cecc8c513af1d88c6ad7549dcd227773a7c5591d5)))
(br 193
(pk 9 43 0x187cd26a542e85607e7399d39fdb092dadea23b33bacee205c618e525b8adb78bb3b657a737d11d4566df8d4a574d617a4d0ac0fced6f01cec49908d6c32e73059d68d5a3cf347b28a5e7b2735170ccab39e63149cfbc7dcb45371e5f697e6daa34ee075c972e7d61cd93e0c960730cdd14b777f38c7064240be8d57a7e1fc4e3b9d97344e4f3d1bf2972261d4a4e99dc1f7a6fd613988d92dd63d42b08ffa9783e7152c2ed92c5de3375911f97142944e187ce3f07d4d5ae148225ad7d77c1104412ade7fbce0744eaaef65994dd45c3129ab62956c8a5d8c8d49f5a731fbec3c3ec7eeb426a1fe60199c27a540e0f1d1dbbd45aea29188a0f3e8ed4b27488362339f3884f2b237cc6e74683823fbfd03f5bdd5d684c0b42cb759415b0dddef631cf82f1fabf3283d440302cab3da26acb8a13c295559921954a328af476c3889a60d69ceb1e85ca6a7e148cafa23b9ab5d0fa29cf2cb709ea2210396c271669)
(br 165
(br 119
(pk 4 12 0x237e848358555b552822a20792eb)
(br 125
(pk 6 28 0x746986e69546ff407231bddb44a3d9e0d63c509baf1a1724e0f73b16b9ffd4c7d68cb07ef24cb70a4fa21)
(pk 9 35 0x1066e092a9891b2c1a08626a0bf8310b9a8fd8e0f09226ac4efc0dbf16e5d81e1be30f6f0de270dc5bd5d3f94eb1a7e739c3e05ac9b86fba17f2f3196c46e9312fe531557585ff332a24ced7068fe3c2308c5a958d34e6e8106d8e13de5d68fc116deea67679de29901c9604e7da1daac44df0bbd2a6b40bb60f39c671c33ae956bf024341b01e4e0399ab7eedb113bb5d06bedce65a3d88b4e6ff706f849e0cec2e2344e32d89f8641e4b47a2757ecb0fbc869feacd291bd12c454707b4e6b7940bbce7627f9f86f0b9de1b76ceb0d6ba552306fb1e880710fe88d1ef20f3ff1c834b3acbb06f9ff0b83603c9cec11c69d7ce3d67b983d02c709abf06ceef23f49e28098f49e3065171bb64b0683c7d24e73e7328a771ef94eb06abf3ea0ffc18f96a9080ffef5a4781e271fb55ae80689c1aebef00f5786734549a1731a28eb7349c1b8e0ceba6a89ccb8f6b9f465d4fdeb407ef1883526632332e173a37e65a710abf7d84c47e46a310c81d962d35b3c426183e0d8ffcafb8fb0b913c791276ff44d493693fdc32aed4e7138c5d6fbba83866895718939ad8fe53ca118a227e6123179498078ae624cfc1b3a601a5c83eb44d4f286bac7c9)))
(br 179
(pk 6 16 0x18da76bb9cb977b6a65cca9639fd73ce89d72b6f510ea8e31d48b4a967c69fcfa7644ea2eb52201ae525ccfa426e61cb)
(br 201
(pk 6 22 0x48fd8f6ca412ea62a0ddf447ec9e892ddcc351fb06930dc353d96e8a7673a2bbc83fbf23ca0c471db5d6bf3be98e45fb04ad88f1363906028fa94ee9764f48e59ce3bb269)
(br 180
(pk 7 20 0x1fe7ed7da0564d96071088dfd67c19ff147bc75cb39589fdd5121cf0437c88bad37d93d2d447e93062d3d8ec1dff09e25267c1a2e6b94fa327f9d9ce3b7fb2785fcba4ae6fb1d8d832277b16fe896590dbf98c1aa5897069710b3946ba6a42f452573e4dc2cc18abf22fceeb9370931c7ee3ffef)
(br 205
(pk 7 24 0x39a8d97349d5f8cb188da73ffbc7e5bf575a6967a48c88427ae47e23fb2da2e39449307126ef8d3fc5fc882adacdcfb3f28c0ac2617abf1bdde126215cbf5a767b584f1ce7ae35a04936fc5f8b46f44b5e34b703f9093127cc679d4442c6eb4496e1348a2acbcaa52a0d1cd26a2549de0e9144b18363c05e73c767a4a4cd7ef1d19513717625c6893c6134a835dcfbcb)
(br 209
(pk 7 25 0x18d5231ef1dba1712c3180e8feb5dd685d271c0e49b986a9396efb1f8c98e55a02a917eeb483c6c443569ce7e4d3f59fffa05fe501759530b8623061bf44ddcd47f9b8396fce73d93f72c62a27ed3ea95889460c7b7b706be4419b83ac8cb9a96e766931d6cfb0d)
(br 213
(pk 5 19 0x7d88d068a6b52bab9c5fb1fec819d36fd88b4eea7f5127fbd96a529)
(br 166
(pk 7 24 0x1f64b51ff4d677e3a2588a52d756493169db1ab9b7e9381a89369fbdf77a638171a81793d8d44426e39cdf5d06af6df81fc9fc3d81d8e8bca52dfa8e93aca2bedcd52953bc353fbed1a77f96bac6e6a8a7e693ed6cb7)
(pk 9 31 0x33e0a52c45af40ea6a8903b7ef09e01a022fcb5a3bfd03a89022fd72bb6f4c6f2ad1e0edd270449d963153fa24fed293b7e4548840f445a0af437d720cf3aa4e724fed9ca623f00dade77b3e89fa7697061e52e762bd42e0739feff4f6059ce7e41c7a48d4dcc71bbec0e5b825d16399d65ce7d822ece98b47e698349a9faef3496ea54182cfd2a7c87d823549c4dbf3f463a8a07ca3cdc8f833585e95d39ae7da074786952ef374aa158edd1eb2499f4e71bc2e77e72854c1fd9e9c51f64e1078d0b989a41be957da7612ddb359bd93096a99487e1a5b2dcc72c9b1cb01b8e8f2fdbf1ed97a70ce50dd2e0d273da4d4937da7402949a5d6a4a296c1a1bfdb2dbf0700dfed9b735956cb49d8eef52adf9522d17ffa0d03f91fb547778dccb0d6c56b24b24d4d5db6fd272dcd2e683058f2889f68fc0b497d8d7fc7e835b3060a9837e9b8c90788a25cc09c6f0d5bf69d8e2d49c2d7d5928dca7fa8b1a4ec45cd4ec54c6f7906077efd96e8a5b4a83597d61f8549bf7a24b62586fae93b4e85d25cd56f6fd2a0d76cd61b86c37f237cdb8b4b706cb7f))))))))))))))
(br 166
(br 153
(br 174
(pk 9 31 0x6ecd3ccae7f69c549ca0af7a66a14b1b86cad576088ed2a45c13a65751f22d9c7451057ce0645d7abb3a6a11572a9a00e2f2afefe509a2ac316c7476cfef02ae095c368b51a4e1355ac6c7156eb535a3f34a8f6aceef8efa4bad186abaec93d469a632099d09e46dce6674da3947bb1daba6ec5768e158ae3f28f8ca399aad1344c5fa149f4c573bf18cd56a4b8bf9e9a7c76c72fa8505647e35afbe9c3936dcab619cc5455f5af4e5413515b7aec0fe8f2dec346ce6a2a33f123674ae33862b49441a3998be5b7f1da2dbb0cc957fef1fddea18564150a2ddfe99bba312afea3f28fec6da9cf4b1c5de7d55a334910a54888acb806e8c2acf69cb53f7795df45616a4b9aad1d942be84ec728f7c91072b99f2bd67dbcbbd16eb2f8fcfeafea25c04ffb35c6e770ce69a415be9d4cf8df3bf89ce05639a6836d38fd2dbb0be9773f3154598d569998c848b25b1c549b3)
(br 173
(pk 8 24 0x1f67dbd8746617f1c5037d8e13d257db5d2273f535ab52c077531049ed14093db11c7a31fa96416be22598f5685e7712ccdfce255b1442ea7f923b6606ffe556956fe8fdc4e33fe998e04fe8cebc3322988bdd5aea92e29fb324a2b5d2f81c7476fb8b22c29d6928917f7e4b73a2742ea3199ec7b8a3d9f8541d823b63f13ed4742410be50eb9d123b2ddd6bcaa33ecbeebd69492c753ecf5998ae544ea51402eb5fa44f396c1c893b6bb8d8e2ad897b0ef1ef)
(br 196
(pk 8 26 0x1cd45779fb76f9dd6a3e38246664f073bc4f39ead01ce9ac5b7b55a33792bfd9f5d4abf3d9ad2551c0e7e0d67d24fb3c9d31210febc77f394263f24f666b2bb3dd4a7cfbf9409c0ea3abd250d7315a54167da3aa3b11413dbbd1381d4a33492d9ad5e3f3f6c59367616e6c76a5a6a73813b4e7da3355a8b169a4ae3a927b4f8fcb7122baad3d81d364f99a4adc3d3fb3f2d9f6ae5b9ad5e2de858e8b198ecf6dfc51cd7ca9aa28fc352dc3e51f1)
(br 170
(pk 7 26 0x752fafeda76ed46dfa8516be7b31d7e8ae709729639f9a79f3eccc2bca9a7c79b00b3f0a09ed67798f2addabf3d8ebab9d14155618d7da703837dc319b77f68b37715bf3ed5d3e1f3edfc7ffda6dd6ad83b5696d3677899dedfe34f9a7c71dfb906de99ddfcdf8b7a9044bc6d74f6210735d2179ba322255bd6946c75705f245c917c3a019882d5aeb3b)
(br 160
(pk 6 15 0x254058e9434728f1651fbe2fa0986e72dca97cadea13d824ae5b51a8e6777d8e961572b2ff63b)
(pk 9 30 0x1deab40e7399e9a49f2b76972cceb865f038242fe339d09c0eefd5bde1fd180b67bef5e4957c58155e410b57fbd42ce25b0367bbe09497dd155fec5f07d245f4b6fc0e3f77e387ed605082ea1e680858b5192cd2eb5bf7fabc0eab588812beafd241f7b255d5d6ad84d7345b9cf72adf84d253380b2a5b2fe39472e4ab5cd89b04be737160742e0975aa302abb2dfb0fe8e7dc9ce714afc73bdac9b42eb6933e7d81f253def2caacd5e4f9f9ad2788f2b5a845a8a760ae9934b69c94888a5bad952d9f70a4a7a912fd36fc0481d8896de9b0373b4eeffda52ab38a2b1b5b0098e858020d8ab33fca5a25915ae342dc772a132553e5b04a5b033b4e70d99dd480177dbf1501c794cf8e330fa252ee7736baeadf9ae8cc719ff705449afca94837456469c45f5e3bedba7d98afbc25c2b0995dd412af002ea53edfb89ad26cfc94696672d81fca0aad2dcc58dd40552e579c33733a733bd1c821b3cabe435b144b571ac3dcaf9e29280e25a29dd25efa87ec79ef3b3c92ea71dfe6cc7957cb4059acd31d509dcb71d97c0e92a38371622dcc16fb0a59a4b8a8ef2a3af1b7c77f))))))
(br 165
(br 174
(pk 8 30 0x1029a3781027495bf06d2454bea2aa0027e2d22f1c4d5758ce75e126ba75795fee0f576f4d250538c0a3646cfd8e2d2ba930f35e952fb4ff7a312aaf25607ee51c2a7bbabd32ba058f3d547e74cae8b51ff29a7a568dd4597c6e2bd1712ade36f8e7e9a2d22c2b9e51a4c6d524facf454d16f9419cf0da5817a8c551563a6e06ce02b7ca33fbabd8d1f2ba8d82b2ea34445579151fb1a555fde6b786df3dde4af9516377399cc7c0cb696af7f22c517399dcc543504fd346cff819165aaa953efe5633ef46c757bda0392c071f8b6368171027968a543b7af69fee0be4aa33a68d95d47ddf456134fba71fa051625f99cd35163b372a8a48b212f89b14499378bfc7349e322c0da4dfd24276634e09aac0cc336edfbca4b22f1cc6b6dd51eb)
(br 126
(pk 9 27 0x549412d38e6db9a5257f805c96bcaa51853cd78bcfbb9e78c34942f639d3a9a67d0276390309c0ae42e71c5f1f14609cb4aef7604e04fbe7d15b58a3a6bcbf5022d7de524082856f2d15016f26b4b1f70a0f710e570d9e96f73a52ff5c9d845e66efd842fa3b459c6bb57aa9f69d30aa9cc65a332581ed17ca527e60aa5bf45ac739b5abc3f2a4a9cce935464b00b876c9876bb0a5bb1daba1f9ac94abc634d6b0a45e1da2518095d935ee12f9d159f4c7bb29786129b9563fba170382b8b86690a5bb16a05faa53dc967de709bcd5d2a9ff46492a73fde8c958a28e9a8d7310990e9db13fc17a8e540e0a46e29ce2739d299fc36569f7771de3e7de1caeb76149cc774b038b42f47d81abebb311d914e8954d9f7988e211d9890314be4a9f81ce70e4a5fc6b63852dd8ed5d70ceeeb72a21de52056b229d103ea4b2375de35b3fcc63bea7d34b88cb9b7e2d1d387541d8d737f892e2631b46bb398bc9674ca22a63a31fa3a0e4b07e3651e395d8a4ffcf5c98d8eaf198f85a2bd7bf5f747eb)
(br 186
(pk 8 29 0x1fa07cfd8b17e7f40bda4d51cb32cc1abc8bf3e8bd02a575a77492cff5bf4d637c3b163b4aa8ec035e69c7f9a74de68b5e8151d2789b00cddf3a1d9e97e6c6b61ce32aed727167016f71b7eaedbda7272ad6215850796c2f1fb9d2a2d2bb7ed39fc756b3dd72dfb3c6afd6014526a47c82f76d6a4c02605e8c93b88b412afd16d67b9365fa4aa3b5d07cb3370a3f062f69d319756b3dd9f819fd228ae73b83c9afb18174984087c0e9a8b24cdd24a37499e46de4e35710de2daeb58d6be1bd79470bf95497ec1bbef9abcc7f495df8bedfd1146b7dbfb95e57bf7edbf77874601afa3aae245b6e36ed635bec93d88a1d5eb603aa878efac518cdd66b1d97c6ea39261bf91fa8b6a74ebb3f95d1dfb68fbbcce07cd6a27f69d2704b89d60e49a3e3f33bbf034b)
(br 210
(pk 8 26 0x669b1cd0ec613d172a40afa2a4b1375ac1245f795cfb2ff11cc3e7e43a8cd7e445fd98b9dd6b868fac98dbd199eeeb67d9ae881e7f6809e7ee3b0f9b842ff62061fe68f99c643de529a7ef116fb62de0616e52ee3701f87519a4646692d396a3454207eedfb11d1dbcbbc6467441bf786eca8169232878d77b033383ff67d87944ec952deb0366b63494a8ca8dfc079943a363f6780f1bfa8fa366726c9c4d07c5529ced224fec1f4a914ccbe67ff9cc1be6e127271bbaf180ffd71a23ef3cd69563719218cfd260d9b7514a81f29771f5f6577144e3b03a5466a3de5765f0aa54cefe4a9ac6e0f81ddb1f9351adabbcfb331dc581eed83e490df0b467cbbc4dfb69cf21b22dfdeeed)
(br 198
(pk 9 25 0xaf2bff5db1df660b69e34aa140b290ec531af81e6febffcedb115f743a82d5fdeb602eec336072e4458c3e1baab58af5f3eda73f83c14166b198cb746a03b88ed6fcade5b6e9f4aeafcede066b0782a4f90aedded6d3e06621e9f39f55db5bbda76ecb835f169d552515220b7f98f6c8931fda318bfc1ef29395cfd57bb41433c4b6873b3f68e3edcddf65b050af58f4e8c0e93a8ed75a77f9117daa9fd8048deda04ee115ca4ed59ca80a7db7fc5550bf3039ce8c4ad53339a564852734a593d2a5b2b9ac05d982b9e3fb3923140e5533492468c0ac7763b8b2243794b89fc1e40b97cc4d642e0583e1bb89d97c0be523db25d6c295ed0a76d8a36a335bdacb6e748b3cfd2b7cd681ba382b7f3abb5743daee9291b33749c1f2da2df65f1fa2bfdc992eb363207cc15c0c8d36efb606c71b25ccc0ae2f4deed39a52529055db2fbed25c58d5dbba8e12fcdfe40b8ed76fd36ed75f60f3bb00e7bb4f35e93)
(pk 9 33 0xd6bd365f0fd26df885c9a8a8d136545e7a01515836444ef6b49108cc953d3fb2dcbe3f492bb88fbdf163bd162f0705e45d7684ea3bbcfb588a48365f01f0be5c553a4cb63b44cd835f23f26d7c85e1c9be6a5b884e693398fde629a44d459cd27c40eff22e4924cc8d24c171d9854e2ff23f002a3966d60bda662af0395e3f3582b3d011dc5abb2688b28fe4298b74354272f9f68fc0d8fda751cc7ed5e5f9160bdf63b7bd346b49ac9c94223e475722106df6e23b7ffdcddbf2cc76a4f92bb88240fb58cc42950f81076f7bad6fe04b693446b49aa09a951fbad778538c58f366c6926998a3eb967927f6359261e24d6d46045cc5b1bad7b55d1da0bdb0dfbb572694df19125c5bf0d813a2f0326b6b40081c76ca83c058b2db7e373b6524a64a2562caedf81c646e0f794919fde054555db1501fac0f03e9976a4a295ecc92933ee1714d6a89e8b6e916b6496319eb0a8279d80e1b92b89f7e4f20dbbd16ea7784e1fd1cfb45fdc4df321df595de5dee28b09b25ceb977c2e7b5d696c1f35abd37446e629576ff4499f4642a92fea3))))))
(br 171
(br 185
(br 139
(pk 8 26 0x5bcd9e7f3dc661481bf0111db784cf6e7739bd35c848ff043bcef33dc0b4148a4c7d1aa481e761de30eb1a02fb09a09f48459b1d641f06c9a1335b1176d55723a7b70d7bc769110b382893e277bf688d667259fc5ac73bee4820f92615d7d23a351e2d2051e2bcc3babd590e88fc41aa8bee027106a64ec9bc7ce31c91e7778fa779876ca0b9cc164a5fc7dbcde302414c2e7677d100b132ac5a85609598a947892324094a496ed9ceef43ef4c2bfa638771a89e9aacff02bff)
(br 146
(pk 7 30 0x1992cc9ee6ee31bb8ffc4d0255cce24c3e3861f6b3e98ffdceb3e642b02e056751312ceefe0483e153fa3cc64de685d7c85c82fcd0566dbd8ccbde4078e9c3fceefaa70449ca7b77263ac9ea549cb5a7786f9b782c51f9b0c5fba9a63b2bb3dc4427f04b1c38be6ef3b22addeea4ae0ac621aa25c9)
(br 97
(pk 9 30 0x6375263857ea8e77e9c9bd7405d4e0df49c059b94bca49cd60aab12702b02bbefad69385566ed92df63f40ad53bcac70f8b4743a0aae92e206a1b5c735bea6c3ec7ce02fc719177cf88947b7ba90afcfe9827e4f319d39c165f036d3905e5dbb26a94838e2382def92cefca4c79b5cf39ce749bc7de26bd8fac617a0ae511df76dfe526c1f53569c398ee18fbce2d77b18e848d38a0bcc77d26cfbdee263f6d242ab3168ea057fe19a9f417edd277d8ca48faaee76307c5a3aca77b1d42d75ce0afe34e55a4f0ec717e0d69a9ee7f5795c12920b547773a4e1f87c335483c320bf6a4b976f0c95e89367b86bb75534fedc9773ff99433de5503e96effb28423f7cd9378c3a0d9ac935782acc395cefb7f3306731f033385cc7fb75a4454563219d76338bd02b0cfee63e3492ceab89f4af1e09ad669b6f0ad3b5d33bf41575d8d723142f1d05f2f8cc754fba0d909a46e2e33eb5d6dedd88e1504aad18cf0faa9a6e1f9424f1a3e6748893c735acc1718e8f7d40ad8c0b51b863aca3580949a4ff747dc5e50abb667ffdd)
(pk 8 24 0xca8d2e66aab2e72ecdd7f9fd45df0bbad3583bf7caecaff9b1ba8f3faa98e63fdd26fa3379564280fcdca469f77184a66df77daf297b68f65359f46bcf5183eaab9146faaa05a8909374a194cee8751f8c0bccffccf05ed75e8a4da3c518582af7384d67ad6985777beaaa8b1827f4c67757a2c95988578cfb8f5f07894ae52767299176c454acf7541493383e218771))))
(br 113
(pk 7 26 0x7d01ba8841f56acc472ad152bc2aeee1891ab6e435bfbeada51a663d5a649bc4433ce739d01f62255b45de672adb9599deed6b3ede267c58ce3207d9aa7f1fe1a8a356bff5bc14ffde5790956879463c0faa69bca8b05863bbdce7582eadff551d2ad4982bcaa5c605573ad4a675f1acc7e576cbe0da850b87127148b65)
(br 151
(pk 6 22 0x26d5a3b62b469cff6e0df7d816822bf9427a0496a106d0b329cc059660f2d3f9acefe3d53986ce77b739e339b2f79e52176dc5f7)
(br 95
(pk 9 33 0x93c17127cd1a0df7a08c602915909ea38247fe735d1a9a6552527f3987fce67a3816c442469d157bbce6c45552773becd303a8ec9ea582e66513bd44cdedc7782c0e9386aaf7de331ab86623e3fe546926824275a8c50351cce60b333b9f6172ad0f317e91f47412ada219e33f39d09479c42a549c7d7dabcf70745ff03c1cd6aab249abc5b56816efb4e0da4d4f76ba10ab98c6a7d06bf6035a09403fee1aad15e8edcccfc0b73f328f5a25bd9444f0ce4e8aa5fb7229e987fdc24f99de077fa8e35f3ac12514b06fb110a8edcf693a1710a94357e83dcc64ae633ee08c9ed44fc933eb283d8842783dcec7cc560e1a926939fd9cbc4e6ef0a02d547b1128fe9cc6a82e7979c26f3e2ff75a6528412b38ca2577da58732bfdb9da69b5d02f16b3131afbfcc7a11907a3d27ba8b)
(br 212
(pk 8 32 0x425f1abd3795f6815292df73db1d5eeb3eb2788544dd8222e314ab947883c31a3426eff8e7dd49a3cff0703c7eb585ffeaf553fcedc0f85bedbb0a86ae649ac9f6ad1acceaa4986ac68a0749df67f3225b7724375e5ddb89525703b584f7a67de852906d5e51d1759d72e01f6b4899d465595294bad1e7b77d0b09aa95c5a0dbed5fba35591cf3d72ea6706cae13404fa8aeb26a0abe2c2882be4d650dd018c956ad11d25046b75e397376e45cf3b39bb25d198d54840f3f7ae892edd3af98c9dc7e8f934975d9ce29943987dac0ea13ef1eab5d6af1adfffc13679ee0d42ee28ae1efbc6a570ca26497c9e5c824840f387fe8ae755b644d651492e8af4c9749836a2fb578533)
(pk 9 29 0xcd547dead12c7db8eb2d75ac7ea3795f6ef70c7beb57a3d8880fc4ab6a9db44ca3b6affb9acceabba31dbafb77b86c45db06fedc7eaa7d0d4cae704b88986ee3fdb926a2148f07ce71ab8b99f41555dd5701fc706de9abc0ef2bedc49303f420f8a7f339ff9a3eaf03b3ce7e1a45139cf058cae76a952401f58855d9d745c5d6cf06cfe2d0483eaf0d4cd15ccab4edd9ca938fe57a1fb6ad49d1e7fe724a4e8a1e73fdb8a17fe6534c8a0f32b8850e69342c13bb25a049a829481ffe574e764e62a1fc7a891e97aa28cedddb59475e638ffc75125d195c730a9109a29954497d4bb66beb39f94e6828f49d93d0bbbe7b6384c7eaa4b04c3d5e6ed5cafa53fd34ff21377e532b4f7424f9b3cee8f9ec269703bedde7f05de3ffabe6c163dc1ac2bbd2de8f9350b77df62d408fd5fcc0e9214a3ced32bac167f09aac58ff04952aac740abd9e8b44d315e86a627f1dbae53ea1749d0b082e05b7546c763977dde992c9749f370cef8b513dba2ab9fe295f))))))
(br 177
(br 145
(pk 9 32 0x6713799c3ef7ebee13b322aba59d767e9ed1151c75440efd95d976a6a0af3acbca578f09b1f6619a2965520bd9fe5239cc8fdac55fbed9cefb57e85cf366fb9671e5b81cfd3f517b46b51d2704b4eef03aa755d5013f951f28f1d1e859ec264b76c2792f24ef8254beeff4516f588fe73ed1fa8994f7ba3bd13040e956e9ec3f8a59ea1ef755622feabf51c127f03d119cff1e33d99ce4514806217304bac7719cd8ddb751fbede494cab7544fecf16634b5de8faaed0d7cee19ce965742a73d98ff64c6bfb988c2e553580e6cc60ea58cfef1331c12bf2804d3469de69eafb3f0483f3a01d55353ff6f0fc67a5a2a69acf73353f50b8aebdb4e9b7dc1449f683b7a5c151af3fbd1ab933cc803a6a35f53fdd325db7c9a21f9dceb052e932abbfacafe16b356875142d49b1ca9597585)
(br 143
(pk 8 22 0x1372a6b76ceeef42a88178937d6bfc89e1665099da0ad3f00dce02cdae4ca7773aaa8dfe13dbc0719a8534de43bfe26d89f69a696e70289947118228990bccae78f23d36ae51b3d6c509ac283fc7ff16c8e10c10cf4b3b98a5c92827d08bf1c1f3dcdc7cd6e20a28051e8a3afb3d8fd5ccf519da4d4baba029d94895571516cae2b8569de7b63595e9059c3bce2b95d85e4b45c7338cb7788929aa3db2f3)
(br 151
(pk 8 31 0x55a073e9569cd371a025581a5f5d6bd9d3b434bc881e320b8a9d0ec120edf569ce6dc7bd2473f23a07e188df21f0cd60a6f98ea5ce9b0db787ece07ee44d6984cb9ea570ad0a4ef4aa8e2d4bbb63a769f69fc414da173b96b5f753551cceed852134b1a95d8df7d3481c3a9b7ea5dd5bb3b429c64da4e15a577d9a40eeaefe2eb79c49cce2016deedb895d2fcf4603f7d7b49cae05bab8a0f7abf6dec7e575989e40e69cab82b0abe7a31573616bf9472a1d40ce71a9c34a8ef9435f7a8dd78e2adce76a5556b9e33ad4751bca926295638ec0ac3a4354c73cc6a4af2a04f675d1ceba32ad85c4d4b3cbaced0f956fdceb6fd0b1b76b4095d367b3fba9495182caa76ca848c5d6c676a5c76f555a0cfebacc484f2dc99c76aadf27610799fb1a8c429b4965)
(pk 9 23 0x1f775ae5fa25894a8ffa7f2524b0b8814b0f87fbb7351db829be2b7bad2904bf52ea90c552ab34eafc0eeb359560fb395e477de00f05a7fd2048205feb3941354b4e92eb4b04bd84d02da755856a82ad2d531e25bf8abc70ebfd1512c702cf7e27f81d0b3dd72ed83eaa7f47b1cfd83f6791cf8fee796737efa951fb42ea8969d8cec62265704d62d754951edf454aa55e19ec1619a9ec97cecc4abdbf8c5d4ae797d3b8ed44f30b8c0b95d59e39feea47d8d9cee32e67d24c01a169a7fc12ab1bfd6649b3e5c9794876a2ae87d73f22f103e454fe793fc0605aacad5a12f9c4f0ce2a04b5b88518dbbe60bd665dfa4bca46bea63e700b8ea11dbda574955d39dceccee151adfc10b77cdce153ba5a065dbf24ddefd4a4963b3a608df3edd88d626eaf295d3ee2a9ad252605cef9eb7362d))))
(br 183
(br 154
(pk 6 19 0x4d9daffb325813b1d985556a8fca36ab59e4445e8f7e86ca3dd4a4c7fb9370b26caec79731d085fc72dc0baf1ffb60b52cc766e1b9ddb47bf55e85cffde0a33)
(br 181
(pk 5 18 0x5bc71a95c0be6e52c0cc7ed9c6cc02c6a424abf696e6551c8315568fdd63a33)
(br 155
(pk 9 23 0x1478c4b820fc250e258390efa737b57eaf3b44bab409a3e48ff298ec90547c49b858dd8b4f6090a5c357e1f2da5d6474ed3ee15de62be65b2a556ef8b55fca8955bf2aaab9e980e9577d2ca22a970445a06b5bb2a52504a8ad5ef2ca4017465b5777d5fa16677504a4aff7958e77e3ca957a5fac02cea554651e3995fe55f6cf263a27d70d2e08b76afc12eb6603e357115d6e2c3357f969c4cd4164d21cae073e92962eb51713a59a0af4e02f76285d65a819df2cc8ae13822b2d4159b76225bf910f6605952eb4a9ced40c2b02415d7815d0eab57e59c0aad66a1abb6e24d7f91596f2a76e8c95115f94ab41205b8c78e3cd3682958bc78d5ddb3b45ac0ddf75a0b678adea56225ba52eb77673e207dee549063cc61249a83eb9511d09a160596ec4564ca8ff23b41c427632ba52cf953133cd87edf2c64aaddc4c6ad16dd6ab4f7afc712bb4eb995a31d72aa106c7db02d3bbe54824740ffe6ecab40fff254bef)
(br 151
(pk 8 29 0x2d9da1f5cd5362ec1f00f9ca35775896b64dd7e197b767803c67353a627b0fa79ab79c0b3d98bae08d49489a353a05b0306c1f2530240d2516f785b1a26f94f2a13fdce720105e5f8791a9522ac749348bf3fb1f516cb32daec4d2dab92a822d246ff590bd18fdf2f60b7cf6c5701bfce7792a1f9b26e4e570e82fc92af2d74ae7e79afc9b6985b1d82a3b778cef691a741717fe4f2b67f34d8c0334d5a413eb11eb0ee61a6cfefd57ed7556adbda4a5f3104606d8aeadefe70b07467ca5d477dcf6e0198bac1f3da05685956c2e3f092bf210ef7d3c855f776cd3569edf9d016302dd692622142c035b80b55a14f118f04e6b67f196304a4e929b65)
(pk 9 31 0xc677c1304209ff62b5d07cf3db713f68f569fa661983f4659d78134b7170cb76eabdd63c19fe8abab65cab5fc7f7e8b733c72ad46b86d75420f96cc51e7f2596edddd9c33ca8d0b576ddb6f7e8d5889881293cd4f292b5a3768c840b3ea2abf34d511e671628adc3550bb65b4502de5c6c866fff28e2c6c44ca5baad17dbf7956ca92a5bc7e5fa4d59a5cce39f955a4a810062625a05f405d78e69702b33df685b39a5b86e73a6edacd6a71c77d2d2afd3381655b1a056af16a71d56c2cb739c94f7d52a956f4ceffd57accfd948161b7ef55c44f3db2ac2c82f663aad7e213296e0de7292a7eada055e7d42e09dc4f29540bfcef13712dc3e06ac73fa17e47971f62b31d94792df332b5bebb31f766af52416253e4520196ee2127915fe5cc037ff39eccc732ab1f9cd302dffe4425bb889e12fbe2ced92d8cd8ef11bbaa3bbce9b3ff52aa157f59fc0b639e9f6d5f84235408b4f2f928856b9d13575a2132a94d29496c55f7258f6e8b05fee2b33d9f4e865f222c3e10f167caa4ac0ca93f8362dc0936f625f6c5a0ac7a28e8fced6ea8eeb57)))))
(br 181
(pk 8 35 0x14646d72f69d34df06faad5799c0d68ea9e535ac2ae5473558bddfa73b89a8b73d98d7029296e551ae57891676cf2bb26a4c6b2369bdf2173d947555f81682815a25c41be4d55a51cab9dae86babdea1516ecbcdbcaa38d72e1a852019fb4957d73a2dd4a5813ed1d9cc160df05eca929e6ad44a8cd893b3126b72578a8e39c353998b18ce78939732a266ceea3a8e8455f6fee710f81cdd8f374545a22dce0939802f4cae5480bb354e74d469c0b5d76c7b82b332857511d35d58a49aad0cf799a5203b1dded74f61a9f476e22deb)
(br 192
(pk 6 23 0x31c7acde57ebbc8192cd633189df3cce09b5a3f1d72b330dd52e157a68d23c67e524c59175e26d262c5e59bc8cfbc59f7bb68a5287)
(br 84
(pk 0 0 0x0)
(br 186
(br 160
(pk 6 19 0xaf4abbf768c2666739907cfa92afd56a1ceff2d501d0bed98ffdf7224ece7c4ef5720bfd2e33b3)
(br 155
(pk 7 27 0xab52d5fb5d3ef942da712a64d5d2a55e2d28bd9d4838feae269f9a47f8728b580947fdc97e5289ff89466c57ed9e5aa1468dcf8aabb716633393476afdbb4bbad9805b5acc1be7d1daad6304f4b03825e52777c078f2cd574e5715dc6882fcf1f51ea2dfd79ce1c4b54f7817d1d5e6957e577150956b93ba6cd693)
(pk 9 33 0x64afea946aafad7524b721721ebf24cb756f957946e6641faa84e9544e01a17259f4b67b090cc545875e4fcca43aad46c6f927bcab35481a170396e4b5796d16edb1132f7bfc0be1e8e1a4cbbc16793cab70b1d83aff10b1a2b9df6e3b51c131fa59df545fd5a5b3296f448704f17ea31d9ee0709b986a7d7b4a9cc35edac85ef29268bfb8661ee8f796dcdfca25b05fcddb453e81f7443f7a4a8eaf7dc33ba95733fa4e071fb11568ab55d4ba2651379a49556e1a876f27039f52a3b6ec78f6a351578cd5cdd3ff10e69b54af6b77c27abf42c0ee27332b9fc95774359a6e204ea2f2a2eae0685cf60fa9a935606f354f7568d3fb8cab63cb59267645bf7fcb2964a8957a97e5fc2dd15716d64278cace509eafd2c0eab5251ed7f73896b5225d135b4e5104e77c58c6635bf2b201b9cd7ba6eaad5949039996e55afdaa02f89f75742fb64ab76ab50b9ec96a2ff57a1693b74fefbb19b)))
(pk 8 26 0x3bc45cab7457c0c1b333f83ea17f9a77b7dc5aaf1dffe95b32bd2a4ba38a3152a10256e0da8dbf4ba2b30d45aaf07dde573fa54fc0ae2a3a7b2a6a999252d5dbee95dd8ece77943367283e9257794b719dee8a4d4fadd1da4ea324d67c8afab47edd02ece2b33644726acc4de6926754a2889468c15217dc93971ee59355a97c54752b4e9757eea884f7555758b5c47e097949345ae5318ed67de85d0b3e8d3d10aba2eb09e5b9a47eaa9559672964ed9e1557f79460565185c92c510d5a33bbe8c3b73bdf50bf35f))))))))))
(br 126
(br 146
(br 165
(br 115
(pk 8 24 0x8f54ffa7713b81c93047c9fe0df335a05faebe5d6c31f4ffd380b9a795097aba701866eb447daec8f3eaab9bacfe9552b16ec4d149a731be57993970a5bb0ad1758e4d513251d2e75f3210fe64ff4d7344f11be1e99fcc9a149fb40bcad3ff931fc03c6103cf57674cd311dc303a94296ecef160fe3ccbaf1970d474583e0af50534414fdbac3dc2726ee662b370172700b8dba058511bee4d1f05debb0ffcebaa04461ed585ac03bea6c5)
(br 92
(pk 6 14 0xeb1c81b6a2ea3eaa2dc22ba2fd2cfba5e3caa67efc5e9681174fac0d2eeacf054a4fe933f75f99ce11)
(br 109
(pk 8 23 0x1bf26e3822eaaf4a51a399b97d54ef72f9baaa97cc5fb4d2726a51daab6f217f83f6f517e120e1a425ce04ff844ef4180f5edda139d71d2717a8159322217a05d01c23498e2f16a3dd526756ed1f46d45617bf9ce2bf313695bf3fb588bc9a89a5554735b4ee64b47d1b09b6aea65e3f58761c2bbc2eafb836759535ef7a4557a59ae34f69274534f1d025155dd91b1b098c7c29a49fe9bb735743fff944bb717fc9a0213d13a9407513779c22fa4cae0a0f15f9a86fd611cec77148755d1955cf)
(br 151
(pk 6 26 0xb647c2ef7d70ccd5bb0a4befe088bb168fe6e097d906760f40987f41aabbac7fd38fa6d404760f1fbbdd6770a1ba69d6c4e6d207)
(pk 9 27 0x23cfeea776de458f88461f0c4998cb8dc218325f6aaa1d8b63b582f8f3fa524ae111b7d0172959a95f1647974c78fb5c57eb642109e4df74970f82b54186ee49d768f2bb14294a40e78b46efb3599f5e4aabdddb5469e45efd0df1cefc3fe2bfa8bfeb05bf60a41f107ce2bcb0ec2eafccb23a270e85682a5d4a2144e6e1d71eaee99f314a46c333bc57cdda96de52976623bbe8179a806dd897e6620f7354045d00dbb7fed471e6d215a149c48e8bce3b1de20fbd8f57a5cd64097e47efc4bfd31ffb4faebcd34c20f40aa8851e0e181c1836808aa522d7e8ba6b579277720c6fae8d1ae8f822fe770aa8baa5d1a6dc5afdd749547e102b0d50c39772649eda92c02e75af515e9ce24046785ae8dc8d0880e1e89db79aec2370a1da4cfe4220d806bd55a7eb1dc0515a89c12359b84302e70ef5c6b8675eba3cafd3c5029869a4b9dcdd88fd45d24d1522df92c49fae4d47c11c73275914717f24e366141beedfb5d2683ee1bca3c8e07cdc3749dfb475951d26bc853ca297605971fc7484eafa47d2e46f9da8af8f36b1596d7447dd05e36ec31b8368dbf45a3f4a4d6fb228e805dc9bfbaceb5e47c0e9f9b763b57)))))
(br 153
(pk 4 12 0x51ff16bf7ee634b0575556bb6a526b)
(br 143
(pk 6 26 0x23c5ac0d294947e4b40bbe6be7f319109b4214b0cf88ff1c1bec21af99cf3e0dceaf376fcb747c269123eabbc1561a2fd23c420e5f)
(br 155
(pk 7 17 0x10636bcdd2af2773abf8eeeb44d5ec7875d7080e1af0eaf4933fb9a95f3ccf3afab087c00f3c2f1ba2aba67bbc6eff10a3d0b9de0b882eee2ea363ba5376cf0bdde1aa36a285c6e4bffbaec94463ff9ba68fe7787)
(br 188
(pk 7 27 0x1091a47f3ca3fe89eb3ae15914f6126787947f5ae1bb3d449ad74a844cf773bec30df8a358c8dcfeb60106c3687845292ac6f77a049ac73bbcb8efcffa5348f4d72271c78d636d1454a9f516fb5565c9000e3866a3bf06b5d1e9261771b6bb4a8f7a8c39eea8d3bf7a154dcef335d267f)
(pk 9 34 0x69cec2906e660ae7abd63f0ef93ca0e9433694799efe10bb9394234e852cb52a3e216109ac9ba0ffc83e6a03cffcd163b312e83a668934e7890dd0e7f1fa028583e83510fffc3744e5751ef052d8ecfff27993a3f18d6cf2ba9495c2b0239a4dceefa027b42c0e0f0509ecb07d1a9710a3eea5726ac84d455502666ec305e7a079a7e65b7d45035f6ff756381c0782ae50ad49dce74350395c5d3dbb8a3c7a1ff544e32c2213ea2a2d06a26f0477e8b7e0d9ac5a7d45a28fde5028f3fb1c13252a10a455474cb451b81ffeddbc8fd542d0ecb8c26fd46493092881221370d3934d357aef8c46a44476ed1f269dc7ef38c0fbf01c373edff7352b9f554173c3a2a04bae4e41f10c82884e4c21cf3a28e382e7714518f0f56bc791e63aad2739ff8e54cb3d9a415d4fae2834a558716e59a22145aab6f349f6f8c5d19452abbbae49655514f43aa205aa0d84d0eef9adfac36d))))))
(br 154
(br 171
(pk 9 34 0xc428e4ee6f20a2f193d5e9a6dda36eb8ea6a2f48d92a8ac964b9bcc36b18176785e95bc4b3bd9302fc717af61cc5d5ce39edaebbcb93a74d1b4192dad36f4da706c5e82f8d30c6f1695fbe4f8420bf992f1cc73783cda9b02f142c6b331378fe49f678841ee2794b572f86b0ac0284e00476e9306107abd1bc7305f917a4a5f42cae3325f7c0d35a4a2b78def6f4c37e9c3aea13cbef29751c93dc9a0ceedd96fdc4b63fe8f33e4f8fd06f273851d94a773a41bd9243f1c96fef863ba3bcf3ce9cdacbeb81b203e4549706d9eef8168ac06f8e532c7ab977c13b6b52ecf16eb805cf49c706d8b18545ec09c58eefa167b7dbbcae2ba167b7fa15bbe077a60963e06d731d25c604f21a194f8520e0805d1de9834fc6f0cb9854cca395d0242678eb692f8cbf1e6bbcb0331c5e2d3d814b907c4f7969c6f16815ecc8f211926ed192d058cbe63b5e6e84159492906c77794946d9eea2a04e37b1cefa5981c79fea3b4ea13b9f518ad01051d8ebca0f5c199ac13d767fbd9ae8f5f7f)
(br 172
(pk 7 27 0x1dce6fbe777c14e7149ed3e1b6227d42ddee70395d27050799a9ed0429595b18c1b9f733e98a1777cf6415b2b872c539ce79f45cad39ccc35a5bd8f3e2ec593ec60ae2091eba9acec3e92cd73ec71bce8af9f35b032d95e96333da2d0615aecaf31ab98c3c69e21503af93e5b0547aeb1eef42d8e0f576d73d8cfc8150da5bcb682c6a35767ba1)
(br 155
(pk 5 20 0x21677094b1bc888fcf62d1de851eead73aa0f152b034a5df03854d66d)
(pk 9 36 0xbd47fdc5e92a840e3f77dfa2d3da05bbcceeea0f8c8f5c373a2a2c0e9356067b41883d78f2b8ec7e05cb24f926f1b2b4508bcf68319479bb46727818fdd65c10abd06f2570ab2a33b86f1c9157457877ae2f66d4707dc3796068b6568363f4195dcf779422a731a4df996d633a11e1e3f2bae51a7716bf5b45eb7ef28106b98e78e8fdd7791b8cdb87fcd878bdcf06c2a961dfb358cc3ee39e5b530c5ea4ad6f32d27518cbca85e99dcc70d8bd178fc21d70cb5d0d0a1902987c45215dbff1f995d86b2b513b7eb906e288e494f2afd79b0847bb5bc5ef4c1b03b5d4557e5b8bd408fd362dc0c7275e815ca859e65bdd469633d2c4b0d215726bf3fba13ba92f02d3e381e1a63d18965e9acc70dd15861857386588f4d2a32daba4d9020d8359eeaf215bf22968a95e662352c779b1ad961719e40187c7e634b319208f065b35f2d160d638ed1398bfc12571de213145f111f9828ccd7a301be25b9b40e619f5270540abb3d28e4906e2573f033af24c7e6a317a0da0314cfc67dd2e3f63638355e418cd4767b75e5bce98f45eb2b4d7aefac7cf9ae0175d033e5a4b6fca19b77cd729))))
(br 174
(br 160
(pk 8 25 0x6e5fffb6c18edc96922bd195665f39f44a08dca35709c9cf6dfbbcefa237bbe8589fea1afb10bd395dc37d9ec0ea30dfab0bbc6faa69d3f42415b3c5ea1392c57054f83ea30c8bdb50ace61a69cdc04fde352a17d8df8e2ac55e33a61547dcc2f7a675a389755e9d9e0d258dea21e4f93ffeaed2e6245e6e702a273a6067613d7014754affe6825575e707c0e41d1946b68b491c6edd5629427649a27277d8e622e7e6d73887c0e239ec2942742ce73733c6f8c3b0461d76921bb1d10e997bd428f55c46eea23f3ed497a30e547fcaaaec298b333ed46375286ae1956d7315942d275f)
(br 155
(pk 6 17 0x2c92d841da717442a359c72a04e9be2ed8eef91169cc65dc3189eb5ce314394d296bb04d4b3a1215)
(br 159
(pk 8 26 0x21e312646e7b168baefaa84cae8f82de42ff5923f468a75927f068a895a306c1aa5051d3d22a58c33e85e392de7924abb7a88e50144b3d06b20a6ed291608064579714fb3ffc9f3b2d876d205fb786454aeff1e84c179c828acf64f0c90a456513bbd2bbfc03448f4eeb95d89724fa4fb9d0493c75c95572ab482de15d5344b228965da6e31a53eaa01bfd163b63393405bb176418925f381534eb144d34b8b9c1b59053d224e915275b27d9e57025368e1)
(br 202
(pk 0 0 0x0)
(br 90
(pk 8 18 0x4f2dc72f20934a8d25445f92c26054fe88abdd40697a51ebd01509542bda069b8fec3037bd1f71baac0acb70575216d78af7ba84bd30cbf11149c5f9fc1493ab8b46fa77787b8442f413854372fc2fc0a1e88888a3e2f42ba734efb9a466ae36a434263d8102a0dba075799a8fe548ad02131eba8457b5509fd5e739536b470bf51dbb1de78cfe664eb4636a5ea5bdce8f8baa37b82fc8ac42b7b7a9fd42953ad79ef02bc719e3f1efa76d5af4e78e9be131eb6eaf3fe8d42374b9f)
(pk 9 27 0x5e8555e3f06c3d04ea2b4a9ed9356ece9926bd4178f56eaec3db4769c1a5aef0551147ce78115c659efc60c71830d1b716839072adf998ad0702738cc04059f92a80851d338efc95810eadc6534cf3fd3414d2a5108baa3087778c0a0771ef202734d49190f78c7f0806c810a2a571ba4ff71c8bf69d8d1f268f55da855ec30224d36eaedb5175423dc719626a57986f46ef0571c2268276387ac63950abb2d69cc35767c137dc2d391be57814a8aa37217357fa17490dd34374442a1bf331853ee0df1c26fe158810022b47105d138adea56d442dd8ec303e288997fa8c0e2a2ff4f3ec79704d3bd19b8f33a78493b0c3f65986a1187e52aa23b6ed5d7f69ccc31539d1a2b9ce6619ecf922a151c0ed39ee398867c26c757546fed06854d4860661cfa8ac2bcf74ab1bd2c7351ba86ea33bdc604e63ea2ff099e1575618dbe3cfabc0d9f83df67b557f))))))
(br 186
(br 160
(br 171
(pk 7 20 0x7d3fc82f73ceaec2938c55547d4afb8bddeeac68346d2e8287cb05e262e799df976316ba9d064aa3783799d0b6e5fea30a73cc67d9d2cffb5dc3455f1ff731633c6d57a28bcc8eb8640ce1b4ccfea622327aeff593b39a5d24652de6d7ab863b1d02f03915a5bd42ea2d205d056fd303857ae6d6360bf9328d279d44ded)
(br 177
(pk 8 22 0x4bb7e2dff8257cf68ba57697a30a719f50eb92cebb860d3727605b1b8a2747c89dc39741322d97e2a49547fe7e5a84d60fa0dc3e6177ce393679a5c36b8cb9a5da6d39ad1b9f1135546666fd3e4b359b5d5257dc6d4995b8464cbd3a6bac8eb88bb7833249ccc5d85baf41a849baa04ee2aec00f339c3e1ad9772c2929877e089af473e17acad57673b9ef473ab0e455f27cd373b3dae01a4adf80177a5f597f9d91648bc0cfffa85e2e9f51262e1a3ecf5919377ad713)
(pk 8 31 0x39a8ee44744e5703b7e2acbd18867c29633a7d73a25c33da165703c5591062117992a92e7b51bf68596576d0ab97420700d8dc335c381f1743472664962f4fae19a784179cd6f3c73cbcb78b9679d1bd0b1ca1ea725c55d095d9f09ce68aa3591941b9d84c6837dbbf2ff7114ea2c5dc104f33c15656c42896b8c865f5160d7dcd874832a986e513abe7d5d90614ca24b908866299fae3977a76173cf3ea9ccb25dcf3e8ad73b45a0ed4c2be19f07cc5ae707ccfe1b1b6a5514aca0a2516a33311f9f1997c9b97ff0fb3e8b24ff13754ff1da2e5aca37b52fabd18ac63aee8c67a0657054fcb9b56b399d27fefa82f4510a94fa827b77b865f592bb8a362ea3ed74da259eff13)))
(br 180
(br 216
(pk 7 21 0x5bf2e20a625798a6a5476696bd399c7fcbb39cc8ff7716e3eb9dd3fe48c614c7764a95dee8523b6ec113d3ee3d5763346417f82fa33dc1b1db9c6411bec689b27f8b6ffe639f27ba732ba89a58f7edd842c70b9566f9fe667382630d827f139363222ddae5646f17f467fc99725cf37206d0f46924d3ddf46ef3553778cee7d050f6bdc4f30fd66c1f)
(br 165
(pk 8 26 0x1f2d8e50343604f0e0d0bc0b3eb86e717cfa8ac4d23d0ccd906ee31fea6f9a8cd241a81b07cc0d039ba88727cc75c33eb55e9c3dd03ab8b7c7ee12adbb030681fee14dda13bf84b1f427b12bf772bf0bf70f0888536b35a5b029dfbd1d47b5deec445881b17c940d1b88055db6f77ada8f41e86dce8ce7c37351a93939139c7d09c3d4d39a5c475739be81f39f263b6ec11348cc65dc57ed6ef49a495c436143d96f0c80be6217fb7684e734d51bdc97925d37e191abbc96004058d30741ddbb03168d33f0fdf449607c9ab80e6e01c7a3545620385af)
(pk 9 28 0x9c14b6ef07beeaf511b7186e5d7f8d2d31fd88af5f8dbc52466e6553ad7828f48fe585265cdf389d9965d0289e69955f40f5f5179000f9311d0b8865c2114ad8b676324d28d7d164106df473e4c15175f815fb41db7f2e3d7326b1318cb7fbbcf0c73cbe1ab9bcbfb40e2ec92d7a55ec6f623749c1a6d4aa16ef038bb15f9ebe13d128b0d437f209e3707b2f980b2f80d51fdd072cee0da6b412ef17437b397be77d798c1d6ccb5145bf68ef82fa28d8b9abdec65b1e3fe5cb9b2b5b54b7903590447aaec0bd4efd79df8f95f8ceae6072be547d2ec7662e73db8a8ad864bbaf462e673ff109f7ea7d25ce772d79cce71f19bb71896dce077fb6e5f2883d96efaa2d95f82b5d6c5637f3f20bd1f6782a6b5ade7b57e4441afd0cf76b91116dcf309e57766c1fff706c93d1f2dbeb6b755e5758c9ad196fd5e92574bafd5534cc5cc665a2d865f5ce69556319b99a6621f)))
(br 90
(br 164
(pk 8 28 0x136a31cd05b7a6d93cfe773e8bd12738ae724f7e87b6bba31df7a5280882bf52ee68f97eda9320bc5f834fefd46d1f7b82f34da452acad24f6de2e88e8939c57ea1d1f70cfa3b3173ac8cebd1c4c9c33496c770ed7adbc22717fddc37ff3169fdfa45a3b928daf52c6d4ae45fb5e902e0d7e92d25168d4a3eaed2e813daae871ff2bb3af249e4fd1f357a541122c951ca3fd3f89bef52c49ef505469bee68fbdca3a5685f96814af089ecc82d2fd5d32613737c1f7b9a4c0cb97ba36dbc5d9dd24430eef47bf139cf75777613)
(br 165
(pk 8 21 0xdaf357a3e32e724f6ec263af686b6f2da17051d8cd4acf1d738c92dfcc6b4a83d063317a7f51da742b2ba8ebc5e24f04604f2732e8409ef3956d4d2133e988e78523b6ec66e4e60bd325cf34b78bc33460bf764b32b511013ae5cee6cf9be8f934b917605ee1cf4e733a34bfa15abb36ef22f1b7fd51a95a36e7b51125874ff4d4509c08efbd1cf02733a39c522ffb9c754af684c77d436e88abc5aa568013591422d7a73cf099278cb76a34df3da0bdcd46f7259932487aff4d69a632617a3e97e60bdee80b3c9a3a3b3aae4c91f731d7f68edfe739ad1934b8ba3d0bebc57055b77)
(pk 8 24 0x7fbc9b7857396cd2c0255b694a92aefb778fecf03f25fe0d1bddf44920a956597d478892da72126882812645e6ddfa7740c9409029ba4e1a8e40ee3540d71dd0fe64c4764d8719b99f5f73d1f1f72cd2640357e058f5240bcc9139bff392bc544267519aa3fcd6ca33e9357cb2dbc42a534ae505d4ee48f3b7407e7a44428ff3e696fe8f8522111cfae2820736a44e7e4f639315b0a365eebffe5565bc945ec728f84c7a5bdd877c4277732db9dfe49eda96ec2fa9e5cea59e77361e42a27417549349fe1205dbd55ce5b2adb466e65a67851c0d5eda026a143aaaf28747c5a8db76b97bba9bbec1a01a16ef07a04726dc6f736b)))
(br 164
(pk 7 21 0x4fe3cee67cc6da92852f9730e3edc6e41a92abcdc0df7aa24bb89cfcddea1d252e695dc19174c565cec6970a05a2ffdd8a5b96321613e7599b06f72390ebdd0e4acfa8ac0b8006e79304566363bc917bf7ee4d47cae91ba3)
(pk 9 30 0x28eaf370a8566ba65aba4aa9c93ca9ee0739c1a8abe7c0f84e2d93f5e85980428242ffcbed09c0eef815bb4bbc9bcd95e4ba373e06d177d0e579b802a804a3a1580117e51e5cc5cc7acf46dbf03a6f032541a72514dbd9bf039374546be5794467f30a85800bc879657c6928fa9099b2bd2a5f7da315ad24e1a0f8bff639378da3b72f9bf9f6dc0a109af44212e28b9b17e1aa4ea57d81d0e395582ee3191bb9988eee69f7f8ea37de8e4da733d398f4db8df467b83529bb50ab7d8de07ef63e962173739f7c1e0f8ea54f33e6d36eaebaaa82f125217351e96e8945717e853da8acb65562d32102d154a44f020bb5645c417ca837dde0be158dbb6baa5615aade9ad6d5542f0dbf50047db9679144c6f1b0a38a15e5fd9c46f0e2366e36f461085374f4710a0581b902c2e6edb5ea5b249c957c957ec1da700a0fa56e46e96f06d25b51786eaa3b3d6795d0d1eed38ccd39cd104ce2aa6239aec758d9a61caf704573fa5789a2f4b9939f13f8d7c24d11eea215b7be24afb82f0b3eb2af7e8dcbe1e42e0fa08baab1bdaccf393773be6f7f)))))
(br 164
(pk 8 37 0x1fdaeafe7d05273b9ec02eff54e9b42c1e37a5d022d46b76e455f26fd0e52d5d8b99f32235b3e112f8feaf6d1df291bd1a3febd180d816720a32a30e5ec7e0f2fabdee1fc564909ccbe692f293bf7ee084e41e9f1ed7f59497eabbc61033e17ec6ba7c29b427c39ae0a03e7c13fedc509fee8292c64d590d0f61ef20d1fabdf617b8adc5937dee44c2ac05fdce9b749a8d0a5f2dc7b67d64c17cd68fd5e85c7b5f709493dcaea8c5a817e834b921fee5b84f5cbf)
(br 155
(pk 7 20 0xb6c7360fc23f55a33f9ad14123a2fd063f62077d8ffdf791efae633931b6873c43ffa8ec5da2c4385c5c3348f4fad7451c9367cef16e7c2a7b3ec09bf3fbbd3e856d771079eefbaf)
(br 153
(pk 6 27 0x1ae496b2dcd7fd59306cf777d0b3d9b7bc6f70cc5ae2145632ac94ae07713da0d538e27fcdb93e692c696259681b444c6daaec1a796b3991adcb0afe05e77499f06fec4baf7dcab)
(br 163
(pk 8 26 0x6b8d757cf9113119a177f7d8de859ec0f98cede40b7e876dd30d2c0fbf6a73da7eadabc6f0f1fe2caf07f7956ef9029faa3bf35b5dfdd033effddfcc2af564f73d8ecb2b74147ce70e75f23df9ce6664d6bfaa85b4b10bc9ec93cd33e8ae0afb42f5e7f2cadd540e731f67c7a7baa81cb775529315a09ff9c55aedce3d3a61487dfb824299f0d5bb59679fe2c7643acb1d743efce2e49ce5cee884c8d2fed39f7d0524afeacf3ddfe08905f4b73da1d3475e60ee1ffab207f97347dde5786c0fa5f9caf3f6cfad93f0e76a6162d83c282b40a76e64273b139d5c63e8058559dd1d8d3ce73adcf67f438d3c63effc4e1)
(pk 8 37 0x2ad9068b65b8bdc5b0f2ba49af5e6149c2b86444962169de5aefb86a85683778610585fb02bf98abc7dc44af3085cbe6df8fb984fe150ac431535a65d79f65db3d4a638c32f9a4a80b5d5e158cc72769ff4109ff8cc628781dc5c622fea36a51fadb3cae62156b8387e05dd078d7412d3934340daf405bf3fc52bf195f96832592762640ad23e996ff0e085f40d4c9f6b7ed7318a291fa87793ed622ea8a5707c87e6091fb7709ed31d78727273f8ff0eba737d3481f579916f5c8e6599893a1c7e3b6ba6269198c9cc284dfc9afba05f60fe20fc1e1f57c99f30f7c0a7b9b749d25c58cae9f57b0bbe3f87bbdf655d5)))))))))
(br 146
(br 165
(br 154
(br 174
(pk 8 32 0x7392323a59844d3807056044b52e8567b51b1eb3dd4f2db98ef274d1b726eae681716702fbb4e0f8f4dbfa6ef197cc2a95a12ecbdf82abb495defbb0d1b0c996b1cf68f70318602f3d1b52b58e3f5158f43636f49cb1dba4e7389c0e7d051d8bc6be9ce3f77b9020fe041b0020f41596ec741beef4f8acd0acdb82a2240a271db90664cc30d250735cb7b605c67365bee8b0b7b6b31da4e65c5679678c0e331fab8dba3661b9db517ec646f4e96061cb83e645433ae1d73bdc83e6711786eae3338b498ebe3cc27ed8fc84e6bbde360d9241d61bff9b03576a51f6a9456f48a37c47697ea07829cf8b4e2bf7a733304527038ece665bfdd9d7181f2b8ec24c7155ea59bcf24446f258547ee4ce999f818366fcf437e37f33ce27f67b4ea38b501d71ee817268cc0e81633bdc0c1baf)
(pk 9 39 0xf690acfbf3215e3bfb52977b6ae2004de22b0e5727d4ee3d6d688d3dde9bca52ab781da76d7b65a40d9ee284ea9c5fa526dc3569c1261a35272b9bcd689c0e69528223ae3bdd9e40c67ae63a2c13242d32f9b3c3c005ae96635745765f6598bec6e3307a4e07493bb195d7a6093b66f2d26baa8e5d067b61bc37b7630cef577affe6658dc4777a0cd21a95d8ccd24925777e9c96938254767c941f7eec71f9bcedc51db8a5a41f135a4e4b4959e93fa638bcd74954e74d290df9306df730cef6600590b19bd15b536ef23b1d046fa45cea56a521ca22b6d69d37263deac0cee179036792dfc732d6ba521ca92dad0bebcedb8efcea3b6eefea5696a456f60169daefd3b6096dc0dbf55cedc6d473ef818bd6d69db3f0e5778d73201769d1b3b95d25ccdbbbcbe377d968ffbf0b4efc40a6dffa6973b885a96939eea3879017de7935662a036a88a15fddadfad3abf1744746cf6b0342744e39bd1a0f0e51eb6b5804db9dcc36fc378bc5fa5215970360dc672569c395b5ac6e2f25747a17b0325acc141bc781))
(br 119
(pk 8 26 0x8ffe6107717e95d54038afb22c7999966e913e9179c147467a5169a4c4dedf83efd46a04d6aeddb5557badb54958e1086f7f6d492e3228101615ce6ed96cd7a91b19f962aa3bac5f95cb4050d8b502af6fdc4aec732d2cc5ce66aedace3c91d383edfd7f88dcfa3fab867f71fdc42f759f4c74e32d5cbf15d9a885796159ce75539f88cec4428fb3cf6e333e9de619a68e20a056e5817ec1671afcfa16c937eae393cf34d1b5576e3f99ce73b897c6623f539dfc0e08884ee693a1bd8f471f7c29a10b17b924520befe593e26b5549e66edddf71d72dc442c9e17b866648e9cff089d4660e2fd295e337103c686946c545f969d4fe0a4c568f0a45a5be7399d31f7e632a3b)
(br 98
(pk 9 34 0xc7bf69f6afb796d6a6f825c400b9377a2fc140ab7ece0045fa6fbbd7266bfb9eecf490edcff1d09927825271b82a4b89bcd6253864a3f70d158bf6d6803b5e1007aa8e9740abcc201ed4dba36135782f551d1f24f679bf3a2e99c456c0c29222d38014b849e114df57545633993409dc34b9b3a362f1c7988ad029147ce981c142692bfb493cee32e4ecccb7dcffdaf7ad7c70c8005eed3b6b44569295d1a6b1df7e2fd8e7502e4d9e2e86b40b3b080b8576766aa39b55282502c767852928bf0388e7d45727fe37ffe877ea8e238ee319ebddea4a587131d3c9198aeab7abde9b3d4740efc57ef097cbd38cf9889f2c01096d3f1d6f32cc7e4bf36a69bc9f40363386ab24aa663532dde1ab49a70eed5bf4532733882d143744b5d4a3f32cf035f257a0f19851dec94456a3a4e7fefcc32e61eab30ab5dce73992ab498ce9b5cc4e92789c428dfa5a5cccaf1d0aaabcba82b9c66e3a730bb6d759a05c334b2c14fae215ef078f)
(br 84
(br 214
(pk 6 19 0x197d55392cfdf2092fbbd27713dd667e86f3b61e9bece2fcf749d9eef2d3c86d2e1bff7b6149ee2fc351758de581a5d66cf49dc413552a81)
(pk 9 27 0x194506eaea2832283817f437f27dcbd3eea7cb19c72aa9cfbc450a85d45f621438dcfd077786cde22b7100265bf4e6378dc540e01747c19fd710882b59cae5a03ff70c8efea17eaf4c02e66ae605fe9f564c888bb44e5fdd8dc290d8cc1d153dc765a1981ffc2d2286c6a1546455cea9cdb9ac40553bbc5d86c1eabd7f4fdef432112bac9f91d5115937f8cc456004ae2d9291554bf000f6cba108038a672f8df187d0071555060fea2ae307198b4bf2a49c07aa330abee16990a4ae0a3eb397c6ee24465c018768a81778cc89c36e6715f1563054d27dce84466a33950ec94ae3d0c600bfdccb65c66a03c1a1ce2b0583c0daf92503ab9c429b53dd8e170af4dc9299f50e9dd15c40a86f98ba6233ef72f08ce2e9ad8c09e0f836ef3f59c7bf1150541fe62e8f75719f1997c9e11ae36ef52a928bf4b0eb961b1ba4a65c2e3317a57258bfaf1cd57ae30a8110724a66e2afc2ef6068568d9b735871eafbcb7781d8df6d4de0f511b802b0de888bf0ddf68dcdf59895314522e317f96ef2d1d5978509d5eaaa9cbd0cfbdeb))
(pk 8 27 0xe2e73e995ae5776d1b16a54eeb34a46f015ef848f73849aec3facf11beafe71331cf0c381c76ce9ee8f83e07419942dea55139f0dba3dd7ca3ce14b3de59ce7d6349d885c1dae6392d290066385af9e6933cedf54bb863d73f263a83816954b80f12f289cce656b806e19a5cfb786599e3eb0e8a867cc69cf740a3d7cb689d4476e71b8cf88cee72f8a4fa1f6b5d2e51e27dc749113d4cb2389391d142a0e753df88e7c6945f85271693e8ca03c53116c918fa9ee11d5d6378b5678f1b236c68a927330f1ea75d7ed914facf3ddcdc4975ffbfe3f4fe7d70dde854effe3bf39278f4aee20a87494e519)))))
(br 159
(br 119
(pk 3 2 0x92d273c1)
(br 174
(pk 9 30 0x61049250449be2591fcbc2dfe3134548208d5a6973b760e44483939043521a1e0345493e1222610aede6942b515b4e09ff06f87d3065350ac7aa56363a8adbb46cd2d38241597fb83b04fb83941f1b863b738bc4dea25897bf7baa84b31d28ca2b044dc214b769770c351d0e9862b86dde79ced226f542b1fb42476ae637dc2864018eb9c4b7bc155750542bd70ef79e0b2c125b55a6905e233dae96c6156ed2eea32ab24a20a95e49a4b6e70021a60a4d5a6b7aa8519e5fe30541415213231850cb3ead63956af69d5421c0d272ba95248170880b56a492b8fa82b0ac5115726929731a68cbaaab3d81efec9c5b7a4b1a36970482d9b18452de444ca7bb768924f3a661b6a8a4d1751b750e8aa158afc4d7a2b2ba1eb5ebb3195dc4f76935cc904124dfc60176fc2a962584b5b04addbf26b1e787adfa09a5d417e3c0c33660cf99293)
(br 171
(pk 8 19 0xaf41a2d0442d7b8221a0bd35c40105b07ac3def90319c072d43b27885c5cf2e000f5837192d0ee31b18e8d91144e5725a52b3cb17436ef4a243b2b9d2ea57f8a8289a41e71d8ce66ad4939c078471816f1a8f5158c2956822ae17b2503421cf45726eb2fc57b27bfe5fbe3ec9b263a270503b5d054a870abfd56b89029a92e7ea55f51f903496367bbe0db031752e0edd562eb581117a5292acccf811ee2a93)
(pk 9 38 0xd631a8a1dc52935cb8541bbf17e08bd61e93bce59ec7e8771824d4aa04148d9bf31d9f445a6b11bfa9381d86bd02aa594d18632f0f7cca565ddec94cb6fcd655a4aefa5502ef7d3236c29630997abd1740eea5e9b5d5f257b9859ec70d98cab60a16938e99e41c27e8681af737f8e614d04b1dbc106efcf71d571978e6f984547ee309a287712bc1a6b6edc4820de13255ad21eff4510052ca3bf8d137f1b7e5a4188aaee742e8a4f649287ba38ee26917a2d0a63d56700131f188ad4717a1525aa80fd5bbf051a892cbc916504217d683fa3b749c65c50e1e41c0251790aa3b567a362e84dbb637d0adc4b528d6ba960117acea3b4edad157bfc724e350f5fe0a6724f7b581aa9dcc34094504d2770d75d29156d61517e156ff9d307d09c65e476155973a9409cb6382e10d956b1b2dd4aab0357655abdd71a26b70bfd352bd493))))
(br 160
(br 194
(pk 0 0 0x0)
(br 119
(pk 4 6 0xdd339b8523b6fc6733)
(br 214
(pk 7 27 0xf59609036895c763aaaeb8d0b0380ecbfd73a4e41e6870340e2a2ad075967b1e273ad932ad2a86b1c6a1e167d4964e4e1e8d5517e05bf4c757af17dec67d13259349d1381dfea22fda70d42af4dfb2e25ac9ada777dfa5711daea4e85b863fcc347c3c5dc50bab751c294b98f54cb152535e0f914b4f66655dd49)
(pk 9 33 0x3359678090887bd585568cb9a1604af8de8fb6a4b0071ccb1b8ab398ff64bbee394ebb5a0459f5463e9c1b5e67b1b9a09ec0e8311595df71aef4832fddf0be093703a16fb03719e5abd0b4180207732ad606cfefbbd36e33d98abc2fbef0207bae18ec1f2eea6efb303d74dbacc1b99e149039857c6a77c6857b2d25062144eda8c9864955b865cdddeba92781eaa8e37bd325c940dfd60aa8ec298e2fe5996970e32cbf04d637a1c76aacf2f42ad5530c0149476af737567fd20bf564c35415c402c00b3dfa85e1ef3f5edb5a7dcdc321a710f77a40c322a7ebef1b20c975a2165fe077a7d4ff8d06802b00ff6570dd8f74eb54377b013f783f2ccbd74a4de24f77e392522b31c0100f87a8837ee33fd59b6b496eff6ce68d3bdb79edc42b5fafb197070edd39abc120da406afa1c1d847bd2932fbe07c186f85db7eb74af8cc6dd43c4e76f4e0a9966e0e1bb2cc9061bc3bf41e1bf7a8eaf0a054397e1171845df19fbccbcf7ebb657717d9cc54c7730a8333492d))))
(br 155
(br 170
(pk 8 23 0x685a24fa99c26153e80b7bb868a4d05a0b70c1b779d31efbf33abf513a65c3ab8f71c8dd542afb24d168a0e52b1c7eebfe778de3c2da0d8e1d5741770c9a53541ff84fe637f960d98649bed8e558f269cc5009d09e13059ae6784e6388de61b6fcdac7b4e83d5155fa8f114b96877fb4ee4cfe49a3c2ae22911b8dde76e3fe41d2ba92ba1384d1f26a1c47488b704033e9df69cae7f31b38262bb387906c81e578948965ce950e52f1cb03c7fcb26a951ed3bbeabf6e65d10223fb389b37d1e5758944938a638afd4670f0381b1e85675e271afd0e7436f670aefcf715e15a1dc452489d76f3498a1ceead)
(pk 9 30 0x21c5716e383463935030e09efe661ea77d868a6ed95fe06c0de392d66ef956235ad665a41037d70985d6049a16cb8c79725c9718ae737b8ed149a977524c12ff150b58e17e96814a566150361cc6ca632be141b385a5763d79064b618f18fde3b73ebed555ec20f8550ba168a871978c123b77d9f4cb060e3382bf6b2950d4d7ccf625b09852b1eefe79070b1f830d2c7ad3a176fd5f1e9331d520df75f9dead12c099861fbf7b8b31ec7417df5056d28961b0481b049b964ee3a478eccf8cd3127d44b3ba0b5d6b8e8a824cbe403cd20db1d863c0f37baf3793dd5f8ecee8a67e2659c8efe371073cbec291d6b83e1c659d5bf3592ead0f2dd0b4392659afcf6fb555281c13250678aa5aad12f1a4acb750d9eccb3907abb3ab58d7ae25e157075005015a138254769f9a28529563f11d494f62bd51b8ed5f8e40f16fe5905e9a94b6f59bbdae210ab7e1dba4a55a2583d2b5cc7d52e4d77a3e0b8d1))
(br 151
(pk 0 0 0x0)
(br 214
(pk 6 21 0x9279c68a198a4c7bb348eab8bb45a092c1be85cfecbe61a866aae98ec5133ff391955a7b716e9ba1e3d)
(pk 9 32 0xe6753a75c673aec09cc61f1d5fb05af525478542207de6498c521ee37761d73ba63b114cdf67bff1fb54fa94957bd25fe6309b1e0917a70d4ef573d9dff65a23673aa3a5a7f8a8ec9bdf32dba6dec726acb9d4a17bb62cdb7e3ab4453bc40eb6fc756a2bb6421dbdc3389c2e53a1dfb71c776c3aae7d8fc0313c97210262a272287cc7e18283b1e6b06dd514343ae77d65a0d17cc3aab50696f63237967b9962b41b2ba089e7a8aee283a54bc10c36b6595d045c31d8fdb7b192e61d2a0cc8aed724a086455ddf63bbd39fa9bddb6bd358c98f51a62619375f99030de114b82141b9f5ce7db7264d1ea5d671e3ef1eef45e386d60892cee2d5995d0d8cb036cb35e3f35952b9f6f03604cb35a0c7e8106ddf30d1a6396a5ddb32757f9d5dcffe745269d63c0d25b4e7a814be3dd106a3c7bbe28fae3d00282b42b77dd492b592cae9036013be38665a97cf3868ac6cb4bbc98efb241bc1a88a52a38522d045df6b78cdc4733a12ef1fa0cf7679568115370eb751eb70f26625bc9615f2cf06d805ade25c1a2c79e58185e3b4541bbec020de380ac70dbb9d581e5a2cddfd5e93)))))))
(br 154
(br 136
(br 165
(pk 8 30 0xe9375e6386a8c5f8c99868d69fee4d005c7378c9b9346b77f70e554e8db5854ae9886ee7ceff1dd715ed74663e79cec51b3be5c0a2a191f8bf0d5a706824af13815a49792c624eb97d27358dc7298eddaba576976ecee8d6331fd2d06bea14c4bd0b4976b8102a8df3348cb9c749ac60a2f6846b40a85967d5786c7dc36c7179aefba05c7dc2f26e3e0650ca42d4b1e5de0f4197dfee18eccb07e95ce358cb151b4e388441d13815a4e6ae05c6925a0ded9290b7b7bf399cc8344d5113a6504b1be0526495a928924be8ca15818808ea252433c3fbe79014e538ffa2700ca53b1cf5d25c9b03679f92dedda587589ce2c8ba315c65a4cfc66ba95ccd2c7ce0fb06e70a437215752a2734c15240e15a3b49d01158f)
(pk 8 32 0x2ba0dcd5f9a6e7348d32e479fa4a06d06a90fc29e43c97c6ef12fec55b58aeef81eab3ba4e920903bf414a9068de8157b1cb4c0caf9e0544e8da0bfd247e0fb84a8d1bc7068febb17a4d76c09cc70aefab44f41a2d96fb1fbc92c81a0b8ba910b4dec0d0b7795d021dedb587e8348bfde45d6de92a545c634dde2a0498d8e21415703af8da3a2f15d8ea3a27027779ac1eb92068d91eda5f26e79db31af8bd26b2d52106fb9f681384f7fd5b1e6b97371a58c6b2bf6dfac72adeacf6dc8f23d5dc4a907b19352e222159e3b35bbd6e157f72592e8d36e7b06dbb2ac818ff4eefa4a2d2bd521551c6f7ea041e94934ee6b77b1d9fbf3a829afe55e17855cefb4b8367ff6e6c2ebb63a97a1))
(br 171
(br 174
(pk 9 30 0x791ae51b2f96238ee2210cffc26eb84472c65f2618f7ee2f60c96feb4c31ebfcfa3a63aa4e7c98bc32aea95a04e10844e4eca8dd49f1bf3cb2772e5f18e3a01b03175252215a570459e6d59e9a4bd71eba9e68d168a2f4fc0bfcf3c1a55a04123bc72bbbccaff69c7a4bd94551bbd7546c3612e548253e2126a447604af8345e0bcf45bf70f636eb8c4d22ffb1d99fee24d1ef6c15e5f4e4d00dba8b452f8fc2b430ddf49fc9c5df3e40ba060d56f0cd56454b76d662a35ebb3ad997c7a157f076082217a45fe8b1da48ca7cfee98dde608173f38f99f3248a5d5cff09117cbf3a515ead3fdcce4c5ed76569d3aa5e09fe6ef32ba8a8d8ff181508bf9ae7a35f9bad52a0b18fc2a96a31ccc67a327d70c763aeb457ea1bedf380a933e06fb640e3778ed0b3ed7d56b1)
(br 198
(pk 8 22 0x18efbb3c5e81b7f2063ef05ae13c2977d768115deb86bbe63b5c643ff3726c63b2a41aee06cf974774b116e1bbbad19679f684c757457017981652ee54b8a85a715ff4917b77ce31b35892d654bf476abed874fb02d165f418fdc45f7f1ff3de432f673571d0eead77592ac542e8ecaeed864ee7465334975a9f46d46e9975538cfa062b359d77c9602e36e6ab7b1ced8baeb75dfa19d9946c6eb5fa5358dcfa046b0d27cd7c7a10ba8d51ba80b87eefbf8821b3fbf493c1e3fbb8340fcfa84ab15e7319acaee8c8d8771f6dd681c14991da487f56b3d886f2addf7ea85f71ea34ee810fddaf36061d8d4895d65025f1db9cae865bb463d3beb98e02e35e3679291597)
(pk 9 42 0x39c755637935293fc7dc5488c8bac6b23cd77ccc6395365f4b78423ae4d72b3636b51c2ef39b54dc7fb83d67e3c098fb5a048fc37b5bc86840aa55c548159abb678169f1bcbd0045ba153679ab5240f82df67bfb815566f60602ea70e5002549ac3ae9f6c1b527b68ac7ae770cbea37dfaa6a61b5a342b2fd496ef9880b0ad25c40535a7c1f70c0e5f37805d93c5d5c8bc763d02e06795746b2fbbd89ed568fbf9418ccc5de74d967b47b72cba6b4d5e9abd77b31deade929971c4dbef1d031252acae7384b58d629377b7bfc0b0bb2c32896f17acf9853d8cdfe9381cde1bdd788457d6aad4bb3e361ae37e9b4e55ab35195d3d98b4e46e0d1c2b844d6eb4ab94808cfa0c540d4a6bde334182988457256b3cfdde9a8e57599862ae34ee94f7c6b0a88de621678f4eaee090a1bd8aa777c34378c5acae91bab41504ecf236f676ecc81bee9676c969232c676e7dccc553acd2577d2ffa15745617aad3da082fcf418aeee575253ef66418a9cd2cc55207683717319759725f762f98a22047ad3aa06cf6b55afd24f3b8abb325c086c76c0b236960ac0956ef837b2e5f1c8dd986c0dbdb5e84733e86fab47aa9c0ad6ea331585b32adc70db5cc762efabb7f)))
(pk 9 33 0x2be30f49619d759cf8531eef96cfbf311faf155ed744b823ce39b23f74e29bfb05a1f4247bef568331ee2f28377bed526b0e793bfb8a6cf6e6cb76c8bed8168157a02c734a4a75d741e358a413ce1d212684d696a05d79c53ef9e24f63c6c6b9add6bc9a159738a4f1e716ba809cdf74a69a322e323fad0cd41ad694bb61481e7606cbd16e4a8b0df96b340cdcf9367f76e09db4dee88b456e9fd8e46c7efb45e75186e84a52a566949edf65ba36217167abcd60f1edfd96edd5a1d62f31e934292bbec45cfbef9c7556a0dba7b0ec179330a1968a01903348cc7e75e2eb58db5bdb40a4aa11f6373e7b0b60aad358e7eda85033616b6a5d5e2cdaf3eab5ba334190326a5d05424bc728552dffe97c9b073cda481c1f1fcb87e39fc1b35937db03614ff07eaff9f14a4d6105ffc03405c35f85ddb03ff4e1c4e1a83e1d939fab6074d828693fe7109f45f148c8c34bc918e425f11cfa148ec591efd058b3e17454cb9fcec06cfc74c77f35a5c1285bf415cf56b1)))
(br 170
(br 174
(pk 9 33 0x6a03b105e86f17e3b10716bcaade6dc1aef9f7a61ee16d684d1ee3c159a73155ac8838e7d631bd7c06c1c9ac318fc466f2930b0ed5c3deb47f7e2f8dc3d7ff58e7be77d4aeb4fb9a2ccec70e68c289bae49e7139cb5bf32b5b5726cb1d8eabb174088845d44a2dc9a372de4443be566dd92de727ce7aa37f1c176c7be8f9d689a3d726956d6a15a3eddb09af2df46f4c968b913c80eb1d726b933daf2b308e39868f88582a481dc5e584226f0441ab54651f1197375afed49e1d1dbca7d46facbd325a2d1b47cc30ca4f48bad82b186a3a10040d97c46f99279469a8269399d1572a323be719e3e55d749150cdba51793755547bc1e15d8e8da79f294cf64c676714de70ce66739d8b2ad1bfa66386695059f02aacfc420e53e3b8e459b8ee440b965fea15d2b05fe2b97f2c14f6aa0f1b8dbc37f5a1a8f4efea0a89d8dd665e9ce4d38f41a6ea50787ebf56a84c73e3497cc4768a55f12098637a277950a882a176516260b75c00a2c5773816ef7fb194788ed12e18ebd3509de1a7110b0ca3d719499f47ddf4155af7)
(br 102
(br 214
(pk 8 28 0x715bee211d0a5ba8a82c4ae7b5faa5fd75a4a77744728b1db12bbc95d9b3764dbcb2c763a7263a6f095d71ab42ace616b2626974c77b2ad39e6df6e651db2dba7b4f8cbe946f9bb47f1f98ab439c7169ed8f58a2dd42cc7e2c43c022ab7ff761cbfdc5d746b3023b5ea0e441a28ac4fa2e9fc220f552bb88cde992c9a26993da2dcddce60ed551793907b2c57827b3f063cda88223330ffc5bfa7f0695c7e1fe8fd179ab4c3826928a16eb43cab52d551675a9ae2265495681e669b69c96a5495c4fe0d1560fa2548de0d8a855a1e7ee20d529fc1b61637dd369f31e389a69469f68c76e6be75b2c0d3ade2571f9f42aeb3e03d7d0b6de0fb1a6e093f464ff987)
(br 230
(pk 9 26 0x1c8eac0bb9cfa75e67eff9ce2ddc871c89956aa4774b592681a1bf339c17124d684a92f873367385905f4e70e2a755c935c50e8d63731eff688b5c89f58e6eaee643db65fe394946a496618342f1ea7d8ee64d1757254a37ad017c1733db72c6f4d1a323b5926b106a4737fc10d84cfd0689b0d9bfad3f4141a87a10734a39dfffa89f984f761982bb9425f548a98b1d8cc9897d7f4e4c54ae2548dd0eb29b1bc695f4f82a9a3b4589a340d1bd8e8d99331f18c8bae7b50593e8af965935ba69412f98abb45b1dfe64e8cc60ba6ed3b8a0add69520386c2966ad0686e2d3aead36e54fe9c32fe11f67c55aebfd50a7f9dfe377fa6d6085e2e9df1c0a43f965d18ff3ad3a80b867734dc8d38c6476b2c432e5ba943fa9f1300e85850d4be41a37fa6cfda26251fd80b8f427e868fda33e8eaadc2519479cf62dfcc69c8ab4fa2a391ea34c41ac74d28c26631611)
(br 222
(pk 7 21 0xdcebab4529071a0b552b837acdd3e771cf505457774440a7e55a775942cec55aa4eb19706ad131bb296315f5c706fce3ac709f5a15ddca915bc15fda57546daa0ac9bac779996573ac2a8cca2ed8dce3b4fb9c38ab5523b0575b1)
(br 178
(pk 5 11 0x6e5a6eab4375f513a03d7c270ee703687770abeb3b0b50f42f2fd)
(br 198
(pk 8 30 0x1ed75ae2c64136f77e62acbea307b88dead10e748dffeb3ad1345dc80a33049fe77f9291307e37e257175bb06da7057ea7fad208cc26ab573e41e79ead82e67255a06ce5f6e6975b2d1673aae8c551a82e05cdbb1c6f1934a6b4eee6c6302e80872e65f5595d11bce7da36bd39f2b5161361b95763d3881c7426327b515bc5d620cdc854ecfd37620f97d450785311370e44dfe0f69c89b18df2dc4e7451b9de1fd6633b3d94a0a82fb765a2465cc4246bba28edfec2e20f20cdd66ad1dcb3e7dd0fd7c1dfe97c1edd85d9f51c3f5)
(pk 8 30 0x79084dd8cb05ae4ae83153763f3512f9fe7273574d21498e5f3a057e8c8dead1e66cbe9f17464d56c38397d7e9e556b8a2dff7211173ce3939e082a036e9eccab2fb739f997d968ba32adc61fbe5f6a32fa139faff0682c0515ab4de73e3a2cc7285a732aad8dfef2a29f06e58fa5f4db8834e995bc1d2ac56c9997842ac29c8656e3c1574e6a31cb0a02b2ea22005e6c4cab4720ac773eb66d46ab4cd46689c427b1fa89a512c632e6dd48a2bedd05651641cb04dce76a7cbb877cde3b2cc739ff3f42674135f1f51b02ccad1de6ab5c387ea202a37f806e1875a4ee70cc9d6e31df98c3131dff4e71772c4153f6ad52b19fb0eb28b3b))))))
(br 94
(br 222
(pk 9 28 0x1653ea20f69d54ae0aaeca96bbac4027f1d6c7051ca7c26353a77c70552817ad0b193accc4739df5ba0f3d80e1dab4dcc79f21586cab57cab5ee7f85402eaec9a0fa163751591906dcd54f72fcd837c6394fbbf78f72139c6e2ec8877ab4f763109525f489d87b8d41b6384d3ea209851d8de77fb9ce0f44d0b109c9527b4f82fcacdf304df4e6ee0537174b63b498b11bc74f86e7bb5cdff59bf8d1bc07fb953feaee8c28a6ffd3e8d0166ea32a7bde993ef73d3fb8848a1be35f2ad4d8bb2daab74e9d9dd8a30383cd6ab47edfaaa450708def4c5d002d70bb5d9562afadc31dc384d130a90bbba4b1917cc09acc6b379d30ac10dcb52aaa3beb09b559371f7e09b1c77c306626370f31d56af837eb5485d7f0e9564de3b9927946fa324d26ea89bc342ceb5731eec7646bb9f6270e0a923cdae55bed4a2d439373e4d852ad856f7cb)
(br 198
(pk 8 32 0x1c50e8a5b69d22438cb8769cae6b0fb8bbe7ca93d95641a1d960feb3f98d3e2617def167797ee5458fc034561038aaf5067f3a1500b880505655a54ee75b22f2074cb1bad9f44d44fc6fd8f422469dc858e3b9ee1e32d8ca975283089ed56b9aac39d689ae50a255d70e05a4aad63488f7cb45bfe8c6375a1572854a9415b5cf655bad8ea37fb8ee8be1be5883eb51c38bffe7b9dd85e609fe63ef45b5c0bccf7739d6cba30273f2a07d5af2660520bfd065bf38ed3e7b2faa8d714fd42e8941c6956d288b1bccaa42417f0299826730b167922e37fd19de630aa3eb49390841f1bb2cb6549fdd60af27ef3d9)
(br 230
(br 224
(pk 5 26 0x439dc750b5ca55b5d56b74f6fb19a8bac1e5f1cac0b8549a3b39e2d65fedb9ee37)
(pk 9 33 0x821bf1a7c0b0e4dd4e43853749418d7955adf84c73853937935fe1bc37a6b9cd9060b0b0879f733b9b7f285daea1604f5386fc44b7fd0de1b86d110e83fb461bbd814eb1351a7cb7fb21c1301141febca4b119f04d35d65f0abc44dcde55bfe27f9e8c3113706d466fa21bbda17d49d60098c16c9f67dc38d4e7098e5f63aa2df8ee2c43cd8ef10cce79f1570e1e5485721c295d8279b00b8ecee3a399cecb0b1a3906ffa351d964c05d500aadf3e0477e4fff83185089eff5962100bbfe8c79371db7e8782b39c721bdbf1dc3aad640b160110dc3afe10141c6e3317a574a834b2e770c0f36ff716fc5f20c0b9fe655b198ead07b4ed709bdc46c29346e1b87a8835f273cf8b9e7737d9cfb5493da24e475a6ff6e50e5569986e0aa2e28721e6dfa9f38a2a6cf69d70fcd72c738dd29d6392db982b9d4a5d39ceb60eb90b9d93e6139dd80edfa15834f6d7ac0cf683ef71ffce43a540b450e71b759648cfb3519abddc4921e658d48773c18150eaec1fd611cf739e7ccce6434673a7ddc0d06d4682b42b3bb5c6f5f1ddce9b75b6a7f908eacd2504827a75898ee2c7b8f70575a3796c7aeb2173d9c7))
(pk 9 34 0x467f9d8f76ef16dac9ffd5cacb023ba058a6dcee77a7c0232df3fbb27db739ecc2b1a4543e398e8aef01770c70d9ab9e0ac8f78b22cb6217eb1d64c6d33db868a73beaad3b27d8eb339aac2a7f411f96ffce77fa2ce9de8b439ed96ff1da2898135b41bec7688cbc6597334c1af77a6a28b2adef236ccab4de45898766ebe3f42b1c7ff39fead08798ed8d1a31e468d24e40cd37ccefab5eeea4c30b30c13da42ce44d3796dd61a49a6dce5d6a8d2464b6e6eb1de379ce348835c5bac29ffd15689a6c3937b75c53ec3ce225bb61ab4470695cfaeb46525c4ff01f09966cf6e636a4f42da289bad518f402e7f6eb88e9d3824df59d6db826a36d4de9b348fdba89a95c5d45715cbce3375aaa7db54965a2d4632e6b2f681766d07fe74d44ca7b456eb8a7dcd55228b7704d3e5765935bae27b75c2b0e5cd678663451990916ab5049a7b39c4d45460fbdc5b0f1c5ed56b4e5b1c8deeb5fc70c75689b99868d0017558bb2b9527b0797c6f71739ed138277b3196fd1da550b4191bf2b654b1cf685555729cd34ab4155a2ac3cc70f907d70fbf))))
(br 198
(br 62
(pk 8 31 0x2cfa840332952ee397593ec4b68dbad1ea8cfa0288e7f2d95dd6cf9a5569569c8ccfbce6efa90155695d5d96cbeeb19f7ba94970f98eb05a58804ff2dc88059dfbc771575220148fdb8aefffb8c4851f1cf46397520aa1f23ff74be7f1e8c8e4ae0b04a102f91e97dd6778720a8cf27bf395262633b1e956f052a476df8e50eeefbfa651a48f62c3ff1d5a871f7633e4ff927e8c66dd27cc6c56c872d851de2c3be33b11a7641e1bbeaadd71321db9f580e1d8539cb)
(br 78
(pk 8 23 0x46d18468f1a4fb918ec77e9139c5b5c31fdff0299811159f411738e6b14d43665719f0df22f26eab5df1ba0b0abbe7b4a9b7716fd8eab319cd88e7089f58e8cebff0222a51c582be44185318272311982855cf642d8cf886a5baaa3e199d75b1bbe393fd081ee3b15f3efae095c96dd836238fd3e7da8f8996fa7b32cdc8de1aa8a31bfef920ead078cb82bf0e1d07f7b556a35234651f5f3a6b537ddf1b9ce51c3f90ee5b86e983d8d66e2013facb1daeeff36fce93efa4f97cc4d3fe070cbe6761c334ff39df39d1acf90ebc82bff19df5691b05ee1d0f4bee4c7edca1cca626996ceaae344e1eb9d42dd8cde694c6d2b29f711aebe9f7b855a15391b97cca89d42e3062b7e8b13)
(pk 8 25 0x8355be1d0b3ed0386e14db8365b8fdba1d337795dbf21caedfaa879fd848a1db76952d8ebad65bfdde8b08ac0b88d87e635f9d16a349e1951b7e9174cd7933e43af8ef2bb8d7f81fdf9ff9815ec5fb2736bacd19df568915f73bfe08ed15ee3ad8751c7c3343994b6aa07d922af8ed169f13106ad613daaa8cfacb7f96cbe3b3fa2c42e1b9826073a8fa49c8ef41e632aec7fe735c28e44fcac5872747fff0c9d8beb617e0d5a1377)))
(br 178
(pk 4 12 0xc23b46a295632e75142dba337905)
(br 90
(pk 0 0 0x0)
(br 54
(pk 5 16 0x8b9aad6d4f734a3e37772b84d1b31638f4758d0eb21b59a4bad)
(br 206
(pk 9 26 0x4dfea4a3e01a4a3a2bd9f27f2caeeb5569de7382eb556dc93f14eb4e5fe73c5ac82847211e7109571a01765bfd65ce8c9f3bc5d45a093e747614667b77cb6a23955a55a4bbb7e3ba2d46fe48af9ccab30beaad2ad3a8ab2573da85ee43a6dc41aa2fd509fb3ee71edfce6b6a31ca5877dcf39f5569ed254f8ed644c636fcd2ab319bdc5163325b993ef76395d18a086349f0798c39131cc7970e1b9990ee990e263db1dee0805bbe6f3c4e671ef7352dcd67d69d37ddf039ee7f1e9d309ff8e7877f8ccb71ef3e088e4261d43d5a7f1520b9e288d416bd1a930c66e27bfb815c5b73dcf68f5dffd1c4c4abe616f9c139f1d1a639e8bb59893e284e2ee47ee33dec90e4aa35b78deff1b852157955bce19c59ec9b7d27c7fc76347c7afd2bbed2249fccc78913fcd56b1c518f12f710e6fdf9dfdf1438f64a2b21ea1f1cc7694942a46a58de895f2e58c3eaae1cae4b359fdfa37b7f04fd317937e570541e68a2ece9a45df0de2a73471b)
(pk 7 24 0x22c5df3fb88352af2ab793e96133ad2ae633558f50e8346e4d2273573dbac8774ddef271e720baf7473c3d5a2fd12ad3339aad3154f366eca3e7691344c13a37f1c4ff30abc72ba302eb262ea6896d60d77dee1567cde3a6be9b6d6875e5ee92ace3474c7f6b9d1e391a4d4508a524af26e191a74c6261539)))))))))
(br 163
(pk 0 0 0x0)
(br 174
(br 136
(pk 9 31 0x1cde4a94ab863a2aefe1b091316913eb6a05852211118d85ef23b3147c730138af546ccb1798d195477139cd540e2fd1399d8e33cf015df548b7d6932f1cf82b24690f1918199c1590e4b3448f8fa93cff461328e7ca395d724b8a8d8ca1e71d99692e1b9dc543e465141e82953d907f6b29639981f7cf93e55b2628a7d2b84f5c33a30bdea4fb39f74947dc54667c23b3705f813ba930e5b5ce2570546d81855f737a8475e9b4e61a055d85f3eb2606a9419755a28c90533967aa363a59a5045ab41f70ddf52e5d18265b2925a469659568d1f45754132595181fa20af69f28e325cd3ce510532a4464fe51c7ca3e735ffc0d77e369f25f1914e965c307a36c6fb2b52deef535ac65755d9bfda9d347c652ecfe988160704154a694919336ea568e542af1963cf228a28b569953e2e8dc657d34aa8572d643944582690571491967ac82c595749e18bb73e122824d3e581d271d52b8986ad191c9c4ca330645c69f0541ee2c69be9519726daf3b760aaacd7a34b208bb8b6d)
(br 116
(pk 8 24 0x89c6d77851ff06a27581b151bddf4b3dac9ba152a2a46e051b8ad08fa0acb516bbed0b1cb1149dc41fe4ff079d747be0964b6be155342bfe7c1d839276d3bfac82a901c241b24f0b1b4e5d421b31b49a46c6e97fe67bfaa967422587e9b3e0f5d472cf1761483efb623d65b07b9dde75d1793f85da7d355c93aa99637570dd7d427fb2659356442171b1c1f38e8ed8e8a5b44ecb349de7242d7c5d9d301f898e1e42c773cc7552bd633a8904dc11208d4827a6398637cf3a6416931a08d39e9a410ab3cd21b33f89d6b3d64bb06982dfa5412f4c1a5b4b408aedbf2d8d66fed713f11be7a532dd626d9f56d1c46a3b0a33eca28e8978ee7711bc1b59ba82bfd54723777bfd5a8b)
(br 111
(pk 8 25 0x1fcc70f4fa8ae18e83825e3e34d3f9d34bcf84d1b8fcfe4ff7957cf5cc0e163fd08bf6425b5e7d5d834a93f9909a0e0d77ca90d4feb325568a30dfee8a7d6de74c1b9f39d29a5d6b1bbeab544fe549113dac850dce2551f97e03f7834a30b3e3fdca85ac957841797c93adc5fa377a50f7c353daad06b08c75f6bbbc14d73f7f38efc21329207820ed54efdd370271c5228b8f960f2ada217ec6ef31f4ea151d5412a21aaf9279f156739cd278f65df7078bf0b1cd198d56a48f4bd20d5544cbdd1d2a476b21400442a317b3dc99d31a9259edf63d2ac828881f1ccb2fd5584c36ebbe54caf5814e25197f3e55aaa88febe63f59d312dfd6c23f827dc22078b)
(br 171
(pk 9 28 0x33c5c6419d15e8a914e59f565c3eb06ce98cb88af454735d34a23ad63ab9d0ec9c93d1d0b106350a1eba63286c0a2970dc525b4a3d183bc7bca331eeff8a1ef3bcaf44cc1deb515d40b0534692e1b74d36373717fa4e0d77f93ca0c3f8afe2cc1a885a6dc63f0553464fee75682ed270a907cbc685c293a685bcaf8070af5bfd464182f339a8a041b578fde4ae666311c746483159f39f12ac91ae08accb3ea75e2a346c56f9f42b0abbe54a69fe760ccddc6a3490490744fa31d542d8ee3568ed97d6aeca1d70cf0943c35782d90163b192b9fe30dfe8db76a303e36b85505dc60c09cfb554ab93db47d36a6493448454a09fe0e238ec3d9f3eb863ad70aacb278857e5cc275b1d66d73ad2cccaedd9fcc6ff06ae32e3d00cffa56e9f4ae0a7edc82e3266a3e92b7994605eee7c4ff371222efb6f7563037d6825728888abfddfe4c741d5a31f5942660701756abc7ef2576b9fe09e52e54822f4ccd572854ab7fb760da87ee4f98e570277faaa7fadf73a32aad3b10756bad06d4682e7f26d91f546e4d0b952dbdc405f5a51e31f644d3e4f20f113ed4528dfcd73220a5b29d7d555b79c9f20a7c2aa95c0e3b498b)
(pk 8 24 0x51baa5ce4aaaefb13f2e0dbe8a1a3f222f52ea0e26b494629078ece7ba28e7e941f7bc82be33e0f2a8a514b73273199d28d55f75983f18730497a23498719f54a71823a0d415836da236dac2eb0ce8d93199d86ad036a37f146673e827c119a8a87ee973a633d91355d28eb31d2a45fb19f4f2a31bd172745515a85652c079f545052fbc9f259e93fd47daa4fa2c393bea96d09dfe3d45459f72b461987956cb7497633e8ed6474ceda835a7416d0f52fac3f12de502e617abae2ea0ab23b198ebed54356eddf5683d4b33bcbec7e8a32ab5feb2ea17bf89a1de6827f550cb6ac956add7c7)))))
(br 159
(pk 9 26 0x348f2ca0f01cffceafd5686fd607ad96b186f448b35d7944d1a28e8edfa51ab5d6b1851fd477e03765aeeb58eb91db18ea2d0e819341315dce6ea13dd0eafc7dbb62b03c941edd1f86a50ca947f70a57fe4370d8d77581e42132adc67bb3e4a7b4a326976881e775b3acb6e18edc4d2a33ba48cb9d8e87dfcb956a6bfffe4b8c3cfda1d8a637dae2051a92f466321372dd559e75aad22d11332cb4cb873f7ca547d7386c65d1df8ab45db8fdc64b73f4b43543aa9a5bf773fd463773bf944b67385b273c5f525c37aa5f1f9fc97af259d6af3a2be58fbbb3d8260b4451f9d2e1dcb593494616ad0090f591bb9ead5296e056d10749c1f7157e690d50b31f59effcb276612adc7439842f939ca275463b591943abd011761a944fa6e908557e26b29a542c7fa8b67)
(br 214
(pk 6 26 0x7f79670d52af4c7e8b77825c52f841f2b956858b41759d8eb30ae87c7eb1fe8a16950f31ccc25d887a88ff3d1ae73b93502dd55)
(br 172
(pk 6 19 0x7de1f4d8eb2e62d57b5d2ce859c4130bdd7d6545ce7742cb62aef6b90f2a04eadea2fd5458cc670a6337)
(br 160
(pk 8 26 0x1998e0998e55f51987d569961a2afbcdc2bfbcdf9cab4bec5421cd5f2ea38bd370982d5308340fe7098a9472ac760d358bd63c3807dbb842aa3a864b468b47c963a5f61069ee0d25c4354542c13638bf7dc961535c396c768b0266f96072dc7a69395685fdd086fba41b1dde0742ca3aad5c23e6e1f0a658d7ba3a665a30abdde0051f25bfcd66e13a2678375f43a2ce73355a1132d16a37a64b57c6b5454747c8f9d60a2c4c0f1680f5e07d5af4c3731e1fbd0b2dc8707d098e14a32adac51e3a36a9baaa661acdd86895689cb82f31cbe3309a1ca21155b2eea1525a2ce9568a32ddd6d6826751633555174d9c0a1395)
(pk 9 31 0xab31e1c420d41bd35577b5d4565468b31cef374a4265b1de0f9b8fe1d2a77d50383f25638340e8af4c74e6d31da2cf663ef5731f931fa8c688e6872da8bfc132534eb8abe2be05ec42bfdd54ca87e6d6fd1ce7dcb85d5f1bebba8be1292c6673581cae5b052d1858d2aaabeaf10ae5c4779bb381d139a464d632fee94b0bf4d2330685bc8289299caf8d0e89c64152a070f5149a2b05d7b46e0745835fab921e059e61934cec20a4bd14a9ad5d0dca2ae85bc90e15faef01f57517ea16837917e89d2a574145b290d9846b2b8ed0eaf51348cbcb3b5d25c52c2d2db5d551a438cf8dfe69b896c26be0749516ed987792e9ac717b5cc7d4962d39d9af943c50b21fc9963a7b45bff0a270c72e875f3aa698d9d725b95dfa89c3cd207511af8e15250306e3ed5704abf7f9957d138af4a6919491de6e82e757e258ddee85ce7df20997dc3f5b9cfe50b09a4e77ab824a56c907b77ec57c2735b750382a88a809bd878159cd74b1343eef8f7af1275c2a4ba20d99aad)))))))))))))
(br 139
(br 153
(br 166
(br 161
(pk 5 11 0x2fa8a4906a3c47f79ef09e71eb7eb1dce3f05)
(br 189
(br 87
(pk 6 18 0xe6c744c7d693a5cb74dbec15045d9f52af2e7075a2d63f9ed9379cf60a01b492e14d9cebcb561dc60ac175a80af981bb62d469ad2775a85a08bb054d96e694a9f627)
(pk 9 25 0x2dce8fcab6394c697f035bdb00daef3b341401fd86783a27feac16e740b6684fedb7a4a4fb1fb6fffc64dbedd6c49b7d8d483e22943af7756de7775a13d2ffee2fb310e9dddb75b2ad5a023fd89d88feb20f6d45d6bec3b8c3bc46301c9ebe17ce98e8894add8d8eaf67a3cf4026b7d83fe5ab17d898fcee29a01fecc6bea2f6e1d2f9f65f3af5ca83bdb4b0c4edca7fb882becfa121d75ba8ef3c75afcb81476d62fc69ec3b75a34b74bbed8d9c4a4e84f4783e2d715a6ced9f9ec73f5fda4fe79a944a3db4b8b55e95217f2511547a4e63cdb8875fc7f02fef981a586759b05fe7b7105104eb769734c890694c6ee75fb1e52dd49dca9d0320c187e27f323d2aa26af4e829a4fa03399fc0ee25bb767197859e5bd1ef567312fcffceed59bd7dc2e488069b37ad59dceca23a0a76c072df276d057c6b3f288c3f27f714b2529a7dbc83709ce62a8f23caf05bb6d749a6f5f609d9ecc00dd49f945d4b5d16a54b97ca3dd613ce8af4fe02d6e73e2b4d94af60afb07c415bbc84f1ab01838fd4a85b3483f6be4180905bd33))
(pk 9 25 0x6341988dd8ee731e28b3af3f51ced8fc541d376b711cfeccf39d14558e2acf3db670ab15aecf3f733055cf0105634b7f2ea4b90ac2ecf06cf31e8a620720c0ebec6533a1d29a9994cf683222dfa3e540ef38aa0da469eb41d5b8069b75213c018386fd568d630d4138fdb311e799ab8304a898ff72568e8098a2817f623ddf76cce5317855273ea34be7e0ef9317394ad63a1666d677d8e7dc781cb73f9ec1f4042ed1ec7e73ea0cc4dd344afdc9125ee62e7e247bec83319fa6cd2253ce881c8f52efc7f446094c124af149b314ced2c2560ffc0ea6a8f5167852628d1d8ef59061bf90aa252a04ccd8e93f604adcaf7b3c83e5155c500bb351cd6f27e79452d3c8dc7e5ba5507db3ccd8ab7522dcd18fd6b30b7ca6d2acd3b06ea274a63f79e231c1285b98fd2eafd2a6b67b7fe4fb836683eaf7169fd3885)))
(br 161
(pk 0 0 0x0)
(br 170
(br 116
(pk 9 27 0x1fe3ff7e92f78b4fefbc9fd46d71b5c3bce3d77db783689cd2d330c01909bd1a4ecf314963afadc8c632796bcb6ffd0e86faa4a3735fbe4b229ff67bf0e92c1a2151e7efb93f83576ea31b75a3efba4adf993fa9fa6ecb2f8a815b95ae178f4c37f9d83f157700dff3afb1bb1d2dec6894d8220dcb10018efd42dc47f4c60b1c124d206928500d9f60baa6faa9f8019ae741a2bfa415f639fe9a0ac498f300fcee6a027b19accbe77ef828a3b6302fff4d05425d6752e2b6ba7ff79cede905ecdfa69d45b729e436455b8d2c43d0fe2884b7311d852361bfa0ab7e0d06c426215aeb9281b16bfd72929b8441deae73fb9a1355c86a62373da44e62de74f6e66ff9fbd60d37f8e7eede63afc108325efc66199682fe83409c72e588ecc75fef02bbf4d37e0ac731fee2f3f5defb834fe0a4b07df662ff12c0e1dead38249a7f730685e0be476d24daa9cf1dd63b3f82834374b92b3895697902dc88493c1ff9513d8dc15f6aa66aaec2982cb5ca33f31d9fb14be63d68ffa20a037fc83d4b3945af2aa3b75bde41c73bfaccb7f9bc0ae98dc3a9ff3a1a7cf3b9b1a6897a78f)
(pk 9 25 0xed25633c800c550152bbf0412b975489d6b8299dfd04b56dbc7a9aeb406e0a521d676b8b5542d3bfeba84fe6926e49629ae4d951edfbc42e6ea274a6df8b4ae9b1f816cd213b1ea936d24dfd05f2a0ed06692981cef93ffec39c6ce874ce2a534d9fe9a1b9e59ca605a6ff4d263fd874ecfdd74aa5893c2a55a6c76eb3486e83796fd9a9b0afe9fe94fd6fe24077ee3329feaac76eb4558d9be17850ea4f25b1a7702707f1c57a4b39a4f2729352a26da7fc3a69791783b0556021504f029d790a82df7dfce05df3a02b94cc8915a30ec12531fbec9a894563cb18f05faaa7fca9d78d1354175ca0a0457266aaf59d66e77702e739be1bb1c79031fb605c1b702ea6410a7315a7482f143a533b0760b9cd229bbb98bbae451e8eae4a70135c17a9a69fa67eb44d9263d1b1))
(pk 7 25 0x26558c59cc557279d827393855ab4551eb3b875fc157fbbc75345f3ae0e68da6b899f9e47e66f7b89fdff6612c3fcd3fafb886c826392bde3d4bb898c1bca8f382fa5ffc291eb375e8ca33320e1490eb0b8836af1fbcba8246692774b84f550ce8d9a6e28c839ace55571c21fa299bdc0926858f))))
(br 159
(br 154
(br 155
(pk 8 26 0xd78f757684c0f44a21b57ed59df559e5feaf42b0d7ecd22ac3dc451132bd1ddd4b45b57ed5abd273da456e63ab855eb96dab2babdd55228bb4ae6183f198ed67931d99f9648fc7060b7cb0381135062dcfcaed5a45fea2fe1ae34f6986777a6948261a35e336e25c94f675a2244362f598c61eefacb8a29edae82a3495563196bac6c1531f52685e6dd1b59b1daefe2bf1a8c76a2a616c0c5ca251c6cf494dbbbe0d25a058e598d9afd475f6f7)
(pk 9 29 0x31be98e2e62771957e47c195fab7d98c3742c7ad77da4a0d6ba24b879fe157dca46b194b04d7bf98a0166e30c2f40904ed15c2a1640a8f1c76a5f3e3c2dfd107fed667c5c4d7539cf78f5486e35c5f1817fdebc0796ca46384c2a618ec799f17636fca697e6c8a93a373ff1df68a31cebbee2ed0d55f83e811683437f26ad462e8596f2414ae821334b2decc6f20dc36265b9b7408262a60a4b1c7902efbf5864b0fd06f203d136e816b105da74e4a3b84e2e7ec6c8defc818264d751529d99220d679a3c7051e98685a06c806911f9bbec260982a4aa383e0d6581df63f2ba45ab2ac6ea27b40b18eaa4c6ee7facb6f16bed1ec47ea48fd52fb3d8e98b4894774898a16fb2b9d62b183c7b0a7d12e8ac8edcefe790783e1298b9d15f67b0a8fc1acb519b1da0bd25ab09a452f1e47f3ba9ce2a1d79e3dab678ec1e76eb8963ac78a6bc0acd2902bd91e975498ed60b429ed8efe0be8c132bfa91b754babca9cf37a1282b221ed124547562a58ca7ce09b9dfc6bcba4491a27fa3152e713c917b8b896919b5b))
(br 146
(br 174
(pk 7 23 0x166f68352a6fb7eaf42de4c34b02a4d5f7937ac7966ba0fd317ee5713a9d41cd2d59679ac674c75166c912537d2cdcc65a37b8479a2d590be157ee27bb1b3dd4f32492122d752aee73cb0b6f3ce36ac7463f2128a9266b1af9e5d6f3d922730e35b1f6b6445d4a0902eb351611f85)
(br 169
(pk 7 23 0x4132c3518a5daccf718b81b91438b27717ebe63df1ce6792abe115ebc82d6f7bc1b5d6d73c6b92e7191ac281f0e7e92797dd6e7824135b8badfa45665f7caf851b1b76125dee7746b9c856b6da917590a09ca86752bdd9ebe19eca37ac830534b9e09da9ef869d641b5d79685ba719ecc30ec9862eb357a981acaa8a2eb34977e4d)
(pk 9 31 0xe1a96d020a7b969562ca298faecf6336e5a771d62f67598357e863cbe332d9fac157b85bc43b0a0719c83eb1d03c1c235d1a5a55abd295992cdbe6fc6c46d2e42494d7145d193b8b78ebc2c300422f58fcee0a5a5b59b195692abd02c72f47585475022f52567414444b8fdeb8d6799cb42f54e445f74a48d3dc0e16f6012db1d2cee418aa0410f5aad6661efddeb3836c0dd4a2e496cddebd34a54717ed381c5fef9669625d7a0497925b46c5757f5b7e24454ce1a0564d58610ebd103970bc8168da8eaf30adb4e072f893bfd8d5ed74116e0d443cf6e23ff1fcb4fd663c8841e36bb4fd657594886ae25f3ba48fc17a94080a9149115beece50486a2ebca1dc40ee733a15b7f8f1730c2a496397cab2babc37d4197399c2bd62fddf59a4aca04a22dfb82986af61fb05e151569287b5d345f02c9a6dc5e96e0aef8b65ab27b7db7ea66106aeb51cc2d6e730c0a160f1dba93afd30cf8c341a86cf2c70b64208ab3d98fceba2038362e63bac5d1e8540ee26188fd48202e1b2a62b9dfeb5981c15c6bc45c3648b3f74045e88e928e8f5c42ad777ca6929a6e95)))
(br 158
(pk 9 31 0x374bf295316ad5f82446fe99cf6a9d8ece5168360d1416f1f635d6a8dd5aedbf9c4bc72539a411a8173fc95241c2b4b8553569c3504b9ab7e9542df65487c7d3592ca941713c2bd3ade71302b1dfa5484d9aeacf190d41669dd6beca96686bfe09e318e0c1f6fd8854f966c520cfdc6790a0d46ca689cc62e51c89cedfe828bbd86e1bc5f57642bfe8cb9aa29fb50eafdab053d9f8a933cff94fea45bf049dd2e41ba6b9688e774c75fc14c3b0b17259883f64b2fe799b693347e830816b8bd177a1fe101fc9866fae524f10917873a63f8cd187ac632a31fb13ad51ce8c72a412f3173e917c7664844e7e13dd5b79f4357db1d360f824d25779c28be58d651d14db2d8e2a44c9625bf967fd728ab40b181c8104853f9ec1a7e9ec14ff84a24041c0b611686a7bc7097cf1b8b896a38f5b)
(br 174
(pk 8 29 0x3ad1445d7132296986631360cfc621263f22586cc7728eaebc7637a62d3bb56744d0ed86afd8c12e3660a3dbabacdc37a8b665f0515319fec66f24b61b80589f94502ad98d2c13dbc1aba675c9d24eaffb333e541be306a1515ab821b86a0bd49064b9ba28356bf9c70d233f9b94f6e2cd2b825ae7fcb57876376eb119e42e089afd91fe3b632986a59cf714966907ca44126eea9565a5c1709063e9e42b56ff44a2d900c7ea292f74aa5a8e85abf6fc7b9f74bf2e2cd0504bad1742ed29854c1dc21b19631852cf43daf18cb9d744ee4d1ee7e5b7548f386363f5f398a555e6bbdc7be58067b20e48fcc7a23faf9ce558a9ce8a14155ba3)
(br 78
(pk 0 0 0x0)
(br 178
(br 102
(pk 8 35 0x63a4ee706dfa9483ee266857d81cae7b3ee6e029bee9173b1f9068a3e2e98e4b5355cb895d0aa1598cd6fd7a6a3a16d75c43c4b058840e535a3e48a34c11d208373e885176f07bce3ff1f6d1209dc28c31740c8f8a917b9420cb9f5ff17b20ee2f0e258dc4cd59869b6645c02c5d8de4ae0757ecbc3f715bdba7b0f740c02f9a8f9ed174b459b262bc36a24d73b58b45d0ddedfc14b5b56cb176eab934a940306c0e811f9d307cfda5cb0c2a092c82dc59a778babf02af78a3b1d117c2c4f2b2570ab364d430e2e7b8568861b4acc4d7c131b86f67ac3a7f9ee628ac6d5bad7c42fd91009b2c7fe3f43a0b74032ba7d0bc967b3fb9c6ea2eb175224da3)
(pk 9 30 0x22e5b11f5b1fbc97d4a7b8edf71761ecc4bee89d4a239bd51209d1b82b4ecb61b75912d245d664905d7ce0545cc917511d2da16ebb9150c247cb73c6e47f5d4aeb28c973912642db930c5d152ccaeba19f65ee82a23f43bad193175e5864ef6641c718eb68ab2628346739eb1965ae7777a3b37ac7438e8066975a3d316340c9a1d03d66d76adfe89825b236493433461d1d8f4eebe2ce4acbb26596d46c6897a65a2dd1bec62bd515816fd42c0e67836d663854b45b57494d1c4d06dce327fd973517881eb837ca4ad58b67ea20996c28dcc6ff44d980e26e3920ed1365040e6b75ab92cb48f4b32414ad8265f3ebb90fae49633259b331a687c5cb2327b98ae4eeea49acb03a49ecbe571d59f11ff96a3d72e2cd8491770d6036097da0ad7a20707fee3f494dcb3870de48b7f4fe09e59aebe0447740dab39e446b3b31eb7bad3fc2ded2b94c36b85b7f97b1504649a63b09dc2a2d6baf92e82d59ddd4ae5af4fe82e136b83e74dc49a33663fd93c77666e0aaccfee7b31728f5f5))
(pk 0 0 0x0)))))))
(br 171
(br 145
(br 143
(br 154
(pk 8 28 0x2bd5ac5d3bb5ca39aca92d268f4ef7fc79fe16e319aec831b036ea746b5311faf2e4bfe8e7736b7fa3df6466387b9d224661b3c263d3b8d69a577fa94b5ca9598de07ab9d4a92e8262a1bc352e6392fae85d010a8f4e675ab3be42c44d7eab38f08d4c3f3f6a5213c1f417d87f88a02575de5759e35181e668803359bd1d2b87f8f0210417fe02c9a233b8cb1a083c0de67459ff32602f27876ffa4403636f7b61dcfda1ae33db854475164f07a4437f17db6f5ca944b036d64d1746f751eb5d2e0d16a3ddbe649fbc3785399951f9)
(pk 8 28 0x3fcfd0d98d4d1a049d14ec9db63c95d4b9f4c0f35bc12e76ac6bff25d9c6a41e675fe04c95476784dce76e8ac04aad9d641be7fcb95d40fe9fa2ab90fdbcc4d3c82fd37db110d4f685944f66f4030f1071a2740412d5b9d1a1f04eca581e098492eb5a059082918d605b4e8092de566d706b0b1ddb12e46c7f6efb8296882463aa5258d69a55f2a2577105068dec2c776964c7df3dbed0b622aa3d37a5b8f6a910b8834ae0aedc786bcd2a5dbef1679db784d8d45722ea028f806c9e21576910427608edef3b663ef7539ecb9b354709905ce888c23fdff23dde8d2a4ed63bee2d7fcb8c71d23779535e51779da9c7e7ac737394c2a0905716edfbdba3))
(br 105
(pk 4 10 0x1ce320595d0b07c66bde13c159afb)
(br 173
(pk 9 28 0xae157ccd7257949da7068de76a0454a3d2c674d63836fb94c4206ff404f69f9f79fe3a07ff556921cc0613c473ed49ff3be09da1e0d9dc1207f949ce99d01ff5f6963bc3e5c25bbd227dac6fbffb31df3f8f03e1f83fbdf641d8ac3ff9c1ea40f3bcfd4a9a1dea6bd3274c4bcf03e1223a481ffb8e4b9de3d36b47b1f36ace9edd93dfe74c1f52897f62904e027319a6a1e9a451afd4b1de6238cb5d3a6073ec3fce06c85de7fdfb4a399cc70461fee2276ce605bedde983e077daad66a3b3d1f54fd7d81cfda4246779dbc492636380e8c7ff37173801a4ffbf4d6493fd8c260335bf47add91f2e0986f982aa5e71ccc723a396b50644c74941b0a44734dce9393c3982dfafb701e2204fff88ed4dcbe4fc29f3908e73580cca0249070fd5c1fa361f8241611b5f33db9c72782bc847f6e938d339e3b1a352513cd8adc7be09e227334e9a8e3d4b62b04fc4484530f042c7d4986ae0791fce7a48824033a6118983646e9aa4e773edf9ca6c60f2bff9fe82631338f3a5c8f5ca639192f24232bd2a799fe1bc3ddc7b0b86f73a3c1c778ff9993a05fbefabdc730c23131931e4bf693)
(pk 9 39 0x3395de6f41aa4ccd5470abd79489f9a793ffa9a9ffc467072ddf6e0ffbf344d77bdb88588905c4f3bcaf4499db9dd1384d24d72cfffd59feae7fc040500934169352d6f7926f27e5b9da7704993b5224c57a0d46d9ad5a6a0ba023d3f8f7489dd9e6f46f79ffa9a884aeaf698d342fd60fdbd820787eaeaf62279327b74909e2108fadcdabc642ed5a026734c2341c677b1b9a272bb3dab298de8f4daa77853a3ca6a3c0e85ae432fb09e7b77fa4e5485681d0b49893190f905f88648e0a176a5cd02352f9668cfda5d4d40b1d0582064dcd1e9a66a9e505c0beb1089353f01be7e350ad7dba95781c425baaab867a5038f474963221d5f39ce63b0835fa548c8ddc2e097ff3897f66f40df5711e357d8ce68c649c2e0df6c56325ad3d009bdef44e41773e226ecaf93c2373d53f0327e765c3af6ea6a1a63f736135a2757bfce9bd7db95c33ab050f03d0593fac97217dc06016826332e3ceb94f766d182a0bb231794cedff81cff5ba5cc701884479b))))
(br 120
(br 154
(pk 8 32 0x389a1188d91fe9528f1861108dc1d104694618529c13a3eb1fd83bc98557291808ba1078e09091b29b278367d47854475ca95b7ee91ac35cbbd3aa573109fd13a027b4d8b94ec2e0903bec3bba7d01907560ec16f43fc8e0ba616eb98e2e739207a0c64c145d3d907ca2e64c9e8d73b21973dd9c504a68f7e8ba096adc9ac8eab98242761d8ebf4ff530aba82a654a29a69fef6927ff30fe2eee08e20be39de6233bdbd206088ba35c9056eac8ca0c423ee30b5dc6f454eda9a2e1d3b7697279ea0f2dc0e05a02148845a36a42e467dfbde6c6f28f702e77a113b491827710b7674e992dec3288a83b1efb852809f5e75c3a54ee8742a2e6f45b88c5707713b3cd913)
(br 161
(pk 6 14 0x122031526407fee133ef5003c7713dabd865c2a58db5aaf63d1cfca907006de97264f6cd0cf11adfc5d0d934eb647f639263f253)
(br 166
(pk 9 38 0xfb9cc7a78c1f47b342a7f3b8fc3f4025aef4a632ea41d7a168aaeddfe7fef2dcef63a09f68804b729a45343fbfd05d4efce949b63092948432e9b8be89b248297b27a617cb567dc062cf93cae5c60ad5d509a1961f96eceec9ee4cdeaa885ab80893fe0b0cee691a22ec5a5b9eddc45f9fc353ea0230dd676b34b70ad41744e2ece9b381dc9ae524f48e4f5159de81906edffdbb1b536a9a74c93d76e7f52b9ff8cf04a2c343f5244eba74381c2452ff927a1d065182a614d365c5282df07fc93c4777a914bbb905d45dc68ce6eceb3a601bd341748856a1d72b3a0289cefdb7dd2f7226c91fa6ba244f04c8427ef513b77304ee326973bdfe5330cee40ca94b3b7184d07812a9ca9ef795587b7c65a16fa6418f20dc96f5430d342973ab107fe41c60a4241720993394298f9b88cffed5d93a1d4bf71a27827d3a615056de82e6f5ab3f896f329625dcae2912472798c4ceace00d8d0146ff905da415320adcff3b99e5cefa53a94d06c98c2e52f1c1873b)
(pk 8 23 0x19b042bfdcec9dc08802ed358bd06fbc329a2a93734bf4085fbf9ab73c719f198c9a88811eda07bd1b8fe66b3cbfb09d75e5157b08ed8e5d0395e96fbb191bdb3ac8497f4fbe055f78841b827704828ed8e3d8e8d61ef420f78ba5b729233fe87ef941b7544078feda8efbaaaca5d855e77e6a1cefd45151c5bdec740b0826d74b3ae3475cbf53bea92977cab51c5bfa4d3adde12af1f8ced62f403e768342b2ded95e1b548ff8f3bd9cae6b5517572fd533a964edba979b))))
(br 115
(pk 9 38 0x18ff81465cfdf62d750ab59eddb4999e27880799bd3fa1c1fbee4f3a9375c7a28b4ea302c127b76d5d686a8744fcc4a85aa8253169cfc7a12a4e0fa9a86bfeeaaabd6af4f6e21039f6b7188f60d2e7d9761e89e11d536f858c7088050f8cb94428764f5198aac0469bb9066443b18ffc87f443c0d69301c4b2e2176c35bb669f325faa9a9da81ff08ea89a960963e3b9267b44a6aa373c21f693978584b4d0f0d40651ab8c5463fe8e302d4a5ca67ac3edc65dcc428595c7a7fba60f7db27f926eb439dc654a3e8975630badfafa73234780654816ea734ff1a6ff28bc95d7f9ed139a7e653fd231bc1a8f01c837b8a9fef235e8b1bca346bb946b89c967d7fbbd25ddbcc54f6cedf13fdd30ed3f03c89e5dcc6f2b708c3c7397479fc255db881a5c5a8fcf2ba7728f6d8cb762932e51ee126c5ad8ced09689f4b7126c663062371bb80315210d38dc27feac49825627a093e70621711ebfd8cc6637b9bd3a6917ff93c86abc8dc2350918da3d604935d61502cfdc754468955c230de9a8fcd3a6de629100e63fe0f25d34eef38cc6095cb640f41991dbab188ca447e3d00dd49b4717)
(br 160
(br 105
(pk 9 35 0x1d4ab988af5013b60c4bed5d4efcfdd07c33e5f6be5b79d75669fecdad29e7ad36a64f42edd52bad5dbbfdab3a15e704c7a5482274ced44ee736b9efa3390713889ce8527d25de7fcede6dbce9877ad7397e0eb56e769d93d72a976aff3dbbad3b0f28307cbf78775664dda308db931e9ed2d6a8dabd7df9c4210bbd1fc707d9e89d72988d5cc1ed59b56ebbec76b8551b7d72649e238e9d184c7a69f3a3e73c0464f6199ceb57acf5ca7921377983d139ba89c475dba941e80887561d621d33063a9e73b39dbbb7c1189056f17025fe62809fb4b76ad0bbec495fe84eb26352ea3b06a33be8e77aa4d6ed85277abee9f685c2bd6b51f907609081bef2621e08e3e69925119aced7b72a4b744eea792107c2c737d46a0d2e76baa277f8843e416ad139f5de4716fb79ff1703c973e99e0c97a33b4ce30c5defb128e712f99b)
(br 75
(pk 9 35 0x234468f6130d36cf44ed58f50107cd6c615e5bc4a2eabc870a58ef2d7b058df44d576e743bba91318ad3af7a40cc71b31a4f3ea2752b56750941d8dc640f982574ce7023833a074db570513abb24f20f1a94851f042ff12eb98c7589d400c8e0cb98e26631bdcc96efb773c3b7d79d253d29a98fc96fe812d520fcba93eabced3a9e6a52a5c51ef4d722e9911a83190760e320ffd4bfa7d6aee5040ff79852321680b9da8f4b8568a8094edab8cbbe6306a29151d9a13d5e74dc51fce4b9e944528fabb012b1a3fe41a5df48741195ca7df251f768ce739c6187846760a5dc5fe8f6ac7aa520b13b0c83b3225039f43b0186a190f7106b93cc7fe7fdca413344ac419c344837ff7c62ed189ec5cb9039e7b64b438138f45d3b4a93ccb87acf258340f1e3791f470d706c702731c2e8f76c8307b6f44e910270ad49c03c44ff1304f0f827f525703969db19dd11e744637abc5a6b19627fec568b85a6381ecff24b6ad09c8ced1747a30e3cc7fe7679a31aca3c1bf409da73e8d3a0d57546f311c71683e6384f42fe4c6cf31ff9d8c504abce2ece9a5d1e549920e2e25ef)
(br 95
(pk 9 30 0x1842f4b944aa9119ff8f0607e9d0139f194434e73b5785512a88355ee2f251cfbb73af331e4a18ddb97e4b0118dfed33b7635d4a2751d8041be07716baff4959e5b9ecceaf63918aa462a46f7c23973c968aaedb1de6edc2a6737ad74b87905e4ebc4f657528dec2af06b5d39e02730977c83c7012c7f25a1697f93c552344e6771617306abd8e64c281fe91aaf7dc25cd6ac019014398fd68527d09a3e97b95ca89aa9401f278974e25c12f3839f69921c3c6789d9e73b115255b9c62e504fa91a8f38e832b856807ce6289cd3d163e66d480dcb1a95a73d39c783b1edc66332ef60cc79e73eb9d3327e695cc9f135186fa518d85244d6941aa8dca51623189d22634a45a8728f3a5f9954f306732a688543ccd05bc6ae6cf0467468ce67562edd4702e0c2b4a281906b5a09035a69e1704d9a279da1568fd3f93ac0420306d581ad42f9ca15a01a44ed3ce4f710395f1c73a2c4bb7dd02583cf1070481e3ffef)
(pk 8 26 0x7fa0c7ae5c5541ac254b1de44b14a35d6f38e7f69be0881cfa3b12882f21306bad10a37ceedc39ff9e3d186129ec5d9f555e455fda1d9eaed72a97a8e7e6c463171731a7b55db8a02dd6780107a2e7d17225410bd9e14a4f51c2a928c38f47c64cc91e5f86430fbc7ae689c81aa65ce6dd63a2eea7da302bd1281dfefb31e725a8a2e733243bc8c83dab1e9d9d503001974954717eef857f42d191eb1cefe6ed))))
(br 105
(br 170
(pk 8 23 0x13e0ceae507c109358e742b1bec8c74c3c8d0bc9a10d2f38744c0a46f4dfbe4f21f236a94bb7b11736ac769db1b387ebad8382a526846f764f71736ded5990471ac5ae3d5198ee6c63ac237a3c1aa3ff389d3e825df63957f48c3b4a04e0d3a96b20baa9d8de319d321db16ba8c7bde57209dbba1fa54c13b5c50b87a265320f33afb07c752779c090ec16bb9f743ac4ea76a34985715da685d8dab3a3b6de090eb46ad3e4f7522959c7afb2a56e52b10e90f391b69d8de7fc63cceb4e9b768da9454b3898eb4770546e67d3225)
(br 143
(pk 7 31 0x18cd6811764b3b4739749b5c110c9a046f4bb895cc61aafcf3fce2271e63e2b25c8e4bb39cd2798e6ce991fde3991e6823cbf525c1ac6a67799037caecd399edf188e0d4db2783ddee4e089676b5cf584e6a520e371dbd47e4a93f58b56e7)
(br 185
(pk 9 35 0x67bbc13211f79a08e625c60d08cfa14976b99f9ce4d9e85c8db3ba663735735d1df13998dda9739868f06fc2e11dda9ef49a95c15fb749d0634cec34c256e2dc2b8a4c128934bf32dce9abdd6a34f4cf736319f8c32666bcc4ca641c1773ff8b703e4604b9d261186f82d4984a6775a1410beb9eedc69b9f6f208ed0b95fd31a7728e7129eeaf3fb3d1f40572b8d182be7827f569c241be24e4efd16f46b95f6e3bfe5cbde09fce941f684837c42a399ddf26a3c2784c8cfb82c949af4e831bced4868291efeaf5ca353aaa09eef33d6e0a7f4a44ac27ed7db847fa09f463e95e95f34049ee69e0ce78ce7042376be9eddb79fed3193e0bfd8dcc2ed8d05d47d152302c6a176b402e4dd47acd64f808cf7d66816b71048ce7859eeaf66897b7813cc49fdf4a529fea5739863d7d4176deef49ab1a4ce74109ae53fb99eedbc2bdc680b340b21025e73991bbeafd8216352b9fdcd98e81583536af012296220b718b84bbdb9d7eaa9350145c3bdbc1e7d18793c2385c7d07b6fef0230f61e3127462dcfbc4619a677c2ec69b63f261d4d9fced6dfcc69b9fd99)
(pk 7 19 0x19fff9ec425a53b1db95c2131097341217c625c4a419db8b99901317d5825310a04b1e6c635433d292f0412d1f38d633c85fee6c6970253b6225990a94cf707abdc5df833a05b89589ae967ed836342e0e5aae2af8f0c4a91967b99cf044a7bb184f05579dacdfb))))
(br 161
(pk 0 0 0x0)
(br 170
(br 95
(br 154
(pk 8 29 0x26eb0ba27169bd094ae7d0ffbc4642fe51a8d89a2bd17bf316f2231533bce6fb9de25a2f2089d348a0372771ac7be4f322bee993c3573099bd2b8063f6ef3b5639379153ce173ee323c8f4d39dc9a735f53b87ea65b9fa1e42e5add6ad8eade510a35bc8296e2a4fc9ac677bdc0fea46983bedddf3c9bd1f062b94c2a2d1bcd73cf7a270b43c9bccde9ac378691b0ac7869f973a3c1a80d29fab713429b500c0796c185e7728894b90171e93553040ad3280b4e5706bc8d48841e929892cb912905dce4c25c6048bcc66f576d72065c8a94b1e531e9d91a13268a68f55b4e32ea079f747bbc5a820dab81ddf19298291b8d0acde7fb56c6215b9c5cc1a7a73b7a7382bab587ac6a276ed)
(pk 8 20 0xdefb4ae3fea43ffbf395524445495c7e89ca6c65d96a45582701dfa37e120cb401ca9fd8329188a9aa8b98b5dffbe4ef31d128f3f4ca283778b4b72a6a8004c7a2f3fab929e9c338380f0603d114dcd2c57aa03dc9fb7299caa90903283eaeffd20e1494a38e4167156a93f54d721403a586ad39443de99e99e9d13f6e8d77f4c74bf23a90d5296ebd3558fde57205d531c3b755c94a2e283548357e824f21e5a0a0282d8ca91db1c2dfd7a625bbe7a729a216d50c99c158dcd1b3b9524d929450614d2ff5552584e63b397c87db44120720c4f20c4a41ff8e265ee7153245cfccea4ed3ba0620c4bae8edc604a3589c555341289a0df6ba0dbbe13e557de4641758f))
(pk 7 18 0x5c1bc92547d12694d46d596e32c747d0e3fd26de9887763839bd716ac7a5b98ae5194398676aa410cbb9fe80ae79c83620573a3ef2b720d1b54825d3fdce61f78b9e7c44209dfe8d4eab931e0a94f26501056adf4627e80cdeae552a34847a5c9a624f9c9bfd55bc8ddaaaa095de63ed189451a4536828f93416f253dd))
(pk 7 27 0x626b3fcab04d74fcc7a20a09e43b3fca3d5572a94fe5481dfe09213f56e46887cf3fb7f41b73b5d2e15e845d4c77225b1b9c854a06d9d9ff7181719791f95dcea56ba5cce58add4f60ab971e08245b067f9ecfd82c7e6252021e078aabced))))))))
(br 177
(br 90
(br 163
(pk 4 10 0x5f098ca525b5907cf66f49693)
(br 174
(pk 7 28 0x82cf1fb6f7300d27779560916af9888fc2ddfc5abe5357e67998273459bfaa43b734ae49bc953bad39d9268ad59bd2baa81cb731594919b74ab7ddbb792a4130b2095249e3882272e2fc09d5028947d2e572a59e7f638cc288589f59df4615e8fe899af7)
(br 118
(pk 5 17 0x193118ff9ab3a499ba14b6f2313bed8cddea16814b8354517)
(br 173
(pk 5 14 0x156c7925f7f713afe80131f0aa9add681069892ceaa9)
(br 198
(pk 9 31 0x1f92eb28a89c75f6baae4cb1747ea30a921ae4c5c5f892c8d40e01d53d61dbac3545b305d13453dd460a66112323f40e7bb494d530ca9bd3ace814fb5ce1d7243a55561d0e97c66a9771bd070ebac148192c82b0d5cadd1f86a8903a1cb31775a264abbd177b90f462a2dc26071f988cacd02929369c3b8398b98e86a444b349ac97cfb454b5917c23369dba7be388bb342586a8e456ed4df3dd2940ae5d52b1b028159513415a8c8fc5cc55d9ee04e2f51b63bf8be413a418a2a4ff7bd90071af23b039ce1c7b99174413a8ab2c47bd18e6665481dc566699eea9de476fd4990fba3ba8ccd8a3bada35d6b1107cb5a62151be67d1f8f415ab3b8e82715296681cc46482764a7ee0ad8173fdee1d47c569070eb36388dc05fec759988f4f7468446f50ec72e8746a5176a0568a926873de270d31343bad6381cae8cb492966bac6a52de81893a9ddbdb)
(pk 8 29 0x1d7ad0e3a61ff2d8139ae275a1e52614387c92999edba28e55aa57c8bb09f88bd40b2fd5153e409aac1f44bec0e336e8fd0eebed8929dbcdea4d0384cc43de2c5c92d9a6fae42ad63cbf45497aaa7b51e2ecddad0dbe3bf8875c9d57f1cba4974e0990ff726a8dde3fa1c12a9d9aeb67a1693b8b4ebeef488b6b4c4f70028b9bca38690e13612b8eaaabb2f9eef2ef811f743bbccb0aed8134582b2ef22222b0e5313abb55675dad24b66d39ff34cd1baffcd43bf64a7b989bd72a3409dbc726836543dfb6c709bc98bac83151767ae546b3409341b1b03b7b6261cbd437d98ff1b00275a3b3dfaf26f4133fe39eedd3106a05264b))))))
(br 180
(br 163
(pk 0 0 0x0)
(br 146
(pk 8 28 0x7537467f4d70b57e5a14fb412939a72c6599d53dc0a858065b1a9970b8830050588755cdd87cd6303b1c63e5804e59d3332f342a6389319932c1cc6838707faccb2ad27054ba1d2afdf4c0abf7aceb2d4952c3ad7f2d2a0a3b791f8cfdbef17d2bde834b39065a16b5abd1f0b65461cb8f4b61a706ae6bd325a258d4c2580220af364ae2fe3fd100129988c98fadc9a2a08a764f68087fd4470fd6c55cb67283e757f49c123b43c94b314ec8de8682430eca02238ba64ab0e2df10015f197e9a0f59683f5bef4002b2ceaa5f069bd14dfdd6ea2b17)
(pk 8 29 0x3b0a6214e95dd493c3ac9b181c668aff6fccb7ba8ccb5f1ef5e4b7a65b157e49743e383e3f087c65d59457fb2cc68b1259a4ac9f4c9aec6b48720974bd1e61f2b42d3f05ed96207c5a7bb56cf0e53bc7c178417d5bd94042a6b7f97daeaccb63b490fc0634ac876e0d16f0be31fb89dd25886782205f1c49291698a4bae1c84eb333b7b2f1718924fc1f791d95cf6325f6e81c7688773dc7565461763ebecd0e50b4edd5fd52054399bde2faad46f2aa071f9ee925b1986af4c96b32a18b1ca6be3d31d56ea45331903b74833dff47f1d0a7eb1dba49e8f8cc6481d90bef7a30ab7b8aa885acd0481c351fb89fb55bb0ef3db)))
(br 189
(br 54
(pk 9 28 0x1bf2a41a1dcaea5dba7b54b3a8b992f6610f17b333857a8e8cca3956d3bf566af0352d5384cdbf59ac6df3c009662eeaa309b4fd63f3ae1ccf40b93455d76775ca36dd16a89ac93c712c5ab37f05aff2a03988ed7f66a1d2aa61d0cd263f510163d3b88e693ea02b002b91d9ef9a755481c599ee7d0396bfbac3dd1168cd55bbfa335ba4b03badd77eb93fb2d2584e1ff90e98ca81359cd630a2f801515913589fdfa0a3f6e9df1fb659cd87b131d677105a5d0107c67f2aa1d04e8bad71039a535b7828ee01ae4543ab73189b441f35bad3dcd2476ad17006239d876fa6f403a271ad98e54899b12d02769ee77792adca00c9700616a06e513006f73f3ba24897b33714d9ffb7bacfbcc5982d09cab37a150e9da05c7343ea2f6659a54170e2173b4d67bb9ba90576cb6951d892a99d905bdb511db123)
(br 63
(br 160
(pk 8 23 0x6398f046796aa45d09e0d443b5056a35cb3d0af1c1be4a941558ba3d0aa1c1a6dd9eb91312eaba3a5230cab6383e5b98a1d2c115c95c50560d30d2951e3617f2c1f41bcb8b340b25a8953db0dbccdda2df3545174d81c650ef2a3b5b4e638ea68b1c1a9745d9bbf438b4df9d9576b43b92a8ffa217769bf62aa949ad4769dfa4b4d8aa0b6d6bca8eb719af31c1d03e47c7f28d68ade76909c13bb641a5a4a04aa46b24bfa2a41a2e0b21dc4b45bd92d80b2ae3825db35a35a639afc92c6dc4ca96de2d2d99b348c8241c765a8c79d5052ee634e75fe018660e3b4bb3a8d72cf1943a8e6f)
(pk 8 36 0x12a04e0ec0a5cc333934ab36f291ad02ea6a5517b6f4958e1fd1331561703855a784e55b27d04918ec42e49a06cc5c5baa45b8fca919d7b74827d3b5471db2d5e7be6988a95f1dacd0d2bb4d9ac76e6bf87e85c7607193dd363a20ddab266b19f19fb56891946956a6a9b23038415a0cb761a04d646a6be55e0d135522d299fdb78deb2e2a3b2cf73326d7c9b62dd4b1dafd590a6932a52a07594d19126c4ce0396c05998667e7d1da55c564c025a5b9183aed5c8cb89bd2a52afd1da02232d9ef9a20a6ee99a2db348cf76ea4a35af9fd2bae8019192712198ea7e5b233eaa98ac846b704e30fc665b227742879aa467f1db2cb704bad7108f6f038dedd174ed0531c7ed8feedb1cf74ba04938f0a9cd87))
(br 45
(pk 8 25 0x3a1d61919a58e6608c3c60a0c34b99233db34af0e1181d9677792fcd85d8ecfb1708c3ac34991705334fcc78747cba04cec5476e8b3c5d852aa9b00d177963404be9a15c031fae7b609790fc1abe7ba6d1703baffc326608e3a3fc65b8ef13508f05c2973531c69f42aff5b31a6d9a1547a3687196f48719d588f679ac2a0d6dec717536d5a6a1f74328209eed9117eb24ddb47d1814c38cacb743f20dd6058065f7b28f9469075d59b1d6415ba873a15006ff33006763480b3a334d8ca8dbd673a8c9816671985564d21499aa5cff2ba271742a08e8a4c2965b567d820a5dc43816c77134856a0ba273ad59f5965b79eb6de6f4f7194df3)
(br 72
(br 145
(pk 7 24 0x61342e15af22bd3bb2cd25737a2fb34466f608ee6411c1f58bf6476dd6a3a24e9ff18ebdb3f8de91a3cee15ac9e2ec0e572dd6c85dfad3a8eeb598de53578debb412e257409fd1ecbaa2fede2fbdd3611dfec67e9759b6f35806059ecceaaea48cfea3b2c33365f153d67bd1012eb59ee2075151dfa6f52a8157bb77467192d85)
(pk 9 28 0x2d0179a8751791da2d2345c92f586f84ed385b1ecb3fa8eaf0eced968d69b17aeb69c762db365a8e759bcbe45ec85a873b5e5fc2d8f23ebc8bdcb3cedca4f2eb4a5522c9d3ad88c57d170535d3b7918b39e4b7a73b69a6e88ecc5f7b8deb6f8722b66a026ccfd51ccb3edeb3dd52178a3aa5fa56f2cdec07c8ea71575e39d99eeed0ff34a62f4fe32cb7b636f66b1bf525b31d9db2a66b88ed6ceb599bccd5181047671e2cc8cfdedbca4ca3abdfa499fd546f2da052a76a3cf776c76c8759bba1dbca566e177e9ed0bb2ca9ed96c7b969dac6073ae8a4ef28b8a966a8919d70ea3b4e76c46f32a3b6bcedbf8a3d149847028f21c16bed59354a0adfa07359cdda5336e37a055e7f0cb839a54f6c3f8f17a11a4ccd5b2abb65f35d1b36ec19db28876cdfe23824b67d23169a43a5b46c5a8967bfcde96e693ef9175476587ebe76d2611a988d91ca8edaf1f4b6feb22fbdc54bcbac47449dd723f96876f2463b54cf29300e46b71708e3cb32d806af9b0d7dbdd4b))
(pk 9 21 0x298cd2d2a3a2d9693633225cd6c19a598b89ecea1c8c2a4b74bc5c5a0194d46ea5cd45ba951d43af81b9acd2d11aa996b684e3b790b45591ca89acd7f1354c5b20f3557f449b34de070e8741c7e6344cddd0467544aee20717415d6b771c7bd1f6ced99abe238f12edfd91d75a469a455fe9177919a88ec8c9776b3819a5b38667db2823aaed5e098071f2a73c47d9d5e338ed36018ee3990e97d8e32a2a3854235496de497cc3a0aa0f91dad60f92f47550ee382663178721dab1b7672e9538ca0a2ecf00167378668c54b1d46a3b2ddb518feb015822d36e53673b6ed3fc6de0907b61ca7fca8b4767376919266ec67734dc71db8c76c689a890ed9c6732573b623e6af2985afaee055cffd1f298c9a4fa573374eaf3fbac163c072bd3548bb2d07dbf3b4e9b8a542add174c6e7fe5397b3)))))
(br 198
(br 63
(pk 9 31 0xcb2cf13ddf67dc18fdfa59815537a922bac4143b871d5189666dd1db9a02b170554a8c661a9fdac5779b2a7dd4c498143f82dbdab4aaa99ccfb2ea6b3300561f8abd19da4fdff3f5e63435d9038ee2e7e92f179262cd22f0e4604c8cab3768d09bb48bbddf60a871db2cc433957dc921a54e31174b358eb36bc3f9eedd4b8f08f4e2af1c3d5920dda6e9fa66467d3f7a9062a41a58fd3b0e119a90cd0e753afba49f428072cd65b8d1ed130ab4bb9154cd65ee359eedd66b4efb0d4e2ed1fa1d7c00f4e3f41a09fc2680b1a258e07753787d2336b65017dd2aff1e907a8edcb3dc146ff4cb90e91827d51b7db7564fa3d313aaf8ecf749964cd7bd1f6d5317671768349dc5ab4480680846d39949153fe157345047156c74cb3322f6482874198acf6c334b12f1a1a11fd87db8ebe7ee68deaf0cdf60fbc8c99c4689ce6fb40e873f7fd1741807df95d6d4478c1967b220235038dee33d35eabd804a9ccce985529cf2a7cd7699b1ea3eb)
(br 45
(pk 8 26 0x54bac1412ab9a814525bc96c2333578358e46f58cfbbfa3b5acdd5f1ab3ad2d5276a4a0aff20c779665d519a28756c5b9db3f1ae1d7c11adf1c66adc46f2e65bdd822f88e3c2bd0e9da11a17baff5bb8875ec13dbc14f7b2192b8551e7d2fae433cce7ba73cd1d91cfd59a6fbad9e928f65b342dc17599904e8cb7a05591947b1c962303a1dfc2f9f8233f133b6742346ee9bade9bb2ec73dd266ed18ce5f79759ac4101a27359f49614b76aecaeb563ad670ecf8cebff356de8035b51a48963f16decb78ab317)
(br 151
(pk 7 32 0x1f64621fd40a25cfc806ea4696b11c747d9ed87545c918a81fafcaa12411d1a904fc6fc8e0c2392dd3b6be46e69db0a2a5fdab06bd32a81c7e150d502afd06d59661244c91864724b13d87ebe75bb459e3323586881bdc144954bf98d2ea7170ede558ea3)
(pk 9 29 0x3c90293230ceb923dd3f5dcd60a797b98beecb2fb1ccd3a8ef8d262383bfeb92ddd6bed125f1314d526c46364fdb32cf4e1eb59fb8e24dee24c2f6d5e35868a61ebda77119adfc62337e9522359bec1f03807d6a31da6367a4c2a55559296dcea604ea0e038680ff70fdac92c42306f598d52339fdf76acfb9ac761ac025498c06ae8773f75b318c1cb73b8eec71e2e1dbdb4789385bee3b794aa055e54a5c45768e918138472ab923d5d2ba5a5c4b91d9a3494d535847649554b2df757874261f84c8df69523796aa3b57d65d7b66624c76092a4ed623c80b094a9f6f5f83e24e0d54d6465f59abf743cefc1f03bb4c4df99ebfac24c82fee254b3cce8151d7df74b8ed5efd47bcbdc62127292357a54766b0a3b71a349db837b417203b7907fe3dad8f7d65340abc80bf8f71e232067df4e731da64fd3e824beb976ca63b6775b303529bb51e333b614fe47c2dd4335480b0d48c62f7b22dbf4ee1dff23e692e2a5ad24be62a9c3207eb3d8f74b1746f12ca994896f04f022a5fca6498d6f229a5accce5f758f45daec3797a59a526dc6f3594d8fee02dd683053dca6499897df7768967f0535baebe2ec3))))
(br 207
(br 63
(pk 9 32 0x94176bf505ab46ae4de8eee83e3b75a6949c8cdbf18de1bd06e20df57eaf3f17d887f0384d2c7f238b9d7d414f30e6ff34fd49a496c7efdcd67b525174cbeb2f86f82b24a7e19ff5d4816fb71002fb88dda4685ed8ed2f8e9882a1d2534bf524b6a319a554c6b45ca976c332324d9af717c3f5da6f4bfbf0bec54df702c9453fb236f71ad520587793f50f2bdb19c7bf98b842ffa4b69df66619bcae4972ae25483e41dd0eff82866f724c7ed98b883edb13cc90ec9aeb872318d7aac3a5f0cacbf62e54edba494d0edd15283cd0ce5414b679498365c239b156fb8ca48e946ce574fd19c1c3569c7469417e9980efdeda8c8bc3f586679eb5907c767d319d647058b918461199a5d460a5b65ee9d63a872f96cfdedbbd053dd726f1258ba4c6776c4637bf847378e758eb69133b5ab11b1824454b3ef2aaaaf427518deeb333afb64ae686f3f08c288a66f78f)
(br 163
(pk 4 8 0x6363fdd9ca9ffba463783414b6eb)
(br 72
(pk 9 24 0x12519bb69535aa51b4bbf438bcb5a541366330cc13ba20c338205a3566c69662748792463a75f8296c59419194d473fe68be8be580a460917acb792d9fd5397c0cc8cde98a2acd2c743557ecb35a5d9a5b9575769c43a757f5e7ac0eb3bad2ca75e2cd78234b332fba9529749883ed8755dc5e54717a3380bcd51ca67e7efdcfbc15a4e098535a1c00a2e973aebcedca9ee6f0a6941b1824815c5c8bf93acbd3ad2d24b633af8728a9df86ad38de8d94c35af94c3a298edca93f5ad9d2a6f50f9a669aca963258cec99a37ace261dbdc65e6bf4b7bbdb3b6ea9322e43feb8bb6920d73475fe79333ff74fdfb2ab355f9ed17833ef4e55796e9d4cc774b950524c8c5496c66bd562548cbe85a8e31dd1f8de1ff6c0911a4cd3acc299a1f91aa492f71db5eeb8f)
(pk 8 23 0x2a50e9517dd4162e25b19eeb931497543918ef9a9704cee3f42fb2b31d2d97c7a774b658d6fe577566bb44b6791717f58ed45cc5d69546dd5ba0b5ea33f42f76ca9499db3b7662f9eed675df8bd21e547ba58f78da48a9eb0cc353ae2edd43919d4dff6c5e92d2aed1ac8baa7ad054477219ecbf4939d6eba92b0e8b95d4d9ac52e0942c14b693bc92cbe3343a4a2f52975e9c232a52659a26bceb35b35fb46ab37e1a6de0be2e073ba48e8cc9ad3a3625f6c143155918c46a11fe8468bc38eb97a316c25b3ba9ed51afbf9fecfdd3ee93c7))))
(br 72
(pk 9 31 0xfc4d0e3b17a0faaa0d2a925b792f9ee8d86a16f34be3f798f25a894c37bfa1f41a9bcdffeb39447e33593a0737aed0ff4e3930ae68999aa90c7f4ec37f92e654fd358027e9a58e1ceb4b1da5303bcbec54c163fb92b1e0ee1c2614669fb060af2a20f92e0b181ddcea8f336abdfb65981d0e8125867dfaf90364b3e237b245f2f42fc0c941555067b2d8de8d94e2e632f84d4737a972ba05261d796919ecc4724f730a4353ce3824d2a99a3e977db884b69ee95f8cffc87926ec5050f7056c49cf6dd8ed2535bed1ffd69c0707ffcfb03c0ae51a3b704efd5c4b376d1ae2eaa9311364909e3cfd6e9ed6e89fa8149924dd63f2e2939d300dbb7dd47451da0ba5dfe0a4996df40ea098d54b91b4b877b744a287d8ac1caf61d87c2ee8e5b7f80e873a6a3f9259cfeffae28f2a7ac6b3750756c9fa1d82d47456728d3dd2af52fb96cb202e0cab882bfc6b81479539a20a1ecc7da83c64bc919dbd31bb9d6c467b20a28e92827aa03adc5c8cf23f1bf8baf96c53897db7466951d552b9daa35e7d8d7e47e9180c6f17a25ae654f64bbba3e6f4ae0ce0c091731fdad84614237b9897dd6139b)
(pk 9 24 0x4122e31071d25a1d05ba46133756c6bcd19765da4aa5bee7eb582b1a791aae41af5230508d52e23f658deaf09999171979a8943b88ea0d9d446f1986ad3abb46d2abe31cb646930cd2ad3b1cce412d83e01bfd969659093582fdd05315797c273645d25ba9b311af35050e378bd6fc2a5f0f56d4c6efcabc76a2f4c931ea8d55963f0531099e56cbf1e3132c3504e68a6f7591a4cf8e66c79261a4fcdef2072a45541b4e53671ad88c68de544a9639effa2990e742875c52476f20769ca94a82800fea8d64f7516363f513524517ff53a03f901cccb60a358cecbecb2fb35c183b06546ebe8cee493230de072a415fa873389f6c3a208ce3b1aef4e9b9376a5c93c3311c05bcc68ce1f01ffc33c6cb80fc48d6f48c558d6246bef34673d0ccb6870139d79df9db134dfe8fbbb5251bdf6b925bc833677547c1f5c84f1d3685e5887c75487b1e2a919da7e9ebc8662632c69bb2153e454b39d4c565048daa4bc48ce265f4d8770e33b7b8e11a4a0b569b37a2f3f61603a4ab27061520e873b788f46f8b88bdba3eb)))))))
(br 180
(br 158
(pk 9 29 0x1fa19ca3ffca5f38c413b98d27e7977c709e94b3c1f04263db0acb9b491d2a4d7007cf07ff56c4a4e983f3b27b7ee605a57588e92127e5a52aa750b874c8fc9603bfc755718bf7da35db1009ecce4a75ce983e1d530ea2813b3db7b9a0d8e0fe9aeffc73ae6c94b3dae14e785b13ad9e9383653672a1631c7efa26391a100c929fe83e675535e0937de1a87428ed461d99c35451deb42cd3728ef0ec162fe0b4a90e92e5305aea4d4f675a328c8e76ebf0b6169383412571fd293b746323f1d8532c13fc9edcc96238fd0674cb7fd0defd57e092ba16d7a2d193639dd2e8dd728e48e71d46a5dcc76e13d6c7e4b04e519df3c413ac43f4b59ca9498f6d4685d50ef7bae1c623e85b211cc67eb1a054a6b6783ecb00dfe8a7dbbd82b151227c8b70909f3680912b6412d809a3d6625b86a834b03216f9e16c96f2cfd3f42834121f4a4cb85897442dd2fc80b647284b1dd97fa52fd11d0b82572eb42cbf19697275480da22bd0d556480f41bcf6292dbdd5cf65f6ed71e56eb6fe2dd02ef3cbf86a62eb418138b4f6ab0e3d9fc5c77a4b18f)
(br 146
(br 160
(pk 6 24 0x1897d5ea2fb92ea2fed049d28c681d223b7fb18ab57174ab172072517a150c95cc4b4962596ece6f50ec7)
(br 210
(pk 6 20 0xeffd9050fe47ee3c4bea2af40b1d062dec825251facdaf1714ce9db8d054fe1db181ddb1d532b827bca20da1dc481b5d651e2ffee76cb52afd)
(pk 9 31 0x6594c766263b3c5dcc2a8afb7f7dc33ed8e81b8d5f3896a5c7f8f41f98bb9ddb7f0b7b1885f71694c00a3d2e3ae6791a8cdbb64e2ae0b57d1e2fd292b8ed9e93a5d27a548f33a8b2d8ee28d16bb697aa17de5fd1aaa3afb10a5d022d4a95ddb478e5067db0d555df511fbed2ef29549d0bb9a1cae33bff7825fa0a108426b0aef988af1e3dce8b70d90480b17f49216b216b3a4a6977d27331fe2a818754c4bbdc7504ce0dba8b733052aa1d4c7a3eec8cc6b0a41c155127c381b6242338228377ddb77a15758dfd3f51a412d90a48ea6f8cf6464a60dd98d74d2833f9da2b1120ea8291bceb34396c10c3988cdceb23b043b73acf91a8cf41404473ba8b9d2216cbaab5dc58bc96d6633c3c5c625167739a50e3f99cd31e1573755995fbc808315bb4c7b2dff9ffcd24e726a916de59690fec6bf1de58063aa2d5964ce0ee5a0cf40259f29518a4f3486d0e47837cc6757ef19c2a827fb49de76a252eacb2b67fc9297a954071722f157f340352fd54b5805ae81af7e4a1ca45c367df78354ba0d96fb5d52a65abe6a3d8cde96ec7af1fe767f07)))
(br 160
(pk 6 25 0x31fce33fd560f92574c96a23ed2de273cdc8b45b85abe3b2ac5e872a4a4b2fc7477b5dba3a8a5b8bd16e5b1478cc35039ecaee2fb554ab3536fd)
(br 161
(pk 8 29 0xb31fb4cb1ebfe0b8b763b0bda9cb38f8c7359d010ed278c588b41f7dba1728fc8f57257c0ad9ad5adc63fe17680c49bfe29137a01cb8971db38bf6285d1f63b27d3fd27a02d5840296b975489dc0340c778705b04fc25ebd6e8a910b7ae528e1d4a3f713f92d6c2bfc9e466c8b7cd97511fb88ecfe4b239d75ccb439651f7fb3cf74df4b23faeea97151ee17f2e871fc910e93d8c2f3485476d7195799cff625d1bb670f61c7ea2e2d73fc54b692637719f5625bffe294acd5111dfe8a76052c6ce895171456edaec4c6b22d6ae3e658fab3e59a497bd4482b65cb5f98e4945ddab2172dde4ec67e32ebea9)
(pk 9 33 0x8749cc52a1fac56e6f54602adcde908ba108a90799fcae5f3bc5f6adfad71d823395e8c827bee92b5c5d6de92c61c3eb986dfaa37b9ab2f9def75918e7efc46f32fa8d67a9a41464faea0951a4e2bd42dfb966de692f9d997cdab21d6c3954d4b4cb313f4cef78a338d67f7d9656efd7b9dfbf59baff8b7127c38b41ca779c41e5d7e692a0e4101fecaeb296169f85b8e4a811f3e9aa555362a8ecaf5063f428f7053a6777da89fd8cd6aa43efc84ab25ea7e839fb8e2e85a3b908ed65fe4507cb7a60af4fe1a9ad96c731c1e6cb281a1c3633428ea8d65e9aaa1d9c0d8ee5b07ef20a598c967e1ee7f59b1cdaa8fc750ea629b5d5515cc3a37507fa6feca885eb905534536bcc93c9120dc82a1dee59a30b4ceff2ee68fc2ee38a72588a30d316fedadec677831fe5c38ed22f4cae82b07c87c731fbd14c7ff19a899a75cb730ed9a5a414b208aa3e65be8e7d68d15ee7533d95fed87b8837bd92f8f76dd2e0025fd702a0856b38f749ea349337b6df9bd62052bd1bdaf32d5c663dfec63ba77d13bf1acde981c9689558f)))))
(br 155
(br 146
(pk 8 25 0x1d75d223f99fdb7e9381c7fafc7f3f3ed960d42cff69c2de8586ad5b7e07832d8fe4d483c02c60924d689f6ab0e85d75a6741b7661a3fbf7304b18ec09c70366f80586a4dd7bcfb027beccb354825a678fe8bc5601693db51d2af3b7bbd4798840e2edb54533bc822ef55fb3e452742d2e26b5da4763fb1037ad3b7d7899e41aca4edfa5bd304a1606d264d12d06c020da162d599ed2ba716efe33acc08fd5e269fdf7e2aa7337e2a4b578ece612e2954bbad67f781133a5cefcf3bfadc0dd48c7ddab82ea41e68a057fdb52add46f4d591e4d5f793523059c7de0e78831bdf7edacccc828ae6e22edb526eb888902efeafcd)
(br 166
(pk 9 23 0xa92af28aea7ec27a896e04e1567a6854b4f067476cf823fc19f744a3220957e7de9c61b133ee5515ff9ec333ee0cb45ba0cfd2c20ffe09dc2697176858b6cc7dad813f5835e2aa7fe685a9549d8e54abc2def4c61adcc68934b6f7fbd33a7e4897b502315594c5498192df761ae56ac765b8209a5eccf3abd14cb6c76acb76de7fe22dabf3416d57d99d904dc65b5ca85bad55854a5556eb4c69b0431fdffb8f3257a92b5e7f9d876c904962a2ad884c52d9967fea2623a3b3ff565999ebb51595d047b317854e30494dc99a5d6baabcbb3985615b89d336f2ecf2a9b733fc8adef4c27a899c961696e856e6f4c27c7c134baa51b3c8ef1c2d6395013f51fe2d03c125e9facff630ebcb7615671dbad716798c0f7874ee42db50ac896e13632224b34ff70543642f763b20581e79042fa38c3af036810272da8902e445818e367deaf51fa8eeaf77a04c32ad81968a296c448a0c2a7720d0b55a13bafdc17abaef8b47eef2232e93)
(pk 8 27 0x96fe2fd2a93a163d29a5cab556330cc7d62cc1ef69c831a9ae7fcd3bcef0d63f59359e0df2a49705c42a4188369cb7f374cbeb1d8d477c2cd21b0fedd3bf6ac725c2dd6b951277acfdad869efaa3fd7e20f792cd27e0918641c72ec41bf838ce4d417dbeddf706b965b45591db4fdb0c3efc6266ec8283f246b7bd023f1761fba65363048cdfe0dbb7e99db75b368cef7592c131bc66eb8f443a2dfc8069115eb6f7f96dab39f7826ab048cd2ea293)))
(br 169
(br 189
(pk 8 32 0x7d802809015583622b07f07bf189da9a31b2606f5e9bfea6fc5adba3e953ad3760f7c832dc1bee2a31e95c120996a56a0111b5b9eee80415002394df95e9e615f6c76deea6a39fd021d736acdea8c64094d3342c09ee850a505d93b7cee685615a0aa31d7d8fd6c7b23254df919b7eb57805a05d819ee32626726a05462b78f65e8460a33efe9c16f9578edf32dd0613c6412a39ed0ad5ed59f8f7a7399de163319d4c950a3b85a3ef3676b8129a3b16caf55eed1daae797fb3)
(pk 8 26 0x3276988c5d32db3d46e61fc5820949cb0c60c2dc43133a2c149a8bb11cd23a9394c1b09e094919ae5ff0267683526bdb04abc66dd79b2e710474a3ebdb1fb3d2466f72ac2a4e0d42b5902c128157b9ca66228d57db3fa49db497b87bf6cf6e73fff8174e793f42c0a665a19027bb4cb0a09c0449fe7b6d58ea4e8488e79693b6f61ca856af3118acd9f24790b650b19b9d35d62333d37c8b7058f442e67b88efb00cc43b060502c2683dd37a76e28ffab0fc0b661276e483bdb3b739268c1bfb6b33dccc3de58eabdce235b32facdd49cf6cb017ecb6dd518cd0d6b00a4ea6a0b0b5fc0ddf826251a5ce0afbadc098581423f382466f702927895693511a168afb57a05bac46ef97db5c25ebb235))
(pk 8 29 0x33c0b3bcf2a38fcef059064d07332bc76f2cf36e1551dec8884db3fb8c74b5b208fbefeff59cda71ddd696ea41281132325f5cae31d6c144beb128cfeb05cb06386c11281da77a6769ee0add7126f6d24926f4181daed3ba80755ba89836630d790ea7f26ad7797da716dc413d89bcfd8ed01ddcc4f71ebcbaf78258729dea41b0e9ec1601a940eae3b4ae5595e9ae77109d88909630a0512f6ce70b0e84c7efbb3dc48c33053d88da759bbcc71ce2259f9eda70384aeaef04f5d6663471575e932887477f59df2a13c8173bf1c55d1cc0e4d4ccb3a728bd9d688abc8ddb2c894eb05cb49790cecca3c45cbd67d1e9dc2662571f82acde5db26eed5049c919f6cb6e2972dd642aeba328d662248fbcb4237f))))))))
(br 136
(br 145
(br 155
(br 153
(pk 8 31 0x415353a6e0dcee5abf3d98f06413f3480e252753572ea773ffdb6f70cfb1f8dd9cc7a2d70de2a7949bab71106311fb1b88719ade9a448d1297716ad4649bd0e88c6e1bfef980df2afcc53881c7e01c1f23fb1a8773492f2cd92aa64a537540bfecae4b57b35c5ae6f557bc37416fc5aa2ef4a81b16bee8b9aaa9b0d1ccd2d5a167b4aa0de5c555444b7f06dda0d4fca3f6ef44a6f092a1dc71f98f818de2d222f4df70a84f44b5d5ee20d556586b425131cdd36cd08ebd42aa7f1bdae5361a3)
(br 171
(pk 8 23 0x2d2e552ac91b2c88df827959d5a8ba984d6076ada78e2d5cbaa5ca939bee2d7946acbaf017463570ad02cd0481f54f7964a947c9704b86dab5640c2a8da8dcd375c01803e6f62a442d4646c3df17a730fbee51d79ecd36f4016676ed8efbf3548a92d51ba97423511083d0b07cb7616384625e38bac6a22107a16c25b82df72b8340eebdb3c86aef47c1e928de2d6588417f95464bbcb64cea61183f230951209699e28aea2ef46c12856445a7733fc12ef488b1dae1a03f54babc0706f7c07ed9fea2099277e6800bd377dfc41f2c6a279813f8c3926b7b7a8aaf23185bb3ac6338bc5d30c42a6ed)
(pk 8 36 0x7fdb551bd1f3fa8b3d165be68139de1ae2f2071fa086ce6ab14ee48b8a4ac69292981395693834fe570a8fe4a46efc7f8ef6d348b77e38a645bb5a633cffd75cb293ae488b7e820d712bbc8fd8e7f752d39d1945de95790f9c5de63534b335de0719ac1258ffc59e69b7e2eb98fcdea259c2d0fd9d521a716896ac9af64a952ef29a16a36fc1b971db5e0eae4f72be50fc5bbf9bf6737e1aa119d52fb8ed6f4950b5fdecd7970e7045da8cfcc7173482e6d30fe48a9af31a98b32a4ac9f2878ed15d4c1b0481c5d46cce298685306ccffea21f51ce7e40dbdb1d2eaf797ec1354c1685a2a8dcdf62fc1b49d8e8b28fcbdf01ea9812481be6fb77de55f91f5304a2a5ccf3623)))
(br 163
(pk 8 24 0xe2a632f981f5ba2cc9ffee7534948bebdbc28112c9af61470f319553fd78a20b231fe461efb0cbfcb3e57542cdcce76dff048b1371dced30648d4a63f3f92055e1a95d0a8fdf69f73cb9e51720f9037dc9aeda262dd58e898b76dc560fa083de4b76970f09e523a4954fecf1522d57ecf2bd9275d2e2991ca904f2460d83ce7ce6533abe281bc523794e479454abed8e0f61e6396bbf5bd)
(br 123
(pk 9 36 0x3f2248d720d0f715ba91ba083ef27b52837ff52b38d264aad36ac82ee1f974aa373f95dabd7e184f2dc730d65492d0163a560ba0abd9eedae4eed591a24b741f79a4e87eaa0e2a83fbf89af149771cb155c427bee8b1e768063728c1d1a0d659c8373dbbe9563d0a360d99cedfd06f57ed84374a5fe6b509dd4744836fb0efe80f967b5792ddb5283e06e461d13e69700c123b6138ba071a5cce5ae7f51ce6eda5ceffa0e4f6af07d2e2ff9e59f87be77246c9075da64e66b99a3639f1dbe67b0de3d5ea3cd0e28f9f1d3d81755f69350d5a7048eb2cab5ca61bb68d7eb0bbe3b869b7f13f49d0b48f313f1e5b986f689faa5d9472ea54a923ca957a559edbdadefb69d01cd1537211b4c8f7dd2769caefd06a54ab77d5e5488d1acda128609db2ac7beca94a99458b)
(br 119
(pk 8 27 0xcfafc84ee092693fce3b934e91f423b495a2b8ad1da4723e899b14cd824fbd8f676f7bbe4f91fcf1c058a6cb769ed5ee72d47e12b93f44fe1de3e843791f861390271c24fc270695cffbf77c3a2d2dcab77cf6afc731d85aea93e618f699a7327cf99b84530727cd65a63993d934d365bbfe5035e3cfa52a12bbbf54cbfb895a8a85bedcd30a37e2de226d774713403c1b5bda72a7c726a1796aeddf55043965a76e8a8e51fca828ffb2aaa40f82b340ed2d8f51f03577549ac776cd6fb919db0e70b8ed4d46d1a26e7acb81764f5cf11cdda4265990fc8e63d1c467d8fdedde9a73e29057d5c27688e928a7b118ff34edf195)
(br 101
(pk 0 0 0x0)
(br 115
(pk 9 27 0x977da3c46c776dbb01b566aca39f1f67948c06d5ae52a4e71e3b727d1449dbcdff25dc350bb68d418bb41774a972a943525b2cb7611c81cefe63dac8c1b77c279da952a495cd08fc90bb2f09e50dc8e08cd4d794723527e0c23eda859e373941a7ddf6b9da5365abc1a549dcaf29a540b0d55fbb683793f50a586e76b1d0629f6ff4e91270f9bd8a33e28f94468d1368497a30061f374a8549be589f3b0647e127dda64373f68501586e463205b1141a24f682e1b2ec8ed76ca323148cd119ba8dcd4cac44034494c728376d967da8a0d4685dc3c2327b8098e2323fec3c3a76a358eefbbd3fd4d4280837eda6acb7e952a789c4e646d7069fd059a95399c9c340ddf3cb2e11b0bb54216aa5db152f288c546989aed808e1f94a92e92af288d4c30c1c471e35e7e24246853e4de18e50166d1864e1822214680cd3635cacd7da56cd5072464d1fc2aa38f23c2226a0681610dc3cd5bd9ff640e50f123f35faa27fbb5960dc5)
(pk 8 27 0x1db279423c173ecf1ac9a0e7f053a51809db8a54992287c32e73e156aca92581c231a95dc5db3a590fa5f8611f448d4a4bfb967fdf6e2b8a6b23525d081dc66523510561408deff47834ae2d71f21f91572ea01a5c9a077d91856a7c477db8462ae34676d3ffa3cb29424b63aade1be7d2ea9ca93587e1dd5e85bccad5bc82c3b6405952cfcc15a1e23f784092ebb237eb5c3bdee195d51bfc2a25cc968341f91bb4a9a38a3233911e7f9baee18f6fcd429139c692ddf206732eba9cf3d1b33875dac645656de151d67e952ef2ff1c9522a7372cfbb35964d70c2a45edbf4a902ac6968107bedc3510d554a90fd8ca95551758f579ed66b9a8cd32323fbc5d46de54bc1)))))))
(br 155
(br 153
(pk 9 33 0xeb58b96b236fc1b3480f8cc3049b8557267736ba0d8af2a93b7e961a8a39d6d31f881be3a57cb5e4908cdcdadf8374649cb0266dde8b892a375298ecdea02626ee6ef6fc2a0dcf9d4de012e2e657495de06d5de064697fb639ad5efbb2cb40b656526304df2740b46b476a39e43e150c9b5836950c34aa6d930e9354c155766b6738c5c8d2ce2926f4959650a8f8e3bf818168aea4d65a52379ae8c92a8c475efe156c736bec1bf2bbc6b8bb9a52cb1bcff446b28e3d51fe695546a4a558fdf795606ef518aba39a208cf46e3a6869b578e831442a3f28ba40c2a1d8d917a9a4afcd4bb9eb83584658dd45cc1b33bae10551b4bc6b7eea43efbf59349d254a3f410d036e24d2ba4afb77dfc6e6f1a48d0a86968ffe983aa60d4506cda34b3a352ce20537302f2c09d1a9b851b4b16cf8eb84fe26a5d792e61827f9525d2525eb89a4fb1a887fc4ea4e3aa8f2dfa7cf61fab85bc52c8c4b15f085334e11688f35ae6f58eabde631352f25162eed)
(br 159
(pk 9 35 0x1f7610c6a9b2775c82547209d6ed88fa1f70aa49ad23eb19873654950e9864d63244d09b8efab971ef99a3a75eef9265bcb48fbca957b454b1dc68ac675745938daec62ab0ffc748885151b24470f863e5356cd2dd22dd956efb48ce5a5d33dc6361a4c44530dfc6e8b98f06a29f3b8e91115d3ea3753de9564ab127f8c92bf37ca8db5640f5c2c99e2ee205abf2ba840fcd2846a592d2487c7da35154abb97127cd63ea24aa4542a58b1c4bd5bd84ff14122e68bb1758d2531268795d3d9ac1b0383b84bae3d125dc41b410d40e57fb25c34cf6316a09b81b0e96aa42a5ec5438f95bf06c8ac71c1bdf499b7925a5f6a5794bae5c4c39aa60dd2434d282a52d4a6b525aec0253590d09b3cee6195d51da760694e68926eae16aad2505e1b77cd7a2169f81ad775c703d6475a70a9ad4a1aa4e61b5de40ecd9f7db8aa8cb2d453393ea68b55079113561ae2498bba8361699d0692638ba2ae557ed59662c61a995c9b9a0aba99c27a5c1f1d6227b7d8fccd074492cae4d0780f8eaaefb4925df754529b1e8e13fd8cfaa6a5ad495a70498e0cf685abcae3f6aac7e450f717930dd4b572aed)
(br 165
(br 146
(pk 9 32 0x2bf2981c7e005256ba06f1b5d2e03b5cb45f86f4397a0fe1164cc78fdac8618845ea45c59ed7408b41dcd664826c97177b3dcd0296e4df6dad0de5aea7b46c1b5711b8688a61e0910e0e444966771512baca4e3b4e16d516e5b0716b28d6ac9b5c2d939864a9350481cd6a3b4e2fc5ee59e6bf22d0bc170c70f7988bfcecf6573998b4fc47e32f087aa9373494efc7145a1c6eaa3f25e107da72b9c5264a4240e24f19a792bd36fc8d0ab86469d6b0d60598a1de98bd24f04b35bf69d4d342dc738b350e7b4db825e995da730dbfebdb15c0ee29230c1a4a09636ed1b079edc4e61b2b8fcd6a6af13476eae69350f8ce0dd930985c62f347722c37db0de2dd9f7e3ab8e1c70a66f002f4c5d10b3cce07636d6b34ddaefe181b181fca2535ad6055dcef6744b1ca41b30d53a8ac675742f7db4eea4d510dcae16ca40e691e52c752ff702499280755949359b5e717dbf903f70b5dfdb23)
(br 102
(pk 5 14 0x134d66f44d4b7a68ba8c4bef3bf1c1f237dd420d61)
(br 154
(pk 8 21 0x492d2bb2de042a06d2caf93503fcaef03f1cc7a2574917d891a35ed624d10d24a0f168031db2ef49bae047f7cc47597549d4a070bb3a6e1d4a45def6f2b81719377a071bcb76066dd8fc9bdcd35ca3e546ae5f6d39dc9a0935fdd72771f83681258b5f6467db4efdf75c83691778ded383e7b49cee4d0591b9b02dc70f7da05e535a4e0da8e598dc684e2afcd1ac1b0d6200b2de6776fccbcd70c0eb24d2bbee3a42e1cd888dd6172de2ef5106f6c62cd3b)
(pk 8 27 0xc41226838ba8d1366cff8b0855d0ee257bb9ec63463bdc86e01726ca3453593adfb181c3bdc87be6375c8a972a6590161f03c905b738e46e3064d4e8d2508d15e7bf85dc0b87453b2d337fde778b2741754625c8dd4d8cec32cd334a2d1212e0df753e1702e30cc98e96b4c21a617777927a9b4eaac749537b61edbb48986e1866f32d439f4e69a758dfe1d6edfe77702e69e107c77db7946f1ae055fd52edf84a2cb5ad74b745caef4c353da6ce7c4d23f207ecaff27f0121f15f1d2c6b1adf42f25839f703f6ce7de17ea39b73dd524aabbc540bf17abbaf2ba1536ee2edaae6855e6f2a2ef64b03a4885fb6c4ee058ec938c77ca6bcb4619ed1fa2e326926276ddc2f4954645bf91ff29355e36ff75323))))
(br 171
(br 109
(pk 8 29 0x19e46091f58655a8b9324ddb08ddaef3a0f6acde8ed3cb5f152e5790a8c5d1dc46a3a944d24e46750588ae8a1091a97ddbecddb4d0baa8af04a2b4d47d844708d5d3aa31779984018eb2ddb23bed07a904742397756dea61bd02af047af16847ef555191a8ac5e9fd87347d0af4e8754617529272dfcbbc16bb72dab0475155779d63abbb636f83f7642384777bb61c9282325b1feec22f0efb65940c5d548fe774695d812cd16b11debc8c2dc2211268293acb37985723a2b08cd60d97309740bd1724d4797358b55211aba597dfb66ac46a64b92c23499dd8eeda2e4d4576c90edcf4167)
(br 151
(pk 6 20 0x106ef259de1ad3a367f65a858e4d75017db22c9aef53048ec4d1d62f29ab2a68c54904ea8cde8ed9ce647)
(br 115
(pk 8 27 0x19e3a8fa0822a56b85b2eb23869325eca2d8625be89761b3d342d2e9dff29e5622122f3d9b6576e49b5d152576c7d91c8b278936f4b285f1d1f399d4125e8c0fa5ced4d1f7ccba11b133cc9fae1a926cd4bf97fc8b3ea3ea56b8846791ff81d463b53cd665c05f94774d3be7756137ca2e9dc5a1a9da9708d535e7325dab3ba6b5c42a615dae96dda352e45f29c3018b5049337716071bd8b9e46a73cb1083cc5676f229260d2a5db313b5cc1523518f2ff80c0a847e5cf51ff68ef835dbff16d767326ed45d0b65c49a5d1f70d46d5a940345dbd20e4a31c5bcd04c41145b2c4d45f29d15d4c37c1ad0bf31d7da3e5726aaa8e1523217d74a52e55af6135c1c5d3b41a45d4c53edd1)
(pk 9 26 0xc85cea29abaf1762e9f454c19abdbd463b45bbca617a3ee15fdb8474724d96f21d6981f459ed5222fbdb783c54b4c1624bfe12e15abceb5bd05d467e15275f47da3e9f9fb4248376d251ffde7da15a8bfb035a3f0559de596216f43b0bf7cbd8b42e575db268fcfb9709813fbc9e15a64f2147d05c16eb80c11976c776ddf64f179aea642f642ec9afbab117253b646ef049fb688618eaca091b5cafeaa21ac515f16d5a0c7ed54b2c8b536ba5cce1afdf981fd35622dbdabe61a83cfdaa31d8756e7d4591c3dc0ba8bd494fe0d5520dfe51f5662a90e9aebc6ae0c932b8bd3f83e526ac55f33fabc37c0542552cf46d54fe2375790590bb56afdbc55abca9ef33c779689aab54eb8f2d6a608dde5a11d7bee2f525753fbb43f5529abdde92834de311ff2cd36de418be12bdab52908462df2e683aa924c3e85535deeab929a1711c5ad5abb6f22cec158aa337a0907))))
(br 166
(pk 0 0 0x0)
(br 180
(br 146
(pk 8 24 0x19e696ac9afed746ba99c3b8f199c74d2afd0b26835aea352b0e7b3c9fa4a01cafec696dda2d0eeaa61aab81aa9d52a968feb24d2bb3c1a003961e24aaec7dee2b2bdb27b2dd04478b14d8b5bd8cb2d7928f8c5659c738303906ced5a4be9dec7e445bb81cb733ac8cfade7d3b1f75d22e28d6fff4176ad15ccd33ae33a495373445abf19d9ec4949d4520cd30482b21f9a43bd81bf266acc907ccb41f119de5120d17e7b45073b69a2df5641a5bbe037355fee1de7b41ca59e1546a25c3450270680e5bf6d241f0dbbe494d552b8ff8f446ba2add163f7da24de99b0e16f107c6f52c1ca790047e06c3efe7799a7725551173688ffdf8b98dcdfe6957e46838fdf67fabb56ef7177d5512a24d97)
(pk 9 35 0x3e9256573173d9ffce5d167f24ecb7d8fdc40edf80145c1f1503e7b05917afc97a2ef0ba97d75488d54b1152969b75137fecd06c76335fddf9531e6c769141ff46b863f25535f6aa876263bbe7f8914fa83b66cabb89b532118d1936cd8a67b3756206896fd011d06dae96ec741bbf5e33e6c1f779372745d107726a9a2822eacf954492ddf7da8e30959b8910b56a345517b19ad73167ae51a8a0fcaabcb49b779ef89365d026a9aab198ca9e506871dbb5defa6dfc832d06af6fb717d45fca1f7169bde675cb0f8d3593b935148b3ae2d5bd9f716a58011dd16c476ef89a26ddbb89c32687c8fb1836216bd1d5c83b93f6bfe7fa1c762c61b1a9400aa9ac75112728b48b6d75621f2c961a8ffae1495dde7f9d5520e3771deee76348e986ef6bf53ff7626b5cd228ebc94d875561dd7ae4c34a6e30bcc706c9fe8b26a0b935cd1a9f6c31e6aa474cd6907c54ab92d0e1542dc4672e5b3d65ae83529711bc7efb550792c1f8339eacce5ef061b6a81358eb5efdd0562eaa41f57854b43f835dec60f8ba8a895481e89662e9b67))
(pk 9 33 0x6beba2a0acbeccf4262aaaf77968a947d2d8c47d2c5e8719f1ca19546c16d0b1fca57efdd424f95347677d93fe2b9ba99c2b3626d2659548b4ae8558e0471c716ea9339ae7eeadfa1c3e205c628db37ee67754db7e1a01fef58d5e2d5cf955da3e26d2c012bd02e7977ee62eba99dfc95737dd1a5736e0d778b755a6cf6d616efeb91af5d9a62af2adf7530552412a9c00a2409c9aea2bca9ac897f14e1c92c5b5a2bfdccd5b943c426a5b996e6b9b338f2bbbab999cd6af26a5e4a811566dd026767b885e872996e379ac2bbf94817813d7499ecd6673fcd9529494e886954aa9bd4977b5caf2d3d9fc1a63fb43bca538b85a8aafdab7a62dd2d02ef0770f1721cfe8a8144baa523fc692b3c4b953bdae2daf3bc97cc2d5716f44dfb0cab15d2625e3bb409bfe09f4573f3486acd20adc120991b17b11fc8d968a764819538c32f9b196b7a63313b450bad73b95cd7b2e1a2a8d1f35d3648c36bb7654a4ac71525b0e3bd04b4f687ebdb)))))))
(br 115
(br 159
(br 126
(pk 9 29 0x7bfbbcb03169a79be088116060081a8ff7f5c0fa5885fc9ee159b74a9aeff8e1e68a7dc71d8191121dfa8b95c7ee2abdf06c5a17e1adfb580ff95584a8bf5d9e2f4d77de7ddf06b7e0da3e74c9a2d30cd75e05f81bbea3448ba74d1f069b730d5d2be523d8a81ea6553da2d1496458241ff47c1b1764a8c66c09a22def8c7aa8af27b6fc968b255563f06c5a15fd085e8feb8a2cff1a905fc7f950f954824ddcb8eef9d3af13464ba44a9a2f8463375151b6f268b5061545cd29b669ca5c6b8fa39551df27b1744b8f9ae9a51aba620071e84dbcd279326655164f255dc62747dc63c9d31ef44fb1ff18ecc2c771d8b38a55fea542ce27546aac7163c3ca6f95c770948927bfb4327478e4b07a3ecf607ae6dcd661a5d290a86b957fa3944e05e451a8b1fa098eee8b944dc32758d9e037e593d04bb28cd8b2094058cee7d5763709f0ba247e85a0a8e8acf33e5c3c8f45cd28a358d0b07c1e7fd928869063d89460d3148a5d0b7fa0b19c3a3a2cba93)
(pk 8 33 0x33c5fbb0599e8192c456445de8bfc29551cd754915566bc95f7055261ae2aa98d284e82b468f9dc4995264d7ef8ee49e38ed46efca33bd792a72c64d074fd2d66bb58ca3fe34abec8eddf8fa1eaa7f868418bb342aaafa929ec42a935e8c3b2a634fb34366bd08e65cc43f49b3e30c23855d85e8fb352a655333ca2595530ced1cf937a7f67a0ca322939ecff63ae79c264f4b77a7fc2ce1eacb3012a9f80951ebc51e4739e5340554d2833eb56977dcde98c105ea3198f9f7c624c158aee7dc76a5dfe9519367b2b51f6ef5d855457153a2ab3ccbfd654659951d8b8f))
(br 151
(pk 7 30 0x1165adbf7df4fe6b03b7e82e14956c261cd4047701a5516469d497b63bcda3ecf3f470e7daeaa74d27495dfc2a135a5535020d076343641970f7855496e183e62a91529f8b8fa972acc5011ba0b354745c3c8d2a71c5086e1f6ff1cc70f2aca662151fa5d549fc20dbbe2aa2de70e6a2fe5)
(br 153
(pk 8 35 0x733a0d4484f69c1f3fa571dc31bcab25a8d368a2f481bbe1fcaefb4a927a526bf2b86ef81dc41be426cfc947f0db7e3ccf96944fe5d0aa5d172540480dc53fb3fecf66940427b56962ac5a577703f931eecfb01b8607f89f70626cf89a41f95c53e742afcd79e68caecc37a6154ffdcc7a24aa0dad2e137ee2e4645dbd08f344db8cf8b50141509f5468a13cf6efb033fb7e948552ecd45ea8238a35ea91f8afbf29cc6a556244d19bd66c78fb8fc2731fe283a96dfa2b3d34cf45c8d1ec737aed)
(pk 9 26 0x23af7d7112dda2e8246e0fe7d15226f434fba211a9b7e46c58c68a5af2b5c1e2f5fa812ac235357d51ec1aaf2ac2f6782d9f7d17a13c9f4b04b186fe4a7421183dfcfb0b4ca2934ff84fb3b514364b8b40ee20db7ea1794466f4c355afdf00b3fabdbfc24bb5aa83623548ae8f8078ff951a2958afb95fa8e59e45207c062bc5e130fca47dac23fdb517dd1708a8fe1b02bf3f2935c331c26b8d37a7f9881d2af39e8bffa5c7dbf679464a7f8a5290a994d27963a4a0fbe915edf71751770cde9ac3c79ef80ffd8066b0781e6555128be6627a663455e07a454c6b8b919551f611bcb835bc96ed395685bec7e4dc706ddb57a5cc7797dc891a4c42e7d8cf3f2a28b3febd538ba37b098b5d96590f2c3517df6cd69a8b5783692a046f53093377db2c2ad706dfa7f6106f9411a6f7a79aa11f23e6aaed8362eb2d46321973d777a4d45e3944a2460d61979f9b13784a65b8b413ddaaa518b1f92a1e9f2ab12a4479a3a8f))))
(br 165
(br 105
(pk 8 31 0x531970dce66c5bf4170a36619b19320694936478e9964f51b35ccd3d73eed717a9630b2e3d3645969ac96e734cd7a398fe4765bcb7a346dd340b2e2dc75453623b6baa8dfa47c58ef09a6e68d9ec534b22d03515a526b4686c2a311d8c5b516cd0aa851e3a9335c4999347b2799c77127928de54c63afdb09adaf2cb4b9a66751cb761fb35cd3638b83a058b0a4968907a058e66b4a8aa88f61a888ecb32d570996d35d6deae0aef38465b71814f6d396e092b92d8ff6ed9fdcdda33de525a3633368d26a8ef2fb76d2e3a465511877db6ba5df6f2058b547478e9dbde0c9f66c0345b1d888fa3564f03ffe89d467ff34181676f2d4708e5cae2d5566a3c758ced37)
(br 113
(pk 7 36 0x18496d75360f8749cd6e1b9af94ca2ebbd138eed926a53cbce3e9e59b30c9beda0221323137713b52e3b8ee3a71084cb163707bb49ca49ef2c3f53b6691b927bbd2e23530cb76b7e0f52b88dd024b3eb3d2ef294e1c54618729b38c48e3133ff847543b5dcc58eb95299dfeaae2377788eaf11b7ac677aa9c9862e8f)
(br 95
(pk 9 28 0x11e47851265a971930aa171902b59ee76d6b9dcd797308a98e898d89fdda6991f54cee61ff79d5b7085b55bf24d459a69bbcc4abcdae970a92c33160d50c687fbb71c65ae974d0c4aa147e45f1c70db563c57c7e6b9a1734fca157ca3f7795cca49e3a88663c2d677337af63aa3db46df2bfd4c710576bbd55fe4d4b95d8c31ebdb417ca35d76935e5cd1b54c49b7ae7f6ed8e3844d30cca1fe10441a4b5caa7ed865ce2c2939f94f2b10c9f1680a27aae5de88bea113bb5c8479c2ce9736a4d791fddc2f531daf2ef4d36b8e4f08e4f0f6d3476c6835e5150778b76f398e06d8f8476bbf8885022d66b9d42620d93916fd21598e3bca29e130e69856b463debbd4733c1c38a60bf7502f1c2dedbbd5e6253e65b81af2908ed21f1d0bb29db6198ece977f80e7ea2aa29c79bd24cdc6f4639a57057923)
(pk 9 31 0x14c2ecb76c8f76b9f91f996dea5ccae59e73f54486727855de19a325d34326e37add9964d3a9909aeff22932a24f2eee1733dda978777a79596c4c7a9c0672c150ac5ea3e0584dc36d46d13a24dee3888a8d863c2acd7326bb754dd91aa36f4e414f7736a5449da37576134ba3cae39a2186624b67a04ee8d9352e4bbb42aa36d37ae637a381ba4de552969945f93525515517ac2190a533fc5c22c170b8eeb973c734c8b231dfb689a9bb4995442ed21715173bba335c5aef5188f6d32de8125766b3ced46c2b47099c3676339f522c14cda684d24e2dcc46c6edfd823059daed88e6f4ae838915417f378fbb37a8f11c9afba0cce769f79ce728d26a177855cd135794472e7351ae5f777a0d04736ce40d425ba0c4229e4f328deb2c2a651fb6f7385c0b470cc0453c65766f9126233fb1b0b2e2e3d9db7d0c98534d12736f5de8618be6ed09b19cd3439c6fb6a9e6c7d67029768854733bbd5ca25d5467d2682b1f9c32c3171dac52f0e37ae73969335d51273e211b1c7972f278ba531cb5c62da193151a5bd11c3fef46949847e52e64fea3eb396b4c7a269cd9358d17ff))))
(br 174
(pk 8 23 0x319bd3cacf7519a1abc96a7cbde952756335cc7ca692995d33867822a6354e599e126799208cd51ce89d9a5319753b86a628acf554bc1e23373e2c8af2afdab6344b9c64960971769e50a28990299c3565a2a16e77fb6ff2738cfd4672df3c837f1db1641131fd4f359b152741b2ceb16050930a99ed428942d545455e76acf60f30c544a2c1412ae418d5a4d6099ace8aa5f28b65a25fe77e16c7e2356e7f2dda2d9693bfc1296337caab9da49718a24c3c285884977fb3a36eb8ec8c72e5546d2ecdd7750ad1b6bb623)
(br 154
(pk 6 19 0x4deb887c83c36f9e246c26d70a0181b76fec32d3209d1f718c73730dda3cc5e765129131459bd)
(br 166
(pk 6 28 0x10f536e92a0553a4d5e52dc140344e4ae3a8d04d2c6ef2987d370577bed06c64dd54599448e9db64c45a6f59a39)
(br 180
(br 86
(pk 6 22 0x152516706a3364b52a6975269462e0a8eaa5b454b4c193bae2eae405f319e8dde5300b3be5153126f536ff)
(br 161
(pk 5 17 0x376366b6acedd9036ba2c49e2a2985716fdd5df7fa6de5)
(br 102
(pk 6 20 0x2a454f98751a8bfcc68a0d541e1a8b4c79a155763917441657e80f458d55c37383c639dff26bb4739d6907e357f152876334a5a8db46d6f5363b)
(pk 9 35 0x1d3d9db3b1ce75542bd416be586a74d9fd4838dbf39a69ccf68ba377817ca7340cd767b11da6efb6a61f5164d07d55bb0a80682e7f2b5de54661a34f2f522ca353590ee4a597d14d35fe1e75c89695343bf9ff1f2c86cd734e3f6e6c89197f9d347c26ff90302de51f70dce8bc7a23e9c7b694b340e0f9342a317f554492dbf48a3e6386e280deaf28de4b1f83e83634042a2d32ddaaa6e4db7a02d9acf195783cd69141bcb86e70ea68746a7d17a7dcdccd8b5543b8802cee683d066f50eaa8926a88a9ced24b77cd70e995ce7b5107e0947c8742815e61c821e1bd51ec1556540a2a31b10aa950ee285c8e1d3d82b1a2e68147d3a8fb35a7ca66b19adbb469ad9e697d92dda8b1f8bb791943b885bf546b0c5a833a7737a8f9f5df5c9fcf2e386c83453134b1d53a8de555c49a7f40ca266caefc770e9dc57215c9860fcaa8a99ae51aa55cf54e828d9b6d1ece675449ad754916891fbede5bb52ae4de94c1f716ad46e7730d48bff22fbc07c6298bc3b8088b87238d72d620f511b87664ba18f45ce9572615358b4036db964d31cd71259a5cdde7f37aaaed39))))
(pk 7 35 0x5bdb659958d96c72d2ba3e4d3a6ee160a4b7f9b83e852a971ff8fe533a4adf8363798f5e07069ad02190576bbcd7a23ee0734e1f299ae97db1742f77cd2151bd5502af6fd2a0f7952ea1338373676dfccf8b82a67259ed4475cc5d54e92bbd02c737a8b1ba1d5239ce83576b8a0d0b00c0efb54e3b511fa4aaa349ee1cc4dea2e8b7946eef1bd039a39)))))))))
(br 145
(br 171
(br 95
(br 143
(br 118
(pk 8 23 0x3f44611eecf288d42268d63d8dd6b6a76f9ca5796cb2c0af6c960d75a9f77ab940acbad54d6efb1f78c71ec20f65bbc234d5ccb9de9e8ef5dcd7e7631a72ee606b581a7a2bf6ce7d6a4cb2f2bf5d6c277af4de7db053b9db3b935951f5533a7d252ae1669e48dc989a2bd2f7c65633bd9cb4e32e2bb1a5cceaac29f2112677869e89ae2ef66a7fbd036042ff96bcb3d6ed)
(br 97
(pk 8 24 0x797e8b65ca90aa0506a8121ae2c211e3a4496379059b1e18f548e8457a891bf67cc61189fdb335d6ffcb13594cb0a0078ccd09a3c810dff1ff65a67ff0d05d442680d2d2279037f2c97044d657127c2bb476d3e23fd49df60aea8fe71d434a177c3697097e48cc70255902559ed1bc464d7dc0bd5ae1196a5f1c970aaa4f276f6c77e8c79bd498fbd7bbec0d1f4b8bd7927e041e0d8345a416be3b2dc4cd7692c06d1aed35897df4173a8bf42a85cc311a3d2604d2617b3d1e949ad5e6f09aedc3e5)
(pk 9 29 0x1573a959ecd769522d0ae9b1e47d7631dda8f671fed66734d85968d2139ded6b86384610a4d6ed326850d41504a7c64ca911b299ccd202937577d2e3591a8893f2aa078375d69c10a4f1c21824d3359dda00cf2c0c79afde46bcbfa6406b2d9a35febbc1e640052d72bfebc6b47b355fc476987caef3d3cb723b505fe63fe85bde08ff79dc51fd67feec06c451aed1ef5553a6a2e26727e5dab3ff9c89da6aabd0c8797c296b856a94263b60bbf6435bb464cceb94fbbeaf678cf228f758bb7e93505ab598a3ad52e724d65de4d1ff1e7ebffadaeb3d4b04fd131264b76ddccd1428f83d640d3e93a882596778a0231eca613ff3d9a7786c818f5294aca65bfddfd624c83971440ddc0d4865ceb11abb6d5df612bab2972d76e31268f7383c8d1520a3e29975e25f2d1fd665dc9037577801bb53465c173b3893fd1079f5fad)))
(br 155
(br 109
(pk 9 32 0x613ca5bb6070488ca69735972aed58ef964107f78d6f68ea4767a3ea55352586a3261489a3dd5ebbdc561688d1f05888967523c5236824d650f4844dd589397768ee8d91ecf0d45dbb6b91348cf6c11dc244297390ede5aedc9aeb5b577aed7550b082f1cb0c14b9531a26bbc5e9965aa3bee65e382f549863c8f4b3fd4ebc4d32c7304036af576e20f5201d1186cf11b0a8ac9aea69903ff25c49d11ca0bbfdabd85caaff2392e49c6f325c75824bbb5e4b5fda75d7a77976cf41720c79048dab20653eb1d51eb7737f903118f6f2eef16f76e5325cb76d5decf82ed5907eec823e6cf751c9da679da23a8a0246c85728aa54b973ce09d5262663ffbac1b35a8e7f96aba4d4a6a1280a0bb563b40f44927e75fd99e352bcffa24619a9bee4fff2c4476879252e1ce3d509787d33acea71c8f91b3f5d3a9516ac7efb40b113ac6bde7f1daf2ef6ac4281cd31d1a2d4095d11bbdf6b94980eaaef1bd020f6185bffbbd02ef4fba699ec35356227ff58c397187d5ab8f1d612827f40505c3540abc1ecd0e7c8fff603816f246ef235266166bae3ca3eaca6cbe5)
(br 93
(pk 6 30 0x1db615781d1e5b926b942911dc34ba4aab5d4c93dbb46bd34511a363d591089be55c84d22cf)
(br 105
(pk 6 22 0xdcb2bc1639528d4baeddda90ad29add5eaaefa277fda943545056b9ff92ea51082ca510f94f6ecd)
(pk 9 27 0xfdd5db0ab6aa575aef4d1c3753a6a54d31e0b9bd65a45de26f5aed3ad752aca966816b94af04423d06a4bb44654becea8fc755622ef078f44226c8a04d744ea2628f944748b6a213ca2317a6f5db8f46c1b16bbd1bdf5c9fe8a63a3d9a7f6106836efbb6018494deaed4124b96ca45a5168f442b939156c2cf77cb885d9aa109e59fd7255a5c46549351e4b670ca7dd8f251b47952d74d258f442b952bad48a8ecb4b9d7bc5b5e25fbd13524f3a66567bca83d63b593c5d8931365d559e0f08ee534fc324ffa36d312634f1d552781bd23ff9165b87de3ffbd969766a3cc1749f8ac33c56bbc699cbb505d552e0331cdea4e85c76e7f1cbfe1ad1bd3f82b2f4d4fb7783c76ecb1ca17535339de462624c2634d2e82e0f2a5d6c24b715e38d37f0df09347cb81b768460d898fb7bcce24d23fe6bb5689d49bd53506f81ad7db87e7285d573438afa9ef00d9685cea6882ccb086b71c9bd4f7b34fe1a8fd2f04f2a6a13078720b04a0b8f3f72223904063a983decbccaf3994ae4d34426989a9376ae47a26a4f135951ef2a9805d2a3e5b88e9710bcacf46a4505010cff292676bb6d729c9134559615aef0a47a917f884cecab977))))
(br 123
(pk 7 24 0x2abb79ae427b2dd6a3cb707836cf4f8a1736b2339ca41b127d6f7b096ecf7165882fce7c7269c938f972475674cee3ad49c51e9cdd6b389f4ba363d5cbcbbeeb5544d596b95c59e80f79dc72d589a080a89ae7bc49a84d72f7ae48d5e0897293cfdcf12676e58f4671184d9e76a02fbf58e4d79f4684989c53a601b5677ff)
(br 115
(br 173
(pk 8 23 0x92a5dd6ef83663bac7ad7fd2a43fd3ec20d6b8ab8a6f952e6c74d8f1354c61bbec632211db141e50f17331fe9522ae5cea47a5e38468a0f7e8f5df734bc1061f3976b4980e4baf39bab3dfe9f3b8475eeb1cbd37165c683926379c9abe3c1ac2812bb1ce73e34f8609e11a3ced405b15992bb1908c346f7ccf1cf3ddaef88dab46b5dc347ffc61e4f31c3c76bbe47f5d3508c1a11c79adaeeaa9c1e9a6ac829a0d9263974cff47986a6bbb0429311bb93e63a6a348d49b5677e277d541e7be5)
(pk 9 27 0x2691a6582fd27ddc335a6d75ad0781bfcc653b744e1db848e73e55bbec60b20bdca44e417c74a25f9f0dab39c89ccf43b91ae569dd596658a479bb9ff28552ceaa655bbed7713931a83cf2e68a7966ef279d31ea2bb7fe0d45b92792caf739f713a7fe44f05c89e2916448aee01e0b86a64f28163d48b9b2996b9718652dfcaae0175fab07ffb634991bb4971195fe58d01d02571bcab716bb0834a976ff45ad11a5c968f44ec7616bb86ed837c1e49c12bc49a99568f7f91f0684fc31c66be5e68095cc74795dc5420d1bd85db25a684b8ac5bbb849f3210c34d74c4d6ac164b8e5c3713bb572282e8a824175126534d7941a11e69da90da2811b4d23dea0464cfe62112ebe3c7971d14ed4fd96b29fe7a3bbca7d9f79b1eed91a9320b995da659087699fd7e5ff25d4ca2bea32972fff6a4ff3b9ee312e9a4b7ea3497e68aeda0b18e5d7b5f227c13cc4d8f7ea342d54bb6633cbcddb2306a1a79769b8615a01a0289c2454ae168473e5740505f27869a2770d86ee74c7681266a04f3417407ca9732730498e5280855aeed9d370d139dc16739111e9a54c51fb16095e530f23cf4f28358fba97a6daa274887a09fdd5d5))
(br 103
(br 179
(pk 8 30 0xb207ae5150a58e4d069642a359afd04b2c7b74fd1e623913adcebc6d5cb84ff7a3ecb3b5ae4de72232e4629d33f476b0ddce6591515a2348de6477265935de9738acef9126f33ba2b38c79602ec9085a11e37a6c451e1a99d4d48f8ab964f77c11af2e773a60f11d722148a980191f38120a0d016cb77a9a9d347c2a07eb62208637be0b79a13e68eb8e1e47b0c0a8fa38c363f908e30f3d1a4635b0b2dde115d356b83415e9a8e6bcf9fc23af1bd02949d36694c5b73e5)
(pk 9 21 0x23cc9f3e259a646ed926b90efaf14fcf6e210782905cfc0e7f47e6a027b725b862307885649f1fbca8f23f352efb49b9dda334fcceb953172b2799bce698c99da6c56e739ca0170d1388e8a69cfb2cfc2365b344215a4d24d94e2b6705e619f1c230f57b3c7f8f49d9a0b421fd8fdf2942b0835c9824a39f71a4d339727a94e6c7a9cb5a6741232848f93e78672f6a526652041bec6c793a3d841a6704bb4ef08e86bce69498f9cac3fa1688dfacb779ccd69333a8515ae530863cff9a24df6a1478fddee66763bf7b7e431cb776b1f916e468a63d081c657788dce070594c5e9ce3c05cbed9524b594ff59e52bc8c15db622679bc1b017ded702abddf4253085d4bbeef64f8f08f1c8fa6a48947cfe63b504f69ddab8a6b8559e0a795a6771a6b70860a29cc0eed31c3d8ce67317a98e76b1ede05ee45363c4526594167217006d3638e2bcc57cc4ba6a61cb21733f78460d24d0103fdcfd1))
(pk 9 36 0x168bb4d69355eef41b6781be8f238dbaa020f669538cfd89a98ded5170d2289e0a8ac818ca2a75f5a0a49a6fb5c3f5542e1ab35c31dbb2c72e289c4110d15ca89d47ff41708c5414129f515baf30fc25e38de818f053a869fd85df3b65a1fb56811769f10a4ee1816efb082b8a47110b5ad5e7533d8c7a8175a93007cc018685b072ce62ed5e2171622e18edc0b411a8964fe59c81a6bc7e691b24db544d545641cf20f52063ac177c93ffc362e58d44e0aa3d625829443c8c0183c465b8af45a1a9ac0b1db8e5c415c56753ad141cb32b56278c716bbe89c9b96e1a0ba13a3dabaaed0a3ce4e3b770ccd4ffcb176e2a502c159e7b76aec824baecd679522d7949f51ca0496a177dd64123037dc92ddf49a4a61881e7b5c5a11e34ff31dec6ff423aa75eb4ff41746ddb2a5c5ab41b27540bf4a924cf44ced8118f771db13196eb5bb0184ddef567))))))
(br 143
(br 185
(br 107
(pk 6 28 0x69d8e510f91b347a77515a3481926fd16ba8279854cd6732a05676d6e6f4ae11f5abc1449e5811c6f9d188f75e398e5bae35d49b4ec680acc7a8d99d96d713)
(pk 9 36 0x146100a9bba34b735a363bc15cbada74ba8de509a47fdae9347690b82af1da7a0f9edd697794439e3fca6fdab95abd794352dc269182e3fcae6547d9b4ad3855e9f6ae53a66b09aa86a5bbca9126a8deddd68bd93c1ee20aea3fc4ca266a204460d76c246bcdff32b2791ca322055e88424bb06f92213058290a9711ec74995d66a3e9135e3086aa8cce046cd5d57aedb3940fb3a3df6f28bc7a157aed4895a2140acfb593d0d6849f949391a451e63aad93c23670538d2eeabda24088ccecb4bbca815abd859a1be755ed50583ccd38120a137f9dd72cf7952776d36ebc72067ff5779ce8c5f75d52996e57d709a08fee26671bd1e24ddc23815b0997ae827e51272e05aaeb76f994dd6a8cb72b8a90482772dd22b951b47bbdff329d62675dc8542314b8e3c1ee221cf794759371f55525e8cf60ad7809cd93d05dab0d5deed49a641c6650843cc8ce4b4dbf51a7fa4dae4d64f7111c1f667952e32604993a6dbc1421ad21adc7a211da62ef9a056737da3d7f837d5498ae0a02b34895dded5f0c77f5b56a36b84cee4791b35bd))
(br 86
(pk 9 34 0x31acc2ad764fef09aab11174b70d4c348b9c46f4d728f2cfbd3779dc9a5f1faa952b958d22e3d4a5b93ff860f338a92bfcbcc422bd8ec45c694b72b8fd55c306d8414a654fe8ef26b35ae57695225710a270a9cf115cbca635313fcf278a9e1a84350794bd5365baaa4f9618ecff8873ce7d6816f363ba89bbc94e32b80be76798d4cb7498219fa31442a930846a6705bf2dc5635d26d37e893a32dcae2387ee3b4dc6c98fde80acdd4037dd62a61765faa3ccc29ae740475ddbadc8dd988493c704217339d9cebc68fa44e626cf28b1993c0616d7926769a6d70ab3cf6093db96e0f1ebfec973d5de73f28cec649d1eac67919fbd69b24c10927af8e2ac072ca3badedc20141793859d582e3e24e4416f010a4dcd253de31c8494c0427f3865ebe398f72cd30fee70c82e237e93537cd647968e4d77b2dfb012cbdba9a996b70064728dfbcf3e7e86a0f6389a5d3b5cd9c109460adf199105df1183dc4a95534e23094a415a1e6c240d5efd405de0bddf8c94d1acdbd)
(br 77
(br 230
(pk 8 26 0xafe742d4706cab3dbad05d45c324ce2b1db3e7b44eaf42d93dc44684696c95e40224ddce765126af1de2909e5d59d704cb268982ad2624ddaeb36fb282ea5c706fa7c9fcd1ac9323147bfce6bc11ac0935f941b118985a15a107be2232a5a7a31fccaf3ca2e9bbd7e696f76c42b375dc86b22d176f9b35f60df4f96e57659964419315410788d8e8f33548a7dbd3f51e9b32a295cf6c74693470e96ca02ce65926a152bf4ce2376df654901af08c9366c793565cf199677328ede71db2223794936353)
(br 212
(pk 8 33 0xc76b126ed2a46f068a254d149a1749dd79a9aba94040096b41be657a61ab34b74fc7bbc1335d91448dface59af04693949d7ac7549baf2ceb24c49919520d2896e2d40baa16af8f59c6590ba76abb0a837dd449a06f4cc3479dc1eaf2698f3fcc6f77994bfe515e46ef3ca93a308fc623e7956b93da02a357bbecd7569caf9486c479269680acb5c8feb519d3a13a8e7eb1f66339267d91bcad753)
(pk 9 28 0x2c8062d66bb4f6e1badcd728cf8a3d750d785d264d773a605f8f9c2322f51319e5db9d4a01b1d90ed5f59ef059f68ae49bac1a2bfad942d09d72237ec9c2d52acf135ce7973602ce6b337e51cd9dd565e52dc95a1deebf94ee2b48ac652877a5678bb7a5136dfcd668d94a2a269262ea36d754e08badde8f5de81b8663b932b2782cd31489b06e170ad39969cfca4719d669f26b9d72fd3a6f2b5dc3595ca6b47c75e333acdce6b46c2ae1acbabb4af232dd4c32f9c5910ef17ab5bd42aec1669ae4962d06d8c4625685bce62a530d7cd5ecff28bb14ecc15fd04d9d010d6d323908152d3bd9c49a85d69f5ca8d855ae8ae1b571e74c76c88effa73236f453a331867c6f1abb528f4c33a66f41b3b8baf2b5616f3354585e57385bc5db561307b89bd35c8f3fc749d97cc162d598daae596ef0455d9d33b416fd17546ce73acfa91e232a45a85b5c930680bef9acb775bec1ecf2b9bd795faef153be023b5a623c1)))
(pk 9 38 0x398c3d4eaee058314edc7c5d3a80c30f9997ca754d1dacd7ea3e154f8249aef329ec03335dc263b79b3866aeea61db2705699ccce786a0c8be7cf2bb8805de39e7e59c38d237279e5b90454a1982e5bb88a5e64257c0465f30d9c3d58edeb4ca51cd58b78f1db3e08e7a36293e828a5a0462ebad35995344765acdde809ddc3515d1e44916f48b1f032e5f3019af1f7132c8e2348bacd332f3c42b941737a058a65a2822f28edd66b3050177898ee451345f9e1901bf5de11dcaca3f8d1b08e153cb968a4da31c3e632a609341e7e563454dbb624d4dd6549e8a5ce0816b836b90f9af444f9b1a36eda3ce999dd68a149a4573ce532c98fce154faa99cc8271f28eb3fa63ef2c9ea34e1b18c8f4a62347b9ddcb2768ba61a3dc4cbe5054910544c7a7705464ba22e3f54982764c747f94e729526b2cb0bc263d7696451e2a4d031ce6684e7d6867bcd5b7a1eae45d6147d15de6f417c6e3319db660af4ac6b30d79c5d88d13aab5d726747dd449f0ddeb2a60b1dbe7356cf3347bb))))
(br 107
(br 185
(pk 8 24 0x4969d5e86b5ce8f75acd02dc7edc15d497cf1eb911dc3489edcfedce78c2675492cd1f8cf6630df4091bf42dcb017ab16a42544fc8206cfb78f3f49806c124d237cf6af0982b35d5979ca24cd72378cc70bf6ecf5789ab963c05d1339aeb739ce449e69bd1ae91bffa3f5513d271dd53b2d0b80a49c7ebb18d74de720f6c47d7676f991a64cbb1dd661b376aefa99cc9cecd49d22ff0986a5b90447db47bedfac92eb4933dabdd42623fab3288eff0495dbba447a4137b4a7ec9eeb5f)
(br 203
(pk 8 25 0x169f3fa8d9e0bcc2a79a8dc32d2063d269db671cff41b5dabcedeb8b941609fd9e9f736ec01bbf50222b835ffd53e54836dda6f9030e5dd5ee78e4f95da083df7bae66adda2770c4713ea4d05414369146d261dd477eaa93523aea307209902799d471ddb28a4f1d1b2ba07ee155db9947e023d55e92e73eb27576c07d6fff3ad8641eb4ff4b6d6bbe7f8c93f9e676bac968130359fb62d49d5eef9fce4eae6b94934d0c8342daf1f9fc93cd0ca2a0acfbfd8d271499a01a29151ebaa4c36ed)
(br 179
(pk 5 10 0x190c80d562d5975aa56546eb8f7526775a381ced)
(br 212
(pk 9 28 0x122d73f3ad282a4d1eaec23cf1ca3e5b9dd6480acc4d92d704cb707b8a4d52713c0fb58ae5a2ec6191e9ac7cf7689f49eb95c392d3574566bf39bd0b44d72913b8962d37a7b5bb4a51f48ae45d9af192df728b92340c8f0a86c0d35fe9f8b72b8727e6f449e3590d481a4572af847834a901b35fa9aeb5c83640c76a4c1cd7176e267e2d119861fdca0d89311b598d9ebeaf593bbafa89123357068ffc52acf1a8a177124d2c4b7752b867e575fa40d29126d6eb7f6ac87f46a2b39dc9bb679df5c42e03fb8a935a7c9359052d2c86c39c7a7ceefd037c3c1b1c834a93f49c54cf4fa8dcee654bad5e6b656836fd6384dc348a3eb9eb4521260a824b5a9491a7da7669f828151488e881c76b5abd456b90541f3da7c14eecd57b1cb424c521b12683fa0a68c13fa9ce44c823ffcae76e7b56eab9488b502cdc6b37e9860f712a4f60aeb5ca1575a327fd967)
(pk 9 29 0x12463a4cc79f33f19ad9a2d06c46ed42cceaf288ed930476e7398cce5d89e269c8b7eb27f985d9ce7b0577a76fedd459ca93a6d9b0baa775a859ce4442f9c68e4ce75082967b5722f4da3c8c5a6b49a8de76f37103a7d9a5cb1a6309a45255c84f416781cb5a931ae934f99c2639ea7e0d8e7e676ae4d782cf4699cd7ea8081c2fa50cd82559279035ca412d489fbad1aeb245c81f9e8ffc599fbad369f25d789319a7e6f536295db4493d49ce721267e920d8d423af073068cefb188c5a8106d8e6b136bc1ca352f5ffadc769bd75b5c7282e6500c834427b563b6451a05566d7513bd00f76071ea4c9a3977003ffa31944d7c164903f3be335725451bfe915ca133b416c9e4119e76abc7b1e673b84d220b16a3481a374a0775aea2379a45451b23c3b9fb3d22a20b269044f0c73f0aba82ddb2bb8a8c2e2cc4d154882fedd1bff64f16e75a7f7285da4839fecf2944d1b4948bbec9e52c12b8b75c148d11d1b0ab5c529351d76001bb7a8f42967a0a8dd684d6f642306c9340b0b89527b516b90be7fa35ddd5399)))))
(br 123
(pk 9 45 0x1bbe60462d0588c1b7942cd7b95f60fba95f05f2909ecf4db882797693a27ef1081ffdb8168f57613fbf6f535049aed31dff7ab3ee7d47ccb7039e5da9327924ff50128d9e5ce1ba653506afb30cf693b3d4d41269b1a8f981cb7719103c24e5d7df701827bbc36f77dca24dc346d28805c53692fde6916acfc97fb8befb10b5620176c9613fc81510f3a30f2fbf3fb3351c9766bcf81c911a74b8cc6032dce9ff925f673051fbc5573ccb5aaabd3a6dbd4d50100d88a26b4a73910e60b462b7db8a0109e856092bb1d27ef46a44402967324f560aeaf51f393e181ca50896eef41e9263215f39befc8033cd2a3522d5a4b86c2396be7927f465dc735f6ba8c037dd25fa7a1c3698cb572e0192ece4b9e865dd8c0e5bd512fcca9494888d24a0dcb99cef77e65b81c0316677b3b1119cee03497685a720f7d82fe6201c6beaaa319cb007c0ba50ad49d7dfa1660aaff78bf734a59dca9b710ad19f6a5cb5d8548aebbb52698d35c99dda948b5c24fc5f21e61262797673d5aa82b9e3d2dc0e80806267d87ea3816157aeb65856bb6c712b7fcb5aa6a2edaeaec7a13cb734d011951b1c1)
(br 115
(br 155
(pk 8 21 0x31fdff85df0c2ef56211e81647dabb94ab447fa6b860e7de588046affc3dc697a51879d1806fadc49cbd286a0f417b25189aa3ff03e5dd303b7ffbfce4434ffccd546e1b9b278bb6ad66089721078fdc3771f7fe7dc110b2dcd1a911eb28eb64619db96a6a1528a176784f5563e675233fc168d4147c82ff07ac9656e911098e965ca2aa7f5795cb7a31e5977728d948205bd878cee8d59529473d551f4d12e9a2dc0fa22de97fcee31e5f98b7a6a7f82c15ae61241736506acb91fb8974d3af954a8f8f42aaac9e49b5d467710839cf8603)
(br 117
(pk 0 0 0x0)
(br 96
(pk 5 15 0x1cc4bcbb1d2649e4ba69cf86034680382e89ad17126cbb411a7e5ab)
(pk 9 29 0xfc9311dae49ef292c1e573da451aa6a2688eb73982d4a21095a7949331bb41ea33f108979674f934bd7f2646ed0a9729931a627a8d139648417eb9cc160bd8fbd31c69bb3b73c063b45ca7fce44917b2c934d6efbac27bbd4680bd77eabc967b1fa9ab8d2ff91eeb119ad55db2a497fd259fe1e8fa9a926e2a36b838e75564e9bb6f24d77a017ccb2b75357148aa81dda7a1e51269ba731f2605bf464cf6d7ff25c7db9e6e53fffe6210fdad77301a13502ec98e94b3c5560b8e72e2e81d1f6b9daa6a89c42912012aa7ced0a534c073ea347c7af2ae54175bbc81f2785cbfe97c70119eb291108f6e0f2e582fce5c08522b79725f9bb4d333443ee883c643501816573f851eafd9ec0b0166435719f14f2c00c972effc0182f97e611927fa73cb0d41e3d3f1cc460355658463da68165ad0d41ecb3f1ea8c0f32dd9f63293f28650b8ffc9ae7fb0dbb0bc47a5012fdaaf3f95c0b7107d925e478609a74dc0b95d0ab27bad285bdae8d11c2f5a0140509aa45544020f51acb9ae51fab7078d7cc5bacf1ddb5183e74ce7541b16eeb3a67ac9e8d47caefa81f647edfb33e9407460964fbe198fcc0e8280a4554217932c7ab))))
(br 199
(pk 6 20 0x31ca952b3d1a64f33c61f9485372e51fe843f75991a2b496d5eabb65926ef32ccdaa1e10a4e9350789e5551cfc9a65)
(br 103
(br 101
(pk 8 19 0x2347b0c475c88fca1d3a2969f35efdd4a4bc68b958fe576c96fba856623f34892ea38d3154688f464fb1a69227e0f9368e7699abee8293b1bec296220f499542327ff4a966926c68291a38cdaa0901642c69f2a87d8447972aa7fedf71a89a7339eed9a5b836af39cf96b5049a7e0f7f006a3b28297dbfb37998f3623a3504110f2d51788eb712642126438c24c87f41e7db282ed56326a5c1e6690d19d48e99180b1aa05fa768438c230f3352665938fb49a34e2b3f11b6a51e22045da9b26c88fe3fa4c4276a0b1d9f9)
(pk 8 30 0x27d9ec6c7232a5faf4d55d60d57b5b082b93c2116f2cfdc21d719aad6a0223cb99cd325893795da10bef2c232af323c849676b5eb2c9376f112ab1c9334c9611927e56bd76c3c08e5e8ecb0792c0b33a6d93d13b57a15a69b574d49725de5e66983c0f0fccf4988df680b27f940f088e9c17297c819317f34fa02c9e08b56b997598a5364b8ea6ab2f1176a4d373016352033e427ebc952cf1f92fc56eb34d4d4ed0ad9120bb999f44d31262b4ed3ec03d5bb64b9ede7ce993f225573ed4acd37bbe18971dfab05f996ec9e4b126424bd1bb673768b276f310bcaeaeb51d1cd333b775d81740b7ba6edf5a6b406638f81fd719d340f69d16af59a1a817cc13f49373779a6822a49b96ee65))
(pk 9 32 0x1e5c66528f2eff977f87de509a80dfffa51009dbc9e7fbcb3593e1ad355e8ef01a1351008abd34cb5a7ec44b77944200d9497b259ebab294edca566a88df04b51de54a585e4fddb16aae36b88485c1a1af306576bad8442915ad76c5a156bb9e59ffd465ce51969a98c37d467205bffe3cb733ff56357fe5d994568018b739174472ba66a2d24c88bb6b3176ffea916b7ac42b2efc6eb5aec9eae0ad77c04a3bfd93c7582011080d9a8d30fc6529c843ab6b803eb593d6e75d1bcd101533f3d59a6ea66a3d65884c9f46e570c00c5e65006a3ae4ce14752bf84f2b8bd96eda8bbcd63bf97fcbb7971e535f75768d99c7aedbca49b2d5d29711c617652ffa4554aef2997561c94765515cb114b84ca92011d6657dc1f6ad2e0317654aaadceb659099e01d1967728fb4ca1aaa96e0d3f95cb5a0df2a72799614f5a77f51accec44352dce69aaa132bbad153bc14bfd9544aef2baeb89706fb2f996b6c8dbfbf867f96f01fb))))))))
(br 153
(br 155
(br 146
(pk 9 31 0x1feef6fcefa2d3b9a4e821483afb67283fdefb869f749405839562fc072f477c971c7f309cfb61a1b0371c6f494ab7a7ded39fcd6834a59fbf49f2d5e37eb742b494ab0d5850ba52d381a86849f9de5a7dbd83a673ef9f6d243f03e3169db8b09a0ff6ecf8f19c4b8fa39040de5f14a84da57d84b0da3cea16939bdf21354c5bdf3eccec6cf4951d274aabdc5e5847eae0cf450b2bbfc522ddf552e3fc1a74d06d3a52cf77cd62d3f714046fc9a731363ea51f3b52b723c72bedce80d3fa538c2e715b2c1ce2fe859eccb9206caaa87f5e4933b9a0e109e479fcd6c4505d0b9df842781cb757e5b3d9cd955e92aa4d8b0e7165ad85a884f71551d1fc5cd00f1e44a5bec7e8b5785aa64d4a4d67df6c47f7e68e64dcf928aea461371b5613df702d55473356ed2e3f45837e3bedc5223f779d4a8ff5d9dc0e2d1e5352aa2ea07778fd5488b8c7854a7e5)
(br 107
(pk 6 22 0x7f8fc745778e3dd46f3da165775a6dabf21ff6d5ecd0d60809e69be0f84e898eee0d615571)
(pk 9 33 0x489a47f8e65bee0855441b156f63413a1a45d502982692dae616577d6b763863a42c7f83fb09e479fb5d0fe87995ce99a4a6510cff704e629a318e894d45c9578748f51e08d4e6fb9b3ee05a6c7ef2eecd3991679479d0eb352bc8a16731d3d95cd2f304ff14b565b29befbc0ee3a6df67dbff31f95de4e994c67a3dd9ccef8b1f9cfedbb7523ecc37fdbe71acd29ca9de4b5191e93a6d1f51358967488835dfaccff691a724ffaf668b73acb74db999a8062f59a4e6fcfc5bb4b37be0a2482775b6ef18a2d39fc0ec7509d756ecc777c5beea3b344c8c399d0d4b78f516fdcdaea6c129384f2b81d9a3f7dce7678c8fc720eac6b8910a8cb64677299ce48355585972e35a529b710995d5437a4aaf7d92dc51e479d515bf8957f1dd706c00d5d8fddea214a351b1fe6d22694b956ff4d45b4e6b51d571c2aeb168f2cb7f9a42d11a54e84f03a5a4e7d9f8d71247f7a6d9a134d646cdfbaa9055edf9acff2915e2d233583b8eeb1e574d87734ab65f5e3f2842c16a9d7280b3d1a6970cd342efba8eaf22f34f657793f9d30996e071d2300dd6877ff51a24965bc692d71eb2dbd)))
(br 123
(pk 7 34 0x1daa231ea284f3bf6f99063ce61a5775a6c19fc9faa8de7efeb3a3fdb1186aff0ad49cfcaeeb4d8a81b9500c5d3fe28d7e78e1fbb8f51b4bb3c4cb7038aaedc641a326dfc73aafb836828f791dc2553fabd852e8fcd07f3e9b50b3547c4a3927b)
(br 187
(pk 3 2 0x387d49d45)
(br 163
(pk 7 25 0x8da8cee6396c8dd4d7cb12d9fb6ef29bca42e4b5eeae73b84d81bec7bc7e6fe0d33bacd6aa4a834ae8f8bb3b9fd3efd552592b8fdb1a724fb5b08e8c11cab1f762548d4d67169761)
(br 164
(pk 5 15 0x73b3e5a13bedd475ca29a59ea375ac614bca5c8f53)
(br 119
(pk 9 32 0x423d0bc9649ec2af63bac5d9a6773ca53b946a45fe23426aa3a94ed8ed9f09ea20a65e3badce1ea54213b4d6c2a209bf4ed77b2dbfed91b177227495a39db3b54cef549f0ef5c78ff76d992a463b477edae4f676ffdd6669195d974958f3865d91f670799d58e8d489da0e6103aed0503a17db4fb3ca7f6427c749c9f3f8267db9c6d1f1e9dd0b15ea03db610e82c7e4b70c0e1dc854ce7d7967fa0bd9de46035db4720cebaa538f670edb4ce95de683ee74d1da51e71441cbcd3f9a68fb86897793e44a28544eefedbbea35412eb7e9d4f4e7b903bcf541f515768fa278f23f1c214a95d3f8af4fb41f516ba17f94cb453f04275dc23e0b3ff8ce46411d4d20d29e5cf25515ed4766a4aa3cc7aa57682ed75a16eda28748e48e6928946d1ee1837c78b6abbcaa1aed511db8e63918a6c23f4abd9d7ca8bbb01be467fe5a025b517783e3d3ae3c4f9dbcd4ca3ce8d8a44147d1c7a4d55a3)
(pk 7 31 0x3f4e81225c16565c6cd7507d4442e69f638248c7e9ac96f214d1559398d0507c56d5801f3dbce1904e95e44e188c775bd0bfb1e5aa2328f9aedbb89f83488d43b6a8d6f76d175b27a17cb007011ade769405891aa756e00623a2278cad593f2e2ad1c67524626f942c1c93a89460bd92346118353ab647c5)))))))
(br 165
(br 143
(br 146
(pk 9 27 0x3da3d1a48eec8088f2e6992e29016749793847d7476f2dd63f49d94c84c7aff123f62bd45bca13c23bef08fdaea8a3c47cc6391fad0523ad3b35b7b116baa395c0b517d88d270547a6923de194bbfc75cc1a8a7867549d97644d67baa2d2eb295338eb9c4b9c6182baca689dfa8f67bbd271dbddb5d138f489ea45e782ce2b0548e59c5623cb934b2293f465969bbfd7311cf2cb8bd639cf124b8a401d9c217e4455ed3c09121429caf5b7e7eb2fb663a6964dff963cc84775a3c2a1abbfad06a0a80d220d523d491df94dce07254fdc7f291215d698e7ee148986fb4d113bdb85df575bde39858f3a458c3b27767ba9348ea83b8489b24d7f8cb6f3285bd22e71fa97191214ce7e0a89c316d76fd22758d8b5470d5024b7e9978c9132469d2343cea773d8cf8d34c2e6290c918ea9ac7442deb4e669e2c355782a563cdbcaea53d84ecc5047160b45426b3407f47a3ae2b453a6019ddde3bdc2c45cd43516885d623455544b9bf408d9e32375dbd)
(pk 9 29 0xe7142d11f9a5bda342daa949ac8fc6465703ffaa106b0895e7ed9d5ccf4dece6d3617ebad1d49d2e148a34c23e71693b1dd6b1a5ded1563ec9fab335b092ebce7a32af7826e7d70aaedbeea575b1e15465d15654ab1eb261a84d60035ecd51450687b230ad76177f58c7af9b3fc61acc6f4dca9278105f5ed742725c1605eb5083585de1ec2c79de233aa6235cc37e3a8e76e84ede16bbbb7e0dacbfc96938fd1447409edd6af4aa5f2c7307e58140f957b6680ad3c26b8e78e14fdaf028386be61f668f62a16b435023f42e077e9681fc203fcf7e192e9852a21a302e0694d530815bbaa7b50261a98150a51cd70ac0c0e3d7f8a3a5c59cd940b5565ed84aecd8f04b63cae11ce55e78544a6cd7e836bcfd0f9b39dc332917cdf711f162a39a36aa3c8e1926bb81595ea73b29b145ed2a0732b86e70abed9a0f49ffc51dece7f74a2aa998f5e8f3a73b76ffa323f29dea3055ddbd))
(br 163
(pk 8 27 0xaac70f78e5b81c3df32987ec7ff23a273a4f0ce729acbbc1a7f32b0c48c2c712bbcd63d52b87d63ca658eeb52bbd75a7b950ce584c0bcabd7cc1f6ecb3715f952afb09e5707cd661a26199facf6c44ca42f9a891295efe15f8e66cab4e6be6890a86d460914ba24ab4ff657e38f7f703ed3e6aa46731dc8df73cad2eacb0a8467ee1a8c6564ce7953512a7163d8f6254a83e5370d4a1344eb8eb2279c1b12abe29167791b7a1bc13619958523db)
(br 116
(pk 8 42 0x3ec46eda4d4fda05a55544766f31e8341e0aa4ced894ab728da5c15b9e3b59f15bd1767e0522ec47e68db3d2e3d52ede054fe764ee7489940ff95f72dc673cafec7408f51be222dda5d39eb81cfb1bd234b8f5ded73bf344703b88160f551a745277b08e32c5ea3abfd4a690ad11cdec5a28ede2cfeb38a6ac914d74521402b6af375a36078b11cf2f3a4e8a4d5934d225b8299475ae0363)
(br 123
(pk 8 30 0x677ddf6a3a4d50145027aaa0d015a0170f8bb666ad742e0f3d81c458b51f9bb6c71bc127f6118796072b9eddccb8d8468dc6915bbd764f24ca9fbb43fa2c468afd77ea47a0d3cddec9fc309e071ea02cb97015ef0a5b57584f4047ab967c4a2c9c2bc2ac3206d74795cef2e8b7fbad14e9d31f71a24c775a01e611c692faeb91758e8908e29a67e30df7deeb321da8a699faa8bac75ca247a3b59dfe0322a5c742a01f5a7f88f19c3a3)
(br 119
(br 179
(pk 8 28 0x8c331ec7128b5dee2b949b37e8348f2bd4a96676e3991d157902741691ca4956b610c777894b72463c6f3da2e9869bec2650bf59cc770a11b08bce72eb278ea4a13f6c913ac25c7175db61fb0253211f6d4c32b9169863d29a881404fcd291f8b5028dac8f4a661abb3b8951e64f9533cef4720453c3bb08c09dac9bedd8a8338e3a694ca98e256ed1e7375e117f9412b9829d6af4a4a62d59a9ceb84e8a4a7b681cb1c33200b218d44934e18ad3a198f80b9261dbc030c91c64f1749ada9991091edc278d875a405e79db6153224c701705ceb39457a3b72dc4745678859a8059daec30c05f385c428a2f007ea23fb6fd29951dcce00fa94c913a00d9a9bfdd80e5ae2dbc077357bac2e5bb41d498f29d0891236ec146f77a17576cb61a3)
(pk 9 30 0xe8cbb43b5fc1fbb4a6817e8975f25d60d4ab0877b67dc4a42e0d7eeb7b81764fe602f7684bf4768a9a5011d80ace639b6f82f25fecb12b5447690843f646bfccfdd8e9354d4e65d829c9e3d1cddaeea12bc88422b78871213b7caef6142e3267b279c56ed9364cb67a3680add4b4c02c91cb21670cb32892480dda13c1aa28f19c163f070521082c2b47d8c94d1b7538bb511be42ea4320e9177994e6cd4e6e2654040e4d84d40b0430102eedf2c34f2de5fb49abb524282e80a45c564d1909474ca0709e8902d0beba02cfcae1475e68d759ce6f94ceeb24d1356e4602e80ceee184aaf21323b922ea50bf979846a61948cfc80857102c79f651c5eb32de882951059f75134d960fc8d1347593b41a797349a80ac0b1ea3cb792f6056a0bbb4af148a916ec748e08e417016ed532edffc201e60bc2d14fd9f642fcc569d51ec7a2518bc40d698f421288c679c49511f9fddb07c6f2dddec2cb05fba3))
(pk 9 24 0x20ce9bb01f7a2df281bc375aed80324e75da1db441a0d926edc2724f8ea3a5485c06afc25622935a22d34cd69506daefdb9de8de622931482d680d271be8836cd435aa3bb98f9662286b4a612b5d76c47b79e5ea4f2a15abd262342728a5b6f2bb86ed0ed16a4c1ee195d1b56f0ef5a66cb84a1be8e79654230ebb4d30944988e1395d4785c23a3069f8797fd65d6c45967f70de9a068a8e2d6bacd038352a657b1fe2697651b4f86c67feb7a947edb2ea412f351086a5b9958887cfd6688ca249c030486a3f76a7ec235b9c3071a676e489cc0630dd7c3246f8804679d5b8032e85223990a3cc07b7861fd9eb1f94c711c4e02c0947a05f94ede1b9b3c9789b2730c98670f9b1f9564ee89ddb8d3ca1b719f2bb6eb26f0e8ceb07c3aed047f283e7941d5e79416387f7b79aeef8e6dea6ede5d531ced039347fc4913b5aeb216e5c5))))))
(br 174
(br 146
(br 181
(pk 5 12 0xd3c5eea2a0bc9ed2b9ac72b83dd68afdb59)
(br 169
(pk 8 28 0x20cd22380ee9c85e0faa460baedd35645a8a0d57a5506617f6b96eb3b957c4df242e5fa500e74d213d22a5752ffc62fa95e40e57a67c4ed5891339d3bf984f04abd07443a73a251c6718a0f44f04ed96e7971b3d45067e3216bbc822a41c201d7e9483160797f98e75b91c3a93990fc938a0a934b76176dde49f139d175cefb3dd3bd64649326a5de5ecedb18846f4516a5d0b07a0d9ef24447eaf4abee1de27beb42bfc2b77115e84f0d5050b6ac8be2b7526acfc4744e327b9216d447ed75ba2cce3ff7b8acf6b3fb)
(pk 8 27 0x1d5175a49b1837b6b282378fd02af41b3cde9d40706b882d6429734584fef144ed55f3d83bdb3b6b2671bfefc642f9946ab3d7c6f409ed5e7787d07ba71135457d8eaaaffb20465ba6ea4d59738883e23383a48b4fbeb4676f483c676c526371ddafa5d9e25e3a05273dfdc3f11bbd273d926aab8962ffdd1caa4b9520c573f2fa8b1d0293aa85bc55e0d598786f4499bdc62f9d16f240e13dd48c3f0f19639ec83f6571eaa954931f9eddeb31912d95476b83c6f63b0a6b8835cef2f9034d47e7f6579d454a897e524d59d5faaba9f764f6205cfc578dfaecf7528f26ab249f2e061352e2cd5e31f66f258361f9d3d9132b841d15ef3630f5f03dbd197f)))
(br 126
(pk 9 28 0x16e7b6383f14738691515a8d563f4b2377c1a9625179d36ede56464cc352ba8f52e9308c37ebaba2b8aa172417ec7b23849c03dd42c0eb76fc7ec67bcd3358f8183b455e9579051fa164de20bcfb92f74dff157a547a258962c6687bf86fe09d094651269a167f631f95f0893e1514595d65ceeac64d6382b8b76a8833a652a84a5583ec78b187aeff3ae331e5db53fe8c63f3038522111cd307d6c1daa147db8a8de5f777caeb2979392ee3a72a01d73ab0927fb1bc96ab03f016333c2d173a17d603a8e2d7798f6502af4a83677093c177781dab51c67b7de1710e9ffa2d4a61a6869e142d4c7e57663fdc8cf2d399f8cb63f6d5d62e89aa6e296216d5b1fad9e11909ddbb7904b8a545d26d50afe4b4c5d11dc33ee096d81807e382e3f6068fa0907ed72b895df5553da74aef5661444aee8e61b28b7f14dd4f45596f7519e9a5b8ebabfa0523ae632ce3b3c1b1e81c7e336cb8bcbf88e8cff1d1664efe7728e895556f22986ca323488fd01155f)
(br 169
(pk 7 26 0x10432b7826f4ca8a920aafa545a0aaac835db1bbc5bbc9dff6a3d64aa69baeeaf1bd4557a552eea7de3b333cdebd9de8b3f23209f717ce0768c5a8c9af2fb4aa5ddfc4ef45f6c4182f0893d7)
(br 158
(pk 5 14 0x3b7db46d8e2bf5a24e9f3d5679ed8496d74b9bd)
(br 181
(pk 6 22 0x773b8abb754298b47cb38dbad67acb5d469507457958b196ba37d64ac53f8b37794d46aec9551f58753564c30a6abee4645fd8dd23499dbf233cb8930f)
(br 170
(pk 2 1 0x5d8b)
(br 180
(pk 0 0 0x0)
(br 90
(pk 1 0 0xa1)
(br 172
(pk 6 26 0x1f6ca73fb33f93dacd2a3a5fbaa4d4a39694701aca2d5e793f0fc3dce57231955778eede85f49a96dce8ac757919ed80457aff1f995e5de6f70371)
(br 166
(br 155
(pk 8 26 0x2580bef558b4817222e68157a8eee77e060adcaeab230c935926a2a4baae50b7d99f6a31677f5889eba33ad6475ba92f4d1517541d977529ba605be34b3ed24d8669086b56ff61bec76fc0b3ceacff67aac302f1b1dbf3ef56239ab7b3ed6e73a33afa9d764a516f1fb62c57eacffbcdfbae4e03554b7ec33b71f6c385c594181685cf6aaa1649b0ce74774258938c9373fb556eb0c61ac56d5b4c518302d4d5da97354047e89552ddd497d5a8cefdbc211a9ab8a1d69b9463fb6fd0b3dbbd6e08fb6313648efde53515b4e33aba96ea77f58ef1625b3d02af499ff46ca0ab984df2558def78d35b99e2acb761b1c2aa37a66f477ece667509565f8c7cd463a69a17a74b75551fff6a2f26f525c3450bb97b33fcc782a56220749cb733e2d5461c570cce753a97eb91)
(pk 8 22 0x1d648a5ba942cae126bba2a0f5186a51928bfb6223f6fca93ed9e3f4af328994b3efac0f16f822dc8e2b9656e670d505ec75fda4e672d0f65dc528c3fb95bd11722e745b322dd67bef08b916ec2df247497b21ab1a552ed5bbe14bc8546512eadaf5ee917ce48a4a6922eeaec16c5d99224584b1a0dbd09b2a759d39bb94d2fde1d774b2742af289488ca2f5b0ea875ba67518969365))
(pk 3 4 0x50a2d46320f)))))))))))
(br 123
(pk 9 37 0x1f6ef457975af8b408f74be577106b1c0e3aeb196308d2e938f5fe774181d8d14646f2f95dc58e7e7f768ed7b40467e0d3fbb505962bd54e9b6ebef9a2a4a8c659abee0c8eb74ae46cb065f674cb5f45eb36fa31cdda931267eab0ea6cbedd319f80ca93ac75147e251dae266fda6c0e25ddaa33f1e9075624d030a6a7e3b05a72ad8eb3049addb5a01e6d5aaaf58df7595c8cbe74c0eddef25c7f240315611f78bb2fb2d36c9eb947b8d14255b0b712dd039130b176018f514417791991dbd6f619d052eaadd1d30c2aed75a92a32dadc5536f5a013fe09268f972e7b56771e893973344a7e9b20fd9ec15119eceddde6738a0700cb73efac4c0efdbe6cd509690254b3bad1cf365c25491951974325f76f09d6b75f682eb7e96e0746c0af3768f52e094ed0a90b6851be6ef4115cb0aadd6d59d25e347f095378e41771db9e018933292a3d739d7878e7db91)
(br 181
(pk 8 30 0xf2b943042977c1b16a4fba9142d2a1371581f15defb7950202df6af067b6489976bac1268d7e5016af03ae5bb4b86c05c5bbe73ca92b9e79507c563b5971476898edeb546531160acc00b6b59e328d3b9978525549d4c08535ba8526458cf7eee6842250b5026b039181e24c2646e2b48a0bbd9afb79094ed7b016e1bf8a10988cae93b894293dd715a45e4fe3a129f94223c755)
(br 192
(pk 8 27 0x17c7f245fb2776397cb736858fc3d4a327f9d0abbe6b168b7578f70b9f7d49841c5f859ddfa323f5171cd0ff860979fcaef509f64d83a4e4bbd8b4838d59778fc8c23548cd63fdb86a1738ca4c8226768d6574d8d666d573b89dc965733bf47f842266c67ca3aaab3339db8e2d24c3d91d0bad0469b100a85de7b5b11cab3b44c3ccd99c0eaa05835847e1e5350bad06ddf77b36898e49fd846d7548ed5f63dd19d361296cddc7508ed5f55498a136a62542d06af17e93816ef8b52acd35936ae3a5f711f99ca98b)
(br 180
(br 178
(pk 0 0 0x0)
(br 146
(br 169
(pk 9 25 0x83492da5d441b4ab56f22ab4995e4b6a39610a16d5abffb7715a176ba7dc2135c9fb1abaab293c1e33aa8389565c591c45d97b1c62e280bef6324802f2d05c40d2fdeb73bc6b8c9372854822fd9cd21d77a94e9beddb7b899d4c515bb6f41b20ea4e01adcb5a1ab2cd2fda29547ca65f7854d2b9416e353556de912359c1d0b006691d26a0a4c587a41ef29eac4d45c538accc5606b5670baa8edc4726b1a5d45ab07b5de6be16fce0f6bad59348bfb3da5ccfa2f28ac6673273a099c715941059dc472456e8a321b3be54efcf0a607ef57a550bc67ecb861cbd513442b24bff8a67afb8ba8bdf01b5b856a29060232af55206b376ddf26c58fd67016c755df3ba54d6536b969065b884c37d8060f3dba16b25523904d74a63afc1be090bf8c473a015942fde2959dcc5bcc682b3b79cd0716319d3196b3d6c098a4511c42672c4bbad52fb8b5d65ac836531dfd7799cf3c6b4d3af799e7be5dd)
(pk 8 32 0x5306f1cafb3483473cb02d4436c6796a8cff703bbc894945b2c05bbf1aa8e8fd4c4b7dc3c3fd1419ed551afbbbc1e07929df039a4f6e2af7336ecf17a85b5c0b7b3a35df34abc5eb5d9e85abaa8558fd676d241a5a2172555f746bbdc5cc1e0716f91fe557c3bd2285b2f93c6534a8b65ce706c757e7b6ac7a3f46b86b23aa2f29db07d34e20e7130357e37a4a0d63b3f78ff8c0de79dbaa2a82e4e035fc3ccb3882c395e577b3d5c93837ad7c0dbafca5c7943e5420f796d06d5bcbc5558d452ecf49c1295ddea51e73aaca892ca21b45bf5df2a9695654298a22ea99))
(br 170
(pk 3 4 0x128962c745a0f)
(br 126
(br 158
(pk 7 20 0x73c77de2cff89405aef2c67fc9419256c26f9a0c5b195d25fe8379590587fc339f7a759cf365b6bd56b9fa1f6fcfd4b448f4821b2b8b736738b39ffac8fc5374e48f6cfc7a2192af3638fca6e7593a0666facfe3f1696dcc3c7334e6d9ec740447412d8feef0b)
(pk 9 29 0x66865ee8be47952be2c1f77d552a2525f634cb66bcf17f185fc61b2595c03eefaf872a52df8368b5bbec65fc953f37f444de21ce163d4d05a0b5d4aafc1ef2077d9f664cbaea497dfe6e93465ce25f73ff19253f1cf187c1b3d98d6c08e04eba0f426a8347e89e610f5087eeef7eee9a4ff9252af9555f167f97fac57eebd87fc4e6ef4d2f23f47dfe928b03b7673d1ad89ae703a16e62fc4e33a8a5dd47d2de95751eb8b9d13cdbb086c81d2e75a3374cebe391647c0bf93af2583c0eaff1cdd652f96e45a989b8dd6ea0fffc8b736ef1cc7a5013bb880512eb51c917d45160fd931f3c2e1a64dff3da88f4ddb23275c59d547ae0f8eeb60470e2b7b7c1dd1fe3b195f648b897d95e641f75f3cf1cdaf24b345ce1ed35541f739a69be2e9ddc5bb7fa262df651078ba65fe6c6373b995de6541f3dbedd6dd7e8fceeef96816ebed36b8ca2f34ae0c7d78ebe77738c878a61b375050b8f5def27f06d279957ec0707b1adbbd711fa89d))
(pk 4 7 0x16d9cac63a0f8fdfa4df3)))))
(br 143
(pk 8 29 0x51bb6cd28c8cf6cb77a3ecf5b1fbf4ca67594519284127ae9710d0a0bacbcbecb5bf22573364da594345fa3ed508a942f67973ca13a6755152d6099e5b35572ea13d2e4b4d9dcf2470ed159522d08ef6ab0a937d3655ad92e672aaacae8f62a92b1ded1aec98262ae0fdc5b65157148c9b285ed9a1a02f058e9ad64df742eafc9613c7e6523edf31e51d11c5a1559b5d65df54f6cb712fa84576472e6724c6f531f731d2cab7daa9ecbee23a948fdfa6b16927e5af39d926b34290bde9a547eab6bacde5778de55cb712597c7e91acd44965f47dbf0e96bcacb77c108d5ccdeb4e682e75151d2633c519cedd565bcae76b926647eb59d75c342d75a2616e38479e6b7a0d675eed)
(br 101
(pk 5 11 0x1e427f5e39ad2aaf2d94c29992d9cfca572304b0b71)
(br 166
(pk 7 25 0x333c6ba359259264d3a72449a2e1bfd4c25e4bbc7eedaa725d15b801d5eb39bace9950b33d1a4d02ce9ec2a948b4967f35a54dbfc8fc4d533b9ff367fa545a6b6adc351d46b724ff85f9514257edc359453da6cee4d9216f328fca239355b3ce8fcfb09eeb5b26ffdab0b79979bbc66084ced)
(pk 9 34 0x109d414d9d6aea23d71f29fcf2e595c5db56753f61d85f1a89fcdbacfa8fdae41e6a176f1c63acddbc69339b568304b34caa25b4d95d5e25ce8ba3d2a45acd5150bb6e78d2aa3558a97b3ca3acd35a841a7b0ef5b9c9c3f1ff1d345b731d2382a5f6ab6bbccf693acb38f71425f98999d1546ff3ae252aeb61616e0b98f5c33da5c9a3a674577105deaf42d6625e4fbed8252a239fc59037199496155caedf59bf44bf9ddc50b04adcc62d7131abc2e6376fad2242dcb779f8dbf1bad25f9a68c7962deaf343fa4dbf3384f16f6629db3ac57c78e3f3b6930a8d7ea1a9518fbf2cb1cc3f2b5dfc137da0987cc5755821dfa598d5e9524c8df6ce9a5240cb4ebd682f771a58d44ee4d1fa565cc725bb6821523eca5730c5a7f673aed25db79ffdb669de2afb63f1ffdb49f352eaf02c06137b6ee796163b67526954da854d7c0e0689b3a86fef7ec63cfaa00ecb8673a30ef1eb3ac1ce344ff8ecd4a8fe7e7b0354c1bf1c3ff1c073600c1675d53fd567b3afecd67de4e2d3a69494dc41acd1fd78b657e6a4e483a4d92744063f50952ed990dfa6c3ab78eb90a9ad9a74d297170ca67b1f9da2d24fca13fd))))))))))))
(br 158
(pk 0 0 0x0)
(br 143
(br 165
(br 146
(br 109
(pk 8 27 0x1db0b5bf0444ba28ba5a2df1a672222fdde94dd5020b59665f577a3e2e9dc9716f06d6c2f6af5cf1a326af310a4be0dbbc2f3b9d7f68b7de8c54c968a67c21dcefeb85158eaf75a063bb294a5765a4aef47aead5ec791b09b998829f52eaa9a46c16c6b358545e50232bbd408f7bcedc79dc92cb9d3bd4b0e97e673ac9aa65166acd7cdc652685e4637f2edd8673fb65cbf3af7f9e67ac5663a6f9930f4b51b25c4baf8afd03cf670b6366fcf5cd4a53a110c32fcccea615e8180fa8532d25918b7320a7864eeb47b2cdf88eac4d9188975b518d0532e94295519268dd014591)
(br 97
(pk 8 26 0x47e59273bb58a85cdc42dfb9c8ff283cde8d47eae0041d1af52aa0b5bf4a8d7ac4d08d1e576d4d7a74a8fccbea4aff2e691e57f95455412fb46967ad292fc1a836dfa4ea23f40a3de507fa60dde98ffcb845f34f96eb7958446d76e379bd16aba17002233706a0ae9cdeb9de500285dbf7da0d495d39350200446dfc9d2c4d168c8af022bd0b6a722d93ed55642ac78d15d95e52bcbf2ae1fd1964d3ea55d63569c2dcd617961caab23f618b06edbcc6cb9d2267084ce8f8c85e3f8b3fc8e2316ddccb3d06f5f7ea689391c089a5f5975a58be2dc5c399ab2aa4d3b8ef954cc70f31e6e9a16b1ccb32cde3c2bdf4c5395057a9f298f5415a6ba6f6c8d04be987f465e3f592ad740c7d5b32e244644c585)
(pk 9 35 0x1549acd1fa0e941522e183d2932867cd11f2da7448f50ad2ea6a39652e537577a8a6f50693bbff4e1f584dfd2fcb3bf003b244f1b2a1d599088d32fd056febc154b0cc0865c69d4bac8362eb7e4bc70ee780b66abe3c668158ffa63b7e92ac87735ae9a05af41991ae552e57c799b274092ddeeb1a8aedbb00365598e9a680460ae3644eee7299d1365c16c68e92f5cc94bde0e1172d4747b9369db5489dccb23bcb341597606017236bc408561992fb7efd2db3c3d8cbc27b65551b8b7cd6ba4d02811c7518a058f0ef1e537263532130bc53d382ac305d90e7877210ad0aa94c367c4e747be50092699b20bbb22a994d44e7459ebdbcee03e79fb1442190a89752f96c8ccb44852f2311a507a255e75e5573768a8d59739f54769dc33350a49a5767a262c1d4a8549c5f88ed38d7e559b352e532bbec79735fa5f7a60f6baea3d25a25c3328df843a0e81197bcb629b102857acde9de37e70754c8caecc7ddc58173e1cea73f7aab2d9ea5028ca9adfb4e534181d9a23259939cf4de84dcb8a45210cb10cba8f4eda6b9d54de91b14a7fbd69ce1db2eaef52a8d6fc460f1fa44032cc5935b78a6c5db4788ecf45ff)))
(br 166
(br 125
(pk 7 20 0x28cae7dbce681dce07b4ce73612e5594e7451e0b46f614ee738b7fbf5bf07a88f71e3ab2734783d1382e681cd3a38030568eddb9c1b4a81dd6ff669f70fde936c443fdb7e89c75db47bfc0e3d8534cc4a9e6e44fb51b9d67183bcfad)
(br 95
(pk 8 22 0x2c95515e5271bbb78cf68f3f55c775331d1e9a7ef5a91006fd269895f26a2b9b98eaf3035f2fb1523c29020516523cdae9bd10f97e866bc6a89c1eab9a3ad7b66b1935aeb112f8a66f0e0dcc86eda8242653e68f6305650a3f3fb9ac293e8dc2a883c377b7259ce27313ef1e055743b4c03ca6a95e6bd38eea646f500170a651e05fba0c0b13a1c8dd38a98f7234e9a949ddd42addb9fbd1ce454a0710aa75cabbe5)
(pk 9 28 0x1fa6b1b59701386f2e590fb7e07eb23f164a6544ad96b2d57a0d4555fe80a2de99ad5df58171a25e37ee59ed9d6b2aa0f151ad3475d1b9d9e326c667268b78632de6df8240e73874d8cb9cb38e0f4b1f64b2bbc9681c9a3f4b6bb0b5addb510f7f6e777aeb55f2a3f3343cc75586636685bd71e1b896af7586f1f474681611e1c13f231b36cbae5c4b6399323caf47b57a5c0e0dd4e2ca5ca8962de2f17caaeda892d364dc747c9a8be26f96508eee26d1eeb52c5aaf4058c65fa53910ffcf0ab6f52b869b14d5e32b702ce180c07cdd12d3abcc9e35295ecbe9b2bd9e5dcf64579b967c82fa9c152d4ac6859e66eb94a96e331616f26e4d49b6513644268af7aeb604b23ee55542947c9bcce618f37673dc369ca6e7489dd1ab9179374a8f08eaef3467d98081d0fe505)))
(br 174
(pk 9 29 0x24f4a592cffb2794bb78e2bcd5711dc34586a3d39ccd856ce624b3718868caf62fefc3a7dc7ecba38142a1fb2c52c28385c030fd89f4b611d6b469b6b14371ecae37a0cc9a370ba45d4cfef4e98b9c3a47454d2f885cdec87d0b1606a15659ce749c7fbf1e562e7339f442f96573cba70685a140d1a99cef62cdcd73f76cdee6f32c84ca685c96e777f581a70aeaa675156d483c20d668bb44e3db343f98a1a544eee6bc539f3f95d64266839d63faa7dc8b966981d7d6fe4e29814ee59aef60e95de67d51c733a2adfb4c2134f34176d347cfaeb17ca7dd894726a17e05c61326dfa558fdeed815d76173aa32f5c3b274b0e8d3cd23996d386a149ed558f93c64f97796c8c4210ace0dc57ad160faeeaacb16f57927b1da749c036fc2975acd999024f570bf34f34a3f02e6ec9f64ee912579c620eaa0a611dd2c151555d5db6fd22e74d334fcef5bc63fc4cff1539cc82bd62137a735f453125f196fad)
(br 160
(pk 0 0 0x0)
(br 170
(pk 8 25 0x54659b193e8abf522cd1e8854ccdb96fd8eeac61939ceb2e35d689bccb38b51ac82a7a39b37a3f489ee559a150a50b8eb2d656c42e3afb77a8cdd8ffc65a378c91e626b6aef3a67744eb93ad70dc5a3d2374646f358e74daf649b14ceb1b38cd67eb4776fccb10e875ae5b0be43ef573bc84de674470eb1227c9e45dc9163add9ad53967faa6795994f1817ad0f3fb93c64dd694d6c1a673cae13db9ad8541532602c2bec1e63f5a377933d199653d787)
(br 126
(br 112
(pk 6 17 0x2a95d0e5b5782d5bc0fc2fcd14d7698168e80869cdb4efdb262a9c6bf30be1c9baa17e08ac99c70a765af9a4a92d9aaae706dfa3db29a13096d5454875f)
(br 206
(pk 7 22 0x172a37eadea9dd6cade12ba0d0ad02a3a1c353ec2b4e6b4040e6fc95fb9dc7075452eb38f426194857c75917e0729a590b96867f7a6981d9a618f4eb27a02b2da8b4a6ae873c2a15ca6c1f6992d93c7e8177bcbecb62a615f)
(br 105
(pk 6 20 0x617dcd37f834f6a95ae4d95caa49ccefe6f8b7d4d635e9c11c702c07f081ad1e9acf68ca055ffa63d0984b4ab9a556ed4cc3)
(br 155
(pk 0 0 0x0)
(br 118
(pk 6 31 0x21e662e1b9c9a40dd4e9a36b94da02d7ae4eade5b1290a93c21dfb35fe23877f4f69ffbb2adf5e3f40bcb4c0bc7f84f60b54c3)
(pk 9 34 0x4d50e94ad766c52342f7b3acd816521d2ede5bb2595d6d59ed33377e34e1454a51a6759e2edbb51c21156d52ef2fa57f02e6b8230b8ba213b933a6156fd53993650d332e1700f1d0e970aa6d543e34dae6baa9edfb8e2e92e84dab101b0f93c3a698d7c7dd98b2790e5d2a8a805d1f4bdc9476186b0d42ea106d5a78e5ad4bb2f5c2bf5361961f172aef78e9b7e8bd14707de52b8e1d0d35d6b4a3ed6a5dfa151105de3a270ab26619fefb421576d40a35255b530d53c5d77eb4e9bfb92aef55d06b373de38fd36fdaf60618ca92e1fc234e527d0b9571957a54d3c70029b358d36dcd70cd7bda17a634db71fabcd6976d68560694b08bceb9a69f7e06a7b002d3eb9ad2a44fbf66a6d81993035850b9f64275376fcc7a17eb34fa5a4398eae4bb1c9e31dec9507c1a4db1255ec5baedaa59140aa141b5d7d9d5c9f5362a34e8fe38b5421925589ec6e3a98a523d6d42a6cc7af26f084b375dbfabcc9528eaa67dc8dc962dd73a6e05cd339366b6b14aa2a6195d97461b16fd93e0236a43868ae75540d9b6fdfa07c72a98e1f03bf50f840d7e8b46e32c4fbe691c3d30afd7b44e5ad6fc962edb564f11daea6c35de5274ae3cde154ea2cd5b))))))
(pk 0 0 0x0)))))))
(br 159
(br 109
(pk 9 34 0x1888dc792665e682f4d048c5acdc0b636eff59acf2968a655caff15c360703745bf20ae5ea4d33e3d55da75904dd06897daaa85029526a3d4c0af07af2c8f25e35ab44bb544fa44b1c27d4126abf46d148372b1cc355da81259ad06fb79579945a1330ceea11b92654fe9451e3ae0c5be68afe5bb35a8a8c1233ff87a629314b1ea66e2541b3f4b481e120c3757c73fd9e1a530ef51845f37ff2dcd633c982667f25299af6f0432cdc5b0754ff669f727996eac77930c140824b75caabcd4dbd9a75ab8d4088345f9264b16b7eb95d5563c49c56a0c4bb6c8fb54a75c144aaa4e75a9c2c533f7af9c7e6106f86085075cb99c971e7d5cb5609374a828fa9346893e71526750aab7ea3fa771265d0ea5d72fd4aa98ce66c7a541b77dbf175de99aa640cee47a4ddb6629cd8c20efebebb51e16aa4ffeb7925bed4666d91fb1d2224f9cc9fae883cb2a5468948bed7c24e5e8a84de91aee9b5b)
(pk 9 33 0xaa953ca8945c7b5cc47e54b1d7223d4fadfedd9af9c674b47bf5bf03913e520af91fd41b45a2abb6a3f3124c266b5c952c7a27b39c49a9848c39b9eafccdd58cd3acf63a0b9bd45359edab1868d8ee27bb3139942dd66a659f593516499ecd6cf0a44e5324e6c52e3b3c6b62c9e3f479dadfa3ed5a44267737ab644e824b6395d4af2674504c752ec77904f2fac8f0a31fd20a69ecc79beb41da271d58299e3ac747d2a6b6fc5d7533a2534c76ef9c4d9139e8d960e99d06dda8ecb67a5c5af2af2a816f827566c7eb26a2dda41b29b508dff45ca5a2dd45acb7ebb812b90e852cb3b5d4ce1a0bb6f739f8a30d45d338b6ab2ccb8f62410e90b2c1aaf7394dbf1698a5d9e93082768edc7336549a74a314c4e7d71c59ad75e50675729b82e2ea8d138553a1750a8e61dbfca0c7c255b2c1eed18f84dda70d4933aa14db299))
(br 171
(br 120
(pk 9 27 0x3ba3d42ed967ca6cb93cc8a4c43bef523f9c8faa1da776710926e746b935c9049310f51db0ed59d12315726755778ce746df1e9ab2e1bae587390bad5efa41ed8938f1db2371ea519317e6f467ad0f9615c6536094df46f57b7208ba9b4390304bb8efe7416ac81bb48f0fbb0fac15860884ed4dcb8fa133ac3a93ea774bfe82d8d9da5484c819de292e54bb64451f36a5f92d728bafd3ef724bbe9fbab4df77aeae70baeeddb383a4154f59dae4d36eda35b792675f5196ac61be84ece3075f7ff80b0d55584d7079a7f82717a2fceec27b8f35e855c06cefffdb64f0799a2a07848759a769ad84129a15ce9db796720d935f1135960f50b18532e1c26bb6cee1a84c9e50e81479addf04b5c9a322fe34b39ca1fffd327cd996fd3f71824847ff6cba3b9279ff8ee46b0c934e9fadd8434a7dc630ddab29353)
(br 155
(br 151
(pk 6 16 0x1dcd79c66504bad319052c8d05c65dbc76eacc7de6ae8c548b496a33beb98c6b235335669bad850596ef639894e2c76f95db)
(br 169
(pk 8 25 0x65d92d6964afe66f47e41593c25369ddf05bc8af5494dd6ae2d37b9631e5ad68815bf52792ee0c7f4021a8f2a7bcc705cff0178c841db8fff6f31935de122a4120d5ca45017788f1605be51e0df45854b702c47048d57285a94f35e3f109a6572320ae75615c8c54cbd18f28169b566b20d5cd5d29abb22bff98ba9651ecb1f95f1a8c8f5377a8437aab77a8ca676b3c3d26118b502c28f34c421db3e5)
(br 217
(pk 7 23 0x8c5aed8343a548debed3e83f8c37d5c6557aedd1eb3e572b869118c045720f9a099eb77531b5b868a24d0acaeaaef70ce8775bdd72739ede28447062a2bc2e7595dd505d0148b3de56de4215f188542651bde576c13462edd5c2de8083e63ef3bc25d4ceb94e998a4546e1b6feb4e64722eba160f)
(pk 9 31 0xea2874a95507e0c83a31df8d88ca6133b882f2d711ca949dae83e96c71d83176ea623754d14c24a1914b8c2c7835ca341aedb4f9623a2019dc6f40837c1dc7837d945fe6bdd81be5acb079ade1a26bfe84c72e82aa9054a94a4aecb65ccfdbc8d9f72344d41ac76dede8ef96a841a7b65935451b3b75c17a0f8362d659bfa8d60d5303b45dad7ed8cd50593c0341767bfcfa14b5bdb7d9499ae152999ddb25ecd1f31a65330835f6af63ffb6f6225b9ff147a48f526a8c83b316f2916eb7bc0df065cbaba4d427bec76c109aabf68aeb731b22dcbb32de69a94d4243bb15885d5ecb04c9caebb709fabd297113294ac740b1175a0935f78ed8a597fa2c791e77834d7e584deaa96f0123d2ea93c9082316c9cc46f2b98e8fa17591eed1f8af5e59c225ecb2d5224e8cbb715ed5253df0601b4d588a288cb72a5d6ae646faa9ac7ec709e656de5ad6c5680a3d2263db32c93097a56bacb34f9b57aaedbcb5a62ef2dc3e08ca6746249e2568849b1b47dd5ab1de95e5b789359752b89ae424ceb4e549dc6b4091c683a57528be5d22592a58e674793400a05843a9661a5d230449a3e29277a60fa17791bc1a57b5bad03d49ff4667bafbe8e3))))
(br 160
(br 95
(pk 9 33 0xea06f6c3b447d5221aa36148bf19daee1b8cb98bbd3bd6d4ed73f30a0173a5c036d422cf3b77219c211a5c68676992f1beb40b48e3513bbec22a3aabb39564cc415deae5552743b35a7716799c76f5bde6d4c7dea6469de55cb903612585426a2237dc5eaa433bb5ae2fe288476fd6b18010aa5c5f8bd05a1c357302a98a7256bad392f2caee2ff739a7a229fe8cb92abd2761aa1938bb7bc5316d08ab3fdda8a93a8f7c4b2314ca3d0c19deea63c1a892c46a9064279688d425711dc54d506efcd82017de02e8bee2f4de96e37bb67b556598c5dbbec1acb3a01e665633a6e717a962d76d5ce234e93c1857ab5aeda02a570dcd14aee2a2e782140a5b9bd2bf902bbd85df1bc1a2396e57714045ebce6c794a6b36acf57a6f92dfaedb1c4665844d6ef7fa3719ffae5dbadc5dbc13d31a3c479a6331ddbf51524742e5104c9dc33bce79a648304d059a8d31656f36720f105e74ced754ba9876f3155db659ad9e646fa1792e333fbc57a23b86353ac573d9)
(pk 9 27 0xb4c7321397576f2cf045fa1951c8c92953fe047ce0fdc76ffc7a89d96daa6c1522973ec6ca2cd8a3cc39524123ea3ff5d2e237692e2f28e2c25e084c8b1a5a92bf413549fa468b26e8c54e623794b9da8b7553147e2ef7dde4e605a4e6f4c4f7960ce5e68f483d5171e489044cdeaab34150ea575a321ed19471a2a5fe76995db51f79f701740517ce67631f50433c8e5cefbb58ee4d1a206a9836de19ffd1adbd05884c97d59fe495de40e0de4d67a7944eaa4ba0e799c19ffe27411520b3518682d6f516580b9c98078ccf013ff8d88ae5299cc47b8c6a5feaa7f92b4d6d717a3199e5c478f86216f8f06b1c9649ecf13daf331f518dfe6af79c1a8a94965dbf38d23779ff256ac7ad717e4bd1c2aeacf08d1f63a95c377b390796e717b4623ec6a577cba0b98a2cfa093592fcc82cee1b9c04fae57d1b88bd25a9830f6b2e15752988dc99accd4c6ef2a68c09c5ebee41e5b99cdda64c6e2f274c654ae741ed82a44d1a23b6fe67376822ef39d194b9e2fca31a8353aaf79c115ddf27389071a99056e7fb9b125de5dee664f3145229bccdd9))
(br 105
(br 86
(pk 8 27 0x93bff2de99261a9858665c95bb77e314bf765a5205b2783c248f13750a8bb7c669895acf338fa01b2cc427bbe639f91eeb87b7736bbf58611b39905b96a932c1399a0bc460d652574971b5dcea254bed041d2ffa0f96de73a2ea5ba27738cbbca9e23ed9b30d188311b5f999ddee2eacb51e39367d11c036ac12ef197b08ade5e9bf483f281ad6ac76ed75173bbd4654b1d1e7baaa1)
(pk 9 32 0xa5c67e95e883e0f6ba3e6763f6d54d7a11da93db7f36ac0e67526c77eabb8f6fa86aef6780b328349c29b1016edcd3b7363141bf41e548139d31931bfd9c835b9dbaa4b35b1dde9bcb3340ba31cdda32a351f283afbb2dc9b151bbc2ad5a3eeacf41a94ae76bd8fbe1e709a8e2bb3412ef2dd5e3dbe355356c68d3eb6f196ec6df058d86e19199bfe24d4cdab5c5db560d778f50b754d14dd318e0dc5f751451eb86ef671079cd805c7a08ce52c7854e7fe7b4511c1e4642e6c6b0d46ce6e2cd168f41a8f4177a369b7d0575c4c236de26bcacf41511f71b6fe60579b39042aa641ea730d58d8eab20f2cdbd072798cf6e3ab709612641eed06b178b436c779555290ab5c52a8b6f679d37fb348dde158fd190609638bf25bf54647a9e112631c14dbfdf6095557edf9))
(br 212
(pk 0 0 0x0)
(br 112
(pk 1 0 0xab)
(br 195
(pk 6 20 0x3b7ad2848f35b888da749bb4cb48926e34275de648aae3baa9edc7efd11c1ed582798936231ff0287556c24b1bc1a0f88eea8583e1c193be4879b45f6d0697)
(pk 9 30 0x8e6f41239f8943fac27e8792577b9d8424825a3111bbe345bff9df8c5b9c48c1b427479041692b0bee8ba9520d358b735a4d476ed384f19153fa0f1ac35ae8d63516efdfb742777944e7f6ee60aab3ba842aea54b00b560954e0d69c160fe28f37a93023e3445aef4786a4d33b1c6f50a58ed0499cb7556147b1dde62150d4017042f369cefef91eef0d02aa476effcb3a24d8cdeb2dde83e40516bb9da509f4ce1dc9b054d963d6bb1c82a577a4ac22d2a4281b11c69d31ce85ceef913b4738d268968f536b8a685dc5dc42f8e4a3bf02e74c0a4616dca4ce8654547b8b99ce45ae74ceaaa3ec7339bdf2005f39bcf6b032a5c45aab7bf44682cb3a675e554cec2c73bf5570a723361d08de632740b1694d0111cb77d8241a0fa161d4d25d0a2c1f0e478e7677e92d605d25656d092788ec0c6f26874de935da41c714e1ce989a46ea01b37935ccc58d26fd7a6d38341f174cf1a9beb7b69723c05a3f2d54ceea0d8b505d5e54b9c5302e5b5bdaea0baa8ad20647aade0dbc8245e95687359bd15bddf3ed17ea9d05d55ce5ad831a6ff39c395ddffd39dcb560c51f96538225cedcb8d3ac57f872e3cd))))))))
(br 174
(br 169
(pk 9 29 0x1665b127db75730d41d1949a0dfe74f29330c7d5fa9522ea7199c498ed9bb4ed9ddf482470c25b829111ddb2e3384f0ea4c65159e9388ec4752571c11db82ea676adc5dadf9855c671511fbc20e5bbd6e93b6f517fb56e6df9cf195c4701caeef2a54777d029767a4ce6c53419c273edacca7ae3feccb70b15c0ac7de93a16df989db4de719fbb8b32c239351608981ef6e0b8adbb7fa5cfa41939f6acd1457c2af078c38d44b6dab129b8b9ec964c3cdf73bbab56e73145108c9cc29c10f589bfe784e257e103bb43242190a7427e518d1657b37fb984d15ce23b3cc5e56ba0cfcde89371127b22a8a5ba44de919df051de8589a299cd735284eeb9673b28b3a649d22072b829865b91904cf59cc3aa226afdab1e46a810681ddbc6599fae53add720c57fdd26ebcf0478d9c2df305b0565d6aff1e59cd6516162df0a2c3f09b7a338eb8476d9b7eebc685a2cdef79db736ba2c46afdd5729bda50ea9847e55f)
(pk 8 26 0x22ce2eb5307b05e53dbbd9697315b1056ecbc9e52982a951b5973867e21a95de54537a21f28b0c367eb2320838eb05824d11f5a3d8559ded96e1ef5a4b3b9d6eb9cec9e5c705bcc4d2691759863d7fa2c83428a4d33906c94223453b99d164d24d5c0acb45965bbbc3503e78eba2533ca8b29935648fa80503836efbbe8a551fed9cf42629733a2d27679048ca2edd97947e643387abdd5272581de4a15337a136fdd76649c25d9f2edacdd6072690644caefc60bfeb658288d16f2bcd5610962683acb2d547ec2a177bb6b3c68598e5ca31e0e449351df49f306e8b6f2ceac917b356972d235998fa716c1c13d722d961ad0ba9cfb6c211a99d6add5f9d6f7f1147987943e55f))
(br 180
(br 163
(pk 8 36 0xe65f31877ea2d1465659e7304b7e953e8bb6eecbca9465171c7fd934d5c0b217dec9eef4698ca8d1a7d77817557239a8ecc128fa829942377eef7fc16b855eb5bdb50457240cd308e35f1d2e5ade6dfb9aae5bb206a5328f4d345e796e66b1755b1df54b6a642e82a25f44aa98908f25715e81c1f57e7b7105779032dd6e444abbd6dbb048c82bcc3f9403d9e916b8f5ffe5752062bd54eb61f7cb0e5b8ca2554c49a2f91b0e8beda5ddc51a5d047e6b77b5d5b16e1dfeb243a9aaf380af2913bf6f1bac7739cfbc3f5456ed2eb36605659738ece2cb98ca0b9c9a777eca99c15d6b315)
(br 186
(pk 2 1 0x3b687)
(br 160
(pk 7 31 0xa649dfa8d115b9dae5ae6cf4592aae71f27b1f72dfb12759352b5d0579abe08acedd561697ef4dde1973634b08afbeed1dfcb29b6e6f44a80355460c7d7112dd4d5ae9d3e9fa7a8b9a4a97e4afd99a819ecdb863cb49e57fcbe758b0a72aaeef4de8ba67768ff95ef1543dc6320fabdda5f4aa2c6307cb0ab5fbef4d4629a4e972532c672d7937aaa5f77bd351a0bbe4b85b7e87)
(br 173
(pk 7 29 0xef25fca7f834bb7aaaf20674d7694fb2131c50e91cf2eedae0695d5e859ff4a214541beebeed19caefd52bb6e2b408841517c9d43ac6a62173a2aabb813e0bca8141b9bcb5d35abc4733041b17e85bb6092db5cc6be2384f6ba44fe540abcab06797ee326b450562a30b7fd549dbdf8bf179af4c963f)
(br 178
(pk 7 22 0x398d325ceb9c29bd0431a0f2bae55b02d188e735f0296c1ecb02cae15ef21f5d5eb2052d8bf3596eef0397e5ecc9c8275cc819bd76cbe6bc623b5c6515885fff98cb6d70370f0b074cb19cd7d156462ce7d37ae72b9ac5f9692a3edcbdfa2c63873583d5eedbfdcc5ad7194599cba1af0ee623e5a2a2cbe05ef57acf5cd)
(br 194
(pk 8 28 0x1558c42913a9d43b3c002a6beb93a8521f5c5f2d83dae8757b9c69fa73ac91b8d1f6bbb572cad19324f3a62b441ea5f823884120a8d697cb64e56adaeed24f40c00d961ca5f76d5fd51f2ca06b937a970d8c47a90337a8ab2cbb332c8b05dcfd7fb13f497b274c8191a74aa11f2d6505225fea17ec79e733277aeed759bb64b92fce35a1db8c65ccebce075936b8bf57989df008ed8a592995685c14beb260d1158bf67abddf37a62970dc940796e8a3b63401222b97f9dcb47775738b14c114d0bfd5af46029d7316a0d668b4b906c9bd2e57d462a31c9cae6b7ebec4707b1107edc6ed04e5a8cdea1fbc8d0aefc053aa9e58cb112ddf6b903df65b90a0b9cf9ce755ab107cd0eb60508ea681904b7de413ed17eaf24f77d923e59cf6baad189ab28abfe5cd)
(pk 9 33 0x1decb495d41b6ed0b438ae87e60b4b7d475daafc5e9bd051db0719dd25339887aeacf3116c8dc6833a1997cb19f8fbe0f72c3bbb4eb9cc72e3bc1a99030e94d4c98a0dab679bd45189f4ed9d622675537aaf45c70107a975ca29b3bb5145e18676c11da53328ae777ecc22b9aabd4b071a4506d5b99d6cd1f739883211976790349e1899f07048e104eb9ddf3ed7694c5441f31c57969733abf09efbc676e163bd9b563b79c2a3591d17fc62399d30ce7d4c45d768f514536773a68eaed0b376835066185f04ff738ab767db84877ca168739d6d4c5b47e5c67323b4b64737bde1dc2b9c3aed4beb905ce2144e0a0735903404b73fd35ab0eb1084c91b143bae16936a8a633d43bdfe50ed4b99c9b8c2a1d1f71a0c82b63b798ed2d6b9cc554c4df2ae45fa16be041cb975377b5649e8d0cb17a99d1b7a9a69b79e87a8d30ddeff2066b17aedf26d73981167cf20b2c5483d4e682472a986642fca6ef268bd6b92783dd4b72fb762d19f2a2bb5cf64c60f54ccffa5f59bbd677e6edcc82a665853e913b111de51bd41ad93573179a31e6b9c29c3eb95d0566739c3d668c573f)))))))
(br 170
(pk 9 33 0x15596fb9f66f2a5de3388cfa239dcb7fa1aca9e210f3927cccd5aeab2dcf60775a017c5ab1cf9a85c240e66a089279edd4b403329d311bcecb2a4ca64eeef3a65aa82396a296eefe75718bad29846eeef953a95c8cc7c17a3ecbdbc7ee6b56ea7724d725bbad73b2cb66503acdaf0b3995cfc5b99aceef299f5ce234a96c3aae3bdde3e1459232bbad6b96cbe7681f1c31fd35dda24cee46953ff2dde076f4c737a89cae730a32ea2332d188d98677335da0a072ddde62b68084f23ebe6bf5a32b32984764d5d57532d9cb942d8d8ed8facabb14d6ce99145415d5e8e647723a7fe4d19c462dc6ce99358629bad32635d12362e5670a986edef3b98ee65488c14b6c476b1f5cc7ea1abd5c9f429de23e7702e66a4b3db88e89d656e3b75d5132760805968ae96178559ca8096b54d55f9bd2bf239ec4d090a4b732acc4b5f17e8c01674b496152dc8194dae65dd9250b0e08c75a7e28777acdae37f9)
(pk 9 34 0x3a00f4705ab08dc4e8a371c7211e9cddc23eb4a94b1955d7502f23cf057f2918a8af2926d6e67bb4216832a76b6a49a8e0fb76aef99ce7e6790bbd65d43f830389873c7a14193704a91f81cedd72558e0d2a45a5377a8d5e29eb96e830a1d285c52e88823a46eb44abeec700d9e6533cfc8f98eafd23259563781ddeb2261da275549daaf06b5883e524d46b254801f95dfce71d71a76b16a8652973ba6f344955e0a7782b25370c2d4aa52a32a4ef9b964ba8446f2acb10baa31ea5dae097ea349328e859e5bbbc0ede8239187dea50b5b75a795cdc5ab3ba256c9aeaeb5f646732e9a63cb36fa510df2dd06ef82733a2da99475e013e5c7d725434a91f9da07f204cb65a37a055473a185bbc96cf338278e0fa6d5e9551518838fe503fd495533eeaacf339111fbca9295694bb57c05b425347cf2919aca932ddc2ddfa5cdead98f304d7c7e2ec0e76bd9366454a6d8f665084d054537138a987)))))))
(br 151
(br 159
(pk 8 27 0x9384ee6711cd2a381e1a8106c9a193a13c794cf975a338ec893a65c6cb0966f663f1871e2e329173ae745daefed2d31f525e4e16fc33e51e4ca5dbf51d34c7573d9afc4c70ad38140bc4f6796488eb346c36611d51dd6071fb9da705fb028b4838ba364d31c3c96dfc098e2deb40e9f46ad3ba99176076fc9aeb4567c1d9f1fbca367b6fc5a3ee5bca3ec94083555672a12c171b863a6510b9dbf69dc42afb5b03d92d59278ed3e7711cc307885e5c26b6bb9d1b33acc2a61109d60d25171f9932fad26e68820a37751fa5513934ce0d72cc70b4e05c708435551b8b079757182893a25f599623c5876b63f0cb9c492dcd8b906cc2113f96f2759c24f94b0e9f83c7acd4ba6876ae153)
(br 165
(br 126
(pk 9 30 0x18447e692322165e39fa025ba0c0b16c78476617d2f9ece7f661f235f1950425fc273cd11d24c38ca65746c3649713751c0ba73088e092f9ed245fb4e372b88604e20a5d3987c321e14ceba9941b67866a7718380ea99f5d79e139ed5010ad44e7707c0e1d3b6b8224d69cf428fcf1c2a94b08cba9d426929d346c2f69d8e08ca8bf19776736226a54b6a6639e9bb1d35bec2969d47797154ec707c960746c362d86e2132761b8af5470782bbd0babf79174473e988568ec6718a6ef5845f854cb81bf98c89c179b6a02b8b1997099057d31946dd273ea3f2a0d9ace9a9a15a8e79fd0c464faf384ba3b85ff33d25302631d8f4a61135c3eef69cb4258849afe17ed6fb836154ba345afd4095f7e309161f0af36ffac258647454e9a4ac0d53a3efe4d46dc9822ef4a62f5bf46a5c7aea7716bf502c3)
(br 161
(pk 6 16 0x63e329d9b1bbc8c338463c2b6613d678cbc7d4235f0cf5a2fb285bae617781c8e3f70c90ecfa92386cec2626b11dd4c88dde5b37ea6d77f)
(br 119
(pk 8 24 0x7f38af0a058e9107c2b4e8370d9e32f08a9fc840a9be5bb1c1f6fdb51745205eb37a035cb679f4eb896eed92dc34083e8337235a47f2382105bb7357bc421035a2bd57193a97d100988fede9de5f3700bc25736a5b9a4198dfc2626f5bf950bb338d7b5eb03e0a5b0ce2afef6e07285237ac9aedb7f6675690fa37dd8e97e1db3acfa7e6070296773a3e83268743b849afa1de196e70cdc5d30c1de18ed7c6ef9bb63bd43f9d8d8be4723eebd6a60a8c3cfa9ed9a4d6fd02d38b40f244b4095c423f66877db23)
(pk 9 32 0xa16ed799bd064e64b99e4d46f96a273399b9e611fb5d4a808ede3057e8ca37078fcc9d349ce47194c310c4f507b8e17bafad36a7506372fa02eb32f19cc8e696b8bb0cc4e10c49ae1feaeb51106af25f11cd2b260966a5c7ef4d2a6b77bac1fbf1c9e10d5818ba37a5cc45a3ac4bad3b802cf0bcce06fbcdf877ab5b5d666fd2afd079bd3116f5838005fac79be9663b181c116068562ea55ea5bc2f5992dd692bd6dff7a7e9db0ef2c2a02b320c3b2fe5a03848306db706a5d817ad257bcdaa59b5df9db071506a0a6383b7f023cb48ecbe7733967cc7e7ee3238d0cf1ac688932142333e34e50defea4e7b191d0bdaeb34092c6e0a5f82ec42fe41f11daea4e952d236fc6f7105d3874005ddbf335f45a3746d4c1a52d9c46fe921ac9223a0cc4d384ca2a76b71dfa598ffa81598758ff6217df8ca0cb73e87829bf153efd24c3f214c1d7cc3e996e2dc52b341f6ccb373b6c25b8dcc506d74fe3fa582cdfd1c61b7f2e065e19a64a5b1d6689d012dd2223a94f2643e11b0e68be61e2fd67a27038771acd9a0a2f9b9fd47751fcaedad05c76fcc67daf9eda4e3d6f7925349885683e23b1c53c3ced74d))))
(br 171
(br 155
(pk 8 31 0x26c18d3b6fef55e9cb509dbb1d51c1a3781af4c75d4c0b0bb62a77e581aed62cc77da1b7ed41e92a8e23a0597deedb083793134bf3cb4e40b939717e92d77a669dae97ab037bd0dfd406c5bf883de69dbd45b2c5fbabb67f0ff305a1a2375bb6c27b42cc78351cee7f0eb383c47650384d459f60cf3ab1ad2e3bde77b15307597ca3b1a68d14e2dde6509398823bcc1eaa0ddab56f2b1c117519c46fe5b8f442268481f3c29baa959e213bd688341726b3cd302c1fe60193945d311f6485689a3bab7940fbc8a4cb80906471f5de7a77b7a3b33e3)
(pk 9 33 0xf2027ef0d7cd16d39d4b3b5d2d7dc94d4ef4c127b03884caa38ed2532e0c471e994e80439457a2131c24d3d8ed471846a74835ad137ec975707ba977816ba9e680a48c8ecb710d9b08dfe73465813b9c5e94f0bf85a7b7103a2c76960e99c03e653268bb7103884ca7b45c09e477db1079c76626510a2c3e0ede7086b1c2d02c65f6d5c76e2fb259dbb32a91a16c60f32c63b594d297a605b2c6f1ed5ef0ef08147611cbb87067387d4700119cb369d9637bbd70dd79a8e93f78bf7dca63b61190ef6d57c80f3a85a8eefbbc3bdb3eeeff9550d0af1727ac1d796e62fd2eaa5ae769c1aef5d58efbbbe0acc1566bcacdc363bbd1def7f3bef1a92813f9375c41aa53089facef0ae27547419d724c7253acbd6ac033ff3077ad943a1b1f4ba41a583aca8d9eda731404a6831749a93161d3d30d03e5))
(br 160
(pk 8 29 0x1ce5f31ef1fa5a33e3baac9c11962e89cd232990ea592ef20e738c9d691b3cce7603bc8efca3be0c3509e85f52091e8bd0ee781755292348cf29683e06af88fb38f40b6ba658b92c0da3904ecf2de8467f6cba6f823678c1d98f1782e27b51dcc2859fe9192cce3d794d62f5bf1bd4caa07085d57e5ab09e572f96b4fd83820a38aa98b6f34dae9ecb5a156ac16097c6a6332640c5f652dcfdd7ed87a2d9695)
(br 189
(pk 7 25 0x6729b895c3bcd13a5215b1a8b995c3712b82513935278de838462acf6689511c44e1b150ef94a79a6f5c557098ccd4be137adf855df7169da4cb0a07bd8cefe20f94a6b606c0d35eafbca0f99f19eca689710ebf85502aa236ffa99bae01f37ec0da3837a5fc61eaa9395dc52acb3dbbe0ad72de3bad)
(br 180
(pk 9 30 0x3ca9a3b5ca15358de82e667f292836fe74c07672e5a04837b1e52afe7e8d3b70b32c347ffb7a604e2d2b9047d02f3b308d973b8cca7363e720b9e0c65070ea0b480e4718ceb1195cd1a074beb82d3998cbc15b05dbb7235f42ab94ae3b039d35f1e4be07329685e62d5a980da94f67db3106ccf642ea2394cc40e41afb3cd2298a65ab71625d2ad70049cac021ab56ead7a2ede42a59b1997f4e98d3bb19920b588b5bc1b3db56b620eba740edd94ceef215a8097c1d05995af5016ecd21dcfc6313b0e995cd062bd3498992494c5d1eba7e512579ef9ace98bd0a94dd5373429bca5f06d502716bee16bca4d6ba5f05005c306afe14d7cec7ef2c77a61e793c9bc1a576ba2d1a3f02716a58be23986771dc9a973196c90ed9494f51fcc9e71dce29a59275c378343ccd06c61d5b30decd1fd7d9e2e06906fef21be2e1ab5d0382f1)
(pk 8 32 0x55169d2ccb31d328db3dcff586835930385aa641c69704f09ca497f4c64c3a9a797163224b50623b76fb1fa4b7290332a8e463f7b613c618b5ad471bc7eb712c64eec640e544b635f0b497aef286910a3e6196e23a366dc5ebb6e6be3ca6f46d2c7acf6b99c6446fe63c711a644b796b3a52a397c4705751bd72bca7f328f5af1708c0961b3dd5cd8c2340cf63a0ab9553995e58106775c7175934a96ecd0d)))))))
(br 155
(br 115
(br 98
(br 95
(pk 8 27 0x346a4116ad1261a05f6c73681c06a581cda82f2b3cd261ab9b5ea49b8b7e3f855671e046bf5531cefdb18ecf499969be6dea044c7ca578354ccf7f38ae25cdc689ab01f3c1ae249bb67f54e40f5c6b822a5795ab0d4de5c01d6e6eed995555f95c8c1fa046f2bf977ca62308c24d6aa01bb663cd41be131c78348fdf87fdb28f132d5c69afc37d58930454a6d716ac1a699711a2f34370e9c7db5025f5aeca00da55faa8d3c6d59e58aa245a544b894589c9d4ff613db8c988cb76194de53862f24f633e86a58d88c4e4d200f98e98c3e2b00d952e1d3352e6a63120aa24ca973e988d4b1bb91ef28d00eba2ce1a28061030185e5dbba63a7c31bcc59bfec670d946362fa00f98c397379f)
(br 77
(pk 9 28 0x33c8ff2abcc6112ba05f69487a2babfca6e0d1fbc8fb9a6545e4e51bf64cc323e0d30dcd54f09df47d2861c7b3493d702f6117e9494cae74fca8130c936b0c20e0940b8f949306b5d9a8191f2e8dbbf11fc274daf456b30a815c3d42160b65b1d1f0ab031f8345ee136b1ed73c925c23105b88351ed70a9e4d67e0a97a49841d7206fbf2e38bc6d416cb358ba61f51afe53100dd481e7897bf7f24a47e94dae36bf6cfb47abc8ccf37ecd0231e53495f62f06aae30bcaf2e257efb7f290dc8c2a40b0d4ab36bcb8f29261abab0c79b7a244b3f7934fd4a2e0e5157848658f7d30fd87dbb7733a65101abc57afb3179370fc18c9d2ce4dad4ad732a272dfcc269f1dbf1bcdaae6ba0ba52fbacc65c257cd081ed4cad7599868ff6c49a05e9995db25918c7617f32783a2485cbb35cc52661fb1fd4ca50ab5c12daf6c892330337e1152cb8d22de52e69aefb1a9e60b9f)
(pk 8 35 0x24d86d6fb2e77639d33dba2c8301a02e2afc88dfe192f04e6fe4bc26a0d7cd64ae832fb78e72f447dd5872d26ae3e0fbb534b5b280e826a4b94b94bb36f3500600d8b5669405cd4db8c9f095bce4a610a8444ff3d712ed7e68b05a947a65997c5ab3c8491e7ec7005f17fc206fc1409c46bf3a73ed8fdf1947f9f9394b8c795fe89c7b6aa0272c347f3cbed8e40e7cca930039f9713ea67f5738a8b691efb2314a284fa3e6952acc05c930ab3dc341407cbb6d789)))
(br 105
(pk 9 27 0x797ff0abc5bd2b9a9d30ab568213d14426ed8600faaa9b4aa0d65c59ccdb1f3ffc90b02d12d3a096b502528ff169737557d896da679ffd3570897dbfaba5c5bae4bbfc3caff858d88aeda206c72d7520c486e76ed73b7f67a22c8bf2996952dc06feaa629725c422f07ac71917c3790ddb47f7d20d8e083d6d8f81a6ecfbf2d937599a3742d55144261ae52ba2de50274dac76e839e15dfcb77936a5c5afb86fae903d71a99a4657eaf45d0b9ac467f40b1d45db126aefbfa162d40bb6ea97fb06a4c1f694cf97334ffae5322c157e4f8ff8624c2afee5216355b98e5713dd487aaf70d4773552bfabb00fcad7554130d122d31d26eb734083466a8e370dae8942d02aa9f75cb88c66e16b8b53eaac7408363d898c7b70a5178b71b0ffe794d04294a8af3eaaeb47b5db4498dcdae71727)
(br 109
(pk 8 28 0x44988c3e9988528c571718e37c41ff4e5598b7cf007cd4748969922ee298358ecf48eec1ed8ba55cd5db3bf51d49e211df9a28a6cf8f86d0a52aaa7a897fa7c751ecf2d24e092dc8b8d475ccae69840d227a8937a9f479a6e7fe219714d2fab0fa5d76d44feff105cf544726b7354abc9a6d5a980f3eeb14d5d2de1ce7927a59e53e463b8373d3ee7271f2e1eb28bc3a94aba5788fbd1891f22893ba5cba0df29cd035ac6bea1db328a7fb605e6e9766846d6ea893be7a4c752031fffb9a9fc27884a312715b49bb97ea62619122756a525821c2e6a4b80ddcff826ecba77e3e3bd1be61af0c9a24b6da93952240d1f4bb567dcf376ae8cfc2c7177aceb00d2e29bbb9aa0d1f3e995045e758be5)
(br 111
(pk 7 27 0x5325c972377d02a3abd8e8ba160d5136897962d5784abf6228176d0b7d96e6944835277166c7a94377d498d7728fe63f3558229eec97957941f5a5c98dd44c39e2f35baddb515abb1688c619f530c349cb8693d4b1a625de893d71ff27259b4fa1a8fdf66b6bc173513f2ec2536ef992f5f93ee196efb02c120d6176c463724f6d5cdaea27234bb9d)
(br 86
(pk 6 18 0x377d9f4aa0bb5604e384f449bd046af42c253e95fb49c9f37a3527d8f4472aa570dc3437c2eb)
(pk 9 30 0x13e2ec39826566861d77e5095bab23e61e37ccf7b73ca82e8fa459fae6ba474e753d3ca7f1e5fbd76af4a43dc240ddea3e153ae7bac4611040da776c2bd58df25abb619a6b95128b61b5d1e37669f576ee193e98ac967b75182e80b1d2267c110b5675eb4ab5980028be3903089e52fd9e1570c1561bbe576fc1b404468b6ad662f3cb1fff19e72cd6de48c1732a892b3e48a06d39f430fabbdf29fe424179522111df56413bb9ab4e0dbcb1f0bc831701736f3a99f75bb5334b31f9b512af2db1e7d9ed5a0a45d6b6a55a6fa4c0568b35bf35a055ec749804f7aee47c22eb18693637d37cae91f7b44fbba0b9278af9572944f4d7da87aff6b927b0bad6d7a8efab0eac34991803cf3a478b58e76f2dd6373ec8d2766aa800f3cd2fed58cf0da4ae6aef45f8ffd6447b7892578649e48bfdb530d95bb79c48c91d3a3e48a3e6b8212b5bb726d396c5996f27e6d504de89e41710a7c278fc6ecb10bc2d2ff7947d4c3f3d27ca67401b3729a171d7ffb42c1aefabcab49446cd7109e479f91e231d57b8c58b5db5140845c1d936b8b40d9fbca055e359181ad22cfb9a1f8b4467f41766c94fba33e1af3f7e4fb7a51d97123f8763c9f831db8b50b7937a756b41c749f3))))))
(br 109
(br 169
(br 111
(pk 7 22 0x11e9745d656c1e52b49e934fac9e913351d0e80c52856d91d24f7977667d1c6bda3cced4a891c4e5245651bcb1c9dc238d24f35abf796545b8fdbabd939a5f509abca40d066abd0abd6729647ed4aa3dccee0d36e5d2894f7baddb06abe892a34be8794a7e0af4de08bb012fa3eac9a54b96ea504930dcfccb5bbcb0ba44ef57d7e0ea9af799caf4d1008ddb79a5e539ff)
(pk 9 26 0x616cf497670066e65176b35ba4472731b99cfc01b4801adaccfa651df674abb75140523fe3fc06f29944247203e46ad5d8b7996ca3ef97f99aa4ea2375985a72912ce944d23b69d4ec0c5675aef97678223f06ddb2d1761bffc6994ff773f9448c01c784c77b8ac036d5cd4b45dbfd9e10b9826a20105bc8ea235bbc46ca7ff505eef0476e3ca640c267732e5c618f373b646ea53415a573eb5682e75ff3be887a27648220b27e59093fcc5d9a4819644cb23b69b9a86ffe29bb8061f7bd94179dc6989a5c034d1a883d6558b3831e659971b8565b42d5985bdb1963d45df3591e57079b9fd261bcdbabb01e2b46e529da0bb56a20b5afda0fff2dd455c7ff7c35754a9a53e3b24f5fb57e7099fbf5519af78d357402c6e6beff59c9a54a9ebd292d252931ddd59f1e2ba17bad4b2fe53a2687ef29ca44faafdab5107656021fa4c499d895a24d869449a55548e08e911ca363716ad68fc1e0d99d5446ed9ad5c8dd1c37618b82f610d59c5))
(br 211
(pk 9 26 0xdf3c12eb4cfea46f35288449b28ec32ffbac137a758a3ba8a948f6d1b98f94f26b12caefcb8e8d4a8b4dfd798ee745632dacca1a14dac1a9a3f91837c757837bc6baa46c463d8f07aa6f287b1b27d352eeacf11d106b7e0736a0a9a4a57994decf127023f4fa540d9032683dbfc71935539a8ff4a075527dbbcf4af94aa812308ac0dfbbad4092fbf11c79544b37ef1790b9114177c57f2a20f1bc37bbfcd5416e5869ade35225b5df84e9bb1e85e8d3691b4a7d27d2911cb89a262dd2fb782f8f09f01bff986a13cdacf77e1047ffe7bbc935507b76ea97109df2867a95ff0a340d371ffbe2d24c0def20c8c7f2570cfb10f4eff34788dcd5127d3fc1b203ebc1aef4fbcaaa046ec2231d8e4897d30c2ea2b1945e2ec26ffc508fd68250137b1710be13f913bf479f4c5e524c8922efeef807644279628aed35a69e7a170798406dff501fd5df24ca62d6fdac9feb4c2efe6779188f7375aec8973c217a2a8f44795fc46dfb99ae0ad81cc6f78116711ece2377d12c7550786a3aef828a047ce5cce8364977739f261b9dd266df17b3)
(br 205
(pk 8 25 0xa27f5511c9476ecf28d2bbc0b1e87fdb0fdac39e6eb16893c978d47ba8034d3294a26727e51352c97772973c89aa5cf415a3b07f786b0f77f59b9d6de726ea4d12b5bb59308fdeeb43b9ee6194e9fa941af1c4731e89d4fa94c7814a89afe8ff299c576759e6717417a9b9babbb6f4bff8ebf2b98ed6c4d9111e4a6b6ec64c2de837357782b54798fafb5227fada947d6957e1b96ce43723289ffdfd6288e4eb77e53988ebb734976676263a0c2d41b76af0687bbd546ef23b6ae2e46a5c5377b31de9706ddd55d67f1da3e2346c215b3e8dbab1a51aaa376af3c40d1e373d16c471739c51d7173bda59dbd)
(br 111
(pk 0 0 0x0)
(br 199
(pk 8 22 0x2091d127fbca9f6fd452e29affe5a0cb68916e2e15d3a9a36b7ed267a5f2b0a45d4b9345cfe23479128d7740447550d4ceebbb2bb376ea234b9d2ba8245e294aea575347fb5a0d1e11d28448a771d376aea5c2f42e76e4b8e9e8d70ac8d67cf234a2377a623794fd28ed99db6f4c26759330c7bbe8276c678f59b6f073db57bcb6f1ca6bdf9bf8b9941a37ef03b84ab57d1057929ffdebb7299d37ab3339b9e52fcc72d0ed56fcaa46953bfca2fd611d15440d3be888512953af2ca3db072c79d1c96d1708f57ad)
(pk 9 28 0x1baaa522d76c370f4b86b37cb0d53e63a5de517e0891b0d4098f3e6b2ad666ffb6eb55e9301be089bc0561266e9767bca7ff586fdf35abf0de7d2adf83693506f375593e72abade0dc5b1b61236a6ff3b94be50dfac3735b091dd60802c3d0493891ca7c4f04f6f5221d61e8285d2a2ec1f77da724d471dd68354a7f16a0480ac362fc463979043042175a419707837d149abb77542b1267a45cf3af59d2087ccb24ecc49b7a6eb71e545c25babd0ac72b3127db0d5041a25e4a0d8f514534d044e7bb75338b417e799eb77a64946a833fd0bf94dcedd50b44bf29ccdc3c29f6fad03caf9fdf896461bb7e0f79550d4fe2d11b7a7e83d6fb77a6d743520e59b709e25878b52a812886a4492d520b498e7e4d28b3d2bade759e57df1f7e57b59867c6df452633a55062d6fdd6b27d35847cf34a7e1714c2d81eb4371762d35a529534aaa7d66c3bb0ddbd6d))))))
(br 107
(pk 8 29 0x1c734eb951ad9a23b86b3fe0d595d517117825dabf4fb1511bc278fc1f24d5055d55df06a4e4d6128c796d0b0ed9049abcfa1677a39c62c7f9503fac7ed51d1693a081685cdc26cf80d7edc67d5c8c3149c6a059c8720f22c8b49a0ffa8eac4995c0075613cb30475473799f64b0d5174ab88387115c1e93fb1f83ed8f149cf8e43fcd0fffb11ae551315796d1e9385c2793e2342c1e7f7db8edc726b02d47ea4af1d713ffec6a47b3567161fe55ab96d1e9366bcd2af2a2e07091b51e3737a576bad3a2441a2747a40dd4129f3b)
(br 97
(br 169
(pk 9 28 0x1f44dd58e41a08c1ad7de9511c7aed94701b2cb35b26cb99c6523b5c49e2b4d336a1bb2d27226580cedab81349d127d030d31f728fba4c6e1e24cd78f2fc97237c9d98ede5a3d9ca4fc2ea20fff27cffef5309a05f15a1728dca91392443749a8c6805e5967de11c3c0d686a35834de083f42e6f36e92bfd446582fe743ea3cfe7ed58347d0350bc1659ba89ae9cae542e944172bcfb2cefa36465514fe12c80b34d1a168d695b94fe37ffcb01b49d137676e134fe973fd4d55cd5a73a7211b3b44728352b6f824f9fd54263adda54d2a297d76252a5cb6133141713c9f1528efeee49ee2aa8dac84db7884350549f5bea75daae531189d0e80d6ba97f6ae44ead241986aaef6d4838d98856abdc4b7040abf99cc3d55e8dc7824d76a822a82e3a5b59c39e0abb692abcae6b4fe9c30ffd72a37662e52139cbb6a5daba9bb2e905f6856b56574aa3f1a34a0ba69c4fe938b)
(br 160
(pk 7 28 0x1cd475d416239f52201abde50b752aaef905166edf88cb32714c3511a4edfa0c1fde083f66ecb77b8bca8a5d5e952a6ff1c8345b56f2a3a734ede8ae122b89e1694d558eef5bf70d2ab2f23aeaef88da745c494588bf)
(br 187
(pk 9 26 0x4b59a0509df6efb883db672089becc7fc2920d6dbb20f7bbe0e51fc36efa980bfb8b7082b5461413bd4c7ec73ff6ce8fe12a3a54151d394b873e43f86a3a3fc59363c8c32e0836aaea237f5782bdb40d13bc13e24747ed5a8878d616e1419f6bc8de9557a058e39518d3c926b06a29729beeb32adde0d88ddf3b65a812bb1cd6930e526a0772e8a16ff63f6d029777e9c1d34b10c4776a0daa8b4d6954095de5f6af76f4e1cb48c33a37895a15acb49c93dd52e770a7fc2a5709e211a872fb1be34dbdf462eda9502af638af5bf4aaaa3caf16117a738ae3423fbda9364437a3d16ed83dc56774ab5c37e17f1fca67e3fc0b31e4d7ed126b6b8b44751de415e9d24526bd48b72c3b0b84f2047f3ac707a3d4a239df4425c7ebb109ac462f2dfb4e0de59f8fe9163ab81248f520f09e776defa939f)
(pk 9 34 0xbff03dfc3507dbf4baaa55e47f6f40fcb1d048a61af7b4eaf40b1c5299fed8e0d8bff49d9edd8f5d429c5d946935ae238e8a7deeb4151d0903fe4928362d51cfd2e049ff06fb7cb20b56fa33b7a2226b616d695692a055e2d75a0d59209fbedc746a09707570b9b9bb13c12cdc7435fb579a4370df4fde4606f0d2ac5a1481a12b34ba04fb91bedd96237678ef24975c47046d33aeb43f0f37037de45bbc462d7db8fdab41b2c1e7fed875a512af09e933eca6ef3fad8fe1fcdf256d68bd598b4fffba5d024bbbdd5db16e3b7e9517e13c2d3f9184988c1f373fb7e95f269c46f2efaf3ec590dbf84f1fcfdbf4a85b8e24ebcfbef80ac3f8b5253ed6b91b379bbbc37af76c279fb46a4b8ea9a4e57878353eeefe4f0cf8dd91ba5205dc99bb3c5f81655a52aa1bd79df23409b73f99637e124fe98ffae614f89ed3d1))))
(br 123
(pk 0 0 0x0)
(br 205
(pk 6 19 0x691eb86151d8ba5b6deea7fb00b4e11c5cfe0bd26f2b126b48ce0e3bda76f16e6e5b0dcc62c41b39a4faa297556defb079b75634f553245944231cf)
(br 91
(pk 9 36 0x11f9710bb615a7f098f474ce916b8fdfeef3b8c38b0e92636b0c1e299670926d23bf9522d7106a7ded388441d93703d6c0aadcfeca3f15e2f343a6d4bd982bb0ec86e74577715e2cb74a594b99756308569d599d9d6c483083cebb6f39a49e3d30cff3295d24f1e84f3e986030e9f99a46b954c96897da04da8dbca06eae74fda813695d6222e9edc93cc31eb6f7da25074ad5a2c294ba6817a02745ab94ca1f995b7835545d45927986f29a329e884cd3b42b4bbad3dba24656d1d785a5021dfb6b96c1d8e3499545ab4abbc3ab747cefb310a447e135511bca3bdab55794aa252e3d11bad53599a55cb63b46b5d5ec7390932dd343db31e76c0687927bcaf2b3cd06da712e2d0d7ac7b5e66cabbe3af352aff329adb4cd4981d173f81e575792697334351736a681f1a8111b1d1fbf0dc4d2347e7866e16fd26a0b2dc5a18ae530d554d13dec27496dfacc1f1bc9306a940e3f44bec37c62ee8babd2a7f6de30e2c23f94533b48944fe722991a05ae1359a763d8e35b5cceda3ad5e236fd47554abc884daa70659eacb7c4aa671d09f5)
(pk 8 38 0x1546da51a698f401b28dd44e8c78623b5cb63b2b8d3d56527045b78740ff569f34c556474f5680b8ad0696f47ffd6661ba9d57ad24e56744d51724c93de56de5b19c74ec5d19cf4a5b9449b683f34b24770cca0eddc4ad45a36e6a618fdb7b77120e99a6942aea75f4773887a30f6df6a551c5a37abd2bc4c338f59d6d64fc6da777ffced91a26a3ebf895a1fc5f163bddd2645d5337ca2ab0ecb4a4ec43a1267b9b2e2bd84ef38af08e5a4472963e3b9a406f285fb29d30dd493dc345a5d65b798a6a983b5321))))))))
(br 153
(br 115
(pk 9 28 0x209cde57f2dd66c2830d79ac4cb45f6ceb8edd837f37948bcd11b6f31e4ed6f51319f28c5c832e41f21ae083837f6c3aed8fe46cb6b847253ea5a280fd52e8babd8e12dffca76e3c1a27cea2f3537ecf26dc359fcae8325c275af2bdec6b0d0165ac7399bf4d9f30c7874cb754d16906faf2ddf6c9f8b19b3eeda2ee19974516d5c523c0e405079a61d584f793f9ee56a91ee2de801c57d954fe89fca3d73313ea467c0e74f2a58762c05c17196022689ee189b2ed593ef2a0a5344f2f122c1285c7afb09e07405c5ab3126b86a21f25ca2c60c1d619ed8ea52dd93dae97108f4cae20d76d8cfaa3bb27d8c12e6f283eb9427a020df230c9a8b173c919b8269da27d06cd6833cb5465cd6add4a566a888718746a47ad9e5518a0d59a26c78a9462e6331c5f762d8971f2a478eb1d546e838b6d)
(br 119
(pk 8 29 0xcb15f1e8d4198f54960d559f12b4a64d7fa3e953b82afb840a7e386747ecb39f341277ed80b14876e3a4232ce8776ae05cfe530e92b50b8cf54377726fd9ce833b86eaa059f6a170d4128351d973fae94a2ec0b1e773fa1776dbf77a544246053bc530c9f99ec29b7e0d479ed9d1a66a3b418fc468d83fe6ff7383e831df6d270841cef040af6d3ec2ef6f44fb2f9abcfe76f5d2aab824467376cdce99db948e73ef3c26683a273da0f51bd556d5073cab012da2e6d)
(pk 8 30 0x9f6f43f67c8263544628d576f34e8c40637b4a7131090de2749c47c5513349a6274d3f95e4c305de7e468e762ef794466f5a73a3376ad2f22783b3e146f62799541cda59b9d2ecd13e756754a9d66da37a66b6c786f6af79fe6d4d167964b4aabc1a8f3f8cf84debf629663a461b86f1fe5c604b373aedf33488cab840ef26dfb224162e027981abbc7fabcc6e5bb7a1d0a1dcd03a2e6d153d83aa2aa691d93ec5ff85127f2af6de577a2e23530756755e59e0a59b6c04019fea274d4ae1a3d542ae2cf6d79446ef45fa984ef4c700b96a2aa3fe71ec28d1681c766f3e7d44a092dfdb3d9a5e52e0a9dfa7039fd251ba0b7a08baa2e6dd70db7e92ae546c7e5b8b54512eb4d24b639f78f41855e51777a7c3ded91aae23413fbedc4f6535b)))
(br 97
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 159
(br 115
(br 174
(pk 9 29 0x42eae6786a5b1d023ce72e9c07ea50b15c5d75044c42496faf3ca8e0d834ba680e03696dbdf704a555c1175314a2cfb2213563b220b7ce330a3ecf7da8e3adf86ad39efd32cd509a758e622bc1aaa2f12d80771289d5505fe5d4a68f411754b9b78d4b38c5a919f083e52742d3e9a1fc1b6a26d50aba913d90fcc81f8a5b35cb7a21d3cd2e33ab18eb0351cee33bb135f72babb2d685f89af2da8025add71867f03184fd882f2bb8cd3abfa93d9c3df82f4d3bb3cdbf7aab7a15ac9a8ee4db5191e8777e005274aa58f38d456c0df61ea70c540442b5b509faf141c5b297c82f0ee781db516bc8f4071575c2c70df284d2da29e68f9564077d136cf344d6ec4d89e2cfba24579d5b8ab01f4f8e41bcac9a4eaf2acee96797df89156c61d98d7af4096cfa1ab88b5161579668fc9a32bca2dc0c3f939230679fb8c3b39f096b70d05ecf2ad5ef4dd502790dc69327dbd)
(br 169
(pk 7 23 0x6af28ae2b336ea27dc651fb7622635b77a15450d7e53ac02599509be4b6b716d4c5b9f27df61d16f51fd3f514fb78b97a2dcd7166331c157a47a92aaf844d77a3f51794ba28f46b8596e753888d75e16ab89af2a999fd43475b6e92a88c3af3b9347e85b8efc459e5a2f2b23882e2e22cee23854730bede566550b6fc35e1794fd7accae1b1c4b5ae93)
(br 171
(pk 8 35 0x49a2c6b3f71ff109e58a57d51d42c0bd26eba267b1d2c67b6a3df2f92a89b81a16e28310bbd47cf6e1e7b5e967766249ffe651746515c9b6a74cf69933ad2e559bd4a5570098eee6781c7a976182f5795cab3b86c35c5de5540e572d5983dc95c41b77f1e042a5312c9add9adaeea1ea98b47b813b8683df2618cbbb0e90a283d26b1b760d857ca9131800a6aca2e789a5dff0a3e557f7e5c33e8f9442e27b2ad026b418bd1e8baaab297f4cb20db6a4dea4533942544ca93aab1b767971ef55f1711709419555cb4838b22e62dee1)
(pk 9 30 0x73bd1d2283a2d671c2a5b9ed5f8fc12e4a0f854b735a2cfd06fbab80f291e5ff193b852dda2d643603fdabc4b7e837e54730c0926d39a70271c74ceed4e998747f2a94ebbb31d0349aabc883ae775724fdf095a1b0385bf28689357401bff48f7bfa6bb3cee77cf5b5751ff8c1fc727c3623f948229529fe08aca2fbb091be0fe708aeff15f1c1a268a4ba06e040ff2fff40ec7df40bd3c20d57b03576d79712741a5d4769de554aed740f594acc4b412c86c568882b7112f20face19f6ec5e8afdf01706808c2771834b68b51c9f8b89b54630695d5e9fa32e259868acba96d1751d2eef83557ed4c89c0e795331c0e3dddbfc3bf6618151d2e29d79eda724f885bf2862c6573ad5aca29031ed179712986a2ea2c8bebd62cffa2aa80762293ac90613855e5730da7f2a05c5172a3bec77e8ba85d559e573ca1aa3b034b83628e5706e3baca63d7e986b27f7127293afa91781a263d986a074a854d6e3bf07e5fbadfe3d40b4e577ea2e3bb7a8b6fc932d))))
(br 124
(pk 8 22 0x1fe3216a0544b730caf4b097499926a94caaf638f0be7c24e3cd70482370d0ab8e24c0f1e7d1b82990cb7a190d4103a8d65b6f4fbfd13e6c9bd57a4aafae0ee3c2f0d58ca6ea4d23c76a22f47a620dbbec0d5ee7b28b81bfa8a04367cb5a4b9a7dc16c5152acd247e39899a1e891a6bcc68a890ab56e7314b077359eeae734ebad981ca45934f9c68aff2de595c0d66d93a71a0aeb96835fb3367cab551fe1d33734bfe5f2df69f6bbbd2064bc731d07a82965060a5b2b9bf4b0bd53aafa6a24153eb)
(br 125
(pk 8 35 0x1729696eeb7d0fdc32eb97fc47453b94c8b90373f5488edfe3f4aa2e57572a952217c50b5dd1f6ed274b8ba8344b3fca7548a95668344b3cd69327fc91b4685309d7e579a2458fc6e1b5dab084ffcf176a547d1ad5b8661a2545e5f6d70aba82d9081d11279ac273f598c2b5cee8a46f3cc28a93bed441493739952261b5fa81546272e58f0a805bfc1e774172278a3b5caafc7521a203e37ac217d32f3c93c4bc914ee17198cbbf288d755ca4274c934bb3c0f7d44e65ff8035b8545da95cef20ad730df614a2d937a7410e68547e7d24d1732e3dc373b5dab757d82b49ec89e28b)
(br 118
(pk 8 26 0x1bb77646e210aa2572a44b354ae0711c057ecfb56770395e5d8dc469389567c5d7747d0bbf59a62b3e5061b4b5d557e82cfb86d58dd13c58776a1f67d558dc47408f94eedaa2fd41f58b6a01b6f47d1395d13e53d0c875e5a52ec6cd5530c7a0faca68e71e9c4ed179a3f41a2ea20fa1719dcec355822b9961ba8bf52d9cd2cd4f885df55634ba56cf088232e71d2d6d493c1ab346cc22a2f544ab39c33aca3eaec674653e961865a3aa2c3e52bea9649fcb953362c4ab0faf596545649e82a39fa9fa2622cf08483726e1169cf3e7447ccf862dbf8101f3e1782a4e0d0ab346e93)
(br 109
(br 120
(pk 5 17 0x33845df258cffab216f454492f1a6d6e54df297bd19f7e40c933bb93)
(br 160
(pk 8 23 0x1047fc9492c693ef2894aa45852de5b961d3b0bcead2e720b5d1bbcc1895cb05aa2ae39967d2d0bf7e40c11e08c9741d7f99572ba97a60f051764aeb4446c8e9623425df358bb710e5c52291c148da2a3a0de476752eaa911d994d60a8379174fa809a4cb9ccb34a95e5064691d07fc6d63624ae937ccbffcf1ff14211bb2c0eff0de2bc9d66b9c6dc4cd7bb551ebe53f4ab059ceaf2a5d4a83147c807059e4100d9cf32a324ac4852f94effd9)
(pk 8 24 0xa435ad6f42f9600ced2223a4ee731174ce83c23f2083a7a7f995051445cbcd1df9409ea63a06294e86cf30b8ba1967c26e14acf4109e2106f0b9d2740abcd674ce96193ea4c1e80241c9aa0493c2b4476382aaa240a621f1718865d9739bdc21ed20bc08aca2504d2833137a938fccfd6f026a956170279f08edbf8f028f2ff8ff66aef84210b14bf95e9812963140d4a745d65ff995888fdadeaa895781c96f2c799e14ff85c01b3b5ee1752321ba4d1688cd7912924fff84dc3370ffd13ad7a4987fe1cd5545cced6dbcd26f5bfa2b32cfa2061fc518d130e6876148b1e658edf52e2067a47b4e0dabcfa814a4cbc295358b514159a4273903f27445d8b49ce8a3b4198a2e2de00cc2747d23b9db7b7e8b54f2e76f447be87f1545276de8bb2847919f)))
(br 160
(pk 7 17 0x13f9ae20f41459d99e84ea39b9160b0150a76292bc5fa273a6bc516e9f00117ffa076fce21e63f7fc89f83796fd172a454133bcab2fb0c3697d209d458df2c9faa0380eb74fb6a675505752adaf448bb312cab168dd8fa7)
(br 120
(pk 6 20 0x11516e19f59d1fc40e0a01bf534de8e31e75ce74c376be39aef68814d49e9511e2adf9a4c3ddbbe35e7d56f06c4dc73a6b95df7e9adbf1d49867a6aee44a0c687793)
(br 165
(pk 9 23 0x114c731c875c1dc70a239a7ca6188b81a8c33a2a5009172fc45cbffed448c39bf8554793aaa14158b2d2bc16cb4e2dd717e776066dc5ea4a7942acb4e814a4ae92d442a9303ac33db88e2144aca28bfc2c70d88f984968f95d830871d13ae535153ca9a9be777260d974658d289d168a911a81c61aca2cee11fa1b0eb1d65473d96e3517e072f41d20c2385b5b02038d25f911928dbf0855659afb551670a2850bfda9662cb42edb53b8fa14f689d95a7670d693df85d23442618b3a51bedb81b9ad30d1744934c365a7021d7c744986cd5949b7fd461a5c618752d069a679d82bbb3caee79734d392c8e2273a6103a6e58cbb78162c815b6a21ea1a5de8ac05776d4cecfaed123da4ecbb20a9471fa25060d927b76dab3f7eea16f00cdeb1d5e0a753bfdd2617e61ba82b470861392caf4995fa7086046680ec9bdd78f)
(pk 7 25 0xcb3579a04abc7e1544eb2c0af18235839675bd12837ea2e0e82d2a15ad59648407cb4545c3b4482f079a0c357adcb2426b4a856ac6be28a2dc1d139f84214988b0ed11afc8569d1724c0ee28fc71ab596744b485bacd1239b57392693a2e833d9ac0e9630cc7797108514b4963ca8e17b195147ed6499d44eb91730f7e6f4f205b354590a1b83b8a55bf24d1ecd0f)))))))))
(br 171
(pk 9 33 0x8314cc6cd67c2ef57a058e048681499dfb5cee196ffe34cf46293187d4326194e0beec9943525d8dfe3d7507037d687f91c5ff5bad06cce83143e81d9c9325faecc025fdd6640eff15066c88e828a14c598dbd1ab3bbcaef94dce651a8da5d4acf244ce1346cee9752b3ddf4081d86626f49375a0d1e9fdd5ffc41fc25bb0ed95d68559a65028da5c1ae2c201ccbaf5a0acc2d6f47affd70033cbe993295fd49f09515563a08f5ab14ceed5baa5c7f8c49a5d343db28b3ca63cfb1856298c9a9771450d3a8238e0d49ddf25acd05cfa0e038bce9a3ee1895a75a517417ae597489d608544d3fa989363fd98c36dd89ac27a26853c784960345eda83efb4173a69f726059df326a5416b1fd07278f28bc7bc331d15abb31fac49b0d226586ccbddb13bd134228fa459a65411e855d75c6bc52d2959e91d58c6d725bd324c6f4083e0df514fb1c0342eaf628fba96de15757dba2a4f64deffc9)
(pk 8 30 0x75a4b9dab0dec33e16c5d524fdd47054185be13b24cc24d6ba5b8deaafe61f225d8d1069548c616ad0b3da2e481c2667632dcc2c504e215af12657f8c3562864599dc8c6f08eab6a6b0b734cdef86a0d926ee2c11cff10e38437d42d1bd261185fb3ec1bff283b5724638c5a34b3bca2c16abbe0d24d04ff8e02aaa5d9693bca8cf8cb17724b2a284f73acba86a5b8291b099c6f09aafdb180f8eefb7e0906a0c0871038258eb36b9ed47fb765c97d9fde59a7e1a4773ea293b340e3f7d96d477911daeb363f78197746a941acbcfb9dd6c76adfe3d46cce27f0e31ffbdf6194983505bd1c46a0d4b96659d5c66ba4c0e6912fc4b68a078237bf64fa98ff65d4143c28c95561b9c9aff3292628d305ae0d31d92d82b37ad)))))))))))))),
(br 154
(br 135
(br 120
(br 155
(pk 6 27 0x2d0947a9e373584bf4fe5746c2aa55cf54116e25ab70ceadb3ea6d151aa103b8b5cf68b)
(br 143
(pk 6 29 0xcb078553e8502fd2d54af205376fc7f6b3115b2954f77bf7aa5e53c6e17bbdbf47e3c123ecd877564db6c3bceff0eb482a668da568d48becae8b)
(br 96
(pk 8 25 0x751227cca95f47ee38ae745a0c374190a0857f88a053f9f4193eab35f2dc345bff98338eda731b8942103fccff244db9c1b7f84a10f3374a47e057f4bfbe03c25c5def282b42b52a0a49b7249bccb0aed4dbf52f9f715288cae1282505ded59a5063a52c5a9ec60244a66a14b76d7045d4ed174d2a78ef39cfdf22ff916fff63fbbdec32e706ddf7ea5ee25b8160f95d22dda0d2b00d3e8b10bfdc339e333)
(pk 9 32 0x32c54479910bbf4f3da0a2bf4fd236fc3acf9977cf6f22d919d6941f7fb56828b45e26ba7d0446d29586db2caea963c1f22f0d4f1da6512afddf4188d05ab23dee49961f79359ff5ced2dbbe833d88dab1d44e5aa94d2b90942ddea122fd95c5bc63fa550b7e83c120f84f2bbc8db65a0b8baddb9cfa8fbbd9f454ad16691ff1a842a3614f0b3ee2931a0c36d7ea0446a163a29944e3b4ac6db94111c2f779edfe12824ae2d71b568d9b8c6768f884753b30c5d6ec29f5ce0fbeddf3d8dd1a9212a8517361d3e9edde95806ff2da2c38ddbc5109ed1210f0cdbd70bc11cdb5b7f8fd25f78c794ae7d8f9c331a3ed659ed0b491280fa85023212a3cc3496068d9f0bcf68b37e6004afe6f16a058e895c99057eba87a5e952dcafae21488068da56ff45a7d1a236333))))
(br 112
(br 171
(pk 9 28 0x97088f3e7452f8ecfa27289cb2e40ce98f5d63c77e797d0b0562d704475dd2f908b7dadb52f4c3782872a0de40586d1476ef81b4b3bedba3dfc95809d2f4e0bf8ed680806c64b4512c638bdaf763e35885614de3f0391eae6bbf92cc5df2d35c0a625f17cf8ffae9b65ae465de57316ac1173a5617b19bc760a9f77cd4811fe69f7fbbe9727cedb722e303915897f1c5f7b6b7b49b713f82b1a3695d08dd2f95dc5acc646c5e5f67988ecaea3db7231ade2f5b741911478fcda7b6307a845a4b4ad02e592f98ce3aea4a46aec1e9f6b88df91fb56cb1f63eea1ea6fbaf31a921779c6594b9d91f8a1ed760bddf358f464dab1da5d47d731afe384617b5fd3064c2f1697e56620f01f2b2325b5f4e452f8ec842ca7cf22f8fb566221631d97f1d4d41e577a68f7b4733df1c64f692faf4234fae374d4c7dab6302b6a7d4245b7dce0274b0e51d98d7dff030f651e3c0f8e9b3133c28f7570c9cf82f9ad7a61ebaae52e8346cc47fa733d3f64d37c2147ebb15d7f119b73db8041fed735c2e09f21eeeca51498a49ae76fe974ae521ad3e7b48da75933db3c2f36836d71bddf8d)
(br 177
(pk 8 29 0xcf2bd2a3f1dbca2b9ddfc48fc671959041cdf9935e84e7091b79305730160487f45d7e2713f2adf0b69dbfa11ed5f746bf155a342ac04fdd81bfc4452d0be6713275cb0cb136ce2bf8e73f23b738964bbcf3c60888b6b3f725cad538ce3ba95eae3d5937a68dcf15cbd156957a60707cf64b69c6f92cd936959b42f12ebe5242746a5ae40efbba9b6e7451d8c982bc824f695d67ca9362f1f9ec8f969fd1e460de339e6ef316f5bc7edbdc506dfa3c23c7978096d26f3e48a3a15eb86bfdf1c5ef4c7dc5fbf37f252be5e39b5c5f1b39ca45752cea756de83e697478fc648acb4ba6f5cbe3b36dbb388fd0697856dcaac07cc68e8f57b5f3c3b0fe2c935c17ca881d7c6cf8ae4f9f9fc6f4957a0dc5aecb33)
(pk 9 35 0x2d71108523bafd2536eefa16379ec8f8cb6d27f8a4b9cacab33d3fae0d8fa149f638a2bbda5e238f2be55de57cd925a1188832e7f751e7c14fb4f65b93eb71e41a22ef13ff7e24fd798a5d1bc0d06ea84e82b222558de1d8ceb9ef2c42bf33673a7d5d08455cf962b6af4e73950dea39f93f143b7379aec8f69c6f46de65e3c9bd5fa5e7b4767b4527f2c1f41a4b420bada1deba588f451bf5cfbd1d5da5542db839cda542d1c95d7a85a723c7046dd98c5794d8de83478fcf7f614b8c8c628f9f4195c7a27e3f3dae636d50af885f1ca43aa2b56b38eaf1f917198edb42dde149c79ca57d2bbfb4046f4144a0cf615ac1aee651f031eb9f1e6c2bcee9aeb8998c0f5c17e0149463fddb720cde759535e8acc0d5d27d111b71bd2a962bc2c419bd0b7fb7ee6f216b6f291805c52517ba86c7971cba11b525e4fc461f81525c0d0642c5e0dbbeaf796b20de7ec455b36c8fc6627d5f39d8fde05337f)))
(br 96
(br 119
(pk 6 22 0x7f255091a16052df059f1fe3834ed578edcddbfa0cf693a940fd927cddba123ce7c6e12a16835952f3925b504be33)
(pk 9 38 0x57a484f04927c86e327f1fdda91174426914fb901cc852bbac570c0311ce26e056967837d73fc9229142bad795e42ff3b03b92fe0f07e0c3d109f5c998601bfdc341b5dee3b465062ea44d27d3f9f04a7fa9c69715f114373b6defa94658cebf31733e13caf32f2a144bfd140ed9fb9449dbfd175ddf529a5cc7e12b6c34cfb6f53f9c39cedb6c89f65857f82e62856de769100c01c9d2fa78fa23d0b56498342ddeb212bbe4f9b876d2e19b6e72fa96020dd5e92a95fa5f9f1facbbee67f2346d049f2bc2bcbbd1f77c6e12b3c6387b5e236de92769150814ddbf47c2531fbe647b80c3bb2577f97d05ce6c79488dd272bddaa59f4109e36dccfcd2b280bbe85b5683fb6e8cc07c5aa566da36825cc054acf0b3661937fe832bcfc0a745724ea12872d5e230a9212c522abcbb14a2edde830979c97e5f32282847cd274d85ef2828349fb202e4cd30267d7ccb3bd4b5efe4d9ffbe52a6d9e0fb2dcd14e73e5f37399984b19778dd22fe3f7a625aaddf12cde57ca414c76d16a04659b8b445600556f415a1583df748abf6fd255f2b068dbce04b9cccaf97bb718da337b))
(br 164
(pk 0 0 0x0)
(br 145
(pk 5 23 0x31e38d65bbdab374bd2a072addf579ed06d770cea3773b5e7cdb095c5bab28b05)
(br 143
(pk 5 28 0x7fcb34b56e70aa8eafc1f4ba1697a3cb6dfa9eaf1ff31947d22952fa0de4da232bb57)
(br 155
(pk 6 27 0x53c597ea4ab6afde5120fcde34781d4f3c918b5fb529ac6b7f710a9efa91e9492cae85e15039ee8d6d08d1f0447e3373ee2c69d731)
(br 92
(pk 9 37 0x16cae03e6de8bc442373ea6dde5be6072b85423a5cc9160a9b6ba072b855012d9efce32dfe6d88eef00dc3e665992b8ed2a2726dced2eb3e8379228833df8b5c4736c4f02bc562014511e9a9fc790f4196e153f99aa45f4833701e0685622dfa27726a532dfc1e4a73848321e5a9a61299e12a138dd8b5cd73db65123dd5e15233611a667fa9655cec978a7b42f528552fae01baa0bb893159b689c7e74c81a0cd2917fa2c8a6d9d9cdaefe3fd7e07c69a7629b3da240fb2d5c90c5faeb3e923f67a5edda3dfe9741917c9179d2542dde3f9b95c0f453a7b5909512c3007f31fb149d3671cb039b73ea51143c6e6b0bd22cf77cd26325ab42dde0162c7f3fce45eaf28327d15c4d2ef051d73992b93e62253da3d67ec8b8249052d52211e7c4249cf5c8760ad2593aea058d0b6fe4b46986ff07c279ed0b1fa7e4e4fbdc7f09738fe8d739b9241f30cdb9ec166c8b1682576d08a71348c72c3c65854bd2e69756985fbf8159a88e63c89d806349f81e3b926d2e636ff9f0ff99144a49e1827aba161df786317ec0f1df93dacb9d074f)
(pk 9 29 0x1cc256af46bcabb5b49c61e32911f4cb8a4a81e63cbcfc91fb93633e447490fd6e83012140311d272c4af2e3f1cf89f02e3847e7c607add2207717798f2c7464dba3c341032bc61e6dd251be5207e1e6d835bb9f10a459fae1b716b036347c936dfc8a2a890c7952ad12e60a0f855ae1f649f215798ffc95c50291c6bbcdb98d271c81cf31ce8edb940f153a64fc89163c0f4be52450536c74659fae3f71a52090aa495cffaf37b5667d935dfc0b12761ff2d0d6a0de4d7c73f56db78dbf132c3e74d4aff73496b3d914ed3f9f51e156ac6f6bb8627d171c6f927b7383d64dc9236e6c9314fe898b0f23f6b7a4e1e91639f272a366b4196a0a8b31dfc0a74ed229b8fa644db8f33eb5f9c6f3d917651ff6229f506f2821e8f8e8fd8e8f48a362398ecae5127b8c9acc31f6a3d64ed5283e7b30cdc61bf854afc3732197d34914ed224af1886492652498b6d)))))))))
(br 159
(br 136
(br 194
(pk 5 27 0x124cab268285cc5f7494ab42d5f82825960f9de6c3d2948b19d57c75f6128342a6b)
(br 174
(pk 8 31 0xb2f2ddbfe7d4a9177c0e57051bb89f54f44b5d0514ca1df862134cf6a2cc30f35eef144b63249fe711f92e2b21873ecb326640d970322f25e011937395c7ecb454b9b7a30ea2d9a7dac44b5a152b82b88fd9662a9ce7c9eab1149f3da241e85886c8e96a1ecb8bdd3836e23dc5947961d577a60a3fc0c27e49d59c6cf3182b17d405512eeb324658d0bb3d96ea6f22ba9d68d64e7129bf3297303cf635b)
(pk 9 35 0x579bd1bf7252ab4afee00409d1ffbb348a1509c09ebb54ef4d4ad6581eab2d41f77023f67dcbf23681705f440bcdeea3267b550099bf6a9d1ad64fa4a2ba8b46564d64ad6df60d3ee527d310d8af669d2fbfd9640ba8d538de6b2f40a250b51128b6e4ae4a7d8dea2b0bf05ebfbe3586fa2825f095c495e6a4bec8172220f03e53fac0c3d5c9dd1f2b84a966fcdb92c1e8f8de57631b712bf52ec0cb55747b2d8a86951bc91151d53b034ac973e5b87ab67b759b26d458cef9e12ceea338997506a6d2f5e82e727ce93e140d80a3e8a3794604a58de0d414566add9e51aba4a07895122fddf3a9df93475c3a926e1916c34c64e7c154f7e9967865dc121e3ec181f8d12798aea826b06546b20f92829381dc44363752bb2c14dc3bb28296dec929f0d1ac6f162d867c9d2ca2b1a2cc55ebe792f9afec193fc7b51e2a2749c85ccebc910c959d2b8296a8204e30dbdaff7a9658e9e2da4e78215c9d70536e06ebdeddccf10d4635feb6f492498eb98e9e7df765b5f28cefabc75664b1946b6579924bd9656a32850290fcd1c7)))
(br 146
(br 194
(pk 5 17 0x25fa07711dd4c64c7ea0a8b1579a153f6cc0f1335807c70536e132b97cd7f682920d)
(br 174
(pk 8 32 0x28b2d125bbee8342c1e4b34a08af9fcd7db2c5b3e215792c1e8583e83417fa27894656b20d2cc284f289d628e84906af7548a4a8ed38351269413ee331cb82bdde484a2d0b51da7592bfa81df67b6fdc57c5f6bbfcecc6325ba160f051bc5a6dcd259c724af8342782496dfa456c4bcfbaab912ea59bb8252b1df1acbfc61cb95fc812187c5167f9c39c5eef9e620764867ce9d12c7310ec8877d30ed79dcafe4cb511f92b3043b9e4afa8295cf4068ab35128207034ed15963f07b1c8bc4fb7907d3e0f63b2c7e07716924974d78f8e9d1cae0adab3cd762e72d493d44c792f8c9eb9d228ac643)
(pk 9 36 0x145df122ee0d52b4e21bf429988ec1b5e49e4bf54a693d190d40e4ff114d276edce21a35fa32070af7c1794d6c93ae3d89a595e33f60cbbb892752bf40e21bedc57cb6ab0536ecd49413f819ea0a4836bc9fdfb1a5201aa75da0b8b035cb5cd78fb3d25dc93f66ddf70995c2a5a06d3e949b7495fbd4b26e4b81baf6b598773586ad3e33fd2431bda975935fa92e8b7516fb4ca123b48893fe9ddb7a95ae65359ed0bc12cc287ed13a7b1fbc995fe7d44a2ecf6fc3569dc325a95aeb35b24fcefb33d885202eb8dd2edf9b73163259acc96766bf8d1b70d72cf4507d5eb7dce92d145cc497b2a53dbec14654769dfa574b66bef87b55e444269be4b4572744ee5ab3dceb975414695c14f419635b529ac34d2348fb44c16ff71abcab606cf51cae69ea89d05e4291f8f43c32c3d064b9f1d1ba2447496fd2b0485ecf3481eee9109a095c1c191f988373e193704a459e69412b84cbe77e2510967b64c5f770dce320aa563358357243c7)))
(br 143
(pk 8 28 0x3368a0c3228c9665fdfa2cbfa984f79065ff350b0648ef3456d163f9ac27a369595c12fd4d937d6cca20905371e78bec7e13d8881cca0a21658f4c73f9949d2b8f2d854b83eaf7da8bcbf4a39e958f41263cd91ab26e29c5a165709bda442cda6e282cd3257594b8d30914cf4cdef4e71367a5674f23c993a8b67abd221377077c8ca94420a917fabf32825ce4323d64645ab91edfd052a0a7d7398fae6b45abc26a37548c50f2263d35cd3468916bff645773cfa21488e96786b33ac592b5b57e0903994b90f566b548a8e3a132cd95c5d504fb157c738c9cf468ca6713a822dc2c15891e31cc9f50b7109d995c5aff048fd2a59bfabcb321b2c13cd0791fce634f195c47e9173a2cee1342c146e9595d1412820490d4f310d)
(br 133
(pk 9 39 0x4ad1e717da3dedafa21ab1141a1381d5f9d5945a0da169545c8fe23fe6a943b9f12cfc8ffb12b34e3dc5af25295f0e8793efa21876261577248ec341f6ca151750b0395c42eebe13c1e9f31824c37f84f4a5176683d3ea3b4e7f70c0f251b6bae51ae2fd4ad9945ac8f0f98d05c429ec24fea170a5ec7befb2c3557e0fa541ae27f7d84214032ce2e32e6a5c431d8f41e5128d99aeb911c29599d8d60f8bd06d2aa3a5c0b0a7159d0ee3c3d219727f3e70c76093f8cc9445166c9416b082767a55986fb47a94759a01b831e6bbfbf47a264780dd48930f19b7cf842d35f20c243d493498689197566835ec0d20a4a259a0d3d2183caf0a0ebac79fc262ecd307a8bf4d63b44d9d91967f05389f88e21a95f67b4910cfa1608f3e9124ffbbd6dedaa272d59621ae477443f8f0ee307d1712734e7c0acd417109a75d9867b5900ccb124e758fe7)
(pk 8 24 0x948ea17ae5fcaf7565d14b8dd2a9f6b0b5ea0a6217d764fab81dac120a5b4fb86cf34a6cfe0f2bb8e1a6c98e652cb24309762148dc4745a37fa25011dbc9a5079c8d2d4e9241ba5bee928d6fe2e96c5e1f589d3efe9a345b3fb6e639869315d434c5e647fd38c9ff65734c17857925ca4f4e734a09ed491d958e2fa0a36eb62a57a5295988dbd9fd1a63b193414892c6e7f2bc7f8a8d678ff2a3b66a4482913a64f374acc73d19aa5c2f4148b3cd2323b0f98e911d1dc192cdaf7e4b9cc4afae2d87b6515724ae3417cbabb0a8c608d33afd2d4b3ae25228e9f4be4fad5ae3b7577)))))
(br 165
(br 155
(br 146
(pk 8 24 0xf71c7eb959edbd139a4766d87aaf7fbbe9ee2534909e03f1d88abcd2883849ea628fceadb678db179a477c60f22bd946c8939d450390c3d67b12289f1e249c5dc3b3a7d3dc795c4346d250247ab95e9a52151db895c3cd3e6893c7d90fd4c81626b7ea556e1dc77a787f8d64b78f22f1312b9148647bda369294e94b2cd36d152ab92b99b5f161f9ade856a383b8cc425171d659aa2157a6949ade4f6533729e8a653ea2c9226b2b30d45aa54081c813735a54aff6419ecaea9d2524c78ef8e0f05fc432a58992b151b18e2fc61b74b30c8634fa92a8a8300c0e8b494c5b5aa9e523f31f030eec6b26da5b3c7e628d681ad0456fbad7ae4579e92d72a3b3d2a59ea77d70c313710bd1b756b7f)
(pk 9 38 0x1147f1871eb54948bff19a4e98547fb903b86651263df453f1a4fd9ec5a9a634fc84f4a8f4ab1fee469d4f4a978dd45478a6680c150f16aca6923e48b5c6430b5c66b0bcae9b079a5c3593a61546cf6650f95d98df74f07c2a7b714da9469acb8adf1bbecdb93d457f5b94cd31ad41e378d249269e63779723d2e6913057cac752f25f1f148f875fa13ebf19a426157722ff92a7b0fa8e3bcb8b5ea5d83ab2b7caebed4a5a85eb9c6130a9ef3c8f3d9a65d0c731da636d5da5dde9ecd494a7d907a0e4b3c6e573dae537ae165dd6a7d5281ca3f60f8dc3dd717572f72c8695a964f5ef1636dd566cc45e3ae51513a840e233f99572936a29744eb27aa570c268f22e6ad8fe03a44125babf52c794f7d22fae5707c47ac8523d5cbbcb7a7c9d362cabf77c796ed7cd6309e5b28c583c6e76491b7362e886c64d87c5b16e5f151f463fdee176492654763a972d45be754aa2372187a51cb96b642ee78f7618ffa3d724b292ad78a5bf8d1e136253))
(br 163
(pk 8 28 0x2d8fb8bd51b10d2e75c63dac4923dd188e8db6c0a61a5f290b72b3da7a3daae947492d5e9956972d8bc2a316905e3dcf22a4a563b1bae59e4b8b1eddc3d5786fd75c23516dc6011d98bda08b3c2f28b6e7df1868ab03c15c4c7f25b36d4706e041a69cb707d16a3a532b1e4ee962fc5e836a9d8e0d03a2ebc06c340faf30dfbf71f70f05606f4cdb91151dfb9e57cb92464c75cf233f645bef9a0de2c64fc73625aae4caf4cdb84f2dc0e607161ebeef2af0d19249db3d2ea3aa72ac2b44d7458ef445b32698ffa81f07a8e4a7cabd44b6d38eedb312369c5e2fd96dd96a4f6a3e8d911194692d5da4a6dde9945ceab25747594bba80ab6cd404c4c7a2ea6da5f5d29a37b84ca6b3)
(br 136
(pk 6 24 0x1c54f3751d721aff2acd20f38d1a894f97bf4fb67a5ea3bfcd65a9191676c701f171dd78053b8bf53aadb1b9cc4759ae68f)
(br 171
(pk 7 30 0x641d3f8f332b83f93c476f39f596831da298996498146a0f5c2f295ac33b21ecac6b99b307b171322f724bb167852e6ed052627e57024678ce73a218663c25c70163f3b4ae19c09fd4212b2d063b31531662f594ac257fa0cee3b738ef79662c8bc6cea31b28b34dce3346cee5766a291721dbe497df905)
(pk 9 33 0x36ccd96958f4125732f341a0f84bccb91326d99835ecd329836ebf65a02653303ae4ae22eed320f8510c19590188605a2e69c98b22e1e19a79662eed5784a8bfb920dbfb2de4e79f7feb333d94a78995d13ae4b529b98af53736587b77a02b6594c12c8b6fec6dced070068b3271ea4cc3b426b332fd88cb57334c12ea564e88744a38c0f6cb0a658984a834911966df1d7fc5fdbe849c06e1b2cdb99d18a6b61945c758d469129b99f7c829a5eaf3b5ae7d34c903e4e20102d9a24b2f069fc74d2c4412cd41bd9cc284f2b90b89a8d6f9af4ffb46cd351cfca31e36c8e2567f8ea556542a63b5b6a3ae59e32b7f8f392464ec28d3d4a19aedb784f3e966df404262ebbd2d4db635ca8d1b29b9b9fed894f3b51a3a63bd8bb30d4a597f1da0f40bb9d502b7d5d854d6955284aab48c93e88caecd07777bae04a041f11f51da5d9af6fa44fb2427d7acfed1b44e6996cb54782ae44363735198c5)))))
(br 171
(br 145
(br 143
(pk 8 32 0x3bd6d9ff5cc36add447176698ef3398481bc9b359e5755d9bb151f9df23131b7660f877bbb983547127f500dade75cb03c0f7f679e8fe03dfcf4543a4611add95c373b35447e973206865ad2b4b95ff4b31e90c1ace82f6d86a36b34adae975331dae6db8bf4c32dc32fee1bfd0b4110d1b2b8fd7295a5c217f95ca7663b9fd8e57566aec2a69ae47e265a096b3c706ae44370dceef4bb34ca8e3f412b94e0405bdc310dffca8b1dce538f03aa744d682cf63a3dd409d17e88d9e76837dab7546c5a8147f310cd77f23f67646b399df049f565df1f029bc961e79c7e55eb76177886fcf1c98e5a388fb5d766ba3e09c77dacf6a8e1bc74a4d3b1c64b5a69c37c0b4175779e5b673e75908e818130131c2bf92b97a3)
(pk 9 30 0x1f84b10a084dd4d6e673769d5ca239d7fd1ad5e323f5c4afbfc3079ec24f03adcfdaa6ae2d58423796e74d5c09cc8cc635006e6279021e6542cf6a566b6c633afe4b816a3b8b86c9e0fb2146e1e3d13f8e8d37687aca1d2e5ff9cc73f79c281eb51a647b9d02ef00d8ecaeeb270c8647e325c0d5b8b72147d02e18748d4c797fb33219144cf0c7e0710dc5fe533edec88e821fecf9cca195194c437905715b95cff19c61f06b88ca2b6b576ca39bfa344766776564f69c2a0d054f40df928f10d662ff206f9273fee16b1c3c3bacc397c967f710c85e498e1a8067b6987d2e640efb70ca32e392c0efd195ad02b332ef04e594dfe1fa8ca78c42119dd720f05737103885fe0910ca68db566d8efce74d589ac95df4b21db450b7ebc9ad4a699f43bab921aeca9874860906f772e5fcd5c78ed973bf1a09bdb94aa26d8a5d59edad7a613dfaef0ebe88feffd846fd533bd979b8c59c70f0a6d75bacd18db3f71c1cc6c71feef1e7d20bf698f56c9e638781fdee19edae3d3f5f))
(br 184
(pk 6 19 0x1eec9dcfbd59978ee8481e4336dab778ed72e7328438a5b8ffc8292527c6790cb00f53ba2edf24cda34f7)
(br 155
(pk 8 32 0xc7dd013e5440b6ae283c0efb75375af46496d86521a4acd08ddc707a8544d3753aef6699aa66e812fec4639e1dc744210db6833ef659e8b31c703bbd9aeaf70f731f76298acb35deeb0228c86cf40acd163f1f629b6655177bec7bc931231df9b1e3b335ab63898d5beb3dd4c566774792f647718121fac9fe618f5d524db2b9d1de04d62df292a88113ba4b2b47e7409ff3db92b9741f7c81601415a15a8e6b09bda528a4329bcfea3b4e6b64f4bbed1df6f70c93d477cf6b906c9b63dc70244f15ddf40b6f3fb6b5e98f59a1509f15ba8b31d8905ec328494d04aecfef06bf66333f1d021e1dd8e8dae52e8aa5679ec7e8177b6c760eed)
(pk 9 32 0x4322864f46af1c073fb2914241bf1d02d63b47e2f0ce7bec1e7912c5dcc7de6e88ff9ac66998e472466bfee86ded5ba8232911f236bb29292d2b095363d91f3f8366b45ece38858e8c4b9eb1053cd0804b17651978f0602dfc03458fc6ba2cd1da8ca2c4d335cc596cd1fbede425147bfd50b1c92d414ee23b7cef25c79cce8294e6752b70cfa41c1511b76bdd23f2e1d8136c66c8e3ba0a3b738ba657382fe5fa9b631084aa11ea994bba17a0a5c5a09f9a6db9c5ac512e8d29359d008af50ac93dc30785a4636ffbe5963f05756345cea679fbf5723d26d06e180692bbdce628b658fcd7cd463b8e12a844c3e8fa6ef132ff4a50412fd508754cff1db28b773ca6fa8f3badb0279c7f1ffca3c427bcd05aa6d60e885b7a8513ae505d5bb0a4b07816fc77ff136dce0766bf4128d95f5c769247cef1709b184a2373b3))))
(br 200
(pk 0 0 0x0)
(br 177
(br 133
(pk 5 24 0x47d471096ad773bfc0e3f1ea5d96268a0d579baca21b186745423b45cc425)
(br 143
(pk 9 30 0x1361bdb6d592d6f1c14f60a99bed063f65abb4489abf98460ab95794bf880339e0cd8fd6d964db6cf63d998464b132cadc59afd7a304e3c5b23e46a641255367b0a85ee729ae79d0811b1e5f658823138a6783d33e8c15c71d6c2a333ba3d14a6a132118efb38ee7316594d4243398cc642f07f46b34228d6d94b3ae896db28dceea3d3ba092d4c430cb14565bf82619533b8868d31454bb2dae3d3a228eeb8147e32b276a1682ee337509b1d2f7947d98098c81c5eb7f97f769c28f2cdb7f17adfaa76ba09bb6525371592ad0b7e84f0cc8d02a147886629b2ba2e6857858db3f0d51e4b6398e63c52b59876bf9991e42812cc8629bb994533a1d14cdb1dbd0fe9427f094bc8594ca3139b025c5fb14fd77b565b4083e21329da3f4bc537f1508629d1989b61547bf688d23d6fc35468247e6d8b6ae3366bf5028fcf5f)
(br 120
(pk 6 23 0xc61f89442cb89511fa551b0509bfae5aecd23d4446129da0ae1c103b8998ca85365b1db9d15171d)
(pk 9 38 0x5c8955e0d408b602f6bada5a3ef73da315be090879cdb16f9b3e8c7b825cd560b8e948928267a0a8c1a7a15735b4a6e5097c75b30daf2f034e61d81e5e0a04adf1c2a949ed07a99e19b2ee09502978ede5ce0a82e21893a98b3f18a35b03ab94c2602506b1e89f5067e9f91f64643f978672a05b2c1f1ee2e45daef757894919d5fdc40be603fe5462a8648679a31acc5d895feced03317bbdda697751e32ba57cad44896da05bf12f1d0b6b8f47f3b47feab94b7642a42f885bd7b567ed7525b3ebc825c43b12c655a064bf4331fdbfaf2db8bcb1dae6d9ec2a4b3f28c0abfd91ff19dedf1275c752904512814ad1ea2f2158a1daaf3be6b6f495cafd0a8fc861f89e6ba24af459336027125dd09f1d15367695d2a058552b4a4ab1fa05fa51b1a57d7ec36e4b1a6d162e0752c2fafa111734ec2864a2b7e3b6bb8886a24ad36948baa3475e6349348b5fa6dada043bcf2bd72a073517753dbdc7f3dd5da52974799aed508f7c6c43fb3427bec7eed31754ac2a92a37eb5d36a147a998cdfbb46399f52985525172ad36a17ea3c4c42e6ceeb2637b9ed44c4ed1890caf5741098cc751f2f5f))))
(br 136
(pk 0 0 0x0)
(br 190
(pk 5 14 0x5768fbfd8f8fa85516798a3b9d9884d7c13dd3742acc5fa3)
(br 111
(pk 5 14 0x1ff354512fb67b99ed8fba235182a9e1ec9)
(br 107
(pk 6 20 0x668a7bf9b695a887f4ae9eaf29fae3f63cd1ee063f7144b1a8e0f92d02c77dbb57c73e6a8b1d984682ae2fc5b2c21852da8c25)
(pk 9 27 0x49f347ac73373cfe7db2c44db33798fd968b3282b9c8b0956632ebf64447a3db77368917bf22f9c327ec0cae57bf8fe93c412cb916ca219ba4af8a985a513f77f1836dcff60aaf51caee3475c12d19988901bb2a6c7459eccae71eeea4ad81d71ace4b354676d1053eb8a17f6e7090cd922bc8cb3cd0bbfe41fdf1b3ddce98ed30c3b66653d9b72cf1cef89ea7566accca5b48eb8ebae2a6357b7ed79719b64f43d53c2a434594d466b87192db7dceb8d64a5cd016f27e3bd76598b3efbb7f1de5629cba88eb8cff5345886653a49458a847f1c76562f55d94df65b9fc559feccc7f7233318cea245d32a49aff6090399bc47ac777b2d447eea6d8feea15b31194d46261dc46b751042b27734893d29e0e5789e8b29a8cec3344d2ea2ff45916663f90d0b11a56df843c71fe242366bff3c7f3db265dd5f05e8a785dc6e265773d8866bd194c34ecb5c4d160749c770ab1bb419a4e3a0765c929b8a8cf4f4c7aef9d8ff7977d8eaf45a4e331ed910f75fd45debe0df244a3d88cfc23320956d2b4b)))))))))))
(br 146
(br 165
(br 160
(br 180
(pk 9 33 0x29b6bd341b9d8cdb736795fb48cd9c67da83e5cdbe9236f48a7646e92a86ef2e71c402650da5e41a4e20cec360f9b60f1b68a1395e59920b45c6df221e0cdc87f4c377ee698eabecc7298eabde7898ee2aa657a694bcf79deae04ba4aadaff0d4ca8706c7648a1dce93995437d21db663f1452cc5c6da2fb558d30cb6a86f2e2c7497e8db9ae4cfda0fbbc1eab96156fde9459b6e20f50d6493f65783cdb7d8cc69940763c38d21b77cbfa83946e46b2db5645f8866247d0eef00ba9b3d9aaf4a56fcb8da36e4b9d65f68a82b36e62374a45feb8e229c1b683c6e577e98e830f9d62efb9aecbc6dd73ad53a83d8e74c6e36853aa061cad72bbf4e8b3d46eb7fd31b734bd00f0e239b68a92e2fb7481529a2b3b5c4717e93a4adf6d2dfb2a181bc72d19c1b553d36d299ce86f2c75905be9cbd9880c7cdae4c5336bf454cf005ded75beef52f4b)
(br 118
(pk 6 18 0x10edad5193979799c8fcad9a0a4bcbd21ea718872a56a9f88364b0763e0aeaaab36d02a5f16169b90e3736badc9b7)
(br 169
(pk 5 12 0x1968b492dbaaa863577ed7791db88bd37f43)
(br 188
(pk 8 31 0x1540fcf1d8d2d4efda72ba95cd451443712bafb051ed18f1ab23a97e307bbc74a8e35973afcc33dbedc411c0f7b71c386692ca8bea46b3c521b634475936de4cab26ef717daa728efcc3735b18f1a6d5910d165a85e6196e75a27b710d875c6337b4dcdf9b59633038271c32f543efe3464c8d97a6b4c4d2a387522674058df6bd67a8e574b561a5bc67f24e537e3307a0daf5d31745f85264ea75374159ec335383dfacb7daa8115d4f1ad662d3b3ee45a810f573df96a4d6c0c2977a97c68315b3c92c30bcc572218bf193973a524f69d61cdafb1b886c6c0257e2fb7c601df95c15f63706c5f8bddad03c0f005bf53cca218008223214b4e232dfa598048b8d30d9e4b10e3e3bd972d6cc871d472ac98bf6d6aa732e62d315155198c39277b66498f85e4bd7)
(br 198
(pk 5 13 0x1ed4b9b730dc5aebbc0f8d051070e370e5b33692bdfa4adf)
(br 206
(pk 5 21 0xdbaa72598682b2ba52a3bd32ad64d66cf339ad0eef3bfc9b56fb7efd)
(br 210
(pk 3 2 0x33f7ecb67)
(br 214
(pk 7 28 0x234ea34d5aff77d5563260ceac69d51b2b20e159162f377172acb96c0fcfc7593237d33f61c75c74932f91b52c36d680e6d43e067ec158c7622e62181d1505604ecb5598a5cb74196a95e9d2951c8765b6b516ef6b22db73a688a9dc996a8dc7b3)
(pk 9 35 0xa783994da1310ccbc6c0265e0657f0b9111980119753849d4003f6e6ec1655bf2de55609c9c33446a86d65aad5fc2b16a596090e579606fb8d455905eaf132d5c09e0e62333711182b0affa8d4a28cbbd0a41cb72c0c64d2f54ae6bd38199915485726d43b117f9954a0e14a45c4ae02787f53dbed5586a039ba0aceba72f4376220df42b495fe970a52224b55de394332706fd5f69d46a0dfafdb4e57796dc039b46556b634b8cbcaa4955dbe09586ed750ae371d170e54275a96017904b6b5819b4c355eab7c28fb2adbeaba294a8e494eab69485cb6e0447dbd5567353e3505648c27c70ad52ac1a5c3b72372d293d95ced47153c39fb4350056fb69d056949b77f9954771f2550a32ccb6d002571db953eba338a42780f0691c70cb59b745a4802bfb91a64c2a82caff2d1613d4707c6a5066dfa8297a61a8fe809d507c294b7a13b5d17419c4ecb7e8a3eab1934ad9f64c93b8a298a4917870504ea8efea9396551491b9e4934b9d64ca8719310a75c51ea7607cb8ab8bf4c192e51f674b78013da15a4a9353bbd0cb9cbd45f74a54736e8d98c4c97cb9cd0325c87665511b56ccbf)))))))))
(br 172
(br 180
(pk 9 34 0x24ff886337db9f476e327feebeccd55dbc8ec0fb590bca4141241d0c8f1baba1dd250d5ff123c6b7c9de41b4b070367e0a40fb2fd3d74f24b1d8755c0e7903f543ba4f4c750ea7a2e121f52d17e2d7472b033d30f10335822ea659fb76d71dc94afdae85e6b712b81d81b5c9a0fb7cc64d02c7683739882fd6f07a86348ec3e4939fa5bb4447ec8a432e581edf45c5f9ae86c69922699892c2aa57383b5c073d0f54c1b17c0bb2a1881a9eee32f1acc7c40f9ff893d7e3f42707caee90396f1f2f3892fe945d0e3f793598b6ab7d1fde4bcda836c03d4dbae4ee4d25e39d4493b773a60f007721f739483018fc0e646608ebe4319514b7cdce2e694a5cfc63b92776e704465145fc94b907b100332e6a798b9c7e3345d71d71d252b85515ce6316a18b70067a8bb26ba23847871f9d79825cea1a99648b39d914d9515dc339eef19a9ed731dd95)
(br 228
(pk 8 37 0x33d860c4c6e621a4e7a2f7e14d77ebe7d00204ea3a2d0e96e91b95d1bc717e74cdf86c87ef5c91b376e6545eea67a9e8f9f47ab92221daba36a1b9aca2d14541d753affbc802b54e1b77a2fd72a56989cedf26902eef223f661a368a3a58ac11ea40bac0b9d31756fa3e3be7bfb42a7df4e575af464c2f17e4b2223d7dae5de98e9aef3bd9ec75c4aa5b5ce4cb9953ee95eaee75377dd763c95c76ff71dd0e5f95205d1f26a992a048dd957b59435a57027ec7ba39fb48b1be3fdcd3a05cc63be947d170a3ae3b4e7e24833baef2aafc4595e92574e495f2dc8777a58dc9b29075fb9363f4e47a5b5eb3de98bf495727b4eeaeca63f4a509f03)
(br 174
(pk 9 29 0x678552c84e15978aeebdd5e980751f755ea78fe552f1db181daef1af92dee4d37ce4cbf75199ee487aa5639a5de07393bc9be77b5e966eee25fd5c9a49b6a9cbe84eb274cce3d5798efc4bd3cbd4f1ebbd54e445f717e3f50c5fc0c76150988b5e3b770cfab7e4bc8645a87c45f3917cb2598b1d4a2afbb8bf427189f99526b2f2b9ee4981ba950d64dc79157150d14155e21934be63a728e5ad49d96ef0020f54e444963d2bdc48892dde558630caf6769fa434ef6ea392b9117349a84d860af4df7078fd8e95679370086e19f51df75d23ac91953c2a37c0d539d354026be014599c437b422c5789c57cc565ba71a39470a3befd8eaf17ee91f86c25fe9a8e74cae7b92154a836e719897a68295dde5ba541b69c5dc6218bf14c02c0d9c4daf222311de492534db452dcc676e7b2ba8649a7bbdce334b0cebe3bc919c5917cc1526b19d32b836444cee6373f109d2df24eec02a9ddeb99d3d7376e649ecee8927bd22f)
(br 186
(pk 7 34 0xea92a7a1c7e445c987d4ad4274df206daad4872b7f470028fa0afab18868b45593132b99116d556f42767934ae31e4c64c00a0ad1b5cb5c15bd56f35da4ebdf4722204e004e4e0addc272f04ddfc1bed5fa4a0747c00bbdd50575382fa8058050acfbca9806bc4bd81efd2c4b4bc36607a7)
(br 210
(pk 9 34 0x7a37f1f4a895a8044560db7ee4c0da063d9792dee4e36e71a7762eb3c3948747c64d240c93d9115b9315cd4bec6b7cbc76e7794187c93ae9677e0e5371543f31947c8172d4b3c662eb00a9e43a981df682b77a2fc4561ca727bf61967bddd5387b35ad3826ae9bfda9ac574662d4b5bfb580475e98ee8f8ab384d6b0dba94cbc2fdad805349247c26922a5a8bf3135bfb4e9bbd54fae339b53d6b8bf0abbf5e8ce29914f516459ac12e2dda951b3d95dae078faf836a804af03bb9e48bc41ed79522c5f93b539335836e72483b00b4eaf0e5fb779bf4aa9fba36a4bd2bbf5f7303bbdf6a799ec020da4e53dd6233ebcee17fe989ad69546dae0d95ece3b871ac0fd79b8a62fc00813bee22b14ebd2de74c1b633585fa6fb3ebd178cf235b291bb4e2eabd2de326248bc69b28a0be454acf2c9f5145d77a61b86a567bc95d3271f18653328da6a6b55d855bb6bd3d30563e7a6789894cbcd486fd7c1f77a98d7bacf4a5d287671bf0be5e155917e0f8cf97afb74f4decf4d4c97ad46e67b7f37de43b500872bb8675f50d37db5a92988a61eaf6eddeb3c2aef6eba4afb28d8dc6a4263d74f03)
(pk 9 29 0x1d2d497d64ea40aee2fcae93bbce6a78cb77ba3f749d367caca4b28177dbd31afd221199ef5bd0e325f0eda7a869eaaf42eb2684e82b09a987279e2f734d4d681119fcd1be4c1117abdd503637c7682b5936b96a7a9550d649295d70a4b276750f7794d5d8f56a4f682b3abbb0c07aca8a2b189abe352e93da06778f55f9ed297a7d77f2f10e61cabaebd22200f17a063f2dcae0afb4b7a36ea3523aa6852a80529678ec9caaee5eb5274c26255f6cd77ad4a5274d53a0acce4dd77a6d63aa868da0ac7a21d3481abb1dbbdf4d5384cce94b5dbb6682bbd6a76a298a6333ee48e58d17d47a179d75e9297563045c98ba74ddeaa770cc4db35a063ed87b533bda3589235d17ad4b983dde9a3527b535aea579d995162690d8e5e59948d30bf7eaeccf6f905640b9d34276d411194954e530e55935747402ef319dceb5d9edcc64431369e26dbe53cec05ba564cacf3dc93be2e5e1e96adf8d48edbb3a613752bd241ec33bebb46cce46d5eee45fef0e0b8184a43c6bfdd0e15272dcbedfcaadf45c7edaa898640b911606fbc023de9c773586c6b37))))))
(br 174
(br 169
(br 180
(pk 7 21 0xee00a2a86b31e8545a0e090c997246ae60a50dcc5bc937198a55947ddcce9586db386c4568a08e3166836e98bbc3657ef4574d2497d8ddeb20a36f2704b2d431b937a996303004435f1e934aea7bbc12a1a2c15ba332f4af2f9b4ae4d17bc44517eeb2a85cdb53cc5c5160add198dd11)
(pk 9 27 0xf216c9558db661d0f0550dde3f2575c66a79e4ce3f3d93565ae1b7c8b47f259eea0183ddebee6493efc4950f051bb98cc7ea79904f1bbbc0305193ba863f07b6c6d2f8fd2ac43cf109e9d060a00e6414f65f10b68dcf32403733142b199e864ab53cbe1363577d4d3f78f2daee0f2ccfd9f8187ef2953bacbbc26ea69e9e0f0f615a56cfdd0bfc4765717ec67b051f8dc974969c65cc660f056ed9fa63999cbb1f9c4cc9a0acf8b1da0c5a81732a2cebcdce622186e64c0d5d3ae34b92798181ddc89dae7a713372617f9e9be256ee62ef1db4e972ad456aece995d67f7adf93492d7529eddee74b98db603c58dad2336e855eb9ec126db9c76951752de0dacb7e77324190c1d32d7a4d0a5228373bc903174765f45b1b3b9d984dc6771eb5d061ea2752c907966350df886fcce266e4d9ea7b745f5e491b98a2bbc377b3b95cc60a88a2c3b717ec0d138257de9895b99dd8fc968fdb7))
(br 181
(pk 8 34 0x32bcacb4e2df67ba3d70c1e5baca2dade6412622b3aa28e5b993b8f65e59e728f145957fa7b263772dceb2aadb96c371bbcc1f962665e78267e6ebc8fdade444360dd270396eb2647f0ad2e3b22c67c479a38bf06c26aa5b8b47e17a15f4845a3f4e30fd54860b41b62235002da659bad39d06c16eefddd44363376cc8be2aed2ee9368efd322d47376ccee3d0c8544367b696602f2a07413d536ce609d5dd39cbcb619d939b752f8a027374b8e667c8332f33e7824cf6bd3cf23773a2a2ce72ad6f04bbd2f756529e760fecd2bc63390e04371e82dfba796d4a9bbcc3f331348645cbd4f74e1)
(br 187
(pk 9 28 0xaae750cf63a14991d09ee94ad1395f4e5b099b63174d3c92a565a564abed8a53d152484cb77055ed74e21ea1bf677557ef4c962ec2f0995d15b4ec939e099a78a3b3133af86761a2a88546d3a951fbcaab9c648624abd064b60623a561784cdb311d75d39ecee6e758b0e916f579dc9a3aea64be135861c9bc919c4c33163b99da4d753cec3bb7ce9ef2df044864584c7663ce2ccc810d99926b6966db35f3c33ce34b177a25c93d9dc93d426efa51246f4a218be743553dcf141c6d17c1d4ad395c888544d131b7a8ec92db1b7a4130f50c7da6e8b33b9ceffe07966371fa2d4fc750cefcc500956dad7779f686aaa959ed0bc2bb9d4d5b486856553dbe99dd02cf18af888e115dedcd737057ab1115cf2c455475b502c21a97d226d9ecc46e393bc902f92d76110c6ee6635e7375133d39cc49a748998f143f7729f5f8760fdd75d22b2693c97495fb107af8655d06dafc9457398a5426f34a1cba4fa5b52aedcefcc936669c1e1790cc78b0ca55974314d4863292817b9783aee45bd9247a6db9f1cd221abf4aa9e0f33)
(br 199
(br 133
(pk 7 20 0x1fa471c0f3fff256ce1a43ed31d9158826ae8c876c30ab083b148a4710c61b117db630cba2fb39c33f192e53b07d7e18d7ee995fa44768af663b2a861b606b4b711c65ef59e155f33a020f64f3e8ecf63aee6322b6cb710c7615752911931329ee94625f1ed7d5296a32f518a4e65c318b6c3289cfb55f98c53ae1dd)
(pk 9 29 0xaf651f876ab5d5e979b691268e92fa5b3376a9bb9ef25b7492f2dcecaa939ecdb0f1d2131463f49e897e38cd94e99725ec4211ae131475396fae749c7dd6f0ef3cf6da6063bd98eb2cdd978f4654b377c877a4e7369d94a9a45e79d32e2db1df9932cd733b1599b6211d97dfed232ab84c3b9d32a5e19ea131dc66cc23beb6f175226706ecf50e941eafdb632db588be3a323f64f6221aa946e33ba909275b83fa43ee5a56a922e7553ed2bf5f74a547717194a2fb2cdb73c541aa9f41d158b6301edac45fa3b3c632e67c2b17ccf66f2431395473315ba60502b10c15376af464e93a64ec28b52886378a272917a43945fa8e97b62b2b84be071cb6fdaf21af52748cc19d24532d3199899674cbc817599a6156142e33510f60ea9272e50185585c569117457a8b11c64431ba0dd34d45f6194ab71ae427da3d31269c9068ac2a3a9a98642ebe7e36c4e54d4579176b94aea531191cb2859a4f14ff4d70c74e99d5b61d135f37716332bd7e512953433c3186d7ff36f5b20d45889a48ebf91d9bf1fb08c3157957b5cf4a5202bdbc96a3b6a89c76e2b10e28c29ad38bfb7db4af795140a2d2f75236a5aabdc9))
(pk 9 35 0x28665373a71d655f87ee959cb07a9e13ca7bf69d384335b866d3b092cb65aa2759599a42ef9ee833a7bd95fa48fcfb5d584938953fc63b06dbf57bc94b965f86a85c93b7875a43d45e90a8fdb9edd3db6892cb6332884473a430ce2c0fffcdb55529a5cfd21fa9798e8fac4765b29e6492426509b4f0cabd067e1e040f4e58fe4e3abd84b73d0f25775c1f65d3c0b04e4f5f9247a43188c5876431619b6e1bbd2a217b458752b763c932b5bc7e7159da44b38cd2970fdb630c26656338aec9ed34b2a2a536d8e7a1fa9fd28b248ff3e8fcb734e49945193642b5b7bbd34efa5025a4db453db12c879cd441c94d1db85b905ce9eae553cdb34d90f65cda8543a9b9e229ed28298b6321af95c2cc922e54e93b55fe0f57e653303c3354431c843afd64f766d71907de52acb2f88e6bc533eca3ee19969e444b50a8c3ea59df88462d204d27a7f351d44c6694e72e30fbc62db7396cff3339c58f567ba67ba8ca0cf63f4bb9cdb1d8244319b1d0cc61d4d592271fd298c8e1d6d9dfd46da4b4876f6186be7b5107c50e9994f32e705a665f8b7350caeef2f)))))
(br 186
(br 134
(pk 8 30 0xef4ae9769d640158f4ee59553697d0e5b0451381c09c685665ea3eee2574aac9dc66a506d245e24e064b592bc0b4e82b36e856af51f7e6fcaea55942bf2311f9b6880ff61d987a5c4f67777a560757bed02b2aa40e9cca3d10cdad70a7536ce7555d852573a40f8ccb7d39d9249d358ff6d87a368ffc940b5da7359ec7ee2e6e97da9e8d1f6a81fa534b101f8dd2cf46b5d0e62678a48463ce612ac2f408b514a36290e0f596798ad9cc3b262ceb473a514283db21eb145a8e0ae2430eb09d056b28f8fcdb67e31d796065a9bf43d1c9755bb8eea798ac9d8be8a073eb9c76576fd4ae6620f0565979d4ea66e7311db3c293b99c147a35e337)
(br 214
(pk 9 25 0x3b73d07bfae25701e04bedd31c398f9cac8892b33319d924395cdba3b71ed57df1a277343902e4458181fc466a52d59e920da562f12e1587adba8e02dbb42759339c423a707db8d5fa9e5f1d87acb7447528ca4b4e3f476e1f5df92a8f2ca217dd14fd971db2c5aa57d25c1ef3b791f2aede7d7913594762ffdcf41e936ab759764ef1d73b18846466cb0d5c4c0cbdd39bae23fa38206fba0ae56c0d473ba353535b9e3f475f73ffce31e8bd51ccadd593fccadd498a04c58abd3b2dde3bea1dab8372f127a4927e22a6acb6bf5bb1fb7bc3f85dce6d8ef2731b39fa409ee5fd4eac61fc90a5f7086469e3f535892f1fbed3a9d327892f3315dcbccb98323ae9978243d62e2676ec3955f54759796a89c2f3ed3bba59e332daceed116a25b6e0dbee576ed0ac1e0387b543a3d498fb895c8f9368909d1154e6dc8fcb866a5fb91f0db7702046bb30317895c0b3a555edaaba47c0fda9f48bc9bfc4247d6a49691bb219f4b57ff10ee1c4d7f9991f77b8c0f57633349f4434597d5634a2739f564ee3b8c4346cba94da83c9a07c6a8f3b3)
(br 194
(pk 9 31 0xeeaf19aaa15b8bf4d60084c8195da74ac7ad707dd942814cc47dd7145368438cd787592fb1be830b5fbc595fa0605970cb184fc9b7b9311cf63f6e9b6cf52a1dcd648b16776bbedc55f2b2bb596ba2ced245598e35804ee81578f6a87a2fe305015b50e2397cdb652af398c6de1ffc6d191db7628b62380baca2c945eb3954a873f6aca0c3573519234eed773a0cdb194390877011eb740600e036b7a1dfb40b9203a1f112ab9d64647e5b6ea4f3028ec5f41e31768888d6e9950e0f160399abc2dc3b74c7ce36c5596ba5c7eaae945b9a4a3e039e9279dc66ab1b5d21a82b3d4a8b53dcd25ba871f8ec0eaf842be56dda3e84e008edc7ea9d2540956a395dc50adf61b69fa88e0b8d3b9b63f6eb9a1dc306b4f06b9e5fc253cf403b6f88b8b5cc2773f50e76e633168780f2ffeb10fd0e433a8db83d50447eeab13295bf604fee6de15956faf51c6302d392e02e30384c64668b38c0becaea56d7310bd2e21fdd2af59ed38b5ac0577617f698e5daf67724b)
(br 159
(pk 8 22 0x19cb270441b07ea23423ae5a8eb86e4d77da61daacabb3ad4e124226dfa98836d6575664b321aea77905219d417ec0a2cc43337354751cae7ef5445715dd4121abedd2b3a828060f0fe91428af3b1f1cfd7ca8e3947e87d4e0533e566b8563083bc95d153bcf525fea941564c426b3d7a1860de55e0da8e3958192cfd0a133b96cd681814d6fdda8ab393c2c441cb09d9e92f25a919ecea9253fc624f663d1a96d47ef22192d0e1781cae0ba7)
(br 234
(pk 9 29 0x374be750c8136633679f69bbeefd29efd19ee96664cfdf27b0cc58fb57cdba04430720788b31d83a56179030a5e5cc88e9c73f4a4e7b6ed138b74d6a7f787537077efd8445e5af58052ffa6dd02074955e005d453c1dc4cb33679b7736b024af086336b73fdd8ac1e41fa93426cf0042f733ed16aadeb3c0c6d588b8a9f7284e48bf423a707649664472c13d7a59f92e45226b14beb922fd40c65b5b4f5f813b93daa7e865aa9f4012f83b59ae8881ffba139c6563d32957a8bfe4fdfb1d888d98d7de4ae15a88003ae958e988f4725f40839b8646e66550cdadf78b8d1883edd0f2ac1a15b1131afa0baca9524a5339b852e2cf2ba00b4efb6baef0996c5cb3a5c434901d34039b84d65edc57ffa293f40e6b51f5d087de190e5fb2dd983603fdc7b37c5f0bd16abf7db2cdbabd02a549072220959b4ee2ef87)
(pk 9 33 0xfd0733e10010f88ac7a3f7bd6d5de0dd99faef573f604ef6a967ae4507d56560d4b3b93451da56c6f8748600ad6661372b8f502112cc00c2b2cdb78f413d9d1476d77dcdd570b4f35e3d2b9ba15dc90e3fc1d56039260e4a92058cac8f4ce8ad7aa1df79945f8b124db83c39fb1394fdd1b8fd07e207d5ca26784fd1a925af24c082637459ed2745c2814873edeafeb8a222bc1c364959451e7f5061a8252e39517795c146f8cc3167dc6e92ef596ba4ae2f6abcee0386c0d9995606567782d1c206563b6ef5f4e35e0c6ed3c2b007c20b4087429a784e42fe4006ade79871ed856559111dbeea3e0617a07d5d2557a05473581e6b29fba002c0dd4b5d40f4a4a617d579b719694338b070999632838f4ae814bc93f79ba426377e2243c5843cc87d7428ca6dc65adea545a8e039db0a563b144bf1af8889272c87dac07c23d3703ec2558bd51c0fcbe492f03f1517f6492fa271ba56af36e0042653d2b579b7c7442ac014909b030501d963f2fabf45492f4ee8d83df6a2c0244502a3f124bca3615ad4f5))))))
(br 194
(br 120
(pk 6 19 0x2c8dbb92bb2948564d26505d0e89cbe2a4e5206c62052b2ba4f80529b90dbac805c54fb248d8f91faf772aae514e7275cb96b)
(br 118
(pk 8 24 0x6dcc97d8ddc770455dae56547ce4ee42aee810797202e65494e99ac1147c8d6a3e814941135eecc74316f10e765ce3529946696f04524e98ee2a8f98e5c5e1d958ca471067a3204d4db2dccaafc1ec6c417d92022fffcdd2ca2ddc65250ec63d31e604b19f4e9b869224bba86db4ac7de6497336d91dc6d9db28096de715c41f3e682a1ccbba62368c61cdb738cdcd4347cf71123e40dde4b17a928aaf41100b80766a482472925c02cb25b6b45e528d4b9a1d805255966ac9b5e822008ab7c3a4b765e74c9223a44ca6d2f9b6775c805ce9f5af)
(br 92
(pk 7 25 0x6d748551395d9ae192f03a9ebef2a52e5d28fbecdacd2a886150744f14b6749d84387086a1a1c1eb2db3a5ddce0ec0380b1be8fa344332404b921b1bfae867a801b5d327b75573b1be89d65d4ae5f83173d287e6438532d273b8fdf66da297d941503913a1dd23f979f423f5043b25fb5d2bf59418e9c9488b34da7d178f6ecb246533)
(br 111
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 105
(pk 6 25 0xeb34474056fb765ae53ea95f68b34816be0acf04954cc5b5545419a4659ee770cfa8b6d22d3ce9907ae9725cec8be675dd)
(pk 9 32 0x6511d88a9e19007fa7da097356d74a029736ea78fb0f8c36ed6f3ed07f1a954faecaedc9b4cfd74b754a83438c9a627864546ecceb8da5f3b0ea9e3f7d97c0b44e2eca7d7680b6f2da1d06156b98ccb76bf2a97da63432c640c76db0d357e328fba8df8dfd1f8fb0edaaf53f194f0f8cb2282efb52b746a5ae6db8ae565798da724c60f52b86ff7d9b666146fa078cdb19cf39d24fae2b658165b6b9b669197d99434cfaab8c4f6ef32a8db1686368ce2dde051271da0c1e0302c6415c37396c3e74c91d249f9940499496d0cee98ea9bb9a871adeda6d9727e69054bdae10f4a042a36e1dba7d7541b9d26943f6f4f30ec579305c57f2ffb31d0c1b70e6524e6ae0703e5d9b4cda1c5bb8dd8be3bc9959fe49e206727fecd739f4476ec97b2b4e99b24db1dea9d3cc6d6595876863fe361f1867167fa8df078239e321a635bb3b24b1cb8a1d1bee9f546b4cf4e5066c6b9a99a7493dc99a50e7d404ca7feef1a0d4add194c8fb54c6666350c84a1c591a7646cb8652e3b91ea74ebb1ce5e922f0569dd259ee6e71764b194cc2fd72bb25)))))))
(br 134
(pk 8 32 0x19c66e77383cd07c5992eab9fb167ee8bc828162c699f95fa5633738f4cfd23ad9372c98b2c668b6333b766b79aa45f78cab23af23b458dd0eef66ab81be26de0e74a1c7616af9943c4bd899cd3d71245400b6aef4054a92886c696075e5bb001222fba4addf260df4a2f8cbe2fe699c2a33c59f764373b39f10eba9a69e1da2c5af2cd1d38de9bab342a5b45b5de4e1c154b770cf7209f145ea4a57258edceb20a836bbab6909e2e938ccc55f81c470534ba41ea7a1cfae2d74291f886e777aa80fc7723a314924d9e6592f91a76285f577739c59965ef26b4d)
(br 185
(pk 6 24 0x1b6815b0350c1c7a32eab91b85bc5ccc643222b35577b3414a692b294874e30757efb591936b6a5301e1c6e92e60a43ee88605653f604ebc407b30d8e5)
(br 224
(br 86
(pk 7 26 0x2e42a8749543596e94cc69ae623b5dc302c43298bcc61d6926c973ba8ca34698f9b514876aa1ea1893ec8a617ee865cd8ca62fc81acb197954dce910fbc8d29b6954b983198c774a79a6b)
(br 113
(pk 7 18 0x3f47a7741a4943ea468a907888164a3bf7a07e04cb1de0d2c92ae207c4cb35a4a3ba4b9a4b0784be90fac9c4fada64fd596d4ae6b2f98899a81e72baa35aef54d06cb0715f83f485fd11a6c4078a81582b8a86038795d64cad74299798d16e9ef)
(br 95
(pk 9 31 0x7cbd35b5ab25744571f3a6089ed4d6abb24f7ea04d6154941b2e4420a13c5f9b5fdacd515540836b265494594c8f8abb8e9e789bae23e4d15ace2bbc65332a49edea07ac9e855fb78d495909e37100994b7052b9ac1b77b34a65e8dac6089d31eac9aca65a24b8d5f98faa86cd458f4433f5b467ef00764ef5889ad61ea9c0435d27052b83c1f2cab591b96e6686cda13c966bfb8ee0f6ba815125a05613c3ea591581aed6e580eaee22b796e1ca0a3bac86d430805ade8099c9ab2dad056d2ce681b6b1b5643d2fdc41ffa40b8aa8fcdb4531492bb1ae45fbf5d4e9b3cd75fa7a36a598d278efcb17e670566b6b4b77ea69acbd33ceeaed1502fd1eba99cd60dc94533177ab9359dccee28b4925baa34278dd804160f4fb2f754a4b7057e84f35ac99c1b66fdd0305a97c690377a47e4b9d64daef3491f5310c8de66b339d3b3)
(pk 8 28 0x1dc7a6910cc5cc08cbd65de8e20a5afd427493bdf4c0cfb2f0ef1f3a6d759d9149b525f1fc647cc56666a8b2fb1a4aca98278d23daecb26ee633298dbc5572ef17e2c3657052fa3be36700b97a4e577ddfa558de0c070c9dd4daecf4936d65cc3d09335454bcb3de36a2229f7a2da371a595588a8b5d0d4cafd6d400bee6b1fa1c141e6d66b8ae4278dd34696b9f5cdae94cca7734ddfd5d38ce977198247e42e6efb24a6b1fc398f99f4c6b665ee81f0595dc40f63cd07d4de92dbedba8fa942ad702e288dc766636518c58e92dc3ea52bb8bed0edd3a4be2fd5f96c0b0745f521c075f459f79a6377530e35fa6b3494f59245a18be29e68cccdfd3f718ea03516eabd93a9679b18bd317e88775717797f7894fdcc61b6dff))))
(br 169
(pk 7 25 0xddde8319458cc2ddd29835fb05bbbafc3320d96be59ee8f42b443b23bec9c272e5653945377a2c5f9ac12876e8b5fae2290dfee02d64d8d9684efb8b5fada17965d4af8d4277ddfad301c6e3be3495987aa67500acec1da0fa8eabcd6115e5c9453236cd8e8619ec99a63bda86d2eaa5a9)
(br 179
(pk 5 16 0x493146d5bec90d24218b312038d6674dad45c3e577b53ac1d9397a5dbb24bfa6b)
(br 198
(pk 2 1 0x32507)
(br 86
(pk 3 4 0xdb5934d4328dfcf)
(br 159
(pk 7 15 0x12e4e0ee0d4c5f83e28fe84abc350502bab594d72c7ec632e70d813c72c50ec8e75fb964f88bfb7876af7d3bdaec83258ea2bec7ee39642e873a8162011cbfe0e59367a494d6a426f97e3b8d57)
(pk 9 24 0x3189e966b36dcd81b3c1b19da72c9a6357ffe05148962fec998ebf222005dc0dd0c8a0e3b3208a1c815851982c15726b5257e430a5cc076593407ceebf978a183a5f81880e32babb044fa07f93ff8d18e0c29222e62f0a6967e9ba1f8d2f878fbcbb21b645f4bb8fdf6dd2996a50e622185fde528bf7dc1e812b9110c886537363496780da941c5f9aca5698231a3b9f70324900a8636e4b3731b5d26abc76a56b6b54357037f7b2651fd03d490732fed5fb5d29bb9f743134a75e0f979cec9d235ae97876d333934a1ff81bd749ca35d4b389f5ae9ace997e343c0382c768b8e50ec5eefda9cc771d1d8eed201725e9b64d0e088c84bef4651110c3b4bf3c07e4dfa32f7964cf40099e4a2f8aedd7484f0f85ee2fd078dd4310cbd202749db9a4b1bee4c7a536ec55f1075f528fc6e405f78b490fd9409dd0d9ae97e4a5b7005c02b32c63e92fb741c77c6a572f6bc94978ec078302e59965e9c8df6dc1bec021fb6c9fdcaffb76ba6ec4f815b9377076dd05b26fd1bd903d84f56f17a45846bb0f46eb5e568b92805d9edda056e26b469ae8e53a6e97d6a41d53cb27d20a749da2e5e092bb8917f68739f930fc74125735bf5f6e3aeac9ffba1ca05ddd7e5937dc3ce26599452d48bd63a1f5))))))))))))))
(br 169
(br 174
(br 155
(pk 9 29 0x2cca7eb9f85e84f26c969c95afcb36d924ec6d32c1988fbf13ef2a2f34ea7bd8f637d122ba84cca1fd9871b37741c9310d8779eb23f8789705a57183398e29b6823b83989f8cfc4de1fa6a0ac7a3bd24b1efc5a833d98ac9bf0324acf5c81767cac651d9a70135d79208675254a84d6c90566472cc7a136bb6c15cf35c67d41dff2cb3e331994ee4d174c31ea44c6cecf9588221d9ddf269ca56078fbc19cb4740e00a16a216a4f2a5583641ba80c9acfc604e8d6bedc76ce57902d8198dd59d26a6316f05bc0ec44dc9510e1642e897e4196fde90b06c762d153af7964c8ac5b92b8d1106a93bd85b9695653c37c4920724e075b989b68a3b1d49a9d5ec0dc2c776b8f4436e81cc4e98543965442c014d0deea4d42f8bfe10777e6da6fb9377acb314aa5c76691ea9eeac0ceecf6361af)
(pk 9 30 0xdddd45041e831fadcca45a8a45ce9ab3451c4ccf65bb5cca9741a2bc9a59c76338664809e8a569510b2c8b84b307422696734c474b90c3a33643a0322f3a0ccb24acd0447f217bfcec92657ff524843c3166fc93ccf22755b1ff25e4b526abc83179eda3a8a213b9a54a9775658fd06cf33cec1220d9b38f306c9fee23f89c0328f39262db4b6ae490ce2d5e9541b2c76fe24bfa2d2a8a576583c8b05f30f72588ddd9a296aef42a9595ce79e591ce29352ee7348c9055f65dee16fc862cb3eb9dc15738b39ad8afd4cf3fd9c47711ba5de474cf741fbcc901ded9e5b39d950c93cc41e2645309d73d888dc5d986484f0271fba923e5a67e060e9ba4f909906cc4339c76ea95988dd9db4666de30b7dd3bd606a19dc6365d709060cca3f1447e4452ae26759fb33631d9ee9e1de2b2d068b622afd27738ec3b457399cfe0d57b2d9eea6e7dc1317139))
(br 216
(br 198
(pk 0 0 0x0)
(br 214
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 180
(br 206
(pk 7 28 0x2f9de825de8a3abf052a8ae704ba8cbb9b7b96d71abc09cf6e26b6ebedcc433192abea68b388ef710bcdefbaf82aee6eeba322c9afc501f1a4a758ebd917d4b3fb2536494b6e09670b95f45bedbb14ceb3b11dc5fc724b92998a44d2832d8cd2a923dacaf9e89232191a98c27ab99894c3d1797cdabab5d3db38157367b387)
(pk 9 33 0xb283438dab2268862f19dbe7387b64d5cb38c760cedf973c8d4a8a0dfda6f2cbda0a946ff7a0173da0ed732936a2dcdf68771205c5e8bdbaee0dbdaa0221438edbb0aa5e13cb783b6fa2c769717ec64d08aec9a5bc671ae4c33494b26f74c9486ee5d251572e60171ca1aa4a04e4d415801511da34de74dc9d98e749cc5affe1936d8e1ce984a4cad85ee373a29b7ade63b239d16d7796d3bab876a90e4316d17f6129368078c1e63723bc7c3d154b79d346b5d7c08913c932b1d3cc74311754cc8bba47d72a56a345fb6b52dee4d2535eb6f672a39bfc444f566637741cab036ba957aa5687b64c378dbb54d2cc7b05675f4c7d9d3d81c76e6dfb8c5df5933b81e88a95adad26c38a6a835ad14021aa2ea56b6ad749afd1bdd566fb97e22b2a8023a69775929fed7a40db575254225ea9836a1dba87ea337ed4abd42e889b5a5f81cc6fbc941121e8df3762a8fa5c36facb7bbf2a02e95a4075d64c8db30bdaeadf41b6a4d00222b6b07aea11d56e56b401594c1797a3bc6b4ea56f469f6adf31ed6acc57ef02d975e67))
(pk 0 0 0x0)))))
(br 180
(br 182
(pk 9 24 0x11390f15a2e4d7dc58860bd89947619821ab1764957d816e2fe22ee705bfd2e691dbedaef2ce3293173bbcb9d721becd9602eaa0b99b876aad31c62d2a53557357d0c8b86ec4769565abf50f192453328dd9716d749a9709e8351791d988388b331ba88ecc7e5ae864c64219c58f4ce40d5fb5d10d6754e2be26274593cb594a8869314aa73998795c53194920629a4bba0cd224f2ba2a69d7ac8a2fce3d59e32d7672864aa98d421b10bf5c877ab6acf41b58ee537567d91dd24c56c3277338aea645ed526cceb33fd37529b9cce2117493665b0ec502b44ad735359a7ab76dab3de99d63493ceb5e624d595994c8f8db4928075b239a44345b3c69f30bc7f1768273c6b931ff9d54ddc3b49299037f8867a5c973d75c6aced16ce339f78b1db6c672db11d64924df17318798d166207a996b423f3024f4c6036ba0d17aa1d338f5deef994daf2837fa2e9b0e198ea8667a78458d218ded7aefb6a77755905eb316755b16cc655e48d023e98df662cd5bd4ad1e964222bd1d43db56741701c5e07c3966db9fc9562af53dd)
(br 206
(br 151
(pk 7 17 0x338f66989e651eca66ee62df3d57f241db4c079269736e97fa85fea67c634cf69ca21656ad2516533167a56ff730bd8d6c671d96c0b4684f31168ca7a2194db4178d36736ede0a62a3aef36d9c3a64d26eadb99b5627511e3408e77a99dcd2b2da49397185ea4f19cda97a2f378fd34c5f7b49d5e40dde92b38a6da95b3)
(br 172
(pk 7 16 0x37493ba9994b3d4b32421c52027605f80d6e2ee31ef5d33c3aee67177caf837213220d2abec60d64bf497b22d3c5f858243baebc834595b99b8b98c9e8b6b3430cfecb3d5bb38b3ae54db5679278664229af9f78a6790d4f3120ceb640e7a2facf9dd)
(br 207
(pk 8 30 0x18a2f3ca782ab264acdbb944e1a8c98babe9befb1b96775f6ef2ce679975116bedd6bad6f77c295cbcb88dc64cc327619315b0b2662ecd331413a90e79de48772eb8bad451759306ba9a6a1b9c67dd7d8dcda329be17b64b69262f29511d4c5935f3b8eddf5cbca4bbd4aa36cc4aa6fa3e809034ad4cca8aa78ecf6920bd531948ecf10cb28d1785ec9759e4dc37eabe4914f77ec53b33ec80e0716510386a1caf29500dade40d960394d7c3b49e46d9bbd33e4b688d3d59d0ce9d4ea6d77ffc9ca7fa06b9522d58ef4f36c2f5292711d7c150b4046e3b03bbb9d22d5ae51b5a6ebb920974ff11e497366413217594175b6a6103ff59bbea50bcff8fa16336432ce752f92b67491ba17154302bbd162e0eb3dfe2f4b3d45d5f195999cb685a86e73333d8e3)
(pk 9 33 0x6633b6bbab93b82d5ea695a347a5b19c86afc470df3c3588ea6cb1b9b7c493cdd2119d8a9e651d8673aeab911cef14f66eba964de98cf1f174dbb6a656ad4c7633c688e13c3aa78ee29dc0526dc27bbc16ce65458b0ba7a458cf3c05881a98f58af866622e2efa0b98cd4d154f329efec45a998b9cee23885228ae2a7964c8a7f65b8b86f3abdc950c2faca0dd40ece05259341af916e782193738d79164210e29f7ff67058c5673cb667c96d1b57914c6482beafcdb71059f69a4da77671ddb757bbeef5cd1a93669505bfe41a950504c2e745f33c1604e530ed9cca6b2c98dda68583a2e194ac52289e3c9da186dddd4a53737f8139ad2557eb3246dcee659ff9e751435169159c2d920cffa0b04e3490cead6efaccaf536d01617f2d04a636e6ffe07197373bbeef524b6951d53d8e3))))
(br 198
(br 120
(pk 7 21 0x8b872a83e570e2de19a4f2aaf895ed51f089cd2ed6715c5c8fd900b8d7b2baf469bc8d7b4b788ac1dc3bed551619dd2fa2e6b732525fa4a33a99ed67d350c8d77252b91982a345f805d8cd6539514f93)
(pk 9 28 0x254e8b3541547d6f9d115c0419874c5657731f6a1e0cb7c430a0e8cdd77296f4ac1ded4769eab78764563a62a5be7a41b232c7cb919ebd57973cc0066fb3808c7d65172cb6b54ce23e7b721ead4b7655bcadec0d2536a865f83523e74aeb9ef906b93d867932b8cf4f19b9a6f87a372bb98cdd697150eca92b2fddf8d1732b7a78c07772652ee6db84a54f2bb6e75177311597ddf36f196c3b6514cad70f4005ce54546331ca8cdade6dca5df7d9b71eb768d7a622b4b7ac9963e0ab391f92ee338ed2a00ac394daba619771d345b98866775dc8b3071f4688df4e5bc677fe323f2b36baeefe78e9b9341580b85f8ee5b8d14d4162de859262e7dc05c82c41e369ac6a2df3164ef2b1a9c663494599836e377a1a9e0f4e828cdae5b45ee8681a33cac6a4324acea3e5f36cce7a33e357805c0d115bbb76a600715bb1d8ca5c13fca9e3ab2776749732c572906bbe54032de33a982a93c74c05cdaebabc676b2ab7684d464dfa5777c5d0458cd6da9d335204e8d02de2fc683483fb8cd165337798bfaf4d5d92e63ece59f2827dcea4a5463791d7dacc7c64d35add962b739a41a65497736bae3bf7e566f))
(br 102
(pk 0 0 0x0)
(br 118
(pk 8 25 0x6d42f189b55c9bc8f8346bdd7381b66569a63af3dad7a3fd642f47cc656d7a6d994eb09e543b2fa48cbedce8b8cc6ea18beda50f74f46bd9593481bd3257d64a5791592a19739e92bea2e6577417c949597675af6ba40c9adaf2606bd37517adaba61becc7fa1c87c67f1eb9d554336b746b0bee65484ec42a9710321973af5b50c8df1f164cbd656c0cefd93dd86dff895aef3fb9a83d7c15277db75ce32aa3d3290fcc5ba1a49b65417bbb2237654de0bd95af772a9ad64d22573bf1)
(br 200
(pk 7 27 0x13d657f182555cea5733766632fb4945a866d6e8c71b9e4974fa9fe92dd7345d76ba8325becc2f36b76a3f71925ec5f9d4de6ef39b7b12ccc6cf95315beaf6d6062fa29d353dcc436e98a5c3d43318e90347d64c6f5be625744d08a2d908b8e5516dd10dccca2ea5cc45e8dcae9116d56fc95af2b1d322b)
(br 194
(pk 8 36 0x10b793f9b57c8a0ecb9241832d82ae45b49dded5bbe95a5dade5bad009fe035dbb395045d9d12b776d83bd5957c82e2b53d2201b2d5648113fdb6282a178dce5281e7473e36d3b17dec5f5cac82b9c8667299f8cc87f19eb162fa0b17324892d23a80a95dd1a5b4ac1ee62577292e4cb9eb8c3a773d0ef5c5b2f8ed941ec936b6f1bd09c0e5f1d3283dd31c995e0900b9fd2547fae30b7a160f0ee7a5d1a3d3db56d74598f9ff9b78bf49620390caf0e31fb18c45afb3c7a93654a077319eafb2db9c1e7565331b5e443a185b2dcfb5fe8a0757a452b206aa332b886625f8bdd1293763e2a929cdb7115cc54b15eb9b6332578c1574ce6ae8db971b643b3)
(br 120
(pk 6 22 0xb9027c6ff73637dce3b599719326805d1a08ae342a9be9295d4a5bb35274cf689b2b7267dc22d7a31a4cb801494017002ef1ca7b50c11da9b7)
(pk 9 29 0x7b36a868f97cae8d1986dc953ec95ff32ca2e5513d4305713685fc3b6adbcae430c87f0d05218c6e54ae6da8ccb62bc924eef5d1b4219d53dce3fc9a9262ee6262b330cc3dbe2ca4c046e6d1b61ccaa195c13836d7c1bdb737d76ea2e4c64af5b5512e6f5be5b7fc39b4972ed2505f1a36c3719179dcc8fc9248a9ff0647ec9071645e2dd770db9236b10376a495b736de5f085dcaee700b81b8d168dcf10e6f4baa8babe8b451d23f226dc3194b9dba8b73b97d8bc3a921a0ccbeb94babe52a37dab2d483539464c14bfdce0d453d22d0c698df64c3ada18e0bdc995bae2923d06bb8cb5bea78bcef2decf02f3a8bb3c47638d05bb1635f0f7261c92ee8b70e877ef8db4d2633319abb87524d28f8cd4f6e8863d17ee59ed318f6a8d9715d0fce560bd2b1d67b9d92ca1d2514ca2e85bc7a59633bc5ce72b29f253746e92998ce5927b45716d0cc1cb7c7a92b2a53b9a90cb6fed4ae5be8a631a0e543d785ce597acc56f2317b1ea26a0d5b45d678bf5f50c8d1a7250516593a5bf22a568bf50dab8ff261d067b5bfe928cba69a1931b695c37c9712f92574d4f3b)))))))))
(br 160
(br 202
(pk 2 2 0x8b4913)
(br 218
(pk 5 23 0x20db596928b36dc40ea796e3345d436ed81b3d2555ea8599e0d3716b5cd713)
(br 179
(pk 1 0 0x1bf)
(br 116
(pk 5 22 0x36855142f3396a0f3dac0294b4eb96fc1b606fd6d51f217d5c4be352b3)
(pk 9 28 0x3c5319f9c538b11c21c532ca6d3ae4b5633a46b6a532d4472db9cc9156f87296cb57fc7c638dcf6d4b8a71703b16f2afc61d93dbedced3b3b3daeeffd16fd7e06e6a78cca9cc6f86b3daf4306932e6a7a2ea194d9ccf1bb035f2d51b2365d1f39eb9934915ea619da4742f2989594ccae2ef4b5750d8010cb1b5d7a5c056a9b19d1ec1bd4ea4716b16758ddfb68b78bbbc5b95ea7f66eca6469b8ca2dc5f6e6ef2dd88a6576345bf5962fc5afb92a7893d4ce8b331e4ce93b6a17517109e3b3145a2b566dbbc6ebe57eb9bc065b4b545efc5aef5c8bf4914f5efb0b4dde9a44b76d481a36ccc8245f8de576227b22cddaeb4ec6f2976bacc76a28306dbf31491048d069d14e56ce0eb3ca70a238a66e33f9216530da489765a2a5253a4b3cf6371bfa91b66454931051bc350a753fb6d287dea784696b7e1b172fb6e6316ea63342ceaf6b32ba9e8ba0d44141b19c65f529c238ed26098d5e23824b53a0d8d3a4f50a4ca3b57e623b4457f5971bdf60ebec76926545ea14e1b0022fcc8ce08d9bbd0e99d4c2175cf3aa4eb9f6ef64549d9e7b0a14e5f3dbed64a692d7a576b96b69f67538fbccf33b18cdcd436ba5d1a6f25)))))
(br 172
(pk 8 33 0x6b124fd655ee2a25b1966595061fefceb2a663b45310df170175f87e337b22f0b45a9e1a60dbbed66dc147e696fd2b0e4a8fcce3b36cc4ae8d87abc7a4d53d2572cf3bca544dff1205c67c0c3f298059bdaeaa767efd06af3db58bf36e7a6a9cf6929afbed3836d75f03fbc35a4ab219c937fb0ed16a22aaba55f75f2a8ab8b9c4a95c7605abd7d45f77fb2d17145f5b7786b93f62da54cfae6fd2a0d77bece72589c9819bae23f45c9a376b6b886c68aab4302f399dfdd738ec166b3d98cef8a7b22de49d76228d8ca3d6799daeea92be0debfde9ba873597f03579b96dbf4af9)
(br 155
(pk 0 0 0x0)
(br 188
(pk 7 22 0x1bf37adf4696c1aef07a9eafc0fdd590df170e935662f41b3dbb888ad72004766fd9db4299b5aecf06b1a5ca71bd0cea5a96ffedc32dad666ed73ed4a45eb7e8b3303cda122dbd98d55ae67f2607df0de771e99cda06c3a3edfa525a95)
(br 184
(pk 9 27 0x16ee4958f2da8b199bd1afb35c3c37c392b31a1cdeb7f71bf7b24a9e7b77fcae4136fccc02efb06d1116c33299dcf6872dfdd5402e92575ed2c99c26330a692daef7d8dc6ffee66088b7df43aa8b46fccd9cde3beb91b2a256cef68a9b514c9ae66db8822e71b8b7bbf72cd0cce3353c09fb0362a2d87bbdae2f0c86614e76e14f24ae2fc5e964ea42da391b56c33017bbde65885ec49fbfd9b52db124d3c3adf9b52e677d989ed0ed70f16c33672d37bbe956b2c8e4e6c44ca672b8fcb73da1fcabf6fd2a63c6b9cf45a2854e9b7e090c4de1a964dd5fa168b05ea59cadd16d4c8d2d18c11adec77324921927e76d1e4f66fae4943b76a92435c96d34e1213d646eddfb22d3c5345a9ed7634510b9d0c00bef8a767ee90ae48840bdaf9c538d9b80b8b3dabf0cd0d2adf998596bdd2da1d163953fbdb7)
(br 145
(pk 7 28 0x53530bd2b6b884d26f11ce704b640d0652d9a459ea7922677477921d49656fc720167dca88e2bd606097dc5aff658fcdf1603ecccf8bfd06ed302d2adf84cdd0cf5379b69157e8da2f4e0de6b7f836efb4e1be568dac85eb3739be33a91bb4e390decf78cfc4822102c3f3343)
(pk 9 31 0xeb194dcdf692cb074deabf52aafdbf2b98a1c8a326f37f51d7db98e1dfa094ab895d9645fee485f9699cb91b5140e8b494aa0bec12b26f16d9916365990dccdaa9966efb7e974a966dae2ea6dbfd9e21b9d0c924d6245eab58d38aedaafdf6aad6fd31d9886e66d8db4385832d642b374a5159e1308e436bbab998ee8b3191bc3b759e333acb9c218b7a36dd168b382b7d0bb5d5fbec5b96da938c6656b937d9cca49def54112417b5730b6346bdd1cd8ecc6cc76f9b925963b73b9a4eb6598dcb61357e3682d1b50dccafc4a1943059ba395fa2bd4ab7e076d8fb92939b6493799dcd1b87f2008b2c47491db37548b3ceacb5b6d37eea21d0c5ae6d61910f7467531faa8d3368fcaefd34b7e2d7da36778777b25286132db1b9a1cc7bd4f0de14d726f46a54c7bf7322adb6b6cc534573197daa8fd271bc9429d9b6c2d45a9c2e4cd9eb8ddb34167b182d93153d0e1e22f31af194c3b7d94faa835145c91b5256c8a7e06cdbc4599bddc37b139))))))))))
(br 161
(br 171
(pk 9 33 0x36fb309529fdf67b49de502c20d6b8c732af32b9d15c996a5ca375df68b52822ef41a196641cbe6199df6a549c76c28bea4b6780ec44bb567d7536de55ed3b3caddf09f58e76acdbeb598d4108116773d9835df313fbaf13ac54eb531e43f6dff02d95a7b4c310a2855f632aa3d9e83692ba9dd1f01e0c0b658de5f417656a6b6f576dd8edab759ed0be7fd4db599dc3ee331456de42a2455132038cb281a7af38e1edae4e1d5accf36bd4eb6fbce38d4ee639398cbf31d531a9e1228963f32ffa0cce56de64efb1c97ab30a4b0b4582bd658240b10b5ffd9e32c6c5fc1fe341aa896feeb0cb651ae0c1c818ecfe02f4ea3bcb3ddee3b8d7c91ff060df04876650f7fd84167fe780f4554ff1dd98faead5a36675c8ca352bc60d47fe25107fb71ec76ea3281553b9b43453149d54acf3affb88f4a6c2b933cb87e136333b1d272ddf6eff2539d64be3726fb1085fb177c32da13598fe0d4bbbeff5330c7a5f36c49c364a2d9)
(br 141
(pk 2 1 0x4599)
(br 119
(pk 5 17 0xdb59389d88e0aef2d96a8dae40e2199d4738aaa2af84c9a3f)
(br 181
(pk 5 19 0x35b1ce1879bc1f108358ccb0e1db1b6c26a20cbdd3d14334a75aca9886f2aa39)
(br 177
(pk 8 32 0x6909e3794d34c31082462cedbc6929a1714df59e65eb3bc5363b4bca8b563fe2299e98ddc5375c4895f594cdb1ec047f67898126276e71b61a5b685d93d015ca1a987ad7dc5c300c76e7ea3204b197cb544e37b6f47dd4dbb23fa1e4e0cc38a819978db3ad032f8cb26219a58d2b671871822210ab8ae4d265198d09865361c63cbcfc53d99fe6314897398b68638df554744e97ba995c37f8edce939ed17acda3d1dcc9fca655e2150d0db979b47ecb07d559e7f450698aceb90ee2afc64f6a3bc8ecc7b31f8541a3d1b75dd59e8110cb38a7f0710ec429db7ec24ee26309325f616d01f3c7e5cb10aa5eeb7d84ceafe7b36d6c976586a93a8ef2894bdd4ca6bba9257d109db56218ff87c6338a867edce8b4f)
(pk 8 26 0x310868b126d31ad98ebe19eaf5a9e2fadc6d3f00f55ab7fa44c54f63fd8da59e301293cbd4f03baea99224ca2196e8a0df1f97db649451d83789df2594d5453995aee1f207052c44937f130c9437b4d1b579c71cb741a88e1c93f01c23b5dc23d6b8550b04b8835017c437f90175463bf04a8e0718e250eb94ee49559c67616ba6d86f3f51556fe9e33837e16fd54d346cc34d2981cb721af81dcdf24ef86934becf17f8a9e5307c92cb0aae4b7756ba5f570aa76fc0dc730b384c96f601e9e923f8a0a709b275ef7f))))))
(br 159
(br 171
(br 115
(pk 8 29 0x513bb5ccf6b9d1fb278ba97a29a1d51393ff86b94fa0e8b551343e6bf5853b0c67f581cc81f036898ebe61a2d5424eb1f8d40d4355fe479efc383ac33b00f44d39e4347424f6e89c767a06bff64091da522d550d4d63f8a037ffa22d39ad5e0d47812024750e966b5799a8bdc2a3a4a5fb2b495f54ba6884a67fbda1765f186cffaaa522d6788f8c069fc2c41ff30ebac8b4ef1467ff8a92ecf1d1755e7da763b855150b3d23c7ec30a54d5be96b263b67a5cf3d4bacd62d42de9f7d5c7fb6a629a823941729885163b3b8ca2f1)
(br 118
(pk 7 22 0x682aab1a1dbb07d29578b5b5598e283670161ecc9aaac66f4b8f7097c30c136b0e32ddb9d8d9c4746c0d9717bd64bc94529d578f40e856e28759a3fdf1c5df0da9c389bdba8366b2aa3d0694e20cb21a85713be109aa95cc21a3f2ff5)
(pk 9 26 0x458ec1e7ab29d6583e65c5f5a0c3d6de89d96e751e90e96fdf1e4eb6f3af3a8609e232a687516ea1de2ee748eb9cb7638fc1c0fba5441a8f14e3f2dc2a055107c9b85c51714a28b8f833f5d1213a4e9b93a59c3b4316f449a3d108273ca191c3a47c0fc3b88fd978e718f11c4d74ccb071351f46b59865cf588d3a8f17e5385475e227d30cd629dc4ee82a53ac0687388a9c40f1e5cd7b3d98148e96e76c747cc21eb310d918fd7546bf5b12941ca5783bb94af6a526b3db98bd33fd27012779a8bb175061d070c8a53d3a6a76e44ad21782ddb9ccfef5b7bb857a58a1d65c233cfa8355092fb5bd0b8ca0a5ec8577fd967145063bc265450a5c89ae54a6b554799c240d856d3bc8a567570cd781ea207abc2e037854ad6f7919c24676f0355e5cc1f7c67550a3fc341e574945ac74a51fc99e9898754a428bd233f0a176de8a825f11a67cf4a7a505fa8b9ff468ae5d84d1e3209ece0ad6f19f5ed99d20a67f9750d47ec2538efa684cff77750c96ec4554261a1d7d0359c0e658720cc237984366b19c731f3d4769c1ca7da1a06ebc37eb79d4eb841a279857267cacb42d047d317d45898e2609d981a96eff5e3)))
(br 173
(br 115
(pk 8 24 0x122212d8c8f71c263f612983624f54a702453c27493b4e5348f7cee57d93679d65fa3c53268bf3bba8e8ffaf70d5509c1b0b7c11da449783227213cb2884fff14ff454bb7621daab9045b1960c9da72986874a709c223b3c3b121d8a2b9ea6abb41a8e976ec4d1303e133b30a0cfdd62120dff2210c09d9e8a6429fec570269a33aeeb48a28683a265b620e7526acaa8ffeaaadbd1f42c9aae913dbb1164f33f763527565376959274d2e55b224ed227fd904e49d9eee32a4564ee2396c24ea9167a273a9d11d64b63b0891f01ffcba23ffc750b5784f44b5bddf315525d4cee42023258a7f86e3)
(br 121
(pk 8 23 0x411fa741eaa2bd7b8665576639eb6f3111d7c2ac0c14af072983441b2fb99522c63f6cb38bea67e849662907c9ce1453324ac93c68c43437eec76e46f39673c4d2fa2e315ec99dec79d2c94f6f025cec62fa6ac9b6f3f4f59eef95d0b838a6dbdfec704ac91f082fc069d5346cde92994ab14dce62cfc26fe296ad38c47718f68215aa640d120917eb28dac996ac6cf3ae736b15a74b0eb3d04a68d94e299902f06a35819b72af7e6ff3e5c4777fac89224659c893ab260702ace8f94c2f03a28e56564dc9c136a14fc9bcb76aa890acacc2f3ce239063629cb96a4ad2f8ce4ee403998db3)
(pk 9 29 0x672cd05ceaf727fadfebb861540409c1f4577c13d661cb4b817c813d2239156c74c3565222cb3b9c1a9596c32c26526a36775930d9bc9d6f6611502453ee9d2c8f666273a91ecce58648e5f53076ce3c8ad7a1982bb70294cbb0bcec2ccbf05159f6f37e29d967583453994547d5009aa8acb07dc0ba6fb6ffd25835276ff1c0a6fe0e79d6c40d137f90449d7c67eb6ec7ed75888820e2dc9c763fea5e4bb01ffb415d5e62eb1f83585649bc999dce325dbc84848c1ea588bfb4ab41a16e777dbb615a93097f6f029d87f45bf5b6f2eea882be80a2759b0ba4475ca2423ad85df392fb78eeedc6775e59d629fa3bf669132cbf8437f48ff1d060dabf0360eaf2cb6f8f32dd253965d2e70d790a706a16e7579f692cc5dfebff029facbb790a2f91a4bbb8c989c9a6e10edfc85fc282d7a8fcac3b54eab6613bdc95587ace92e9579c5744c15a256b2dc56f28080382e7191db39542e7e3)))
(br 202
(pk 0 0 0x0)
(br 174
(br 115
(pk 7 29 0x39b56de894b96c5da0c5f835d7c9dc3e8ef94d10a455f9e44c0757c2c72419bf2dabf42dffe4ec3f1cc4e1909a0a2cb606b564d271c8ed22eba70fc67ec1fa6b15938c50ee0e21451db778c3f7104bedc2a82e913e88ac8894b8c5a0fa543a09e19fe15761d9706c2f5edbb22f49c313635be463f3f73cc19e6c8697763453b33c4d8316ae2ba098aca299f8c5dd5)
(pk 9 29 0x71f23b6665738f5152eead7109b7056101c156e02b38783ef1b34107a5cdb856ba828860cd3ad9c36fcdb88e5a9a4b78b26f89af22e8cfbb3da8eaf35c84b539377b375c71ce0bd32203b899584128a5a884c3161a0a847c2d71082504773cc4c2957959a0806af11d96df98d93cb6a6354679891d0b8cb9a9d32715ec99f0465bb96927c44e9a51dcba4167328b6421db331152850c3fe125b8a31412ec092bf3eae30e4ce9a4cae70bd2b11c42c65ad984dc20db2fed22201f7e37f661d71e1b1a020a0d295a5652274c2270f6f4b8173c3f49dc4d2aa00b3867297c825c4652b6669cea2cf3ce5aa459e2a2082a15bfdb78341f64c4f417e22b6de5ab1a462f7a432292b67255a5c31d297ee52ad873663d32b6f42cf6fb71310a8c31bc3ccf131db4eb2d7755f))
(pk 9 34 0xde7e9954e09ed68578e94a8e929e9abf42c8a0e87229da4e57df96c95b2bbd0a98fae3ea29ff96d7af25f73a0aa988e568fb9e3daf6ed6f34b6b4df94e74d7e65998d026a70270b030dfbda8d9aca794a8e15f1c7685df751c1a13d06f23292a52cb37e30eb0dc7a837b3865674546a563a69c76d695de998ebf77a156124aef514a70521820cd6cb79c665ffb5bcd2d749fa9941f7110f1d562edc6bd39ffe35652967857c75f32e307cc343aab8f510cbd00131d5f8de5fdfb896df6fd37f060d02967af31ff6bbd4b06faf71057d9568581d06a9df77eaabcb9c824b3296d063b19710d4949729dbb104a705439563ae3d4b31b3adc8bd531bf63a16838dc45f29b190c8729cc7061481c8d3255e732ced14b6d7620cb949bdbf36a29678d49ed0d495f2b8d30cb28fb6a64948abd337f6fb38a68d29cb9298cf8ccb8a5ab3cb6c021ad72d18e89ead7338342f13)))))
(br 171
(br 182
(pk 0 0 0x0)
(br 155
(br 118
(pk 7 24 0xab2b4f0e6f3c8487f37eba5a95107a481c5fa4aefaa8cc818f45eb6a2d2499400a950e0d9244b877f5ca5c5a3b9ff2564c4763a653ff7c17856acd2b5c8bdeb75c24947faf07a627717b061bd5f08e44ba2d3824379dfbe6d4fe1e61ab64c3585e673babb495fc0ded6929aa7b1e8bd6d544660f16d4eef)
(br 82
(pk 7 23 0x77d5ea3bab4e79873fb00b2f1c7f01e1cae2dc243d51ff6b4eff78ff048e5aea0ddf4a7e024d66f3daa2af593755be14a1d2907e1591a77cf037e98579fea769f1c6f51778ffa915c67c2ef825e9f58fb5a717a390d5b5a3f757a6b26b7c66a20dbbc5a63abc08ae7f0fc68b)
(br 70
(pk 5 21 0x7dbc8bd55048fc0e17675df4b8b502ea415ec8fc27c9ea3b43bbd1b3d83cceeb)
(br 115
(pk 8 28 0xfed336d0e94a4eaf35a045e8fe96cf3fe5c2804b44471c7f97eae268e95c5acf0884d2bff9b7e4a27662511d98ffe2e169c1235cef14929fe573bb3f1d1e9a1fd37c8cb0613cc33136cfcc7630b4bf4df0efd5e5b7356266b8bc6577ad320e1c63bbab98e5c1130cc5ed195ab43a16a2f2f4c1b1695c960be6fa5247e13d15cff4595c65bfc9d02975516b1c1bf060cd6e638d1545a7b231faa4e005ae2fda7258b427d61bc6d8fe6f0bcb5726e6a3fb16ba2e906f2af35b2dae86f510743b2aa86f61a687f2d58e9a8a21b26389afe7a591ee78c295abc353796ae4d253fbb85759e3a4aaa04c386aea5af6043d59d931fc4c4d1fa52c0cefe992fd7df)
(pk 8 32 0x26eb19d37c0eef4e99dd46f3f6a367fd920d16ac4785c2badcbb1ff9e5d33df58885299c2edb3fcffd23fccc0e571a92b3ffa60c7f01c7f83f4e784f2dcfa444aed3b93d5e94a67597a6ef8671d0736cfeeb8f0ac6d8790239618a63876176acdb210ef6faa759331cdef2ef7507e8a0f1e34d9c8fdad079d2297a61204927676217e77bc827be1bdfcce85d541ed5c3883876acfaa3a3c74290cdfc7ea20f796518fd46f7a6ea5295146d2ea386a0f55797792cd62d03945a4b79c35eb3002dad04852ef84da7ebc63d)))))
(pk 9 33 0x50f1c75a707cd780b9d450633d9713b0ec1c67e90b5861d8aaa50c8e9265de0efab29aec49621c0fffbed39c750132e932ac8c7e916ae45da56826da8b9d5514c59c874b2be310ef2cb1d95da716b3cabd2b292638c22ef4c665aab3bcb5ccaa2e745594925bbde6249d7f8cefa2fc3a5eb86e76b9d483cceca6163b99f5c346a5cd62f5aeabd2514b16852660ec36d392dfea28ae77496e570ce662c3a6697551501da1996346daf4c71f0cf4beefed0ccdf0c99e392c00a5c5f9ed77ab261519d1a39d2e2a08ae45f9395651aa19bc5e8396ae118c075799049b7b90a9ed3d986b21b35e4d9816abd53a08d49bc9ca6dcf6bbcd60d30c334336a2f28b6c81987eeb2eace92a48bd0798fc39bd066dcd692aca86da8c30ea2f269a86619addfd4ae4ac340d921b46cc32e62aaa60ee0da701b96a3b9da703968cf83c6e692a25106ccccf2f4676b4baafa61bfbe6398f43495805818b46b7b516628713)))
(br 141
(pk 0 0 0x0)
(br 145
(br 119
(pk 6 31 0xe31e6981dba0df2dabf41f5412da36959dd2742c2965837d7295fb40bbc728d59934ca1374834538fca6e6e71905)
(br 181
(pk 1 0 0xb3)
(br 117
(pk 7 32 0x25ef2493f11dfc2a44efc0b57b4e091fc09fb02dd4b2dbb8e6b16837f9ef883f6720471cf96b884d2671e9e455fc21848436d8b4e9e44d02fd187ad8d06cb1e9dc9adbc7f01b751215478fc3c932abe0e5facef663339dd4a4d658fdf7de3fad95c0e0d14ee6e719)
(br 143
(pk 5 18 0x33c3d1eaf4a8fde50b854126da95c572d73bbecb63bf5)
(br 121
(pk 6 21 0x31ce80fd5bf9b669a0d1e693e907f566d752a1e239b6b952a3f1b891eb295a5d0b8fe48673aa6810cf8ce57c822781d12e719)
(pk 9 37 0x26e11cabf3badc2695aaf94aa5c42cb048c2fe597736dc56133a2b80ca583c6fd42c5a813d84f0396dc5defb5994d7c20be35f3bf5613cc75f92ff28317e24ebfe57c6676b98ea84c539572c53556b8b4fb5ed17c4f7a677f930d6e2ff0cc6fa17f1ac84f06b8693bca25b609bd81c7a66dd5fb1555cfb4b749c27a0bae542efb57beeafcc351d64faffe70cea62a3eac84f14e97a4e0957e7b7d9b6d5bc81cd2d709b9c2b662f8a4c267f50abf87f2bf559a1693b86d75b3ac791eee3d33cce896de9a0ea573cfc3faf96c9a8f59a2788ab8f9878c80a46591e37add274d48ff84d5d9d7760856eee0a4e40dd1c05aba547db24ad5356913a5951c7596394a80caafb23fc9f8740b79c6febe13d020d039ec53b98cba6499eb25702c9781b3f87a4def8771cff97e103a4427afba974accb62dc0d0bfade07912be0b77f080f82d4d0158bfd4f581f93985dc7f9d4d16e610ef48bf77fac1a6703ca763d5c6812c9564ba47a772db1c9af6633ed6e7219c0dbedc7ce36f981e29e1fd6157d7d5246f06a05cc4ceb1ca4f10ebbedf96dcec653323f47d1))))))
(br 115
(br 135
(pk 0 0 0x0)
(br 195
(pk 0 0 0x0)
(br 192
(pk 0 0 0x0)
(br 198
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 184
(pk 0 0 0x0)
(br 186
(pk 7 30 0x44a69eaca95bb005622b7f6b03179dcae3f7dba86f528c4e4aefb1f836a3b5d495465e3e92f3c594b67bed5d95d5d3ca29375ccfc21377e5d1899545bb488ba21576571dacb095f152a92bec226fd53f7ce2f262ef9347a26febeb34ad2e6b55)
(br 119
(pk 5 20 0x23fa94d2214b2d7cb51d731d9b6b309935fae2091ca563f)
(pk 9 32 0x448728aea49aa507d0b02f8a1c4d4532bfd2aea41c5b6b23c750e85c0ed745fa526b496bcdb24f8c891cd3cd336efe23cc5df09e6b4396e974aafc1872ae659fbf56431acafc18c0ffc75c5650e62837f2dd7e5e1a9d6db86f42d5c832fd292ac57fd579ac4be8acb1a567735abdfa4d28abadf4b17a16f64c9ab329b3cd6af0d5fa95f7c979f90b8f4b8252b844bc452bb0a166943b7683678b7b2632a6d9341c9bcb7495df35dc26d9d31a3f7e1e8a40df2f3ae2af42e8bfaf9d65c12cbaa0efa6a55d52f4788f4d3fd066f0723e1701e944d871f9818fd8df0994dd4eb45ab32b6c178721485522859bd9ca87ea47fa69dc1f1fa3d4b8c4d2dc4d8f2bf85a171da1cdbdf85789b2fe16e9647d94894adb1cb191f6f9a7aaef927df8edcab2b8dea26b43d7afb98cf904190603b25caf29a201134bb2ca5f4a0d74e8935a1dc5aea89ae8658ff20e311f274b7c2497ab90b593ef85d3fe26b250dea569d2506dae8fcd6897104a8e979b63a53624944d794bd09c1b3781dd4e49128e1591e8741d1f15fd7c17e1d3b84f1fb5682b07d65120969e5ea9cc3df2acea5ac8faf5f4bb2ea80ffa95fb)))))))))
(br 119
(pk 5 14 0x1b6fd2a097f1dac8396721acc1a29c7ee91905)
(br 107
(pk 8 30 0xea57e6febc3c27876ddd740f0f8761b25354f6071fc2a43288369117a4b77d8e219459ced8ccec706d2221a4eea0f7f3581f5f843a5a03c2caa7e10c1f2a07b1c7a04978555e0da3c1f2ba16951db5d8eea720e935729542e13c0e3f51c2a95acd1a43e2be1551eb2fd6debe9788eaec86ef5b56146a565b74b5c263f0388588ff4a09a8f468f502aa5782091fa16a5755f6107fd852cb731905)
(br 173
(pk 8 37 0x19e06f1b393412ef95de475c32d994379d94f131e81e239b61078f27624301ba7839bf07c2c3b07bd80fae1d8abf84363aa31b3fe8dfb38c7bf7faf1fd84c7540f8263c703f7eb7cdb3281d0b3d8863b4ad1a9729e7ad7978c38daed398b7e97f789780feb01d6e571135ff6784f2dde5220f99cbfa0b578bfc2c740564be4e95ba936f1a167bea1d6137eb7310995efe1d3f849b607ee8ae1510cee4d07047eb0dbbea6448de0741338ea0d5e859ed55ae75e4c2a726386d99d4cde75d7bf4ab77bbfc41329e6307ed7d0229c1a8f057319)
(br 177
(br 101
(pk 0 0 0x0)
(br 125
(pk 6 28 0x3e091fceb09fd501592d2abb78946c5a133ba4f8d5cf6e2716da3c7ed71eaccca623a070519)
(br 155
(br 116
(pk 6 22 0x439f9bdaefee24bced80506f23fad6b2c3d6ed1b0a9ddaeb5c7e9631c3b5685a0cf6fb710f95f8f572d7496a77798d562f5fac716a3d9e81)
(pk 9 40 0xdbc96874141bfbee929ed6bd6adb51ff19bf0930c57e098fd78c3fed1fd947f08b396a8da34b3fd3939714cecdf9eb5caf7700195022827f598ed2b64218ecee12d2afe82ef3a77aac7f654ad66fd46a5dae2ab90ef65aebd37daabbceb872bb5c7e155cb8a547b9e46843c26919c6f2ac0b44e324f05f6f4cc3c5decf2bb5cb41a4765476e82b7527b33beddeaf1ec3a169598e4e4d596b854c6aee2fdea752f40495ff585275e109e04f52fd1fe32564336cc6ca0569dd1a3b416acfa2f52b1febcc32e53237a9c629a5884c367934438739355984f45ae2d797a043ebf82f4acfdc23b4a92b74abac8fe74d677b7efd40816ea65e42eee57e3a77093a46f5902cfe290de0faede4e1bd34617f21e30de7ed719c6fb32c9eb8e38c6e97534e7825ae157132c781237ece4d594116b0a554c4d6edde3f4aa073d1a0b240ffdc334ebfcf388f5062eda4fa654106a3b8c670933fbd1aee4b30b8d31a430f43fd921a54cf690499a9722940abb51c768d9786930dfc7f53871bf2194ff426e3808b97f048ef48a60944b86e26da5e832b12937a35bf976bb1))
(pk 8 22 0x12f31c1c53d54bc14d66db19d0344cf3c33cd1cf39e9587566e1b5dde8565c3daddd54134cab12771b86e96b8cf0100cf3063261857a8266957989effce187c14f4f2cc82d7a799c4f7fb5674bca0f19e45263130ae27eba107277d415984441996180ed20d40ec4826d8c344994a4aeafc29316b0159ca7b6cd7826275c66959d7813c4ec753484cec836746dfe62c6e695b86ca5521895efc32539065a0f85a97ae45ea37664bc4c154b53))))
(pk 8 42 0x437949d4a577f885ab5ca15a16091a788e50b88568257f2397144e2134d7269049d0aa240eb1e28dabde5654cc27ee920fd9ddae1f70673541a17e63d25639f712790f8f4b29ab90deae3f3cf13149ce90931ce44c299ca3d5e85b3d8e0e53e1cb614bfe3799c6b3974b77e4b546c59c28f4163a948fff495dc77212e44c1ff95287c3be153067f3d2138c0ebefcb3951b00babc036ea24eeef69e89cb57268594d0e629388609651fe4d33adf4bdbf16b1e8942fc8cecae23d3d96c26fb2554cc5aedb0b7cd78cc69be42641dc8850b3da9479c6aee23d37ece5b7d986d70a997a87a712963c571771ce9c6ced591e752a4aa3ddce2a60d6c83d32f982ea297a40e859c989dbfafa05dee7068a7731905)))))))))))))
(br 186
(br 98
(br 95
(br 165
(br 136
(pk 7 37 0x7d5ab93778cc64e3522cad70c1491cfb01f3405138c5279ff9e231551a69834fe37aec6a502c232689d9f6f85ac6a361147c12d898f08c988c4719c6f7a1cd2893d0fcd4ae88d627d46d1f637cb595872d22f927f53a9af25435e1a725ec8d3279310a4398ba62c352cf1b95d1f753ea36a50cad6e463e2b6d96f9b51764698e524f6ee732d59e6dae573559496377a77218e6a7b167)
(br 103
(pk 6 18 0x1aecbf74f5529f66031bbecfd94fa21a869111cccb3b95922e30cc2b8972a7b6885d1aca238ca9100c4797a4ab2a544e69ae557743edcb5ccace338cc91e665718b19cb3b9e9)
(br 191
(pk 8 31 0xff7384e57435a7f735659cfedae97cdfa1adaf11c6f4f631b9a5227746d4773511d138ccd336a56eaab6f8ca62721b86327e7d2e231ff8ce94e93eedf8714f3fc97b14f5f2ba1dd27b18c7b5d93d4ae2e6aaa3709b6c93667543c586d77a97a1d564a0469e8fa275290cc74304349a7aa8738d4736b5d6662e637026860032b027a4a5e31445f30bd4f453284cd6c2b3039fd13a567723ed2ce53cce5a98ba55476e6b7781d0d6835a72ac6695b9)
(pk 8 30 0x30b9b5cc646ccb71e932e1f98b561b939fdb12e58f3c8ae623ab98d9e576d8dce691a19ceccd253e4a2c8ac6e6ca109edfc27f09e0d459ed1e0a377ebcaaae54346c72fb74be9cec848d3f99959eb23b773577b5cf68f2ba94d2b3dd1ccd489984a7bba270bc6eb21334bed9c32c9596e999d2a78a1e119b8b75f6ab0547d9e6dae4928aca8da2d6502b30996a7b478e7abfcaee78dd4feaa0a39c9e2b3dae8f099fa726936c5d9edc544ce8b19ccc7fba9b633553ddbe439ed16a2e2397955e725665768aaab3349ce2c27b1b3dfab9218c6c8150fba73027b12df2fd4b15c5d4aef26331c9d7ceadb22d910162ce2fa270784f732192708ec61c7fb1d759993ce1afc91c58c8d3c8b6ed0ebf))))
(br 159
(pk 8 23 0x67745d94754e598fa79891b7b8f75a8f739377c98fa43dd886a4ceb86514d2c66221878bf250fe64f709b1a28e4b5ea34cac25b28c5eeb34685232896114e13d160f754ade649c6a9ac77e48d49c9e108dc2cf625730d781baef73181b4fc44a7826c821e12d77421f9374f6144af76cc938363ca7966d3a19bbd239a2023e465495f488ca2d841495d93dcd6aae975b7d06c5ae7b4783d6fa2c1464dd0c90d9482f7263a18d3a531f484ca531598a10cc414ca2ed6fc397221d99baffe215ffd5eb95c99dcb37d20d88aeca0d479c5eca264ffc6ea0f559201cfed7415beea0d7b8f757510986a148299dc4ca726e3f8eef76fdfa958ff7b9b873541e5be8ff20a4908696f63dee4c6b28a8be91905233667fd0c4532b5ccee8644391a1)
(br 155
(pk 9 31 0xc634f112fd7a792d660f8f48a1caeb93dc47f26d752f427039c99bf12e3fbf8190ae54dfe010989677ccddc5ab102f77cccae84e8dadf316dc1331127bf075c63846520b1dd0b521c88666210fbe6f181c79f9ae5bf2f46d72571cd08c692f2832ba7249e67b13dabd1b5ca2d64ceb7dee49b37f77ba47ee34953d0f54596146e5fd47b7438027efabb0fdf54b1f2515deb9040c7d3cfd5e95a89eddffee25beef6da2cce3e8e48616b1f5f8fac481130872210f7428ffe343b89f7a47fe345abcc5ee47887641fd0bf5ae9a6af5177a555dd4e96b3aa55bf779ac2f8d599190ba4ea1af77d5544a9c24f6ef313fcdef7078ae7f8def77b720f522be9cef9981bddfff4b24f313be2f4584c4359bf8837ba3c667b1cbbc12aa8b5984c7e0e579ac66aaa28303a85de0f09acff411d1a91be8db5c825d925fa3f40ad594039982f19b56b373521e5683dd6b254a0f55316d925c9f51ee62af03e108e04595aca39235edcdb0780e66ea2ddee77f09df64f68b0998aae78fb7b95d0b9ede5d542d75558883e1c5a98aa77543dc96f8b7dde6b43e3fd59a2d1384cf767aca94523dd9c9be3347a85dfba31593d9f5aec45668b0995ccedd45e937)
(pk 8 25 0x59b17341e9529226dc39ecfeef8cecf1dfa2c54a7f8f0d709b3371f9ac83b7c5ca2d09ad2b36d9e5a9679d0ca267d0fc867a86d919f45d8ca2a3cfecf51c6317b80fe6e4dae9b6b941a34151267553306fbad74167a5ea27b43b198b28a7ee9d2463377c4ce6e910d0f1623c15451f19f1039a54aea7fe379551766510cfe37391e594ccdb7159dd5da8a2c652f4491e1e14abf1d4bfd1257f9eaf75413336d43f6e2627b599181f0e8a415531199ac6e35ce79bfcdb678fd16877bc961))))
(br 77
(br 115
(br 135
(pk 7 28 0xa31e23dee2fd8b7e83598c65f454a6dbacf93f1f3ac270cba32f03fdba5437fb946bc62e19193f1437e647fbe27f8adcd96373dd0b2dd07c945ec3f6cfabc352ddc47a517b61734199847d12398e327c130e4388cf223cf8f54f3119be913532d88169514e659babd0ec66916e121a809b94c4db348adeafd2f0f2bc1a9542ccd3ee6fb9b)
(br 145
(pk 8 23 0x5991aa74ac1a02c51cdd2a461bcd83eaf0d4fca20fbbe2906ffb068781f08cddee77c1a23e8d753dcdc8d6e4f93e7e7a4f83936fbe2006b7c21fd2b19b84f03ba900d72a16058247f653be463fbbefb4950b2ba5e233f512adbf4a86e295fcfb652ad8fc9df073ee8a9a8f63c8fe22178f2cefd84ab0f289966d7c6dd0b95c53abcf3df09e95a8a35c53657e130bdc7a07be9567b891df7f1fe3dc42623b99ed3e3f83)
(br 134
(pk 9 31 0x658dc6f07d4205bec123fb6b119344d505d1f40b3c61189b9b4f6ecf18ad53e6de7a29c5e31afe2e753e8dc7def8f6c2da3ed3c0594e3de868ac5a87bcf95fc5d8d7651d3e29df6fb765c39367f47d9e892ba9ed3087c2cb7dba81cc26e313d57eaee2e69c18a2b2577b4bd5fb3cd361e1a543df24da7d5f8527ba847a837e96afb27ebb753e9bf7f0388cd6cb43d78a2db1e2d53e1945fdf1378c46a29f69cdabfa0b11fc1f2f144afdf03b69c4c0d3f2f3a93db838960be5e35246818f36a8d7b8d32d45aa3c5e8d43cac9586e9f079563fc7abcd25736d659e958bd02ea8f9e92f1897b857c0dfbeb5593ddb557e3523d6125cefed4b5752aed4a958d48de8223621ec0aba51e612defe2f52b4bd42afc1e7b717a7c352f713942f8f82f77a82ee7444740962b3c945b55fa050e3be6ebe3358ba952b47f3c5a8ca2f7f6a04b15d761a93bdcf8d10e0717e11ee7bae0dbe5452f0388d4a7d44a07be6d708b58d36a1eea61089edc7d7bb5647d3d3e6d42f468235fb1b9c5)
(pk 9 28 0x27c0f6127d5e7e886c6895ff67f6d65b88c2d757a85068a3ee6aa525a1df7364fcbc4601f9f634d88dbf679f55dc686dfaeb533db562958c635366f06fd7072378635e34fb5386a59f5e515b5c6a5852b6fd5d18a345d7940c95b1a3eaf4be847f35b0a36557c359465e0779619f4aa851f2851a9527ebb4117505f5c5a9f7be4691aac6d202b27cfc03a25b81c3ed7f8ba5e23cff891f0613d848f9523e47ede13d176795c8316a1bf3d663d257ee08ebabc81b56c292bf9ad2e23fae8fa234faafbf81cae13c6f2dc9fa106a0ddf1ff0b8a24473117e2e137534f2c7f29c6d3ef0158fdd51ed58a72ba0c8bf15081d2acb0f0bedaa38a72bb2c316d6ddf47d0fe3c8cfb508c0daf1e14b568d61a509e4fe593f01582389938bf44d6c9e1aa2e29c76e0ff34f1eed74d688d5da5ec21b75d5ec2fe8d0bd1730cf9276bc7acd2b8a4d88e43ebf307de2e076d7f61358efb695dd5847e8179a2237b))))
(br 109
(pk 8 28 0x30988c6c94a4ac23a3fbe9b1dd6aaec1e4ac52e2b3ee4423b4e0b08250e8d36a8d4acb5726c433e080d5f8ba699058a1d84da2f04737612bbc83d1efb529b5f49767b6f7d95cb53bba8cecaf9df198e51e6d6915e2f0ad0cc8ea1349b69f512be1c95b1734d9f907ecfb4f6eaf3dd22a2cb7dc47039ad0ea14faf9b41ec211df5ccfba531a78c2c50b068a7078c4dd72bc81df6a50dec8fcdaaf8b9e4dbce258be6efb4bd842f7353d174d9f629365b9b15c8837e7e41f7d9b40e8f23df68fbe70d4fce4db673c1927a793e097e8ccdb9620c79c9d5cc2790bfb39e102597446f14e4f9bc526e950e100825faef976f27359276d02784d1778b557b6a6d46cb7ea09ec4a18323cdeb21aff55e07370c68cd945de9fc218e12d46f0e1bd65d42b536af0f5fe9)
(pk 9 42 0x38862dfcfbbe8f14efb35a0f741f42c233970c4977f45dea53ea08c41bb078b165b861ca879d140f4fa28df727be93fd3c48f3b7cb9072b9ced205fcccc9bf253e86316d27c66ddb33a75619acd94397345ea062858dc53a8a85d2efbca3e23b6a339b2b92b2316b4aebccd3bab7d4335e2a2566e1b9cdb6517033fda36953d9768111a45d69ed5a16837ebbd45420f1b8f608bac9e096e8dd671fbea56b94034488ee4cb54db2ac98af80925e51c20f3599a99eb500ec956ef95dde8f9b7c8a03ba2ed66f22e86ddda508cbe91778fd36fa33dcabc59c5a1b56e185aeea6f9817b1488ba69abd6fc48a3159f04b3170dd667d653779c7226c1e5f2ad22a2a5dd3317d66a157e891747e8b8e56fa8682d234d3c861067b7df32f83d8acd17870c5f4aeefa8a2e8f439954a5aa02958bad7348c608dd36b2136d8be2f93640c5fa2b06944dd01c23d2d52f1c9b62e59b9f4146c82ab03604e64717cd4b5cb31421be9d3c318602b8726f9c97a1e340e74a2d3d8bcba9a466f7)))
(br 59
(br 203
(br 165
(pk 9 26 0xdd7d31748d4d70f2fa6d4a8b18b6bbc07aac84f25236bc0f8f8afaa8ba3efc7e8abaa1f2a4de22871f40f5f1fa941beef45d1f4aa2f88dd19ebcc458efc7bf1427c21f5c6a7174f65f1fa9536f2955cb1173391b4e6c5c41e80acaa72af1b7ee40d0e95fb3f51ab337393213bdc26aed66675cb5dfc32ab7937ea8524967ba17e3291e929e431bc50f7ba92fb439ba957f4d82b295566e25f1e994126d29428dcb3a1a2ce3d231c63690d5e1dbbbcc47e93886c6096fdc5165f1bbf897f497cff263c0f551b967ba13312fa562fe3256142d65fd20cb9a1cbe6d97e7d5933ba426ef75ce7c4652fa568749d4adbd6648b5469b72aceeb97bd09f6871f564ce23b1a9588c54798c6a84f1b8c429466cda4bc89d88dd65b6e924b9b3e2c8d05faee9338dd8e28c4ca9233c59af17bd21d16e96308634f1f2f628a4bc7a8dad417bf8fbb1c269846df)
(pk 8 30 0x31c2f29b3a62d0572979947f50bf5de7b1bbbeb93ea8a5e6ecdd98cf32660ede6ccab33dd441f70df68f53cc799441e599b8ce866e9b44ca1e32cd167f70ca7eec398c433f8dcda7245b3d605d01272a1cf6af49cfef210e2ba4c5f63903c3ea7a3dc392188794f0d537847f6d38d0d7253ebc8b8c720b1749fb07b0b7e23a4e7d0feca7e9104a959ee28b24b13dca7b6943fa619b1b8cf66459a619c953d67646587748c6e42667b088e7d5296fb14953d0e2e4dfa4658fc64598ee90e65895f))
(br 185
(pk 9 30 0x3936374acdaedbc053d999f0cacc12d219f30cdbe0b969dd9fa79bb04dd59a0b568974a5623a8aa9b68b76e53f864fd0865bb4327ce55e7b622652f1eb56e6ef8dc53aab0a6d6fba414b54adc38727e2e6ed931ac9a412874db756f8cd7c2cf3dd2f9b6266ea6c17c1735bee73f54f6d98e5619238cb1263e9528e4e6ec9d30e638ab92ec6d57d15ee23e0829a54305efa7b8cdc3739d26467b2dd29f1244eb8f73c04d9a869b5be5f596ea3c725a8bb6784c15b45ba6cf70bb4da9eb97ec9fa52df6d099ab8716fcfa9eaf1c84d05df47a2e7f3d2851e6d439740fb5fa453c5ee79e730b7615f3d8a77e8c86ae9550f998be27d6bf6c2aa5ba1c470ccba7bba5b7249b34ae5047e914fb3dc32f9b48f67739378d4a2d62a9e3ec38b519529b5150f24dd26dba669f45d4f127b333adf34c398d7c6d4592d321dba92b3e643)
(br 194
(pk 8 26 0x578bfc2fb96a877102a2257b68fd4f6e80f9b17ea8fdc401374660a1f1aebec4aa6d7b7d9368b1fbbdf60a959ca861f75f1cbbc14eeff1e714d9efd2369b6328a63726b172c4c7ceaf07d1efb94339a845d2e71617eb92d54a8d6ded74ad438a1f9fc95d5df94f3ea6d8cab7a8f1764e9202e7aa26730bf3d3107d0edf81607865c9fd7c2ab13ea2f34acd25cc5a3c132af3a78274a00c22dfee91e10c227dea761659f0dd33657d8e5c514f72ba6245e963097f6be131ba1f27cccbec677b2457497e485aa3d2c5f8a73f9acfc455aa57548c493dc577a53e958934f45ad52c15aea18bf04684e67315e9f73b952a6df5c34547cae99099cec994bee74905f1ed7b3)
(br 120
(pk 7 21 0x6e8654f6743a95df25e9b45e246d8a28edaa1a6c465f43a570465335795e339257445a6e7d05c3614511a846e870ca088e87cc0e525f420e54bcbe84c980177bb523fdf58173ba1d220ce8e91e633a1ffb59d15171bbf5df4db98ccbb7652fa49dd226f3bf2b2ba13d70334f43a8b7466058bd029591fe4cbe2bdcc5f168ac6fdc8228d)
(br 212
(br 30
(pk 7 21 0x1ff3a28f226aa29debdc33b23de8497b127e1d4316a4fb109bbd25b5f74d7047595aa4a2b5c87779792cf79be2d4e724fed720633fda199b95fdf16ad6196d25e9f8b8b509b7e87199ae9e63193484ccfd204fa433167b92b6219dd45c45f4b9c5b9)
(pk 9 28 0x22e8a251e65078e46ee4c93d0522aa873121d17249f8a19a6d0ea11957273b7d6a8a8150e562ca573e33dd06f1933ba5b690e2d656efae466a553d645d4d9b49f925cc5a27a4928b315c916ce5ae780d63c6a572493395a6fadf6febc47bb89cbb557a1cda7d6e877193339b688c664f3ddf5ca946f28ad5b55be3532b70dcff71cec8983fb2c9579a6391759eef33ae46ea1916cb9e2e4da2e6ea2e693eb9cda326e6ae936cfe2eacb6a9b4ad167cee5be22ed63ee93bb8613678ba8bc90dd9f77d43478e5ce958df9998ab36e5beb546c9ca2ebbd3bbbe82e649e674ac6edd098cd9436c974a44aa95a6e7cce897beb8aa461bd6fc93bf538466e330d79792b2354e6db7c1b3e1bcba812577240c5a9b45d491bae4479e1a9136b26c723f3692f8ba1c6ea1812b69ec56fa6d0e6db9c5d348b58b098d2ca4acfd8c8bc939d0c5aa57a718e57167ce632c592faae1a8a9e4dc4998b22fe7d4354e7b1b9b465236b1b50e9b6ea867150ccc6fdf0a9e9f3e1964c5d2b6e8292fe2694125fcc97d08e492664f9b9266ce69226a1eb91465124548e377d9e8be9318c88d42a2e1a1cdadd1dfd2a78de6d628b86716509a487722f))
(pk 7 20 0x45d885eb33fba6950cc70e3936d362ea088e51927db75c3330174f9f4047229dab35b1a09b63370d17491322e9b09c48ef67d2426da33b1f498cc5d2e6ad7174b3ba59a784cb5726ef8cd257c1bf1a9ee62858a6fcf90310c660db9))))))
(br 86
(pk 8 26 0x372e41796a67a51a47867e7198bd5d96a19bea2e19b38c4bdacc59f18dd1e51fb8c5edcdaf7dc3101c70497f26d58c6cb8af82f99a2e6d31c619b2e4c862e8c5670877fa53e8f45f1adf16a66b259dd48cac89c4336d728711d2b2f8cd06249f18e34db8bca86e1b56335936d044c26f992d585897c66e7d71071abd1e323336a51ab2c3d46d6cd9869d520bcdb563945d4f528c8ce492f1d3361a64ad44a27dd2c0bf176a429e45892f57791d3378d4353cc6666904df428cdee90cd7871429f627282b313765ab46886cf1ca24c5c50ea174bcc90dc749b84d72e753d0e49328dcf886c2a1bbeeadde1f3)
(br 185
(br 41
(pk 8 24 0x1f4dd1687662ed365ab3dcc2636e7dce071b71a2e45b7d047226c179b8f51b44a45044773b286f8d452b098263e996db863933245ccca6d9edc728b81cae2ed3e5aadf67a09bae73309eb93e13a79cd153ef70fda2ec1fc66da9536bb719a0c1ea2238f512b339cc94fe18dbba2853e9bb37533b86822edcea56adccb51e9eefab3d239a0d1264db10c1e0ac29b1e9b59e2ec5d2d52b70dae9f45e1c82ed594f31aaf496fb6825367bc541b3cd5f314f9f07825cdab34f861e9ee5d39d127d9411d9536392dc0ecb236edd93d55d22e8f54aa2663ef3e2444f0d4a7d4d91e669f53c863e8ccc621adf519b36c04aab7c08ebc5c32a7f868f6dc9)
(br 50
(pk 8 24 0xcac67b88ec9e086a5177243732a1489ee6724c3b0be8ce5f9b17db421c5c80dbe2f8f77db210e86417a2399edcf757ec2916ad447ab21f63e92958c74be99c729145ee4b96924f3286e64329f642eae5646585de6b6b9279babdd6f995467cfd11e7c6fd2dbc41c74f448c8bf4a2fc04fe6d4daedc9f23d7c23bf8ddcc3f1bf49d2da2f91b3f6f93f372421a56e93dec9360f56abeca2af497dab42b42efd0482a6dfdaa577ae667489efae558b85767d46ccb2c636d9d0e286519990c995d54f0ccf8cd376633a0974335a94f4feb87d6533f30645e5abaa7ec81f0fba4f8ca1f4d82b98cc67dd13)
(pk 8 26 0x1ccca471992c7739ed5456fa2e9b68d0bb8f8cab53594f8b872e68b8e72de4777c7d8936c5f2522dd27c4fee9b46eb7c7d9b655545d45c33209f38db28af8cb38654fb254f723a504fe0bd93edf28afa8d38902293dfdad592f6ae0b91b86499d22a19b6dd8a14f9f07a88dd363ea7fa55e3a6e786e732193347a3636c4d6465921b569abc47044cae4db47c523623a09fd44dac54df3b3194ce2fa7dd20bedf0e62eb3656b0c938665c9967ba08f2567155d3867d7b88f65735ca36b244c523f85ceb32a8dc469150dba9b3ddce8bbe85fa2b50cf75be9f6ea2e670222de36b4916c8b39f11b5b9c9b11a3d4343b74da739f45dceb22f6990e92334d81637a2e5f739b5ba7b9745a97d1572b373b0aba43)))
(br 202
(pk 0 0 0x0)
(br 194
(br 50
(pk 8 29 0x7b0077e98bf68247e962183c7abe08d7f8b5c327f05f258db4b9b3099170e36d0c630f49d963d6bb99edde1374b75c564cc0f6b1664614233123e4ac84d8d147a396bd517f082f1ee1c7245910522fa4218158d50662cbe928b661322e39b17c6496958bfd24ad4f10ce6c4e96d4897305cfe6bcd9d2b7d7c17a07141cab57a8e444d6fd318786a3d6101d8834fe0ab25c993a5b50e1f17e0c3fc9195cc59da941707d06aa89d4f75405f68711d648b8e8626d662d85d280b1b5ccca189893f3199a565d4112e69ed73989ee9139cda610e2a1c7da797d64e72426575af661951dd5156f84cbe218bf8c8b25967cb9448cac4e9c6e63de48ca8f712fcfb5c11a1)
(pk 8 23 0x19b310d8c7bc245c923d4211316d12e4a5ab98db0e61b7c0bde497ec8b231ec5fadf779fc14e49266126cc26665a8e6a85f8cd8400acf5cb2320f3284c43375ec1432e736c432bae4ecc6decfe603632d455af2e50a57779ed1b7d2a9c8f67e9259c59b0cd0e390559b58ae925158cda2f7524e141b9cc5010667a69a2d943ae4735c8bce4c4caea3c9297d219d0c6dae513a95366d1e96adbdc59eb2b7ce68b244350d0f2b256a9c66ca3a7a886a7a1d26cc65176959881dd253e2a94eb6687dd137f9865e1c9d79f))
(br 143
(pk 7 19 0xc4cf66151ea78f6da6b2d48dcbc21b4843910b5b2be59a452f7497f5c97a458416296634b3b2ba8be2653e1c3fe105748dccc9b0c9ce2cccae0743a84be25f53eb937645f6952acc370a03c791eeaa11318806e63123994e6abe8b4f9f)
(pk 9 27 0xdc728f36b08ca07e035cacb248089acb27ae516498729f12be5db97d24f60ae766631cc51ef364d9a4a787c2607d7c5fc6553739c3f487b6d6321e86860dddeb361510f95f8d22b2b93d8283dcc655516661883d7d652465cca78c78b11418cdcc67b350be8e6c5c4da697549b7cc45cd2476eed483e07528f5c4fc499795c15363334b280e3f528dee52249ea48dbe34f5d4472e20a059cd8f498e02b26536b667f35e6cdb144bfecfeb954ac2915c99d646e6d710529ec62e00cc7152f199a6861e98d7d425a8ba55326349e600cfc9b4977a0736b9a9a54b6fbaae5ee7559b9b0a4c381e334799c357134995cd244c0a54fcd427d1c9152d1e8746ca56273b7cea2634b29cd72ce315f8b9f22e53e489354f733b129e69c54886db3a192b4950cd25f40ca7a4d28f727e442f8b27f19172fa4c38fa824fc944926c8ceb3164da1f993714e637414539b7c9b4f82b183d5e6643)))))))))
(br 58
(br 120
(br 133
(pk 9 36 0x3fc2121616bb764bf5a349737a245d9a66bc8852efdcbfc97a2792762f8664beedb71e0cfafd8fada108ee767f2e8db496546c4f84aaa87053f9f5b6b50875e9d5ae91100995ffb5084c276b9419fcda65a50baeb8f90e891d52bad1e499f1fbecdae6aff32bbd4319b48be430db5f3fa028d34d720a7d551d10825876150cdb0483ce0bbceb913731a64485d9d777545c1f085f51b3a4296ab92261c2107e0874975f45d0eb92e5f51a201756d89f8f3e8522ea2eca0ecff30fb0faf46de7028983f2336c8f5f611bc8fa1094aefb00fd50e6dd1b7eb696aef9fc27ff8c3ea087829ed4426a187e3a41a28b97db4dad4e511287dc6ea139f731d6763ae26da0a94fe7b36a158c5d47c2573e905fdabcd76cad0948cc6f2090d4667b47cae0a9791f7f6bb89a4437308d95d6a1a7c257391f737fb8a5edbc5d11a05d4feeb6b9f4d3d22f9d8f670267710c4744a368d2d542cae7dd)
(br 86
(pk 8 37 0xed36378cc7fd2c9e2ea3524fafb3a9da1d12dabbe7343d51762fd0e36b8db1d898639b1d87c106fc6a147d016ba0a342912153b6cb63f9b33468dea1051dd127cb71e31a497cf6696bcf8ed1bfe23c267b6bb89ff44cc153e37a85ccdc92555147f4a95845b8d1ba1c144a4973eb39a9ddb444f3e74c6430ecbe82eb71098e886ce076ceeaefa261dccf68f6bbbc665b5175bfdc4274327c66a2c44293a7ecd2a11fb9aa8e913362150dc5d621f3b7517)
(pk 9 35 0x4933149cfe4c2e9ff24afa1c1f66c5b9f1b9d247d5df0521f99e6a8ba5a91e75cb65f4b9a6daf46f51c5d47d4aa2895b3a853ecace9149cd120d8dc5de70fbd4b52f89e323c232fe3dd8beaa7ff3f598c658f1289f36d4add84d451e37c65f1bcfa5a84aeb45b89d23dfe1a7d5ff8c26a53b0ff6d96c6df497ccd5da1c7477ae26d3ee78c1f84223611fa888e7ddfd368fa24756cfb8dd63745f5b911e5b2ba6d167b1d82bacfa9584d3e55215ca97a9d5dc1f716bb6a2e6311a3e37a3d442575a2eff71099d5b686244177a543a57e824d2ea9b43ae71abdc4f673f33bbacff8b23cec745f3ad763b0a42536a863add899bbd76702da6ddd5ee6cb47f4e30ee497c67ff47cf31b39be8db3a2da86e72fc1459941dfa718995ce7c6847d3ad7cb612a08fa14a3e2edc66d16871d73a2ea136c689209e14a871fae239b7b6a362344a27633b8da9265f309a87423baf93edb28704a106f7e27dde3e6bd287634ce8ba6e2836a262b6f713bb3a8a2e2ea365a9f50ee66da4a34be95b9c861dc1eddb08b5376d415c994b1a1bd0b9e28b52fc1286e45d22be8cdc4b6d73484cdb3fe7d1687dd)))
(br 112
(br 107
(pk 9 28 0x625f9faef5d426d943d629ceb1f27f8612d3cda370fc862fc4e09608db0e6093e43959aea5414f989b554d30575a866c7f23f06245f209cae51b4db7e0a69b6f53f19554a7f50b8abf4bde584f3baff48bbe148e537cc04b5deba9e5773eeb6fc21ea1347d22e724ff1f64a0b9dbe75a9edde72df2e47b87b9dbb37a36515be7f44a37d5538ffbf35e8447dfc9695bc9b5bf46d1ae4d247e726b89412a0b9cbf1ea1872239f496dfbf4c522b96bb1cfb9bad175b03c40e3eeab7d05dae9a7cc42b93ecfa44ffa24fc79d6ebbb1d4155e8f9f2f9fe9e4175a9f124ff394f29f3ee6db27dcf74739f2f8bd48eb87f517ebafeee66daa83c97cfa139fe64dbafb705a13997cdc8f75054882554728907aedc6dd7d2f27c2214fae613737609afdff2224398342c26d9ae1e371491b6144bbe4b488d3827d7175b5db46d9f466bae911b8e4da766b9ae8fa573eef8e5129144e4fb5f9a0c9e9)
(br 101
(pk 8 20 0x1652cac52adb13779873fe4fe304adb00ac472a3a5eeb3ef710d1246c10de8614bad4f016835505478e4295151d2e7300c15bb5be39758168f9f094cc157ac6eef6d8fc12da9a63950b9a94b736b7d3fe46d9d907ad37ce4cf6e1393cf393fbb6aa9e5c4bf5f53ac5d9ad15d75c2705de7d159f74b2df369f51ec0c7ec23733bac5e3fe7cfa9b6ea885262aa0a5bb9244292d8a75099db57511c3272e7b73dc7e08fd46fc3bb0167c960f20e4e4bc5d05ff74bb0a7cc3d66c9baa31cfaaefc5763c6d5be239b815b64d8ddbba1f223f92daa9fb3e39579bbea44b686f8f08e6e7ff58c4d48da4ff908f459eeb91318d4d09132e0be3632b46d8f178c75ebf5d6eaa14bb6f2b2a88e03b6ca503c2cd936724df11bb6f3be9)
(br 99
(pk 9 27 0x493dc5d5496f2a24af752f24a2ef23b6bb1cd9fcd7a10ed0e7d0951f77cfedd03e869e8f374c4a153dc4a7be974f702705e9586cff01718eecd78f29e462bff93bb3e805c291f68e82897dd1b67942378f0bbf25733baabedf1882f6edf72b47d00ccd4ae83d2b1f45211f740b4063e131f42f75ced7cb7daec2a7a5efb6ea3c281d9775e865be00e6c9617a3cfe131b9f54f6ef30a16b8ba29c25489d9f44777e1cb745c87799f04f2deaa3d960bb8f44ebee249fb02b14df5865636ec6f36dbc7fb2f5b7ee255e63e894eb9205abf70d4f0e7133745430eb1bd7fc81629da757a8ea25112c7828be7dbebf9440f3e079fb859edfabf6dea78fb3edd82ee837ebb861baf9ff3e91050944ccdf687755f81d25c4ae0df6de4dc38cd8d4f19ab7555fb3e3e9f8f32b0593e0f36fa15f27c06257af449f624f82fff8f0a9d867df5451ea101717c7d8f8bad7052be84538fa9f9b3ffa85d4041679cf2868bf8efff53faca177c1e0faa988fc965f4fbac4c5f5c8bb557947dd542611be5650c7954286febdd8a9e6d127d479d7723c86e7ceaf685dd713fd75f91f448f7f35dd60fabf6fd1e0f29c7db7c7b429f5cfa8f3dc64dbba13be9)
(br 158
(pk 5 17 0xa29b05759eea7b5d7781d172df33b150c6eefa3cdab963)
(br 97
(pk 9 33 0x55b0aa8dddf2bbecf623bbe6d22871b7c3d28db4e979fc8d7b5f661afcf6e0f63413ed48b5c27e47e50849c4f03fccd8281f9657e106fb5de905f224dc683edf81fd6237372e895b26c5279a29230855a24ded7775d269cdaa757e49411bb5d1f87a5d06c60df053f957bc9b5b07ce9df999848774a3607853fa256d46df70c1bc911d04ff470dd6588eef4684d22926f5be3f9b3faab86c40f8f3ae9e0ffa5f6ef00cddcb25793d05dc4a9e6c11ebb6133a341e653a59abadf4678f16d86df25dbf3312205affa5963f5bf54cb6bd1c5b9219b76880a6d657bac45b13377863efd2dd70d22a26213a787b74bd8c5daa748b8ac1f77a4e4739369dae69bed1be9078b63321711b8b73662e183fdda292713fabcf662e18c68dbe53e3ffe7c0acb0fcdc6f77a3c1ee2aa3321e0bae8613fd2a13a7ad4ae1bee95852377d39)
(pk 8 37 0x2256d5e7be3411c8befe1dd134d1fd4959b9d65c82daa553dc42f25bacc44db119f02d238537cc297559443e61af07bbe0aab8c6ea52ab150a3c5d3766ecbb174c4295577cb623a27acc25b4ae3e634b0f6ba8bb6bd35ec48fd1f677d0ec5e2d851671b83f8cc426631bdcb0a5d7c033e84795bad4304dd9bb9ad6989f5b3f82aa84cd31babe37d21fe08abf14e7b7aec148a762c27ba3c37a9ea12e9d264ca794f7d8d2976a36bd32e314dc480a76b2eae9af60b3a565bd73aa9e2256d3e6d1b986bddf3d829b725bac0d9931742f1c9f51be96b92ec4e9839e75a1882374db091e67aff577dfb8ccc1fabf77d7c2952a0287515be893dc765b4ad9427d9dd3fe82f2efa854a23a565b19ee87662334acb7c31d6be4349))))))
(br 116
(br 133
(pk 8 29 0x284620b3e19cc774fa7da749f9d02f91f47799d24727d8ccca9d7ddf0ed0c0a2317dfce42545c74a5829edb40be2988852f93733f14cae7285fc965cd1528841a5a9732f679ced289ca305430528a3fdd173423b2d54a0f516ebaf928873157c9f9206bdbbe12893162e45e6157986a4a89fcf6b9d893e67ae078edfe9f312a918cf17793a6284a4fc922afbbecf73eb)
(pk 9 34 0x1e7746bee881dc8fd1b4d9ceee6eed4e7166ec7c0e5dd06f5013cea71d815f76783ec5de07719f0fb7755d81c76629b77cdc2527c8cf305171c9b4628a9747cf6aa6b9c88c6e4bddd06cf109b7a43f8286a8307a88bb34c17b69dcdb27c6f6ecdbfa5756cb507c6eef825622e93f1445739dee52eea9f3915dcf50c7792e68be335c291ba3ed741beaa3977b883553a6cc59c07b9ababb9b68a7b2e588ba657133b5d7c28adbec0ee27f06d06cb55488341f3d83dc8f357e0a5acfcbddf50c6e4fa592f5f19e96e7390b7965b837cfad75de5f7ecda4b8bcb6cf681d06aaa2373bfbe911f8dbe970ce6caa18e474679f398e4779f5c06a083f5c4a660921ee71c82a0ba941f1b533eab7d8a711b4e32617bf59e23ecf8b73a4f302f92fb836fd0d249b906be666d50988ed1543eb))
(br 102
(br 135
(pk 9 36 0x2e507fc0b4897d42234fb9ffd9a8dc3f8f656852335f20a77dffd2f2eca250b771f2e1285f92ea114e373f834296bd7ebcfdd0212a45ed0060bce63e04a1b73e106ee3cdd9caedffd2d2e808068f9ed2e8fefd11a3e2febf19ec5f107fcd26da275297d22c48ff22e9edee7722504667b8c45e690a4da8eb93662d7244fc67ccdd80325ebe12b763714eafc6cbaa0bc5fcf7d1276bae50b9b0548a3c97a788dbb2f9f7745f516ec47c32bb33d5feb95f8bd8437b11b86dcfe2018dbbe92eda9b62148b0b86f69af13873363e8e5dc1be6c6eb94f69f4153e2344ea106abb1cbdcd71ee9453f6ac47be79f4daa06771ee1b72760772df9e54f729744e0193ffe53ded30a3f766786c3be72fa3ea119a0f58ddf5b5d361c8adf9e39ffa02dde30e608fadb47fa8c45f8220713a6fbc9b522a5035a5bf5bea147dd463bb199d32c9f3862f67825758cc47fe65cbccf16f08cfc9f3a1d9175e61d8099e964bc5d770a476ddc589f393dcda8de1d3ef5a7a3e75a7d1201a475d42128dcdadd45c5)
(br 107
(pk 6 17 0xa7f1834f61050953e370bea79cb0d28be9fb93a2f9d8a78ef5fab6f35d3fd6377d6a7d0d169b63)
(br 145
(pk 7 25 0x33d1a6da2ffdbb1d46f517d5d7317d162f27c347f9b2447fae4d90c3fcd94e11bda3acf851ff5d8e82bf5bb7ddd5227b6887d91a455f9fd7f1a86759f49bdd053da1e05e0bebf48cff13182b4e9bb7dadd6bbcd512f237b855e7162507ebe3add713daeb370dc01bda0c1ee74f96e12a5dc31d75886e20a0d5144aae1)
(br 160
(pk 7 28 0x25f53cfba83f53b2c25050ebed44e7b51f23e6a4affab987953ba8a77b27d068bfd92e431b594ea3b84079db9d4a21b868fba9965bc210d862db1e32aac1053d539224ff077dafd3d428b0866e9b)
(pk 9 35 0x1fca59f2447fbb45e9eafc5f1784a27f5dccdb84a8be117ce7ae82018ea0212b6dce4f945b51ecf5286ad3835fa092b8284aa125e4345c736f984dd361f457b6a8e13a8f17472cf7b945baa79ba6ec68614bbfc4f34e35ae74698b806e1b9ca2a7ede6b9b972fb3e6ba369410c4666a371d8d00ba3daf42905f2ebe068868d53dce08a7c6b5c21c12068f6dea5dd8b97d35dee2ec6edf8a71bd0443cf620506a85e5d453a24db7784aa28f0788cc20536b5c0faf8fef73e128a730a7d170510d103c8c62698fa786d30b4cf97d1e6b87d4bc47222f4f27f8a848d6ba84468b86a15adbc3d1e7eb68068967828e6a8dc46b19b3b0fa636fa245d2df8f92ef69b4cfc282fd755c8bf1b8c62007cd4f971fa0d1746a029b29ffe14806d2a12f94f7ba5be7dc36ed9e218a747c2579386019eecf10dbb657518c4b9c5fc6313fc86019ee43e332b9b9dc347dbb2b8a71bb3dd5e6df25dc383b514f3b0e8f73b6af61df6a50edb512374db9dbacf23c86eae6c6ee1d6373bed55cdba21d0cea5f8b)))))
(br 111
(pk 0 0 0x0)
(br 40
(pk 0 0 0x0)
(br 143
(pk 6 30 0xdb47d0ecad3dba8b282a3cd31babb36a5e233dbc97c755fa44f6810cea6c14fb159ed736c66eeb927f2dd25b3484734d1621b5d5dba7985297)
(br 94
(br 109
(br 180
(pk 8 34 0x491b70ee69be824e53b9a6cf48a89ed109f6f48e6db00cd357aacff6d5ca678545449ccff5b923f9b1a65d9f54f07c1b6e7c9a0207b4cdfd7914efa4073f3fe1cff10c8945fb4ffa794f579d21e3421794dbe9967c7f9b55ea2577904816b6828a4f857b83ec966cfb55d9fdbb418bb07c7e577cc74cc976ec762ed0b8ea1c1f26c1dfab7c1a6daa36d0c0a6d579b936af213bfaabc83e16f7e3b3e7ec945b873a7bc893349047ff10995127f791d55b7c6ea7af895ada8717)
(pk 8 25 0x73d526e89f474db36b149f495f439cd26df0e4474f22b99f4741e15431d2379ca1cfef724c5c173d35da4a25dcf711a2e9ad1d5b06939fbb988e66a449da315b5e962b1d2068d8adecad25be34ee8fa5f3cdaaab033f97ccf379dc7b65dc9a871e491394489cb9a36f6f49f48d993d248e827d33db6660523c0fc03f72fd7e0bb72f7a41f81ad981b68da9f7e88d474bbc97c8e43b6c9caf6ae505bd7a5f4941b06a8ef6c6c7b4fd5b1cdbedb881392d82a3c7f2f01eb63f606978bb5ca9115bc1f1c922daaf379f73da46f037b9155eca1d416de7d1767b82a297d0f1a6bd19ae5148d8c02f696d0237fbf4a48aaf474ad9f5e5b665637d1e5db9db7624f38d245b4d48e73eb02ee05dfa3b20274f3e4c6e8d32a2b768223479d2be7ba1c2edb5dc9317029b6872b))
(pk 9 33 0xdd885c4d73687cdb11a2e35cca23a3f3e0d109b6826da789b8fad9ff2b9247e5caf12f5f3e8e554db4f5ca273496d2b3a7f2579e0a8721d1512a5479fc75d6371cf316d2b8b1267c46cf34b9a1cdaee9124bfe56eb00ba5e2013bb6f6146e7cd76d28c130909279a273f82842db67a6cbe8748a5cb6b91de9084fe3907dc51eaa3711a9e97ba4bef7082b62116db595223a9734aa8dd1775ba54fe70ee53db73e34851b7169714e4fd11c8af875cb0b3ddee6aa51d085b6ff4497cf636e3fa412efb3eee6bb6d12826bd147bbc3c1d2ee0d8752a2cf97cdca7dbe2bcb9e9510577b3d456d77702b6e6c2167bfcca89d5d9a5220934d0e23491ef151a3947a8a2475aeb66130e79ddfca797e2e02e14f9fd225b1d6d11a6d649557c11a7bbd05c516691c9b5171ba6cb7d6748434f45f39d8eb9b28ac5b2bbcaf9b734bbd846567cd9edcc8fa273aa0a373f9467dd2493dae6e9053fc59f5b6195d66e499f55749ee3f2d82282e916bd3febae55d9994f47a2e6d34cb68b43))
(br 133
(pk 8 27 0xcc3b1de90ee7c3be18771724d518c5e45cdb8941b887bb4cecf682f5a95db768fbeeca1964f0c8f7b555f0ec3b929f0534f3522e0507db7095e4b74a851f70cdb2e8db33d7c254117ddf8f748cc726dd71b76100c252d5de820a36edaa51fa5e3e8041e8d8cc729f557d10c449cfde3d2549ceb5d25fabe258be6df94f8861fbfb7e4603becffc47f8b87253b2c1a2fd105022d77927d6b54415f3b23c3c5fc2478949f05edd9cb5fa628be2334b5cda12b0a2e6fd8e7c438706f50cbd5e2e96a4509476ef92caecd4fdc3b6d36dcd43bef613bda466d7b9732e442e621a34dbe7)
(br 90
(pk 6 20 0x26d3e6edb4be5b7b9a47e9102732abba114e1544a9f1d8f3338be91e3336927a85d337c9f970bb3b1b6334da450e39e68bc90ef3d72e7)
(br 145
(pk 8 31 0x795f8fb760f14edf91a5dde836591e253d83415547e397101e7cfe499b6141107ed4aef47a89ec741f052f8e47e7f715b34ba4a28f552f8de7d0514e12b2dd27f1cc58be9b3da2dc4d32d4723f21ae55d9fa2f9e544210fcac53a0c3a7edf91846960ec787842fe4ac4a08e565a84b5414974379703e6c11afad8b7846d874e42500d2e0db914597f6392266cfe3752f3072a3267c3bd24df3e3)
(br 155
(pk 7 25 0x44a56c2ce552813a0c74898fbfb5c983a5da5692b766977b0a959e06d032ee25ee4acba07cf8771a1cf100352bdc3e7496db6633ed129b03a440347c74dae324db2bfa58471797ebdc7bad81ad6ec1f36cde791da58a4494acf4543b8f4b0a36e445495bb6decb679a54a9272e183c96c22e9b64313e37713fd0bbe8fa5e8d8b086509dbd8875b4fa5d4a8f8868334bbdf4ca8f)
(pk 9 34 0xa1394d83e4bc91384112af7913cd492872e8d3727f035267d04db3b329d249874f8fdf6b63de3ea5055a195a3efb65a8f49422ec0643bf92c1ecf4d90e5b6d85dc22da560aa59f21d3701c64da48f79f12876892d881dc84b2e7dc7924c7d239529b8e94f9a5bb717352d5b79b67667ada6cdd857d8fde572826577a95f43de254a61cf3eb860fb8995b413eb68927ce7198f3fa51a8f711b884cbce33d04ed2f5282a1c7265aab6f11dc536928fb7e6da967d1e5b8b06f12a855d8dfe39f06a0c939f9fd546ee71c9f517cc12b6fcd39f0bd852f46d7237a3e9bfd28224f3fcd138ce65d995c5169b284460f4d852445e4212ec111b7ee06e10bb92a5e256552ece5f7711b92d84fae60f65f48ddba48dfbbdc960f7961bb70dc4a0440720102c256ee7e49e49b5b4bd44179a93fce124e597f637259fd84142536a2e945f4033e8b511bae5c5b7141c9fadae20f552bf0a0d3f24d28b4bd8c86051c8a26d792de32bf08298fa57204a76924fe7c390fdef71b584b60ae943d289f7bb6c3be21b78cca2ef9c286485dd2aa9c84a6d36d278a34a4a8a3d054a398b0578afd1cb8b69fc53aa829f5ce97a2d84867517)))))))))))))
(br 50
(br 136
(br 112
(br 107
(pk 7 31 0x1edaff4dbffdc456052dd772636e213d6bd6ec9b1e9ef6a49959d50303d4589375405d7371d60b8a74ae24dddbedf8d77f37f46087a82d78f8da7fc61b88e89dbb7152a0a249bb96fcc9ae92dfbaa9ea58d085369544e7d0222f6bd5bedd90335e25bf4135cf6c9d798b635c91287f5b75a18772f3a51f234e54323)
(pk 9 34 0x3999c4bc06d795893fe5d1cffe34ffb92360220fff511b263edd9fe2537e7a3344287c837eb856fc46797b3233d1c23af1e45f72391a51a239a682c52b10d1b2aa5e394ac79a154e6941f4f30531254e8d9fcf4f3bb3cf51279ff86787c60277ddfe29d4711b7e676bd6ed6fd93c9564dbd8e55e62c679eab7cfcaa833f9ad4279b2c72a5512be8099b3fa5e072ba9e333fe088e920ce6f46fdc00a5e9259daeb895b111cfb8c3ed946f91f63634c7c4ae0a3e0919a6d4f7143a0b806c27d468ff394db0b8c49efa92bdd9d654824305e7abe1c9af5b53da0945ece376ec5d32a34471ea0aca49db5fa9a5fa090381f363b3292dfda0a69a34539d7084365f66308a5ea24131f543a7d1abe3350c9f393ac484a75636d1d296129fd5e8f85e464aa8588464df8db5cbab93087ad77f38c7d4302342a25c9d81e250bb3e1eefd2f118ccc8df8797dbb1c8a7413f9ccf52f11c95b))
(br 102
(pk 9 31 0x5f4ad3e089a5152b6d7f88d95b56defb714da5e41c384aaa895921f9a0876e5d239c685f0367ee52269a27479d3980d361d1a57df45f8a40c692e89f3a6b2fa2a6c5d6fc03e9399cc5e2068d699583b1b8df3fc95a357d176a0ef3348c97d06c9963a82327a4ac8c1bee4238d12b1256b93b8facb471fa4f83b69fd2f1195df69b1ca9eaa87417497d72e7e495875858a2a023d0f75d022e8d37232ae85ca767d0fd4329d331972b192085ed752741734a023731e9057317c66fa7495ebe0a80a0d93ab9a8d512b73e9773a54f47c523e759598d1c9be25c6079ad2f1683e129fd454f11b88c9ec6e0a21c7b3bf53291a65f465b497d55881403da8d2df97cbb3e75a18c514e51e2fe30d32b1936bd6325a5e1cae76a9bea78c94f178d2da974bb763d226d88cd906276e1eaa7f257d5de718f26e88652c179b9d4641453a8b6f50dac0d54e253d3b)
(br 96
(br 115
(pk 8 32 0x3ea59ed16937fee01a8df118bb0b62cdf0022edc4fa22b16c8c4323f7eb50ca7d9f2f8e432472f0d317ff689f65c6f9ae5aa5e334384a9f5091c3f88d5654be87095b7884034bc762497c04457f689e00553b7ea5272b1be9ad37f36fb823bb35d1644518b164db88bb5dba5bdfda0d6ecf6cac6deb6e6a398d1156a17b76af0bb4bc66edc4f68b576ea37dfdae6b04d232aaa8b197495f264acec9b36abd1e47ca97c2526cec8fe4c4335ffb4f43db14fa29c255dbb769f1ebee3b199a5605dfdac6f914f6fed19b7612a55420d95a0626c9f3343c7df77f691f45d74ac72e4c81b184bcc00e6f9f54212d9)
(pk 9 29 0xe95b255f744af8dc5b72707fc82898fa947482960a8f07466ddb6f47c5a3e2d87cd20f4d8bb7974a245d3202bab6a2d93d0b4ad054f0cc393ed2619b206396516db7f11a7df42653f3653c210882c388d544b43f3527dde744ff7cac878274d126ce4b940c9fc68f30a7cdc9f8b011b92d895a6929fdee6a39206c6be0bf764fdbe38a7fa58d449f7358b4136f5f1861ffd05c9f0f8ca24fbbf88d5e8f3a4e54fea7616f845d7ee7b4ab174154a9be5ac6c44a0ffd2bf50e2fcf90e1f6107bfb41117f93c6e2aa0a7d074e51b439086664f63d329f63b8b47cbc13eb796f2fb53d5442644695095124d87a3dfe3711d2b4118d6fa473cc6d415c9a54f1cb9aab0b8a6cbe431cc9f4df51bc59b4be5b791d8e6e94d97e2ffc7fafe36139c10945a94fc6a52d9d26f9e8c85f645b29544d6f0912db75f0516cc8162c2f9d4271f48734f731b63cdbc5b82e4d4aaf05108e443739b3a44a22c8e5e4dd98a20b6a1cd29784ae6ff1c8ccff9bd7))
(br 90
(pk 7 25 0xb6e5b51897e694ac1aff5947c00adf51e7c66c2f27f41255d66c033a8ffeadb14f25b47c728a4ac113a9b26e56480e9b051ba3cca8a253c924ca74b695806ff595bec2a3cbc628d1fe2adf1bd0572bea1)
(pk 9 31 0xbd1a97a3e4be2ddeddb1bedaa272d5fda2fc1152a29a45a991da7e3642333eadaab8a950452d99b229902c491b373d869e14d8ed15947a2fad430cdd91b8f5fe3a828d48994766943964cc58dbf0a8bf58047a5ad782df4adf717d8cd4a9b9f5126e2c5b32a18f51798fb8ad2bf6f73391953f1e16fee84e04e36e5a37b9a3efe4398d45f60f47829d354d27b710bf8df54a3d08f160ed576487659f35be2cbc5f0cc647249f197ce6d249e95cbc6e599b3a7bc53b008bf0ad4f579fcca6dc8fa83bf72d52a8f195790c9f21d546eef2d5d276128e4466d0128bd2bf7627dc86f25f1b5052221a9ee61288e2877123350a37720e6bcc0a67aabc97b2cf903036368f8a7795bec20f014ea08cd138c23675e5467d12e282b93ea2cf7d232bfcde952548c3b635f1d428dd040ea78ccc646e2b9329c97243072466d5945b9a863690d22658a1d0726eaa0f0270022d207728a1d6d4aac8a7620cee52a256b13f2f9237f14c5223a29c7dc35245fbee7c3e9b7956fd0acb5606fe6fe3d2f46c8b41b2964f80173ea2f26510cd33354150c5e8b438cfeeda94635546b3757916fe6bd9b3295a04be5d)))))
(br 133
(br 143
(pk 9 33 0x2883e852250dc81e74ce071afd2fe57f93da862f9fe3c4bd921a340f74bbba9ae939edab754528990a4ab59943e992d5fe977532d98f50ec20fb463f4135b0a37d2672d5d467a28f1e9dd22ff1fc7bb347b2946be1319daea334cfa2f9eb0d9316d2a84d1a5aa5c7ad71d47acc2365331a715f777b7e5fa37fba4323d1fbbc64c292fba6bceb93ce6d219b254f2f32ea87b0bb76750a018665c2fd1d09ccba77488659c3d9088e153d1caa5e89db5613bbaeb99caad2b200dd7985d3d28e85223dbbb0a5fe3f68e5df432b52a97d276fcaea503a27489edfe74eb1e11c772e553bad7f14dbd7ce67e1daa59019539ea4542260efd5f522cb7309508ebb9806ea916ecca363e9747d6928ffc47fa8bb0a5b565a37c5617546be1321c8e35d9ab6b1432326ff2fa362385269098f56aca45550d1727413a16d45d479ce5c6b5cb3897bf19cf6996105233c52d466341a4bcfa4bea82b03578d31ad703709eb19f)
(br 135
(br 165
(pk 8 25 0x40d722f3aeed2e717fed59d1f0759c4cdaaf87ab536b6620172669a360188e17cedaee223bb9d68ca331a5491fe7421913babd0e0979ab08fc1e620b8c659db8ac7e55626bd1b8a952223b1a491fe544c8aa23d1816e2916b8cb32e366771e9a4aac79924c40e0a1ef92032546c31d511d1e64b96274690f9544c05f13180dfe352bf034fe720ac0dbf0e4e8c997d675e103e7e5188f5e35db72d63c0fb68d5fc6c47ea179dd1fcc6bd1b0325a3d020d613e96a40d884a6309b5c25193e9885e0d6d59c671497247c5bc14b505bf6a0d237d405eb2f11b0a92939fcee6381b7e6d799ec5)
(pk 8 39 0x40ddd468da3e5a9a6a8da5da2403778347e13632ad16ad04ce513afb79611f474263b7f07e97d096997fe1a58df744e8f84c5a8da25fe0c8b45dc3bea0f58f47e7f7920d10f1ff43c43f517b077ad47ccc67f390eb673b09806ff1b719bfa233a5bc8274297b9c791e07758943f31d13fbad052f7900e490eaa5c83d4685890b2e513e4fb54689d2f47d04b30f0ecbb0effc3be2191fbf8cec51eb29207fd84c15448c28df475fe46319deb0ed903cf65a1183c29fc72e2667d87f1e7f4ab2e28951bd1eeb143f3cc7aa9b5de6bc66314957ac137534823222af977852eb479d8ff646763a235aa8e826461cf5847de830e684d77787cc6ee6311d99c4ecae478da1fa2fb43dbfb7e393d615f))
(br 151
(pk 8 26 0xf3d19cc4e96a0a2d6351b076ce0d1c4c9ea367fbdeb8751af28df158f6d777076141a5a83e8bbefa9464728daecae73e45c8611f1a08160c29c820c9d83fd4b9a310d8c3d961dd0997173df59ae653f01e5199c74c4b5489d84a21b2d8c47eb11d52e44384b54fabdaf72d377758b9330513a95bf173d67b71368280a773fd43a9f8f8f67e3683cd3218d73d9f4034f998d28756286469fc62e5f43beac6d5c5ceb1b284ba07d8cfffe1955108469f1bd539fc5d42c29193095f54283cc078ed3e8ba4e651b11d8d940a4fe5a4e7b4175aa84a2336bbf670a1aa9fc6128fcf72f661947d3b9f5f)
(br 155
(pk 9 27 0x3aeb79f4673a6dc294bc7ae55f88e6b0fb8e7c8f691d644ec3babf11dab108ba6977bac7a7e9443244ee9734852b95ab46c91063d275c57e42d73ed919db559632d44c3fd784c9f513b45cf42e49fea759d649f21a2e03b895dfaaadaf63a86f670a4771e8d45d43d63fabd3e5cbde11adf5ea510beef20df35df692d27716fc9788e3d0b2b87a0475ca9dddfd44c67b3fe127cf627bae2847e7f5dd554b7328fc7f8d916345db933da888d422ea5cd2d599c3d6da3007ff36a35af5f63a7fc6b96b9de573b711eb08a53b617b0bb7fc91278d908e29ff46612d8903e6b7bf85d8f4b92c7a636719c5213dde47b68fe136925fd48a43086c71735c7aea67a31167ea9f60736b5874da833d95dde8dae5aea37da351708d2ecfd60e852916ad463fc692d7a139)
(br 159
(pk 8 22 0x10414acc4703fc5d68330d92c9e9d704c9678dd4ec1acccfb083c672cba991a9dd8d4504433d99d251751e956fd1f10824c84a97b30ed727b54eb131d4ecb3e312311dcc4effca29f3f3a99c3fac5a47850b425648f2ec097f1f9feea597442d7b0ef88b5218e4557dac2c43b516b3ac210a620d1e95d1381789fcaf3dd12a7ff03865c554ec670382b2cf954fa83714484d723b7598912291fa0acd09d35c3b17265f59c695c9e84247753776659bbbfc2621b1a262e34c768b98d88d6b3a282390edec6b29c088763a892fdfe4b1ebf88f9d45c76a31e988e52fbf0d6d71d8e51fb53ba0d531f5c9)
(pk 8 31 0x189deabeeff1dbca2c93edd7ad855e1e6706514f6a3237ae5eaf12fd71d042d2ce772d43b51f50d610ebd4e0d1dbaa54f5cd5b5d76de8f47d5eeb17623f2f2120603ad4ce8dc51d747cd67543d4ae101d2a34ed5c9b088467eb7309a86e67c7eb0ae5af3e777359606a2b31295c62166a834350792d47518d2ceff85df73bbacfb98a735e3c9fb361e2753ec3c53a8aca8d726773289d615296e3f47a24671a270953d46e7c26c612a84115c91b4637a88541034876e482fcc0e48c5e7d2505880e036ac13c67731f522d1bc83a274354f6ff390e95f15fceb0ed5006faa33322e3a62066ff711ff544e7f31921332b6aa3739f28ce51b0eb3ae48d43))))))
(br 135
(br 112
(br 164
(pk 8 27 0x2bf11b6df9a48ecc5bb12b08b3896655efed4df6d51f5c904ce57f2b1f8e462b7d6dda0a48e4b623a24d33119691bf67af0cff6a6f92792bda84c331f46c67e66f2366ed9ded1bf1695d4173eb34c4744927b6a3f6ad72e4e5c7de576419f5edc9b7bda922fd35ab2af731ed194ba95ac0d13a0b562eb5ea5667115993d703f19637b51f51427a3862daa8ee3363f2f8e52e4ba4f46cde319f97862e602cbdcc1e4b1f96c64d1bd76fc726f20636a768d8a74abfb45e8016fcd482fd1ad14e9500208b7e6f259394f60a40d1b57535ae4d5e23f805ed19ce71beb3af76da9)
(br 234
(pk 9 29 0xcb4ab8d53db5f597ae58c664bc1dbf1d93ebe7b5793f818522343aad804559bc7d118ec29eb08cd6d7f222d565abd81bc8edfeeb3925eb6208bfee634db68b2e69795d206a3ae5566d150e22608b7ae656f86f0be549b4bd8dba75d7988a4667585eb9232ca2af86b9955a1765a55474ad5eb9759725cfaeaa805805819a6323af345d75ccf875a3eda90a556af4ad8195f8526d0ccfbad6f8bd9caf39eb9e87803915d52540142e5b369edbf07757ac5afbb6e2a9bdd6538326f57e6959732069be676add51f1e56cbe2fc18f6653fae3d3ef5efe062b0bc9f04b76c6d5a5ccb9a563d206b7c46ea6e7501f0049f3ffdcb6a5691fc0c3d6f93e2acffd427a1633797793f81a95ab7c4566b8019b3d8b7a93991c5fb7e2adfa6b3dcbc7ffb1d65d0ed70274a8d75e5f36b567baa4bdf72f48ae6d5b193fe4b6319b3926ca700e5cb16b5be7f4db009ecdc0f8b62f6ec8c65991195e765f23fbf17e3640c2f6bf37e8bf71978c7687778cb569b5b37e0f29faded)
(br 134
(pk 7 28 0x11b57b2d067da179ed6edd4d62df92bc1709fc3df53b26e242927cfc44ad88ec3046144e35f16cae2e8ccf60f82b8bfe88b69b52852aaaf1da0829ecfad34912b676ed891b4acdc3b2deac9596ec853946c96db48d9d67c9635240d246e416d0be29c999)
(br 103
(pk 6 18 0x416d7d734bc2ec7ddab0a8cd845714b9dd6adc9936fe25919367ae211cf93e2375b57bf6ec6aee5644733d1be4df97)
(pk 9 32 0x6b28b6e4da081c6683312fb568ac6136ee3696d73686b233ac6d5b4dabdae1fd475f511b030a3d1faac35b6e53895eb80423f658ccedab888f368aa262d58bb84e4cc98e4c8d722f2555e1d7d66f0a8cac55bcab35829ee56a80782c6d4ab52e2326c029585e7d1e8d6d771157c98f41b52147a97bbc1e95c6faf332da447491cdaf2b540fc0d4473c784e72eda99c6734b6ae4cb6698f4fa8a767345633e0da2ff03497314eef4947b4723d056dfaa139ed5e3261792dfc6727d8d0467cd121dc38e4675f36e46ded24e5d2bff21b740ca7257848fd108f6a45dd9d7ab08dfc39c6c0efd513fcf9033d393b27599db4dacb8c2673ef1b9f2fb0093f818a7448670f6011dabc5d81f1ad4b8bd14fd627f0b6e44e08a097cf5ab16dfdb50af9f41716af083cf63946e5636d91b72ac8faefcd5b98d597bd6d73fa15a8e3f494dc07736d5b8b74fefb505459c9b629236c51c9375f917acc3cc5f36ad86d6108d939ca814b3b9cdf26d4a2f8d39b16e8ba9591683f8c21d73eb569208ec68d96e6f99858f1be30d18a759bb9b6726c8fae58d6dbb7f19c4cd5acb9b6a29cdfa95ea27e6f)))))
(br 109
(br 102
(pk 8 26 0x36f1eddbcbe01bca2a7c56f1dd56c6f9375fa5ff47e7231e05c8b5e0f9230e8f1b4c2be1d97dde871931c88ded3fd88cca19b22a6e7c917f6b5689abd60ad3122baf5844697fa08237d1f4b852326d7a626fd0403dd8c476b1495844eaee04d4155e2f8ee1cbb37641ff3fddd014b9748aff17d14e4ff093105026ae05d0eaf22ead2eae9b52032ec2b317464daf51f0bd150208bacdf08407e3cda571bb5e9fd3e798357afa6dfe0e57c6446d7add822f22e8bd1f448c3ff04b977a573)
(br 116
(pk 7 18 0x57e913beb32b42a2f524e745a8a48aeb82726da85f2e7f90a2aaf59d61437d5a55425754af681afed2e9dc251f84ad0bf2feafb1d5287304149f0785e2ecd9364275eb5b0093b703f2777befac7972352ddb159)
(br 96
(pk 8 23 0xfdabfad3b33fe6c9b66a572ccbb23f124970a5ca12e9fdcebc3b23715362ec28649f070dd5c57a2337dc1a450a1287c69ba96a0f4df0de1d12a547cdbe2b9918b527e2a6cbeff444c2971d8ea29ce3e0d0ba14111790ea53987ee422b4d3615fe5f2d65e5527f7ee6a5497dd05145f2302a5e33a24fb93179965f49dcffc2329c57f2f7f0a7553f1ed6d3fe6ce47f52bf52b14e0d08e09078477afa7d37c3c15444f837f4fe04689d495a40d6fa3f1413df687e6611ed2d52f0f20d7aedcae6107aac9fa503e02b39e2200ecc72a20a3336b6136776f8de40c1f1f937d7d2a34cea5e0d637c46b920ba569beb91bc81adf637cb52e4ec3b892e4ca94239d5b0ff9be5ddd97206ae79336c51056d731f4b)
(pk 9 32 0xbb7479d1760fa6dfe34dcd5d63f00d2393c472d47ea211ffd222edc992372972a728d3272ae5018b96c9a681cad1f190bffe6d4ed4726427b5ce5c9b187ac82b68f2d48e0bbb25dfe2ed728066964f7262d79a9b4113b139756118dcdbd13cf9b5240c1535a825dbb6956ff07b8ac09fab4e55ca6de29fe239a69ad6ac1f176ef35695a1c7dbd60f4781e1f12bfd2bb279a41e7f4dbed8443bb3fec9d485a2b16f99bcef198d6334507f584773e6a2d4222d5deb6dd9cc2dc875eed2e91df82a3e858e807f5d15b57a234780d055ee67fad58190336e4dc0c48be454e5449fc899b368667cd32052b6ad0ad805deeb499292295a06457b489dd936929797eca4f0eb379b526b32d0689794d88d56a2373f93780776af1edc11e2bdadbde56fa6c5dad47b79853a6c6e95a7d72a2527907c98da91be5e3dadb86f3da7e4ae4636108bea3fe836af41ee6af28f877010e62489dd8c91214eb194fc54df1d1f9d69107cfe9f5b1f71bc460d1bf58ab6b050df00b033fe1c83e4c45ddb4d123f48927a5f1b35ebfebcdd83f1e46f99a905b9f5f3f8bfde5588eaa118508c3e2f9ff0e82cb4ff59ff446dfabd225b63c9fe64055f9b64927194f9b9af48fc8a266c233ec2bf5ac0199d9f5311742f))))
(br 116
(pk 5 24 0xd77544a0dfea534a0a84254b8cd36d589bd777928d8ba3aeb0f59c15725b31)
(br 115
(pk 8 24 0x23e4fb69fddd233faeb314955750680a2741528ef126922eac83fe4fb56696fd42b3e65940d2e4bf9305fa8eba5e7f198dc7b9b1c9aeee40cd78f9179b564da7c25ff3d1167dae39084eca31280806d59adffe4113c97a08d672337f918a242f20184f448fdfe97af229e867d6519b3fc729be657ed21081316cf51ae05e7ad5b765a845d677325744b3bf262350a5601bfcba4f88c89d372b03872762e87bb28f4b416add6b38b0cb1)
(br 103
(br 97
(pk 5 20 0x18df3fdc9f4256dfade770e8bc5d875edc6682e9b33b6a2ea5edd4baca3e3d)
(br 143
(pk 6 20 0x3ab5dab48a085eda9c99074b7275891d5f66cebb7b762e9bf8a52b3a5e35766ea6b9d177882f33885720d3d226b2eb223)
(pk 9 32 0x2a6eab88fc3d719f0a9dd75e85bd81a3cf49b2134c5d86e1f45388c4dc0b49d0ea575828eb9a83d15af3e0be2421911bb62245a53fb57926cf4f64063c04d5b482f4a4170a48f5671433ed741736bbc4734bf45b16f4d8bb6de1778bb9d877095b788c473136f9b3b3390eb66de67eb16bc423ba9d3cc50cef39ca8d6a852b3e3b974673117a3e02e0bf1759caea242ef265b3938a7597295faea82374d9ea3f5e07972750171d4172d522dbdf5ae5ceeee6e405c291ba0b8e96ab95d6dbd4a9111dae5ceedc52a765cf35479c9b11393017716ded59aeee426b9e684ba311b94a96a9f175b508df1d47485de6b7356d5ab6ec5bc4af55ca94b56ba3e3e6231475a451372ea2ea2b5d88b563ebbb38464faa71760fbf5064295479af42045b421574fd8a178ba67afb31b49b3f5c42988568133e8f27c135e4fc2e0f9d9c9c7caf049da279338d337691eae22396a48cb8d3892256c91a247ede7596ad2762dc7c9f16cf629dde3f79558741515dba5ce84fb3d9c508e47b39a67707c5ac27a4b8719381cdaeee7d2a2d439ea4446c77e37689cb51b9a67d6bd07c42e4c69f53b168ea3f6469abd4aeb33)))
(pk 8 42 0xb90b141f43a3623adf6fc0dd717689c7e7db3e829795c66dd02cd92f1e7f75a851f00c49cea449182e01b388dd79a254a6ed915df25cbb9f4bea2d596c3a2325722c23f46c27cdc72aa3bcfffe37752dd2b9d67d54166c9f3f1197225673fecc8fc48ba757d0cce96c676d4fb2249e69a365a84612937d6ca579b5627fac522916e4256ac66b2ea7f513697cce7a05ddab39538951e7f5088d2a8a49eb3574390708cee62d316489a6834f8fd552af23a696ac223b))))))
(br 141
(br 145
(pk 4 12 0x3a8ccfc593fc55e5b4bb5cf38dcc26a3)
(br 143
(pk 7 28 0x2d8e88e9734bed552f59011a345a319956fd726b9ea5c74020fea9135ce9aece7d28cff652f08ed2aa0d9f0841cc27f28e29f5546e3a11cd28bd5641a576d1b5470415e868e89bf8f08a7fd75996d64295546c0f3e262df1166cdccb38ac27d218ff4ad14d689d2f33b6a8d5cf334c5b328f2d5227d1d230c96d12d5a0ba88d428a138b)
(br 151
(pk 8 34 0x319d34d2735a552e0746d22239ec436680a56cb57fd55e2e90474422ea35013d88d32893b4df6d4aebab382d0fe675889a9d92d5f84a80d9a5e4f8b4feb36d453a0282ce8911c0890a3607d70eb19f9ccbb028b6a9ae3c87a7fa92f08ced23a997db2c53b08bb2581d6c0dcec8c1e8db2c0e239a52b1faaa3fc4194f9bb7f6ad6dd4eb6703a0295b1aad18a39f3d3190ce7fe075ab7b0947a95369ad963f14e0d613482998b)
(br 125
(pk 6 26 0x12fe23fa5db71fcedaeaf797d8a701c2bf5ade8f28e29326945b68644a03a8faca3a111a883c26574173)
(pk 9 34 0x2d2e58c9632c762abcfb4d65ba0c1c5d947e7adccfe07649503141c077da1a92d5e54f8ccaa9fca3c7a1723f9864367caf31f5ab906a20fb9f12e5ff31b8b98f5d5f43b453d8f4079f099f437d1aaa8bcb9850f4ce43172192f407e295cceff51bcf5177adc5cc7b04630682cfd92e63601cdc23997673e2edc41f3398eca6b44ff1a327c4f03e0a290ec043b54d21310c3d3f19c1bcfe1f4f93f1e3f55792cc2a5613f5c327a1d51f5098155c4f8cf5c675b21d245a6438a1b7b316aa85df18928ffc57b3ba8847a8dbe84305a2da1f411024059ba0b38bf11c7efb6fd8ccb5633c495cd221a8bfd64eba335ea96636e613a1005276645bc5dbfc09f221b9f5a0265a0d45541ac2073fbf5e5ccae137f886747a002a9c4a3f22f10f0ce64b327e34e847a146dab19ec86486e6ff0952b55230eba9c5fa7c888486a8d4b783453b0a8835a13cbf91bc75c8a7d07faa44b3d59539e9678c3d97f644659df8fc1afd993572b34a255427173ac6ece8a7413e8fcda7f51479a6ceb27590cdaa58745e2ebfd123d404ea475527e560decd17553fa8a7d012d565d62865a4eb851b09c59f72f)))))
(br 145
(br 103
(pk 9 31 0x7a751a96b41a1083d57584f7957ecb53540453b56550ba35f508e3fe4aaf3ae79a30eeec3a3bb280cab961d3d06b2e11b2c6f06a3d09cfda05badab0521370ef359919a62eb76cb0382bb528080b673ac793f4d504d202cf4956514f16790dea83e6977a8c7ab74480e3a23e5edd9dd9633d98baa58b5be856fb92d5e0bd8b4107c43eb14e9779058303a657dfad9621a5cddf63f4f9f71e3d34828783a6e65cfb5dfcaa0705578ff084abd8f40efae6378ce1f068eb6716978a702e10e82d792a3ef511c1bae255660d4bded278f39d90f68d2e1b8791fe5049744a45040b77b56371e9dcb56b828ebaa2c6f06a3ea97243dd23c463a91c5b1acdbaa33765c5d3f75c9f7f0682d113eeeb32e59c775cd56ba8d844a3a91a94fecb4bbac4710ae5ae3d41615b01edda3753eecc031dd7210cbba81efdb323fae235b003a304d512fcc0eeacb02c1280b5dd73e0ddf4d201bacb74a6b92f97b24f96f192f44374f83565af4f45b1f67e48caeb55514100d24352e47aea66afb28eef32dc58fa975c954f4ce439b)
(br 109
(pk 8 25 0xaaff2af596c7d99d22d580c959c987fcb6b73ebecff8f891d5ab5ba54720fa8c6801c7838898f3f3fd12afd226946a5e940183c4c23b2097e136e6b11faf58478f0ad10d4a741fc7a8bf5541ec2eebe3ac57c2923f5f515be0d20c79b8aa0352803fed48b5e9fde572886c22de552dc2c0f4b8e9acebd6372cff47e47d287e5704f7f9183c0fd53f85324b94b224b746c35e0523f77b2c1a29d4447ff61099227fe12d83554ebaf56608dd72cd91e250fd64ef3e20bb56f28d75ae53cbe85b12753a04f3f3708d6cff9b928dae5466752f3)
(pk 9 31 0x92156ce8d9dc3d5a8e953dca3e2e7c7e693294596aa3a3f48996fa65cdc58cab20d726f66988f3e166ce7dfc7dc5aa88c2de01a163ab54493efb4db568934e4f508e259ed1762e9a65b8a73481ccaaa954bcde126e096411c95c8ff9878ddea007258476c9b93e4f99e3d851ab9218f6f534dfe3b9e9b7408de8da5dfb65726b17655a445d328fd36c2be23cf7253e52eeacd723bae732ad911b081cb744a0d04cadd5142c1e370a24afb5e8bb10d4a10f7585ae9f1d07bbbc9d7845cdfe6b910c4a5b03e019ae774133bc9666c251bc1e238ef32fa16df96c4c0d3c336a22d71715a09fc6e7b07f9801aa897dd7fbe9aee177f357e3fe4d109ee33e7eaaa4852a2b7c6f4dabf41fb10ce7ab2dc0e0ff9a8a02d58f5fe7f3dc488d87ad846252f95e5787a49ba00c8ea221816e213e7caf5b81ebe7549373aa6e093e465512d93985a313673fb8b4ba8c4734b560ad747bc8be75c445cdd528cdcb692720e82deea3a2192cbe821d2305068de17a3c3b5fc5a5d46ce148cb6639c5894e6218ea3ccb121df275d58dc7d925beb)))
(br 160
(pk 0 0 0x0)
(br 143
(br 121
(pk 7 24 0x64958de2d9ad4af892ca297cbb1fd2cd63be1195f4778232a2879668a14978f174d29798b561d26cc4b55f17f0a3c145d3d0fadaa0d9d088c257671ec25962fd12ec51add8569b5e5876a2458c381128ae57cfe57793a34d1e159ca111b7e1a81d2f1ea252aa5793f9f46305ab174168c2328f08edd06928dcb51d47a94d6b950f3)
(br 112
(pk 9 27 0x1e75c27f07df6dfd2b6f49cc47ee4c6a5f6c20bdae0e6bca94ace198a95987a984647a670a05571afd52b0bcceda8cf1a3d26fd554e2bcbc0fdf9152e64aa54f367f75457dd9e73e0fda4ceea6b12afbcfcad12d5a08165e46733107cde26f988d727f779b41f3dbcb6f30c11905a21bd364fd4e0a6e2a79be21ed3e988152f333e9b1bd1282d5b8d0862e33657529c43ee4c7a314fc522f526dec090720ede2e9facad5af8e695cab7e8581cce2302f7fa9c6f02d08a7550caa73717d54466b4a828dcfe3f00de47aea3e990f44a0b570e25eb99b756de6ba36eadbc53a16833dbcd909a1c3fca9ce85d585bf24e7fb203878bb3e61e2a21ce6c3c650edfc11643c0e875c994471923142976b9969028cb5e244df32a761320a89413d0478f9fc4617a7d7c3fa6f5c7a95973c414a5eac9e85b689fe697fd84621d589f726a201a84ca1d2f46d969709bfcd295b15b)
(br 155
(pk 0 0 0x0)
(br 103
(pk 9 30 0xd30f10b288eb94ab5d53a8e0d37e37ecb8415ae7b28f2a33bad4e0f60ecb1e51c349b0f9f1c0bedea5418a716c1d1e6b79068ce14726b68d259ad1264c5bfd14aceb92db488eda823bd516de416880a9b6536bf51e6e03747ebcf9a6cb15c418df9bf2a00e2c6a4fed5a88dee410cacfdca0a444721d166524f9b36fd7511f46d3a6ee200e37a90f12256e47629c469b933ba1ce956e516112545edd80b1a97525ed4da93eb50bdbb8f1b555044734d4a29d851e3a8d45a8807bf1fd36a9d1e370233e3b90b6ae4c69f51a6fad584b9b8234e2469a173a27ced52453689a8246e89d45ab34ee63e4696ab92e93e0f514795f362e8bb7e972fae2cf664591f6b8327ae750420bedca3d9c778b377b78b7bf6d4ae90793b31720f6d45fd9b9a7d1e0d06eee8f8b4b4be842eb768a4b1b9ac3bd48c0463e3eb39cfad90ab53a35f7611ba3c167d443db20d1bd422300d2ac4e66710a445b877197)
(pk 7 28 0x6167099fc6e832b81fe54a8b4ad93bbed1e870535ae4ca5b7546d2e675cbccdb5e96a4eee6a7d2ba95d40b14ea1f47c4b7533c78c6a703fae86bcbcd813a3e3af27747ba9f6a8aeb61b95d1e0f9a554c4162cea7eaa89b0ca9d5ac1b83d2ac61c4db13b84c152acb3e0ce31d717e950a772ba2ccb3e5ba1)))))
(br 112
(pk 7 20 0x697d413ac923e6481b6a1edf65c5f9792f4bb0b10fc258d88bb19588ea12b8ed477e974d9fc5f88de51b4935974617d59d58ea12cfb5614a28522806239fcd6a17ff308e4df62e68a72736ece64dcfc6a564bd89948b047d455f3ac5c2f1fc1f1226e7e36d5914e4c764b28d310bd1b6d5b)
(pk 9 31 0x1bb8f81c76eeb94477da45ab1d478e56d3e370bdfe6b46d2b2f8861369f079ae1fa8dc14428f1cb56aa1bcee8d91fc2d58eabcd62d8e65c2f22656418f328125d5f0e87d612584a29d430e7f4783d45056f98ce36d4755f1d4f9b45fffb2610856d0efb1b95d6d51e9f206891d8e4be2ec590eaf078b712371d16d7cf66d6ed66489b3688c4710d953ee2aa97438dd12396d52b7f97d26345b09b8fada2ddd1b551ce5e8b2391f2191bfba48bed6737f3a9b8be5ab88c9a044349e4ce4cbe9616cd60a89e7c731a128eb84be9f4d92d04436d2ba4bd3fb51b45e4bec8b681c50c8b6652fa8a5e6ddde0a248dd5442af46c59b489dd17594acd3d51386d925b47b0b9c1438e4196d24cd8ba655085e12a2e393b2bbae621a57c2536bfe808dd55b7ac814cae342b544768b47dbb3b8bf1234bea296609bf324ad2ffda4b9f66f92bea4798a1cf69fcfa6984ac274da8e50ef28f5084a8232459de60cf5d767)))))))))
(br 90
(br 136
(br 117
(pk 8 28 0x50ce6da8e7e1c7ee726fa8937d2b841e370466c5f99dff366d83cfe5b81cae3f52b42effb45a8f1b64560a03c14bc7408803e4100cfd3c46df5f60f39e7c149f444720fa0d2f33022253c82beea7988fdf67f1ca8e6b07d06e18ea8c6ea3df39c66a650e82a5448e8dcb551b86a2a7a3c73d4a31751b1d4b791a3271f28e14a6d3fbb23f0e1d018a39da23d7fb86c9e959885fbcb383337ce3bc16d084911085e8f8ec905358bb36d85fe3a92ee6c2524c133a9e97c5)
(br 115
(pk 9 24 0x144da9147c753641a9fc50e36d55c57c6dbf8db05f67fc212ec772d25bdccbe724d8b57fa3cdc5ab6ff685e88f9ba8eaf3592ccb7f1ffefdf04b1f46950db469b28e3e7f3d83475fe95c21b68b89fd0e5f47ca3ff2aca8c32b3658ac222a76d4d87936577152835b57dcf64ba10ae97e0d51c2550bee4b5be00ada754e4467c39196a151eaba493d1a51c35b543cf81ebec247c5f43a8d0b08347a9f7f36b6f811ff9788fdde788fdbd1f55d247d4e0d3be9ca859dd2f3d3da8d033139bbf27a69a95fe1296a3917b3c36d97dcd311d4ae196c3d07a1db61e991ca8547094843d70dfe39e616cf5f77f8bf09629df0884289cd35ca2ed05d4ae697a3444e7a214bd4aff0a564722f0bf46a5eb61ead4771de3e12c522bda09596af3fb09b7358b46f3daa17dc22cf96f0bfa32df094da3945509d24f0af42736e39fbbf8db1ec200ad53b2b5a70bf3d3592c2507cacdf)
(pk 8 26 0x178b7d045ffe9ad00c4df5f40e7acaaae5b52df7f96feed0e5f369e8cf5f59555cb6a0dc24f97acad0f49bf95afa1cc3400a967c96b7c6f128257fa1cbedd8dec32b29f145f9526d6c2ed1c7941e90dd7d45f71b414f95b3cf30b44a2e44b3e0bb43ab16cb912b111e25b20531f8a4784aa14197d1f4bc14ad97aea24f1890126c5295f947b8b2d060196d1a757497d1b17ee35ff688f14e568fe5a8f84b2a19304a95cad3be5da3893e550ee7f71699dfdaeaa2b46c49e5ea3e394692fa126b417c7cdc6dcf915e51f2fa16a3a5e8222b338c9a8adfda8dbf96689ccbbfe36e558bd6568ba9f1984a9791eff528cd4f7e9fd0e9bf24aa3e352be4df0c9996d95a07caa8c69ed183d739f399cd818decfaadab08fcfb363499db52f50a9fce731e8a19fb93a77)))
(br 133
(br 164
(pk 9 29 0x8755e97588522dd386ff488c852dacfa364fc6973ab0bd1f4bb76823a1f4e1dc9bb3a57505e4026b72f3d28747ccd99577623bacee08a4947b50bd1f7132894b835139fdff37ca35caf96a36c6d3208a8e82ddb563aca24ba5c465ba8fbf82885ebd6569ba53aa8bd46c4b8fd1b763aeb24c18a1d337e8d1504291d59f339f39455513b7505cee68a5f6ec76c90e3db46772bb9d22051a6aa7c110bcb53b834caef327591c4fc3f91b75f93f45046d9274c510fd683432e788162e368ea3c7db552e694125af9d84fb9bfa1fa51b25b6a92b2fd32fad1aaa97623287772dd554b8db92575cdce8d9262ac86f50e8c9f17847e8d14de873f8fcca3b488ebf502179160bfb537caeae51aeb5f27d881567170cd5f6abf02dab48a0a5c75ce6531399784f8527e4429fac5d2b8fd46fd3fdcbca5eb32f8c9a4a3e5cad41fdceac8aebe6335b21d8fddc1da297d46574eb8d91b2e9ddcee5fa8f9a52f2d6bf0a55a9fdf714e49e2ea3e5fbda0d17242c2835fbd2b2b375a5bd2e8f9ed2d4be97a4cdf13)
(br 165
(br 94
(pk 7 20 0x15fdcaedd24ee7602324423a0add8a047c80ffe3f25e33e11d88ea50fe4b2924cdcc4be4d919d1572019b4be3f1336b226d33b9b5eb7675d28b88e6db8a1d15b559791da4992df029da55fe6d0fd94cee6872577434236b947e55de01b35488fc8fc2e3311fc24bd563936e1dfdffc2ae3e264d6b9e7b6a8da3)
(pk 9 27 0x672fc5e8253175a3d24ca00535a5c8bf7fb9a8e5d46c93dbb1ca979471f2ba05f844c84a921a19e3e8f6ee6f91526df23e1ea3e11950ba22b47bb85fa544cd49ba6ee7995652a3223a3e6d96ae68a9711a193b094227a11592f553d924df0689926df30abb2de043b51747d65321a96db984d73666e83d1447eeabde5171d850bffb0c42dcaca892ee903d51112a802332588adf7c4075f18ace1cae1559dbb2f9b6e68a395665a956e634ddfe897748ec5d1346c9be64428a654699c345a84cca3d1746a51b242f404f1f2f5bf0247ccd40888d47daf4adf2f3fd192e64c2b797a5182708514caa317a971792e445b728e0aca3193340897446547fabfa3b9172fa36fad45b78775f823662e59e448f83b2af52e079be55044cbf63fa28a4b32f25645bb01ee4332dea25f801ae5cc4707d7ecf0815dc9951f33b351499f2f25f2226b7c7b5f7044344bcbf92977f8e76f44e575bb2d54a6d4aa5f9092f17baf4936fabd804dac69139a011ed2a390d2cbfccc100b6f74c919bbd5e62b7cfe0d32d102227811066dbe5c727fdaabd6fb76fa4bc4d023f8cc5faa84d0222b25466aa22bd7aa28db93d0009ad473af4e335146b99ee6f896a7))
(br 192
(pk 4 11 0x3ff61e0b175beb209bbe66953bf1e62dd)
(br 173
(pk 8 23 0x12de8d2fcb31e3efd21a0a7069f6b6e22dd710d7d27b59b9acb11068530ac81a8f83fd2dd59a3cbee2009f7b91fa2fc26b37dd7229db5c6a730cbc7dfbebec22fc273ee6a4e7093a65ee6626f5cb6a6129c6d0d175defe1b76b6f8b309a8d25a7fd30dc876651e328ed8546cb36d142904fc1aef7130cbfa9d2b31159ad84efc15caa71286475bb431d21f053daa75beaf46b9b8bedd5bae76147acccc0ff9)
(br 172
(pk 8 30 0x9524c7ddf2fd724b00201196f6dfbac8121e59a5bf08ba4b79158e5e4661f7a304488b0f9039e52de6742b36e7b25a8e2d8f85ffd8115723f170ae5f91591f427ef909ffb5c40031f47bfb477b504ceea9c13909d846fb91757c3f3a63df6ef051c8de87048cde4a705fb6dbe7dddf0a4f695d1e9b72de1341ac8fd468d6b2b5472a704e1cc6d05671c2b923fb55f3117e1c7467b7dde0f978da36cdf045646697adf0d)
(pk 9 31 0x6b4bcc47aaf22fd689d65d21b7ac3536d142697989d9139d32e080fb6f101cfdba953890625f48390bd38abaa7b20d1c08869b51d4b9df82ea209c8272a97bd6328cebfba2b80beb2eceb2cafb56771dabf36dbb138a339978dba8d2e3265177bc63cc04ab97ebc55090c86bd63f57e9787c7851f5b684e8649124e87a5ccc598cce9eb7300445675f7dfa57779ed146d62a189417477ac09cf69661375cad717da8efb8f47ea1a2b752a45c4b723145c830cfd632fd068229798d524ffe89413b3580fd9b28f4ee3af5d187799d75ee2dd1fa55f78712eeff58222ea86fb8fd720d3f5c38010f19895ba4b97e072c78bf5cbeff607a2fd4c441f25d7d4343b98fdbaa3bef2f25eb945047f48a72b7d2a5774f94798b6abd2afb9ac93839d34665593ad1e9157e7da5bbee093b6bacb50dc5f693509eef84a6d9889b66b4b78356f8f52efba5412e30e45c765e41bda28cde5ba146ba6deb36cae19073af9c1cb273ac359619a34bd652455411d8d6236e86fba2adf19a547edd71c23acdb813bee1cd4e2f4ee0f3bf81a15a863f6e8f75f1e8badf4ab88de6b7ea1d84a7))))))
(br 145
(br 115
(pk 8 28 0x39b48a0b8fdfdae91baa95d6d4657d17e56e19ccdba8cf8e1eecfb641d5ab98a52e16db6911f898ba16c751fd5cd3e36f0ba4ae852911fff85f377484dffdf356651f9dd2f73417489f4333f661b9d5940b41b2c36fd4273e2fd9eb3fc65323f2dbc8ba799b088e4aa132d8fd066579606e68d75827360021e2d0011fcfb3c4a044652daf8db0f023ab1b6ee3ae632611290b2fd2f1fe3c00d81b6cfe93abd0b1bb88fd07d2392a944da8440e0325fb7b8a6d4ae9488fe7cf46ad07d60df4537e6ca9e7c36c8adab4abd1f8bd4baf953ca82f0c9a9272b6a95fed04a95a95a19fbbfdab758449b75a7c178bda9dfda977de5e0ccdad8a2595fff3e96d1adaf5a3)
(pk 9 33 0x1c3203559a994b7835d5cc53a3c0373b8a0c2695bfc3f6cd9697a0dd4c995c54aff3fc956d92b7ff31e9dc29254cb77bb3e890b337330473a251b2b9c7e07ffc7fbf4609a57d501256bf1ce8cca2916b4fd05d4a7d34a247a916de75772bf9ceff128e09cd9f74f2fb00d1205f5955ba7f617d8fcd21f5d67f77d2ff2e6dd33b2a7c7aa2a53200dcceb3a9f266cc32eb59eee6c9b393fc653be6e8f174fb65f5d1b767f04947c495ca9c4f42b465b33ba957c373f47fb9ee837d04be75a2afe6c9bdad192b8f12adb9f26cca9451e5f5b9dbbb2137d1b36c20d47b8683ba239f4db40b563907da314eefa05442f06a0ea75be8fb25f52baceeb373cb89faf7e82b8aa9565aa89b6efba472b941593a7ace9ce137d73c6572a163f0f11ce70433fa15a7df1209f68c72a54482a863a8f5b001991fb3d1eb2130cf3050049bef947723a25))
(br 135
(br 115
(pk 8 24 0xa212daa1693b886a0779410db019d68c7a518f41adad928bd81ac66cf207cdbe936aad2513f216aae2c44ff147f83e8803635f9364d998714424e5ccaffac045fc3b7703a5e82a20198b9c19c75600d45e5c36728e522eb1b75e089f5cca30ffaa3e5ab6a623e4b7c0e3ff5afc059fc6a03eecea3f623ade6b7cbe28b522899a54a89db5175459e773e8a45aa88ec11578db806216edce2a04ee7a5170d88373b75a8baa28528fb6a0d4bdbb333e51964ec6432faaf4893eb56aceee639ad453a1f867f8443c90097e9783c7e29d05ab8b421df9b2b81db6e604c3a09f5ab0df6400629cddc9f4db6b030239e25)
(br 120
(pk 7 28 0x6d5b5d6fed3da8f174eeef816952f7eb762d413543ae408df75ed43705dd0ef13111293fcc623722173b9cd8762d5cd013a675cf54a86d6e84404d6e404d65ee202dcb8c39167cdaf3a1322da28ebad2b4b84a8f1ba8b9cceff36dba5f8201a1613)
(br 96
(pk 5 17 0x142ea9f28624edc5b79a4eb5eb2ff108662a3e85806a541)
(br 112
(br 113
(pk 7 18 0x6da466c6f8894616392f867ac32a58f4f93e0321f5635e9bd37c331e972a77b55fb3937d2b5e43a7d5f8f51ea2a5488ddab9586495cdd910148bda5bea42c36ef6dcaca5e36f0357d0988c5)
(pk 9 29 0xc0df747ce61934be851f2ef68f6ebd12edbcad09c7b4d491f4baac8f9f63c6e9f3146d4464cfda126ff36ae5dfdacf2729dfd7a46e5e7335219089cd278738f50f96ad6db52411df8fc38bc47d6cfbd514a9d0ee68fa5c446565cb9a3e0b420022fd2eb975019af542971ea575e33536f0b34e0ad64b9512f4bd0b566731678d4a5617ba9b6e6488e705e5cf6e80cd813470ba4bccf2e64cdbe88db4b89815fca27f508c9a4e8f07d9e84d5c4425f404fa50cad6c52cd80d14719b47b9864c88d0a3e9755259ae54726f17fac0f57dc40e830f2bfc8e4af9f14e4aa7ddfe614eefba9f5120f81d0b1c97d42b636f56eb368dc1769787bbebb73eb27a946e8379b20ada22cbaf18f1478c5ff1e4ff0b368a182b604d54a3f4885ba50a4d9e80b5e64c4722bd6dc47aaac4504c47e0f2f90b77ffc396414dca14da88dc8585090fb0e50d9d58139705488250e33d652a6cfe87791b67e91368dcdbe88c94208c791f5ece77b7554d35147a447e3d6acb6030cb6f8a29))
(pk 8 30 0x27c7798e415ba29cfa5f42d363b516ac6d474255147b0363ce088250a66d0150b7522651f1d3e97c421dc3a24db42dab75e225c8ec3356de9732ddb5788b9c89c2273911bbc44f45d42dfe6d656ea8fb38312d50179753336a142dba5f26dce85a0cbfd76423e7a643d5ad787d3797dba14ac82269a2711cb546c93d011751f4ac64c7512ffcf13e0bc7b5e69a5cb57124f6d4ec49e75d472ff2fb750ba50cfba0303b3d57cda3dcedd4f806858e4be12a856ce64fb68dbd4bf1504ae13)))))
(br 141
(br 179
(pk 3 4 0x36a1e8d6659dd)
(br 116
(pk 5 18 0x16c146e14aa733a5e7fe6e33efd03bcacd9e12baceab2cf0ad00c471096c5d99db517)
(br 92
(pk 6 16 0x69a34ee7c7e28e7e1c7429f8909df496fb2438641937599f3b510945a9da9cae51909e7d2de8599d64290ff643aa795953ee8476973)
(pk 9 38 0x3a048bd4f82f41e3584151efed6d5f71b4a75107953b6b09cc203dc4da07c19d9ba3cfea2911fb7437f28ff53aa0b852dd85e8fa441490c5c416d45d3eeaa3beec9e0773a5ff614e5997a8fc39d4760683dbaaf7daa725cfca9d52f7f6b2795d137c09a81d2f75b375ad50e17cb79d659abdb6259e1a6423b2e8779a5c822d43b5ea8800cf8f3df8ae6250b93b17e5e95d67bc8a73aae7adf61bed4254ba3e979b5dd1759cb927c1e8f511f81408fea5bcaea3e6e7f6bd01208a8e82af372d2e40f94e5c96b9e6f811dd4beccb5a13acda0b64c8755c3703db6829149d2ecb8733bbe059edc435309c12d4e0888e9f08fb514e718f3fb5695753b2dcffdd448fdf60517a5c8947f14227dd4192a477d837daeaa7711947cf90e6e12f30dcffeb096c8feb66ed116d3e977faca4ecb1b856b3c0311d13813e28a7375d6cc106f352827f4df5cb6ab229d85fa370d4c6a5493d9ee297324f91fc4539d66e7182eb539e52b61754aa7e1c57a2da47d728a059f02c7b56a20f02fd93ffe459be0a4cd4f629c1e696acae121f9ba5cb96726ff3086cd0909cef9fc5eb568914e0f792dd4e6d8fce3f6cf4acb9a1758b80f2fa3))))
(br 160
(pk 0 0 0x0)
(br 153
(pk 2 1 0x5dbb1)
(br 164
(pk 7 25 0x4aa1e7d2e8aa31baaf34bb9cc5b5044bf029a332dd8e99d04b95f16ec8b73632e1d72a20fb35be21cc8e84f1bd6426ff1d95d172fa6d04a31bd45de7759a6f9cbc2fff4b92fa09dd0e3745d64b5098ed3fc45af949)
(br 158
(pk 4 7 0x1b5922ec14c5ccca9b)
(br 174
(pk 6 18 0x598fe2632628bcc115999e0f3fba6ef11b6c8252497bbed59b71babcae8ea568144e6daf8db0476a3)
(br 143
(pk 9 33 0x12f34d473ecdb76b67b3270e947d87377b57d8426e109d21db6977fae5547a67312b80ddaba874a9ccecadabaa5e0a43487ddaaa5c17e6751f6a7d0452ac4c80d65a5536c6e46de12620e579f01f65a20da13661a6652f038e834ce7d9f6ed7262eaff2bc53a92a17bee96f4b955278ba6722c7c9697cf8de2612f550f9b52bec6e676106babfc750b09f1153864de5b579edde959b77cefab9b485f1045d6c96419acd99098dd941959e608b6a8d9f17512b94acce6209ffe78cf5b3ed07df6ff52988b76476097cf211cc56c8d3f0fea8a70539d126c95fb92ad61ca7dc1c9baaef258a751afc799b378539b86fdf26c8fad990df2f1d4d73e5f1bddf111352978fff73ad14274ac3ff37503b56b6733d17cbd1fc6e539ccbbfe7525e5e9b787bbee62ea89d5fc9b377114e22cda0c88a0989ec1f77aa8ae1e2b9ba8937cc640042b8bbe47e5e4abf964a766a335410519716dc23151730dc82dbe4d697becb2dae11666cb6656adf6dbcda375f17c9b0f871b428a403ce7566d05f6dbc0e6d52b891abf5393f2b97a3)
(pk 8 28 0x9b0fcf44e0f8bf517db28bb2baefb6aaa871bac8dac4078a6d8ecb6c28b9eddb50a5fde5f61ba223fa57df22f5544757fd39565e3351ba5c7655a3e8bb5bc2f0ecc8eabc290f01f1789c7555330e349b62ede2eb79b74b91714abc89ce95d67976e5d8ed0f3e55594fa052aff4acdb1d62750dd3e758fc53ab6c5d2376a36e1cae85e44e795fdf25a56970cb19b9221db689193fd892628ebbfcc3207d7c14768757a368d1d10c10037565175128a8ba4442e6a57143aa8dd653eee1b4ca6cbe8a6567))))))))))))
(br 82
(br 135
(br 164
(pk 9 35 0x52ce752ab95126dbc8bb11d4515b7b56e1abf42c037fa5c43a94d214ce19a85bd9d17ac476acec67910fb66976994fe71a6266ecba20cb74498df1dbda1ed6717a0954e8cf3e3776665c9b5ea6b4098a44cdf19ffc8bce4fa29079c4ce72ef5a4e6987616f772ccce978c0259af5835fa8a823ad588e939dcd39580b7b38de6988e813db9f7774bf19f46782e194aaff9dab31c88fe962fb48ceff9b713905e95a5d6a3fa5e7e4f92741349b7c3a2822a20ad74db3d98ca7257362cd2df429f88269b45e77775b76b61dc5bffc67b00b9ce721ccbcc70ee6a575d663971d6ef319c43bbcadee3eb1825fa6329d020bda4e7a78a7f596ae28125a1d2b29e2f3a73a56f70eb29d72fff30eca8ba1bb17b3b99abda7a5669cb8cec65b7373d282f5758848ffb3acd44296ec768a0b16529cf2b28af6f1af4deb6ab786f15a84e7de0ac4ba38fb9bf892fa7a15bf4f6dd83b2f41b01637aab56206767da2fd2fc0c5a4b05baf52ffba1386f82b7ea252fd636db71ed671ed9be12d2b11d0ad2a97c6fb766dcaaf4261fa8ae74bfacaeb760da8ef2a2b4a9fded9ada3)
(br 204
(pk 9 37 0x28d661e67c693a35a75ef3bf886fb1581619cb21c36a7f58fdce8a5b01648e5a13a8ee74506c7eae17a6b85a55e48335b2c0ea7abf44a452b46d050b36cb6c61453a2c2677510b746b375717f076c65b44f58ba6988e54e0d95ccefe5a86eee633f85201bfd2e57b31fceb3ba7816447e45f202e353dd64bd1f7c59bfc2c0aa7b199dff45163f89b6a043774695bad533064db33a88bc76f71273be3713dc7e0d4adce1da884f1fbcbadb453a9e6b4b8cd16aa1325614e4eb21cc7d65745d3e85edb21cbb3ae94a51943bacd33ed9904ebea9151ff1dc32b6e746dfe5f41e263391ef9e75b398ccccb1a633b9df42f41beb3b47cebff32d557cab2a05f2415b2567223e95bee6a51b6d537d87a9865c61eb0a41b489ce645f619592cfb9c96f77465185756e5e267509c5cd8417c6ea5138bb5cb3601bec475282b88e9f41f359fd9e331b82fe7418fc72aa6745a2f326cce6d8eb19366e320f9074a51cb885d7ddf4183e0a5b1d8cc39c36d5ce3aaa2f5052b22ebdeb0fa647febd6ed46ce9ad19f192fb509947ce8d8ee789b671d0d1ff37cc3ba7954e45760588559bc632193b174d33e96aefa89b4c6b61345916f735a2a9e25)
(br 120
(pk 8 23 0x52b1a3e1334dcdcd4672aeb1a94adb4edc93cbe80849e76e37ebc636df402e32b5f475e4c814e4dd6763e49c2de01734cfa3bff0c8e4f9ab8649e958078df9510153ced2a8597d1f09a5601a6c5dbd86480f268da2cee01bfd1f4ac274a6327cef30b5c6e6321cd656dbf18cbdad67319a9933ea19656a0ba56e19a5ab3af1bca3e63ff0cf3528ba14ed5bb399ed415a3e73c6f8325f1dbee0d88facabccfea353b38e6ad5874ec267724feaa547c2f511bb7616e7ea731b698ccccf2e33c5)
(br 184
(pk 8 31 0x136831fa88254aaa8587a32078527e1cecbb2d92793f0100dceff516de95b863a716963621df7c3d8a7b0ce74eb2bcdba3313f55cd44e47dce63ace3b62ead59ecdc3a193b2d4ef9eb693eea40b9a28cdef1627cd6766d2e81b30cfaa866c61f4536bbea25b1289f06c64aeea7a318aef174da0f5ee37369d8cd8cb560133bf93e12a6d4472fd16c8a6de7553f8dcb51c82e307737de19e231c3cbc8a45e78b3ee0bc4a6613697a36b78d37e95dc719f27cc9ed0e5b2b864289fe700daf4c47718b662760ecce650535a95a2df4574dd118ee87d9f390ef8ccc77c5dc2a9caea568b6dcf0ecc3fe670bfac3f4a9d754eb0f42d452f3fa6dfae24b6784a638113)
(br 194
(pk 8 29 0x6d7bbc8a709e005b726c9f623378c2d7bb86b63dc29fb143b8b07c2ae7d8a17848a3f6e8ccb6ea61348ce2f99fa7dd6e757f5f0627aff0adf619f85cc12ea50b44a36b661a304f6251bdd0acfea9c5a1e456331128e73d3dce49b518a727ddc29dfd2c973dd528c10d1aac14728b7342c8c26a3b4e810f426a36142e0bd89ec145f7b807aad39b72f8bf67bee7b8ec14e4eada29c256b308168c5faa711a15b4e810993e816b574a328d88c79d168134c3a47450758f319a3e21647733119e327ce46dcb9f728f08c0ba3e392f88f3c8b12d5985fae27b053eb9a8e82445ce0e66b5c9a7dc5cd154747d4bd46a516ee35b1a8d847b9c83ea9fa11bda2531a7d46db2b)
(br 119
(pk 5 14 0x10bff0188e3ae25a9ee691b9b59e8a621ba6cae393f98b3c7a776ba0aabcc25)
(br 96
(pk 6 19 0x539a97f8cdce826d8bb73339f434c42dbdcc0319e3959f714e37413fb8b98371497324ad6a54e3a0a978d4c7d4a738998c5e4b)
(br 116
(pk 6 17 0xb7c7ca7b1a3e3d7dd471d17831598e04179992f0182df14cf1f026a8d8a7062b0d493f4fea488527ccd0b2a7a20188dac17bab3d4f00565a93136e9ad46df74bf0312f81758d4a064b)
(br 88
(pk 2 1 0x19df7)
(br 112
(pk 8 32 0xbdc22ffaa0ac728b61b118e4b5284e8564ae8e7f69c759f16a428e5acae9865e35f7c962e955d535bd60ddac53ebd08e9b19b75079cbd47b7116d5f62dcbceada0fbbe7b1c97ca9ea92f54efb88e464b0bd614b86dbdb1f11b1bfd61ed11f57ba3608afaceb9f118bc392dd100d561d67daa7fa9d8419eedded9ad3ad39497bac28473d0f6f56986ef088cfea20f44f55b0e5ee84e3faba2ac7e562e935b1bc0c14e2f62359886d7b5e5f7462b4afa8ea53ff95d1a61107fdabaca79be14eb15a7ceb0d8ba65bc82feb5130ada8f1f4b9b58db6e197d60a3b796db5ea28227591c7a9796d2e69a45124e51b78d80680a5618ac55995bd629d09c55cbc2f4abc0cfe3f86da751d8df069ade16bd1ca5fe47fcbe3e6a460653a3e0a5b0a7629760115472e117503)
(pk 8 28 0x18cb5732d8315bac5b514bc64dae734c6dc4b56691b784353d6b6394d6ae520669a45ab46d53a5e32b43adbdd9036de5dba369716f34d72a45ab7b4557b477b5123d63a0196d1b808b523e30ef307276e61dbdace6ecbe6d3ac33516f40512d5eec47c66308b996a6dd0297c51ee7bd4ae92c81aaa888e128fc74b517401adbbe77853acbe370ce7ce8208e3a018f696a5b6da9423c7c5dc6e7cd4616dbdceb72b8ac01b4c2341d583352d7a8fd85dfc681739a62398d6dcdc62a247b2b11feb70ceb82891b9cfcc744746c5da44f6ef9a67d3dc3b328a5a96c5e4bc917dc53b9c5e9b11bac5eb1)))))))))))
(br 145
(pk 9 31 0x7d30b6c5d46886a25b44b568275377177c9f0a4aa351257d5751cf855f9559ceeb302c7f755b3ad6a5cb3e7b51713dc5b61e64fd29e4dc7a1f7190dbadb288efee96e8cee599dd0b3dc43338e56e8c560df84431c8dcfaeb0505c7a2dd28ffbe6ceb518941bd53d180fddbc8473739e249b9741f586e0aeace3ac5fc305fba51a7cb5053588e5497a7a948d7726c67e19bb5b1f7753ea7853664d9e946253c99f99ba4332104cf6dcd8b6feef83e3fd2e33a9b99c65bfd2f8df6aa2ec1f6ad7282107a5db66e2323697ac6dbd8aa2dcdc2dea27fc6417ed31bea5506e23d70ce41ce3218dbdd5f19d2a0078d7d3ee19ffcc4cc62dbed3e0f75cd99cf60a218e47a1a37392a99513f8656a9f51595d4bbf54f77c5d9f5c4db6785e95895a5c960f615f197700b9ee0a1bf310c251e99cb6744d9fc8d96d741465441a0fbac476eb8aa81cb1a7709b9c67eafb8348fffabceaf7028e55ee6eb06acdfe5e8bb3e190ef56d8eb3ae7dcfab2caa1aafc207f3e3a65c5845201a667d433588614e7a1342cf71293649eef82b868dabd471d09bec727f3788d9f5988c7295b8a872a3ace4435f8b)
(br 141
(pk 9 30 0xeb73a355ea519c5a649f234ccacd2cb08d3edb52abd27c6ff0652e0fa08bdeb34f870e2ec7e37667469d6d7125f543719e7d84aeb6a0f9b6e27d8b0650e8d88d4a29dc4cd5ffd6471746ecea556a4fa9e7a1d8ab3e129b51aa15177b9d14ebdc11e7c8663cf77cc6261c4330515fee1b568d8299c32db095f66e8907613db70e7969407ad45552fa33a84c43e639a2cf8d3a3dd0fa634f9d0b53276a28b8ffaaaa2c5d877c5ba16a754214a16efabe4e3ac3f37fb76133560ec77adc5ba4df1d7d449903e5c21695510efaa5556ec11bb327d23f5e3f656a5d04d2aada4fcd693e6da7ba84d2b21f9b38648637665128b417fb75c4b510d2a8d738b667d8edde3b757e3f659f5ab44e5711a2ea26959b7459a1e7dba29d041eb69a6a14fbf8470d28f3c254bb563fb748c508df47f6a2644bfab3d04ae14bfc25509a62ca10f0981fccdb5b)
(br 143
(pk 8 32 0x1bd4e35a5e956d94f62c2cf1b71a972bcfa249f4a9188fa256de52f8081f09dd41ac5e4dc6ada5edabff9c1781eff6dcad448da109f4db4a27109869ea2efa95b6be08f3e6e73baa3ef2a2aafb50a946e6d36e0d19875653c9f95c5069d480eee2c74034e9eb3dab34b9c64b5218f264751b778dcdb3ccdb768d6ad165f50887663a805ecdf7019acda7e551f3237175f7b37d1f516031de8b14b48d3255f4863d3caf95ffe77bca897c469f53c831f46903069b674e4e5645f3a5ddc35a8d7d2b21e7c53a3eea4ff94128cca2946154acf1a74f458a51429b51c5efa4e532192ec112ba34e2db57fa5d2b4d688766ce06a654f6efa5e14bca5d9e3d50b56eb468a313a3759898eaa511d42e70980d62673a9525714667c43792df3)
(br 133
(pk 9 37 0x1d7fa74109d3146ecd059e89348f42621955d6c4ee3e8f547094294a850cd187876aeefb683b62470ec48d5617573193bc431aaf67529c6ed47061d23bf8953bfe3fe7f8675553f1dd54e1d9a0b56e7421d3198f5bee29c1f42ddf2bb8a2415cd54aa33f8ffeca106d8553a550b07cd6ef8bad75c47e693ff380f691bb75a13b3ddf0563aac512a152bac5c1dcfa8c9feb6d8d24b8ea867e5e54e46f20ec359d857310cc4473e0f94d4fdde8300e0f9a5973fe546a9df682378a70833af3d5aea3553a5d9e12a54ee3f015d6db9f1b7170eda48bf10e9e87588864fd18788e3b8154b66a3317f1fcb514efb731e88f8622e3acdfd55387a359612988ebef35b76d221b3d46971eb8623a56a9663b44b86d5a0becb57349c9fc62320f5988a755a1870deb32ccb54f99079b63f2344a8b88de52f71a219e7c7b149f36a8e9549dc47e50cbc12fb92cf62379390a2ae876ad16bc7ef28ba95de071ea5e6d886fb119856693bbdc5452f0e90c5d50cf84c5081ea9c91f508726f12e5411617f13e76d238cf8e4da97175f6a34663eb5f)
(pk 8 24 0x510219b5ce2f40b136d0e0dd89b4a3b7b389b2d434ce6421cedadcd87a864ba758fb3ce71936e8c371d9b4435547d47433e2f5b56718ca82fa1468cfd4e3ab77c72239d4ea3e2e96a389d4f83d45ab40ba9e8a337a3e574aaba0ddb6d60369562693e81edb218eadb8b5f0d25f11ddf779d92b0a21d04ed44eb9c9f6d731ca9443770ee32fa2f8ee7c95415a865a639739b44373f21fe43338ec743da3415f6adce0ae714ea3fb69857ceadb438feee3a19438e8fcbedbd1f36b9e7dcc175dd1a9fcf12fec0a6d327998b33c32369ebbc0f9b6790336dfd441a3a9f621b4bf468b4fa56ae9160f128da7532876b3a9187ec5828977b56ea0d0481caea26b678ea7cee6d349c80f770e6566da15b))))))
(br 120
(br 52
(pk 7 24 0x33e97daa9f414eb85a24ff8c6e9b45dba225b5369f45c0e239931d0c63ff34e9e6316f00c7975990173fdbb641d9f18c14eb69669e6d806415b2fa949f7499882677455a9414fb368b90f577c5d45)
(br 141
(pk 6 19 0x87eadd50a884a8b8755a90852da84f6d459d7fc262ea29ffb545f5a5dba876bd26fb1974755e699f5bb67377be598d90edd45a0a284b2b043652b45de4228d)
(br 96
(pk 8 26 0x18c25051013ab28bb9ad3c26dd4515f8fa48a335b194664e573574a442f00d1aa799194ba2db6c217d6e90a95cd49ca2ea0a5eeaa251ff2f886295b53e82978298e4f14dd6d8db7f97cf67da78be0a5b6494f4fd9114cd54ab2927bdfbaa5bd2f639b0667ddf4bd04434dacf7916c642ffdba32e94f9989f2fc33d22545d6a1936a8b0a3cbe6ec529718669e51128b5175084e2489971ed67)
(pk 9 32 0x12e758925f5667c644d54bcd2109d5170cfa8b0ebc99cc8226ee361b4bfd5df516edc36ad163a089ed1b28b4dc4fbfe26d6af257542ddb6a3bba75b23390d132fd275d92ede94fff23fd6b2595a2392eff1300bf51b527b7be42f762d894976ea2d2dedf805cf68521288e37692dd5ac4cdf08512ae9658da47d179fe43248b5ebc317dd2b94eb2516df84dfae2dd84a15adbd6608f6c6c370faffb3129f0ad52b747ff555349d78d3edd6d8ebebcd4b24317d2484eb8b085d53e264b112db9be0bb5137126417c3c6e9f056e8ff6a7d45a6c64256ecd36717c22662bc219f377d78dba757358b92e9354c6ff131b6f6ef944227fc6c2175d93fe841d210a5bb0954264fe198673ed58744a0a4fd13fa84eadae1874c88312333fa841ea2aa9f17666a12822699f6c8f3b52fa5dfe3a7d6719dd774b267138fa79124bf1c69d4742546b6a896ecacdfb1a56132e88f323a02f536a946e9bc6cad1b6dacdf4b78c993946d4c90e80b8ba19670a40044a17b766e8443395a36575df650cb1abd36fd359a65b77d1b4ad4a925ac5))))
(br 160
(br 95
(pk 7 28 0x57f4bdbd4da5b6bd49d220a49e574b571249a522db43926248db56892bae4c64c93d64d26da4e9100d0f4f24c586333711769133cad279821c74319cc81ca7c47c63750c463267eaa549e295fe7a5d4217a3443)
(br 119
(pk 6 23 0x19cce0b33ea23578e50e6d3582886328b8668649133ff3c671484a19d24b567abcd266699d44dab175cea96443372a99e2a568d)
(br 112
(pk 9 34 0x22ba825277da23a9ebfd265d53fda5cd120194f7d488cbbe2091edb0d4728aeff488efb7491973149dfcf31c687dcb0a6ecbfc32bf22bdaef8cf93a61c5f33cd865966e33cac468bbaa3710a95129201a0246af9edd13913c34da08df2e1bc6ef2c09c1b03cdfa829167cebc31a90bfd2e221b98cb86fb74fc1a340be52bc24488923a5f150e0f4ac03a18645fb2599b0bc6a52274c6c72e1a49ff15cd0e21d37d54348a36fd35b8632ef85fbb1bfe692e18caca3e7cc65f194943a6ea72872b13f96972fb3dc373411ca15a4bf50e9b84e2350a3423f95b2096d368a252497c92079b912bfe4b709312bffe02dc38241959fee6b62d90bc4b88a437494dabf77c1f02703d6d1ff663732dbee0c9b019bfe93bee96fcbe673a87a13a3e5c0f61045df35a3c4a662ab0c9045d5140f8744e5f71054da56b317)
(pk 8 31 0x671ed2d836fa447ff3a5a40345cddd7e658cd6f1b860dc4f560173767fb6c4745d54ff61551ba1fc9b4ddb4c338922f5f9f6b724c2f323d467148c2aaa7e319311cf6e31ff9b6e196ded392d9edcda6988e894bd3684d464c4ca7ba644a780b98c520cc4c6e0dfa8cf18524b17f96cf045df821ba49d7a7988a5b578bb00faa6c017330a5177370cd264e904ebf199b71bcdd8cd6c37e5836cf00bb998cdd22ef8531b0b7eae90a554671300dcccf7d77c649b5b27e2a2f6474b383332d6f1a9505cfa1b7ff240345dc311c4da9f8ec833f3cfa8f6fdf0cc522da49966a65833ffc6c28b8c8bc430d38c27431c35a996b2a78db5b45dd5e43733731317dbf6737ea7d0b3ce93781bfaf4b868be10cc86a1924b6e1886ef999724852e9959644a8d))))
(br 80
(pk 9 30 0x22428f25ca9ce6ccae4ddf398fadb10acba4cce74a32f78ef6f8cb0e2d4ba74a1d9c5b32c492ac39e8d0dbbcba5c36d8dcee0a69b9aeddde088e4da8bac9e917596300cce4350cb3ba6e97d85012d8de5ca73230a2fe316ec9a6393745fbe91acecf2888cefc6d7858ac9646fd1bcdaa15799d65877e162bafea23fbf2f044df911358232b4626e4a250e8b9b5167d6e95d6ac3d6373792da2547b25922777932ced421c522517a40882d0c32c22ee17e865e45201319b9f5ee228ce8e4b3eacbf4e76f9b740abd0e2d527a4436e9186973dab389f7708dee574968f7266b954681461b274b6c722defa863cf3372dfa20f08c671a2df9bcb1e86f172a76736a8411bc9e52c888be3cdd5083cf31e8b8f5faaf1bd96c26ddf8339247a857e5e1e8452b460aec0d936b0a2dab1bb1a54467d51c6f272e78a4772f85de3774fb9a886c249ed7af71eed33e846b6496572649b7cae914f48df49c9887431df74eb163b8dbc9d931c391b0f6ce7916242d71a4a2c9317988b24d269917938d0cbd59ce9df59088d1c783d3e3aa1ba4f6888a3c56f4a9df2fd6a5741116a19c7a2ea183cd3055922f4a7cf42ff0b3cce25)
(br 60
(br 76
(pk 7 24 0x451b56cdb15550e3745c85ce53e6dc9175feee9726d0e391de619b7c9799a8e8dd36b7f193fdeb26950c16fdd14b24bed3f482dcd88c5bc64be349baf4f94fb7c37d4eee1bc4a954bb4e666b)
(br 112
(pk 9 26 0xdf93e5b109f7e9bf3fce366fd2c55b4ce65df214b7630efebcc2f66fe8e46ce94dacbea2e5bef9bf40c6fc5d2c567b51a04f1b0e5399957a5e4636dbb4df17ec6c232b2f246d6c8ddfa5f6f8ccb6aa97a02e92fb191b8a452de152a1350a7c84d9625f1b36c5d25a2e5f4936ae552a258593cd3ff22d96ec1616775252cbe2ae6c48a5cfabc9bc2e9105c8d05a64fb69fe5492323321d6d8555644a3bf1a34cbd65d214ff2090bf4c539478dfb4d151e6d897ccb7c4a46b590311582924665b26ecbfc2536dcfbe096a71bbce5e0023fefd1e6b9512d6fb6f7f9c9e8a3c6b45e91e8717c67fe1b99369cf745fa2af4b21db7c0497b582f409c665fd24dfc21c568b8e5b7cdf35f902cbd1e1b1ffd264f74b99accd46e8bbe8a461df884fbf17ea3a0f912c09e5e1cba4526fc4cd79657a8df2f88ec81a01559ac1e7f1be5f5382919bfdd28b97cd3294e403059366d615543895bb67)
(pk 9 29 0x124978cb3e4b0ce6e49ea844625fb56753d4322f744334864ef307b16d322ce4339dc65cdee10d4adbd4f3badf7fc98a1d339a4721cce9a66f9a69b2fa088e6b2ba92caefe37c094f4f69ac65041ea3bc97c46e1a9414e64353ec8be691a76a9146a2e0addb1be3b8c978ab9b4588e0770d17118dce682966d452f92fe9489ce4b1bbe261df4fb2c12a16fcbf1ddfcab078bd0029623af19cba0cbb90bc946bbe8bb74be219bb8a238be674969d479786f8cd682695909bea3626dba832f8cd1704e3e5eefa4897887ccf439a146cdd53d05f65c1fda60f46b98e52c64c46c9ee934a0a36b6793f8dd44bee1bfce6ce195b0ceefb2a2e12a543e11cade797b504ae87524b7162acf4197734a0a2cba8a33d91ef8c3ff7e0597e370bf6765a544568a2f400d785b7b8f428cf2f84a7a860a332fa2ea109365bbcc32ca0cc95b16e292f0a391b937d1475a64da4a9e267a157cf185b191a7652c152e393e87b14332f7f8e84a6eba51e371ca5fcd8d47ef8438d88f93)))
(br 40
(pk 9 36 0x6125e4df3ddc3415977f0a84b15add19a677c14c98e51e4b7a58ba51b29ce440df9e26db25e8180a826b45e5e956ed37cdb50a3c72f685f3905509b65b731775626fe345a0b7e4b52b769520665489b6efad514746a4196fcc937cc4f1b72474dd8ec52aa2209b926ddff26ae20ad6c13917136dde673a32da2ddfdfd90e83640d2c41590572fc98ba5f8e4cb7360f97cdbfa6d65bc9b84e373be1425c27b96a415d4e856d386986753a8dcd3e4fcbc0f40c5d2a75b3dc6a7036b2a7390b6f693737cbefb36a2e37174d33dc142527292c72db86dc5b7b5c8df7da15b4eaaaf3596a39079ef37e551e7a1455e3fa7cda130046e394796b37c3632684e2fd2de7ba87009648c44a3c8f32639715cdf606699468f554b7a13a023523265f45c6f052266f8e65eaf037ed66fa3c6a75e88c6bdff457b9b53d6ec759c3beafa9cb15b93a3175bf50994979bd169567b0084bcdedd8f5818ba69d1a58c9c6c46ded51b09a6d59eeb26542717428fbed3e06c9e69a088d8059f6fb7e51cbd8d428f1bc64c2212316f20f051b9949faf258baef8d72517209c8d6254a9d31e6fe6cce7a0873e12a2e391b8baef822658d83745d6f99c151e7bbb24f6381)
(br 30
(br 190
(br 95
(pk 6 18 0x498f55818b3343a9e2fa9eab3aee8eb8d67a54319492467204709d4eea3bf96f9bc21a4d08467b4eef716aeb2e3be46a18d1ed67)
(pk 9 29 0x39944664dd907e5d43439bb4f11c9fe9404e98a4fc5814cda16a1a0c7e1edcb45bec1f41a860b5b3746653553c67cd4307df67d439d2871bdde1ffe3747f9fcdada1cd6fb550724a2ac96aa3b1bec264d879b7a1c1efb53dab45a2f499d557c11a1ecf924de310d44cf6f96fe5aca7d15168703aaa9f170771ee11fac92eaab3466d477da9fdf016515f27e49eea7a2ce4dd43a2c6069f05a2ea336b2140a5dd652eda84d474216cb7f981ffc267d16e8e1dd6cde7ff7c722d6852c957a4df1ce8e131ea8d4f6e81d81a0ac1392ffca6a7733a8d0b83edf86d173d863ff77a177c2d9bddf6fea73a81384cecf54ea38c9dbefe49e91f82cda024dc544bbd427f07ce9392dc379d342089a7ed964f83ea893cba29ac4306f7432a326d5621bf4d6aa0e2dbdc4ff4d3c8d4888e7733a25d2a232aa6651efa86498b8b60a330e3a524e5466dac83c96bfe404e2ac26ff3bba8bd659fcaa09e7c55d19d4de3bd09d4659f519dfcdf649394158ca29ff16b7d43a3c780275aa6daeaad1da7168bd1a926f865a3bbec6fbbc00bf5541104eee027a116fa0696013f51331ed455d1a34dab3809ea723))
(pk 9 33 0x33636e83c723a32a7b8a1cd2e60a5b01c39c6320a0f68ad9a5b4aac7d2338cd0204e3a911159ee3fff50fbb59637d2e60626f6a5bcd7ada9376d24e50b422737f99c73b506626ddcdf3febc6dacad4c66503c0922b15f50cd96329d7954e7b9e9d73c3acdfe2070ad6e82205a7a1e15844428d4b6a3303b3d036f82664da70665b34a2c746a5027b8f66fc6cf80088b32b3955381dd2ab17bd5a742b9539b19ec151a6910d16656de573eb1beb7c4687769efc36b7d2ec6aa64f21564680336327c68f67c6daf86e8c97a8049b957e87a112545bfdf35309c7746844efd9e5f1dc0cab1b9ad2a4b9bed5abc6fe6ff37b9bf02346dac507ae93de6fa138eb386f96f08e9751377fcee67369469b92808061b5f628666ed94e9cc662c0aff0227719262e1b74667635f1b50e6ec09c8b3e7b6998c25163dac9efe34e880be2a182399dd1a692be17a096336f81728fa4939e24a7cf4a3e9af20bc5c8bc2d6fae1022a9cf622b016cf7cee2547a84e62d4a20a0f45c728a656343aac04e3763968e39c0c04f5e08ad565e9bbfad39df0afa8c99ff1a4681384ab2816ec75b56723))
(pk 8 21 0x2f9948e929f0f691d27a829a5f47a6349328291d8cca9207e367c77ef8effa8928e0b9c9aedcf4352bb76950f984bbfccd4f50dbbce8a02dd45b6a4df96dfcc0b24f77c5da5d9e0a326137f3f9bb97ec832ee6546a24fb5fa809a50477b23d6d146faeafb702c7b1728a7c0f97c661936d7ebb864f4a39727e48f2933e9783c64d445d0a727a0946328ac6ea4bc7a470a43d97679b4eaee326e931a8ec8eef79b32e1651b1b3d15e50b45c5d6cb2779b53d150e8b9b46e5f74abcfa1b1f7ab5e87da37ba35011eb389bf2a25))))))))))))
(br 98
(br 194
(br 165
(br 135
(pk 8 32 0xaec6536ff0f17e8377bed54aee4acf09fcc07997d30c261887f52d771399c9567ed78c41a9592daf42318f028c43e323957a3c88a5e55b1be3ee8f6296462fc38c694d2ea46abc2ae2a5dfee19add55fcd362ecd2a79b6ef528e426715c1a3dae8d9179d2bb3399ce2666617700a655f66da053cb2c7f1a236fcc300d0ecf529e5963f67a9798528339ae48e62418341e131f86bafdde810b54cb6d80f41c38fc12a7bbde555d495d15f6be23e11187feb97715ffada40a4a7225615069797e840f8fc600cd39f91a59d78e5af1407cfdf4e4e4e626bc39c35744782f3c0fa9c05bbc923657692ef73536cc314e9a03c98cdc4912347c1130d42e73b8eb3cd213750a51e6d8b)
(br 141
(pk 8 28 0x2d51e7f07d0647e59ed16693ed49dc52f70dce64f4bc5ac5b200ad332eae2db6608e2d87ecdb2e4db541ed93e9998c4d4f0f43dbfbec7f0aea21b27bea021923b0927c6e1a570e14f7db370d13a3d06045a5012588eb266a5aa56aa6db9c27ba53ffdae20c247e4bf88679a5ad2be5645d50c9e9577e1eb6c8f130787a2188edfa02dd45c38db8cddff5302f590982ee966a8cd2b71588641d9b1b8a2f3)
(br 133
(pk 8 27 0x35c525bee13595999487551ca273a57dc9575c2795622ae6a92d895f84af43e581f420c9d32a28503cc415843e79637f248cc79547fc323d9afd438ca0560d7dc150100cfee6a3d24f0d5e0facb6c7bfc8f238f4d2e1886b923d94fa7fb69d3468d3af495221f48e360ea9486f62d4fa6b77b0a4adb7e8cf6df24b5d711e7b699f5af647d871d64d9af83b5567ccaa66679f4641ee5e64ee8db2b9aa29ff139156ac9e4ada6196d81e34c296a8d6de0fbecff72a52f8db1ee8ed2332b92bea6ba7bb333c4c628b64b909aa7494b56ba041a0747d5dd)
(br 143
(pk 8 31 0x1fcd1b0ad8747b0b8adb7988af9b6aafd4047ddf9cf3487238470701f6ba04261a23aa986231dba027d2fae66c89c2243f7b119ba86647b1011537d00c9b8b36c7f136bf38e76dbab48274a0a5ae3a15a3169b9ab86653497cfaa55ca2dc566d3b9b79e29d98ca9796e837788e25eca1e33e52e6b5465d7408d2d74b19586a9cea4b2a78fbf877536b8db650577e123e5ca0f08a6f617a05af663b9bf54ecb7f34c1e24f23b368439f5bd4d966da2e3c179872e6794c11626425daf367332c4ae330db9b18993362770dae5736f33622a600e94233e8cb481e11032cd628f9f79e788fa9b1109b3f8ac619fe2dce29abb7392bffea613fd9d902bf488df3f82b9aacf34ff1911e6dced70ed2985941147bac5)
(pk 9 32 0x5f869f4e95613d964af0a026d806e183f0e25fc33f00bc29392bb97179679edaebe6bb1abe281eca24906c4db995148e8e26ebf46cd26dd02928347e773db5d9f549b0a55391a5fe0f7941b89959e8bce24cd97cdb24c3a29ddce698b11391d905aaac8da71dbb5c7e0f4099b84154712b1cb0a2c165e6973aa7b8f24e0470b68c462c3734db3cdb1b63b7231079188f5c9dc636da44ae3d95ce4daac525635d50a6788ec8c345556d21902b2f82a360d5298db6e29b5570c815c530b28e49316e75936f52a8d3c20732b3400ac3c55ad41a554da5683529862d654cfb07fdd1b7f891536d87e749b14eac9c0ffec962196e0f36ccacd2349dfef60362ce4234d9eebc2e59781d2e9173991fc795564286dc783d961346d578998dba1d251565eb32594dd59aaba9c5bf841e07c3bbd53abca63936bc92f8f7155bd0617f0b98cd0e8d986e26d9383f7947b4db70f4e5f6f9189b43a95a07222a9d27358e5c5e506b528fa39176651c292ceefea1)))))
(br 163
(pk 9 30 0xbed21e87068fd2bff417310c57f2629160ba2c328714da7743d8257d8a440f650fb844629de4ae7fef14d0465cc5e03cc851ff9c8f80bf9eebbc7f75ff1ee11eed23ddec8f91b9d020b64598f9875cb5069f4c505d0e66bd91f6573828a748b6859dd2ca4ff8c62d723dc2496d3fc3462b2dd779b5fc7bf388c14cb9e04995df3d9b621abf36a568b1143d6ae6cf3e8612d57ebf62917382bbedf0621e37baa2824aeaa071fb3cc3793faf9f5ce0b8c10c3d8d671b1942995f09871a857cd232cd36a2d65ce7b0559fd9e566e777bfc152f459958c7bb1391a44cb9594100d66cb0fa03c6a50b7c204d5920f8beabf62ff7b98c6be7e3983f0b3cfefb65a4aca3eef633231aac8cf62254c53986e44659e6ff07cf6617f1ed94ae0794ebf46f74495f3ec8cab3d9c8e7ce3292e27b3288c32b23f11a365abfc58ab0fcde266608c1f1879e149d319ad9f38f47d893180d6542cb47cab16870991724e67ba1d2473fe3fc5f9a6a577d0b5903a3e697579c29104b895cc3552c918f5127b3eb5d16b35f1882aca2cae1373dde9)
(br 169
(br 145
(pk 7 28 0xe649ec15af54db7fa3ca6b9329f7e4927e4790bc9d6eafd4afd48b5d0b07a08efade4e123ce5547ab97788cf68b5f3ec69c9327f83ce665f68b47ee9251fc40f7f995aefb5c97c725348d99228b30d5ecf32b1b88e48b8fe70fb3787898a6e343)
(pk 9 27 0x1fe863f73b560d36cb306450e9ad4d1e45b234f323d96e6c2472cd1424e619c354ff6d9ccdb4188edbc6d82327f42d8904679c594136f0e79cd6a39e15995cdb46a9ee748b3d14b5d73989ee874557f9d7930f74cb0e087437b1fe318736d4345c2e23f07bdc45c2a1c587fbdcab457514eef94db5cc838f4083d538778806cb42d5517243121d6b243baee6ef0ec78db9e7ff123cc5b7a4572e632ef0571fb24d559399962c7b61a78c35718c5af2973dbe3dc11835c4128db58167b73bfc7e8b36adf8a725be929ad2903dee959568177913b3ca68b14f75ab2df823dda4b3d47bc906ddd620f1bcd2d5a2ee4658a3ddec5f86a17ec7fd55df34ae5ab002c02cb77994e4d575e33d0525d64f1e413dc22dcf694a94da49d6a2eddefd2226ba7914614df3595d5567d3c1e7ba1e491130a990bddd71ad0b7ea4e95bcbbc222feda810924a3cda7e2abdd5e7229ba98687489eccab91cb5ecc0f57b7684458f235f))
(br 164
(pk 8 23 0x232cdfcaedfbbc1e7b1b5d27b40bedbf778dff497c3f744796af34f13045ae078fef60d7d88d0b410982a98625cf4abcf63d996bbca487ca4925397b981e2fbfcc342c1e578f3f82a525373c67787f6fcab5f2b8cb9c15ccf6e2e953c3dee18f491edb2297ba50aca6931e7db6e7b3a424436bb8bf492aedf8379edeefe0d318523db516b3391f7d25bbfc2783e8595de496ef1197d16dd87029db537dfcfb230bf94a566da3dce571a714269783dae7b96ac743)
(br 184
(pk 5 15 0x24b93a794df746cb51e8ae0f36e6bb28592d72ea8aa9cf7)
(br 166
(pk 9 30 0x15649d3cd5e9125e4920e4d5f6a7d557e21995805ff1e6b3d8fb92834b03f9c41a988630cc336dcf64c514815f4aac335a95d28f2b1f9673c178cdfc8f65098a61feba6295b8ba514d6f230cab3298a28ea56e2f6961e8ddd02faae907dc357ae52239fa4ca5bbfcd6eaab29d99fe13ef1ba593dc4b00c7c588f0f0a29bb8efe96dc11c8fc494c2fecbbcdb995555d92f6192f0492ff28b10dde654133024337f679dd2ca7bd889a7beeeb142fda79582f53ecc8aabba04c8ba4afcfe3c4be3df71fa528d36edd299eec4d6575f17cfb09bbd1eb3e98100dff2af3ee342c8f0710ca6832ba361371318aedba05065592cb709ba7ecfb7b24d99ad1645e73ecf6e25332a0c66130a7d9135fb117cf697ba9ad0b59abc5395c0e13739882bbdfce470fc9b6e229d02132b83e771f9f4e95992d2b1f966132ac904995ec494b2d5de83067787c0941b566555e18797d16536ec388729b988629d1f3f9957b888e8f554adfe5a829b6c68ab343)
(br 192
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 153
(pk 6 24 0x10b36a5ee6dfa4b5437f147bf99426b374b9cf629e7bb3ca6be91731ff18e9edc5d21373f929eab0529e7e8b7d8a75befd)
(pk 9 35 0x10e0b84f0ef75c99566b2ea49c6e23dc8671cb35e090ef63ad38781eaeef8f7af47b754aa7a4e2fc0a594924f0641ac9921753c22b89e47f129f22df815add21f8296a5334ac9f5ce219af1984b90af707eaf7f1ff899514c553b752b74852972ad7d0e02b0bf9076f9ee958927d47bf94d7c01f4abcab438a70f1854f00c43417f1f96edfa1c0b6fabdfe920f956e93ddedb459879ed85273316e0fe7f1eef83c930eb23dbdcae3dd4d2b0df2f23ebdd255aff97e861924b494aeeab7c66872d52f31188178debe4b4a5d4d62dcce48be7e0f81cf62fa0c52cd9a9e1e15ff91bce9a0c85f0b2cf72566ea620fd6a46f3ba15acdd547038794caf1efe9173a2c5382b75d2c70b0326184b2792c0e577142c7a8a7bbfa08ff4f43a45fe38bfa4486c6e735d0cc62fd3fec1ff496adfac852537d98828a729fd572444d60f4889814ceb1a9e8a3dc24966a6b1fa5eaec0594d0ed5b9dd4a526b590f42de43f8f39f75fcd7a18283684a9e87dd09a4d991e93998fe50c86dd1930d0e30c3a4ad5c480b9781c660f7b3caac47b6d794ffb02f4d573))))))))))
(br 166
(br 185
(br 210
(pk 9 30 0x1e3d9cdacfe59c3efd24f72f87b1d09b9c3d8fa46fd7dfa814db88fce4e9198f7bae28ba1ca710edd1987c818bad39dcdc775929ee9dfa1d2f0e7bfbe75259d957e0ffb27cf67487bec1cfb4d956fd3fa2e771959513ed7ce93731c398c3e849b43ba514be4d8dbfde30e4a74485e373b93e6b43bbe3777a2e5f1cbd886b36f90e8d7fa8a2e9f19b9cdb63456ed0c1cfda6cb3baa1a98a7c9fd36377824a621af95c0e197be0769caec6662baf63b90b4bc67a73a66fe1384f77d05657afc5f9137789225f9f37e9f3227c5e6e4bc2fb7cdd2c9bd1c32dd0f0cc9fc7d22964a5e8a6973298c83c6ee36669c43a1802e5a8b517905d2c338c8925dd43aec21b1a7d66a1b88ddd32b249edd4f1d4899426afdcec6373934e17fefd310cae376fdccb73da446684fb749ed665f3f8f)
(br 177
(pk 0 0 0x0)
(br 202
(pk 8 19 0x733d31f5cca6333da522f06fa566e31b6ee2e6534da49241c0fc0abf3d9c9f6378d0ab77409ac268729b9a2566cc89234e40b667f6d4f6aa1781c729e9a0734aa391bb4e817786ae2b2893ab2893b96e03cadc50acf68124d9af86e6444c9631b9ec7bb3e917d4a938cf74b308a2fa7af99aadf17fa46e2ccaeb6b126674c56ff4c5fcd8f36ec6728123d7c353dc8f559fc64e4d2b6336e57aa40b5b75659a8ba6d0fbf067e9b750f43)
(pk 9 29 0x286ab37f02af4dba4660a377da8536371ca825a96d6b0342c55f57a6e666c0a85f67d9c8d66653b30e456f1b76b2994e3ad769ca8f89f55dbe57a7c7e832d4a6c0cf6f4c949cb6b4b751c9f29b593fbf50c6b37178f4dcc720a3724c6ba464e7c26893babf60129605f6749ed123f14e2f50a2251052df66fd99b0edd3ed3fd27dc483e40d914e8635accdc0fabf036d68a7fb86eaf74adf03aabec1f15bc539436eabd4e563346e538fbee3529bed3aaa25297d943a16d41f14e3debc87b7c2f2df39574dfbf902a1abd55066b3f8a70560621d5642e0e5babf415a567f4196fd59f3ee162d6865e1d499fd8ab69dbf598f6f4ac0d0233bd9dc14d912f0583e8566dd067b60655abd55015b4f6faf92425ebe769f3e2cdedd2b4fc516faf9f733cd0391644509b742b4159eca6afebe7e53cc8dc2d45bb9cbe04ab48b7ed38ccb2650ad9bba1cb746e8ab2b32fa7d8fa4329f7da5f438f))))
(br 95
(br 226
(br 174
(pk 8 26 0x7a657fb6e87531262aff9333a2d53d917431ccbd6659e9c97d08be37694a55f20622b28f4234fab4e2fd986755866eb13938f96b4f20c7e8b518112f33e9127178cc336550aaba54347cce111ba5f2aa7d160aa2e957b7493cab195658d86672f50da759baf353a6a557b1b9cf84f0d5df4181d16256b9a95c1555477dc6e7dbeeea574f82a45d2372f9b75957e5957e5faf333ef354320d2f55dd25f432b1864f9069f5f2bce4679360136e77ddca3f48295e6e2fd0956cd3a681001d3dbe4bca38dd6f95e0cf63f7492fa14b)
(pk 8 26 0x1ad6fabf27c0aaedacddf6d3dbe35a5fdf005677d6a4a619ebcdbd93928dbc27088b5bbed38aebe97bfbee16aee6dd8068e59359d0c978d75e8941abf5114e7f51cb7c1d2566721c82a8ac9a8e6b9be30d667d7dcb3491764fb4c26f61bad4b52c0217bb5a4bd64cfe29da7c0ca68901ce7a833584e579f06fb5d59b4ecd7dcbe8701fef073eab5eb359349d09c88b75a72bfd96ea396ff7d4324414fb5df3dcae0df6bacd2ad7b62b7dcbee96b06bb271b455619a3917fdb816a396a5ba3f1ba86a2eab267f4ae3e3938d75669d347d125bbbea1fa62aaadf7606dd02d474271fabf43a866dcb727dff7e17e5e572ae84fb53c9fb7cd6dd25614cd29de990e0b2f1d35da574492ae95e0a97ba6c85f97d099ae9b33a624cd50d0c6b6eefe04fb2ccdcfb330ddecb273e6b50dbf4b))
(br 210
(pk 8 30 0x8359e9cdd0f8f458e50e37295edae90e37ef6fdc48f4f9ec1e872cd17dd56199de6e397143b7e84ea789e1056fba1396a7b52c7a7d16871bbeddfc9cdf23eefca4a7f480fdd3ef460447eea9e5e8be391b81d1e7e19beffa516ebbe3919acd250e832f9cfec0f7d1bc69d28b1ba8b747f3377ca653812b67c3ca6925f14eef9fc6e3919b59f63734d64f67f4df4d68aed937b91e8b3990dbf63a1840d1f2f593419edc50e37288dcedca57f3d381495fa6ba382f1c872538c53e1e1115f198e4dc3fdf9c984f0795dd239711b917478f0e46f16df2087d9fafe31910cf73f87253a486e630e0fa1)
(br 250
(pk 7 23 0x11a2f7dc7bfd576f4d6655ef94d64d291c8cd6b1aeab6e16a7a9ed35a876b5be27facbc7241b377cbd2fa6f85342777cbd8f9bb43559f74bfec55a4b44b7dfc1cbedb77a65392f1bd0943813bfbf)
(pk 9 34 0x207ba8fbbd09dd6ab62b6ba05bbdc4167d473d8abb7cf74ac27a861eeac3cbce281721cabd516df94ecc0ffba524fb6e37668f61985234c6b2627bcf9fadb92b3a67b22844268d6c96a8c4f7de8b3a46fc4b3536b0ab3f54f7b9f5f26b45932d49eef4c1f3f2524c38cca6e27e1bd09664597e4a7dbc93ba95deb2b2657038fdb15816337dd060bcf70cfa9ba3edfa85433ef0e5bfc6bc925f77a2ce44aea0128ea1b740097c1bb1150dd356f51dba0f75fbad4b6b44be5705657f09c7b85674efda7778af5f0cd4f1997b88f7d2a180e7bdd17ce48a6e4bc3caf856190de0fee19924735f5fe06c025950dd3667497dc41ee992f578e684d3fa66dc59897ee8cc5fc9ba957a4e9a85571e2bd6fbf64a4be8412b34a4a707df48e592ac9ee9ad2ba949d27d85ebe33553f8a7b7c85e6f8fd74f7a295d4f57e817105668e9b7ce4ae96f82d45477ddb705eb7fd311a732f17dd3bf3a6cdba454bcb534d034307277d1a784f458dc97eeadf17e0d4302a5e66726fe28e665f0c35f19bd3c0d4345046a94774e3c47acd14f74a5434d6d543a3efd2dcf6dfb350204f8fa251395be3ddad57df))))
(br 77
(br 221
(pk 8 29 0x3fbd42cd35a064aaf2fb89b70a739053b5a52a3baa859a8340b741e1fd797cdc92bfbec77d3e7ea11c942bea22d605f72bf35f71e3763c9fe950df7221b92bef95d7b853cd4bddf4449112f9b748de7d06f4dbf5093f0ecd45d436e97c333ee7d4ddf2297ce43f1cb3542db9819dc5f97bd3376bf1eec9bbf6d3835ef9f79a6ed0e3cbf17c72fb509060d5eab3a67c6e81576959adde29d6639338738c50c949e88867e246fcd8c6729fe73870e53e0d1724b18867f47d671465dd50c3947dbe2faccfe29d02ef45c72334da7d439117ec922a669cf6749c83d367f28999ac6e5314ee68750ce61329ee8a69b2fc5c5274902a6f74b)
(pk 9 28 0x9696d67f2f8d7c5294df3dbf4395ba8b944f7bf50c6b9f235a8193f6f9465e3da224f97a7e83e5312ca70f7509ff4d2c0fd7e44409d22ab0a707e6803a37bea19fc09e4b5e2bb632fa4453becdfe784d64d34d69bfb318a4a86efacc1dce36a6df414b4a4fbaf669bf95a5e445d60403ea7cf92cbd6eb184c1e2b79b77a67f408138c707f71e27ebf27e3cc6339103fd2519b34e6073eb703f1750c6e57a2e293dc23d7ebda750d1751cd01fb7d43872044caf6b0dfbe5be9650dd2538539ad0edd47efc93abddf4da2ea26b6fc6e29dfcbf10e17b4f19b7f3e4bec9eea18e44fc7befa47dad4bf83f2fc72dfb039b711b85ee9c7f23fedc49b49a2c0c959bd7855cbcfea288892c027f0707de9b8b0350ca492fe89297ad6287a51e373485ea19fd068724bba6ef38f7071b6667358fadf45caed424d8bd0eb7e491ffd2df6b4b07f97a3c5e95bf51735abfbf47))
(pk 8 26 0x1250e15f3e5bcacaf337b7bdd77e8c9ad52dccc7b920025765ea3e4b558675e45d0c72497797c7b0082f8b897ae8c42f6bc72558dc1be85b4e7f92bf47b25e8fe943a8637a10f6a1c0c728dd25c7fdcaf77f7e748cc729f6dc92ca4b7c5acad5edf9665ee78127c5597e0a7f06fbbe811ba1c96396fc1f6b28497a8466f60fb7e85abd292df40a86dd3dd728596f99319cac5aaada7256d60bfb923d2cf743a9517d230f6a3bf7c8f13b263384d247e3f981d5439164813f75be39748dc1edf9d350a4a2f36e09c096e85a52d3bf7d3))))
(br 174
(br 159
(br 133
(pk 8 32 0x6d45532c737cb331493da1693a270ce61ed4858fdfc5fcd619be4df2ec92620f8229053de9440ddd4195601d9cfebeca339f47b8232af95685ba41fcfb16308ba90bef8c449d96495f3e0f17f4e55ba5660459c61eb8ceb31873f138c35befeb23149d2267890874322724e4fa524f8ce96649e7c1be4f85c43bdf104ea7eab9c295391337ddf0272d4b3d7678c3eaef65c1fc1b34feefa17c2a383e4b2c73582ee73501a446392121d6724fd2130fdec9293f10a44731c2c3da4b290c49d7690ff24ae3aea51c291890939d92e90983e8583c72fa34c5db5d128599eb352a251f30c893b2447288a523c307718ca059872430e4d9b4ea9c273e4f9853e84d44ad93bedc2900d420fb2cdfc187efa7f42dcd56fa9588c2c77474f10a4c79d43ff)
(pk 8 30 0x672caf8ff219d22f92d4a3cf82f4acd37973a27bd3484382309d656b9df15dec09c5e80e7b66a27192fca200840bf7c7e0f7f03c3aaf54d392e7e4847e700c1a7d4b12d02e63179df970a492673eb93c2fb83cffd770c926493d4742be334852e7b2738505db0c1475ff661fe4f0cc49f73d249a79f8a49c6e0a3ae745e2338967ad717a6b97ee23ae74882baacc4d17d25311380ec51613298fe8927610a2985be940569a2c7aff318333d9479b348b3c268b7f99475a4b3ce33f48cf0acd9f19567aee8291e5a5f512375e4d341a3eef81c16cce33fc3514896716aa55c2449f62b3c8bd4f2c27d82224c91c33a9cac262acfe312b5a9a6ea8b27f19d06453ce613ef3eb3970320b55b315d999f1d09b3f5dff43))
(br 165
(br 226
(pk 8 34 0x70c7ec67ec221a455eeadfacc1f83a0e494cca7b204f6076d4b56badf751ea46292f1a8633acf7597abd6665298869212bed38b381cd7394f25f16c86357e7f4f6db98be6e04d0c03c557043a1c589796e8b25b0bfe4b4eafd4373b999ccacd2b9985ba0cdcab65bca043b2f0fe9e19c58752cc87fa0cfc6e4b57afb0a2c6466fe0e9ed14be83328f4732f579fdfed3a2c6ec2cd6239dbe13da7796150c28773d99869e4e6ae66b4ccd3334b5bd5451decfc1fb35a60e34c8bcc286584d3ab9c30acfa1832b3020d45a8e6184c968acf32bb8aac5d4d2336159a94fa3ef3511cbe6d8c7fcff3b8528158e9d311d95169fbae9)
(br 234
(pk 8 25 0x13606073fb9d066525e66cd11c7b37dd0488673e2c6718a53c2621b1825c543aa6063d9bc979658bd2ddf751d02ef5156f9b8e5d412dfa5ea7abf2aebc25ee7f6edfbee0594f815be92a3967884f419fd9a37938e55ec4077941abd25c434534bc7472e719a4b9bbc1ab7e2c2cc96367a1ad0e5938edcd25375779a7a794fe2df816cd14f97b76043cdbf277f2bf0957afba4938bef3a717e0ce9093ef8ce2b7298969783a8481a39af9a7b3fabc070d1994fdd0f)
(pk 9 28 0x126fdade55b1c08f67e5bcbc3354fda6dd3c120f1fb734979f942a3b4e0f10d9af649df40bc3cb03eae32e2f89164924e43f6eaf94f2f8fc27b36df2a9987ecbe93a60c3faf3bd0d1b8072ae9e92ef1f6df50dccdd8324f4275a387e6eaf0fd2f0d017ce1b99b887eaf0fe5fd3fe1f6055f956b2553374ee9eaab79d293efc5995b932bb35f71db8cb1a4d76337182e10174e2f1987eb7d43af375d21a4919d70fb7c21aefdd31564e331b9678a98915f07e52bbafd3dba3da942905c3cff532a998bf1653cc4a7dbe3345abec905cbfd24553e872f3a24e3d9f95d9653c8e196d8ca662bc535bcdf74f24337f16090a7436598f10cf18f7241dcfe5ea27b41bbd9ec2af24eefe20f3f94c6ebe39353c0e7b1f76a61b3ce35ed395657f92bce547427978cc1a71372bb9dbe25f2426c6df8b5af36c1bd29697)))
(br 135
(pk 6 24 0xc6a2f38d45668b71339ccbc37d505324646e0bf390a057ba159679c43c0eefba834ae33)
(br 155
(br 145
(pk 8 28 0xff871beef2fe7e6f511febdde610fcdd5ed3a44fa0ee23c9f65f9fcbccddf92b4bfa98cf21bcddfc861d3c9fb36bf31aac34fc96f0b3edde9795613dc5ab3e8fd445e879271fd9924c79aa63bb3cf65bce9a5604ea9d7292d0b10db7bbc12075294cfa1bcddc54566ce7b3377442e485f9f897f61ed7bee910a624632264f9489de7427a8956db458759e7b1b9063a8b1bd09ddf07df6377fb20fd241e3d59a2516fe85b89562f5440f5433e6abddf97)
(pk 9 27 0x631e47f8ddf2f612adbacf09b7e692ca486f6734a059e49f1824f60f7dc7eafcd249278c2cc0c6f29879858a9e163f77c5ea5413dfa6a804926f3bcbc6e17ff72dfd396fe69250b29e1027599dfdfabdfc79c6c204e6ddde071c95685b3d4426df83cfe963778a49b702717ec6cf2dddf039a76fcdfe16b78fc82b97aa86296ea4ee37813b57c4178492f85abdfc7f6e879f7391fb41ee23b71ba83c252d98edd14cac60907a17271fabf34c237a2431ffa8a9f8bcbbef70568d6abf3f36ed3eb8de77ecfec1bcbf2d5a73defc1be84e995bc3f3bff78439497d7897fdd4e7f8277dc85df6c0cf69645529c9f63fe2fe24acfc96a0183edd4888727389427f54e23f7da16ab2e63ef751851507045dbbc032277ed579fcea467b33f30e3cd0bf0febcd371557d825e52efbb034499a677dc5e9bda74bc1fabc09dfe161dba5838674b8ff351f42cafecd22ef19a744c3b64fbe37daab0325a5e89558dd69b5c03098162e8bba34f))
(pk 8 35 0x13f2e2fb15bc09c5e8a7517542d02cb4537437b12068847afc3b9659f204e2dfbe77ca6fe318a29ab9dffb06f620e6563c2af043c2859869779a78218cc16f1b8af493f0ee9cc4d8d14c34f57867b2c502e1d029e145dd7edb3433a94509016a3247f9a50cc2671619669fecbf2afdd5ab77c05d9738438b9a3bdf293dc3dd047451b96edbddfbae60913c73c20f8270a6a1d4fc4f209fb0c999e4661bd9c751221b8b6c14f7467ca8e097d9f5cee1a5cae14ef8dd0b3f6813a276151c7eeae609a259328ce9e1d1330c58bd49b302516a7b8e0615c2400a9e9611734ae2f5df372598a4a9e33517b026a9665521b5c93b12bb8828fd8d96f20949979ba1e79717dd6669bfdcea2c0d5f81c74147e8b1b9c8cf928ac0c9697964dedf)))))
(br 182
(br 185
(pk 8 30 0x167ba6da0a9ba994facf14ce99a260a8114e2ec6e636dbe7ba9e921bccd0e3df487b3374ac9b52f69c1ab7d0ac2619ba6a70546e6c33391eca9dbb3675531d24c382bf9666d4db7e45d4d6f9ee4df3a299a943a34e19b64805dbe7bb74fa6b94cde85e114cdb446de92cc6de90a4dadf30f4937f750ee1f3095cd9b59e3a6e7badf6eabf2dc76edfbbc374943ba5b703a5e66d10d1ee8b9c943a7f7c33631b9ad4f50dba3a5ba1cda1e6b94c6f4db7e5729efe2eb352f2df0a39a1288df2760140a13b6b45fbd346b190349374dc19efa48bf29fd9ec1e91067ce0b3bfd23d33f5731dbe6d9b2cd0d0b3a426533fc39d272069fd435995d2f1c9361f42069fc0e3fc96fcb70ddb5221314e1d42a78e62e1c856f74d0a5e0903a9e0f29b75c46693a89d4b)
(br 95
(pk 8 31 0x54e6e2be2ba84c7e21954cd06a2e235acaa740a368ab331037be59d0f74a1c3867167331b7caf1982bdf341bee82bd8c5df5109824fae60a7b3fa86b3a783787594557b7eef5167bb1f48e25eaabecfe3754ecd392bd2c2bc72efd57dd02c2e2b7134bff3417e2f5df04bad7a177dca6c0dd49fdf70e7732892998de2f502a6a6285cfd167fd157e51a7a2acc96890e5ee48c2ffdfc36fbee61baaaae60cd2cb19effb7df725b2c0e691768969984fdba67454584ca7d9840e499d55727f4106baa28de882f69edd598785ea342a840a37e92cec9d27217606b17528a7d1fa846e0b8c32675950bfc27430fd45f745a299bbaa51907a8564ae6959b1a860a43194cea6da117d27255932f)
(br 203
(pk 8 24 0x8b0b8529177d151bdd029338b513dc336f9ba154f1c988668b7fc9508ae377b1ef2f18b7e4939e92598542b2ea0d5bee2379ec7e6e9bbf9261c32673fa94f6cf54ed38bf5c81d05d522873284c073f95d9a66efc72ef82f5346bad9b1b6832662bee8c5c4afd2af3f5eca2962bc08bf0533373a2e93f9b86ee11bac56ea553acf7944f710cca814bdaeb38da1c378519d6714dd6d00333b7c7b16eaa5777c5f9fe8a1e48a6b309b1abcc4151b77d02926d4b9f80faafa453905ee932b350e0a39598ca395146ccc3793165516e6e0a814bd4a871fba5168a25ba774331dea7baa27d749ef09246eb35946c1aa9c72e9ef966da299b)
(pk 9 32 0x1470b1fdd6f99e21e2e6bbf9a67d994ff365be1f26d5c5d64f4190ea6e60b39e302f4177dbb5bee2ebedccaed7e187f516d52a240e5ba0c510754efd41b682cb77113ca393c69f0c032b82502979f41f4f05e7bc5016cd77d2f13923dd0926ccb3a18c79c9b3f1894d1a0d039a505d54335a9e8309a5e85a450e0914c81a341a914153dd50e1354f9bba39319058b86e76d572eafb3da4e859f4f709b8b75066952bbdcc7ea7a847287e93f42618f09a60330878b782e345124dbddccfa737f14e16a5377edd2ef41a863f70c72661b85f82ff083eacd9b43305c10f083f3d226b098a3f6f8c6da78a6f704d2fa18fb0e31391ee2988684e6909ed754e914384c141fbb9a3ef449bdd3eec28d3235f7d8182826dba0c726604ad6d67a4e4d9dd127b2b84cdb99d118db6160f3dc728742726df542a592491b7a4660f669f83732626b43b5d438b83931be352cd84ca2dab2b3491ff49ce298a753b4e6b77d8182b89b71c98f9e8ba50666871b4923f2b81cf77519813b0bbfd210e8f0c5593171b6860b97))))
(br 190
(br 164
(br 153
(pk 7 26 0x22fda2e8377893d7c9205b2dfdfff6ef579bc5f573a799ed02e27a6e97329f22afd6f9240b24c9dee318b92e61a4afa2449e4f12255ea8f72a9d21912696b95d44fc55e9b306faa9f10c2814e9aab3716dea53495cfe21f394ace11325ee8b99c434fb9cc47e962fb2954fe5a82bca7cceff531cfa62c894924c59ee5f42dfe4b2f4c6925f9b)
(pk 9 26 0x2870e7dd128954f7aee6a18321774e1c398e365f1564b9d3c2d45efd098bd4517e5b8154f651a9339a705eb57eb0c74a9e876067bad4d1d88d2925ad9324ff8ab81815445a991fa4a9e7b8c0b9d15bdae51d6a492e4ecce9ff3fc341d4a4be92aa05bfc1afd2ffec779edf695e599753835661f9ad9f2e5437ebd317e57057796a17ff62ab17fb2d06b2573d943a3bae2f227c2c3a6c7b5f153d551e90730aa3ad4aec655e99f59a4b8a2e9b2fbfd4f2f6042fceea6aa27d9f8e94751a181add552fc2e04f7a16fe7481f4da498d1378fba229f44ae7707c0fb2cdd7b45c3cfa04fb8b87ba863b0e85cae37a16811fd350f7f6be9b4b2abf427837c1a2abf7ecbf49d06a23f7ed6621a4e961da19f6f657716597ea6aab78016fc56f6065baa745c7bc18eea1acdec09c15c5542795e1c0a5e90ee6d38168306b5d10c1be574573824cafd49d66e9f29b42c6faf00b02731795f74caff5145cbef27753))
(br 141
(pk 5 15 0x6ed7a0e1d171fa16ea1fea6b33ec66ef3c20ccfd137517f68a0aef551bddf)
(br 172
(pk 9 31 0x1c997ec4359859b61329b1af9ec5f0f41927a20d7387314c7173fd968a6da8b099a8bb34c26b307193109b0fb2cae830dec282eaa7b9d119ff8cb8bede45fabedf1872ea9df0de73161cd1cc27e199d30a0c5fbec0f30d7de4970e2a7871e9a24c474ae077da59e40f92b0c92218e81d1b299fec512794b28b8e5ba89685c7e1e6f3d9df3fd8b2c93cf6aed14a7857c3161622af05987ee7fb6d554745731977c663acb3da9f6516f708599cd83cf7ef30ba8de4d97e3f77df7ba5285323ec357a591f04e1af75e55f53847c62d42f6987495914db51ee3f27213868fa5f49772a71b5b27b3ba8e3a3bfa6960d7dbdc25aa741c9cccdad99ba47dee25c3e1034eec22075e6b4a5e581bd326d8a3e7e6eaccf745d87a821d860b2bc7b2bf07cfd865b9adbf06a89eeb25fa1390ff70fd9727619294553bbc0e3f45b8c5c17d1c64de6df9f)
(br 202
(pk 6 29 0xc4163f03bedc81748abd477dd166b488cc5dcca66545b9d1566dd40ba917e55a8a8eb26ea89117dcf6a3a2f271cabcaa0d3328c2cae3f2cc286ff336131d)
(br 180
(pk 9 23 0x2df0f43ba8bf1bd7df66ed7e5742cfa0745578af44f65be5997f7016ab2897e09e29ad1710782c965bfe8c428ff3e95ccc33c6e7315982a89f86abdef0507c3997179b22f54336fc33dd2afa66bfe89337121a96e0a02d5c8b9d34d5cd021a96ff7439ee83971d3fd143edbcfa21b9c3b5516fbb74cbcc5f0bcdd0f5316e8303d55f41f45cab96dbc7d7df7eef6203df452374c72c4339835ee7de9e07edf03eab2df8bd90eb2ddc5f1556e7eb20df45d060fd787bbfec965170f32e4efd076caacef5dc07efcfddd5c8f43fafcdd7f83ccd4caf06907bab7ccb0fa2dd27fcdb4c59622983e7be59dc56f2ac1e42e559d0a796ae1d22e59dedf0f5ae21e9ac6d791436bb3ed2524a0f715c9d77835cd65ba0f9c62efd7d4b0166b98b5bc433e9ee7e82b22f6f86232d353dcfc7d8ba59b78a47bb5d1aee45ec80595bff4cb1fbabf5baf4ddf0efb8274b857596e87c74aa9d45d45ba53ec9cdaf2e7bb10d38d0b70f869037546b5057253edcb261a83d787e4b82df749dfa84ef4c1aee11f95836bf7a617a5ce69b1999c2fb2b35c994afcf40d77532fc38eba375a61aadf0f95fcdacabcbd73a2e0f0e86859f)
(pk 8 24 0x1d2f28b9365e9eee635e2e7bc3a5cf34f0f29bbc1453dd658bf1d26ce40f22ef6e72b96ef4d169b6ea4edd553587a2eaf1ca2c1f51c6a56f94c8bbdc17aaba68c94133f0516a4a787e14f6b2752e8b96fff9170e517bb75f72fcaf2aa369eef3db74151651e6c9b7722e965310edd17fdc873185197dd24eb47e902bdc8b9932f40a59351daf4f45a1d175be3bbdc83fbbfc8bd116aff196c56f4c605d35a8329bee1f31bea2967dcf604af438afce4149703e67ca20ed50787f44833d82cb87353b744b7b947ef3ef2cb42ccc84e93b2c33a9cb7358fd545fa5d4f3ddba0a3a6f))))))
(pk 9 31 0xe33c6cd2babcaf922f3d8d61ae29b0362e2f80b6b6d733ec0b55348cb9a9e8724b6e1d3f4a50b4d9ed170695ecd33d70ce56494b051366d2fbecdec66b66abc96e7e4ab12e049bef26ff43ee3450df257d8c932b449dc7d652490dc331c5dce8a91368cffc8a626d43a2ecd554d2631a7fec80be4a3ffedaeb8959b7346daa3eab95d1045fae6bc6bbd4f334cce8d7370531707fed617417d82b35a88bf540b42c7b06ec6ef40ed7178867b9affdde3aaa85a8ace4d4fb962fe42c2924646bc95153c645e95b6a497b0017f05edb738db64b215725c97f187f92aae748ae443638bf91fe44f9319b53caebec7ae2b591de7840deda9b0fe6f632b8eb9befcc919b8a1c15de55bf68e630c437cade5ae57f257c9312e182925b46208fff242de0ae1c5c8d7be124ab91b811f6459e669d738c924cc72784db19796b829edc474daab6493cc37ad4c397188bee73e9898fbc299b678e9ad023261a29b56517d239))))))
(br 194
(br 66
(br 105
(br 112
(pk 9 27 0x939361b5eeb68f84df6a13ec2c53a84b6fb57e62c020f16f4ca45bcd39ccdba24e85bf836fb4957c332ff785f6fdee9384c1b7ea58a3bf82cf95425b6bfbbc666dd0c16e4e19a1a7db4535f3174a167b4163c444334f97eab7e40d1f50cacefb34140acd6fc5dbf43d3ed3b59ae9f66bbc1ea568368582aac41a7d4dd2ef9b4dd9b27c9f15bae9010f82daaff109f4c4979f01714d033d882d31950d26ab7d6cef887124fa3f1e0a18afa6c892bb68be66dd298c4775575c3da78417dd76edee1ecf9bb4316c2bf82bcdbefbef21541b5c85c7828be6620fbf9a2221e47cf8b6d7ea1983cda89c5dbc95d3eebbfcfc224a85ba4962fc3502c5adfa9e5b83cbe6d41a3d6f9d5eea183606e7c1708a6fea1af33d2b42cbeaa29dde0a0bc47f742ae94b1949668ed2b0f2566d95d0a9ed80453b341555ab3522d3ee86b26efabc9f3fc79ed7523)
(br 92
(pk 8 33 0x18a48c57c7b83cd6c2ea2fd27579ec74da433da5744eaec888bf6b855d5a6e71ee760dbc96afe3f9924b34a7054f73f8bf751dc787614cd5b1b40d7bc5a3e2fa2c43333344c613f9ed2d4c32ad0b7eb6b344aef0ec261dc7abdde32f20a8b41752d9897fa45b49fb3a4539fc21e124b6b9dd47f5b2d66cea5b1fcee863e8115bf5e150575c265a9fbbf2d94f6210e86ea053b9f)
(pk 9 30 0xcc214dbbc93cc525f6cd557b8351f3fe87ae3326c4aa6494a4ffd2111199bf3c16b4fd7a568febe6fcb59f16d36628b6781fbab7cd73352b4d7e91d0a7af3e5f0fea62510d5ea1618a69f2ad12e90952e6d6b286cc7f3dd1ea184a62fd66a7c89323b459af24d78f875ed125b7ebb77769774a9eb7c532182fe4c93f08a71b118fe4fb35faa7d9bfc7f0f7d8618791904ecdd2d66cd326c287454dd3dd4f19eb9379e2afa46d74b34dbaccab7d97c4653921fc61cfd9b93678edf6e91bebc238b0691f498f24bfcb6b7d9a0ad534f9a60891677093e4fc927c3d1e6d53c76b7c534596b4316b362df495d987ae43d43f9bae292ff47df6558e96a1291343098cd4dfa57cfebb7ea111acd1b4b1ae9f2d41b05109bb4335dee128554cdb37588edd28b335368b3136a7d6fba649a44353c472b)))
(br 103
(br 120
(pk 8 29 0x42fe9b41717e8d489a66dddf1278a89adb96df0e100cf87d7f17e157b48d6557624fd7a5cc4976e2126f9d576c3080453eeccd3fb59863e0b7ad75c02edf87d3741734e91d8db9942cf93f724dbde10859a656b21d3e3b35806a63ec494f0fb866c76e970dcd6a9bac32d46e96db53e5a9864f9d0b7a40b88bcbbc74e22922d77c1936660b7ae4669b2d51fcd3741b78ff2642aa10c2eb26ef14e243ac33bd6bbf1b53e03143873b7fea753acf9d70861aab9de412feef7142edff4bf5f647e8600bc69bfa793eaa6629d085f5e1fdb537df692aa9b614fa9e8b7262fdbf7489407866e97b03e8673550cc33a550a74ad90f9ae71543e6c878bea4b23)
(br 164
(pk 6 21 0x1bafe9f70dcfae375fcde4b0ee869753c6de927d565a8b66553dbae952b4431192e3e51c893f1adf96e43a7cea2cc3)
(br 118
(pk 8 28 0x3cdacd08e7c25b94d6a8ad5d85475251f06a3c448557b860f738fcf6bfbcb68e98835defb554db349b3326dc55e8f06a1d9bba7db59af442af9fd70d49baa347dbf26dee44c942e8b27ccc41d7128ddb947d4332e6eec421a9136fa85c2a894919b9cdd73e699b047da186625d745a5c9f3dcec5f8416c763f2e32655b5ea488cfe151a925f2625a862fc6f14e0173dc6b8bd1ea1a2c466643a534693c8f2edc018ff1f434492d5e33311fe6f5c12a3d551629dee3fc911b0c43cda7da766bed4345b5623b9348aa9ba746689108fe5b29c29d2798649863d5e0d0c36b45a6dc9a6b474b52c02a9df68f36e49e47d41d5fdb75d720171188f60116f9f4db7eaf0685eb5)
(br 112
(pk 8 23 0xf1f9b7a42a447f3b1df7ff207cb8b71ae2053a5fca73083f0f797f5b8c2f2da0faa1bcf6968f6efcd3b586d3d8fc1ee2948556cd3bfb5d4f48aae68d7cf4ba44fa6b30d51fb4ed75d2893316ccd87fb0ec66837144b7e8fbed26a49ea3897d29155ef18453bcbbc1eff4316fe149601469567b7116bedbab9738cc4b78bfc2b9aa0f2dc9b4b6febc0a616682bee0da70784f25a02338f03d5446f4bbedd00d5f0ea1a3c8c25a0f0854dd5582906c48321300a3506464065d43106fa6617e089110a88cf6d764df2af4e33db63c831860c66972fc96b9d79f)
(pk 9 28 0x87414b8344377b9c667b84a19a1d2513361f64d506724e96f8cd27ed16111ab1e3116e6c1474668f739b7a40d3890f0ad1095e15063112f4a49acb9ef468eb5cb566a3cec57beb358041f2ac151a21a49896afb25d3c5ba18af0707cf65b47911051d34d13a6d72a1b3cb92e4dbd2df95e11479ec8735dadf07434902354b99b3b1fc03404ab5509415851e2a262b8b10c21a2ccc61ad43b045967c1f83d966d1f00c75a65bf47410545bbdc4cdfb2d5553e4fc79569e53d3e9b3b2498512b69b30cb57da7ccb0e16dfdc4477796aa7a3c66e1aa8edee084b6ef3b44a083c66cda18fe32a6f0ee87619cda7d1ed7e91d233c2558defb137864b74c2e949556eae4f6d3cf9868b4796b5e1ae7c9b07d9492ad5122393e7be90ea2f34cd4fc907b84c324b5062b7f0fb8536d77b48b85d5e1bd42ad0e5ad42e8229dc5dee9553a4edac6b8b3ee86a9d5e8f23)))))
(br 101
(pk 9 34 0xc2e91a402f4e130879b66c610b3e4faac0f231b7a166d190bb7542233fd799e914f83d9aa135cac03e6c66858856c4693a592b2582bbd3e2134b8972e21e234042612a859adb147d27a614fc79d3ae098cb3f661c7a45e23668842a958f40f5b6bacd4212c11c872748d88e2c66adbc8ce863770b34d60a0fa8506391d45bcacc864da025b69d12234acd67f47a85063a5c8867cd342cd2aaa2b6ba0904eb35725cb5f50a761448d4a162f258fe2a2d9d6cd86668cd363a2630ebc892e4ce8c4b3fc6c4142e6971d700bba86984da85e3c44eba0a3c75c5c3348554a919593e462ce6fb5e5ca309a7e87744b186d7163ec4737e472a6029a51fd2e2131eba8e59ad71d59a2cec03fa51ea166bf88f3fd182ba5365b9f30c9b3d09447d18999ad773c973a34eb8e58850f15182aaa948f93a35d7a4e9129b6231a6cd9af21199a08874f)
(br 99
(pk 9 40 0x2d8615f06d2743ba47556df315792dfc53835df094a725163b0577b345fc2ab25defd71528e9f4159a2fdbf2d453b94ba2d1acf753a9fcec0f4494e95924347d55128310f3d1f4b677d2f736f748bf5c85f3e2991a841789a3c06b0cf97dc56378bf128f11a869e309fceddf051096cb5118a7095059a6534bed16929bb313ec46f32a0b9305f854a8b272bcba96d12e946b3d2b59ee80f1af9bd47f2bcdacc261d129edc37117ea8b71724cf230577916139f216fd25ee827d2b93304e362d93efeef88c7e8977a56694147a859a336ed0c8745a6cd25f03d949ca37a368f44bca86335990c050f2ac5767ce94faae113efa5f9367b14e7607e6b7e4df7c0f3fbec6f66829ae775e01f867d88ab258cc558577c5a3b5795d2301faf423c99b7ea53fa859a871da99ae958a750aad0c4fd58f1ae77246014498e12027b9d92d7226df75d005d394eb2926d127a27f0a62b1f5ad1b1559e629fc2ea5774abd1b71078fc5d9b7a2710c9fa7b88cdf5fc77e6c1eb9958fe94e9c5340cd7a13ed9aea488abc17c79186dec7fd84ff37a3d9e1939583272b2ecd707aa886cf1771f637d5d5fa3)
(pk 8 28 0x5be53dfe4ae415de497b9263c5cad9cba42a84ee47f4f30d1e04d67d2e2d8e4d6e929f853f9e2ece989c7baf9138854c09dc994c334cb68d10ba59fba36d541d3c69924b458e4c2be6b1b5ee2ecb544e3fe7a17478c9a8edd2185cd3e7c427b59add822dfa567b2f9865b468867bd088ce93e1346986cfe1820c83cd3d6d2f8e43d7bb3c89aebb130c5b863370ee8c56c12f4a841d87094ae4b77b4e5ab88e4be8950a49d88de5370466a1acdab)))))
(br 82
(br 165
(br 141
(pk 8 39 0xeeeea3d9a44caa722f0c02ec44033ed4bc0e8d7fa5c7a2cd1a67a8fc472b8d7dd4b8f68ca3690991719bbce3768e5663fb319d0259b54772988e3b71e9a4759ae70995d2b558b234cc3d635190c0f7af144cb6abcc9582b351a2139e8c4719886c6ab2708a1346b76ff0a4f69134b86a9dd7775cfa48d98f451f75dc3a7e51bff65aaa886e6c74f35cddd1a954f7310d158db60992f3213c3246b34ad96f2d74510d554f7351f10cb9d968b6302f115f0bc884122355079b67629852710875d470fe77d5274bca56a5a5d8405c2cdcb323e868a72b70c1009da56d5eb6f715ba9e9d4a6db348d3460f68c8e218fb8c32b3e634b766d9c35b056694d2b8b0ed5c3b3ce31387)
(br 135
(pk 9 29 0xffc2ef46d156ddf1aa98c29a46450ba9c632ab1a2edc31998caafb771768752b8a6d2e323ba288ecf755b6eb87cc32fa29e1283442ea33175c7a0287e30f99fddd06aa338d2e3be78cc7ad73eb8f381fade373b6c8159fa7276256ee2ec2f34c0e2152a6cd23b8b04a36efec47fa312f0a0f96cc71afd051eb866d8cb3d6c0b14123353d16518cb1c28db888dfd8c6348cfb12a849b7f319c9f65b61048bb07c1aeab319aa9dc73888032d8c83efd2ac257daaeb98453d1bc6ee3d2bb6231a53acb8d705c66cf20f5c3bb6ecc8a679d7e0fd1ac44651851767fb4d9ee191799473671e728ccc12a8cc8260b8c55ab986029d8fcfb596aa5f716223a958bb36d1b7330d468f9f4fe13ea456b8eddc63e6973b84ecccf35bc06151d9f47a6246d1a35ac449be236dcee217b3c7a77e6135b0f308fe13053b8849b32b6b3458b7149bcb22c2441ad87c09a130af91a0de211df40d128675d4f556d)
(br 143
(pk 8 24 0x4da2762af36d1a8d8ccda31a7b3d2b611b6ff11cd32d9ffc31f4cca9dd4847afcdb36a879c8d9eea984a6a2f95984db576e19ed1bd46d88f168c51ccb09a5ce939b65f1d7719ea1a33faa72d506c9e8d827cc1357d1ccd628fdc35a0143a44033496a4b41b4c621a5b1567413e7368cc35ed185e0d67beb9dbb1d453206a0ddd575c0f35a94ab36c88b5d538ab42b078b7ee4b4090aebcaa2a24e0a123f36d98af0a5e61358540f16f4ad2ffd03cdb1a6c61c15a7d0a40ad7723abf26d89b640f9826d7192abba8c88bd984c5466729954e4aebd9ada4bcd65a9892c2f3684c32136997c74eb84ee73abbf8be13c958517e5703c4d466da5e81a15305768345d5bc29698fdde053fd1d9a44d7c9928f0254f5e753330cbdfe3a57d54ba5613b3)
(pk 8 28 0x2948e2db0d1a5714d23a5a8e5aee62f8b68d97c3fa7bb9b4e4da49bcf4ba8ca7bee32fb09ea56e1a34b6e7576c6e6976b986cf6236ecca61328c6d9b69e533b1aec59b422fc18613b18bd96ab30bf617fa78c72cb7cb7df718fb420ec434f3f9885029ecfca38328d6ca10757d890c3aa1131b663cca70e25897e41f17e610513c7efb7331453236a0423af46c14f6ea7759a0d361fb55f4f04bf57ca639aa731180a7b4177ed56351b99dc1f1b43c465777bcd3ca625318c2db451d6bbb9ed54e6c4721a3d94aa6662ccdb30dfae28d679984c752a71b2bf394ad0e73628a615f16ddc8ada3b8b))))
(br 169
(pk 9 35 0x7528a196d6de21a368fa16ff2f807c521b4dab4bb3dd775367b36c7a7b88309ecf2fb69eef28109536aa87779b67614f5d579cdd36cdb462fc584c6dc66b9ba3fb6cda8134d9e235f50b18c8f54f6217d88541433af6f8d6a175098ed8d53a042511bc834656a613dc62b34551eefd8f66eabe2967af430a7bab7d43e60deaa8329a2c7e55a05deb7d8d7ce4627b7520f7f34a0843aeef2bd19868d6ad2efb21cca5661cf47c251d46cdb30865b77432ee06f7fc26d658ee65c52b35a168fa1cf65f0954c085ff7432da6ed1a85f6613bb5e1d2b22894c9e768667a8c218730dab42d027b84736c57797cd3b6d42627646d17cc77298e9c8ee5f07e30d7ce266e984da80c3904ebfd2e95a1657098ecdb7363b35b137ce3743c756c0faa751ec5917666ec6c55a6c4ce672459f9360f7b37788abf7433183c72235f33)
(br 163
(br 135
(pk 8 28 0x1856c09d1aea41f1186555ce1e01a16550a1d81ef700da63b9c81efbab9275f6bd6ebfc3b2db6c878233099b7a160f81f4a52b34d54c2effa25e73df22429fa55a044c0fa26cce70e7fdaf4774a01f8888566b6640780db7a95b67f9856f0f8c0b60395abb412baa534c2f44eb951223acce70597c67f9caa9edaedd3ef3187182a16aa571dce4fa302e0f6bb98ccf74adf7cf0e7057546c059eff4885bd0b3b0ad7da0b98e4db3d1027ac2cf731bd8dba5f624485be721dee3dc3f08feda858f443e3ea332244c2df392d5ce7778ccae3b7977db61f7be6d34ea81e6d96a4aefb46a452b0cd5098f4db957ae1ee1f4216cc70a942a85b5d2f7db886fa10a739ed54e959b7632a717baa348e8c1361712b9a689599dcda3b8b)
(pk 9 32 0x15d6f170a52e2b6bae2f2ea4c7decf0efc6eedb21dec6da979ae528c1ea619e1ffa0d8fdc4a5f21dbddcca6873229c58fee2c41df0dbeea57299ecdb809e1dd4a3629d1614738c98e103e0215ad396bba6eadf2bae57dcc47bd1ba9181e3bbf82a2d0e8d9567a29d082db6f0b5c69c13d9ee531a4eca321a2dba07b116a7a055fdc4c38e28ff42235f3187a773dcc66112a37ce7b42b47d0eb6e22de781bd496f91854d2a130d5fb04a3b50bed0b4ac434563552de046ddd5545b7f299c84c1287d7eb6cd70a9946a9409ea63e784cfea425a9869464639dc43c86032b7461f0461a37f14785ecc6be758b03cf4e73925ed713332163bbf40357e21a451f6ed1aaa3bc58cd0b42e9595d8c6dcb917cf08fa46a11d8e427661fdee3dc4a8945b3d42dd41098fb54431ca1657636d))
(br 158
(pk 6 21 0x5748868b6307f0909d6cee3b8784c6f3a4b54b299c99dc6fef358a36d7b81e46958db8104fec5333)
(br 145
(pk 5 24 0x146a67f678f4538eb9986136ba35661e8136e37b1abd16a198f0b88342339)
(br 164
(pk 8 30 0x9a1cde128a0f0a74adcc5b4004fdcca6af03decd74f621a4ed3b9b894c125b94e36b1d0ce35385be907885cde21b4ecb57ea30a5180b80674c2c6da9dcca6af7f0c83fbc6d2d8fd2c2d83c4353dfd665a12d6d5ce23f2b8ee1443298696653c3e047151b9f494d8ce9326dfb03c53c3c4ca6ef0bfb323065b4260d2dc4710dcdce7f1efbd8d026d8af14a60ff22cdb4a6ef2dbee2c598ef481767fe911b8b9d3c4cf649d6c765710ca68b391c432690a5584f412596ef20f53c43312bb6bec72f73ec1596837170d1662218ec8b3929a8dbb2f29e3bbdc710fa311a04b3fb0ff4fc636d8c86875f)
(pk 9 31 0xf76eb3c3e8cc27aea3a7745acc0595cec0f21d8f4a948ac2e971f2079de0ce9c614f88250b34886721ed06c784430fc7355c69e439916f0a3b41b36deff349ac7a43dbee71cabd0b6784cc5467b86f28cc43b3223bd96e395783c7e42e6dc248b0b0ff087ed35b16c64870f519a63b49c7285a59855c739d21b1814a5b36309a8e9e02628ed8d7c49f1139e16195b34c0345458b78c2dc2c3c5b4b18ea9c915ce36e7ae1a08675c723acf30ceef7e96d737783fd1adb3c750221a281e776329b761d16315f1cea6939acf6ea812d506f2efb1a298a2d544cf71acfe09794188e9595c431db18e863461387678faeeefabcb5a780fa309a0c434594d5f9d57fbc7dc3a4475463ba1805ba1e37d5e09fbc2f468ed56f7f83b0fe6a3bd29d2db8729ed67f45b761314e8b6622d3c7dafadf40e33a929cab10cf72998a2ce4136e83e8370dcd54a6977b3cb61cf3adf3dc766d8c8865351a5e1db1aad161cb150d5428632b82a367dfb753d21cf7916bf10d463e9936cfe3b45873c4a61cb1147f6efa1943aa7bb75b723)))))))
(br 90
(br 165
(br 141
(pk 8 25 0x1cea750a4e439f9ec25a339cac766192f34b8651f306f514cf43b773fca76497a8ecd7934c25418ed4f30d462629877d585cd52765984847eb2fa41884fb1e6106a3c210a692bb3593d2b28e9ec45d5fe1dbb84db4a3fb01e76e675cded5e8f038295d9a10d3cd26ea98652f052b83d6ceef23f7d99aa56ff09d9927e71d77432633602af1fbfa56fb03c1684c227a3c25a33db96caecc9bb667e9dc50ff0e8f73a8eeaff51a5613457336df68de253ce6db3dbbf506e23b45aa33)
(br 133
(pk 8 26 0x124fc33dd39d987f13bc9d2ebfa130cb68affd3b05413d3c511397ec431fb9ec7255884653309542af089bb6553ba97792de47e8dc9cee7b07eab8f07b8ba455e9cc3aebf472af50cbcdd453a466ab86b33a5bb463b03c69d1c69475e622af51f519476a31eb686337c4a518c96b565cc7e69b5d1d9b7840d330a00c01b0c90b7a84cab31da35fa393dabd7c33510ee8cc26b2625ad49711d8145ff4aa72597dfc3299622c293b2c7edd2f92ccd43d6db9884616d8dba1a35984c1e9db187)
(pk 9 34 0x4d98a0dc557352f25a3514ca927319b3d9a5f31329b4128ab29b193e8068d67aaee92b2579a4e539b4e8c536d398497ca3871e8c629dc7765376ce4e1fc9c20fd4c4a2ad065f04b3dc596812d6aa751d55cea6ab21345497521296c3c97aa98a4ef60cf09b4be8564be1c25492d6aa751c3e14d2fc261635e3903e84e649ccd9aaa8a62392fabc12a371498f1855f57f428ef65768732dd96a618e9dc262df3a3c49c0616fb328ccb5e3e84ec8f63f8a611fb10ca4e9b1861e6d8ea61c5e775939ab8d3cd73902b3f53dd7130b696b525fc67a8ce730ce6cf2162257471480c6cd3d1cb50f72b4be84da29bb902a1478988b46e72d5a662213b32bb29875a6dd8a6291ddb68a57617d184215b3320691fcea9d5cc95d1aac6eeac84a14763abf8edccd74bf16ff4f24b46b9ba97e95dc6485a1f39c9c019ca047f3f22d52bccc07868e7ecab094713f8f227751b71a71b4655a3c7277598cc2617a4069b62fba4da6dc9d226325060a3943b3cee3b406df)))
(br 169
(br 141
(pk 7 20 0x5a997f1fcc31eb2d4ce7129edf629ab8dab6af405dee20f658fdf69147c56d18fedb0f269adeea8d644c4ba0835014adfe135b8715df5733da2a56a783501610a9ee6dac9d2cea90f4233)
(pk 9 31 0x450eaf94635636d1b8bec7e0a128ad1956b159ef72ca99b661024b63f9266e616abf54216befe199d4884acf4a44771007540e6573832df55453236e0229f387f404aef71ee25552074e3f30f7926df001c515ab28582a08bb7134b3ca632e76d03d6b3630cdd985dbc909e073d96b5e8bb77b8ba9034f613c0e6d93bf4147e8f678a7298cce41d3a8a6d81cf6e2ef4d8fda77d91148aa96a393089e2f1b472424d97e618f16c4af777d9ec492aa26185eebe3a0a0d1fa05e51b779a6773296df66d14e1359924cc389b8a760abede5645753a10eeb385de36c8a8dc47242dfc7eb30fdb61284c659566da02f27b1fc559518ed67547f320f30857d965542639330ff9c6d634f0b7465194706328130cb5187de739f80d9ca16f18c3946151a2105bd1ae7b324d5a71f96aea799645f30d9a34899eae7773a04b547ace1639e1598e95cc3ceb28102b6a3ebcb351c51054d4f594789966808a3c2b6d58fc155ed383cb5fb1fd66b229c78ebfd1427e4c242d6d2710a1c7e1a61519fcb63f2ac2609855788e61fb06a3ccc53a1dd))
(br 163
(pk 9 33 0x57c4b5d73e11ff7476b3749121a77ca73743e01712af6ba8ab31daf880a16d7566651df936f8ab12e17db9dd2978da1a6129fc82b5f6a6aea55f83e808251b1f84a6d714396eb61db752f74b995d66a314e89094287be1811b74e5a9e52f29bec53ba415ceb31d9c88705449257be17107cb70b714e5ec3fd90014ad2794c5b43a25e5ee19a2b16c28c4bf54b569d66b7c76299ca8e12f78698c9de36d2b751fa176b79bea80b7f28e0bee2bea9fecc3f997b1f649255c6ed5b251a4afe1025c23f67c08e4cc1cd5198983dc295d2496da49396ed0984892dccfab0b60114d2cf65b07dd2d396ab354e5592adf2af526b7b9b9cca0b36a02327df08a6c402d7e240ea5681a9481d0b83eea488a15aa74040117cb61a992cf929cfaebdc3bb7d804858b75b3369d66fe1ee5b7f1ffa56fb089409817120428b75547c0b51cb569d668a0a65785e14bcb75e42e1733d2c88a159fdd4aa74950232e3ba29ce90689912748761264a65f3136c5be1fafdde34ca7ba29b29d215ce1c1ca1dabe2566fba028104b0b9114bc12850cf4e132d50adc5564921c1bd213452f8cca68f8be8a5b73b3c1f69deeaffd04d0b7e8c9f7222f7a10f)
(br 145
(pk 5 20 0x17dfd0bab245bff81fbfd5757d04a74b3810ff896dde6524fd84dcedd7ea860a39)
(br 180
(pk 8 32 0x755ca32089543038da74123de48c8f60c98ac7e15e48cbc82c4a16ef734bc329ab0fcaedb25d4f65532a57b85707b6d3c5f17c3e1c2c9bddb54a6de171762d6226d96ed7416d8ac476781cf60ffdcb7c4a55a18a7d0c875fdd0ca4bee2f8a7255cb6620f9ee4e6ba44c190743f20db7b81cae3de081fa7afa52a1c2c53e6ef39cd35be43d0d4f45736eb2cdb42c2bf8c41e0cab61427b2d54c4be19f2da558f785bbca78943b43014ca8f75fb0108453db4befe911d529b68a3bc3b9a4a5efd46d99543b431f9b6623253c2b750b2ddcd2ffb)
(br 164
(pk 8 27 0xa9f9468fa35961e0b3899732ad4f1f897e5eeef42dfa078684c0abf8e50b49dfbd23ddfa0d0bf1e7e5f9c4889ec1a5ffb011a794e098ffd26dbee143ff4b565f1d36d15cc5fd9874738c85024fd4c0b4f02f48aeab01e6546a78450b23cc44297e06aa7cf741da8d113dc7bf928cbf73a1924747e625310b579ed272bbfaf8cbf525068a709a860b2f0c8f6fb713ddd2858525a5edd09b563cb6d1989b65994fbd02925f87)
(pk 9 32 0x2d1be1c1f2d81c3cc2d5e3b4f8f1c95c87e29394cf228d0b4043d5412cf43a0dd4b22dc57fa0d0eeea51d03a9e1ff920f48c5ed7d2747995ee4398ee829e47686fe19ee707317b84be957222536ea9e2b898af0b77ce9aa42dec38abf909a9eab4304aaa62dd53d0b3d84dd214e9a3812a2554cbfc533b29eca00e3e13490cc5b307b9945aa5707a4e6b7f83e0a2085dd37686cb2860f42c1a8a7e59b8a283c14ec396229f39ba533e9dd9e85a1c268934abb1db76ff45519eeb3d40aa3190a629f1326223a2822efb2c0e64c02cc98785a5f81727a1c0b0b38c934cb33f12cec72b624b0cf6179117398a3ddfb7c921c387c441ee70eebc5b7bc18fcff418a3dc7bc4852520555892d8fdceefa0a2c2c8583d22070496ca7bbb895c0349c7e82dd1d15e286428ad0ece47f9d82c04ea828a1daf22c92222fddf00ecfa5fc7b96c728f77dfdc4d65317e654ada77549c7bd7c91dacdd2dd0ff552b32baabe9e072ade4573f7ebed7db51a4974f3053f2ffde81)))))))
(br 143
(br 112
(pk 8 30 0x97855a1d05434691a5abc2a95b8a846536378412bb49eabb24625fec6c8db4d9e9769d1a2ac2fe916854aea5694a84a1378cc7f5f1febc3c8d4ff790e9f0a27d435977e5e0ac02ef36e2d4a6a8977b42f4688cab57e68da93da179959ea56a34ab578c99e96da1ed4acff3eef05e6f67b4e25c69b5f6d614d2f3e5356993eff0af525f4f29a83f3cd77be679f54f5b912f64fb2b86595b15503c022060e4d8510cb30440dac9b44c38e72f831545591e0f34cf34c438089f5b299a6826536cf6ef82a1c55cdb864bc05126b323a67d64b641e6b699a3ecd9557ab62ed7cea827b77cbed7629d4f6a8687668ca0aa829a65377c5bddbfe1)
(pk 9 32 0x4da7d889addea570eccb3916ac824722ccbbb28af3c669d61988f498627a95d80c0fe68a64be17a56218749b7f0443266afe125b3c8b5b0cb6ccde60791bbdf69f74bba36449867e5ceab36795d4babb0a8cdd22672693d9b35151e642de0185e7561abdfe456553d224b458fe157566aaa093f16ee693a6947721966d677c1be254f64f412fa7dfcab5ca6916a456a8d9865d2b42c26da0bb19b32d5ccdb29a5e6514c4c11a103353ea4b4bd4335aa9f433559f187169b35de659eedfa66bba9e0a937cc860f2274dc2c29cda8add2a1bec1efd1d53c4373891fd66894dad40da871b1dc21e1cf0ffcd2f4d94c4cfb27c4dd4a68f3acbcd64614dfdf60f42d5e086c344c792d9e1353db4737714facac10cb54051eeee95984d2f359d67e29667709a5e95d0d92297dd2cd4f9a51645f32d942caaa2fd5e6db3c463335a5ee4c118d))
(br 135
(pk 9 27 0x89e693369f3ac52287917868326d1eda2573effc687fb57e379ecdaddb86aa4bc7afe3377a94d64b4bb3d36720d36dc64b6131cf93e1e7b7143a5d1a2c91bb9b6743b8e493c7b76efbbd4a5742fc64b35a5c7a7b36d7c199666d0eefb1a3f98943bc907df60a0f4784a83779a50e5f19a953649b2977d1dd3ecf5970c7a3a6411dce8acdbe5646cd33a8a63335e4cc6db31d7632515b3c65146a4f6a36e4dc529dd8554a30c4bf1ffa6fa529588db778cd3176a54a7aa24238a17855dcc6251ead87df2632e1a0b7695ada4912fa47af91e72d5a2d1b0951a77452bb661fc1eee08a6c15de5b0238d8df36caeb9347acd083f15f68d8de0f3695d77c2f50acc9697a6d64b611e79564be3c77976ac927a2dc38b6db0fb64cc4c826d8ab1bd1a7f59191567a7b4147bbe898a4fcb8db66a3e8a4459f10ff92b1fdf68436d51e8160da1682c70634e024f98e3c2a36f3dc52eb23d5f12cbea136a480680b187d23ff871e51efa661fdf47dc23ebd9de291fffc14818db420713efad3634066c596d75637934d2b410af27059b26fbdcd228afb31b98ccfa366bafb4ad12872592b17b008cb3c8c7b684c69f30f38d5ba3)
(br 141
(pk 8 33 0xcc7cfbec25449a51b6134d278f457f83eef843f21dbbd8c71fbb3ac49a421c58b51ee14c93e32fa24f66227217f986ee2cdde29d719a48892dfccd3f9ef5e23c2aee0aba88e61d9d2985ad1b6d01fc24b7144a5e7d8d0919f5a9e836bbe2dfc8bc28da568d414884a5734ad88b1ebfbbd9a21a56fb793a987661ec4b8644d57fc3966890f0752b599f439a58ddeaa8d30d120f79230cacd055e913ea2446ff6ad9a9583d558c2553042747a5b4a5c307b8a5eff08464aee297bfe7e5c8b1318db4266907916ce845b1ef33a953cfbfdcd6505545b23287341e97d1810a988765fe61a44d31fa36959f426828d332c912b3c5e41e137347b1a8546db)
(br 145
(pk 8 22 0x3f9f7f994ae4f99b17851b4487e6147c5a246f46c4bcf2d8941beae323c3f1287966618b7f27cfef282644249059d5eefd42c7e67e37f82fe61989016018790bd51f4a6ab670cd84a6487ac8e9b68b2d59e153595d0bd1e9792c8c4bcd6461fe13f95d99449b7850b11aa736eb23f554fcd8b66d9bc5bff051856f368c379c94d3644e33ee1227c99a57ef335243ccd2c879f4a6ef4df526307b298dee1774613c61cd073a99b8cae8d77c1e3d3a59a4eef299c8c60ff54da368d70ddf3db563d1c9f9667dfd1b64bfaa6dde464bcafc6f2dcdabd666b46c1ff6be45bed2f1bd2e9b130cfb23d73518ea5e892599b272bc7aa9ee0f1fa6dfa397df1)
(br 133
(pk 8 27 0x1d15c770a8583cd641f51e84f07c26a35924e3db0bf9ac16ab69b6a14bcb2323d1b4284f5795709fc1f36e7c77cfffc5afd8fe0a7b77df68ff223c6b326d8e83ee289cfe13c927e659f0982a0c8c6b4f9b6f2ab9a493912755391f9f54a5a83c76ea33592d847a129fe2abe5e720f91e3993bb9f42f34a36cf8f1ca5ee28746cfa8931d0becde6147b69d5edab1d71d92c990c7d6d80bf18867b39259f584da9146dab36d659f4a23c2a08bbad4cd12c8e3489ef358ef9b614c7d9842ea159715d9b6fac27f7db368c4b36ec293bbdf66d1a765467abe3c8cb1cff3)
(pk 9 31 0x18f35fd9b3666c390755c3069b6e69d26e168b1fe154e1379aea858fcf785b70b6da9628e6d54d283631d0fc96feae02f6d5be20670b68516c65cc6af1c38fd0b553eb864b0798d36fe3df226fbfb1a354a694382822cd51d09855ea9c6f508f68df464b5743ec9752dc09846de3ef0af8474534d82a29ecb545e692fec3d0f6059e25185dc77323b844b52ba8a691e957aa8e3c369e8b6eed58eaa9f52eea8726f09a59e531507d5b7704911779a5468d55752316cee872d4968f77ceb46219edc4eb5516e66d8cd66c2516a46cf23cf43aa72b0eb0e31e6ade109446094f5ac5b95c6d7f3c9e64e323d2dde97679ad0621aa82b99a4a6720ee46973db3dc47a6b55fb43cbc9be225460f5b49c25a886f2a9cdba6c9636cfea607d0984c2a6ab2283f887f53aa1ddffbe66c09ecc7de6141a94d6aaef71fb1fe5e15d2cf431adc74daaf7f259ed02ef7d9c8cfc657299fd9a46458b5f)))))))))
(br 90
(br 226
(br 174
(br 159
(pk 9 26 0x3ac9a513b08a773a863bea3763be90edd2ce6492ae7582ef85992ae059f249d865fc74993ee780e0a7982ce3fb3c52493fff8538168aabd63dce68c2296aaecaefee2ec901d6d96e77fa5dee3dda493deba8220aee35ebf8eba1a4ec20b3e75d534b9cb7417f95eccc42947b97b3e0e9702714e02fac923544bbe5f2958a095d54154ca18166973a4465c2eb678cec48a83319f3aa0aba497c779a017a47f465f3125834121f95e1674a48394c2de01b344c9f1d00c7e0b11f349f8a195ba45ceef834cd7f3484c33a984cbf0430d4f6f0a6ce1362aa66aba25fe05653ae7ee83f059f6b9c0d3a42fbeaf1c813aa8f6ae038481dc97b2bbf95709d6aaab308ef346eeca8b356641652ad85d63b5f01c7466d99973acba483d616ecafb457a307e1192668a4ea670d28c72c482c0d88a8cf6e3f492f92c4ddf15ea8264e069655d55433e086cd3eff7384e86194e98a8d2ee97b9ba1d106f67609a9558a5cb309c120b29d45bc651de118b3ceeefacfbd0ec723f7531a334ea19f0b4f107acd26799592ac96cd69c538fd5eefbc9fdd29f452d95cb52cbdd26df)
(br 155
(pk 8 29 0x1b9d375e56665659ef34ee51796d8ed14c55e199f8cf4651d465e19c8a841eacccd06673120e8d545d7f0fc4cafe7c32f5b487492caa30e517aefbac5d4f84cc4779e1fa167b3b84ba68c293bfe5bb419ec5e8ba9f550e57dd2ed58e9e4f6832bba11fa5d13a044d2232b38ef66793b750fcfe3d8d73447dff4e66aac0583a89551506599736cb766f59d4761d96eef609d3643f01916a80f461cbbf2f3c9ee164be855f27a7964c6df)
(br 165
(pk 9 32 0x32c12eb25b76c2a134d45641a6546531da0d0273570fe4bc86605b4eb2eb3dd52abc95c7514b71f9a54f6d80eab0fc3f67998cfcc1fcfdedce9e73e7398983757b21bac96c266d884b7453caac0e3fcd04c69db6e632a6830c90966da88e6dfddce59a962b3e863b994265ddd3c84c1350f99bbbb14ce94f8096e0707ce67e1fe2229d5376847b374cd980ddd55508fcb697f521ff3954cce745ef565463b0a2056ea4a6b280a85066ecb53dfee751bdc70ce7ba239b6ff66a563aa65b01dee1939d992ef546fb9c7b8099c69cde8c5349698138347ddca1d08f74f0dced672e0dba1acb9c0a740599a9a9e02a9a4991da8d14f7afc2f43a77057399d86a877434522d1beea153d0109abf17804854bca7c05423d61578fcf7aa83668dd88c462f73918a4dbee9)
(pk 8 30 0x3ae9739ce7342e97306fbbee702cb63d488241aa557e3a0b15433be50e0d02af0681cdcf39e20d96070596ea78a729e72ce42c51d0f4899061b997d99453b2c763a8a137b1252e70ccbcb2dce0a3a85f58e4b63b453284d4fa2749fadf0af33f94040359658e4dcdb1fe2bfc335b51418ec279a24d0a86ae3c9e7347f254322f4b9cce32f70fb526ab7c279ee3f579feaa246e7de6b102dda68b6685a86e71dd5d4f7309906af42b2dbee7f65a9e8b647f593314d8e68d3cf4492dd253e5eaa7bdd))))
(br 134
(pk 8 27 0x595c993fa047fc3cfbed365f199eee65919ac3451b76a9b7315add83e55c916648de8b97c37eb7d99531586f14e9b7597a179060d2bf679783ec0765a7926940a023287452c94e7a0da325719a2e97834b5fcbea29b40bec5385eb60f7699f69c2d3d1914e3f8a717a82da81736226db466814397d4f734bd247bcfa5816c94f8ede54f7f05197e956e66d98bac96b503b4ba27f32a496e246d1fcb47a5b4bcc5f6817339cf8ccbfd20ccd9aec5c939a692d5128173ef8a7a7d89ee5b1d85bd4e465668cdd2aa97a7ddc870dbdc99a1)
(br 182
(pk 9 32 0xce750205bfd4cb98d6d4536d91b1564ccb9acf1d84d46192bcdcc2cd369fd5774f30259c50dc28aff63b09cd86e5babb4b95cd6058eaca2426aa97a28ec34cd622acdc9037f4b31df509aaa5db5a736e2d2582466e68a62cb1f9fc1aefa5ef20a81a799b42146daa284e3b65b4e9781dbb6bd9292cdb8b4e7da876f6f26d7ecdb4546a6faccd3b80bd6dab379039ec7e3b2da35446e9b392851a5b870aa9b051b8770f250ca6de6a75ca6fb75df21c725af4c96ee1686b6a8d1dc64aeea92dd7ed7e4dd91fe2466073d90beb3ae88b52b26ff77d96a9ceaff73b2cfeef8fc1a6eb32e61651d0924e4a14913cabd6599fcd63f93925070de6c2d5702f90dd42961951a4a2bac6e7709d16d0290e9b3781e9142af494d20f95d84ceeaab6653259ed44c266d992ca7bfa15a85b48dcf0687f6d25a16913d9b65759510c9dad942a79b60903d1877994f73508983b5b50b2d54db874bca23b67a8c26a136dcfac674316735429109a5eaa5b759a68d06a242ce9e3732a109bfd1565e4a6da6281054da1c7317)
(br 165
(pk 9 31 0x5ac90529bba368506331ddee53ec9a86dd3281dbbd516b0c97b321dedf702f9ff2b8247e84e005477522b7b6adad59345cb735b2d06f27b7f1ff2557837a809ca18df4c5f3129a1d96dd41964f70d811d2a79a68340d0abcbeea8d2ba6c660d50cfbdd6ba2b79ee88f774a6d4acf50d0e8a0e0b5afd777a754aa2a855bb2cae6b3da0c7b3303a2e873de05b524c685ea1acd64dfe5e9668d4381555e69efb28e0d17ba9329ed437a7d657e6ec1a8d0e7b9d648a72545375895fd3cca19bb9bb43374ef666ba5f57a0cef0843c1a2e5f1faab5d7db85e929dca79dac9e135a8ef20aaf5583d89c09ad43518d62f30cab59d4e4b083aff0a13a85b5a95abcf7285852cb361984804a79ee335950d36071c82b3d85dc56f0a676c980b42fd45d0e018e59e073de049b6516a397333a8d66eb59357fd490174b74ca77579eeab28c112d59eea4a1dd32c69555fd416d93f92c2f2ac0f5380eaaf71f)
(pk 8 24 0x30a163f8eb869e9586f3c9b6b23fa37baa701cd3cb66f49dffa4c32ebe0d310a392b373398255d85e0d1d51e91f94c7644b1390995e847f9f70be9038352e7b512adfa57a5d6784327e131dcd8a9d469e3b0994c0e0d5096d66b2311fa6e4bec662e50aac3877a181188cd4f2ac5a8ba1d84281784cffbb5d07c1a6b19551ff996a8153d0e0ab3418ea8ecb7950ee9422d3dd5e8b989acce1781c7e859edd6c25e83ae73ed0a2e8b43)))))
(br 210
(br 158
(br 174
(pk 8 26 0x13f17acfaf257a1911286f6cf2a77f0999581915dc75de865d7df5183b61094541b26d9eeb7cdc1fe59ade0034f93997e4f604c501ca1e169d46b2f26e859df299ee858253e53fa55c61a7825274fba511106cca7deb6965d2c477c7e89c0d683edaafdade3b2d83d0629d96c23be3f55a08a70722203a98af44379ddf709e6dc53bed8498acdcfe77ca7273fecdd72406ffb0f194fc9dce3f33)
(pk 9 29 0x1cd47de13ceb074f9a68a62a7e136a0cf6236c99b4fcc30b2df6b26e2e7b8a7430a7e94389b530a7eb1d40ba515066222aadee29c5cc30b1f81f1db6a3f61870c3d70ea34f16dd2ebb7c876b0df431170029b075bedab5d75cf9254f6d0f3980f83993d989074603dbe7b93e62c2ef4daab79b775c903b810fa8d56f3d903725375cd9d279876b3994ca742b103362983a7dd6f3a7371021ea1a7d85063f359b4511b87c378107abb4e889661bace6dcc26a37594d4353c66b7d17ef94f14f37ba6e693a29895d24669b42c6e00274fa4b9fb013ae5842a9b1983c81701e0ad0b29eaea3bcca5460de33ef9840177ab9da87736f4a8a16a307c888e6a33233a1a2ea78d61f538127d9b56d1707a88ef66a61d53dce47e1dded75ce3aa7d0c1f07b2cca07369936d1545173149189b7a53649333bfa6790de1e1b54cd662a6ab6859255c1bcd8ca9f649bef3cc5c66e97bbf83ff7cf7371f95c1ef4d02b7d854f39cf8cc7f8b86f1f3091177c54b914fd65a1450b84f3783eeb31369af08fcf64d9ba1d46a7bbe7b86fd2619f23f43fd))
(br 134
(pk 8 32 0x3d8db3e0d670f36d42a23947bc8dd36e91a57d6514ae3eb8a2e8a2d4df583502a1790f253846ee9e75644bee67c9fa52e4dc7261770cc78874dbc8e878ddd28f1ca7f3cec871521fbe195a8c476398218cf8dd1e8ba6ddf67bdca2c23a8a8f3ddf6912fac95d3eb619331ee3aa79e8873aff792dbbe772b857986ba6babf2f9f1992fe977c3dceb68af129b22644b535abc53c9)
(br 136
(pk 8 33 0xe269c6ea68a1bf7a14db4754f67bbd1be489f53aece91b9ca5e3b8de8447db7eca3338f2f8729f14db40086d390e57c5f9f7382725e8f8c3afe917c09ccce257576dd8e83e092dd18ac0e7b19801fba86579b8be013b6a863cb5fcafe7d09cf6fb96eaec00a852f51daec183e3f1b6860725e5ada8deef1997cbd35bf5028d00ecfadbcb683d804179bd438f508cdd2796dc5a6b3fbec341d3fc7c5a6ddde8d67bf4d68157837be20dfd5ea1871243d1472537dc5c79338da839f77d2f0eabb9cdb3bf1467622bfd81af3010b6dafe338f438ff1723e1e8dc29b)
(br 174
(pk 9 29 0x106d5bec12a237a31fe4892fe675923f063bc9d6629ca675d17dcb63c9b9d73ba4cc7b57cf8be335582edb4be2620e4a16938cd5c6d1993e97995297cfc36c9959ce32979fc49c7e667f743236ccceee759a7ca6652ac2662571fe480e33dd690668a0971494bdd33e14bc9560f1ba6d9ee7dd23f07a4853272d512b37da17cc6d04f7684893a64a7c6e720030435516d55bd0ada7578a7217f6444017c426a2db270681af616eda6105abd7c3fefbbde4a397914b2131959ceed6f25ec3455f03bbe11594e833dbbdfcdb8e717659c16d1b7edded396789b68a7b4bcfef2ae1fa85deabd37df6a3176dabbde4ce97aac49d5c53a6fa8c5d94707752558e5a723f2f28bbe09d1c3945383e83739563a2ecdb96ff617f033df7f583b77a920d3b84db537c0159d600a84127b794bcfe1e1257e1602e4e6644ea23f013cbd42c23dd9127676d24e725a8bb0fddca1af01351a9fc3f339fa78120738abc126ee10dcfcab77a97a4f3e8953cae0cea39f679902932feef5df758760e19e71fc7704b23b7f8f59e77518247e9f5727cff15b49f130ca5ecf099d3ac5351a9ee25acff31ab323f61405de84c74aea56eb6c9f5994c3c3a6743)
(br 143
(pk 8 33 0x3bc1f7527937a866dd22148a5e0753d06137da868590b6d29c6d2d0dc3cfb42dc9c6eae03b58b779a20c66ca6815a459e9781d02832dd4342ca75116eda5714253c686ed68fbec1e2dfb703de4fc93a84a68f9d32c745ea860f83d5e0d9f2ac3c9997bedfecf53c073ad5b9a36777dd4377c5a0d09a8dbb1bc388fcf93689c2e94186f0f457107c1af20b2bf4f83e7f5126cfe0b50bcaf87f47)
(pk 9 27 0x28866e943b2cde77d1be98fc0f8b944e487619f0ee9f5f439ade1e51e91fce6bb3ae8e2887ba4b689491f8e4a67f3a26e89125307af9961f45418fc0f97e7c7fa3bc89ff2cb57a047e07f783fd23f99ce43293178f9d28745d02a38fd963930afbbcbd0ec6fa180f87658686506e720c0fbec74ddf677ef9921c3c0f691dc340fef43b978cea3eb2b90fcc67d251acf086e939fc8d6d451d9206f466545311d9b522579b49a24971311b8da1ae675c3b7669fcbed2f67bbd8616513aee466e27f21dc4de07cbd15e69e1bc6ea624c2ce49b3f033d6d3acdc68a94feb25b3ac3437f23f098252f36cd20f28cfedac38cdce8629e8d32374bd221336dd6629b4907a1e2e53849098ecc5028d2fcf9ec5ea8e5e3f84c7e724fc5c5f1ccd924ef661084cdcf2da2dc3c97ab8dab35945518de86438dd364bc6e653e5f67a1))))))
(br 202
(br 134
(pk 8 29 0x7f5577895c922b28bb6d0544e6d8db874bdab24c5dd2e75c8ee4aaa6c64d2f40aa74551cd332ba4329b8defd052dbbc1a62251c64abdb40d554bd85ee74dca459e2db0a6f9d8c5d297c78b932b69d321f4327bfc98b9e9b5cd1763fc4e6df1f106dad20a31979b6e9452d8e8ed4acfb2eb061b23fffa283f25c5ab3ba6cf59eaf52a1cdb75ae57c7d9b67a61a24937405de9256ae90f66d224df396cd2eb5c99833325b823149e673390ff25c415fa97a2e80abc1a29c2577a0b99b68ab9312d476ef59e3975a3d0f4f)
(br 158
(pk 9 32 0xdcda1567a1c70fc8fe078f23db4818bc91263cdb6bd099895d174da056cd6fd4686f47a8a1d1a9b09a04d61a1bf787e539cecc70ecc665710b566dbec6d7e9a5065706a047e59336acdb2c8ffee48d33495ddeff872cce89bb3e71b6e5059e49e65b2889946286e49a2130275c8a7451dbba36438dd8f494437e9eb03f7b6d0ffa4150efbbf4e90d4a427a2e623d469ade5d6817784d169e14e2ce4c78df340edb40fe5cca6cd3fd99f41f418ecddc2b28e533dd1a123dd3d72e6cf23eee3d23f466517014259a85d9e6946ad812072ba0c4876cd2dbc81caea2b967a9e7bac9d0281fbc5303b9d0b469a54f14e7e6d874d7a8fb9b5d1d5b6584f469b63b871539b9b55b369b6b28f956d62ce2d516ff416b68688a6f2d8344c03bbc1274cdfac6743)
(br 161
(pk 5 18 0xdec25f1b4e4b60ab2e2cd7596eef25ff65322d0c7bc3a6c2637)
(br 136
(pk 6 21 0x39ff65c5027b2613a0270056eee72176530b120d6d9edafd4085e86bee3328e866b43abd1a9b)
(br 174
(pk 8 29 0x217645f5334a4a440e33cd089a7a0e3e5b1d03a5bc5d7f32acc6fe4a6217107d44ddaa8965a5cab1d09a4edb1fcec5b8cc331d6da446fd64909f304f9caa51cdcb68941b74c9ba495f419f8a33757085d3c5ae68ec85f9598dd7e281ff0e6eeb119b4f22f5b9c6e3b3910622f91d8ba0f96e9744e2f616a2391d34ca33f7398d3c6e92e63d192b94667d26ebc8ec72130a3090bb351e68cd12831faad0c32573c8295fa45570c645e212fa025abfd052e55a1d93a4292f81cfe3fffb765b8f994aae196c12911e813a9865d3ce47ddce93a62593173b348fd9a13a28f6ffba51b9c09ab2b15d54c2ff0a7777f1ec774e1f8ec4e598259f385df59558d3c3b2cc4964569fcbe5b0cb28e96a808e5ce62ddcf6d)
(pk 9 35 0x34e19fddd23f606d7506b335b0a15a52fb0e51dcc27937a31fcc8fedaaadd909df6938fdfa059b6b262333a85c750af74b5a859ba26e1abc4204e97489af6ab6a6205a98dae27604fa437cd41c91e4273692656aca6858eb343b861c3750f36e2096b78ec75459eaa8337ef37833378015565b4e9486f877520aa3bc8fc772f0e95104b5d9b2dd9eaa6b1d02736666e19eb7acd0677449d2da94d9af2da97fa6144de1ce6fa8998749ca77b36b7b3d06aa796d37336166b26e1c9bd7474d18929c404dcdaaf2d4d72e1bc6d4e0cc6fc2f2a9e3e06c94c228f766d7c29fac4bd464badccbe53668dce4015edb59e871b44f04835e404f2f2cc7c9789a5c5ebac3fb6e1779bd1b4f13755566181020dfeb23a0d4573f49b94d12912db3db46d6d5fccd7953f086f6659132bbbca7758b37594fe994f390cb26fb6a0ddd48a4e6a0d1aef3da24ae397494e668f9f6be812d0a79bc42096177a858fe76e63fc88e66fcf3354d2f3c868dbb58cdd6538046cd466f1a36ab80def1333567547f66c3a3f43))))))
(br 158
(br 118
(pk 7 19 0x1c332dbcaf247b4fb0bf41796df76586b6a088f50d033f9aff0cdb629dde552d50ad0b448fcc40ecd05188fd8434da3b9b6140c9c9b859568f3d83e831fa08ec7414da1e2ce3d3efd409fb85366e6b286eb871b53717)
(pk 9 30 0xfb82cf9b7779ad9a29d85464927ea999dec5c4276da18ef7a465466e949d30cfded1bea9c3337b6b45a29e11a1e9b7ecff4a0a1694a2ec3debbc64c2aa009ded19d3b5029dee11bc53a6cb62d66b69d30e77a6e1b98546db433a5ac8ac4f86a4ba5dea37d43358b400bdc40cf8ecda373da2bf5af4676f96fd3c14e99b9f42cae37a1c74993727ff40f53ca727ebf29ed30a732e9eda892062e5beee61a18c735046d74bdc9b5b3989a8ce933b928d663777bd60540ac8deeb51a2c7cef543730def75beeb1b9def48ca66cf1a013a71e427249d21b028f368817b9b06b8481cf24c13593e149f43b289b92a7f32df47ad909e8655329dccca79b50ec2a1a08cd9ce91bc4c13612dac9adf948328b02859ac15847e1bd550cda8b9ce1c74c0a4cd8adf661980158edd23330d3cd67a6196ab323cd680bf51b95a618249ecf2d84dd30cd3d9255a6cb693a166b03a86372d54acf1fa099dde0a873a62bdc1b4ca7d43413b2d943c3726143837ac22b4da8ed39ad09cf7a315))
(br 174
(br 50
(pk 9 26 0x3b9273b1d6bd4ad439f24f118addc76d7a1a94bd8f7add8669f5a83974cbdbae67a4fa2a0a49b4f71997c6ecd6ef6a33d9bacaa3b4facc74022143ba192f01cfb3512646695877319f7b93e3dddd0b1f8da7aaa8902706c910366b57375a3e009ba7f69b45ae69f50911a79d31327c6d4fd9b6a8929f146e39669d324655f5914e45572cc4354326636ba554d2efdd9ce4419ddb3a867497dba6d493a6263486aaaeb1b42a08bf9a5593e6e19a18e4ec6d457bf506e979a41a0b2dec9f507747a916ecb6217dd51ccb561b86441e6b3814dd13ba9790bd09429f2ff10486e7e1e9c1d2b35ee30d2f7a74dddbc2f8e86aab79ed66da371b776a811e7f7504dda1e619e7cda091c8cd9aae1d2a97cce4927ac33e69bb04641266f3551c95649cf6add8bf4752bad8823e6b8b034bd54d2d596c5f820975a48983d9f3b53)
(br 66
(pk 8 22 0x36a8d9cb2656b38ccbe2148bac69c7c8f9872432a4f49656e7b6a5a94f1323e6d8de8fa9246546110eb6a1935a87595466186ffe6129c9fa1d965698a48527b3dcda3402a18a7053ee97d272cb2b5cd1b4cea1eeca1d1c29e241daa5feb0cce43276a66eddeaa8ec7262372fbad4374a9e5aa8c11a11bae905eda36e1a331f8dc17e062d9bcdd40708031d5f0de721d8cd081319e074704ca7d795aff15)
(br 242
(pk 8 26 0x30d3d53a2429593dd0105287d675ff94f3b16eb6049d673d26589eef085b6f53dd5468050ad5e5a14fea0e89c142d4fd96c2352a9d56f557596bbd0dd4d09cf71ccf995a03f4c086f5794e0ed11412dbfc75deac9a1584f3dd1f29d08156db7c2864badde3faaafd64e90f05612df6285a872f32ca79ce6924533aeccce8914e0a64caa37f96ccc50cbc00d439f1b8296dd2a177a74d24fff85ada02e15a0b3dc48095e6708cdcb13cc253874cc47e7f98c2db13ba28e3e0ec51959d64ffa320542261d5582aea1377aa334034f3354c97f58dc4bfad9a6606a07a794f979dadf5f)
(pk 8 22 0xc36157bac1ad3a8464cf73dab7c2fcad174db8cd4f991b69ee6369d0fe48cc9f04e85245e493daf7285b71169e3abe1d59ee8776f8a85d51f7a8c565a8119227cc137b7055be3522a49da90304660a82bb533514e91320aff6956fef45084f74726d416697dfda6784466ce0ab7472336696a7a287a47ec25b7f97c69dff42da33a3064da2a598f6498eec31e6923350dd2823736bac3f1b81c1466a3a3e67a327c22cd6ee561962a5b4bdf714b3caee77b88882a134ae5e3df34dadad57beea37cceef542b7dfda29ce9ba921d8a7b4656402d9c33574ae8c933e151956aa3866cc959972b55414e7b5d69f176932b4bd12326d4854b53b0b5822ec111d899229fda885b299f251f453dcbb713dd91f1d33a8e3b3dd466dc2aef4d00f558ac3d4aca1eed4ad099865abbd53))))
(br 182
(br 113
(pk 7 25 0x21fa8b5661d61ccfd282926e1b899b72dd02ef2cacc14b717035b53ad87aa86672de9e749de8519622cb02bda4eafe906a4a85b6a09734321c25de53e2e36f5d086d61cce3d51a35661f2f2858596911e83e5b7177a04dbab86743f4a042955e67a5c4da5b8545d66eb2d8664489c244b6e058249136795e6cef4c34f30ada8c1150bbc6f9a1ba9936a339)
(pk 9 23 0x13ba0988a45ffb7d5da8faacc16377fccc33390aa3f3382dba57408b43fa451b6d0ce674c901666873701609f4b8a1c6e0adaaa8ca9f420986e6d99acd420f816a1a498936fbeec726d75a2ea616e3f9b1ca1d17978a7d540bbc14aa72a1a1caa6e531989b37dd1f853ff04faf352f123423dcda5e654919b343d244cd2f3698816a1a4a98e461abd64987aeccf3109a860a8736a2ba47232b60de8b36dd1ca9ae54a019b4650e3f04a48166d56c7a8a2d86e6957ac7489888d99b40b66a454343a4ac94e84e919bfdcc7a672dc6adf3a65e29cb064c55472da7b7782b8824d5998fcb6498721c14dc332d9b750cae8745193dee9d7d21edb6ccdd2e4e4c5debacae6d43ac99dee9ccacd592da4d082dd855ee7bafb7cd2ce854a132b9861cc40b7e8fc72eb495310fd5c54377a05ba0539979d))
(br 190
(pk 9 35 0x21c3bb7ccbfb867ae84f1f8af55eb350a8ee91d14f2ddcca754190d108b42616a81ffd49d0bb9b11e92d9562e495025345f2d0655925b799514155de121d5c0def24e0e2dd85d49560a06c39f903c41df48ce6c3a3b013b0d984c022b5eaab32aa72728b5c4a7d653c0bd29b62053171d99514b63f509471fbdc6683714dbd82fff11b84a1286bf15bd0205b86cf53dde6b57ac9857f9ceafc261aea758f997538873acb3298a8e5a559967fba710981686862869e3375a954328774ab0ef087b6f8c4ebfeccf8009faf5822178f40f0eb21333bbc4f9944bbc27a0869065ab129a8ced1f10f4f33aca088355ab593281cc93fcdde533a73e714fab1407fadce81e25b06261a7d53b29a8dde0fc5c29e57c5e1c37ee552aaad03472a80d92024cf59da5295acdf74096e6caa0cb9d06a834e998558772426653106a57d6a37342c0b017c414a6af7dcb6b36062d40b58667e0eccd0c8d6157a3eaa558fc1f4dee878efc2330784d1553a05240feb30d3c92f71ef171de8e3d9d81fd2be7487bc95193ec6a87e83416af49d8afeaf582d41abd3eafea85e6be2ff39)
(pk 7 25 0x1da7835d6a7a0a4986893ae2e7636b2814fca7d92cad8cc7275f48775492be65aafe9fb0206ab90382b681ca64ec33171b56c7eaa4987cd056828dd0130cb51c83bd637af06c503503813829da3edda0527f50dc1f42732372b5bb621d3d))))))))
(br 82
(br 218
(br 158
(pk 8 33 0xdc61fd0577b03259ecc26e07f4da73ad1a5ada9ac7e958da36cfbac0e3f70d567dbeef89f3a63023691bd635cf9a5dea381da75577ec99025bf85df8b88daaf70aeebc26f0d6eb40cfa1c6dc21a1ba2ca1d52adde37a2e87cd3094e1da2cdb4125b9b198bacaeef4088c26c2b612e7c635775a241e628b8ee9f7b11cc2c6874488662a3ef42c0ea38fd54322a2db6b34eb3767bbe3db7c4629e6c9f116210cadaa9ec2dec649f850ac0e5529879479b364089bbe61eb203c31d30d0c9b2327c461506660ecc80fc64df320d8e1d4f1ac8d8a2407cdabf699369f06bb8ee661ba7e2c8126ddd6a43f7ce7148b6d0ef93e56a9447570d547c629c5a37bbe0911b5d4496e8a6d039ed0b43a0c1b7dcb50bc2a8b3dd6c26ebe9)
(br 166
(pk 9 30 0x1ecb44f96ba466ef82bada734e836b370bce2ab166ea5b668ccb4dba2e97d0c3712f57d0e7d36dd5bed387ba9edd9f6ed0b51bbeab27c3a05bdaf9431b9eccc0fa5e7be90ed64dac33eb0afa6a3a68711712d35b4eeb8d6d52df0de8709c0aaf1af35fbf71ed6f954d35596a4ab43310b41f06fb5d69c7eef9ddfa0e5af2f8542f3705af7d27e8ab5e40d6f85efb9b957539d55395ec99d343473342f99fd27616eedcdba733aeb427aa1fb6e1bb9f4bea9b77dd66a17174bda1d3685bfdfaefd7e35a0cc433374d9c894adf3909eb26a1a35e9a842f7594e4d819a129cdcae3f7a6dd43956a3b4e6b7596cbe8ba7c5a97a58140a8bbf55e45ea8cf798b75365f891e99fa86a9dd66b3ae0d6fa296c6b51f74dda145c3b6693f8dfe21b9d4633051ac7733530eb1450ebd66505cec655620df3afd373050eb2faa27bbc7b771980fffd2755b14f51bee7dae2532db1b4ea19d92c15de1f25eb7cc62ea1558ab0ee341a0b930a81684ee1b4eafeab034ac7f0ecd45d431b94666cf0996ab305298d6b7bb0ccebba6da9e02c76a3a8e1c7707c7661d4e8d20fad14b3a115396ae75543d250ad9d4f6dd2983efd3f45c8d28775896953a84a1fd39d59b0f)
(br 134
(br 182
(pk 8 27 0x1558c7b36d97d451f5c5ceee6218de8a39fad1710cc5168a0785730ee0f713b45884c414dab630f5c6a2fa5818fc0ea9d2f77b99ed5e07bbcdab66dc47eb3616c8173d98abc7e80e17782c885783dddd7368d71ff09b32eb0f4bf3d024d90e0f5b18b6e69bb3d11785cc3beb3a1dc3c2fa1309b740ac98ade579d34d170567143d6677f8f502178243b9a5b45d2f259c8e96d459ee218c68d428bb359e02cda52808e59a8b848748e5b9b852ada2d54666ccd6710ccd3733)
(pk 9 28 0x50bac7719c3cf6e23f65cf8effecf27cf5467e9985e052ab5f1973eb03fa414f62397c66157dc7a771fb2d3f362ff79474b3aebca10d9b71bd9a3b9b9b5bb15e767fcf9f7a7b35121d6d1bc7b9b8ccefa7d7c6da2ba46e322d85738de3f55136b6764b3e98a241e7fcf8eb778ccb77c438bbac4d869bb9f52b1dc68b9d8b60fffa2c7bd43b072abdce3f451997cc66c379ecdc0da564df49d6665f058e7ef95d6c3a4df8d0e6d33ff8761e4da5d1e11472b0eddd292597cda328a6b6ece92fbbe0acd53c5f8b88e6d1b644669d8fcbeaa5b874f87b56c6de6b5dcffe78475328b167dd8639bb90c754a4ecbe8b01a8bb3708df18e49661a24d6a1810ed468a5f10d431a2db11b68d51a288662392f8162c8d1dbbdfa9f51cdcc742aa4b3b836bc95a8d14959d1b987a4b51c876bcf431c38781dde0a3f715517dcdcecad00bba5151f773da6b44303cca3495c58f4c2c5472f2373c30ebd95986a128fa4daf3034e4d233086be61017185893eff692a83e84a1e62f9c942c27d451963519b92b1b8c67fa44ac62bf85d2814bd4661a35ac9f337b4a3069432f2b79561d61af672d))
(br 182
(pk 9 27 0x1ce392c9f583dd2a1116665b74837a2f48790fba8103d06e26770dce7bef16e8631a9e5750c3dd742759ca2ffe1435a9c24b3db6e50bac29fe334396e6e3a4deeb50a2e299ba8754058fd43458e5de87978e9ff1b686dd19a6ecc346f456684c5a6dc2f258b7a9cc3bab2666c3a5eef89bc28bd644f103d14ce62533d8decd6d050cdd27266d3c134bcf63f33aab1a1e86311cb34dca33ac4c43459dd8cae872988e3766a867ba5f42286654f1995de331b6ceab6eb468a7c34895c261bff94314a9c678a8b2beeecf2c3684c7a6d87bbe37a05de8ae24543e69ec6d3716e5743bbee710d159a63ba77a94268725a98fc62a1ad8ce5b8b3ae5e29eeb6d39ee8b7092bbbddf458f7a418c3e174bdc59d3c127b1fa2c6e7b96ce4396eba4cce87b53dd78ca7bef49d696cf6d02bae1ce9092ccba3d1d64b6d1b88f461bd79d6eae384afef86f161eb140bbc07f5c5c6d53285ee0794d160ae2ef59cbc0a8b84d6cc2ebcd04c4b51879b58cae75e128e5e4ae05df03fbd5e3dd89d64736fb318546a577b8a04f63d36e9143f495cdab6cf45d9a539b2852f42ee194af7758b49662530382516825b45c6ecd393b)
(pk 8 28 0x2d48cd53b9dc40b07550bcc34698b9c661af4a28bf4602e6ca6a3837ad5e2fa1d2dba811f95f8347a8749c295517ddd6689457fabc7606a6cbe5b7dc1beaf1fb5d6e83e1e74d9353f080f4350955d61562f758ebd727aaff050f06fa4a629bb9ec83a190f5e7143d080d3db2cea8e7e43b8b2ce9eb50ad81aaaa157b99ed438a529430f1607aaa2cce3d29abd81a0596d6188c4ec2682eafaa74be88462db457f83619e25310f9c558b578c81c1eb375b1bfcf645f13303d96eb57e7b059b14fc2be553097ea9c0b42056181a0a2655ebbb3e2bf3b8341285cf65a92f2d4f26eaa8eea41e2d54e6b50ce959325d0f7902e2770eba93106c7e1a55bfc9672611945317a6cb0521cc54744d52ad08e5165b77a6c1b17)))))
(br 94
(pk 0 0 0x0)
(br 202
(br 134
(br 112
(pk 8 27 0xbe13664de66612f8cdf6d3a25b61eb11184acd3ae2e36c37e38d9a744c50dcc266615f118a8eb6d8cbec23bec388fc12ff595d4d68ccdb9ac112c563d6acd3c275bdba90959a239582a1475c54bb35d4b86574ad9e75eac667236c2a198db195543b3e6fac250511d7e613119b85457c659e12a1d6c1ead9d79e28eb7ce9595c239b867861285504beda1fdb47ee25f631ceff1da5cd336e1194047ad3cd84a231c8731b690949dabf272b8acfe5b34cf61d993146e6c5a67bacdd472abbc76465155390ee28ffef1c8dc83157c1b88f9cfe3de14536fc876c21da8990b7cbfdb43d97e9)
(pk 8 36 0x3ed16eeff438fcd67d095068a02ebd6e2ed4afb774040ee28746884f68b7dcdb84d612ada04c6129b9ce7412bf89be9620539da5d8d6dce8aea55fa362db11be698c8c9b46884c502ff489ad12d59b6a27f8b9854446377b81bca706f49ee6d1bb352e723fd3c630deb68b81784ff396ec7439372d4d67b3e9b4f73f98af8be01744b182b9cb5451c90c08fefa47fe3579a40ee2874055709ecc79a63370a76d39cb6a3ccd6631289b326dc5c7f9caf9eea7985cdce32433ff90c2019ceffe91d169e4ce30c90c2aee7b3f9ac254699897e3578a70951766853b69b6e6198b1b8865f3f9acaea579eeb))
(br 143
(pk 5 15 0xcf19f48bdb45a61ed474a747ca35f77956814bc3728fa44c0dc2b3)
(br 158
(pk 6 15 0xee86eea33135a569b14d4629c47ddc5e9581a8d678b4c5ee6b6d5521cf419a1b19994626eb23546a19dcdd4f)
(pk 9 29 0x229bd84fb0263785bf2fd65e32355cf4e8aa8283785259c94e610d851cdef4dfe3e0dc2653836fb0d9b2cd1acf47c6f0a7c3d7d273a8aa8e729f09ef99b6aa3f2d95c64de632192f663094e0d73eb31c7cd654e0d73bee7329dfce73d3fe2ceb4bc4c740daf9983787a8931bba3ea384c1b598f797d2af1f853d54597dd7370e1bd5382aac0defb8ed1abe134b8a73197bd3a79d3022ad4e0d2d0c30e3d70c750acee4dc68b70ba8946723bd998c3437e27ec528fac7fa7f4a2c43316794db49b01d7ca6137a60d368de2e0cd4784726b75abf7a60d1da2e8a6d3143e68235dd9ae60945d994c66b699b0eb68ba5e538c39a15551bebd0fe8b29c34da96cb48b3347c6deb40d0ca318dd26e75d0e3e0ef538fc159a376bd46b477b26cad46f19c9479e1d51c7295b9e2c97ed4c40be3e81131dbee31c68cd991f50d4c3da8d09ac9a52ea54f1da86af67d4ec0ca63a770e529c8f916b36375d0cc4762862ed19dc8fc09ee6e3b9ee330566a2e9b2f9cea3053597dd66e15e3e74c7bc81fb943dd90faf4aafb45cbe9b45317dd47038ee248d8994fd323))))
(br 158
(pk 9 28 0x6f1d863d28aa31fcda7c9f6b27e88b5fa439189bfb8b14c263a472c5a8ccc0f8b8c50f4f10ea3f7430b53783d64de4430ee1c26a345ca6a19b8fe5347db5d67591ada0f8deb26a2374adbbc682a79fdaf4faeb1ea3e26e35aeb1e9398fcfa4d9bccc8fa0629f8f6a53dd7143d1dfd3cd171ba1cdb1631218db430794066cccde3b45d052b3696c74c50ea63ae1e8f0836e53d1a3e1b86c5a2340902e71acf39b39cc4f8aeb67fe94a517c6779d9f54f10d431ba8f089adaec43455a8e2be9369fc4745d365b6247d853e4d99a982d9efa546819b734a2e333685ed38b45b29c4c42751c38dc268b199868a6cc2a64d86cd7d60bbd23fad8ff84a63fc2b45d365a8cfd6d3a04dfe9822bbcd83cae831b8cd4c46fd63bfae8c4353f0887c2fd4df7dd068946fc8fc676d69d17358f4373efae7ce97b0ec436351a9e4db4e6d1ec5c66fa5a83fe6fa544fa8b44a0f09ec650e218e92beb45e6369edde0f2d21d366b4f8dc8c2307a8f3edf)
(br 166
(pk 9 27 0x7da881fba5fe91bbc9a61791f9f3a719cccc371d85d07e6c3cf6e2e73ddba8b45d6d14be28e8b1f9f77081c75da563ce3194087c838df1740f94e4f8a9f42f1b9ece94f9ddbe27e2d0e0f79631b8f666e7433a50e8b86ebee6332871640c50e2dd2e25f451d9deb11364c81a13915d9dc7516cd45d9ee3bb1a2853cc34b3b4c29d8853f95be5a8bb1a2859cd3078baf23dbe9890c8b005edf0543b5a962b36e9f4aff4fff725e671cb2b51f03f8f3c17beea154e8d3f944a747de5431ab8ac68db9d5f9c8878d50d2b714d97cfe7d3b1f61783cd6a1a7e28874ff932e75b3f4a14397fac7bb59f52b3f96f7621d2b6edfb6fd1c1798cbe874fa84d7f71bbbd8d18a118fdb99f719d283e983dd617a2d14f607f75c4fb40bd3142c37dd1f75f49df3e77a79ccdd4626284c8f2da994384ebb36c29f2b473378a8b97ca9ce53675b9a24330f40956699cf2b4d6ef2d47714eb64539286c9f49de8ecba738db3256ef2d8cef4dba37062b1a92acd666fb86b50c5e37a359331a7c1ef2832d47214ff71d87cf20999cd71f1aec98a73d33bae8d6f7013b009ac53b1be5abef026d6ccf4cba7753)
(br 182
(pk 9 36 0x25662e9676367b56599d3ba095d5f8f43cebe740bbc07c6de90f599dc6f77bef09175b01fd26d8f4ee0dacc6f77e5886e651acf89ee8a3f79094a8e4e2fc1b3683e37bee8945f09d264eb15e1c2d87d1a04ec79e97b30d78fc74e17b81e8bb115e283b5b36a25050e673161cf16cf41bfa5151707d538355e6d7f0afd22ec2f11cdbbee873fa247e7b3e8cb3cf734baf988646d9cd96f9cfa4263a21c589bfb0783e97bbc93d3ca7dbe7497e1dbdc1b1b62e8b408fe84e229fd3f62dcd8f516cf390354c2d8fcfa5bb2d16ff7dd02af017d67b0161f363942c263a663688307cd2e76d50a1613457f9b657413dd6df6c2534ad023f65b9bac3b51878ce86101330588e49d6c0fcb7dd6681369d743313584c04c5b1fd9fcb7e2e598df4f0b6da74218db05cc12c30b3ece4a1f100dc6a6c6475666760106befafa4938cfcd12bc04d1ad9894dcd0233778db42859421e3f43ee98ce669b759cb38a7b96643518f40ee259a9a5607f081ab71d8e90ae86418778b695e7bcf099aca309c389ba329b11f62e3937)
(pk 9 31 0xcb1f6d7cfa851682758c9bbc96c0fc6615f2bb55b932d4a171618bf0230d46f71fb427b4f927b8bb9f65f8cfa73accc219c943171473e0e1b73b452d95d311c8cdd6810d01ac55e7a0e9d1d7a047a774af3c5b01bc7d2e6531d8ca2abcab7ea868b1f8347f870a1cb47cdb3e957d241d0ce715c4a63fb8c58fef630c7c3c7dbbd47a41e2194d5ebe4581c1a673e31d08f4ce0da0443078ed15cea3199565306f92c996a55a051ab30694ce400bfda285af8ed5ecb2dc0f9f3a64e618b0169fa19cce40f74a9f0e468687343d603e1c397f5173bbc3b8b29988362e1988fd1a34ceb31e9d2ee55e10cc3d1732cfc8ffd9d34701675f4a05f6b345ea7037e40f4fd79d2a21a749c8b5a19b0ab625b0cca2c3441e8b46e65b7d8ccd8cecb5f0eff405adc0f8705f17d626ceddc7e2533618cec3fad9e5f51af2d42d66dd687408681db3bec641ae70f1bd128a5f19b1b3cb65a9d318761e2194fa28b67c5c43f59d717a381e7b4d9e93fe5422f9cdbe27c1c67a1bec23e320da9cf8a764dd2625b59b0a86fe50bfde586bcc27f50c340f55eecbc36ca5fa810c6fb38795e85e4b52bf2e8e59fbb)))))))
(br 94
(pk 0 0 0x0)
(br 202
(br 120
(pk 8 38 0x3d9fc1b5ca913a66da250eb5490bcd3286da635b287446da7baca633ff668db12bac7e0a4bb699a6e39357d2690447f998e4db2d99abe2dbf81b77f5829abe90ccdf1924ba8b0436d328a1087493c57356ac6486ef6ecd245c6331ee9e1d8b174c63312eba183f921bafa983ab2b53fbbc65bb198ba6936ca6a788557763c04b698d7c5a94a0515baca6349749b6dd130ce6ceb97b938f8d5c7b0c978d84912badba949d310ceb5f09a371f1ca1cda9b31d0cd63b73ed5af41b937d274dc9c7cd66910d4f2f8e4db1afd5783d9b46d4d98f23dfc5d24b28b6646e886aa5f8f8a6efae3e6ecde40cdb5eb9326e343bc796e1025330536a2d0e9b749ad85fedd4523515bb7fb0f7a3b73bf52f6bd6d55e97958aaa6d7a6545a4ba54f190994ee623)
(br 166
(br 58
(pk 7 35 0xccea4927f3334cbf445e886e32f17eaa0cf6af053e872b675174da1dba515f488d6c7851e3c395297ee354e8395b759fe4a78a8762c26ee1b6f2a7bb98fa48af68946a37cc0ac7eec4b12c7d437f988edce575d653)
(pk 9 38 0x28e14fe51267c7acd1889a3a34bd147679fd0edd7d95747bb35bd07bf14e865a91e23c7e8a4ffa2df95d5e13333dd06eeeb358ea63cae0a8323cfedb9ed70c645acfa343a2f4731a3fbc51c2de5be6e8ba48ca1f18958bdc36ac6517a4b53da61846b4e995e35abf55eee0ddb730cf601588f17853a71563e0c949ada71cbe41fd2c0d4a2bbc7b933dd372f45e8e61bbd0acaebad056d3abdfa3bb6e6b01728c3b8ac7eec771996e8634e6e4b1add25aa5eaf05c688f97a056c0dfa2d0566a6d1743a526b75a34f63bd0d563badf0271fa524b0b51537017433c8e545d5e574d70246b46e8f538f81bc68218dd9aa3bf554fe0a6515773a71f2ba949d32b2366f9d695a9e3374c6c87d7acad272943daadf2984c4a51cdda77ea05deafc638f59711fe9ebe328aaf732d8284799886fb71052dbbd11de0560ccdf35290c8ab3c777b0662e862deea1caec7c0ad0c4a6b7598fa51b6bd14ecad099d7dc46f4a3cec3ec7e0c33abf2b794a5fedd895c917a0567b0ef11ee089b8ff36335cf15c54920a7fe90544dde3e31bbf31de3629c772e87b44c53f99ab761367abf4df272a4ad5d1a2df7311d853a6c6fce5339))
(br 58
(pk 8 31 0x97796dbfca38767a0f082f4bc78befe8130e68e65be37b6f092c19a95ddfcc3271937ba4d9dce5160c6ee95f95f6ed368d7599a9b3fdbedd8ac29792d563dc4f777a896cd33e82bf5d2af43a2ce99a3ae6d396a4b0aadf57a368d6791e728745a6dd2dd37095dbf84731722f4305fc6ee6392176b6e183e692ba150ed0d76ed7aff67b75d2eb5beda66b9a52dd32a25fa9b578d492d17409865a854fe8da9892db53dd2dd50c9615418e4da7f30cb574ca33b0ee334daedcd2a196d1b4b98fa5af5ff1f7e9fdf74a4ae8edd6cf1cd163cf6a3655a35fb462531256eb19b34c31d0979c50e5e260d0916dd19fc7689c7fa50cc867b9951651b10df4f3a61cd21292e26e18e9866ee798546693284cff8d413e98a0c72cf53cd33698724a7)
(br 78
(pk 7 21 0x14e6636a8d29d1fe926d6ce73945cbe791ecbd35a1597aaa4a6dc6f0e56fdaf5fa2d668a76d543eb1d3438ea6cbe3d1ca98a35974d4f10c74ca6215759fcbec68ada06ddf6522f005f5a34726ee6fb055505f292cb6a5c759a6bafb7c3fc7d2f4e54094f10dd61a77)
(br 66
(pk 9 34 0x7193b69a4327e57057e8340342c2d9ed295117bdc0da79e9d25a1b45e0d53cd655a88dff6ef2baeb06b14efe8fca5de970692c2aeb8729ebe198b8751e133904f3429e341ad2488b035294e14ef7478e4b51791e2a2d4946f2ba5f759b8f73590c36f49ad4f77a1c3dc4a6e218a7d9f28b8e59a157396cb52fcac8daf16d274953dab73a2cdb053298b35172f887849b34e6ec2749946eb31e5a886595f468e46f169988f0da2197e3f08b5f2657499a66ff0c63d652e0a89dd23347cb6699d099e912db17e9fba0dc592d9fcca9eda808559a7a5a886330667a2575d0c056d6e8e43d9b1bcf4cf76e84c7345ab1fe86749b6d59b8c527344199337586b0a57199d27b4382cd9ee6255396acab9a8ba8673adc69bf45ccb4d82a8637aa3fad866c2a1e6baec8651a87413136d4f4975a56cb1ce7851e246dabd2368b7912fe1d9f4151f1b6896b5fef215b4f249ed5f17f56623eb6c5f67acc0473caf4e749b52b3933c3b7fcd1d35501668fa369d9ed65bf8e4c4f4a789964b7431fdef1f466e9b5359551f66e13779c6d63dbf10a24cc03e19b04add50f5d0a70d4047262af972f8e9fcb553)
(br 116
(pk 5 16 0x12fa7855fd7dfe974a4cf356b34f45a28dfad0e6b7ea0466a1a6d17)
(br 112
(pk 9 35 0x1b732c13b3c0b8f418fe1b3ddaea5282b0e53863dabe3524d99b266effe11a62f439947b644893363d0e17f325c65c78cd0e8be154ea1bedc9617e332d9edb3599a45eab1a524b6e92f3653dd258ad2944b7fd68735aacd7581d792f36ae784de3f99e17ffb76c6e709ca1b7714a18456e4f0c690ee933ea9ac66af6ecac5f4da8639054a51754e3736e959d647d517abd0e6b3fb3e8e3ac331eafa292e3c64f750dd22bb6a1cd68ba6ca1bf92df9e258551cb819ea5745655558daf6850ccb9a9fd6a37c2a6dc7a3954e948de616d4b4e892c566b970df5e8df2fd055b6aa8dd0ada78f65bac6d37985b751c3d7b4e6726699a1dbaaf46a2e5a0de9796dcdd2e18b7ad9a8ba6c726d451911fd72eaf2361cd6fd05776117c664be6b3da2e8b4c6fae244b49a6650bb912b98f9955ce35c326dcc6ee1c39bb3e90c052fa8f0557e0172bb879663f2db224e9d762e118637fc196d4516e6cbe8ba5e393d398dae71b9e05e7d8f732b8c8fdc32d8b4728adfa1cd60afd33db51757d1cdd9656dae8bad3b19b62ecda93da0177fabc8fe6379f5477fb7c24c79b45e2d2caadd69735a35fa25)
(br 160
(pk 0 0 0x0)
(br 84
(pk 5 17 0x19a4abc5b8aa785bc2ee5f4df24f4a869735d979ee392d412e7865262e4de3)
(br 188
(pk 7 20 0x9b0236fe140b34d6e4cc32d52b2baa9c656c83574db732fa6da744a5e5a8e4a622e53c28177a8637b266b08ab387937fa4a5dcc725317a56a9cf54710ea2b73496330c96cfb7dd2a3a5d431ca2e532d)
(pk 9 30 0xd345c6e9b69c25b7d15122db697cf76e96a191a63690cdd5fb266ad8da5f650cac96a4b128dd6d8a1a6daf78f53c1959711f99bbc74129b9ad0edd34c5ac20a5b452f925b7a48bba444e19b9787bc7ba4e41990e86076cb748abf1e4788b1f9b4f0c233df96e5b44c7ba402e65ccdb1b7f45b47bdc0e8ccb6929bf1e0fba5fa111be136c034df0bd4512e9222aa577dbf4dabf8c0cf363cdb7345a6fa48cb74d74551244543749ef0247965b41ca456611e5971e5fe699b53a6f9699a4ae29ca2e74c38419945c2f25f10cdb491cb1aa73ddfc3f854152196c95c93cb2d2b2dbde3dcd0e960cd170a5b3eca419809d1ef774bbc7efb731943a860dbfcbc63c24b4485e748a8e5ba7bcd82b788781a04495a8b521a5967a44bc62571eef7d885fea3956c6e94096dee65318444a0864805d368b87ba86aa9b7492e8af1a2cc6e6b656f9bb6d9644ae62e8fec326db5294e7bb86d8cc4acd1cbf58cd670f083dc32f168978fdd12fddb21959a18f70f4cd7d2b53)))))))))))
(br 158
(pk 9 22 0x49e953d64dfd9a293eb63d0fe2353e4c5c95a9a88ca7dacd8d4657778fe896cfb9f29998fa5959b3c74ddccb7430f7430237b7377c08b5bf69e7dd2878b1bb2878868945cc8f21f149fa23be322eca562056ca317d2055dcd2d3a56b2c68b661ea99f61b51adf9b22e6b43ba7ac23fd09b0562ccfacab41927a4a307839167e45c39fc55b7e9beb68b90f4322c37f33736a21d9925171d63597a6379447e83791d329b6cea643d3f08b649c23f2baccce61536d0a6a199ac8fcaed3b7e9f632d52b519dcfe8a10c7a672eddfcf629f7867c8bb7a1aba8d256f9eed39b9150b3ba86530f1a6a32cdd232fb4596d6474bf28688a496a1ee780d44fa1a4bb88be92d9eefe28c5524cf6f8e4c7aa30742707aa742cf751c55e9c0107fb367536d00ef2ce599d45759fc665aa49dd9f4f8f)
(br 166
(br 118
(pk 6 20 0x11e51479d70c17f923e2cc9e6bf37644d66ed931c867368745c14af9ba3a7e26ea77b82b9d5f73758ca2d4739879ba7bf934c05f1fbb650271a1a1fd3670db5f6ec6cb5)
(br 112
(pk 7 25 0x12f39bbd56a1fa6a9cf6ab43b74265b81cf61fe5bf1f9b74df05edd2f81c72df99c3974dac6fcd6ab7d508934497fdf59d639509b8a37e36c99e63c97bf81bf957b09c5e9ad6fb6a556798d6d7f45b05f1e50c68e6567e9b52796b2da3cffbb03531e2f359e6566dd42c02fd6ee8ecf)
(pk 9 32 0x4bc49822fc78aa1c5bc66d8dcfe1318c0499c79ef2f122be8774bbe9e2184dbbef56493fa01fa3a3c52b28d31ffba52b0bf9924b415792ebb9ac056cf38f174ab1dd9536d75420707c8f33dd6ed471363741058ec5a2a2e8709f13dd2adfa6b07d44db452c90dde8bd3c8ba1855f351d1e2e91fe514c92f1fc5a6ba78dcaeaf967a4657b8afd163cab07a7d646e3295a869b3e9ee8ba1f1b38b67d4acaeac9ef1b1071e28e838f6ed02268d7e9ad2bcf37e204dcb644f4827855c565d314331640a6c764bba34774d8c994d695a4f303c9b9f69dfa3a8b8cd0e2d3f9ac599b2dcd63a87ef4798d7c9b09e6ebb750fc9a44f96e5b77956a1790ce0413e2e95adf45591b93ffa4796a1ca34324b1f4bb9ac52b506e8f0568a84268ba1cbe1def45fa7ba59d8cb546d9e2f837678b19c0175f1dc65a9171a8d96ffc6b93d6105d68ba578db545710a8f72194f65672d59ee68b46d36374939)))
(br 174
(br 102
(pk 9 27 0x22c65c5a71eadf74b745765a4e0717e0969c6f519c5426e8ac6fba23dbf88bc546c6575be0974cbc1eaf25e7e7ba9ec2202299d198df74f751ca190c3f20e86af4acd2b7cf753d9613e2a14551ba58e7c53203baa7a5e3f6159b8bec67e47f44acdade04c194fc255843938fe1ea22cd3f8bbc7f004a310c66ef5117e0e1ef00cf8ef33372bc8357f7b8c7fdf9e45da0d8d09d4797836c3c46f24e1eafdf60709b7e027978255ecb790a47a82037c5fd8c5ea7d4c8ae96eb8acd12333f3a443a15f1275f4528c5bec7e5cb3e7b8dd667210ca1a8f4aeb03b761f4d2cab23269f9ad3c415fc629fbb52f484328705d2e6be4e94fbdca51d04a8eeb7fa7dd28a57a7d14c9eea7a2f885f8950cf7a33082459d0f89069e0729fd6715f51861c1bdc7ba8fa4a29fc72736a073dedf6d)
(pk 9 27 0x5927dc57ec99a25047e7b8c81d77b34316a5f8a3ddcda75bf2b1257d94b34f0cb4f199fd1282058cb7e7ba878c8b19ab93e53e2a24b27733ba28eef415a79f46e697f6e9563f4ad47ec6eb4e0903b8cfb181bf3d157e9e260fe7d0b73190395d4f3dd430f27d4f576c25745a2a567b8cc75cc67a4ef54fb30741ad9219bafe595f0cb496dd274c904f2fc1510c07c5774fbdc6de9e3765aeff194327c0ee2f753fbd16525dcca0734a9e7b8bf77aa54aca2bc661e78741513dbb6649d4353c4db47bb9a7ce43a784196d450a4ff3322af9e8da9a37d046df7a73390af840e8b2b3c8f65e0be8f463c97d2f17c7f3ea1b987e7b9bbbc5b10f747f53cc86e3b6fbbb4ee9a10c39f64ae6d84ca3e661a45ab70d15165aabb1d59f58be2bcceebec2fa4cf9ba243adad5acd471cbacb5635953))
(br 171
(pk 1 0 0xa1)
(br 68
(pk 1 0 0x81)
(br 183
(pk 7 20 0x13f5f471ea3509c1e32e7c1ea29382ca353943f23a1bdec29cfb2cf60e4ff78afe76f94f50e2e21c7bada868da8caea7b754536b31bdfd03426100b0fa359985d34493a994686a12b84fac6167518fc26771eabcb7e8e7f8e9ddcc12f29bef559d23da7cb6a2334385e1bc3cd2ef0cc3e133cd9a86feb7ca6b51fc9b17b3c7a732f)
(pk 9 34 0x30cdf1ec1edd7a6ef14d70a9ee27f74a7cd6f0fd122dbae943f31fd456a51d390f665be07cfc18be7b4da894d6fc5c8b6ed0cdf9fcbc9797e0457cdf01fa2ef093d7e37f5a9e85c1f24ea64d86d3eaf3dc379f93f0633a0ddf0edd3bc6f6fd67c4335b8e737cdd537fc221e7cb43377ac9eeb53dcbcaf2bf46cd309acbad6f81d467d141f1701f97c08cf43cb309866fb68af67492d4d2877ea3695a359e7ba2a958cab5f2da04ee7b5be3f50dba717353d4466a1b745957edfb3a9adf38a0c7e1f9ef5d1eaa75146d78a6dd0f0a60ea1c2719fae7e5e63e9599b4e8876ecfa484c2a3f2d9b4efeb7ea04b54ad1a74d15982961e5e958542def9f7e8fd020f6e9b5dcdd84e9ba1043aadec0d53b3caf1ad27e9f5e0fa8d0b7f142fe56f1748d6a9a88defd409ac394ab369cd37f08cdba50d0c7f0d9efc88a036a2ef5f17fcb3accb51bc7f8da4a5674cdb3c619e8fe5e7222d0ee90f65b7157cf90e1e3306c61c90b73fd28d94c37d1bf8fe0f9b0cefe727f83d5e75d11ee2a958e73c8bdbf2f26e04db47))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4.result
