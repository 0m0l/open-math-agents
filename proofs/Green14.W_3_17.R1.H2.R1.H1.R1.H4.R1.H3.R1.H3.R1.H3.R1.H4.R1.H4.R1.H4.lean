import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4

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

private def cellTable : Nat := 0x10006f800359e478e0012300045800794000dcefbbc781dd800259dc76cf0bb4789d98002cc0030600090759d53aeea4001b600172749d13a6e81d873e0009f0003a8007b400070e5b94731c939ae440019ce3b8d0009d8006a1c470e0010a709c138ae040030e001806f9bd8005740010cddb746f1b9800269b86de0008f0002880010c0040e001fe6c9b1366d84003c4d7b5d000e535ad64000c6001b66a9a9356d41b469cdab4d0005134ad21b668cdfb44739a1800624000f2000a7000cd33ace19e66ccfb35000628006799865e000f265995332ca40013a00031000a28007a99063e0002c6398d322c64003b0c5b14649898005618861e001370008f30ac218660cc9b050005d800744003a6002145f97d2febe400104bdaf460179800231785de00195000b82eaba4002c0b9ae45d9718006ec002f8b7add000d02dab6400280b5ad5000788001ec00168b3acc5a1652d2b217058cc0ac468161800734003e2000cc5795d2beae400128adab5000558005540037e00210559558007a15454cabaa4561512b2a84002ea001165394d800194003920005452949296a44001f4a3a8c5314529ea24001c20011a5094180031c0032e000330011627a9e400406001e64e9392769c40044a000084d93526e9a4003be001d64c9312669840007897a5c4f92d27e961404ae000ad0005725294400332001d4499258005d92448c93a444a92128690400112001cf0002723a8e40002a0004b000f980089c004448ba2c461158000a91444e0001f0010b8008291043e000170000921a8610e42c88a14449098000f90841c8ca0c46905236824003560004040901206804001707f9fc478fd800594003787d9f5000711f27c0fc3de0017f000d61ea7a400182000250010e80000400040779dc3c0ed1e2764000ec759d50005e1d2740f239c799cc3d8e5800694000c200048388e180077400402001a6378dd1be6e0e036c719b5000b41b26c4002d600112358d5800598d434c6b9a4390d123e6816033e0007f0005419a66400322001c5000148008840041c6398d0010c18a624003f6001f6308c1186604000320000b0000317a5e40001c5d975000131725c4000345b96d0001d16a5a0be2cc5f964320b1192580ca2bc6595d0009980020400124559542b0a915a5440017e000b6298a514e524000da0013e288a18004bc001cc4f93c2809d800344002a44d935000508004c09825e000b0258951324a09c24c519250003e8001ac000884791c2408d8005888c22e000cb000c61124408a21e00157000af10a4208620e0016f000d78000d4000ae0002f000110fa3e4003dc3d8f41f87980071c004103b8ec1e0750fe3a0801cc408e5000a50e23840014a0016c1b86d8005e4000e20005f000068001486819e00072198650d23206a18c358c41b0610de3008217c488bd000698003d85c16e000c3000fa8007f05815e000ea158550b22a400190298a41685180062c00372000981384d09e264002f425895000ce800014000cc2388d0002308a2240038421885000fc800768400fc2087d0002c07a1e0480ee001460e8390921c0500de001930009c06a1a4001de000840c8310661840031e0005d000da05a1602e0ae001420a82905e144003c20014d0002d04a1202608e00068088218006c4003460004c0781d03e0e02006e0015a0681980061400366002050010680004400450098250001b0220801403c0a81d0000e01a0601602c0b8150006a8007000801c0480c0600504e0203600c2e80433801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10001304000000000000000000000000000000, 0x40446d404c00440000000000000000000000000000) ∧
    ClosedState 279 (0x10001300000000000000000000000000000000, 0x446d404c04440000000000000000000000000000) :=
⟨(br 182
(br 160
(br 94
(br 156
(pk 8 23 0x7edf0ed994d51026afc886e45e21ba8b7bf0dabf811dba790394af412446d210588da9e486723fab7172d50885e2a57a233e4f9bd8f4ee3abadf299b486bd5fafad95ab6c3c595bcda5980e0f0a8bd686f4f8be0879dbca949088ad41ebd5058362092104cf964f137b8db198f676dae91d8b759a0582176cc03a17f03cbf5d1d9f21116f847c9772cf2cb2a11721db11b6d471f48a4d9f6966cb1711545bedb810398763ab537aa4b0db2b1385b6b371b2d77afb29e08b37f27)
(pk 9 32 0x10b058f3a8b70e80e01c737695f75b4090215b5f314c9def220fc35e3abe8c1f88e7c3cbdba4fbdd76bac11e79105ab9ae83db36080e3f72e52077c12de40825ca1f1501da295b1a7f608cb7dcb65745e6ff2791029e9194658d13688f6f84de8fe07dc08bd6eb29e792e7cae6f32a0d19469e8277c89bc124e0fdb13e5272742f9341a676484c08cfe25af96cc235b1f686fc7521430ba0d0359c0b6d5640903b67ab04656ac839636c070f47a923d563ec1a4322c78cbcf76b2db3609bc13bebf026fc3f41de7b2c86bea9b6da7a4e4fa10887818b88127cb74097d6ad1460b7bc2e9ddca79df60afd74df0e10de8a9bc756b862acdb32242ed95f90835757ab52c85bbfaef41d8f57c40a1fbb02bd43f97c0757ccf0fca6f1204fb05f3f93b91cb841bfa43afe5ae3c1e579085c9c4dbb47d83ff19f798341f64e6417cb6350e1506da0fb322f835e6bb0fc8586babd0fbb50649dbcdb7f65bcb1ed9b12ed3e52e563402127527721b7c2eb5396f02c88732d49c24ce5aa185cb25a81c277699d922ac165af5779920464fb3cf164b763576b50e7b6ab7b85c459652d9b1ad))
(br 184
(pk 8 26 0x878d0386b16cdfd1d7f80e40eb5db5a26b5ca9e2ea094305803f8adafd3b2045c1ce05923eda737902da3738e120f2067d62038b35a00e6ec332f5ae65a1a773e85920509130cea3ad6a9204dac35f9a48b2598b9ca7cf1be7fb29356a2f5d7f90cad22e92dbc4e57e0dd023ab740b1ef15b9821e0bf68ddfe544b20bf9edf3fa2ced7500f5249f2a273eb8660a3aba6b41f73de3102249bc7d8a2c7bfcc3e98d36da5d03c038ccfe81145db75feda7fd7c4458dd7185c46b486ce05d3d7fb6e5803d9549c24e790fd75e780e2defc91ead2b4b22a87f7)
(br 194
(pk 9 29 0x2ef2cfe175f9b45b4fbb5c465fff41f8b8698e431d796c6321040d316fed97b866d71c08a887ab78d00d6cf16d7bafcdcbd1033bc020f4feb5da7166b440ba5198e40a2ce12cd77719fc9c5f9887e2cb1eff3fb8995b8d05606db18ddb63bcdee4905dce5fda88ced4c87af7a8f7b8be0d0dafe6e31790c8bb1ad937ab5e60704e13b68767081bddad700b1bd71d78113bdc208039ea24b2d625f414e1635c4ab7927ac459199fda717b64de9f078e892a3ce11938e5305603ad61c07f48180ffde63fc1868db8d0db51ad35aee39c5479e6ef0cc59039d27f41bcc3e33798109232f6c196b85acc6496b5d569dc3ebeac569791991bf6cb6b271c208615de1583f0117f3eab0fdb2011c41bffaedf398b481f665de061569f973ebf728ddee46276ddd6c66df982e715e91dd82e8603330fe89faecfd977402bb0fc548db6d8d2c41ffade2fd0aeaeca55ad6bb632fc1b67be3131eba21bf5d9ccbb87021be34a897ac4031721f901c65c08dabf26a7701c59634de427217fe82e06436ceb45f6b6c5e4c836b8ddc561ce1ed)
(br 234
(br 100
(pk 7 22 0x15ad2be4e34e065898b6a76ad3b48cf49d81c6308ba8daa8cef2b418a9d49af8505535de420b38e9ded675aedb263648bd3af69b55aa62994420b8d7d38ed3d363a8097b0241f4e8024927b6a29a3)
(pk 9 28 0xc91cd3e01d690b1a372c67f5a8ad0dbd4fa090dd7edad13ffc556522fdb6d44244755a7d81a6d1b4fbbbde73d2d60a1ce04f71cd028c3cafd9d417134fa9f00a3193dbbda771afa8139b880ba7dd753069355e0b00a9b235f503ad7005ee3989dc713d312b605e6d3924818706e7a8376d09688cd9cc7f975c5b220971c9e9d0ada8875a75c342746072c49ea7d7ea6c245926bcb5ae276c8fb5f4e123eddb0bc1cffc02d6bad67c163abf0eab42e4246f39fdb40d8705f7a0702ce6afb4ef2038a659b25fc9c62529dafab4b5ae010e60c6b5c1849348449f310911b60a4fb8d17a73db10868b66d164fe0b69ce383519b97d237bc085e2a3fcaab4db3e8120448181f9f13bcf7e7ba143b8d4453090cffe7f4fa8f5d8e62a2ccf50517c2c91139b439a7cdb5a0fb5467ad64da01233a1d0ecfbfc49eb93df30fb799fdb256f5ce4df6a1cdef020340902da3315113f90c25c41d26eb68fb0fb2a332193d5b395681c3de7c186ba902f73887e671ee6f3fd9c7d888ebe5ad79e9e6ef3b4048d7d409cc2aa886a1c7b9f687296b5c591391afa81db01c61))
(br 180
(pk 7 23 0x86531f60c483b78afcda21dde9f4872d9570200bcd76813ece48394c3f6dac577a8f399022f1bef91022730107dff8bf6dad7151721044e64e27d7e3337b2ce6272f87db5ae32191f66e81672ac6e07ed71b4e71c1a3ab5)
(br 214
(pk 8 26 0x659c44b78bc6eb5067b1c8832ff6fad09eef3ffae9f5eaa234f5abd07935b622ab7f83bcfad577b641a08cff5c127164ad5d2f3c03939b8df0e6d9c5d75de3080736cb3316b5c1e1779ed64c96431c03754faa77d3e7f2b40e2f15626c4b71bd0de7b669d9629a0f5e9ffe2c9150b9f6091b9966f5d714ed7b7e174596f27268fe7dbc5feeb80f3899f9645fe99f0b23e3757de789a122ed6b835b4276b5c24b29dce49fab01c31676f866c41eebd6b2c9abd27d7a7d89f06da3795aab2cbc4b66d3716efc1ccdfc996661e5d576de6dab55f7bc549ee913ac5e24f45d778dc44b655d44e65885c5921ecae93d091f8736d2efebff819f8f07ab46e069db7896ff559bc07339d212595d8dc13624f99a7655915de732ffaee205f8f65b8a7dd71987ed)
(pk 8 27 0x24ad21b7bc47d9fe9a98c3eeef0fc16d388bcca4f3c9544752c9ad7171d6fc9df7a7bced3e81fad2a75cf367e311da1dc4be82ce6ad3abe11d5c54d87322eb9d733df93ccb5685c51115fefb5ae7557a7628bdc626725ae87ebf829970e3a998135af9058d1c40e00f4dcf4e102dad71764d18afc645181638b2f74eeef2b4a4457a7d8c3d6b8b238986bdc9588bc07193ab9677511367d35ae18e2ef3cea4d385bc45ca030b1f63257b415e95f4af79e1f68abe38ba9ad73730c4b4ee34fa4d6d)))))))
(br 161
(br 120
(br 117
(pk 5 21 0x5506b0c66b50f04d62e5368a833cff029d63deecd1b5e7cf8f50ebaaac2432860971)
(br 159
(pk 8 21 0x3446333adb9fd6a0eada7cfe54cb3d5b33840344674a7769f6542ff3d9a1881c3f6dd6266a7fcf5132c33233a4f768cf1cad875fd9a9f3269996ce1367c4da8bcf136ab967d233ce16750fbd98f817f343ed161e496d3e4d098759619e48667e0a1524e2c3ec5927ae1e8773464323f27d2db72a869ad73d43d72dbe7195c31cd4629d4dda32ed45ec34fbb4b64b0b84c059c8f5dd965bf3c46b381074aa7ddadf63596db80e2f71)
(pk 9 27 0x345563ad41e060d2bc08262b85d54c8b60c67172978960963d88b6bbd98e2b30ccecdf035be333f8c83c6b33cab2f588275440837cd769db6f5ae2bbcce47c81f3c73ee0f8c72b7a36eaa05e4cde9205ad6abb5e849fc7e3a58ec3096895e1daa408fa685ef3d3d5dbddb30904c653be51c9fc44ca8245de576b119b885a7cf3b92acd1967edb80edf19949ad6a157f63c5b122db4eec06dfe5204bc5a8cddb1b3e408687d80736cfbcd0562d7196dd8d188343f20ecd3cf9bdd9ccde533463becb3a09302bb17b6ed6ba769f5b5dbe337909559fd9a960d4bf02e4738d07bc704832b98fed05aec9a2f1f6326733f0a95e7d6c814b2a2edcd2ace71cefb94260e84c9a437bb6d760d03e7c62659f6c7bcc5e1d6b173cc645f63596cfcaef70936eec1b628c40cf8cb1aed01c1a3fbf4a703c7e12c7f9a123de7c2609f21555826e2796698824b63ef2c2d87998fe336b15cb625cf9359a672f05f940f23b516a1319093fd8a1)))
(br 105
(pk 8 27 0x4b0b98e7f29d4d831935566b5ab0c3d093ce39c0b2de38182615320fb33621557423a09408f9c8730239826aa151f5d9adca4d0cbccfb2050cf34ef6c15814219e0c19aba70fb1c55cdc2c219f0fb3cd5c5f7bc4d9f37030c2191f696f380e2ecdf2cab66ac4ae06dbd52c5ee4b5deaaab65e2c1f762cd0fc075dc86575db2d9c25d5b2c841cd9643198187ed3b6c4957ef0f47aad4afe6f38cb1702669d00eac7502ad5963ec26298742632db8613380e0b0fd9618bcb320163deeff17de6863ec5cb512def05b943d17c75e61f9bbf809953cfde9f1d2507ed5deab7299d774f03058e707a0ffdf963b0265c14c7e34098ab523a2ae969f2cc83f399960707e336a1d1cffd9ae4ed3fd8ca33c18c649702395d84da767e42cd7befa3)
(br 94
(pk 6 23 0x6fbf8e6c69087ef7af521b6c3a5905c3cdbcd7681f3e4faadcacd1d58bde7f1f603d44d66b4c9b78f08c59397ff7359c59681)
(br 78
(pk 5 22 0x37ffc1e5b0fb5aebd550356bce72b11b858b2420d0bdfcc74fb1a6d)
(br 86
(pk 6 18 0x1a55c83d7612ab0543f335ac1c6d07d685c741f8fbb10f7bb4cdb5fa032194e6d4212e04dc1f19cf4db069c91b0cfd21ab40d6a43be65e6ff)
(pk 9 23 0x17646cd259b7fef1336c4e676c69fc670d3f4b54240902ae6e1188dfde6175683c740eb17f89d027d867ff0fb8166ef9519f0b7bf02b6f301cdc2bc0fbd542f1707b1a66d888ccc86077f36dd9b3ef1393deff3b21ed31c375da7dfeb5569641f8a7b69db7dda271843fadb689dad84faa21e03835bedae496cd206acdf3ec4ec67b6e064f6707e1e9f13bfac47536aa2568fcaa1a57034f9b93b5531c2e4ed543cdae3589643ecfe64ced761f83163998cf9a6b2596d9d395ef76a112c9e3a0d1fc3ecfe6e72331ddf16b82b14f513b58d0b0ebb4b232416a79d9b6868f205763314e3ce74eaab4080e398057763b3403f6d44ab420d3f41d3112d4d62ab01cfebb6358b3f5b67d85e58d68594f0ecca1d06bd4860d1fdc903e7210e63a66ce546b2b15b386fda5d99f34669f05737ed53036ef27d3d40b078ee4fa679de1247fed4d0a79ba73b47db3448aecd2a37d9c3939f68a79a399f21862dfc66f394d9d9a3d576aedb9510d55c08edcd18f02bb89ac583455ef22f1bb62eea6828c4ce4e8c63ab43a734fb36bbd9a9e8b201dfc31b12b5b71cfde29ddd762786da99))))))
(br 159
(br 145
(br 143
(pk 8 23 0x239f4d17b3f4c248faa4fc0ae50305abe55c33249f2757c0d87a63f9c8f0f43f93ab87e7520a03f0c9b17b7c26fce76e329070dcda21f8a64e378309b2dc9b3e29a2c9f0d49c7c41535d40793d3f8b3afb71cc670987f5604532b82d5f2dd7a81bce17e1dd16404d7743ab8cf8d1e703ef17da240ae85816732ee67d993e572c9027a85938f049caa9f0607a1da768b66f157c73531be7a4fbf4873f8df543ed105abe072abab883a17e05567c591279c9e2fcb)
(pk 9 26 0x2b8767c9f6f27d2cb51d9dc3ab52c93e6782f4f8ab0e057a8194f7a07a42aae04ed4070ea7cdc03b796337d5e19ce82fe99e966e8becf87cba6554ba5926996cebd4df33c07b29029f63da627ecd9fa4aeeaee9dc64073ec817202efa81298df7751e8297d29f5c53039755e66dde01c4ca07539e853eb94ef859a099fad64d67374d8385fb7d4d03c039c6c3e934fb3887dd364ca8293d6b3f54c24c0aeece20476e934165443d77334fb463389e7d87eb50e84d55b74157780ebb8fd9f409909ed730b0979ec35569c6a4af66c166a04f7a6902337d0cb06ee60e9ab8bb023edcbf96a4c355d21d2f618d35761ad2d9b0fa38b78ae6741c160d17ad401c33f5b30ccf6ee2dc0707d8d547adc0717af54f70cde3d0c37f7101c723dd240da9b31fa56462f2a2a3b74f4cef85020387e7ebce2bb89b88c7a7158bda757fa4679cf728d40729ee9fc2a7fc3119b8576674cac09cee1af8977984986ab58e2aad369d3d3f4a74ee3739cb17afe3fb5a616f893a83))
(br 156
(pk 7 22 0x1e7908df692c367ef396e9dc192c3fc09023a0d62dfeb8ab3e3e5df6ecb067026767ee99f1cc81c33383b57cea0c3e408b8ce4e618590240d51cccecb67ef3b78df5b74330bf026a2ea7def87c698d43b7de73495575d620b4ee3a2b8bab4bcbe8e8181654244e17fbd5f0fab40e1d210f9faafb1a177f9641e37)
(br 120
(pk 8 28 0x30cf366826dbb3f07e423eee92de71095f7c5f4beaa0c9ffe801abad72edec09a2428c3221810bec48c3e0b2687d8ba31e597a1fe043a09cfd579c67ac4ae2c9c8ce0e27d7604e55f2995c428e0a29b2577d74d56cd5f2b91b04a62ccfa0fc55810627f9e618968e3cc31bd2b1d10863204bca648fbeb5ae82b2c8d5f059353eda89f8179d9fba4ae2f618b2462055dad7096cd860f4c810b84f180cc58060582c7b8c74164d237c245b66534fa54bbb3f8175e7c1a0eea0ec7a7a3b6e93c749a1333bcd8d2067d207ce7ea77018bf35be40a7d2c4246f782cd249eaa7eb6e4d0fda8ab3e7d83ec199809831521b10bb3e1fbceb5ebb1ef319a771d4f4cec69fb050923d59aed1f6dbb1a7e9021afe03108bda61f0593c9b021709cb335556c076b)
(br 175
(pk 8 29 0xdf6a2a2c3b51f6645eaf80e045703db82f33960d09e7cb11659633033aa7c31a14748b2f7992d47e2f4fd680d029f06a17f82f2705834321ce7eb4b1bb505658adb16f118fb4212433969587e4f01eddf0923cc3af8fb18edb8f9d4d6b8be84077a46ab022d47e43fe0af321f212719ef8ac1aaf8bd3ec300bfcb265af51d01bdf6a662b435b48357c593aba48d3ec280c8127235ea1f9bc1a0b7fbfdd1d2f3b0c845e4e810649ed41a3f67d5f0c8356bf6fff115a0c5b3a33658341fc084ffeb1c7831baff554fb8d07f3e96eb8f46670881eb978fb4f4fd27c35b301ee93e13094082600af3cfd01def1f6ffbabd50779c81b50942649ce17e3c09aee3ec1aa084b1f96aaf10be7d2053c815b27dfe743e0cee87edbb35e24d2799c85fe4e27c5f771ab16b)
(pk 9 25 0x2d991e35978845eaed36586bd1138847ce474b7020cdac2e3ac79cb4ca618c298bc9d6aff4ef0b9c835d417b5eb5c16f028474e402d642f5404cb28106b2de740abd63466d6b95c2c2f156f4dcd675062050b5aed150402408f5ef6594c16754f8ea742f5f0bc0f1d5aac576a8c5df4023ed5cc754169de3b04eb0268de9c982a660e987d9c8cc2c534d27d96ba1272bb8fb4094da60d6921b833a5a642ae027545c60ba46a0ebe3194dd3e97d0deab0c0153ef384c08c7b520bb3205341339f7d336b53e7219e5ad40f8114e249f633e9c0b5d5f55a3ed02c7134d473f941dbeab53e5f4dd6a811f63569d920fc21fd9dcad398ed129d7a8c73740ad59bc619c7db1ca609b2c45e499b0237e05626f1b87e9dd97da733353d207b68f01662ed198b9a31aeecb1f6670c54d18e3675447d94c7fedd99398ec49070f044dc680f37ce69f4149f4b27b05b306c087dd8a0ecb0eb780e2c8b8f99)))))
(br 163
(br 117
(pk 6 22 0x6725f68de0704ccefef783f562ba15d8a6e24f95277d3276623358bfd773fc342e37a18870ead)
(br 145
(pk 9 25 0x378d313909f6af8b6420c060240b88353d1d3594e06e69fa409bef9a69e2133c1192d6c18be38ac33ef53e9a49c44e5ba0554867c1f66aca2f87eeb9faf7a1d3e4f63b152dce727c87c9c80980cdc4b812478779f06eb704db2f7a10dd02de4ef3792ca606016d94ed24429a1e61366c09c8960287794610a336f3e7e93bd59d83e710268cdb1ba1269d4a7ae62137804a60b268ab4def6c8c8261dc0e68807b698473a7d14dc56eae6e301b9ef3c7527136a809a1f79ee65bad8134b1b75b826d17bc3f1cf3e34f6dc66764cec424b8117706d34f8349ef7867a7e76428c7e834670984e67ab993fe79c4bed631e4fc1c80ab705abef3c73bde4b37aab4c3d6f87c91e4f2aced5ccebf93e4fbaf0255398ce8179058307f5f207dc4084f6cbd40ecb27ccf190693e7d8c7cf95ae06535d96fb236dbdd425cfbf89c794f9fd072684d085296cb0fdbe0d439fdfa539f6eb99d96099cf058c94c09c0b8c53db37b3f206ed5f03138cf6c80e753a207b42de7ffaaf8b1f9349193f80e2fb2c7d94e0dae629804ae060d18a317)
(br 120
(pk 8 21 0x21d92aca485d7189fc0771198359a323afbedb0fbaa7929c3e850be1b3f1bd9fe3cc314e85fc421a026c343e79beab01dea55a18dfb27fdb99a42544305811c67c0bc1eab6ce38655f1cc3e3698e4a9b67578e3e41eb9966388c67dcaf3c3f3a5537c26ed4ee33589485d18ea76a3618e2de9f4eeb119dd99a0d0ff77d9155d8fe7d8139f2ee33d3fe442463ed0c7f336b1182c2f8fb7be043598a774fa9b64024b14f1a1d038173d3f4d9eb8c9550902abb73b)
(br 105
(pk 9 24 0xc321b2ea89c3e03bd540bdf7cae4d63c0dfec730f64c3f3c5421bfc7736f0cc367ef3c4eea0f9cb0d4954724e4371dbc36e043f19e579d90d5627544fecb04c55ac43137fe7c294f8fb886f9d9c75731cec7b2d863ed76b127a0e6e7fab98a87db387d960fb8b7d024fba87eb9ef72b82db6aacd3fb8da77bd30bcf2054b446ed61f66595098d655291917d56a887b7d2efad77bc1357c861dc431f83bcf95dc716ed6b9d43ebe95d3e4314c093b1ba9dbc3f9b7ad740ced35093ecd05dad02b11999a817b99a81a88c830cf184ff3ecb127335c8d67a881ed37a181cc9d9bfe6b17c3e7ba059f8fb06038c87d89f9a7567e52bb4ee6e3a13b91ad3b9d464744e1f40cf9da814314ac7cd4c838dd09b7ed51e9dc96df7bcd6bb8611cce4754d0501ccdf327c11d8baece557daf79ac3f01c3e7f218ca98ed448293aa95647682c0ed87496ab2c6811f640a119e1f668cb7cfeb1390982927f687e05764335902023a35d51b90e5a3)
(pk 8 26 0x33b0c3d7bdca335ecec43b2cfc9e63885187706826cb29138538a7b604273737ea9542c9de1896b12304cea8437239de279082c29534609ed885be661fb558653a140d7a31c8e04131099e5881463a542705d6884211faa432683dc33a9194def67e29ad156f3221711b7b24331c6609835adfe1ccfe4f4143f6ca7704cfd6de7c2e7e8e6f70fb40edb6e32cd61a7707cb337399d98e20519386b468623cb3fdc710ca8ce0704c66ceec4377fa04139f07db7c46ce63b0c74ea4337c0999c6ec6ddf4072baa9ac0d5a578dcc72165a7ce790267545b64321030c20c6aac68fb06b2d182671f3)))))
(br 156
(br 151
(pk 5 15 0x6f815058d41dfe9f789411381d861e8eaedbdfe9f6dd9a39807984b2f3)
(br 145
(br 143
(pk 8 26 0x812e878594a76f7363da69f4ee79ddd09b75727e9dc5bedcdf3e9ebc8d440df58d0993b7ea5640e5813038843d5dd9637deb0e4f9506290f8103e7c7301d967ebcb1e9dc6a0d41fb9b4cc79578f9e2105938540c73e7462e763d4a5b6035710c382639b2c4e2a3501cfdc3077439099e4ec3b8262af23c2032f9fa2765b909684c687a7a7ebc5a60781c7e9a8044ed129bf83fe1831bdcd30a11fc0e523d4e52b1ab2c7c1cc08e652b737a7ac1139fa2a0980e3a8714f9750a964378329504757d059d49e5dde4177481d93de67bae03d777943a4781a7a09cf951294f8de136c96409804e67b81bf463732cc13789fa61c0abe8f53abf87fc35d0ee39b965f5d02874eef7b7cae289cf41c3b81afa36e39f5eee2dcbef21f80e5dd08c52b0ee7e5240e58b330d5)
(br 194
(pk 2 2 0x75024f)
(br 222
(pk 7 29 0x3aef79c87abb17a7d4f94cba5eaab350e0d2b4c2f7b1e39a23def86bb7217edc9edf813ae85779fa9e8ebbfaf7bdd8d27b901edc853d17aeea2390980c078675962058603422f1ce9f4f469ced7d21c5887c8b355d2536f0e7b65ed7c4eb5)
(pk 9 35 0xa4d130c9f6f7b8305bde63c0e610fbc807409b8e60240f99086ddbd0e39a77290763d50703f64193d7d794fa2f69d7780f1a835f49e83ea611ce04ed9f3b53ef5c30fb02a7f59cd0670698491ecfc9e1dc5917a770feb22e6f7a7cbb02476a8afb8b1c2fd2ee6fc0a7f57206d596034f83b7135043ba775447f0768b4faf36ccae0b09986dba1ce84f80fcf9af78bd069666aa2070076f6ca7dc6975c201e7a4ca8442133f46d84ed4c687da7544ed51f33afecb2a0181c4b811d17d32b1a66964fd5a826a65561bfa1f4c2f78e6ae6e36db165322c173b386ea776f9bf0ec697a13277070cde9635867684c1ab9fa4ee7ff2f3aecaa745de779f01b1abb3f4073e09ba99aed4150718bc9bd0e39aed8d04cfd4faa9530f2dc803f695c3fab9500ea64e0d53b557f5d908dd7d0216faa52ce1e93c96bb5df9a0abfddd5f31fb6b54f87557ae19b3b215a8195290763d5b6bbc08bd7f5775dbce45c0a1de4ab3e272b8ae6a2fb1ae68f))))
(pk 9 29 0x87bd2f40fffd0ec5aad771cc1f020e7fe66d8ec87cb10b425a81cea58d502157bd7f4fad104c66fff7aec61d504d5f3aef8e8750c069d81f4ed0c4e062b55c8bb7b3e03c1109785e372c9bcd13cabbde33dda0f3f42b88677cbb5a216157f58a7dbeff0579f2910c2c0c87cbb5bc6f41de6aaf1c30a90dd4aa5931e7f10878ea8f3857798b8158873ff14dfe7f62cb276cf8ba0f1d408bef23d403cf5bc39a131b8b79d449f7e8de6c9bdbecfd020774ae3a3d41dbcb1643b79d82f9fa3994ee887b56635e086fa110bcfdb8bdef0f75cfe1dde4540b1f5730369c3f226d8c5d2fb799d0b7ca8f98e1010beaa55a65727c545fbbc09e29f67e4b79d75055dc3d0fda231798b2dbbaec1c79d41f3a1db51dbbae17c933b10884bf2c2ac1551ead9a7d1d65eb5ccb5312b6f5587a33cae9f1647462d6ba76f7a8f79bae7f9e8591be7aab76b6e010f5a29849eb66dbcecabad73c418134204d4c6f7560b2c0f0e79e2c90f82ff04c4e9f0595cb3bb17)))
(br 162
(br 78
(pk 5 16 0x2f358550b7c37be82b92e38163e7093e86af4420fcac0859adbaf101cbb96c1)
(br 54
(pk 8 28 0x37eb604d6a0d4605ad3e33589fce442866f1bd035a4faa715fad2cb3443bb0865940aade46672b13fab9909936c17a654ad21a773935bfc0dd4d94f85c17671afde6de346bbb698c9bd18d61776b17066f391641e4369ab5342a19dbec6bde9f51a7ad6d329d761727d564f41eb4ded99356c10dd6fc087cfebb3f57d58b1a2cde8ba859a538b219436f82d0b86219ac0e0c94ebe8cde4a89f83c53e5bfd0205ef85921cfb3586d1428190d53c98ec0d7a85a6e501db32bca761aed5aaa6e27c6ec6bc77fb94168c6b4d2fa85422a37a9cbbf11bcb754859e8553f56efa5390cb1530ba1569322f54d93050de6b57c3edf165ca42bd155053eda54da145bcd4f531ed8a7c313d379b90ce40f3b007540f03175e8542e8637b05087b029f87)
(pk 9 33 0x1ac3f8247659c0bcc5966c491038b789347379aef5d90cc132174609e4d156190c0b6e3ce047ebbc59c5805771ce7629e34539e9928dac7ab1058bdcad35041a3a4095619fa2cdd0a8f9bce46f06a7a7eb4c5d8d0b2467e9bd0c9a07a3f1643e2b7a0bd5994e58d777921ad273024d164df3b204a97a4d1d0ba3321c9367617bb672d206523b7ecb49cd9b22d3b798350a0cc0b365b95931c4914f051a9b2d37d0367a1fdb16a55fb2cc59536855f5546e9d9181c27acd6b551baf59d3b3f5c719c320d12443cd815a82b5eb04fd6d80f0e21efa639c716d62721f3aabe4d4666924542e5f4c72cd4db0d31e0b6cfd01e77881219ea7e82e4d05f6fc902ff5ab580706ad67a4097974dcffb110998e3b25e2bb29b4d824d1783c1abe9c8cc6ec3197fb78c969b6eeaec2e4d37a041ba1269c7379961bcc1fa9d553d5b102b49168c6d64f561aa26738e3a01588cd545b7e94f0e01dc08301c9a1dc85acbcd0ec35f43eb138e9edee5881190b28614d8f927e8de558be5b34c103ff0c81cab7de75a4295a2cbfc5c791705cce589e81e76bd18e39b1bb5db318f7783e841f7e8a705f2d779096b85999df32e1c2c9249dc091b367d)))
(pk 9 36 0xf7ddd0282bdc73dfbb5cafe723334d561cd3672acee21ab634f7ad4c80d030730c775d8333e875d55aece40f3dc5f192fcb75ab653e8398fc35dc3de633c5d1eb7e32bb8fc0139ad98bf38b6d9872edd957de7ba595c62cd9550f511f9f9d39a839497add8cebbc7a7c73df8babb469ef32a36a337229d598601ade6a12af2c0847775e70fd8d6dc733f53e80ee579eaa8713dc363407553f5fc81ab1934fb46654335fefd541e03ed4ee83aac0f1568aacfd1cd8d01d778f728ffbe154231f11773d7bb35be39b64c595d0a476dbbdd77559fc73815f4fddb9d9b75d80ebadf4f4fd0fde22a40eca188403a05b65b66887d0795dee6e939bf270cce50eabcb0265927633f3132cb0f58db12a82fd512f57f675b17987b375ef07f8d1ccb3345ee8cf7da92c6defd6a39d6c67bfa39aefcd0f5ef25aacae3ee0430f3433e6830089f8bd6a573f58d7bee98954ae01236894e7d30d6af392db2abd32ff94aa70a05564d9f1547ebf32325eee52694b16856a7fb13243baa9a493502d383963e20c7b4fd63457a8935a6e541d8b2c5cabed56f3d3d5378ed8cec6a05b2f155b6fcc672c976ee76cb6082c4e6ead)))))))
(br 162
(br 86
(br 106
(br 173
(pk 7 26 0x2336ccda48c162f949bcb37f85c3b8dce652993e704db2eff8f4d18c63dcfa064b654690ac3ae8be6f36bfd57258ed643d91e4ad33bcc10ecc11f339be95919c51c326d2cefa2a4e489b439bcc9f2ff5d6de14b4b739663723b23a1d0a564e26711076aadb4fac5fecab4289)
(pk 9 33 0x31d4e05afa8537ad2bb80f27b4ed128dd8624648a8b1f92cde6457a114aff37b908dd8456ced07b6a337384443b080d8e6dd5ea67ed1d959379661a54e0ad8b1361046ba157ddb00e4ab0cc746ed4cae5559936bfde64462dc8cf0fbc556e563d5abe8d2ff17c73799bcda0da63c91bb02b85c93d41525bc992b2b499db6598d714ec72194c02f337aecd4ab63dbe6d17deca768bc518d77ec955f090070d5a71584af14f0abeb640634dc9138ab50d54c9db20a6a00da8f58736e21ca9b74b2d92bfcdec795a36c3ef83f333b40421b9f23a00bd835d93f0476bfa32671d19d0ef66197c5e527ff90bf0aaa609825f291d33aa83ff2c5acc5dc8fb5bc1fbb42099ca7195eaaa6f8290555db17ac14d4c92bc6a15327a83ba1c41f88382aa4d091a3837736d4e59b16769a8af3d47b60aef741f852ab785a50f82714294b1653e887a94688b31f835ca75268411dc162cf6538d42b03e4b6fa147e8729307c976e4b307e94c90eda671703f37a77ac2bd559496edf2378e08dcb660ff85c374a599c554d12f42e0c74ba8646aa120359b7c8ed525fbdb2799cdbbe80cf24ded75cda46a747))
(br 113
(pk 8 27 0x193a33c2455fed787a2515754daff3d41ede55f796b762d8a868ab32d671034b121441155383c943ebb7fbf659911a6de0214cdac346fdb5e9f49a5b552522a8a0fa57afabbd0a646a35d82f37b3fc11d7bde29a6a7709216aae9bcc9512e708c8ad846ec4d9c201ed0f3fe6735a0e0ce4f6d32daaa183d5bc71ccaa87af9388884bf6598328c8e0b1a4e206db60bda102ad6aaab0ee33ad87def2691a03122d87962948664737f9c2fd096c41eba5d6b3d8cf1efde1e956746b1d558f9c429990792ad489827b0d02eede48d2f)
(br 161
(pk 6 29 0x1130b94a14e17bd8f55b0dca4d79bc48d21036892d7614c551b450a421f5d90a96c45392d512acc86fff26d5696c1a2f)
(pk 9 35 0x128e3a38c86caacc8d5e60d6238e364c5af5196f71c5e0cd7836f4294eaf9fa1bdc7174a4d35e1607e8448a81638eb105b6e1dd5685daf3268f8de6b54df21c11afc4b1460ce49b2a6c78659c6925aebd8e385dc81284a5d21f10d5430c8f4428517b1e477990ade73ef03f46d7b1abe91ce394e9eb7cde7235a19d04adec91a8e87de2c10592d562a120c87860583e8eec23ed80cdec5bf6c955210f8d5ac99c5d0ae3e417d307e20f560eb4256dc0f5ad56193d99c48bc18d4f29afaaf6c41a0380e246acfde762db729c9ac178aacd6815073f4f6559bc7eba2f5ecee36f6213d0780e527eebdc75de1f35bc5560c6b5447ad6996cdabb1ce4f6f9b8379d24e6fab6ebbdb362bb01cfd21da833ec94fcaef06ab46789fb4c3d1b60f6fad50513f1ce53b7cf4edb17bd741f93bae93403e4739b873850a87efd966105da35429c77bc6e6f5b31bb719dfa14e67f75779cdb2f32efc1698a93dbec6834e8a439b7ddff84fa47e4e38b8e82f194a63a8252f7833e508cf1d12d53ab5b457a5512d3619b4b66dcdd5a37cc8bdbc1799475a8743577a34030fddad129d76a92bc586535dab98049a4360955c5e66090f648d2387))))
(br 78
(br 165
(pk 8 28 0x1b713d2e80e5bb0c15be9f1a4b0edd478075383724e086be4b8e01f1a60bd98ded2fad60b0bac4b6ae600a33d3d1785937baad1899d3e9c56afd1ecdbe080ebbc1a730421b8fc3d5dea3dc7828c4e29fcd02e38dc74257bb53d66a14d70e39789f56b8fb776b35071081dbe95d8462714fabbd8d598b6030baa8347e42a11780cbe83c0bcc66ff86e59150b33e2f2fb03764faed9a446fc081a7a71cfd14ab4dc2fb11be0c341506fe0bf99a6372c859430178b220f4e63f8b645822f3881c166ecf8e28e4fadbaed3e225b56bcf1aa6316c33a818ad7e94819a46bb8e850d2aa679d8c56a225380e8d)
(pk 9 35 0x1a59d7b826fe3b23b5e4245b3f2bcc595c925383f56a798e60909a6a738b0d558b2a2f88e575567ed30bb68ec08492c8ce53c691b74436218627e694f8c564f67f3b1d3505e0c868387af7b1a3ad95888853a7eecec85b72ed5aef3999236ebb3b1d5afdf788891cc717e06ec5d810e622468c56f35454f6a0bc369da8604592a371d62c2aa71b78c8f75e6c6ac44577bf835b0de6838bd47e4bc46dad1d2b9c53eb1a352a4688ac4595def614d028e1a1ab267a850a86fac96606a3cc705aed8d5f5be34a153b6dd8246b246b84f9c802b632791a1f63d562f35aee3f40abb17dbe37589c29ea0ac6a7d5a9fee91c92e384f4549da9ec8342faa5547109b82a6a639c9668522fe0700e7cdff91a5329c756a6933dd58aac2afe851aa7a2ecee0a9f4e2c68e6bbdfa058d6542a2e5b4290c528142159f4b51b8fab48281cd971d0731de27fa0435e65a8dcb207e22c30917d479ee04591b96d5a0d21dd90377902da0a775b25491e714fa5998e520fd0bc49af341c590c43577b3671cfd119fcd))
(br 194
(pk 0 0 0x0)
(br 70
(br 206
(br 152
(pk 6 18 0x25b1358686e595dbc9c96d8d4383e235a069988c4b9447aa23011a88e7603b9d9c756a1c454d8d4c700b16fd)
(br 170
(pk 9 40 0x346fa166576c796ce575e7079da6e332567386ede7691557f9025f02fc71be0a711d08132a69ddfebb79c76650afda22aa711d6dcd278e342f39b0c6a1dcec4b639de385de739079fc532f977fe37e35691109437126b535f6d799618e98b574678acc41c58c09376c9cc44beb5eb09669591b0e07c83ce4584e7fe3fce3b71117e3439aed51bd1ca6cd7b404472bd1e07ca5d2af829178773fa36f91d5f53189b8bebd1563469112daa8d66672ff1ccc66ddc7b4b362d163fc276e370fb0c6a34889fc8c758b192c9c70122af3aeaefcb59772d9b8923351e717f9ea04335ce94cc9adb2ed16cddfe71ce2fd00fcfd06d3be96c045f4dc2e7111533f92c3d3961bce351d2b892c5b1a0ff32045237588cf79153f42afe2c8899090caba8f798e6ed37a10f264d73963c37359fd8f53008be0f7f86566a3cfd38bce7a2b9db75f0a3194857bb7d2fb610750377162ba3363363462f923de2a62eadac7ce2bf99fa1c7cdbe46edf262c5379462a6be0467974ea6e69e84a8f0b2ae98cc40b35edee4076b314d19db61205c8b22298c8135ab89b3f4c9c7cd)
(br 172
(pk 8 22 0x1747f34a6f131ccd588a8d295ad22f365ed3d06c68cd811ad4ced06d78775736c8b35b0e3572b8d866402f30a665fe8c6b1acce2c07dade272d15d6f9bd0e817285bfc1355af61f90179aff78afae38ff1705d1a507e98cd2555bed367e350fb44c38734f5eff20f5a0feec2a9446b63fa04bc172512d68d2d119b7d9ae97bd7635550fbfcb244db86fbd87dad0717a1db7811a52b379c495bcb4cb79a40e1869ff21e7a34cc8776bdfe5b228456a51ffa671c1ef16187cde8c642f226be7a870d)
(br 198
(pk 5 14 0x3e769ec19937d5e69d3f62c3b7983487a3c863885dbc1711bb00caaaa1caf21afbe4b3)
(br 180
(pk 8 27 0xc9287ea67725877789092831dade2406fe2f0bef433020305b66d3e90cadaecdcd7849d4ac06125403ba66d8bc9fc6d05b5eae76cc3bb8cdc42a5b238ee90ee83a7769b356c520b12bb6b072ebfca562ad30690285b208f06c69e5bcbab6bb0351c768339484cf120fcb61e68b94d6da35f8ff8160583459718eaec4b4db317af47c81721c833fd0a18321d2f290635d8ae9c865fdef1650ebb128f8346b0f2d9bc5c5d66a1c300c2de59f87718b33af2185c6bf4d86e536bc82c592aff0197928b1f26e14cc9c805fec3c6aec40a566aed6c7981078a60e2fb1adb92aec5e1490d8702cd258e192dc94a5e5091)
(br 224
(pk 4 13 0x7906333fafad325438d2c5b6e7eb3459)
(br 104
(pk 6 19 0x4a66c2430be84445df871662c9b0bfc67e895c41fbb0a908cf90dee2b092b2be04f70e0fa1f0cc5ac25206e3834149c5d3634f66baf2edbe98e31)
(pk 9 28 0x6cc0f35f66f179da6c312efaf1cb768902b31ac7f0f2d92c2a73618b2d37b6341a2538fb73f47eb6e81ff31ce284c761158e642543b9c4c5b92bcadd306912c269996dc8e639037d7937816ab5ad938c3810c088bd87737816d3531c51ce3ecc42c58948ac240a3a1cd70d250acd866386938efd36f484253239c7d99bcb3536b0afa63a1847945686d532af1cad473883f9941ef995b86299b8b2f99d3c83f160d7daf6490ccf4b09c57d4a5f5a2b11edfd3d439c5fe84f30d096542e348346e71618ebfc8432976e3ca05691b91d4cad32aa6d1d2161835bc06a38be34a05b779599c7d985f4d3b343bf4aa9eb1c186390cbebeaee876dd05299fa58c5458dad5a0d458940b92e2dadda40adce2126cdc9035a3c716dbb4488330b065682c8b90b16f77d05d5ab08e3a10be81349c4af53639aeeb4afa073288b872b4409bc6eaded1ea7b1a56962db23a4738e76ab4de39c7565790b95e472c33d0b18be2c59325855a22b28be9e9bc8e578d22c9c71d39ecc254c205ef6687388889347b1a0d0b2b106a7ad9019d369778640c3f988b29a18e3ab5e6fd1f))))))))
(br 66
(pk 0 0 0x0)
(br 172
(pk 6 24 0x34c4604355322cf319c5b1a408077161f97190d7d9026fcd5a5f08c9a9cb3bd8b5d6353d23b22ca79d8a20133469889c7669aa990c514f5b33698e47645804d7069287db72321)
(pk 9 31 0xd782ca6bd359b4f6fd8a24682a199db59c9bc4ecc9fcde7354196d7891a2caecfd222778bc331cd2299fc6622b5058b5f4fd0f5a2cd010c9fb2aa7059b0d686ffe55c68f37eca804343fb4de4557d6690c8db0c38025387785ce607ade05b4d86f1cd27664beecced35cad43277be6f91337cc53c38a60cceefac5b66b33cd3b2480ed8b7985bd85575b42abeb1e0440cec3c6c21f9db797d872fa59110aa699da342cda4fdb695e63cef019e4ba0d79584bfa0e641ad637164e55a796f6ddfe3994e01866c4de72ba16fd8d66f371293bfa473b6ecd5dd6634b7bc757cd754ff1796c5b09ab8600e87432834c2e903294d771bcd2f1dfbd646f48f1661bbfde5b71cc6901d9bee698c0ca7eb8c550bc46f433fc6ee95e90d9a59167be5ddfeaf3590abf5bedbac45e6f21b6bb36fa067594f4afc5b6e53ac662c2a85ca1ba989448deb60f7fb6ecd2ab96f9ae58aece57a12d937954dc863e068f50e6a719618d7462c5516f3f5fb788b2ffad316c72b412b135b66337939237281af484af5f586651b6171c02d4cc3c583b0fcc5f48be76afbc4061e1dc9a0793bbba66b1347d7aad056761eb1a590b286873d856fa0bd047244c771))))
(pk 9 31 0xbcde66ab9d89e2c3ba9b367612cdacad26394db19133669a077fb0b2a701ab77c0b289bc1f6995e0394c5cc8defdb5931ca71450253433161953c6864a729ab9030a0110cfd1613b4d2a6643207359c693bbe15742806766d87e89b175887a3ad65c7b32ba145f7999b3b276861571009c2030d636fa3664ecb2ecd4c9aaa64de9f4a77fb1601468691fce6047fb55695afd0e606ed620b6690699332b67c8106b7b1a20434de0216aa7b6071ec5eb119b1ab571065bf026fcd0a6b5328d870190d560b230f91a42db5e9ef7f0a891fc5c6bea87a1c9421550094e8392b36d4deb62511d6c8c8d6bc242ec68b33e39bb1480d872f6dd9a2a4f1d0a78740a1f8eb6e327ed88ea2345d0a591622ccf4027e87f8d01e46b6ede2c8e81c862d5296d0a430f81b3557bf5a178164145efe9de22b1fa6641d9b02866c720ef4920b6a589d18d83a311cfa3fac662ea25396258def296dc67be256fe693258a34bb2ac8ccb5eaa1263b3454767dacd78a4485f255abce4b5dc73804c7079bec403ad91a348667c0fbb1fcb217ac496b4dccd37ffb8ff5)))))
(br 170
(br 102
(br 106
(br 78
(pk 4 9 0x14f6be6751523bdc6a1642bf)
(br 14
(pk 6 20 0x12d4e9de5319e22f2faaed8b278cd6aab79c7411673162ebd02e654ced7f0fe67eaab7fefa6551e13cc4aafe5b7faae0e6f)
(pk 9 36 0x59b3bc81e733919d565cf20233dd5d9e70e6fa99e6deab0b68c87e32d9c93586aa8c5e2adb728887cd6a70ef2b20ba13fce42fe496bb21dbcdf9de0ef6189f95c1e874a346539b7def2581aac73a1c49fb25d9c257792c3bf635d0945c2556d79c8e65cc924ba72195b5aaef7ec4fd8f7bc54743e4d009bedf7e438ce4970af4f323355dcbb89e4bdf9bca739802aa72bf29c0db20b077fbc3df27bee86b428087a352a358048eaa0f278bd2e27e1e89fe666cd77e9de17fed692ba56d98f361533aaf409cda30e6bd353cc732ace0cf76bddf4b9c91db6353faac88bfdf1cc4fceaab5d0efd8c12d9d8f279183ce6aa0119d11e7244278042f617c2a6c4e574ef4fa1de8524af4f3976dae96323a8f6c6621fc061c7980976a6e11ef079ac6239b6c6e9fbf79092191329c13be5b110e654ba66ab0a9be45fcc954b6e57f9bc55ef27b654d807e39cc9a70b6687b45ab1e4ff30f42474edbf188e725aec6faadda491c99990c98afea094eaf3cded161a7cbfaa539cd7a461dedb1abc484641670ac3ded0a76729bc4843d9946735cb18539cd7430b36bf7bc634781f0cffb0129c0100fade422f0787a736dd458bf7)))
(br 46
(br 104
(pk 8 28 0x12b949e12c7bc976ec7379dfd1772e0b3adb5589549bac455ee0edf9787317cf83dd988d34fe8aa7cab75eebb58ebc063fedd3e44de21233dfd268bd56b1bd3ded49dffc398167489fe2ec0df518bcde65d0e4a1d03ad487c90ecee58ebd1bae63efcbb63db758ad5b6312787a9ea1c0775ffa23bd1521d3bcfc1cba293fa5c67df93425074fa7d79cd6f3111517b6dee7b9f94380eab5aa1)
(br 101
(pk 5 20 0x1e62242464abd79db5db71257707aec7329aad3bae97b6272ff)
(br 161
(pk 6 19 0x6b6342e2f279c96d5627aed8389deeebbf9621e7bccc25fcd8b0f5b73755ff8e94e7f39097bdfefaaee4a39a323b6b87aeb8ca7b3ebb)
(br 176
(pk 6 14 0x1777eb1375e8ce7a58fbbae9f6dc2cdbd3e83af41ef739919747f9714ec45db1524f49bed04f9e9d2332096b)
(br 196
(pk 7 20 0xcff4ee7f558e956fc46dd877ae4f61e7c3a5d1cc95ad6caad784a65250f4ceed635ffee627ce934bbff6bd2fe2078598d420185dda36cce3a5789089f8aaac7511ea3c8dff01c250ede75dc2bd)
(br 184
(pk 7 22 0x2acf4bcbb624658f96dcb1398a9c96c661cf3e1bb79629f7937891ac1e07d893d3ba52edd88cde03aec861c41ce9bde71fe7776955ac1d1cce390d8962d66fd78b32351c31c35d8d61e58a532136be94c3bc9eb8fb6f36cda6532382ce3b0cd64a9f5b60f75ce69f2353bae9bd56bbff)
(pk 9 25 0x18d7c295624ee246fbb5591d2eba37ac5564d4fa475e84ba99bdaf7edb361f6a3728973fa9891b783ad9b8cec5b58f1370921a776cca4b62f1a629a5ed6f69ce38079e909ac9ee191c2cf7818fe24db1b90aedb34fbde6df93cd8aad77fc213fa52f1529bdefaa374bcf57ce3a562ad32972b16bb97116d6bd23e49ca747f728ebde9dc4979d760f0b9c96d862a9f37df85e3f9b93bf92137a1d8d79fcc1d324d27a4fad8494f5e60675975d8c9c6b0d3e06f3bebcedb849b93d390bf88629e9bde624ff8cfb30168d3bbce6f191363adce71d611246bc580ebeeda342c2635b69fc5afad9a90d6a7dadbb94074686e7f6d83c545e9fbf11bfeab316032d85c8457fd4dbc556123a7501db6de29deed718b63dfe9f9e89fbf795591a14047699ba19039ff8d4ee2c4ea7c164262d1a5b095efbcc5b79e6321774eb31cce3bae4f51ef32350ac689b4fb3d31afdedbb4dd7d02f43bc9d51e0ec3ba7d6ce7aed2db1adb9ac3985aac84ff6f03de6bf2790a7c71d8b7f6ccc597331b566e62c8d27a757ed3b66724f75d8f2dbfee93f3be4d5)))))))
(br 66
(br 214
(pk 8 30 0x1c20941daf2562c176bc9549fd1d72ff84f2e0383e7a192229f6cb10bae96c44b74fb586b9c2f778bcf35a1d773ab1a476db03acf3d7fb1a574fa1d775283ea651057a539ad293425ef5eb6ef3a77438eb6d761f0b9c96cde751993dff6c6bba34fff3233fc13fff2b83c659c9e2a09721bcb9fe8d5e8465e9d24460159c1e6dc9fb4c3e23e57bcdec41def7db0c84b586f7780697b137b44ae03aed3bbc8a85cbc0f2737cdf37227086e6b5b43bccf15df3e5d385e6726f13dff686f25cdc75ff3580e879e83cf1bd7991e9c9ea7ed40785df762efc450758b39ba7a5fcf93e5eb52ebfdacdb80e4edbcd)
(br 246
(pk 7 22 0x5de36e9ee2c2530929b7d66c26b27d850ef0bf8c85010c9a79eb6eb49ae69efabd2fc9db6359211bd2afc8c6e39248ae9e84917ef3347769d9db669c8dbd316d3a3bcf24c9074825b4f5ca1f371517b399244ae7513847921f3ab948e2b613853e856d9353ef6802beb73bdcb62f6d751e5648eb29c8acdf9091a23c5a7d6af32d7)
(pk 9 29 0x27acd5f9bc646e1ae6bc5f8baab480e5cd633a50923462eaa398b4f7592c49c4f67d458e5c599c0723090091c1718c9f6fa79afcd6462f0324e746e473599c44920a319ca479c68d30fa091e93e9ac6e6f4aa7e6df5900a9ccdbd08f69070b986eff69b16274ac336220e6eb1cd248748b3bde1ccbc8e19104df70a1d772eff32346b2a766aa88e438b4bb5e8391a874298b4b3d0a7113700b67374ee950bda66de977b173ed85b637daf2341e122a273227a26c1ffe876d91a32276f668c5cf41611f6b9555b75e96c042414ef84b3e6867324b6db95bcdcf264679755375d90c4e7922db251993dff0c878dfb11507bb576ff6b3b494dedb6dc548d115b1d24b79a55875386f195db7c32d69dcb72b11079a73341c37115e9addac6e64f47a0f7fc4f7171f50ebb8ef19c03371aeaf907b6cbb7a1927bf166552ae9d0e02f85c6c5b6c8b4713db13c4741e650ecd1519d6d76f26f8b895541ede1ba343b7e5e0dfda2fd4ec5b63637591d3b47303bec79a8cd66c632c6804b1b6ba7ba75dd9c4bbd2d7116c693dff6daf48db5c5aecd43aeebf19a3c1ba9b2d727b8b66cfa7b8059b3e69d7b6af3c9)))
(br 176
(pk 9 31 0x6bc24e91c0707ad5febb864dd76d95e8359e8f252dba562f588e6b3150b9d4ff9946acebbb78253e94d5975c2f0b9acc92219379c85c54aee552047bab6c6bcebbeaae39348e970b14e5ddfa26db783e872913a8492b6d7aa6dbb635ddd758c7e96b962ff1e453d991378ce2459a523af77c32b1a7c2ebf4a4e77db6a71fbf514ec83921049e5653bcfd66d9d18d7d89b01c6b97a6a857c2db7ba9b1ce7a9f7b43780e9ea9c6a33ac6d8d9b75d6abb8dfdb479af37aed3eb541d2e6ff97080b32d7bfc8edb85fe57a4b7781699464d633acd626eb80ef3db6752b29de351d4062cc4b78d444e52e2a358ea44242db6a61bc0f5e58cb329de790c55b697358492b8e552588f12daaf53ea2c03bce68258f5d0b9483c52ba4b6885dc6db6183c9ede9bdd28e4d2aaecbb372907af65c97d78473ae53ccb9fda2ea4f8bdc6d9156bca57a730701aea513f7b6a1fea8ab5ed77e09b3983e298180e0f3846aa4120eac841258bfdbddcb35512424e9cdcfa4b3765ef37b38ca3)
(br 101
(pk 5 10 0x3c9d558e61d76bad92ed77b73e223aba335b1773d6fffac5ef)
(br 111
(pk 8 28 0x41d77b6d65da729f45311befb22367cdb6f0b5fcd7d36c778d4b30867af37891b616cda7189a8f23602b24df27fb8abc895d2f23cea6e185b341f414a1674fbdb3d66db1bea3ccf7cdb70ef052c9076d3a140171b3d1aa776dde74788d04aa4e67beeb0afafab636dd3bbce5c36fb2d8cb653ac3da8c71f6b8f2867c172343bc54459b7d48eec37d9f6486ee05ae21236faeb39bee3e4802eca7c8d248d9df2d92d2e75d1afa918a8e74fb6e759ab1aef)
(br 58
(pk 5 12 0x1ad9cdc6bf2bb23769c9be46654391afd81f3d)
(br 178
(pk 4 12 0x1af3919874e4896d9d7766e49c2db8dc07)
(br 186
(pk 8 25 0xd72371abeb8c8c15a353e2f698ea3e8b993445c6104a78b0c2d8d9b14fcc038ef09bfa8e3b65c25fedc6356e6161bdfbf4de399182d7ed1cfdc5640ea60ad9b12586aa26c2357ef127ad6d8f163994d692cdc73b72085737a9edcf31de18d46cf4b33f5b7458c4c082e110702cdcc80f71ca68d5d8cd3ec7bf4de6f9d01de639cca0e171dfa9ebcd9222ed058ac9cbe606c91fbf52cce3a99bc6b469193d38e7314171de6c9aa1bedd4e37dc714e7b9a0bfdb97d91db7391d0b3e9bf1a1dee343aee3a038615322d80a24b35e63998d9968f)
(pk 9 30 0x787faaf2526b5da1ce9d79f19f1e4246db8ce5ff94faf48f649f2e98d7f558ce33b654bc4b705a7d29d7db10d5c29f372314a7c88370df1ae322d9ce1438ab6e0f29d92aa4622ebe3c33bb669e57f76f5da248e64d1c7b11c75238f8b37d747a2f5548d323dfa29355b13f3b57a24b153b399ba7559ba7d1fb3f3289e025d26e9f46a90c2755eb6e8701c448c73668cefd04b5887ace7e8cf5d80ecd11cfa6e9f1cd3ded532ec299ebb4ddb74f8880ecd1cd7d235f9fa5ef781fb56fde7b7c275923a1c6b8e61ae6cb346ece39a1fdcc3588f2e8dcebd57f5e47a23c0ce41586111a079e919be44e86b14e0d41e03aee65ed7bdb7259b86ab635a35c65337c891b3a1d3d1de074dd9d622f234669f08daa42bb112327a7f1176275551aedce9f5b5db7232c7b433e35c2636fa039bb3622d4eb1a1c3739d1fee64aee0ce6c8dd9b4688bf50e39b37dcf72f2fb3e3396b8cdc9a3da717a08f2c6c783cd6538e639c545e9f62c8df73f54cb33dec29f66579e02809671ab166ede11a52d60f391aefc0f4a46fa4b8994da73eb3e99))))))))))
(br 78
(br 214
(br 152
(pk 5 18 0x34aee699dd8b3b99db0729c5f559511e883d443c6b673ffc5ef1fef475bb188fdb51d)
(br 90
(pk 7 25 0x1fdb71d2181ae93dbf0f4b52aa88456c5b76fba7ace6b6bc245be541dfd0fce222f119f9a66e08b7ef0b9c99a9e91c860f6bd7a0652721738bdfbe19fb5514f42e3a2a6b6dc1ecd2f336ac2cc396aabbb)
(br 104
(pk 8 25 0x79db733888fe04db8bf745e4d096ed75af2d9c737cbc71e5c2f9dc4b5f0b0cf5a8a92e7a05b5e5b390794bdd626f9b9c75a81f0eb287a6bd93ccbd77c49562b9bd443faad7a87d6a527557c9dee9bb64b27f96c5e4d72bcde2bb110929389caa2179f1292e2054b7576c5edde23527ca89f33951bb89b74ff286ed8dfa940c55e27e8e6839ade75de4b3aa7adf269c548713592bfaeca4bc9eebc12d6efe240b72aecb20b7bd72ada5d3d4ee6b6bc2459d92f5a60f26da9e227ecb3f1392c811eaef4f46783f8389e4fc6739d2b1896c538f1023f9f4ee39b7cfd720d5c4ed1fa7719e529f206eb94245917bf)
(pk 8 42 0x7f0b8b2b140a1f907ffdb8bcce54406ce25812be974289f87daf0b8b2b10f027e3a92e993f17327a0abd4a4be138f60459636fcd66df5eb14eeffbabbc678675dc9703ef0bb777ba0e722c8bf7f762ea56bc242e97178d5ee2ca770d77e1eaf8df64bbab0945e6de56ab5de2af3d8d09fc6ee256b1ae7758bdce11646e351f974d236e1f33a517aad2e7306e4efded27d1cbb4f910be9f3f4ce2f21888dd2e7f082ab7f80d30377b556475dbfdaf6342081e0bceb17102f39f6f98297faacea7edddafed5e9c445ee0b97b633b4d23b9f99e6fe7240f88fd105629dd8d1647317c8fbe7f9d3ff161ffb71d091141c3a810b788b7ed27dfa0f3489574e65d6b13e94d77e4baefcc8ea70df03fd3bbda3a0ba9079b3e62f88c0aef62d8d3f61cbf5da06d53d))))
(br 206
(br 106
(pk 9 32 0xaf7e0197cbd348a50e43b5e9741c96df55807b46a1fb1dbc69b13ea38212154737d76a888e85361414aee5247b38672c3da0f4b99a43f18ad512b869c10d3b1aad4e35e5f6b3b50edf7f8496fdd9fc87b525eac2a3ff317eaae52517b6e2392ad90cbf424f2b8b7beab0694a432bbc8f1705ce7ccbb0bf8924445b870ff16584afa923a9b4ad7a17c2512e18076fda2a6b6bd5f2395f0457a9204d55e92cc617d5f12e2aafe096341d5253bdaf53644cae694d7da1227a3aac149dfc612f54248ebb25df4d6a6d2b5eb388ddc5b0fd6c1f2a42fe8dbddaa0cb19132b5c67bcd07154d3addd798be839ce3cbbbe3f93f16ed4ba5e39ab17418b8b7fe3047d3cbd5ff28bed85acaa4a7397f9f80b5b1527a05870b696ec037287358cf79c857baf0d3bd2be23f85c7fdf1243a7d9f91cd)
(br 120
(pk 5 18 0x1b24a84a5e2c16b1527c88b77a725debcbbb5cd1d63425e6ad5fa477bc69)
(br 84
(pk 6 24 0xdf3482b65b7d91ab16cd53633cb6828c5e7fe83e284bde1e99b7616b9a4f33a177d92566bdf145e223af341de246cf8bdcd788b2437bc748d116ded4d97f6353d)
(br 80
(pk 6 21 0x18ca838f76ef3d448e33cdb9d6c897f83b1a95ce562104491796de64246b7de769ce38eb3b16bb)
(pk 9 37 0x3b7fdc5514f4739ace5bef3aacdb81fffb7c60a8fff1a6ee9eecafd7a46aace6e86c8485efdca1044fda2970f5fe2fb046929f6efe0d9ff5f82d3bdd4bb0d28d625ca46af56c7f8e76f95f6e3358b55820b279b2f763b7fedcaec1632a500527aeedf5b1093f5e1265c679edd2591af379c3f55a7cdc36efe9f1ce2fa5dfd5defce4966cff8d29eb7d570727dffef2a9b32ef3aac2e1b7ffaae5618cf23556435f9fd7a2f85eebde590d2715dd82ab0fc5e9c5af524b1a5076089b164252ef7aacdd3e16e7f6e732fc6919c6bd3f54d97117eeaa2ab2584ff96d826bd7ed69e9536476aa9b82d9f8b20f4b9d24d9348e6a89c8a89c3d388ce3fbaf398bbe6cc1c739adef234fe12abb1027776e69bb1e1ea52a37a749558a85d2f741bdd717bc5f1a4719f13a0ef36fbc48d165547f35df9781aec4b152c369b1d8bee92c6f367e4b1384afd285c553f9ad7af462717f90d2e17ef91a2c8d37666a7c88b10c1b15f45f38aadd108fef5ff9af7b6e83b7c45e22c80ff7bf393f91b6a2e9b297729c7fd56bb5a9253d3fbcc8d3a339c582bd164c53fcdc0129ce3af58a2d77189b9f11339249f2f47)))))
(br 190
(pk 9 30 0x5d555dec78679e87a6b416e96357d3ebc5e7139fc4a5d4bbce14dd038cf57d9efcd9df3df5e13ab85fdd7e8fcbdab0a5289cd1cb9adb91a47546d4dc370deeaa25719e69219c8ae5466b59b38b0e3dc254bdd632c155f2659e89de719e83a773fbde4b55b7daf37239b30e34ad48d0f00b6c947fb8bd572eafe692d6af7948fe247f3485c54b201d3d35aac493a2a848d496537e1759455e2422c8fd46bde5d0fd77bd0d27320ef75d372d4bcbb0f3df1a5aa3974ea744b0ed79ccf805fb8cf1cd0e17dda515091aa5c5d0612e5bd788ba6f862eb650bc4e425efaa35c72aa9b9c8492cfa5d6c9cd59824ec785f6a34b7c8d16476c4c653fa00a27e4b8ff65512c65b5583c34aac1e7319f7c34a345f0b57e86262d751ebbccfb3773194e736e247ec1c164befbbc59c27343a48e9a56a2fb35519f0de7af786e67bb3df1a47ff)
(pk 8 28 0xc1a0b642def22b268e778b0c4edf1116217ba97079658d13f0f5a25b2bafc5ec5a7a34f3d3962dfd765897e38ac4e9072e524bebcdc71572fca9af6b1fcd62e62da8c651675e07cbff86ebd5b1139cd25caea0b4586f7aec691d0b96cfeb1113f61c0b87f8af79d4b1935af1d139af2c88aed8d3867ca7e5705d2e373595c975e95c6e1738e2bfaffcd337c4d9f30f90c0bdd4bbcf2b89b7a871c95cef5410065c5ebfa97bf71ab99a6790cfecfe3b17b8ef0406ff1ce13cba7c87af10d4fd83e2559f84bf8a8fc5384b1bcc15cd62d3e1f0b92cd1f172b049a5b25c3ee96bef4173665c3e5b52b53fdf8817161ccdcfd3c7f5e802d9970fc57035eaac9a1fc167e6b3ab5eaa5b2f15d7a5dd789eb7be17d82172d8052e74ed3c7348c08fe8d))))
(br 194
(pk 0 0 0x0)
(br 70
(br 206
(br 106
(br 184
(pk 8 33 0x249907de1f91b79288c7e4757c8554729e315b3f01ff97702bde194b398677c5200fa73c57d423a8ac631b9d1ed8c692eab852b337e2c5723e33145cc62e329829e576df57c8ef783ce7cc35e5cee8cb94fecfc542e7231587e125771bce239a239748416f799a1e1cd1cde19c554911f167fb5d44315711f1807614a78a9391e032eff9e22e2a1265c8ef31e88e566ddc61187ab3398626912e2d553191efa53)
(br 204
(pk 7 23 0x2de6af5d21f72abe2a5725df9c8036fd790a194548c1e873af5e878e7fde7cd01b59be4ab774bbe44a646f789196cccfe18b445c4a2ba3220e43eaa385f58cbf216bc548cb64735c2cd7a626935ebdf3)
(br 160
(pk 4 9 0xbe84a56f855f3927b154d5)
(br 244
(pk 7 27 0x20e72f2256b1796ccdaa4229cba304a17da4b12f3c3eba9590bcb0ce4a65052acaaa08f4761205a6c59ecd5f2af4b4e6412712fe55c13c63518ec05554d8d5c6d12111ab9116d54e569212bb4eaf89d65bd)
(br 66
(pk 8 26 0x23012cc530ccac5f1cdb9ca6d5cf9a598b3b49eee6778af7d53653ed058ab942e59afa6b091111cb88ef40f5779c96c6e62cc9c2f8b988ca62e79a3922be963f84cd0032e0659aaa304f29fe4b4abd1a44104b347fa35311de8a6472e093ef7e723c1bd4caeafb0e77966248044ae4542e398f42a532cca46b8d258d2ebd35e0229a3b098aafafaa3f8c29b351bdccd0f1bc9272564beacc44f74a66c14126c25cc6692a4780465e2e55869b1664e4ad5dc7b5d77)
(pk 8 28 0x72e414c6dce218595c48bd5f2b2a6c01aae979e42078645ef31cdd20d292f2b10c5b836cd4dabe57530495118e734880b1101522fa026a024451a9b01058d485d24a67da39400df6aa9b4afb46a42c335a31b4eb4b66222717c956661b34bae92c6348ab6e3719b0c731cb6e4239b3f6f793b77ea8e449e42b1d162b725f251ca9bce11e6bc4472e56494a605d7cf3b29bcc8253f243fe047b7fca4b36bd785325f699b905e71ab14162b2f87ec567f7f74ae33114baec96e6f40a7e3cef4cad98a72e177495c5f6c39aa6c4e35ed0d548e97766acc4c6f2d357da701298e9acae76b903f972fd7801352a1ce6807dc725729928d77b90891eb32208d296653daa6c013557cae1a93cac2f9cacaf169c66f38d49653212b8b78b7bb5cbd0925e3))))))
(br 100
(pk 8 26 0x1072f6cc3bb4446b62ae522bf2a91938e734fe6f02c29c62740cbeeb3543a464faf1c9192d4db9422aad92c876c21dc844b52062486578b73b1da9b3f5cab307353672e9315dd7d476282cd5ed166e94696212bf7f45914a58d7f9aa46abe74a38def39b25923dd2d807dbca226e1d11ac61dc221e6bcd2fa94a9b234b30331659bb51c1df944f860e55ce91ca5755f5f4b3235e78df8c0f08d9dd8adf5d0693ff6bf429ba624efb701625bc7f1ff6e1e3f8b20f114b1fa7fe30197efe1f90ad9b962667294b10b90c3f096692225b905d9174ee3715234be80c2c8d78b7c3d2b8ad8affc886747fba5d5b08999fdf386e115fbde1fa7a7e8191aaafe1e520593ba5d7b58743705cb90d8a22e36cce48cae6b35)
(br 113
(pk 5 13 0x251beab0d3df24baf4bbce227e9caf4d65b)
(br 104
(pk 8 27 0x6bd3bb3f0fc67976fcc35fb7fc8c337546c4e385dff35bfa08f6328bef38e67e9fc18f45d17dfd79d2b57f5e74b12c41e31d7b7c678e9af71c50dbbf87efdd239b7daf4a06e9628e6f16cafa1f9bac46794de77fb7963ca358e9c5e4bcd9571029648c84e3ac5cac30379dfef22e2c4dee2e40f909fd0779a77005748e66e7eb7c3f278bce4deb62c5ac6ed79c761afcb6357f8edd8746bb13f9cbfcb6e52a1d26f74fea0b1ee56bce39fadf1655f7895ce40337bf15bd07eaed29bafd7a2f8b26f39121791)
(br 42
(pk 6 23 0x4a29973581fb1bfe226b1d1b8c6a8d57a2f91aa24ba9cdcd6c3095f4a88085c86d91886efd1bdc8d2227110cef912964370bdf816b637f9c6f2f)
(br 107
(pk 6 29 0xbf5dc5978b0c857af3db5c54536f72b20b66aa712cdc65f95d6246598778792dfe1729d865f8f457b5b5c59729776f0df77121bde80822d4fb56c4b2f117bc746917d8b)
(br 91
(pk 6 23 0x2e6dae4b1bb7c86ba7335ac5e73911235b1bcd4e00d36c5b641e13f17c8e5b37aede5e69eff8495704153039ff889ad056cb6353e286f7924b65b19637d57d298b38d1a862fd)
(pk 9 38 0xbae909f65ef259be39ffae87e8d76007fc55ac2bffaecd762e57bf6e05cf469239091abf0124b61b94dd7486bf239cdbce41e07d39ff9645f0866f5f84b20f9164236c80bcffce53d17f1a1b5ce7ff8a12eaf908b295b6e526e2ae578b4d86270f9ccff6b219c95d4e02db2d64057d164690dd754e1cf6629ccf219cacc6f0de5c3c3707c525be977f9ac9ef79cc6796341437f30dfb71658b8d17c458dcd235a18376f0f39aa5dadf68ba3c21f80b1f13f6f259e4cf7f9b90cae273935e1e58b59b75b1bc7a6deedef6298837ff98e2cb105cde2ac37f4b18bfe4bc1bf6bfdfa5366abd36e0b2637fc5f3989f87adef38a7b215bf12590453f2e307d5c312be2c5334845ffbce72598bdb18bee362f14c0562bf4be9ab89fea8af55f164e253859b898a6f1dbe407d5faf4dc711b96401e30ed53f9164e4fd6c8ab8fccf35b0f8379bd44bcc35f84b14b6f3b6ed6731a83980cdd7ae523b592ccf15386e8c86724bed6cbdc4e316c62c78d17dc67bbf46a0d4dbacd65ff1390afde5c4e38f5be9daae18e2c2b12e5b093991))))))))
(br 66
(pk 0 0 0x0)
(br 198
(br 152
(pk 5 16 0x55564c9d53d536b4b94de0d2066e9e8091b1ac53962ca6fdc4d6b)
(br 153
(pk 7 32 0x2065c9ae578b0d3bafa7155152bbcc3e74bfbde0797c2f5bad781b3f81723fef92d8d0a9a471294adca4b5d8a95ce40f7e4097f9a372f0e7b5acb158b01d3b902b6aa9e9fa647358902276bda7392b8928c4b9b964572240a18578133)
(br 155
(pk 8 24 0x69a338f490c02524b0b11e88cacac588fdcc52a71c3740ba98a66c0ab84fc8c64ae71ccf08f4f94f25722299fa6914c9c00a32048efaa6d8baa05f64fe1d322219bd4730e9986fee66ff90cb219919c5ee22e47f05e3703b1e6c6693f58d628ea52aa3196ad3f23cdba35f9a5935e4d25b1648f38eafb1a1f8d207965e46f7d00c5734ea4b138d2465cc29ba81320bdc46938e4681570b7af9c762cf1c11e0c8ccf1fa17f91679401cdced81bd44f3891bc916c5a7ac69fa03b9bf)
(pk 9 28 0xff0aa0739218bac5fe371a58df2330893daafe38a68ed34aec05fe6f26b6bbce3af22237e2cae430f25fbf0593486531172e2829da73811c90dd40a8b935be22aaff71378dd6272ba756358a333d4150b5f8897efefd0b3204c317154ee294f67e03df9fa1df23f9baedfe6b178e5356222e21d112daca4589c0fcf3c5d73457393237ae855fd76371d7f9c719ac49ac68e643193a96472434622c5f5f466345c9c714fdda6c33dea8dd056f6fbcec5079623aff9541ede339a3df351b1a34822bcd55505865778bc8d23302292fbfeaf9d4e562f101b44691fb1a079979cc338e06d1f266d3f335194c04f38720702faa776f97c6bbcdfe15bb0aba95cf7469e89b2c6c68d2338b3c9be7fecb89d4e4662f191a5fa0cd8bfc6e22bb2c80c2bfd302aa5275634fd19724fbf071416aac34dafaf12c6349189c59358895cfd2981f5e19e5))))
(pk 8 23 0xac0ade4e67f37b4e531167222d2fb815b58d61e3312992a38d2c60fdbe993491ac50b20b1ddb8ba4b5121af496bba7ad99fb610b27f551d21b66a7e35d3d6360a095fdad76cd6fbcd5097892ca6564b1d6c91d2ef75b3725cbcd7991fc25bf371d297890ce60e3f8fc544e7c52a9285f74377f2b9cb793c84d6c3ba2f156bc6417bf85cde940cbb9abb90ce5d427bd0e84a52be82cde33c9c96bb8d7371a45f4786f1781abedba5cdc9658c6b8d229f75e9c91c3c2fbb2e3491c7aaf496523a2add4a35d5f0912aeefd218a85cae5935e12975e9c929991a07053edcfd669bce58d5d5db64ae15b014ea58dee257ba2c69ff))))
(br 62
(br 66
(pk 0 0 0x0)
(br 198
(pk 8 24 0xd99fa178deb1115ae68ab97377f90ce7146281c19e28792eb6629fefce592433a43cf8e22fae267bc40de1f43134fa657c271e8f2c62f8d981c9c72173588b9562ff5ea7d2e37531bcff8d1a7c48dbe1f19ba42c910dec4ea0b55907066f0b8e9575e5a97efd721d1bcb846457e3aae4ba18447f9f02d5c86d66427584a6e108aed31362d7a5543af42a2271c597c4623c601a7cbe03bd76a69c6115f4beedf30be690e48af4c5be94c04cd0ceef5e007b49e3ad780c66d7ec678a99903f190147d552317c72a607fc22348f3cf7e570763490d7acbc087eda8dcd6ff16f168d)
(pk 9 29 0x586f519ed8c4a4ebd326f38982f4a3a499e72f7825c2fd3636f2ec3c7e9d08d3797314aec5ed7016958b6faf4174686e591d37a5f6fb606e5854cc9c2f795d69db2a8760137ddc8e589fd63002473591db341aefddb210591a65f0aa2a3c9b16afd394fa77292c64b55b1e3f4dc8e970ceec7e9d3783e7a439b72c776158692ccbe315b3136c5a0e1e94ecd7bc9697db81e73aec2e726f2d4a96a5e1679a76fc1ba0a6bc58071a2cd2efe3a0f25aac5ae1723aee1b9657d0dc2f3d219c84d845757e56414a80b9660b8a4161c3a661297a82173929226bd078ccde122a8285937da98ca74c5f78b362a3ed83a539ac557a9f425ef6295d0fb62491d0af84b4afaf854c1dd1e35a3436cbc539f67aa3d8adba1c6f2a3fb581e5935c2f0dec21646bcfaf84492356302c3afe2c91def199bc4a59a9c5996c946efd2c2540b299ae4e0725c0fbbff)))
(pk 0 0 0x0))))))
(br 178
(br 102
(br 106
(br 94
(pk 7 25 0x6ff337b1e724b788e8a8d5d20f0f83fb66b0ee98476729939e7afbf0688ed7dd875c279913b4da53b4c7430b5ea8b6321a1486e869b3a15d5da31b6b4df37892ab569b4f6c92bd0a4d23846d5b19074f5d87)
(br 44
(pk 8 28 0x211edbe1f5698b56a7de7397d42eda3d8df6d953b92077fb56f980ed1b9e59bb4970e44737779e195721c550c477662ee8daadd78db7e15464aebaf38b63c875392d47e4aee98c5418077fb768a914d7b845c208a321157c273d617b8d7795f9cc30d2c670f2b91bb48792fd8ba85ec32f272fd9ec897726c6d3177e6f0d7420beccc670bdc29f24e6bb4a257ee1436a9c94b327)
(br 14
(pk 7 16 0x65b87efc6d113a5f63e94ed8cd6a626d3ecdb0cad215b48ef7b5e22297bd09db55565d845b4fe8c7f1d550c2ab5689b5459b2cd3cc8f7d1ebb0d01146f64b06992cdb1afc0cde29d0c381ae1)
(pk 9 37 0x129be294a96b0df8d556757bc9af383c066d07b8c3ed339894c56bb05c0ea2253dafae342b6d56f3268e6751e8db3e3a76ab90c33f691530fff2451aa8ba5fb697ee54f5e096ea9d690977a9cf38b0ed6d2553112129d779663cc89b5af2129d57fb2eeb4675fe2f6b839918ef13b16423177e46435683b25f30e8e644a74c4c4dec615c944531a99b5c214d8b795ab658f379e73787ad95390fcc7bad1ec5db192819be3bdee14e23be3db6918e50c6dd78e1421b4476be2cc5e6d9d0b0e1d2a9513bc9490c422715171feeeab37eb4ae4d19bc594e171cc8577910549cda3a7537dac3e3769bc46dad232b90cdf11a3e8d4c58fb69562ef2454c6d1127b7d5a43af3219f165381646395eaf63a442b77d0722e96c9bd7d431daa7421191619b55a43036d8f8ab8b5f5b63995ed39bcda598b832ce7b274ef4715abbb4d5683ebb4bfae644c1e2a4d6bc35db41f5dafd182fb190bda6267094e26fea3cdbe78e85ef0e0636e49c2a8beabe8e66f190d))))
(br 46
(br 214
(pk 7 29 0x15235f55debb80ecfd2b228c3be69dde78b147561bf2ae88d7211d785dfe11a451c85ad37894186e2b7e115716e174d1bd5a4e235ac6706a7a0b57d7e958aaa4ac5697ede7afa872387d8b1a7228de635c8d6d)
(br 190
(pk 5 19 0x5fa563cceb16bc5fbde84dc35c7da6853799a4e030ec86172effcd6ad23577)
(br 186
(pk 8 27 0x8c077e4d7ec4e1ae854793b88c27e42759ab4de5851aba08ceafc9a4aad378dfea6473b17fab41e6f125b1b35e6cd9c273d3d69d8b0358428faac5b4e3981a3bc4d6d321bcf2115378134b319fb599340993a9c239cc9e84fb442c3fb81ac5edccd3ea229e91dfc66c5ab4de4681cbf3168c8e79afcd6131cc433d21d9a23cf40c73815b73f6e108a6bdc42a3b5990f4797fda6f5691b3bd77)
(pk 9 36 0xff32486bb63d3b9cbcf0df3432745085b0d296cb366b1f0eb17bc6ef2ff5d8fe6453b92201bee8dcb3bc09b1e3a2a1f6e7170e8c83044b0f9e4b73bcfd3886d22500e44d72b88534ff1b8e9ad8f030ca1df42ce1e141b8eb4c3ea735df97d00e9486de12a1d4eda29cdb5a21112680ef3d3d27efd0a8d1b70dc759c47e576a9244870621cef2c2de35c075a4ae586fa368b8451a136130ec2cd4ecd5f49c251be143bc0cab3173a318cfdaf33aafb1ae9f41d9b56969d3bc8d7d04c8d476046ce374fab413069e7cd4ebf79e6dc9549007926d5991e9cb099cdabb83b275f5691ae9de2e74714ef779ad2b15887338c966473cec5af7f9ca9c6bafa01de6bfcd09dfede79d6d8447256d2343791b61139b5a70ee6301105fec0d5b62bcd13a7d379491ac91180e0987601db4ae4742fc21fede0f56afc455cda70f99ec203d5ab117b34df0e370895ce80d4fb0f541e11cfe707d396ac6b9eff29dc6fbb2add12a1c1b7d2fa87db90e130a85c8447ea088e9aebf2ecdcd6672406e4b5e1579b3f217bd766d2266da99286f77fa140746bbf1623b2c24aa762dcf))))
(br 36
(pk 9 50 0x79c8d72ab5a2539113f25b63b15f5a671c3ef3c0c86172b83577994f5da9dcde7509ece7b0790eab6e11c79290962d66bc86e9c2bbbcd7e038d653bcc136dc4737cf36fbd93db776aec1ead2d9108a505efc8611420891d3ef68dc98708b7c3d088b9aca76190929bd63e4194fb59984485344f88db18701de57f6a054f755fd0787cebb447e61d9f191ed6d3b6ebb8cd8f21ed4077eda799b5553e4671c8423e5757e4f6d5f55de0d6dc870388d3734c5ac4b17933ef80e43b34f6675d5b5695ade5adf85bbf2346fb9621be465b66ed916bc075f90bcbd9b4cef3370a6ce6f00d9f16469756d779b474459a9f1bbea0dff1e4f6dbaae5369626a4a337fb2507d0a8f6940d5a0b13e6bb6a9908cea71eeee4d36d542e4d257915095ae7a2c3fe9f6da7b77215fbdfb423858dc5e426d5d80e36952204c66b1790f59b7bafa9dc6a05ccd75fcf547b394ee12fbb717e6ba8f01db7cd27)
(pk 9 34 0x14e0dc298f9aeaaa3ce7bfdb4a7669ffaf215d957c8f26f535df014b3055195f5dafd7f2aa7f35b45e2a357b9c673dfda741f47366b24a70fafaa3c6ada5de6e7417e5584189b7b6ca4e4abe6fc6fa937b8e4e7527c6e03bf669dacd0b8abda73c96b55886e6bb64d11742532054ee73d6504cf495aa0e39fda3358b69627f5dd1e724e27c6e6d27ff013223700e1a35dfaec2c13aa8c4dbd2854374aff5ff98440d4b332da074cd8a7dbc9c18981deef179d689abe992beafd482ad4ef556c66b94c6a71f1612cf55b0e16265febffaaee04fcd18642fd75be7f7909a3e89fbf192dc67f51ea04fb57780e33ddd07d276b2a3c0eefa870df7190a7d4ef5a40ca35d933d5983b0ef136bbd4787d7d5ddac9ccc9f32310e453dfd8640c07c58c4c1a7b4713d0ef37b8db9ce7afa424624a3b51e377faeedbb637994e8d))))
(br 186
(br 206
(pk 9 33 0xb13943a37955895ac4702ba4372bcf5f45d4a840b5a964de178e9faf30fd7d5d4fb6484def3d025b7f1ad3d76bcc3f6c82b793f8b2ba3a6f1a45c220b273884c37219189dc71c70b89ca71c5496e2c8e8d6fc38e94e25aa3164a77689db9d43e84caf68b1466064a04dace3a0484de64dcf7d10295a68604d6d770d271873b4597f9c6e87109813578d4a778b4c3e5b8e9aefca84a132fb66a0aba8740aee0d3dbcf2187da25346711cdf88cd5caae0861f2dca9d22e117179e62d6ce384c09e194d7d1664ebf161f1c2ef3ce2ab2dda72cc1a38598de0b0f85cfd71859c76941f4779afa1312b8e075a2991a34239195de790d7d05afcaf38efd84c04d1c4daa4a0adb9ed9a4ed33f70a42ba3901613475d2b29e9ed9a3932799c758b58dc1f9652bfc2532beb4dfa237d5a66abb8694cb0e1b9d4e132bd1a09c2629d1a06bbbf6871ad6d5)
(br 214
(pk 8 30 0x32441664943e52c5877464742b66c409a1a04eaafa7c6e4d37afc2384c450a46875b2c4d423ad8d5628d026e2238134a46f26f05afc71066b26a04226a468bbfc2bdf50fb3f4a788b85922d321819ac09ba8451a23b88d5fe8fa811c7a3d7779e254d0588d87ad08832505e51912d9ad3e4d68ab4569d2695eba39b4cb21650c9f1f0c8311a388dbcb5bf4088e0622e2870981371ca8540784c16f2ae62cc1321b7a3e84e6ba55dc71d1cab794d79859350afe579ec59cf5dcde4d0ffc50e2152a05a61f1adf95abedd45b3b51d7705b8de7afd1a38c73384a779ac235c264338e474621c264709f8c6e8151ebbb88462c83d1f5daf30b929bcb69f2355a2361ce384d5f5f8f3e34723ec088d3457b8a0bfb18404c16957e715dd0e463557)
(br 160
(pk 7 20 0x98d6d4f54566b422b17323732a4ac3ba509bbf57ff6430e6349385b89f8cb628a8246afabf61f88476e3184413f61cd612227d1118f88d71c2608ecd771d4828a9d7d0671ac2b4afa715562afded8b)
(br 152
(pk 4 13 0x5b237994e038b27f7d41a7b21c7dfe72e3)
(br 151
(pk 6 20 0x110b357f9521aea5627145d28537bcf6fb8d7d552b837bb5f5277bb456635c91e227485b1694870638e351f)
(br 222
(pk 7 23 0x5f97e388b96e1d524a7584a547aee038cbf64208f268af2c902a197ea48572f3c0be500e4e29d027f05a1552418e7b42c3da8ed0a06a7e6bb490ea0aa4cef2d4c84776ae384dfe334a01c21dabcf3636b5d1cda60f408e84d77aa013174a85462335)
(br 238
(pk 7 18 0x1d5551d889a39fb4d54712cafe071d130fecc89c3f6648a05e7afd4e135dc0cfaac2e38e30e087fb09a149b7d0841d0981c649af13c61c09df8139e895ec476e3fb69ea21af62b0e79d541790bb8f8b)
(br 246
(pk 7 35 0x250445f7e232a1f46ba3b2215d367f30831afce384d5f79eaa4d0f969a090da28c1771fd9c7b9c7bfedfa373fecd40c69a3b1ae326f1657ef3da2aa8c65162d0a04c4f7d31678910b89c0ce2e78449ac58d50af11455c09d8ada7)
(br 262
(pk 5 22 0x53f7fa1138a225b09ed907eaa92d3b7393575e50ee35f69f5fb4294e71)
(br 104
(pk 6 24 0x4a130b0dcb26f12ad81e2e01d0871cc29f3a4a44fada96d0a114d68b1e1f0ba0a374090ff635462058bfb5a9c7877f84bfbba02c885c9a42377ff9)
(br 46
(pk 7 27 0x21358b19572aab7395c39b9e3a151f68ac225395390cc571de613026119178cf9cf165f51ccdeff408b8e3ad4f6377f9fd9fb1e33be93d26c2a0bfb58acc5c58465b6894e8ed0ab0a043fa679b88189da7)
(pk 9 34 0x440b0b726117476437bb8b8c03b8c880ea14d75aac4d68ed6939e54c9dab666c44dea703b625b17329db19c2442ef71cdda8c9ec7d10a047e9100ed12ba3e95ee25b5576f985b228126c3833c4f14224623fabcf5fac2b4934af7495d7d699afec0c35dc758ac238b316f158789135271b9d595f4a7144410ed07a7c7310a68a7e337a0426ba71fdb16d3030b081ff66a2742ad20689503ba5b7219c7fd886a83d027238dfb4c71853cec443746b99426062762d1d884476e38d60716416171b89d0a067b29d65be822f3fd8d518a7b7351ebb834e28e332c396b844064b2872206a3629bc2679575f8d694b142115f90dca03aa9c8cb6ec5b50fe956c76bc9153fec7106994224e8288709c08ddfe1aee3ac565f71615823b71db9c6b94e1306b9648c3e4a44853e39834acb44aebab0807f75fa1c6fc57984d0538e7bbdfec1109aa4afb7493716026e3830cc287ffda1dc435270a72b27bfd8e3b58ddfe271af7d0fe13549555f62e71ae0d7b0991cc9af758ad0a7ed5962c71c4f7d5dc230efd01fca99439c9bd7e5b088fa07f61650ce213429489d8be369c61))))))))))))
(br 94
(br 198
(pk 9 35 0x38974feb28ecacd64f0ee5d1afb4aa056a151fce9ae0a83d7875655980cbc4fab72cfcf2738ad2fd86b96fc60fe54ded7939740c7cb1b355f0683d86ad1781c2cef9024f8c87779e5ba049c5db5d22fdc61cf157cd7835596cd6f3c9a177b855c55a36d897dfd95ad7c382fd35410ede0f5ed15a82c9be44d58ae89f2fd920adb9cab6ac28faa924ef287c15d8711394dbc595a5a60b60b8c3ea4d7829ab7e0cda03138bb8d5cea15dc4549a86461642e05e7d8bf70ee64ddb7c162652387cd589b4ce35c34bf89c0f938afb13595c69f532aa9d4e7ad2c587729cf61394ec2fdb59669a74fc35f2472b6ac60b3b61ca7f8a5727d1990bce5c464ad85caf05af55ab5e2ae556c08c7b7c1f9514ffb721a6c49af3219fc4fe4887b79f73aa77ad4fe1fae835f08d71901cb49d4af1ae33329cf29875554dbea7d29c4d032ddf9e51ac239f82116d46965098eab783ca62a0c16ad164eac523235c7)
(br 222
(br 54
(pk 8 37 0x1bd62ad4ac1235caf139e6bfcf36aabc89f87796b3c9ccdb81ed665e63ccf40e6defcf798c465681e44961fa527daca8b682351b13f43930ec4e059d54214385d6960a1606fc7bc63cd8c9731626cec14701ecf7ed32121bdebb72a7d13f27b7db272c381114fbeaab3f9aca8993853d669fad659b7bbc80e4e1ad18ca048fc4c4a273c9940b36bf2399cfd348567dc45f57883b0eebeccdfd87ebf1ae579fa5a736aa2739ec16dccee20c93be138965875684eaf2921bcb5e15ece8e09d5f021395eb12956b5fa623a1c884b027113bc8cc282e7133f9e35c228d2353)
(br 90
(pk 7 17 0x272c8bc7427bf032568d6690957c84afef246a68ffa6465696fdc55f243af096b61c3dc188d1391a685c74063adafe0f5590d5ad7a1dac2dbfad43d21bde4b1d13aac7f4779395691)
(pk 9 32 0x239c434835d63ca6d53272bd0bc60d4c61dedbb25ee6b2323e88fc4e0427389a9b88e38851c7e5f085814f868d30e38e28cb3612c09bc2ef232f3124859c17623929c7c057b9385c1d8957ee5c5ad2fdb4d0bc65f19558461c2fb5b36465cc7ba34d0c9c7a7e1c4c9ce3b4de7bc586d794980a591fce859ad321a736469c6b57119f25ee22ab793961dfa3f4f2bf2fdc71841a228fa461dec054ca71aa2534d7f3291ce25abfbcdfb1eee371cd8fece5d46388b99b61c5b4384efefeaaca48d6bcc522bb2d51cf7ad238388d0d3cd888d2c96a64b5389b8bcb78254b2e646fe9778690fa62779c9a72d7ab4e23925bce4554235619c73226f13f19efd1caa87f20bff7c4e044639f4088eecde8764bc8b256834def22cfb8cb63799c462611c7f675aa0435df8c24e139126bdce255f28779919d0ac314239f3797c3f0bfe72955558b27f791e52b8e71f76c660bc9c6631c756934da9e88a633983befde643e6c2b298d24711c41363184f2abdb8875d559c48d7bfdd8a7f165e7795a83d3bbeacd1a5e6d8d1f57e47c0509db73351)))
(br 210
(pk 9 37 0x813592aac16f2f12934cda3f40a4b5ea1f8768903ca35de6c55d82dbe27dc95da2f7aecb76a207247727cb2b11922cdda53fbc915f89950e78ac6c522af8d77d5de393a111f2a19ca8652d699ae516f24d62895ed11658a850f9bcfef3d5ad31aebeaefb9e620489aebf43b16630b28105e64cf96ca5e644deb18b1dd5f894a896630b35a257508a05b45c1fc88b257379a40e1162a1c5956a184f22d358ab487af10885adc707f2216d15f84a445c233184a45490d3bd5f79e5b12a7cb6baaf90d319d7a40fad36afa71d1c422f9cf1ef347536b0ca5af589cab5a62a6b847438b3cb37593f70a11ff60391438e7cc699447c5711e62ed30bb20569273daf3fb3f7946d18111f89fa5657d8b2b08d71901c394e8774632b5c5f595af35dd27083ce273d0e4a692247530ad6bc2e593787e8536b4ce3a9a05e46d1f1029f295374df88e1fbe8e2862b43e715deab40bca9bc4d24a42c22d672e695e36ab90bcf0da02cb243559ae02d32f29111c6bebc6d53a050a0f8795a03ad4b740e993ed6165756533bca772d82d7e1f523687d5ce3a99cf2179e0aaed3b9fcfd5335bc88b8995e7a4ac4852a3b2b4185c6631ac9b12856c917d9953bf5927)
(br 204
(pk 8 26 0x42c1c94c64d96ed46d16c0ed637a1803a7dac5c58593835a2b40faf408da6b9c4c9235a8d738a5601909378225c820b3aa3817f046be489df255bee64ebcb19eef3612b5b4e2159e40d5e4d08e1c8885591b4442e9f4349aea65f44dbdf89835d9fa47981ca22b586432135941b482dd2752bafa816e74fa1135c9b7132b2530d6a6c912e19e48a04d22d302f85b9dacac2f72c628889590acad4d08abc87711f0c9ad588e3918a2b75496e70ee73ceb3bd869f561388617132a4a9934fd85)
(br 176
(pk 7 24 0x97c81ab5e79cf29166c211568591122ad0f91daf2bcef2c37fda793ab50a8694283ca45e9f66ac7b48ee203ccedc2bdca0735c7e8e7d68e9c704b0b8ea6151d7c2f123eb20ac2cafaf3c859faa8b9865acfef2429178a31aa257c93cf137b8e793681549)
(br 90
(pk 8 29 0x3ffec891abf42819fb0ab4909cf78b5ed355ad49a5755568e91c3e252a0ab6b5e572906f7218fe45c4226b80fe9bf9491a03392269d68fece2371e5a878e356d7884208e2cede60fb9fb210b2456a32bf08299734c147b08de4ad7bdd54448df2552b51cae56ebc8d71cf23aebc870c5b7938e3a57297bab555af154383c9ad604ab66f5d0794ffb66a65f76bce4da171979a3)
(br 190
(pk 3 3 0x6491d3ea3)
(br 238
(pk 7 21 0x15c2bc875334bdc6695675f5869581df9ef74a5791a2b52ebc53ba9cf23b29589951338d2812354c670fd9de3252dbe4ac4eab37611f0e4ac2c17b82b4fa8c673c6bb59035a5c7b4207208891aa889b79fda28ad4752b7495ec147)
(pk 9 32 0x40982e30e2c8e3f09faab1ac3c47e55a23471ad826446aaad0f8890c8e23b48cbe123451476609a41a6048d73c17b59020f79558d62ef13f562c32b94935082e7f504fd0fac5b48e3dcc95658ab0a303b1de35caecd91cf7670cee54e07c29cf3f48c669223691c2da14b82378548e0b235a11902ce33d848935af23ba57d60a154c4ac7b05566f0f95c9ad791c1ec3569ac2354aca18be8447c9a695fa3455910a96d1b94512253378b2bf6081edab7022476133add7d33f6b608b9efb9cd3190bafac1a080f9fceafdcf915dbdd7fe20a9160d690a9a585028e63b217c58286369548ebc6494c64fe9ebcea28d205af594534aa8b04d20b2b0b1e815d9b57e8529b6ec1a88d716ef7b49fccee21a48146ae217ba1446bdec24338b9f3bfb42f89861ce791569b4fd4f48634844c9c6d4be9ef61578221db44541964915691ff6c1218d243b89d13bc812a81d9e794d2a7a729ff34a7675493f42b5b922a9a4c91a23612b8a5590cd448754467b09fa73dc59b102ce8e37fbf683)))))))))
(br 194
(pk 0 0 0x0)
(br 70
(br 160
(pk 8 36 0x4f43a50c1e2f96e52f30b63c2e2c8f7e576ff1a78c6e19ad68a7a2f2d915f4d16d5508cef1665232f23717d024b078d23d4a751e7b062faa7468e381c52047c118103150cd4e1717c5e2c9bcac966b1207cbfd3bd3ded0cd4f24204da4914c326d72c516453ffafd87da61f1a7a26f24a897ce662d7d0381bcb1ad32bf599dada1a7634635f5b5cb19ecab77718bec057c236a9bcfc91b67791d8d7136e501c9cff71)
(br 206
(br 152
(pk 5 14 0x2eafaa7544b361a9f908a75b9fa5fdd57d5a658a53)
(br 161
(pk 7 19 0x2c42e79ac5542e47e4545e870ab90f3f2f6cd4f4a6b1165fe7e8dce9e4fd26c3afe0d15435db4d4d31a92d0521ac2374653949291adc0f4a4312d68dc7f6b02b815dcae1379a293572f18ad0bc089705c508decae4a538dfc8f6589ca77bf5ef2590c2e1aab9fb5454eaded17dbcd854cc80adfd021facaed1a94aab6e398dc66ff5b)
(br 159
(pk 7 21 0x7cd5f089677270a97c5255f0cd52b9c49df0e4393640e2c320ad478ea044a6b84e542fbfb8a250f7993b9af185465183f7e0cd2acc79e0b5f94e7ebc5904855fed1d2779366bcd487572055a19b5bfce2548721cbd62baffaa0caa7b232cc6a17dfe995f62d0e399fa3fa506874c83ed617d5390cd8918b2ff171e2d7b452bb0b94af2b94ef3da6b291abe1753)
(pk 9 27 0xcbf2ce1cf6398bcfd716890ea774d5152ff94edff1c49c53a95f4e39dad34603ad2d8b3234305c7c2ad6358dd02538357d2df197e1fd62176b295dc5f668b2c78d23739e315f86ad28f27027cde31a58abba1db76bdc40d668309610f02854e9eab4e22c9024ef2f84e42b5dd9ab302d8aff198c8b327799af38e1f19964420dfa550a72959a77d8992b56b73ba6318d701fb85b2e6ad7485ed2545c4af2c27129f5934454af19fec38aa834ef57db9c2ee92bc4ff0821d4f515a5f0accaf5645266ab45938d447c13873cdb08b272ad0bafcacba5ec5990bf43fd8466ff2da057e6f6dc39ab5677703b059e782d0df42cd4e63bcd2950416d7a3ed4a030f82f7178bc8ca050ab5ca46276bd5c03b09c93bca85cfd5da1c6486ad05c7dd2d35317462d4a612dcbae45915bfd782c57172d9ac86461f35))))
(pk 9 38 0x9d2b65a69ebe1153939e0d05666d687c2ee53a9adfe3489b5a457f19feae4603e649cd4f6811edc669cd77bad21734eae73c84b32356425b08e38a9ae2c2ccb9a9c150074b5a40df9ade4164ee579e870655ef2f3d6929d8b2979bb47c01dc76dd0ef3de23baf07f4c9ed44e5571c7157f83502c7ab5bedbba5a687349d43aad1723530542762b0d41165fe7f4ee1a456a80eca5f8bc5db4d364780fcba50e6a427527789d614a369fc66752dbfdd21734e8271cbfed56ac5b739ee3210fab91bdefa1a9291a184ef7748becaefc540d342736b165343b8c2e555721b88166d2d8b71935bfc5e543a6b98b4fd767fa18b20f8ee19ad2b91911ee07718b371939196328839e6685b943e5b4f469069faf758424a9c6ead22f3d7d5d38ebf35044daff175450521b20966e323155d585eeb1591db5fa6425325fd954534d7bb8d8a6d231bc35615441d90b6e8d)))
(pk 8 32 0x4e5b82c8ba57d379650664275b29698daea196b357f8b2afa14c54a13accd300dfe562c9292d0a7509f6e52031bd29512a7d6c574d09fa48172d7df87e93ddc1acf8959abfbcf1506b6eab589ac597f8b9051036a527569b5eaa4a72f1559bc2edf4eeb166bb5e796666b440ab4ca18569922176fb257d79e573784eb519bc57e433ab946ad371eec29911642e044d6c22c81c1e5f4af4d0de678d76bf2fc2f111b9ada64d3211810d725e794aedd20b6dc9c8601889929068be0382d5619d307935b766d695c7c204a70b8f6e7b0d7d350d74cb332bf29b6ea8ac24a85461fffa2ad37bc4b62ab0bbfd0807c89c7032be15a4af5f46b9a8a7348b265b77fac20ec85516bd1a3909cab25fb0bc7c6e349fa431162dc471cf4075f4a6271ea8ff5))))))
(br 190
(br 160
(br 171
(br 94
(pk 8 24 0x5cb1272c4b1ab33ba47d80fee2883f55bae6701d632c43c1bf5e0cf79f4c6678727cb61f5a82f6cbf0bb169e1d02e0d7a4ad7bdebf871382f62232fc187efe53f672f02ebf3a58afd3199db20b78c3875fc0feb93cd22da10ce18bd7fb9d4d79a556de579d3b60cb55f93bc46f0b2152735f177b9d3f8bc67d7bc416e90e526ce85d7aba575b7be7131f2787eb12521091ebe436d7789b2e97e2f7a837bc9e124ef42b558aac3fe41f96658ea1833db63efcba5d7395593d621dc1e5242c5971af3ab1219085cb20bedeab02c7e4f75d8d01cb129cd67a4b217f14d95ac3816175d67e0f01dd71f64f1bf7dca3e437885eb197ad)
(br 78
(pk 7 18 0x1ef21139781ae8b57f29dd2274f0ee88591dab4396d8a52634b59e8363da75f4846f7e4f47ee90e9646913cf8493989e80ebea2c4ec783ca47362b381f73f3d1d628d23989c5d2ca9cb7fecb)
(br 62
(pk 7 21 0x3e06fdad5629f1f6008358a7cb194d847db254fe7a4f6a23480131c1cef08283b0b24692fe5c92378bca6d8b07b6166fa03e90fb19a19964fa071f6dae9f13c5ee923b54ef1250996d645e4e1bcfe348b2a733a7d3bcf5)
(br 70
(pk 8 25 0x14ec59fc4e2c9d243b2dd2bd31c185c691ae7b8c7f7463585a7230106b14194ea88666be2c8629d0afa364e817a7ea72db2c9c17ad03827a0245b24692362d8bf490d23a2e649b1587e0f32cd99645ab5758a13e3c6f33589ea1cd2e829fc4ffe15a1a57afa0143991efdba46935c545ee1f1ea72c6bf601438d2be83d16c70493a272d8bd47aee32375457d1a473038b194596539188f364d8c69b8bd8f5682f7f3a635bcc5aa2994c7f73dd18ff1b9eafa494fd91efda1c3ebd74ef94fc04fb)
(pk 8 37 0x4697cb31c164245b4e398f74bb44137fe84f76d8323b0eab25981b4d90f96b08b18767d8b38294e1df3d1964d9662cd4eaf14419a653856396bb8be39bdefa6d870acd4e2090e4f5660ec5f8a62f3609b29f2eef1965f9bc1cf5051a5929f45ae26ccb4366c9ed448c8b4bafa0231cd2de35d2b7ba7d594047a9637882c3f219190bde4f60a03371d4b93d7a26ca76de592f511967adf50e2bdfc590385f8082c8def2c67d909169732c86a2584b1a9fddc2fcfb9edde34a0adb0fc01538be7be6c4d80ebe9b6be88243e28c203c6e97036c69dcc763c9b5457e6d8f529c30b369dc0d8f2fea21a03a6538577dae32c1ab55f4f9fd86ff689d59248f0fb63a7d595f087def89b544161f8b29721f4863c2f31acc3f64b7c4da8f78b593f8b29f0df6381cf516f717c9c49)))))
(br 176
(pk 8 25 0x3aef20ac8db63d5f516258d6b7a1164e4242e4a0f10a794cfa5cadbb3f96a6fbf2d4569ae46c15deb1990cb3852f717ba81b04e57ed90788dbc6f4abd75c9b0e84b0c86d79083f975892f9098b175d7a59b015c4d3e46db459b846133f93c1e4a421fb7c59148ed695bd727af26e09335e81cad1baf46675cb18e090e84cb2d685dbd627d43bbed79492a5d8f04bfac42e592b4ad2cad5664b824277e0decead03ed72b6f43306e97ce5897750baf55f07b2c75f76bc940d18b0bdd96afb631909e08ce7aa98131640725dc75a1b8bd6625f29595b6258e096396a714c9967ae260ac7aaac1ec1233af96db4fff835cc705928de7f09afd2e2f751bfc49eacc13560f2d55b7a7f8dca742163677d56a8cfb)
(pk 9 33 0x7bebde20101a304361675360395ebeb2dd779e78e2c16235b3c75e9e8d20372fb88c04dca61f3deb41fdb0bf74a349e35d7d6bc469ea1f6bebccb8924fbca5c7dd71995ea5e27487fa2dacafe7ae91648c047a93db61fe973ed5a2cab99b7610fb1f9e91a1c491bc0e674686e532895ebefb97e01791a78c27cf20e7a27868e657fb80e0ed5f5f4a7421bc1cc1cfd697b0dd4ad37919087d0c00721ee9d6cab9a35e24f0599dd45961a5dbec971a560f65ac4264ef04dd7c103ed0bc57d0591a2d86c100b6d96530f826334f8bef41793e7c3f43b2c64f7720c68d378740e063e36f90ba82d92c30e9643a86333fbc46e46c14ade4e55b58da88cce0ec024594d0763c1e2494e3a21c3178c80e09b6c5c7f9483d7a7f2101c8d7e0cebb0d2b06bf616e0c46e494eafbcf3ab0c432b07dbae460d4cdc437d1625383db4c2240089e503707627f72e2c7b8a7f2de2e1648d1f2c4737bb142edb545d7249ff8258b92c6d4179f1bd6c219eba4496080e321f4f0848d75c739f65e09895948df7dc37282c6eff0cfc14fbfa9dc9eb5ad06f06beba42e03fbaec64a65387d82c304d0e2c84a1a5)))
(br 165
(br 152
(pk 8 26 0xcb10d8e357ebadaebb3ec594f87d48f6e59b5f8b1ef8d31a4f6c263519bd47eda773effcdb5897a1c21036191ed990764f49e9ba1d05584e1076bbc5f1a58a491ee496701da80e00c8f6df562a1da2c3588b8ccfacf9b6640f7f1b83b33b5804d90fb4f4dc692c7ea1f6d627a7df90dc17e3673fcb25d81d6aa70f22fcb165c6a7850a7ff39c11fcb1064b5d29dca3c2348fe075abcf078d67d82d965285164de1297099861640761b4d63b662e566dc7c9e2775a8f0ba948be0f394ae7cce85ad32563d7)
(br 172
(pk 8 25 0x38d4ed30bf94f96d62133056e0b75daceb9657a52192134fb835a00eff43f516c2ed30634ad5a52d78786fad1f1e5ad0cffaa0b2c1dbaec8d9ad3211980ef22f199710ac6d401d087e2f16415974076dd77511dcf35545bbf23378c86179293725cb5588136b1ba13fd0cc935c510bc7de45929db06e8da60d73168eca50ed8057d36c7dacab4fb2b409df614699d7b5d907ac4a46e55291dcdeff17ab4155635b9a333fb6c6935c856a9f1bb4cff6f5f9641336e196c84cde61f55108ecca7dad6b25336f055de35c5e2ef1374d8266f6c635c158cbc8a2beb8f34ebb84dbdddfe85c127)
(br 176
(br 145
(pk 7 23 0x7b94dfcb60d3eef3cfd55375a94ec125edcba3d049649e2d84c1b89f3a252bb16f6469bf496ba3edaf33aec597909668e654cd791a5825b4f4a4136c8ab785cd9366e9ad82535aba455072584e59b2e46b2f)
(pk 9 33 0x6cb360eb136eb1370dcbc37ba33a0efd00e37eb83f970dc5fbe5887edfcb375d7136dac5f529156d76bc5e4b659c2d95dc7a8e6a66c8dccb2f4be0846d9099e4ddf565e3cf7307c982f2aad63f893483758bf897cddb8782cc57966a74c3075d420ec0f09b1e5300ef2bb9a174ee7d9c86f6a6c9c87c6907aea5c466f7620f6a7b918bcdd6c01dacccf27bda8b7746f3e16dfa538872c0c421dcdcf7cd299b38266b06ecc19fff1d2d39f3957d511785d074b8a8cac4a4076592fff5a258f737f20b3cb63d3e721366915aaa70fbdae1b8785ea61f6e96bc3b0fbff04bfc655117925f5166130ca35d9fe1bd5cd32f04336a2cc7dbea1f7964b397f8a80e1fad6f019e5eead58f3f5824b37db85c24973f5a6f70cedc54df2f0cd8a0a0ac6fa885f1379a04eec6ffa8e367c7975b763ca4de6e026b358da83f3794ac2f727a5c962f9c22f6c9fb8263c6ebd573b240ff376e1eb042ebb02637156faa9784f5c16613ba44c267eb41f29cb33a90bcf7b9ba55f61a561be992b129f6083c9e9842eb11504dfc39a5c8d3bd826dfae39c6787a7f36e6e1d7dba7cdf35b66cdd9bd6bfe59))
(pk 9 26 0x55092d9d41cf7c28b7131f79259832916a130316328823cdecb29f71169f5fb53f297180fdd2bdb334cd07fe17aa9f6f2bb8bec6b1725c603f76dabe9f4079629ff66e64a9fbf7a601ec8a26b431415858ec5253090ca7e5ba9c370b432b5e6b573b4d3e8a7db71e4e2ca887dbdd773d451277b5953ffab6b8be099b6d659a98fae6b9425962a6b835811f412cf162ad317b34196137337fc85c70a0cb26ca74159a8b7d4ce4b5846dd2ce56a15824b60736eb117e98db849bd9de3ac5929f299b954aac6924fb3eacb22ccd3effc1b8d3e80993867bb6c1337806d6b769a7c1e4ffd4a47d87a892cd2da17fc62e9979fedb79750e36b53b9e3aa170c5ccb3fd4e320a73eea206c1459217bba52b0347e4157695bfc3f5dea8ac4847317f35b61eb9665e29b96c1f79201e0a429f562f76d978272e0db84c19fcad7505c6b501954281342336b0bec4860d379ca5cf26effc1))))
(br 163
(br 152
(pk 6 23 0x6e0c075cd5f29f6de244c37beb6333b4e98586f3d92d35e9fe53a1c8980e9857e9733b4ec9728cde2c3520158a567fbea674685)
(pk 9 37 0x12e2c81908026fed60d7778bf635d3ea7c674155cb19757ce4f73ec6b31a137b8d769c6797a887aa566b7ba0a7bb2737fc0990b4f6c71bfc664f216b04cff2a0158a5fea8cdb729a44f80c5cae2c9c8fb46ff588cd3d1a53e8d729d2ea4f71f697796dbae7b9ba637b9a7ab2b8de235c6929c9e2afdba95e14a2ceb7d0af2f7a231bbfe1466b59b6870cd91f2fc84a6a88c66beadb55a36b2db0d2e6f433f461b7bdcd3b94e82b37c97664593a165cf07d826cdf38f63297f3e1d4f2fdfaeb9ff2e79f788c67ffd901674840d86960e90d87efe79e4075fcc66c8eedc4f84da6ae6d3bcf216ddefdb3cafc3aa64363c86561d3cfbd518676c42a9df2166fd2e695e8ea1f7e55cedf2cda621bf3cb4fdd2b0df0321699bd5f5459f3519b2a73dea868d53eec4dc669af533a3273c3b862cafcf7aa42bd29ca854573db2dc6eaa66a31f7e53e030273e4f2b93e7daed3b8e92c56fc3effdacaa3338d4cb6559f033aaf409a7d187d2e422c93cdeb11dc9c1f826c55e9bcea3304fe43e17aaff0698ec7da637b994dbe156f5f8dc1cd1d8a9c0cc6eea464e099a355fee506b6fdd0e520bbfd0a03966f8ebdca4336242c38a4b2ffad))
(br 152
(pk 4 10 0x14e0d46ebffaf4fd4ac1609abe9f)
(br 151
(pk 7 34 0xb174bcf6994f246bb6c5101d3df136f342c8584765972bae724b55b64272e064be0948a45e2a3769cabaf976dab98a47713f45565360b4d3090d5f61ba4b20b5d93b2d6a3ec276f4f9ac5527bd439e7c29ca3edf)
(br 101
(pk 0 0 0x0)
(br 141
(pk 4 7 0x1a8cc89d5ceac101c16bf)
(br 181
(pk 1 0 0x21)
(br 153
(pk 6 21 0x7e8bc27b2e3eea8fdd2d655f2dafca60b164e52f551fc19b73489d5cbf2db6fdcfd42949b8269f)
(br 180
(pk 8 29 0x716eb13ec2f09d505d44f1f72be511d2f70695b2485c7050dd4c068b2098fbaabf4adc668950794c16527521fa8872c00803920c277370633f725ebe438743a7dcb979921f7ee842acbb3aba7c33f5059fe420654a65d5884c0a73ec1826cd3de1c07057bc0701bdc3cc5ff96e577ec56a94c16dfaf0a72f5fb8c555cde2984a60b290365908dcaa51db12e6765ff9bc650cffc10bc55821dc16537190f630a067cb978b2e93a32ba9f7bdb608f0ee0fbd790abe9f6d9bd54adc62a6bf64cd98596c1219482ca64e02c41dd6f4fa771e41c1dfe62ccc9f54cb974c27ba194c16853653094c0dee53951bc3dc652c1d7b957ca764b4ca6c171bdc715bc4eb1ef3c1ec572a613abcebb573296882c5921157f8b9055b)
(pk 8 33 0x3254e1f0c965d2063ec6bb6c1627b2edb3903756fb0484a497346aa572eaf9d362984dca6c12a831a8aed1bf2ab9e6bd486fb658fbd761af167665d623219e16db29b04e9fe86726cbfcab7c9c66cb8fb1579059fdb632436f9af07ca219f0e8791dc5d1f73d45bfd9a2f83baa571a53e72fa94c9d0ec121b78f2f1166a98e330fdeeab1919b2e06d51f66e9f0b375be0b2a8309dbd0ec13a8a978aaae05ff8b8fe3489d6c588eb1ef7cb9fdee2f749499a0c6643559cbfd3e5b0b93186f2b7b94a7d09f5db6f875bc16870f0aa855cdc657788d4653ebb0fc594c2536083d7e5572fa93b96141f7559a52c105ac5ee2b82c8697d7a7cb6e50981082dfa17364df74077ab6c45a5dc8bb2e1321f92d8ba3efc87c862a725b33aa0fffca6c1cb)))))))))))
(br 102
(br 152
(br 94
(pk 6 29 0x535a94a75e8e9293defb1544b6bd0969888467ea9ec0f32f33f4aad6bb1bdd4071aefa111d35af4247cd37f1aefc7f970627e4f34658895ad08f203f988f3db5)
(br 40
(pk 7 26 0x12ab56212d46a8a7d32b555bdca554664e188bbd06f515687562a629deb948d86db891d4ad6992d6253a992bdee52a28c544ed52254509b92af5b9ce795e63b958642aa9f5923569a6529db701d7d43919ea2989695ac53b531a29cf47aff976ff0d)
(br 160
(pk 9 29 0x634635d4354d7aaaf33d82f378b9db2ad1d5a8bb9f37b645e3aeab735307cf54fd7d2afec53327d78c4db0d9203091ce721729cc5d6ad427b8bcb6d73163ab531bf558d0e32bbbccba32f665889a9f695ab5038de1bdd317fead79d85d47537a7db2458eafab7379b1bb18cb6f2db369dc9e29fdee958bea874f93d321159d14dddda06f99edb354039ebcc3c2c5bcb69f27888bd6129db19b19e5bf2db23a3ff1b6e66343e7abeaee2999798c4cd9619ee7bab7b3189df57940d13d7ecc798ca43e078b18b8cbec1ab1535e98be53ca7db26f555f5fb751d531cef2b52ebd72ad444bc9ef698ffea7d5a8cf17a3eac59f8c42c7ee31c6cf4070e77b0c206566dda37dddb1bde9f4c4c4dafa7a8372996d3e2f5e9eb922b54cc96b89fc68313d4344dac2e3799ec657da9fba555fb64a3)
(pk 8 30 0xcb8729c6ec33f6de45b4c0c0cafa489b9e93d12d8df56dd7d1093d17daa03ab5938d32ec2d34a6376321c49ea1d37b64fde348ecac86116b86261245a62626c0c3bdb1bea49718ff7f46fcb5aab4459b8bcb1178790b8695e79547c1bd501d86446a226d31a8ea1da32e12e351997b1955673e872cf5519f7cc2498931dddda7d42d77937a7a115fed7ee343cc6bbb1a31320b19998c75a60f520b8c8d80a317b16a7ade9960ccc67abf47ee5c373aa51abcf32c62ffc6fee54597b70ef79b8ca7194606a7d3d29d5f5d8785e33740d4f45c2337bd1d4e846d44b5a3f92bded9191d1a8bca5960f37bcdf8d3689157c1e466f08896de1c176b53))))
(br 160
(pk 9 29 0x263639d4164d25154b80b036cb2cb761a5c5663173aa218d23c6131a71ebbee329e7a718a7478b11a9853f1f880616f104efa2eefde8dfabd2231f00c4613458b753abef15eb0cbbbcca90e2e5047cabd24d81df023d4a6f11561a5c3e0991f6e487522beba49aa894da75490fa7d557b82c7c645935f4969d9b223708bcded6acb7f9da7b8134f3e8f31922315b4e9f486cb1cd4e8cdf5598ff64f9920cf71d555ee04d8b64837ee63136e38129c3a5b27dfc2494dd963aa7d4c1fc32ada88b29da2b57bd741ee9253a97df8a73b663219a7e9384d3cf5ca29dd49ecef3dff601c083f5a130266b898efab34fa1ba9b78624f4260f290ba5c956e6a3c071cd774ca2a4604cb5cd3b94b774ac45413536638e64be02ab5ed4f8d51136989b2d020b11e484d9eaed073459ed96be8d7749d5024f78c5fde84cb156990269409b78ff105e787a9904c45622a0b40afa7bed14bffc43d84cea4dcc627e7a9f4de7f1ea8104df55d193ea4da6527a5b94b24ea58ce1e351ea727)
(br 180
(br 155
(pk 7 19 0x118dfe423753f7ed5435cbbdf6fd99369815a58bfdafb7f959290ef041532ce7d1eca8937e6b09037d0a7813245ec5837cc8137206fcac85f9a17308f9a8f1cd777f8f76153e311d9738e317a9bf6d912453cd55db90ebe8a20d18966c6fb8b329afc4592ff4090938110de33d80d4dee64de97e4e64edc7b24b17a7)
(pk 9 34 0xb5409feaa09ae9fd7e54f285a64ace5a29e21031f151ffdb8b32f019ba50532a949c37b107553ff171d16e1cd9a0b6c8a23325b7d61f20da6bf01c2c6ee6e4ee3068e90d0287190778de5e6c95894b2c0dec07eea62484e81099415f54e2927d59a10ffdb89e4e323afd90c5502a609afaf729c85d44824c75f635ca5e783d6a4d2d85d7a3a28aa94d5cc91ea7b62c4289c49edeec595d4f4e669a83d8f6e4e9347ff79093dda0f0a762cb60b154635313bf69f72cc8768f0c5f5a8864e4fe7ec737b62c137fc087edcbde26ddb03e6f7385b705369d3eb1dc64b3f9938483d44956a59afbbb825072ddd8643470b7c1a5b17e68e40d6fc09c7e617588e94fd48a7599021e310ef173b2c6a027bfee18ede1c6dd3e2aa6f743afb7989219d383413c6879dfce47f28877aee39c1c667bc640c556a842e0d0dfcc0e31c192d8a245ac5ef0ce5ad5fe171dc70e9b35fb4ade7b161cc1e4ac687e7db70ccfa3753178d49a4258566e906448bcb6172df4e1ae1c291))
(pk 9 26 0x18d3cf72992814fa09a54269fc90b97f65b07b4de79ad6e728aad4d66dfb47c4aa62528948c68c91684a77a4b9a86ede58d68fd91aa250fa69924a522408b1a16b4b643e126f14d8a50b8eb6ef2bb5ddf04dc098be36194edb9ca81213735ad6fc16ce5b3beaa169714b4e84538110da9bd5b0e113ab4e95ba5ca03bcf1d47ca41e4d5e9037ee337f888713642457e4d4c6f3d5ae51a8ab8d7ac71bc448b5492dc541e12b5b466372aabc4aa3392fd83e9a31eb44b7a358514e3842508e8e666c26df37cfe4a5239b34662a070def4b12f09b04e040997108fafdef15049d25c263107962d65f90c09902f7e43e27bdb35244c66b04781890b013c92992ab8e4bf1d199742b4ea082e24c77882d56ff58866f5525347eaefb71f504c633189b3d1a94dbc335a0e9d4bf6b7fa044835ec294e12aeee3958ea3dec1e5b92e537898e0b3aa904b6eb16fde89412df5a07cbf7521120f29191fc2e955a09bd74ab200e2464bff78b79de2f155e86bbf98d5a0b7e9e5bf9a04f278c192a4b9b94b44a63a3847d5a4d10978267c1fbb1a9127))))
(br 94
(br 206
(br 160
(pk 8 24 0xe67693b0c14ec585911aeb4b4519da0c79078203e93a45c09e36f3636089c5976b8876888a94ec5a77d0417313aa0acc646ab2e29b166f609194e6093adc3e618e28160831172e0598257167133d97f824e1cc8983d216555e23a874b96ed8c1a9ea9cbeca74383407028c9b0677c67f54b2392a05b7b150c4ab31287447ca7cf6974ee4d876c58f27a626637641f96464fecfc8c106d6a94de2bd57346858a5754feb51146af43ea090d2ef1388a8196313b15e6599739da2c8434bd563c940c2ecb6c87e8126d8a27b898de3022b19a58a9eda8279f46558709b25b10f)
(br 180
(pk 8 25 0x102f38b2f2035b5496087d0a720f1083c5c75d2aa38d7d31e04a48126db763c1e8762b1a322ccb956c4e9252f335e6c6de81303413070c0f62da94129b8dd242d8c9c3fd58b259834e4b10f1c8b22f06da8599725e0432cd40b6ebbdf16ce4740fb1634595ac3841dec965394ccf9107c6b1fda29d8d7d72c5899c527d023bc2c752b7496e42172da041a873eaaec69484966f7a5de4736289f8c4594c2c7c62f5054fe6441965a9de68d)
(pk 9 35 0xd62162c45848369a156a1f52ab4c2dceb4adcd8b3de5a557e43b9fd0897346dc2b8fb7d16a852fc60f1a886592997e97571084fedc497e5619868d08d56a5f1a2f6dd9a7e8a8e60f032d518ed2a9c2ca5c889c112b65c94b2cd7961b7d8a421d256b2a9aefc4ade37bdebf4be592e3ac3213588879e4fd608b26f67e0f2cd7d08d6afd8b6a02efcde7eb0418941e22d36094dfb34e5d1a0911b5a97211f12c4b62cfde2e90fbceab21156c65b659ac0d6a5737f16a4f3ed309dbc4be586bf2f328105cc517ab5e42c9c42ca488e2bf422bcbb0cd906137ca2bb3f4a17b4495bc63a5c0d8a53b0c559a2ba506b9704b3047c9e67cde53468ae38e6edc38a129d8a59b0f8c67e695737ec387f63da2ab11710d2251f5cac3551398b5acb1cebb2b55d622cad59a81bd)))
(br 222
(br 160
(pk 8 21 0xcbf222b74fea96a466363c1e55ad05c44b23fed732c10582ad4a2ca0578af42b36360c095a98de7111658f07d88f3c4ce902c380fb4c102f8220b892b1160f290265a351bf64f8b26f6081e9596812a9c4556f8155bf635cfdcf852ad0782117080e112c98d97ed305fb8721c15b1a1a556fbc49a35ca62ccf44a79aa4656f6ab994d828df70ed2f111d58983e4596029a498cb9d767139eb6b82086103beaa7e324e0bc8a5d8ed5a9f2195adedae1738b1a60e183d0287e3)
(pk 9 26 0x5a8a756806fd268bc5b0f2c72cc99b8fadae1372c2b4a16433565d7f7e95482355b9b7d2b56b05b5ce16682e6331d1f597024ac0e090b94ab416b13ca16b17a978c6bf12a84b8ce9621347a4a63a11ae66dda1417a0902244213e4a097d42214d166fc4abd218b2abc3334862485d2b5047084a7a85125e5a60c98f6327a8b257308d4a63848704dae0b26a5cb106458f0b3f65bc82b4a34c3884d10af8cbe8594d47d6694d3d57c9c42bf5d4f90ce55a855042e95b8d30fedc412877b94b44854d207c8854ebd14479a6fedcaaa5b01c897e1fd19aade9f3f88a55e954445e7f2dafd7b6a553a05e7db1ac464755aab2d83d7ed68d0842494ab63f14321e1ded6971ad0f9607c0a08827cb59eea0ac2223982bcb0ef29d9a0daa271c302669bc593fa7c4e0dfabcc0796cdecd4ababf5e848ca054b8c6f911cb7d4f3e627068f3cfe06a4883b2c2b10429891392bcf8c3fa78bde6bf0821de97438b26f191381c13fd40ace1c579da8d62297792346f038611245cc736dd756a8179b2c3bdc632277d4e9968c62707ad502f35a4659bb1a3))
(br 214
(br 160
(pk 7 22 0x767c51195a80ef3768245d185424b2bf3790dd203166b4e39704ac455b792c1f5a327f4697a4d5691a46e34be0b2c9f2680e521dc95cad165ba56a973791abff2268e94d71ab705c4091538dc471d05d25bd73545967b1630f22cd726b6315a691d38e098e4fa33ebda6c67327)
(pk 9 29 0x7165417bab5626f6dd34a70fb8c95a1d196c032a1cc771a614adc4c1465582e32e8107934a55c8d6253bdc3e28b2de257818b90f0a7ecdbabdeb9401d35c64e139d4c9b72696d8f03378ab7d9679cd40a18aed603086590eebb4b807f2ed58a7c58d1b6ebd2703605697ec2bc081c3bccf38d3c45958d684edb9fb963aa5ce3272690cae06b4a05c4f70ef6c6877287d02538cb6eaf1209c8d0e6f0f90d5a9b6a1392e15018b81c4ee2b093e5900f1f47e8794e01eb4cfcad5788b574282de4febf03322b89d198d56e595a3841bced42caca866dcfaac7020301931e35b7c14f4af3f61d286b46123a0b9d556f3c757a0d2e8d0ae4d0795b7a597947d634b60fef91a1d51a2779159f79e002f691a9427268bc0ef30ae72cedc3e4a72f3595e2f2d8cfd72bdc9a03fecfdda42a87711c60411b3e2c92d62cd1ae2893ea7dcb1327b882547ea39a147b7d604f39616f073ce7f091cd5cc7e971aee4323bc3a634cb2d02cd1ccf752439fbc549fa9fed4cbf30cbdc0e66b1bb189d18e405a5c24b69f6d70ef7bd1a04e10ac3fd42901d1e34f19e98e635c469102f28d8df331b7d8ad05992b9956d707a5c949c2a9779635fa39f191))
(br 103
(pk 7 29 0xc5ac4954129d8201ed4fed12365bc90a357e8169b8ce225432b95a9a723d2480a32f2cb58a0ef121950751ab52b93494856c1d469c4bcb115c94072c5e21e0b091d74454573ae2aa5b4c2cb29d9b03c5921468aef38111a3a17f4a38ab474d32c2518bfec4d150627)
(br 198
(pk 8 26 0x17d16465e4862895e9852b7489b0ac33a854ae7ef1488175423be268f8570821dee53a8a23257cbdf89758df50e0c4bcc6a92f1790afab7e5f5c4ae4e10cd7191e59b166fd02ad1344e07192feabf67537398eae0d4580f2ce6b7c9b2fd022b9115538a082d7d69af4c7b28d72b877ad229ca21f035da1497272b28c504ea44fda6a1569f70652e5962ca7033abcd695db1a9f5d0adf82dfb438e3e5fa2c48957caf53e8d09ce243afa067515549232fa4e332ee535ab407b9d6111a9c8dc1)
(br 152
(pk 6 26 0x2388fbcf9aea232dbaf5746c8ba529db18d7f521f15e68c232e4bcc6e55731fd08b76a79b13f4b50c4cb216c8aa9a4170f017190faab1094b88d68167bddcb)
(br 156
(pk 7 19 0xd241756971d36f020b9649f4300fe562ae0bd95e24ba39a625ee0b9ccb298f98c2a37d33d5a72550e437492fee6a08ffeedbb1a9a0bc29ee03e05e4242cf34d225fef85912cba5907e6c9a26e344d7bd2e985821e88bdc1e1703807ab2ffc8af0e7bc498d5abcd8a1)
(pk 9 26 0x13e9d0d7069373e26d7e0584d558a9b22c8ed8a35d524573912c8ff6a6917eb18350fb72d49b82163221e5ade92e9f27cd2cdad5a45a992d4d779b058f0cb58bf634d76962d82f33a215faa4aaab41e26d6ea21284888b35cf8c556de1de7027b87ba6adc67eb7d2f3813dc5d8d3a53ed6359025554b6144483c9aae05d8b0ef3634650a2ca7ceac478b631cd75e67581134e9797e4d589b757bd25c549a4a16a093082c559ac68249a0b1572ed2b9d28cac4015be7f05cb2167de3dcebb58d03877ccae7152501dacae76fa05dadbb1e6bf240bcf2c89f53fb653bbdebd09b0d7b8eaad74e5b19c239bc9f58162b2c3f6a8cab3fb1aed5d6cab42edf178c8fe22ae72c90d8a0efb96de698c1e9dcfe815d7189a2eaabe847a67c32adb10bd31df832ed3df1a8c3b5cc863988d57a41147e64d5ff93630791e0858f18b235c16e5251d663269162b635fafac1b5472bcfd))))))))
(br 86
(br 214
(br 160
(pk 7 28 0xf3d6f152dd7ae22246973848a3df2dc18dd27568abe2f079343f0ea460a4ac172ae9bccad49e8be1c03584ea5bf95adf8de1a792c44ee3b2198c835da2f5fb656cf2b5469cac12689d624646ad4b66ead074341282ba475bc8dff)
(br 161
(pk 7 27 0x1be4a55c1def020f2acdde7256f8e85d62c68867bcf7897b29c6e172509fb9f225ead6c648f5568531db76f85d623afd865ef165996263da9028293a302889d77076f8ea30bab4b607105c5bf63a7b58531358ad46e63f98741dc4a341f8977c468d078c41a7eb17fe7685bb4e8ec1609fd99b487b8131665624a2ae5268654e0d8707e03978168171)
(pk 9 28 0xa494e5626f12acda7463db89fa9e88cdc4d139782e8d05c5119d105a7a7ea15289c8d2dc6aab29154bba837b94a2a388bbc46613ff8de8225dc4e9ee7163814b88ba5ddbe4e106b6e32bafd89518dc3e46ad6fc462051951d7ed8d5a9b7178e9d58b23454c80e7ea770e99ad88c525b4b82d291a6f55ac42eff31c750ea70180c5745693880e9e8cbc4663a63afdadca151293d688d408abdca4deff16314127a535903fe0ef398a9c8cf0b9566f4325c64cfb4db9bc2e1f1991a33c3f7bdc237894df1a3a558681de64e4960d234731bbd903ee8cd30fb4ea094e852343bab4d640a1a7a7efec2a1ea6f46bf1bbdd5a071568c666fb10f32e46b4d62063a3747e60cfe7a83aacd6c76a88364a15fb5dbde3a72273df92ddfe70ac502e238a061c480b97033324d05bceab4adbf021195124e194312da9b7fda7a7e856b5ee252f01d62c69c48dbd)))
(br 103
(pk 7 25 0x5c2e8c2a8e0f2d8bc6eb11901d6a945ae02f03827a88f5aaa7569c0389176d3a7d5d462332bf2acc679219d47bc0a5036ed7e79320f4711eb406a8b4c858b3d097c81d4e554f56a2da3919d55aff4684e545662d73ab4eaa46848f59de22c8e23a9d3efecaa0ba321c5840a5c101d8b2393d3d5c48135)
(br 206
(pk 9 27 0xce9dcaa0b0c5ec50681af2455a375a8b1121f263973deb6112f2ff656aad3ca5273ce2cbeffb057ab481dbbfe2dd5bc4c7618489dda7b5f8bdb255f231756c17932bd47175da58c73aeef30fd8d14e8e10548227ab3143d764b79d82b52ee1a26c2523e29b2f796c8efabcd05234454e3bfe3dc38a7f28c53b0453877378e0d287d8660deb4c259712f3cc769d1a142a2ee51e6fcbf52464e25d760ac14385d7ac5a1094848b151aa9c7a97d87b0561e2d0a104b74ef69c82da4b33178aed1cd19051de23fda1d772209c2d91461769a9c46c74b8babea9d0a1c3bd7f5422873a290acc672fdb163ae52109550bea3188e41ed60a2c274ba37b04d99415825e073ed08a830514e20ae8e88b2aa415dd7a274676efb73a6331d7e7b30ed261e08bcacd4909c1a54eaa3ac569dfb5a50ebf2b32fb78121de4c5ff71)
(pk 8 31 0x94a4b7079c9ad7a7926a361ab607058d0951edc472f0bdb7b10dc0e60bdd8687b42f3583474cd542444c146a1ca93a70d230607b5c4c538a4fa375d588ea32a262b69ce14f4620d235b73c81c4762afd740721088cd56d95f80ef34646b6e159e61d4e0b7024761f69ac74e55aaa12238b13ed4a5784afafd91a9c3a8d69d0e1e707b6c4c8abe44e12fd3042bf8285034ad3b89c25fb23f6ddc6622b11d69d8d79439fae2365d2d10ee4d7882c5f2e2a408e64e557f9accc2db0c9a28a9c0d373f646bd8a72a232717910d1975f8e64d05d57e9022997c109eb42206ff21e05c4d4c51188d1caf15538f55eafdfb1ca3429c8e2c817114f5a16d4e355a5561f23afce2ad7ef04d9ffb5))))
(pk 7 24 0x12ee4e28654ada2e515ce298caf97531367f9c7162362c188197871c614271f1c6c4d6291543316531721d2f5a4ac554e17bf42a377525c32755a8740b7c166faa5518b66fec511ae8dbe873166318e4df120a590a9fb1451ab2005205180ef611aba98c70d30ee27e87c56a5cca05be4e2689d66e5222b5621dc1645fe9f5eafcde8d))))))))),
(br 162
(br 98
(br 174
(br 156
(pk 8 25 0x15aaf12cd6531def874ec1f421be76f1cafaf05caf31dc6fa9150acb8157c572c859370ee15228935e133e214d2c5ac00cec242e2ab52ba7d6c2aba2f42966df60a7c1f79752dbc4c70eec3269adaf1bdd99a2dcec3e9f37a197485657bc6edf3161e838b2850ef385778594318b9dc09bc1a57b666395ffc7fa7c9d966e89585dbc5ef1d5f2b80d625bc10f9fde3e46f0ba196a06c2b4d96f1059160b9aef1d5f7187da717bf65760a770e2c75e126ee3bac38ee3ff43b64ff758e3832ad0d3e24fe6e7b10fb0417009fce3a143bcec17d9bc4590b2639fcf66b2a094d1b)
(br 106
(pk 9 32 0x12d542b6b53f8e95ca70dc39af1f89705e24d256daab10b0e2430c778706512fecc1554571a7636a304a1d2b25295a95edf3799c89b04e342cb3a93554b7a6231f3c5afeb8de43b693c161f552a6f812450f50b0ee329792542d7886a87c54de8606d75e257c7cae2a2cc05967b2a8583edac18712b1d8b4ec5cd602d0b044ada76e70094e428598afb29cecd336bcedb319fd818cd985f4f8c2967e57a510c2804aee512e993be318f8245c91e67695afb71372bb416f84c7092294ea895c1acb19c33645ed78e60f1d1ce5234d08195c4b1e35ef80c2cb72690dcac346698355f609acb6672760d652bb7c87e22b9d2b2bc723d5f6cca58f5582de27f61a760ca8463a176193cfed6f1c0cadf7edc6852169bc41eaada16f3e4d6bd82f79132781e3f1505c56e865ac094f398d383aeb5ec3193a1cccd57c4ef8d81b43186360caeaa3483c1b44c1adffe4ec069d96e9f35b1685af3ffc8bb3b6f20e03df37ea8d7dd6f0969a531e227749ac327b4dca0b7bd5622c3a35a9540cb604e4cedfc2595f870c9ba6f465ed99d41aabdeb52d9fc13c6da55031f04dd9b9a6c341dbef7b95e2036d5d87c542be70692d565b55eb)
(br 206
(br 188
(pk 5 16 0x7f82c457546ed336fc2588fbf65b5ddc63a432311c63)
(br 178
(pk 6 18 0xdef2eb6e7675a9ac162a0f8b3375575a1cc837edc6571b4574c862c89519e5fec302c3e6efdaee36a311c3896aa1)
(pk 9 29 0x2e8cd57d6576aeecb5f6a6a8e99512573bf499788be09f3a75a8a92b4d18548c5f1a5775adb98cb6984b653ef1de26d296bc6867acb134ffe360cd30653fff6e31b61c1844641daf0357ea25b72a9b3456764ef04151129a22a16654d805a7532bb5d8b647c1fc33e157d4d87c1adce010ee85541f03e2a0c360657ed0eed165fea6af0a8a9b596d8612aa861969c6380d280c7c36f7d44020d06b17535721a1d86e32155a4106e43af37abef10a617a5759fd76af9bd891431121b11e9a1c54ba422ada0d8dd3cba6d5b1281d50858f2b2c5547c09531d0fd5f7883b3691436d32d8a87d8687cb0182cdd0966cec3e0ddce0da0c256527ba4d24a6dcea6d5f6987cdc025b4ed574e439cb62b4ade2d3b4c361ae3ee3228a8eabc0da56ed7bdb2a0804b60b0f91b4ebbd31531d0e2e0ce9bf6e379255557047f08327b0db9c461b2293d482c73fd635f10abf744eec75e31ea9feb6036d1a2e9290c65400512a3b11f0198e4ac58088dfe7f5f6aa5b759bd7635ca6dcea6da6010da77a711ab8fe4a5757d3b1d0f86d762a226decd7bc5dac1710d55d8496c36f13587c594367)))
(br 236
(br 120
(pk 3 2 0x6fa7cd5d)
(br 66
(pk 8 24 0x3660c84ffe33fd1a576f824a45256526928bb2c4b6a07f885926b4ed9a5657aa41fc982543e27774240ef0c3ef15a911f55964db13d9906fde0aa1b2c65541e3fe636cc8994cd694aa3e29d896375bc27b340c1b57a14869d89704547577fe7cdab1ff0f4697bc3f79d3b95cbb3ef217279fe469a496e577296c2e4d2bd3e753a194ed3f5407fff889e544b96254ec54ae59276cbb50f978d776174df67ff378315e6baaf12ee987dc64d7288e7c4fa36d27c49753ef605fba899efaae34ee129f0f0c86b07d1a8dc6da129f7bc9ab53abb0191ab65737)
(pk 8 31 0x4fbb49f432991aa8b7d6a32795d3a6a98ecd2e397aae85934ab5f02f0437b8f86283be6ed99e3a9ff821cb5d60b7d44bbc637996537bc85fb1b82ffdc6afa34339a634c762cdf3e9406ae0852d517e14092ddc72682da75aaa2e50b9b518ab97e214f2dbe8389f83b4f95d824361818dcab77fc16956542a82e369db3d3128d7835303c07745e57b8e63465b30acdb13fc32211da94bdefff0c876dcebec75cc56e104d9917cdc690c83fba4682b670c5762bcb2b9ec6c9372d0cba74377f71c1466e595c86ab793f8f8242f6cc5daf5a96adaf121964251b5ac861a70cfe0c47e4f6799f78aa85ca8bbfe14d74dffe0ad3f8d9d8b69ddd8320583ff5aaec1ed91b)))
(pk 9 34 0x38e370fc861737a7d8e539ffa7234aa3e396a90964f62561818c8d0b9e4b54abb9fe6e62f0c46e1062bd6ee38f22bf0c194fa7128790711361b787e1a35bfca48a2a17cd09b623606369cf1d860fad0e10e84438ee0c3ed11bd5ee39b5b9c8d15fa729c8aeb15aa04a12d85c42869e4dcffc683c36cd37a1dd60cbb92b85aa17e9b29c6b5796fda0bd28a91b0d0ac5aa94e4516d1b5f1fe3783c35543cb0e3e0a9f87e904370a8a33f667fdee657b4e588fe59623658b78b3c586efe574f897ac86a67f8496e2a534ac7f379d835ffb0d6a6f5f670e58845ab5b0c187c2fe459759fe870f0340ea80d69f2dc62a1f520a632e7196d6aa867b3fca79f1b6ecc36bdd66d1b01e8c86e33114e7657f10a8170daed8862d3bc5fc68dee171c9a0ecdadcebec6f5d1d1929c36a66698aef2e9b96ffc00a1298940dad5474b628b0577d610c6f4f967fcf9fc4a590caeced0fa6277918e23cdc187c8d2d85d0f9665a1bc40555863fc34ce7f1655ee3a9b145c60469ac3b4796a6dce1ba9c493dadcdb5c23189b6f82b03294d4de5b8eeb99c5943b84ebe2c53bec67312ba63520c1433b3)))))
(br 182
(br 156
(pk 8 26 0xb1b4bfc59125b643385d63a9f40a158b1861deeeb266f956abec127d5a3608734dec971a655a46d8b2cc1624c360b356266ad888b3123afaaa30e10eb76ca823a9f0375a31a9f95e810d80ab42487cd536f2c5cc603bedbf6f259b0c59c280ec5b06a2afb64cbd65c61f07c4afaad06bf41f2b46f66552daf5e4241aad3fc6e1b061650cc5af7042cf342f0ee3951007591259257962eb0da0a2c9d5fe2f1101d6f696c3f665c595)
(br 106
(pk 9 35 0xa8485c07835961f049fcdeba6995eb66d532d3863fae993c48d165dc1dc361436d556463e0f6c38368fcce5b149774d5603c30d93cbe916cf682ff503cce4921c38f28bcb03416fe39a9cd602d3bed3695922c63d52bc8457ecc1dabe126b61a172439ed813f338eadb943eafbea1221437894de1b057adb872316f2c872a43b68373421c3eb9d7c583fad2fa06c3f469f75c54bb7db6ced82997e38e83791e17219da9e9d908043307384af37b7c1d6b6ddd4478313f5578b660b296183c9a4f6984b2cbd4895a57b6c648d74d62a7507e449a3636c3de47aab7d081bdf431bf756c2a07e846db35df3e0253bc31b5515219acb7071a60dbf34df4ec6d6599384af37a9c9ff20d9187efa8c95e6717ce610d5a64dac3698be1956cef3585dc6ebe08426d07f1f9c5642128dcaf23c4707278b5cc857ea708be8fae337b7c37fc07e69a68db36193408f1f6daacdeff37e764edad7a6f90a1c49e7559bd6b5a019b43baf55a1ea719fc39120e6d0e63f3e1123f236ab6ecdc7681b2c13fadcd62c74de36c132f6cad2a0deb)
(br 186
(pk 9 33 0x2b74436a0f68e8ca565a4876babe5642518c5164b2caf05b0d4d8d6c762cc585a484865b8bcb6c763b7891d93ed731916185fb08ee6362d1807578ee0b2dd65460b1c2b8b0cabd4de69ac86fea06d192b7edcab5f25d2a03969c15f66341dcca31bfd5cd904524fe7535a6178ebd1aee8d1c15ea3bed1d5aa30611ad3fe8631c248983c749af1d7afdad2590df1b58f68b2af2f4dc1f91ad2e968b7c882cd1d49cd16ac70635ddd6b4d36058658d2a478b533ea31ea30e5de62ca751468bb5a2bd43e95216184aa8f98231c63a63061758da53bc9ffde087c30819518d4db24acb2dac91600cac15dd8da8b5963a9a8f384edeb2a18f828458981954fd8ec9595524d253bc514c60185d7b825213695364595978efd87e3631f34a8c3b7c8d42d2090a0493d651d19463247b0d416d7520d445aedf16484176964a9b62c2a38b35ad55f05a9b595368d66bae764ed8b26303f2696dfb414478d98c5ebbc5866c4ad038ddd6598c71b03281fa385536874eea2df0f9257d)
(br 206
(pk 9 32 0x71d1dd1bad576f2eb8b2434f97a6d5686266e431161aa95e2ad95db386d968721d6c37eba0fa85092c70ef4f8232187cc43b2c4590f8dc44b61de8701ac69da9aa9c732c9b6d711c14ce684776652630dee87ea238e515a5665e3a1d3e375566b65fa3359c8c1ac6aee9f547ac0f8dd7da1ea2085ad57fc257a6d108a9787c6cddb15dc1e1bbfdbc6d550fd681aa8a1884b22ef76761646c6bbb0ef0de1c046d1c731cdb743e852fb1b4ac3bcaf9f51e2b72c3e98c62828b5cda22bec45cacc8cebe8cb086fbfe374ed31a2c8d86becda22313211a6c98cb5c512fa0219578e3b1d3f9a22c37d62b46dba1b11977e1458a856fb11f8831641668ac5c2a9e870de7628aeee9996443e175b8e0cd64318b4d3188aa481961f51b3afb0098f9a18ffe0c6eb63b788b2875f631cacac0b0631b8862402eb1647c2b4d83737a375997fe2329b288d23c08f1fbdcc1f5ba9b166d207738e2c96ffe87788dc45ef5780633fe56f100b4c187c868c593688b2da2afa1ca2a7da0ce399906bac30aee24fc29dee362cc5fd4311b43a0ab4aa2217ea1451d99b343a9b7c2468531d7d5a4fd5565a76b3)
(pk 8 27 0x8c360ac86bb9bd757d3fca835f9ed1d3787d76bbc2e1b2b47edd79b110aeaf43e1723582373054e2a2f868af66a18242f7771c0735938fd658b78cffe68d8896c5ed96f9b485515dc3e0f06977f5aec1b03ae8fd37f9234f26e466b2465de1b1bc345e236b5dae82b0f864dc335abb80e0df5a990b9a14f90978b942b5ad32b5626437b58b94e19cd5d80e067feb46cb635f5af5c7ed8c637c8fc88ad4743bc1ed3873ac541a5f50c5b872367)))))
(br 190
(br 54
(br 156
(pk 8 30 0x2c5bdd67f6cdef57c3e6721b3582d342929d4259b7bffd62bbcfeeb6cc1e6727ebe36758684ac869dd29fd626757dd60cc117d9304bcff66a7dd65447d1bdf788c686c5c54b26098d378196d7aaa2f843e6b0f5569fbaf7b34d78d81efe37aebfd9b625d679d8369da1596eb0b2942ca196eec2c81b664333676072aac41aeb558b2bd569fc299dad849b8ba56a77255501c186c6f1f5592b12173d9a1577e69fc556270bdebb41c592a8bb2cdf435441a2f87)
(br 86
(pk 9 36 0x35d375d17ce178b0c070a4f7bdd2a0b05be03096b4ac543f2acee588ff91bc3c36bd032debad967eaf8dc8c5fb13857783556b5d70dd2c3786d586eab75c96ae6bd5694ebbd8a0f2f03f17b0c18e71b8421af1619187792d778c80f4dca39d1363c5dd9c527aac333b80ea81a37f780d42243841b0cd6f78ab4db27736f3643d5d5deab4ee39c6ef7b1442643c0fcdeaa66b4ad1962bde36dfff07eb050ffaca8555b7dd29dd5cde55ad35b5d9740e66d5f1b3fe1ee52d95f327bd0705b0d62546b1f06aca3fdaf6f808cd55df587fd69917c9edb6faeb15567f8da0e66ec9fe015ef5d80e3fca893d11e59b3600a0387c362a83aedef6ca56bf2087cffd518ead5b01b054e06f58b8016085c2f0bc160d28480cdde225c32b55ce854ade22f72b0eca4f6f8fd42f7ffb4d565b5d80e1f468857436c107b4d76df6293bec91aad871b2460f036f496f618482aa01995d559dd5637ad8974c4b5500a55f7ff9ef2dbca35761f43)
(br 186
(pk 8 28 0x2c95af24686b16e95ed9619d42f29212096fb2b2bc313cda0e17a780699139a1492a23b2826be03aa6f9135b1281e99759ad31cc7ef9236343687fccdeb06ef401e6892da76797e80ea893b4f5d0a56d1a5388562aa78e94bcafd69b85bff91a9dbcaec36127f01d0c3ce353b03dfa1f8bd0514c35a6796f66d8a3cceda65787346a9d9a4fa5637fe79b1758b8fd0323446d68f92b161b1cd10b37fc2bfb335ff3b29074c86668b92b7ede55f595e2436354c31d4d1992ae29da421374f3c47c6f9f3fd5e01ff82da2c357cb6292ad079fc7e9b87d1a0c86d55b2533840731f357deb6b)
(br 206
(br 46
(pk 8 19 0x62a4ed63741ebcb75583c6faa4f0df82b660aa96c7e22d830a21791258bc8f9777a2307b1e870927c7eb42109ff01d50fa772b0cab5e442adc1306e87c5cba5b93e9e0f7955090fa1d0c2c3827bcde03fe00520fe5fa5d5b0782e57c1cf8c51909fff1cb1797f10157432becedef069b86e0f75cfd0fd0717a7c7c425cc2f4f1e6c6ec32175df58fe3221eb035d09278d98a9f436b)
(pk 9 26 0x87dfa652949deb4d3c1594aa542be3fe06c3aecad1b1610df23348d5a5b17bcffb1a57850ef06cce465306f590f770de16f175c7d2b2105b4c9597b7cb6f79bd5fff18f823af7a95fac3bc4fbb962baaf8788b21850bd5a030f1f2ecfb59540f3590e52eb80831648f0c031505fc848e70d3ffae7fd50b29ebb0ef5dcce1f0b29f608da1d0cff14c1fb582c0152b0f8b9b0d776fb1a57333b087feeb56b071efa80c011bdd7bc06af3caea11730af0618990877b679a01808550106014a6d9ab833abdb34efcd0ef5a48b5b006ec33dd2f1fede8605c12d6aaf11655a339b8090c9946ea60f5d86a8f1e4571738353bf359d8d7bcc9e704afbdf3b4282e7c17bc6eeb9efa6cce6b1ae655dc335821d83533358a2cbfd5677612be0f60bf6f1d867f80b1e21374ac2eb2aa83577d62b5ac0b10b5acaae74eec25955ee52b61cb2a904a47887e285002baf0459551f82918c1a10e546e7fab4bd31a8221bb613206808b20c652fd))
(pk 8 31 0x193586b5d99458abc817d285536af90d162f5e90b9453c10b8050014593390eb4341be0fbc030d7bccf86191898f7e083c3e872d706e3e242c402bba2d82d644c77837d609151beb40e5694d3b7bc673729d77609e42e072b4b2faed706e537fe5246f6b06fac898de2dcebfeebb285914fff5f0b5c359b8a190901cb6f7bff4c6ff910cb775ef01d0ef1c85ad0b23eebaa334cfe6e6fa9e47a1a005c52353b3ac6c3bd0e3099a1659a87baf2bbe3c6b2988eb48d0b83bd98b127b4d5a6e03096f4ec433e430d8b21775803335ac33381f83236e90a76d32184ff8855a543cffa029e433ff74f2fe2359c22ff61a07399c1daed986fb1791f3fdc27fa78c1b12d8490c9e1fdd80e305bc6c5040ebeb2f5b58a713d6d5ab10375b1e68b5d5a8962af)))))
(br 62
(pk 8 23 0x197f8de0fe3e6e468a85d5a592771930eb4a158b5d96d3f6b2b15a3e9d90aacfe366b063dbd1395a0e39dd7384379af051bcb2f1c6f620d244cca142fb2b328556af54a372341a82ffbf495ac6379c21f1a4ad9f36ec42cc147ebf96c95ff8dc654e2cc03e2cc721818e93c039b96d0eff710ad41c19fe841e7080efd338be3abb834864646b157687cb2bd5b0e2cb361f8a918fdc551edb0c4c075d83474b18ad10ed99c4951ec5232bbfcc50fcced9c15d70b2b1e4990dd6c43b3b15308e91da14b306aec07710b73ffc96db2c3083c3e0396d0e8607cec7e834b1b2dc21fbb6bb9fcd)
(br 70
(pk 8 30 0x3ae0578a6576f2daedf2ea9fa56bd092ef92d97c2e1b12f580e031bbacc771326b42c8d54c72132c2b8779c19ac0f2f512dd3fac5072fb8dfd67ea3cdc03c8ad309c27565b7909ac5c87bb4ec37f2043741a7612a3d966e6fff06fad06427f35bfc6c10c142b3203cd66f1b6fa7763c6eaa175df58c537758c9377156bc43f5d95a2e63a8f19eb871f21a21c6131dfb4ac55763a176986c647165f5a8f4edb303e6833fe01dc5b351e70ab4b2bb87083f198296c31371375db3feaa2c9c4cd1f4ed51430df53f23d917bdea890735ef7a132ebff0f8d6ba3afef21b20a6eb188625377fba4b695ab4598353f01df4cd639968ccd172bd4e1373ba9dffcae7f75c74075d9e4c8945c5cd510f81bd510470ffa9c65a9c6caf349968d)
(br 24
(pk 0 0 0x0)
(br 178
(pk 0 0 0x0)
(br 184
(pk 7 19 0x321bba0ffdfa7ff91166e2bf6c5d05d6be5a6951a378f918d0c1a6fb061f2cfe9f1656e69d82e105652ae598e4631c182f823ae6f7a3fc1aaa16b4ff1648cdef239a1d51436d95f6115aa8e0b7c5eb124856b1418372c26eef4f8b28700dcb7906376fa0e8716547ac665a1d0c15adcc46e101ca53bcd)
(br 186
(pk 7 21 0xbd7aff4221cd3ff7cb58723256795441a322f5d0fffde387d0e460cc9c53c8f3fecda0eafb0d2b161f46b35e4cae94d1f5bebb01c30b250e79349631beee0d23629b81e70f59fe86056af)
(br 117
(pk 5 14 0x20a34b1a17082570786ffd7a23456b4b195b6a3a43)
(br 112
(pk 5 15 0x83f5cd636bbd47878373b01b8996075d8e2ae174fb1abb83551)
(pk 9 26 0x4ef5a36f7aab16c906e0ed96367c5e0b51e8143f1741e121bc50f4752b16b821e66b5b2f7975c2493660fa579a40f8fa13db24918998a0fcd34789fc1839b21f9fa731753b34a34d92f849c6ff8fd5847ebfd88372c38a57ff86e0a1a437be2fa1843681551637fd62bb8be2d74146eb1862d6a765b9f095afc50347d5eaad594c716e36c69fb4f8611fff974a9ff0706fc562e227ffc20b74308e71956e29b8626a3c07cd1bcf7a563d8d5d7f5bc96708bebbc6fd90f6c4695ea468215ab853b806d6128d698e75de5d32178fd2abe60d6ff8c79c2376f6c8028781cf63e45e1dd5a3e1bef8de07012d4ab9b7d6833de843bb643eab0fcea0f1b07eb5872c487370d6c900a172cc00b9b21992a46fbe9929bc50561b96cdeff2f8c5d91b8c2eb8ffad551730783576e10dc0f9a5dc9e3aba348696f234b1bae34dd74abbfec6aec366cb358d8717cad63402ebbde4f6f91abb8e747d1a47576e1002e295a864620e587f43f17c18caf06ac2f107b958b6f01b13f6cbf5bdbffe60a31820c7c068d21e5a76589bfc88d9f1adfc32bb6fb3407797292415a406de57233701bcce5d8b35fa7f1faebff86cbbcec5f21a7d4795c8c1b928753))))))))))
(br 152
(pk 7 38 0x5b7f36ab5778c49208b9d18d0a53a77b6c8cdef229d558b17c158775f575e5ac81a464efef95a375db39623f22d774841520afb69b049e348c56e683b4e32fb4477788e7732e904065bed075b9a9ccb8d1f476991a45f099da8f0245e47978d53ff1fbf514e1c609bb64a57653d896198c08ac5ef37b0bd83756d8444b2c56ccb1676d7)
(br 206
(br 70
(br 170
(pk 8 29 0xbb0fc408c95d8635a37280142c46a7fef39ffe6e842b77473974b60ffca69dd8f1a58d5d8887963070922a9e17d9a46398bd7633be12e9ac4757624cd1f01e76d880d6c759fbcf9aa899aa61f03c48d28381f765df2399b821c5ff94cbb9a6685aec91e2e794ac3e4f7bc5f7b4737bc7e178c88a3589c4b18d200e3475fc13ffc3f1a5beb117c3d8d00bcf8810b1607fd47aedbe71cd1b1ad9a3596c2f740fff1a502768d9fc96de0dcb67100362dfda4f0db4f773b50c61b7d07376280f371dcd0fcb19be36f6335bcc6b37fd5f1a446d3c594cf6c31ece90d7a195f42e9dd764322252bb0d771a4867b0faec4845fe6e5900f29e2caedf4ee2491e69023ec7aecbb373165f0ca7aa863512c607b89ff8deb)
(br 172
(pk 8 30 0x1d00462cd6494ee6d6cc3b8345ee5569caa6aa768bddff3fdbd7629b17e429ff9108fb53c6d3c99256faa8d2221dc3f5685c2fa9c08fff227c08d80fb5bfc5f2db94c74ad02a6bb4eeafaa90b17d603a80a3f62639b48993dec31617688faedd6455a084a91927fcde5905908bfbdb5ed92d9bdca060fa567bad2157d86aa718708a1c84de568b2f6068607e1fc4c7366fa0db78772362d8f553fa776fa63060175c0be3f8137dd4acbbfb21f8c69b1ec3877f9ad08346fbb08c187cfe8656a1c2edf5db164421698affb9586ad4eeaa7fa53fc8bce1f14cab030e18eccc846313287f21bf4d861f569af220be3cb21892ad883992105b66c372abec5b8d7d51e2f9fe62f38353baec0d8f03e05d723ebcd)
(pk 9 28 0x60f79cfe79c1f12bb489647f813266881cd4bfe62c1fd658dd9fecd3780efb4de6fe41e86dcd5a45b0ec5562078b9b229b7d681ae2c3ed8717d321925aee871ccd61f831a5ef5d83f4eebb22a3c35c44e86444b27121f640f1a50284b166e2c11536193c3f4efd63603b4a3af2c58311be318b1943a50ee85b9d6954577598b6ad4ee3aba2faaac4da6f165fe710357d43e6e2884de0c64f3656d5442fec503b2c82e2cbdad21f430149424ba695b2d3b9630b916e9ff0fb0cff22250d9c1735c6d1ad06b0e1c2a0237807dbff8d335637607bfe0bfff9a01ba3348b5e2f0bf9175af17b6424debd5e4cb2cbb0211c30fbc576c68fe1b8b3c8ab684af5149698bbb2027f048b9bc76832f01b4d133a6b5862b4185815e58948ff99a3ef383cd7ab454a50d76d60ec15510cbfb7c258abb6ca05ec0f892b40fb1594642489800a5f291cffc504be42c780604f6f3aa27f0e67f63de74ee1dcdfe4f38bef25e0cbaf3fb335e4893c33961b41c3aecdc7f83cc9ec4bbb4ee2fbcfd6064c5fed9cd3d8e894dc66891d05df40be94eeba211f2ca3)))
(br 178
(pk 0 0 0x0)
(br 86
(pk 8 28 0x17736d0a555a568b92bde56edc085faa6d87109d26ead43b9e083bf17fc3061e04412d2de0c3ec0e6a30dce36460ee05b23718df4ffc695a2f33765efb13fc6fe44a084cffb1a873b5b4ada417921c5c814a3dfdb6231c116b86882e6a0417f22d76355404ff0cc092e2c28854ff5d07e6d870fc2d563ad78ab055f5a5b2bb9b46d070676848fad42bef810487a3a21e04c83462c5df487669bd8b2317036c58d5336dfa3486418e0dbc005dbff3fc45193c3302a63fcce2879cfd8f0f5d71a41abebb37205e565427108c8853460c8142b2abf7d11a061d54812311853f78ba881f1a4443bb1a8766bf41fa890d8a0d2321e04408dffe9c465f4a7da82805829dd5f1b6a88485fb555d718991552e34bd74ec58a61abbeb)
(br 170
(pk 8 27 0x3be09c7fde38a7b095585c3ecd04aac759a360b806845f0ce086d690766e7608a8eb4ea46687f8b053160234ff9775a4f64ab7021fe52e5550b9917caafdc53d87cbc06c1e85e71a47605fcc32b9c4a66333464333186ec58281097bc74a5af5f48b789fa98c03fe2210979ad3bb5e12012073444dcbb54c15f43fd38ff6ce2b89547c2c34ffe3f4fe346b7fa987fd87058b3d95c5e398d237335fa2bcc6d38e96ca8aee0f227620ae0a99ff8d8386e5b1d17bde2aa894d6a174086eec06173956c91ebb87ef10fad4367f8958ef816df17d0b60ac56ac34f83eec84df2d72c331b1a0fccb17acff14b0c44c5d55887ccae97764bb8f0f66574e8ae75798c1fbb5a85e6e59)
(pk 9 26 0x1c6fd8b8af98c75f195140991b928772eeaf38804afb1c638a4d89a103bbb9ac5d6838307f4e079db02813dddd3195ec58d8ed0dc0a77ba0127d0ced104c539884be51e62829517e9c47156e9c63b738ee3ac5f81e3b49fb69cd6ad718b23ad90fe341b31418eaacfe1206c87fd7604d3d3832247cb1bd2fa1f252225636da2fa878c7fcf8b2860e1f41ad4fe2242656c258380c7f1a5f44fbf4f8516cd718d8b35a21336cac1e58505966b1aeb3595bb19a1ec6bac5962c0fa110c099aa3c5fe543b92ab99b562652292cb946e63a982a03c1321dc694145f5dd76b494d7d0fab9804c55df5902b17b30402536f98b5f502842e7b0fdd2b44294dcbb5d2be62c7d5ad372a146dc13229ab50cb2002909936a0edf0c8fc313632a8f56b64ba3ebb16562eb29a6320e6271cd10d0243a757)))))
(br 178
(pk 0 0 0x0)
(br 214
(br 172
(pk 3 5 0xcd36bb4eb8117d8b)
(br 86
(pk 9 24 0x6f2b6c58d54556bab50a497b6044a072eb7cdb0e0dc4a5657b05e39d5be538aa045ebad7ad7c9e46e4ab79a8eb41ed95dea88d20da88d2fab64898bc36eb992ef0dda58f5880e1a8df705bdfa37da866e869c242bbe834744665b5be60bc74095ebec36458d31bbeb646e66efa9c7091bc706f359cdb0698b6fc6ff830341fade645edf6cb97fc6fc6aecff5d8bf6c075d3fc4adfe4193b0e21f05a6f2b49ad0762cde43edc0902da2e0581600a0518c1a3047db5bb6191f05d6cd1b481e5bb08c16fa898d19be99a672f9773b8df0674061a0de9c0fc5f58ed153fefa56b686f62768b903568cdb3a5f74ebec478b1448110f7d327fcac3e7f8d9fe75414143d06cd20d2fb9a7083736b6c5e20d897731118ccaee370f4da2f0686ca2a7095a507a551934da063a0d69d8b5f628f5851d11fb0aed86c6e65befd0e97d474fcf16d9293455a21b5791)
(pk 8 28 0x27dff5f13f2507ad5be5b5d8e8dd3b8d2ad05ea2eb17d050df1b111a7fc5f3fcc87c6f027fa18b20c80c7ea09b7c4b77294efdb8c1b75af96374ff431b40e0fabe590e8ccee1ddfc11b99c5441b1da501dc8f0ae7c106030dbacdaea37164a498e2a2c7220f97ec20cdf5613f71601fc19f3a8d95abbb1a03f58b2370911d3862c69616b2db65d6828e961815945f4633acd6f67fa7ed25f45488049ae59d3c596116502349b9a6b088916a737c2259588650568e0aeb35a6c68bfdb3b)))
(pk 9 25 0x1b48c2b0dff5dc8129cadbb0e43d883178a75b0035390918ef0e2e0bddb1a038cd29cd6d38c519030ec69921ed42199a65751aad76bbb1ab101dbc5d06db38a56ab26a1d625bf223c300e1c814644dce5690b0d1da4230cbc83ed5a4af69d8b121136467343378b9b0e66f90910918a8b161ccdff0071a43da418077717d8d6380e2061d8d322b419088b6f941b94ec11780e0cb6da40f906c6e538935966d8f6879bba9d9c7d737177d07795a2301cce339a194d61977512b488e8d96d3b84b160deb10887ad388d222ffd3bf5543b425626e8753a5661ab563693b40432a8aec07eb00c07593b50cf244348320c3bc1781189c2232f951f222d0c53dde5471a75b1cc6e9b7c47b4cffe635aca1c655f408d171b4b6d0b167903ffcd9b13c868b6d943119888c5c235a4085c6e56995dac5bcbee0832eb60b0d1f4b98c58a18980e18c14e1bbf343fcc90bdf779bfb26f7ea5))))))))
(br 143
(br 123
(br 159
(pk 6 12 0x2384515a7e71d550887aed747cbc2366988e8acb3a86c453c3a0c69df5556c871dcd3eb)
(br 166
(pk 9 33 0xd9364ae944b3eb5f21e9d23b5147cc83eade32eccb66da9fde62269e688f83b977b5ba1d5ca65755ccced9acf6da519a667c41f078cbb55bceed3fb45c69f798049fa6545f6c15a402db078a0976acb07a14c99e052e8c83fe75a96a492ae983f47b6b907cd0be9e8522a7ce8cbf3d618ec65247804af668e769c6a08f6cc3b67f181831a7c3a9a3a8ee4c62fb0f72ccb14f29e5713de78d6aba791fd20f5e7ce55e68f6cbf307da659eaf62b359cf3988ba57b15ac87a3382010635730eed3388d40fae2fb2bd61c11a97db654cb283e5752b97aef2d8d7aa0af7bcd1f4159131ce2fbfd76d331c6adb2bb1ef3892ed66b2fac3de08affdd1e27ff676990f475b6e31ea609251432eb22c2996f28faa3c8afa8638072d47b1e5dbd83c2b75b635ed1ed9ccbd38f51ef8ed2360f8f69a455d36c6a115935b69f07c23d926920da568837b196789fcb6a57d13c10d6b99828a5a8318ee54728d82db64507ab9877047b1e676cda35a60915fc22637a715f2a450799da76cc03c61347387755834964af6d9b6ddac7915a2304ea7f5896aa38d982d4c323e4adb42805a70cbd91)
(pk 9 33 0xae35c1deba1d6ba63f729288a0c53cb291a6063f2972ad2b33ced305197af8acd17cea779d7ff2c603b7322b6b9daaf3515d482c5d9e75c2b4ef5d51758be8fa39d6e6bb5d438c9aa764a75d66dae313affe57d841172c9e524a57f731ae8b15a659d7c503dce534c65700b16b49575bfc3b3b23acfc91d7c717701f4d748e570c6f20ac3bf6355f663adcdb5c627b07ae5da415a8f76b14ae68e4a15c95f53e574ef6c57dd4ae877922acf0f8d48e4ae20d4ce320c6e579dd22245b240ce2ed56baf9acb0ee007cd19338e71cfce276db629d706b3db39b6a658d9fca99675c6b9bd665a93df76450548f92d51ccb668758a0c6750359e0f1b79229fc45da3e0fc3256e88b3ae76a9a7d73dbdecd01ce9a6cec91a6ebe707837e39a618c3b9a7d2ff326b5ca1d4d03fd3eb176cff25229aa5545b6cf39111621dec208f6cec52ab501c3be580dbde5dde31ddd86fb49d9678dab554075de528711fa954443ec91eaed36f1dbfd67b4d3b1374514011a966b3cdb45115c592e90f9483f30b)))
(br 120
(br 174
(pk 7 32 0x68a2a109594b3115bc71a9d5ca4d6e7058ab4e35c7b5d1a8a834af4f8094c63e5abe38feca8cecd3a76a7253ebc6571c23ad3b2cf6324a354f95f4c57d2c2b6623abe4fabe3e6f05a76e3688a8955f2422dc4e164e081fd36d)
(br 182
(pk 7 21 0x2dcb18699d3e98e5543011d57d3e0676e980cf536a5613ea92b6d1b47c16cb23a9c9fba5529dbc5337908416d71ea4580712670fb2c753ee23b47a9f31d05191dc11c4be3cc0ed8c1ebb8350abe9bd3e87c753e12708c5b5df5db)
(pk 9 35 0xf3964d215569b66575f46984123877e0e5ad57d2baae4b665436b041f92f13898ed3b661857d5492f082e0e5a93c58203bcd778be315f52b6cd5e1565705e57d552ba7ded324dcf5a475536ab21d5695d662ccaeed2b2db2206ec2715a4b323afa224af661b48557247c1055edb9de291517af5793f9e4883e97b5c22f26f69f18165717d2271584af31def4f9bd5aaa4ba6424d3ab6d83fb16d5a2f1ec2dfb3a93614339b48b29c962bc5653891d6131db629852b26da10ef379675136cf51e2edc9faa7605b2c36caacae379afa9db6657cd15c3bc93661f388d72bc8fb5c7a9963739eb82598af5371da41587b6766b07b4e132ca75107c36f1fa80db6c70cf3394dbcd4798591d916572dc84da5653b6da1582490d48b0eb97525f53eae118a76db69a9c45890adcb2ae33692bcad2bea14ae65d511545f56d76cc4926c9d83b29da7212bc18766850823a4589b0960cc61482becb3c12b4a54d94da39212df03389b484ce2f4fa3af922d0a29c890b572d3ee35f53b01)))
(br 111
(pk 9 26 0x949df982fcb141afa967e693b66995a4323b8a6cdbc2256f8e8e763fae0e994050ce64bbe7639aec69ddbcde129c8b2cff1629e58acd814da3a9e337ccde6a4ec2f57bf86102c851442b3c6b4ae51908a86aab5b642de136dd035da10dd3687e17c1dbe2f8ef5dd617de122e09a62114e299cb019779a1f9ac3b858cf2293c869f6d99aa75958b255d3c722a137cec4a451d791ae0bf6579b6fa6f997b69f749b574ced981b9452e227c1d6928a6a84f8d244b8a2b95e20332843fbda1a2f8f56db4e356cc6911493784c959e078b0de1aba29f6463d44cb3213f6ca58922def8e65e1bb1d0849a061adb12212293e7fc83d5455f2693d5a16c37caadb255dd9fb123a7f3398b24f5a38d352cf9a71608127487aeab447b1e2cf3a73049b53c0b472ec1443fd01b14843df1326b4c11c7345f29ddab3ce3d9b24da6a769a4526453b61dcb1da5f5d0ebae33c3d4faad054f1945049968b7845d21e5a7c75bfe4676595a8e3a9d8ce67af5eb1b)
(br 100
(pk 3 4 0x2f0f5d838b56f26d)
(br 105
(pk 7 31 0x2a2cb4725b8c3d2b8e88575b8eee58c25a2db386f0aac3f068c2a8bd84fb6d82a3c3d42a0af6a8ad58f1b0ac4a06db2bef8d1cbc581ea7d1cd4ebbea7679aef670f6c7b3924cb0388ec1544cede37def2b87aab0d8c406f7d65d8563d9ab647b4b379ef2588929bc8ace75e3c0d03825c1473da3e82b1a9c24594c44c742e5a77da03b3c691cc3b74a7)
(br 95
(pk 5 14 0x2bcbf03ebc8f42b16afa76450aa12dc952b31db66d)
(br 165
(pk 5 12 0x6d947eb08fd78eca453039779788acf2bcfe0f)
(br 170
(pk 6 20 0x701e4e994cd6db1b5522b1639b8b246a22c59092c6791555b7beb28aede2bbf8f3eb629bcd6db473ac073f8a81fa9acac5b7c84ffa78253bb4c5faacf)
(pk 9 39 0x1084f568fc4fc3d729b77612aa52d9b166d05ba4bc3b2428e532b819d700f04ab1f7bc8a030e094c024513cc17beb95568544b1e558ee31bbde121368548f7840ca5a6712dc9a75c14287a9f424da4239c8a3d58f62ad7ac27a39a4071b115fc0388e57649ec740d8f62bcd6a55761a2be74eb819084aab6603a3b161d5331db657df1ccabcd01a9d6f9b53e84909151c7ab6c6d6acdcb2f08308011e54af3b8202f958f21acf47bc3d729d0a3d893a909b47521df27d147b1f8d95c629dfaa8f0680ecd00efe39f181f456708299edf7eca60d0d99cfe3a0766b8d92575e16f003f6a3aeca60d669fc35573d9836a960d80e98cb35d8659151c7386cb7296b265e2af098bc6570f7ac47bb178e82bc13aff6579d6026700ecbcd0ae36b2c0fd6a6fa94eb3cf7e708af136ba40c86f0bde1e0128e8a36d142795b82c5a2ef81c6de0a2c187346f6f87ea63ae379223bdf5bea07526e09662f8491c558a4529d923657553699cffd73a0c57bd578236853888f5cdb0d9d4e2220399d15be22b783792fadd95f7d)))))))))
(br 137
(br 123
(br 166
(pk 9 29 0x60b4437a52adeb3d0a5b87707892fab1ed993d6cbace03afb4e3506d0bd21915aa798a9d063f901c28ce823ad3ab996eafb0c1d823d9a8caa850db057404b3c8f4c2aea1fdc1668352a157466251f0cd3c855740abbc74027557d48af07eab6d825b47067578d2ff379506ad223cb7ec020ee8ef783d560a8fda83ad36d9195729e70f8daac1ef7bf70e6dfd4662d365fd76c7a1534f3c6304a9a2570923c941cfec7a82e92dde8cb14c6d0ee36da144934fe3d5e75a8cc742d1518e872bc1393960544b3f1a8f18bce094b03fcdd706a173443e6e190ebdc15d336a8a6bd3346d86b4b057729269cb0e3e2587fbd677498edb5ddf509275b36d75506974c54db0569429900401ed1ea8e13c37dabb3796ca5e71df28a230a7a6193533fe96192bd914feb514d3cae2be14a429e5f1c5bed73c73d4492cae50ce649e0d2d0f4ae41c36745bf9e691)
(pk 9 37 0x2297da2e694eed01e09fd8f2511489ec73db728e2b5d46e34add26dc2a76f7315f68a32574b8d2b292df8eb080de5de8774395efdb8d0abea7695b9444ea41d295c9a316cf4c3e19439ca2520f7a6591d322ce5d7847a53b5d8cc1245db4ad743b821d1f78e8523a3c932ccb23fe08edf9394530ea2e988be38a63e15b08128abd3fbb436ba473ca54ec44acb73ed99623fe57f321cd40f9295eb81ae99d2d9d495ca6491a632d98e4a5399ca801cb2271897922e188a796bc548be76789a1374db634b146c4d39b1e0dbf9960fb5649a7c6228e61f2d07d481b0a32c6ecf4ecb60ff1b069501c1b8d0a1f4a59e8e22963115135aa77761cf5eba1522b6611706d25248f0faed0ab3dc69d8b4b64764aca6a00e0c678d4cbc78be454ed0a88f7bc1be5bc0d8969ba55f2da1c5a9d87c1f4d5e9293c45d77155))
(br 115
(br 103
(pk 7 24 0x1b64b31e095e16986d765b25aea280cd7fa25bfa9418ca8b37fcbc3679a2e563dc6f7a56df09155dae8e6a0aa27681d9c2f0a589f110b45be5312bb2ef4cea1eb6688f0637fbc4a515824d31dc4ff2907b1dbc41207ad0ce96df5d0f80eae17c2fe5a76c7d59b66dbb43ebb188cf17d2a153b228d4ce6f88f97784d15b2b94fe4092baf)
(br 89
(pk 9 25 0x5b34d295f4252d78e512a9c891427e5b465e1ad0c8319e8212d48f41840e43b886c8e5529d8b03bee58329e32feaa775d784214f67e398f4ebb393629c7bcb3a55572f08553aa77a287015e1031d1244f53a28910b4cf6ff6bc95785540f55baee32291d48ce694ec73b3c5b5e8a6b7044b2195965e12f08955b2977cad3d0286906571d07323138f19c731a719459e9704cbfff25681acf5dab98275e099d95aea422ba509797c98edfe13fe52ba7644bc206323ef1088ab56d13114ad1d44a288b54859c6ad988bb6d7df4530a27e992cffbc28285683213a89b455eb5e8c67fca4b872f091bc4850e56c146a851152dd2c104e9af78c3880f961dc91e296beb4ad1eaa8cea0a56e56bffd764483bae13f670f5af505c695b0425295cab6797aab5d86d0e8503093b9a2776792b5ead72dd)
(br 166
(pk 9 25 0x3e1b4f7d57a89b073d5e5a0a7f338ce1182aeb050a26cc83eae3f8a8904e3fb4ba6617f6b827a3112ba590f7424228399223c33da715d84a0b962f5221a1967cd05557db6789f44d650325b1e278959e322599b4e67f22ac4b22f21283e9db76f7835a74655a3977eb9d73227dd5a44b6708fda1ef6116e88a15ba9e121151e689b4140d3255837c87c3db7a9133d1e33444af4b29008d2f791363c66f27b60f19553e29092a1b0a83113a396e826ac4dad276991158bb1a50e520f63fb4456bd430beaa7e7b1165b3bc854eb8c8707bfc69a3e6519cf12aad09030a60acb59e7b1991c73bfaba969f63c9f0326ab424e869ff3ae12361dab155084ab49a1dc8c3676a283e75753c0ae680489d6934664f3d86c6963d67b2d561ebde66892ddd81f7f466f7a90ea38511c843fe4323a4605)
(pk 8 27 0x63c459a1b11f05af57f2c13fcbfa9927bd6d23c2245600514071a45f1ce7d07b052ab4c47ae11329f00e19c103d2b9a9f3f83bce6d9dea002071572bfdb6c9455588f829f324cb663993615551f39454d7917b1a28a7111672b85ba2b2cea9595c8d5f78b6c0c4bcd12123c8aaf909ed36bf24afc28187a670ee1201232aa2d9e11482a9114546d3804fe96c7bfa671a4f611f27113ffd5423ed29833d0905cd2781e368a65f884f435118f65a16703812f4f241e9146d9a76ff429cc6689bb335b61ebfaa8bdec78e601f2de412f622ff3a669da329666e9a767beb80d4e14e9aec8a3a21bd38e08aa8424548b67c1d5a35))))
(br 120
(pk 9 26 0x336f080ccfccd1b5da7caf6588ecf29d15e222951225acfc1256bca4cb3abe95ea3dda67060c6ab1a94e7b7184a56857beb4bc23b72caf5f4f75653b7c4d91197786e97844456a97457914ac530a9e090687aafa7d7a4d19729da55e700f9a5e16db0c0d3e88f79db2d7a56bae54b3d8cd2a45964f29422efcd5f72a1578495f69caaf4ec3e4bf25d6ca7d561d0914bce9f250622c7de1041538c9cba884f23da5e1aa11fabde60bf6e34acf70adf4ec8714c78a711553cf2efb6c539a9be4936647a676e49865cc7efcdec65a294a7df583957c73cc8a80a799beff9a268748a79bf74cb36cd425b36ce28ba8b0a01e58eaf704cb22b2556cf08eececaa67e815b29ee36188a55e265913359c2a25089f4f5d7d556fdb7cc17f3c7f2033a263185da565f533966f8592855a48d143d48a27f6a9996442997c8dbe2941f2c6dd9714e26580ac2e333e6de15b)
(br 163
(pk 7 24 0x6581fcb5a29e3679c403e998f8532ef0b5e3c954a59e74bbcd6f333d93db2325e1ab00768aaa2a14f639b4d785b2fe93d08cd45255e10f03266cd17de6aae56ca2aadfd5e17f32c07c50af5d5adf)
(pk 9 31 0xd3038d361b2d8a352981d678074700edebc207dd2f09d56e07909eff3995b358071f6bc94453f8a6f0d52599ab45dc0d7d429d53b22acf3bd72af9116f982bc222dd01cca9923ad8cefe698093ed796ffd14d9e13e32c5baa59639bde39d9a95b5ec3aa4141a113b522947df1358a4ed1ce8744375be857d48a4d19a0ef0acf4633514c9c598b54491cc74a74ec89bc4fd55f57ab5e53886762233d0ac1378751986c138b6d2b0ee3522af08a896d622259964fc6f398cf67e946434cec4053a48cf258ae7cb1d44cc3c78774ef653e0c3559e37de12291c653b5519abeb7e4062266de127aa97851c7379b7cdf5a3580ac3a0c65f44d9c8e538f519eed6f79e593c4644fe9a5d708fbc0664f12359eaf9cc0f41a1018e61e1ce158f32daf61923c692bacf210eee33a92869f28527ef88b74bb3b074aa7646526b25216fb1e0f5d27a56e30a91d316795237f1bff08c458f79819e73b3fa37fe7fbfb7c456f5e866b57701d761f79ab0731785288b5fe55acd0856ca886a996c1df13e766bc6cab678451bab085b2641afe2556ddff0faec07e5)))))
(br 161
(br 166
(br 104
(pk 9 27 0x1c6ae1f12b144287e5ea6a598cec7292576b8d5cbeb28059642edbcdb3870e766838196ecb5790e2bf8e8f19f5900f9d191e37b32dd96af05cfb3e30bf0a42fec1a01f842f9fe729f0a6394f4f8fcb454d65b9d79b15da00eac6de707e58db6a395a61e82dcab52dbe27b38f69f62b7d2835d4cb280a142ff1361b161db6324be1f57068f617cf1fda7c3e85ad61b15070683caedb0a6ca96ec0118afa97df0e49656765b8c3ed39761adbbed186a07ce90db0dc918f6eca168eee334d2abd30948e4962a4d4c28c6dc1f44061616bf8c946da36c28fe7252ae1aad9f5ad7f990cf18b6cce2e6c72b20ec8b4632bcb52b54bead1f84fe568f992adfeb719cfa9da1fe59fccb906c0433ac8648ff62c7c665c2a7c56b381fe9a7d6a0b291b42bf65f14c5307e3ae4fe6d6fb1c59ed9da720217f8c1f83d9c3f0e0a6af42a23cfe4f12e7c4b24996f805c4fae3aec723559ac43fc23ef38b98623656dd8eb9686d560f1ba1cd3290591b9fa9bfb685a3c0bec753f31a25343e9a2ff2aa412cb412b27c376234768c68561966010d45)
(br 120
(pk 6 24 0x16a53272e31ab66db42b0c364f4fb6b8c4fe7488f4de2ad68b66350d129a4738a0697c639ea795779c96b51d)
(br 74
(pk 8 26 0x3b20e52a6332d150185ba41b9202c64ce82e4b6d162b727ade641c6929f13f6faac43e8dcb2996d968f8c70a99bb98e94157ae4b4e1dd56db6f87a594cbcc8b35cd34768cac8d40631165a168329e08f26a82f3068cf66c5618fd941de5f165322f9b83fc6af045a30bf072d57069a3033a1ead36506b4e572bc043b72c1a7c015e61f9b7ef0eabbaeeb628463564d958a4586a0215a087ac326a7c1e699b41606525c84f9f0747ecaeb7ec66b4f7bf8d81bb283cb719835074fb946a16b699c1655992d95eec292942ef92fdbac15e58d24f3946db35db7c9674abc3a1aa9b0cab445b9f27c021a23394a2bdcaf31ab7398ed14c6ebdb0a4cd5fc85a1968b0619adf9369fc36d31b46d461f252922d377ad85)
(pk 8 32 0x34cb228d5b33ca32599707119b86e3e6d56a7c23457f6f992b819335b0087caf7595d77bb1961f32bbab5312c1aab009c2eb19f9622b189d7bedb17b1e7f75d4d764f08eee32db638d2d98d4470a19bccf89eae19b2cbe5a0f91b662f96ce45425df57b146acfda15d564f799154c0b515d77723b1a868f50f1f22d31fb40d7f3ccf56dba5a746b51d62ed732c192d2378a050fde62fbfcaf569f1c87b1e19f2dae2b9ea6d5699cfec55abce3a36e3))))
(br 182
(br 104
(pk 9 31 0x2dc02c5952cdc63c5f08fd43ea983b0cf39079a73e5b9d418c5f71374b1c4c265fe0c2a18ff53aed8318be7086249be8b5c3a98e3f6983b184e956b387d0a5206f2869eccb463d57f8190eff5b234ef7c0d0b6b401748e6faf10aba434f133c1d9487dca8c2a723729d55a2d987b07b280f4a8e81dcaeb1b83d3ead557fb6653b443e9df9b0d0779c8c1a0f030f5e394a7674fea691301af522de21fd5bb5d6df1baab44039da67568dccad8c77f3587aaad5aeb3387a3b7619ff1bea4b403339d0fb66b571a76ab79d0e03a8f76aec65ca2a364ef0c2c5a8fc6edf2f52d0da7c0b9df5c659960c038f41f867656f99237197de52d00e65993f99d47bcca81f3b1d67c3272b44349a0f0599d555691e6b032feab7999dd655556e15c304b2d0f8701f569f1b4210934ed44d65beb66e32593e1986832c73168c7f596fae4a83529cca15a60c720deb11ab43cad0e73e07a7c7c0fb2c3fbeab4c8f7f8695b6527eecadd32b4851303e9e2aae6e4addf12c9f0f3905aee0e0fc19683acfd8f6cc1606278f5862d3fb969bb5bebb25b45e25acfc38729acb3a90a0e060f49ead26b665a2a07e1ad53ebb07ffe366b6d)
(br 184
(pk 8 22 0x6da08071772d1d3aa611cc6923603bcdf50f96bd46de31961e721dd5af10b487d718cb72071fb2d4f43889f9091e873adf77c398d8fc39039e3c3b0dbefff33c713c7f3e06336d6a7c18cb5545543e86f650730596a7ce8bef6b17410248ceb2da5467cf15af57227c736d558d93f0e43f9818c6dbea7d8bd11cf91ce18f821f42e761536b58330d91361a7ce3731aca83196752d7f9e30eaf)
(pk 9 30 0x74bac9a9f46be867989961a5068f6d775c2df1c331b7ec0d5787c720fce72c1adae42a3cfeeb8648c7c1efd85bea66cb0792c074c62f8415209964ba098e7bd4c63ed70630929e0929b5a4f9d7197dd10cf0db311e48663551ebeb4436ebb6b9478fbf655b45b9ad8f7ec1f83bc81b393e19bc956cda2c32136f984f1ea86760f8ad46aaf33d403ecd3b61efe2c1e863b4ccdd2be97dfd949907be67eeac6d06dc9ac96db64877749d53b1cfc705e66b4cb55e3c749916a1c36fd9d2b77f01ec756a79760b1f13415bea767375d561de7ce5573789acb705e885731f68b95b58f594eaab23bd981a68b24b4d1061dd3eb4d3b149d4d6c76def9926da6c5f6b9966b2b66df0ee0b2ddb626a9b4816e2258549e0341fe3df41ea265aff7983d726f807d17f0ae19bf3b30c6cf78aaf52318a0a7520e1ff90c4bc2da08bbe8a0bbe5dd9d3b1ff0cf7f9bfd761b3302c7c06d5cf81e032aad3ccf89a8c2b3b11b930c6ce6021fcabfc6a52d355395687ca6afed)))
(br 198
(pk 9 25 0xaa5f41ab4f1b283fc65a4fba27f0197b0c6e5bdf7995672b5ec3698341edb2aabef9c96ead870be36c587bf7c3f7d2dc0de52bb8cb6c55696a2d41dcbcc42b6db32b83c3e077d688b3d32ca5b8ee65d6c39be5f61f5e0772d09fb96d9fdef07f7caef37faa9990e723239df45f3394eb4ab576ab127fdda5f4b507793f67b6194e0164a17de3964f1987d71c8f9e7946c2c53ab464969dbbe8a7fd8c5c95736d590e9a78b3cc3b9a36e5334e64d43fd41ff1367af011eb4df466f134931d8f83067bee2dfb7696da639934d70180dc2022faa7eb858c73dbcdb6a657950cc1f7220ec594e35c735553f69fd4cdc914e35c1ea7ec9674c264c7009930a38428f67beecd0a42acc2ff2bde62cbe9c2a726cb4166662b7d570cbfdac67e0f82f678b41cc71fbd9cfa539e70f3371403ddad53e5f4e67d4be0142993d77f8d8d1038070da9c672db4258e7fc532bdea85009fe1e52135cadc2cebadb940baa19b281ed61f688cd0bdb4fb173b)
(br 238
(pk 7 32 0x41dbec5928196ed13d8bed38037b197c2877ecda1d83a8ade3b0c8b69cbd548a79b651f0e697cd3bec020ee251ff901f889b03d76d679e946ceaad10e915461b0cd28178a05e1aa90817e2ae76717a8c955548774c150bfd89744d78b10abccd62dc70b9229d66db)
(br 206
(br 204
(pk 9 37 0x20e79dfe1d0b61e6a05217bc230f19df75d9d563dece6b5ea1fa586b8968d3e0f17d47988aeebf586b9a41a75d9a336f8371475c1eaddf5a835297d71c28cec313f3aeae9f068ca158a16926ecf3bae3a23df75a17e9201f3a7fa36725e69b334a7d560d428c233f982be2b38ca146c07e658a75bfb5c47e40199b5adaed11f8dcb74ca7f3951e2c61fc1d559c67f36283f42ab1c8b46917c1a4b18bcd8aa3db4671843663ecec3295591b4c6c2d6fdea03cc52c7e71b9290b7db5c96ceabfa9f08d7850eb5bd8839684f677b63cf399bad76ab6d7797992ad41a85a897d0a8cb7cce69e68551f67d573bc7428550a319d66ab961a6177d2116bcb0de6b4ed8db0acdb324274cfaaa65c2a7ccbc33afe107630d1afaf1df0da44634c1f4dbfe1f198cf1ba7cf62e624834696d7188beb735a5b61b0567f163be8b507d137f53ffcc05a315d788c553eb48630ce88328de5e7328d737e8f718ab32ae184f50b74252473b)
(br 74
(pk 8 21 0x6d85ebc54c8ef68b4ecd43e691b6ce4daa6de6b4c145642bcb17d29789b5a76bc3f0ab4d505a4da87a939654af69d7d5312ab8572d5a596f21beb17705b1d8cf21438314c15861d80b06d12ee0b2a30d19495b9be1118566b0fb4eaa0217c97ea19e36ccbecec7c2a66d69d7634e0ad39096872743b2561b3421d1b9252102d6c079f855b4f3a2adbe80c04d796d862b3b03fe55cc37f1c87853be2a6d43916cb00d515ce55a0b6883cfeaac714162d94ee6c300b44c72ba59e2af67)
(br 62
(pk 8 25 0x195495998f543ef136e6a7d5dd691dcd1e595c1db66e306d559db5c672488c041b9d954beed9b456614859f53b0095c2a773465a168650b960fd9ccb5303f6731c3b0cb3519db02833978a75fcccb6296b546906b6b89201875194bbb6d56a8a77761c68d052bcae43c2e6b6ba763d5d72b2a3d0299bda5f00daf2bd3e39a1d4c1906672db0d0e395796367e39d78ce74671cdfc237236068c773b65dbcfb34f8e6779a36d0b96f3a051eaf7998e76b89307)
(br 234
(pk 7 19 0x8f6c63e6b14cd2fa30b7487da2579af850bfa7129b6721667aa6891cfa15233fbcedf259b5a2b579a7d0866a25519eb807e249d2fbb496df67571dcc0446428db69f63c87d15de6816366de9d51125c6670082dcd5731402db689501636f89495eb291968fc1cdf08c2cc8e90a7da25769d54af42f9)
(pk 9 36 0x50716face9f196e7536c36895d3b2bd4795acbf106cb5c46309fea79a62ed997547a9961953ed0cd45028ab9a2ff98a73e959429558bd721c046983fcd2146aa577c229f9804f1eba158e14f2c4b10ad8e88cab66c54f855c8e67616abe68bbcd78924d11979a012a29f297df8554d65b4283b63c1c65908cf6f919bb30f918cf61bde0d55a1463e5986b666ed9567668b66577bd293b553d4d7bceeba1f942b836affab4575562b45feeba763d5a6c37731295eec13f7bd4c1a851eadb5daac74b6c3f3be2aab8a0e680f447586a6d692ba564ec04571b1967658ae7a872064642a6c62a767fcd07aec73bb5caf7a057d24965f195a41ed527602cb671ea1d97ddb14c8c1d80462a355677c2c734487ab0a3f855a6febcef7a056bc74b50e331979a574291a1c361ee5068c75f76c320d8b505cd124cb670772ed46e7f40af37307344339695908350ac32bad474acb6fc8580baa2a0ec56b96fbb32aab9540407e69e77242e588d9a025dde73d401248021a42cfc1ccd1d62aee0f25b2d5175d0a565f492fb68ff21f7c058d9dcd5521c053b18eaa8383cae64960d81aabde44dda4b3697c1f9cbcfced7)))))
(pk 9 36 0x22efa0c01f96fb458e14e0eca41ce4b6c5852cada3b9d6b4ebec0485c34144653a51fb53e2c2140eff79b15e6fb5443e6afbb6b486396a7c3e69afadb29c20e15fedb67efc9590ef3db845f6820eefa5b87774af54dab52b06122b03d647b1eca0b50f6569aa2bb15520bd80f6cac71d698ef06129dda0df27111cfad3808bec58020eed262dda64f174b4ec5a3eafa0f2835a0ed3e98e194d5dc3bca40d1636d0ffb195f6fb68e58461d7098ea410ef17de58b5f6815e66d3d8c916b4e5b6bba5a2e3a7e2482a7e4a0fcfaae0c859aed9a98872529b161f0dbf64dcb15719593db4ed9a155e1196aa97d0beab0a0dcd076c5ad2841fb2482a641efbd7539977718e6698ef35dd7d5361a32fb3d4a93b6578c846a769159310a6db628c9592bfb4778e1856d7124f62f830ad38b5543b67f5066a9a9cd37b0fb0da2d38323bc45ddc34b457da9efa7970845769cb065be1e83c328cb62cceab72da3fb3f65f0ed518eaf14f8a66fd40f6a62acd6b2c5505a37d8c6fdad23169c0271c599aaedae24bb485c635db3670a96ae4b73b))))))
(br 173
(br 174
(br 133
(pk 6 18 0x5562cf73ba752906831bc5784af3596e671ffb2dbfdc62dcdc966b2bf753b3450aafe2c05a5bfa5269575e43f285f6d2be78ec9370ee9f46b4a334ac06b716fc4fffa80f953ec3461f)
(pk 9 26 0x4fade4b050ae537b4c165b8187d3ea303536c3439bcd24b70f8c761818639b8fccb8762d0a57da28ceada238ee0b729c487aa8a61b445bc5bc5a760b8c16d327f946b9596e1ececaa13d6c8cdaf0e2d11e764eeaa296e231f69af08b6d614abc8cd663877459a72b6ccc86b452dd34ba0332942ddb46c9f32d7848e2563818be69a7d2b465a1b799f5399c61ad90b5bc678296cffab18f0e15f1b472937b4565168dce22786a1c06b2bf6c957843abf455f1dc6b4605e2cc9389ae1514489e62cd3a91255063051db4e9388d806ba5b458287c1269a0ebc2e30facaaa4d52ce0922b276d669cac041234c528d0a451ce7100af0896096ba412d616848e74ac66f1da6b6638da6f1b72993542d688e28e63830f88c6f968926b64e2479d8db87d62a8961b475e12b6faaff0195f25c91971805652dc078f429ecafcecc79b9185b0e658d892af28037fcea32d9a17b4e64a1f5e179cf73e0691d7a8cb8d3b124898e75ddef5a86c3ef1c6e7b556b11c1dc168557d3f54c70f86e8c95c774df11b7c187d6ae55d4f86eac2d06a6f9))
(br 166
(pk 8 23 0x4854125a61abc02aa63a14855209f2f60de9c98f6c9f452175916e7b4705a250a06aad372ae9acb6d99915e7a859898716edeff295b6996e15331143c4f22b059bdfe69c142bb60aadb7d0ad34a5716dac4747cb876c95c3d4fbaeff063559bc5a55ca5b830b48a5e16d7c4716f90a8f855e46f040ce0ad4e254036895126dd85a70aecd54878500825a20d5505b9574549a43ad836d60dc2a2e6808fc969c5e6b78ed37296e09f222a96b24d255848e856cdb615c15503eb)
(br 182
(br 104
(pk 8 28 0x18db2d19acaff75d8e169b93b1be8806337d0b1543d9c64e88cedb09067fd40ed9ccdf5b2b63b449da643f5abcdb2f3b967cdb04a7d7db30c8e606969501e641ae515067fccf4d0c8dcd12d552bc5b4d71b3f0c6150f6f42d991b87be25950b47abeaadf6d805ac82c0d18d31966c12d4ec1db66ff75b89a24fafae2f36091bc418db6af8ab664d728f83e16f4416579bdcaab0f5b31687cdee81e68a36095f1f0341eba647b5924783181d5268ab68665b07db342a76670c7fe186fa26f6c9fec72682c25d6336b1cf6d82e9296cd6acfd8f17db2eb9b7d688f414eb2d0b5c4ceaf9ff3ef3aade26ddeae9adca36556893dca4d46364bc454d15d64bc4ceb64b38a636cd5f4f80725b697b9600ff5db87)
(pk 9 35 0x154065c575448bd31ad2c32fa16d998e428d80d343d7c40d0d849ba0903b0c3eaa9db58da55b597d094fff950570ef41224966ff338243d5575e6e26489f0483c667519eeb8c4b4ce0903a7f453b7955bfefabb55ca064717bc46dc304952fa9a09369e4541a761f30dfcf78d88e1b0f036ab58069f48b6b26b19df575e2c317b8867438dc719fd10dbc5caaa85578da1b96def680816460f0dbade64d7ed482c331d695d024c954ed54d61ea0717ed83d40eff31661b6caa7774bb3e01fc705716cb2d2bc2de30c84a762ac935b453ead263df4c5b45162ee2c643f758b5e2cb1995e458764743adabe3585bdb36ccb44d60c6472ae311d3e8cdb033736cedf187006d607eb2e88f87d71ac9fc36d8f88fc9fe35b68d8beed934b7157f83b0fb44da5a71c1))
(br 62
(pk 7 21 0x3340f13ce70dcd2abb83f2cff24b6b98b7b12dfc0db2f16aabba7d0680803da35a38ce6e9f01a030e14edab3923d9784b7b556ccac8bd562aa965919b43f7ec3c678353e3d4aeed0ec0732c3762ca4e25a470da634280fd7)
(br 105
(pk 6 25 0xcbfc1ad6c36caee575d304bc13af438a424dcc1f1cc7c901f28cf4f8927b5586bdbf9792712d2e9173193434e5a39aacd6ff37e4d50d62a0dca9db0d561bc18926aaa14ae9f01)
(pk 9 30 0x1a1840705663b3403ed255212578bd5417c2afb0ee1052b57c8c953e8491d693b7ac64377d69ccddb0be96b0d5f17d3ec280acb735697083091e2c6b675d1ac8c6ebea7db31d712250a52e531c0d318cd8275c05dbd642d449d95034522a24948e8cab3ed998b5704cacdf2144aaa7c73d7825fbdb5e9b4b483918ebb5e553b4ac0c4916b96b146edf768ccc841d29b556ed5f4495ab7da7329d87c32fe6f0085b479197819e2582556af3805bee3296caee0f6bcae7b72813d65abd3f9b53e3607e0f72cc3d7a7ffd7a0b559fcde370a96a23ceb978d6b6db55ba19ae8dde60c6b495e638bebd0f9bc4effc25e6d96695768539a5a19d5118a8087fe2dafba33c948b1b87cda6f3fb4e0b470cbd3cd1f8b7b3316359b6eabe1f2b9d2bcc7331755961f9786ef3813bebacd2d3fb0c322d2f7b19a54fe1fbae360b6231258dd72baf4b4eba3ef897b2f3f5b38ded329118770f92ad4dc2fd78a4be29475d19ea9972b13eac82ed86fc636b4ef42d17b64927f87c9))))))
(br 170
(br 174
(pk 8 24 0xd62a35e8779d563355d7b0c3e75a602a08c9356ad117858666982c8ad111f247eb669c4986bac155df34d295f25396b29f62d3ea31c285de95992b04356087c5e024d2ae98944bb41d1a473d7934958968bcc3ec15f68e256b42b78b63d8b3df855a93c71c17080da6a8aeee52dd0a713a8a935822f379ad3fe20d9e44ab65da1d2b75b1632f2270c5b5d310318657d820daca4b768b949a73fe0343f88b4759ce496d5f4faf10972b0c7b7f26ad43e6e30c496d6ae1034933e31cd9a85290628a52a6295739595cca7c41b4a27cee1993d68712196bd3461ac3625e45e1f6bd65728a8d385b934d29a7aa06c664ace2534bb5bcd3f10e73ea7)
(br 182
(pk 8 30 0xaf87d3ce685465e8326a9b1ae98bc9f6b3888f6c723d0070fb4db752ee39d51cb44c91f1aafa52e957c5e7507a9a37ed8f854ef6ca0cc3e6f5d72afa4d5a4ea068de4be14c9ba669f8e7534ef574463d3b6a9c5863ace16c251b6c1eba06aa23b4b596c62d70c259b7ccf8b34592399245b6981b591c5648f5943d78e376fb25febe80daef25b6bea3007d3af806f254d197c494e64e185b74e27537c1f54d33787ca7619d554b36bcd2d2c93eb8b438637dafa096757cea647206540f1dab334d4d7d2fa47c914f6c535237326a80386256a196f83d6c5e2d955d0b19a245e715a8a87e6beb854cd2df1)
(pk 9 27 0x7f799ed8a06df5a86c0aebccca45eab5a9fc9a7401f12787d7a30d542d01698a56c5e2d818fcb4ff934ae164f0d87cfe2d254b6aabad6bd34c16233ba6d395d414ac48e4b4d3eb30dd695abe94067f3701e4713be0584f901979a64ae91aabe4712df56c5b6b1aca8330f5d6bc54021faa34d9a5a2a29ebd8be26688c54cf0add34dc9da5e235b72824570c53b288d299aed5eaf26bdf1a60354df14ca4ccfeba2f3cd53b47e091b11f5825661db299b8a1dffe4b38699a669a93f89179a20de412d63fe1ad22bb0d412974b4467f89875f07eab38a8f5c9c594ec101b4c739ec6eb5186e91bb915bd2500c7ee25ea478536729c959abc752619d3aad6eb4c3f41c9a5d2f0b38c547cb50fd575816fe0c5d78edd2cca73054ccebbff250fad555ac60dd2e83ce4b3758eff9c6e2e51b1ffc4618d93c48fe1b2d0b44701b5e56531bf659aca7096893252b04c9bb3343e4761a56c11aaef29746c3ab617b59a77bbfd70cc74d65d16c0700f77343662ccd61e494e562ee69fc9a54cd71334dc572e99b585f25e314c66125bf201c37d6ce168ce33532f0cc012d1a8f99a7a94ec16f)))
(br 182
(br 160
(pk 8 28 0xab363cbeb5ea638cefbccce3996ef3bc8ea7c49004af57da260e5d6af082d86872dc5a6f305861fb69cff4ce3af3745447f6a56a9c1fbb41fb6a2c5e8096dfc30eb5b6f23396d12dbce45a7d6a7f2dcb49961ff6a9b06f26f4493ad20867f75d75a321fbce9f0ee2af24f8d9761cb5727fd918ef1da2017fa56cb5e176b0d344d1b4bdcb38e099cea539998665ed9b65a72cc15b9195e2da6ff463f975a9b649ea619b46da6c3bfc2066a2b5c8f29c049bda45b3f4f9d5e396e71368f568abe24a567f6d890076da48dcc75b4af9194558ed6557305805e4a58f92f127e562eff9c9bca5d6f10d82cc4bef04638ee06abf0c3f22cb6467538b46cf)
(br 175
(pk 8 26 0xc127cd13a65e18ce996e1ec3de9c4de57ef0857b9619b4debc253c14fe8db8624c336b39b67397a33f1e1fef7c49847710f785308319591978991e958e6a6fa4bbfe36ef59695a90556f1505a26f63dfe9a2d70d3ebeb16469595ed955b45e2db268e67f2f2e8fedac12db2cb47f8d452407e94c2db63c9abd78b0eb463bae398eb0d7853ed62f0d738770926f91acda12f3eb36c6f57dd246769bdb72d3e59e13d7268db7a32ffdac6cd36899a9fbd63b092f0a0e360481de4b6bd798da97865d6f1acbc195b4d33)
(br 141
(pk 6 20 0xa3c96eb82c3b849a21df7c5e4d67ff61ad41abb80e7f1b4cd3e3358e6e5581a66374faef955)
(br 180
(pk 8 28 0x66e9a9bc714f6d499b2b14d167f6897873f0fec75f69abe8db3122c7a8521eeb06317c1a073fbcde7166681e9a752485e13af2a695a157daf891bbceb55d10abed7db46dc104d9e01fffa6a2b05b65561ebc72ddca3b46cdee46f96a5a569f36fcbcd8f1be4866de1639787252b5f582db2968f48daaf97bc405abf74ba5e333fa7c247236df759925387789a21b728cd74b465e984b69a29b7a07edf658d89bfd17ab399f8fee81faef49cbbe5dd12f4cf432849d4b4ba60ffb78dfbbb207f752c1f9baac05b25a2df1d01db6063c1baf15e178e5e3359fce3b6ecf9a36a024eabd2917cdfbd734de95968eaade760aa22f5abcfacbc21fa7c9ad9097f5d78fad)
(pk 8 33 0x3997d18ece5a0d92b670c7f85d6716db1e7fdf02fadb61f9d6fb9a16acc7f9cb64feabf870c19e720f1b659660d5dc164bfe8915e63de114ed29f3fc0b77c4e692c7aa23c3f3266807130518e1bd8ea3db368b1ef3b64eb5a9f3a0137d393faac073a8dba5e717d8f25ad53e5baf5cd24bcc2d3783f0b61bcdb265de1ba0ee520efe6c7b2c8b68a7d053ac3836d94ff88744389581c6c1abd5a20b6f4f8963d6a335a5e2248caf0a695a26b361d6c1b6d06cdb61f6f91b3cd5e14f9b6a86d0fcea71268cce5fe372defad31491bf0d784ad5b415e50f82553c4eae94f8ebfd5ada5e0bef37a452543ea82d1087d1dc0c6af4ad555cce4bb3ec79fd6a33792a9796efa870de369ad361b64254e31cc369a1c960d79a7c4d9ebd)))))
(br 133
(pk 9 32 0x6f3c6faf8567ad555e66ebc2f1c752b75b1e5b9ad86dabd05b7d3582d784ea95b049aeb5b1ccb55e146ab0f865c387a0f63c52556ac491ce6f17d8b769edd775918e99c73ad0b5fc65c3baec53d8e62d2a079fd03bad7845f75c3f3d96e6ff28ebabb2c521cc8e62a94bc33e0fc068fd13ff0aa5a57758cbfbbec787e1f79c75b26b232dc734f8dceaab268abfdaff20c567ff6f8e64ca3f19e9f9d55f46ab790c2348d5d76588cc1c58ae5f3787eab11d9e2bb16f0ad5e71afc9d3a255b6bd619fc35b07fd8662996f9bd7d4a0637b01c3ce1f834c5878055617ef0e4a36195c0fd99ff4565a614af75ca76d88f04309784b7e40737f2c2d75d456574296653b6caf60b2efa23af8d4dc3516af5051f3aead1a87c5f5f67c2dd056d17d9657aad7d5e87c6a4a2d5694656dbc94f0f74f21affd67b6c88fcbba9f2fade19a7eb508ffce67b7d5be0380f33a52d0de95786a8daf2bc2cfd8f16ad5a29f3db7ceac355079a87d43d69f8411e538d5967578b0d65557f9d1fe95fc3a49f8904f20154161b4537319e9f3fb1e3adf078b4de755b0b57d1beabe16199c75e2469a304a8542de3aee467b7d5be03b1e6f16ebc2d1f33)
(br 112
(br 125
(pk 8 30 0x1b6c5c294fcf715ecb5e8b36e0e1841e09292e914ebef20ed8b3de5b6b9786dcd3186580afa3d531b1615d3f18a32f0d1e5645051e09db770d62a743d2cfae28feb9a80d5ca76b4da6f082ff79db5ddb82856187aa7ea0b665738b6d8a98cb3b4811e5e689230b04727fed0395a3a46d7a6353f155364d255a5b6bd096cd8b5f51c6faf0d3f65b380ee4fc0ff5d7d65be13a4667ad59e33e994797d6735802b0daf3de69a7071eccf11d6e5a7943d14ca92af466336b7ce11895f4cedb2532ef5c9e7f211bd91cb7358ab4db6bebb59a07e599c97647b35b65fccdb504727e1dc3d0fbc5d2c3cb29ad2356bd47b3f18aee6732ecf3fad5e732d679d198c5adc16fc9)
(pk 9 30 0x8dfeab379fe546febc6faa65d6af40ee1e4ac2d3bc75f449b78a32f05557aab37acfb52cf98cda16dfe476d676c740264d6aee185e3a6346d9a38e4deff6bdbea63d982da536d95cc76194a15e3934d64a13784ad7494b0d549abd36acf299ac94e47c6a6f92cae3578e1f36ab5feeb9c83d8a79f3b38e5da673ae35df1240e19baf9a609928efe1ef35b65b36a56c11d79c73af58b3db4ebbc67afa00c7d66baef3b5e03e595904b2e14cfc94dad7e08b375d47b1ceb9d6ccaebb80f75c24e51f01f34f6ce6bccb125b42aee1fb3c23c960cc675cce6a20ead46f7331d55e76092de1df03fd79af124d166d7bae0394d82bc283a5155ea6587eb78f04acf23b6c3e2a5731f8be19f961e99674d7e3cf68984b466bc6f2faca83e999377795a48e36f9c741840e0efe264ed8db824d2f0b8aa96c6723bd332d))
(br 175
(br 166
(pk 8 27 0x15f1d5d4fbcde762834cdcb768f3b36b48c77acf16a631995cd82e4c356a1cafb9673055bfe608eb66b561bf96ab62dc669a31fc8c763b6cd5ce7f5734a23ab5a2b4b0c3e79351ced9fd67abc871d3d9d28cc1b29b6f1536ae646d9a388ecf32dc8a4a0eaf934ff579fc672bfaeab79251b12cf84330cd5fbac751587d612bd696cf2433c1559e67d776b16791e49a4823cf2d9524329ce5bbc5a2c788dfdacac2870fb6c48ae6528e2914aee8ec718fe4ad9f11e8982ae29243ad2f25b2938ab9ac2d12be18d7076981b522452b3d5ce6b091f2bcc14d16b5a984d66d66be13501)
(br 174
(pk 7 19 0x11b2419ffc12bad5cabe1b327a42399c125e1aac46b623f12e8cbf833ff0b1ad82945bd307ef357cdac34ac49e21f896dade62c8cb41d25b4ca70c1ad7b44248b6cc8ca61fb2c6b0e18e2436bac12d9ad5e0971)
(br 214
(pk 8 21 0xc5df54e35da235bdbb49df821de6097c46463bd6bd9f4c46a4af7487cadbec586fb5eb823dabe488d825241cd6a1b46d9d7c02ded4fc8acc72b29f6885fc157cd42d33f5c14a319c95f653b66578d45266314918a48773694ef843e35de25b84818dadd7010b40b72b51ce5aadb1e39eb831825fc6bf14f867fcda1f838ce7f85aead437e4577104619af5c8b50e798940aed345bcd1bb9705db)
(pk 9 30 0xf3866bad32bc03fe1f11b91cb68929f052c775cc818c8cd7b9b48053e14b5e7f99e58e5b51c324798f04db00df47f9c8072d839a7f2b88ca5a64176cb4739986d32a0541d4792c1a1f79b1430b3433639b48c65ce37ab298c02dae249fcae7bfa8cd4ad7af55f2bd9615ee83182d967b0dbced6290dd6969c3670b5ad6bc047a301cb55bc457ded6c5a08eb72db447f537b1e7f2bc38da68bdecccb32d6aab258e9979adae65e6396bdb5c66cd2bb6607183fd19f68d7e6cc2669cc2dc79b6fe6dd1e3f8ea61417ae698cdd1f5c998c3eb8b60e483f1de2f92dd75d7b17db28a48ca9cc13060b0e0d78b0b29d5a7137b0cc768bc596ed670c5b498f82dae184aca636cd8b75cce6f578b4ab6faf850e1de9f34f458666e2d92026a1fed69972d028d16b31cafda2bf8ad4729a874faac5a31db6874f8b56a94db126f63cc1c330e6338f9))))
(br 105
(pk 8 38 0x649828e671969f2c3ba630fca8837fd8b2dc4b66066a724e59d3bd319c43f3db45d2e557da742b05ac8cd9e65a98df3378433f10fafa505fe8cbc33e389be24df0e2a2cb3fc7b920b01c96d94fb0cdc7f8d9bd2b0692d8f2ee668723afa039662494e39ed887b3c731d2bafa59f9653d51b63a4fe3d4b5e6fa57f8dd82aa5a14e243e98d829a1bb0d54d40499e4aad7855f29c3609cb60b0c95b2373da7c9a350faab5ad41bfffa2c30fc076ca51904b87bed90687f0e3a3ff2c49be55c30141de72639f15cd29cbce6e554acb43aa399975fe3203afac17882dca839d5e7259199c254866d609fa525da9784d43fc77334d5b)
(pk 9 27 0xcbc58d43ebb8c92c0763eb56aba7f2db253e2db92fa73d70d796ebb6d6605983af2d3c4b3af887ad6d1ac18c7b2b4f6038cea79b9629ed9ca7d18db546b98cff0dd9e1c75e57b4e639d56a9f6f9fde2cb16aa869367b696c9a12ad236dafa53a3823cd1237ecf06f2cb72d0b4cb64ff5f596c79997845b75e72b57d75dac1bb49786a85a3e4b2f09d71abce26c73b1e3984b36b4d683cf81236de1681c02cde4b62c0763d1893ab6d8647557203f34f3bd803544d892b3daf8735e2ed68cb7d7fc965a1689fb659ac78e9bfce16999a6e5180e0987324af378d992c597847f662318e1689df5a5e66f32716eb80e872bc374fcad3514d5cad0fd51a7ad0ee5741d5f091a9ec1eaa038dc3ed61679ad395a83e48be959e7332b9d4e5d701d550e470ddf59cbea1c8c23ba4b43bce839d5b32c66321b39b518b92df193be5a57b6c64afc388f04ac8673199243a63ad471adea904812dd7df2d1295b0cf84afd99afc78df0f925e11b5ea5))))))))))))
(br 166
(br 102
(br 170
(br 104
(br 155
(pk 9 35 0x13ca6e8cf79ecb7cae5326bce17078716acbac51ea4da249891119ea2bbcba629dcb126e3cb12a1797793da2cfd515d3b9978182c5485e56d96e577485e0754d98393d279e168ab9e298b270efa9fa729d28d9cd97b2c7ce7474d8945655060ecdb29df61e8015e73edd2ee3d072ec98cfe70195fba4fc0f4bf7c2fab002b0f993e1c3af3d12c5efb5c2f03589c72ba15eea2b74937cce4f63dee44674d371625d2f1141c24549a9dc978a5241ce9ce2e93d2f1c7bbd62573742a1c55eefe3f44a226ee463c89486e5e2a26965376c9ed74e8ba8deefe6c874dd267f42f2ad8675519fdcb291269b9094823c96db15ff0e8bc3a9eac44ff39baa21dfff2394255bd4444fc826f4bbdd25b2f72bf7400b566e2a5dea4f7760ebdb1eeb8e74980c944416ab79c9ad1374fadf25a770e758f91a2fde51e4df6b957761bb918bfc9c37033cf290aa92c54a5b37e6990e96661c2750719ac462f39cb1ef30edf81e1cf56b13712c77a770ed50f675be4be4515b96ec844ef3fe1b8495de6422a2f04781935cabece15eb65a2bf18bceab9beb)
(br 112
(pk 6 19 0x1564b6b762abec8b7c171243fe838e718827cc137e5a830e77b3cd51b9be176cbae7e92d56feb15a2aa33698192b92ac3c737ab1)
(br 145
(pk 6 27 0x12fb8954b3f279d43e276741ce9df79d6a3ae54f98776ab31ee55d893714ecc5d37f24d258ab642e2f)
(br 113
(pk 4 9 0x9372f397b76b15599dfe7b79)
(br 120
(pk 8 34 0x3ce1cf8ad94ee0f2125ae92aec5e0b1d5bba4e3b4ef3c6a70aeb6d4105935cad91790895b305b645ed3a6526d844d6c9ca5f7a62878852f5873613548bcea4a71da7eb97a5493f2235ea2817e292df575c548f18ea13cec9b6db3f75b0e8bd2dd6f155f7bb648afad585e0cbd13e7d6aab0b7b2f3fd1d17d516cb708a58193455ac078e6f7158f5aa4da2fad885b39fe9a6227274f77f13ffd1dc9dfc875ca221607915c63864ec448bbf739c26e73958848bcea208b1dce1dd3ebec1d94df51de1d4557)
(pk 8 27 0x1209724d059c25dc533825acfeab0745eb541c627f3a7cff8d60dca5da578e421f5b3d819ffc76ec0d6c76d96eb4c1e7f916eca6016881adbc9fd197794db769b60cbd8ca1139d5668b95308192bfc49773e034263d3ed169a685ba56b370b60f290969918bd6a949edf62a7c76a8e96d9fda606423129ff089cf9552a0e98ca4dbb2b93cea0b33826edddbcf29bae08f034fbccbc9f1798aa80eeff9fcf62a708b9da07e2a7769ad50749aab449af3aac962a170f426c4b15d1caa84ac4dcea2ab51d269622e6b55ec81dd9baaa9858f2576b7d07498e72111688483c222d7ddb252f31395c0253729ca744ad172506acf77f395e797dd0941cdc9a9fbd))))))
(br 84
(br 113
(pk 9 33 0x1486787ff87cea4ad313b660f224cb5da4161e83a38199c02f753f79b675425dfe2611a648e5640284f28635b89bab15bc5bfe86b14d5ff7f46a53138041fef01e965c67c79fe03cdb6f5b03f1e7f7919e7b229290c0355627297ba42a68db323c4ef3d2fff760aa251664a0a3b8c4586f7299352ec7d58db0f315adef5597809ff5590d07527f00579955cbfa0ca5c8e09aa27ff55bcd8d5de53f79fe737443e91add58f39c11ccaec02350fa93fb45308193574b69763c6b2f2a7fa59be14adddbd094cdb3ba44db7b6675067e6575176133b1ac54694c7392c6f2a224d31a5b7b92de6bac533cf75847a03d288dd9565c5535888d591e5b3a92c04459389b7b262daabded994c5e35aec0d1cf6fe92cab2a4d5de5db99f1ac958db50df8d1958455e58abb259c9d59beb)
(br 185
(pk 8 26 0x6f1564ed6f24b14efbfa498b9930ef43a2722bdc493c6fcd97b8d0eb1ad9b3647d9366ed8afcb62f11e7c2fb52d6ecb1253fb66b55dae9345e76b596a91ebf3a8a452b71ff956c7f5fe7c75239a84afebae4795b19efcdeb1429284d5162bafe1246d59b975560ec5e2acdad48e6b3796a75e6172daecf31bb9c515cf74b1124d21b66174fad4b655bf19115d87dedfd515032dc16d98bc9a589133915e48486173ae7b9dc17751ca7b1a4ef5117ede1e594e496f29dd297b072c736b5eb)
(br 221
(pk 7 20 0xea74784fe69b95565b63cff7ac6ad49e4a3abfb97b474973aff47f257216eff779dad244d9f1fc944a28e8765cba5e3f916c8b696ae75ab4497737a3cada91fd76ad8a55956e7ac4a2f269091dbcdc5ea5ceae9fd6b5479d525dd6c7aede878b6e9031d6faac4374de276b)
(pk 9 28 0xb032165cff473a99b6b4fa454ee294baf40de6c7633c1754aa429850c2c7366f2607d5aed8f1ace8a9ee2f170eaa818766505b66f72185f457e7b8bd6c430baf59fb1ebf1d2daedc81ede7f8739b86fef63cd625c35f86f51f224782d26d99cb440c86f34b85cb6bb5fb1ef607afd4c75bca5151d0c913dafcff971b8b7728911c540dfd4bbc45b8bb9426c4526b111569dd25e3fc23dd47f995d378491d2ebf7972badc844a64591ca4973737afc9a6a4b93bd8963b217379cb1e3717ad47bbb0979aed5962ff12dd74bc46abf23878293270d8aad7622eeb4c86b537d62e5d2137937a4e12b0c9c16bbcea12bf1b37b9c7ed55bc46a7f73f14ef4f7bf215a8324ef7b59344a0689835675ebdfe65ea78bf72ea453701978e940abf277d56a4bf9bfcd60f3a04b7ad733717af56c32d37f8aed96226dbc32f719e0b0dfde3a2affaafe3911090c87b4e3ad36d75e8f7d6b537b240fbf13cdc377f9f))))
(br 54
(br 80
(pk 9 31 0x33878a93c458a329317aecb6ab5f9b3eee92d1194583b4c4d32914017fc9717ddb0d8f150fbde8737962326f6b05e4cf6bfba3dbfa7c9e8bfc77983e4d8b63d8e3bdd91e4b6daf50e709fc5ce45ba3fb647c22ae9f559bc3c93c8b74c0fafe8bd16d178d513d2eab37bfc4844677b27a267fe283e4d88a7bfdca4356b173824960b788f84dabd881a9364691d696e745aef99b93e3d891525aeaec9f749238a62a315d84dffa0eb6f763ce1628ced64f88bff4eeb13faaaac4d9ecbcbb29a7ea2f313dff63d3fef18acd92e7a0f498c5bcccba29ff4b93526451ac869726aecdef2f7a384a175590ce1ba9719229130f25c5e9ebf25d6245291a91d7e39d566f2c52c9e4d372e9bdfc3722f31292f0e85f1cba54372a8a65c9a2af7b1e7fb1bd3c79f12e54d6256f229d46f8731489567d76bd3301)
(br 119
(pk 8 21 0x9dcc8a9135592d75fe4684af52e4f6c87b005317ded99c24bba3ff9268a449b8a4248e70b0c9a2a970f5ef4eeff225d0f63c325363db30e1754cdc1ec7a777d50e0cdec9aba62a586f8662952f765ef32277536f3453ccdb8f2613d07bfd16a8a1ce129a65124f774bc37d26128b2b2bbd61278bca6c792c1ebaf6298b986f614ca9dd77b361e96670a7a71c5e3dddd9c7b6887a2ff7336de3127)
(br 214
(pk 9 30 0x4cefe5bd764c1e0fbfb6556174b8a8bc5d31ff12612ddaf4d1ba7f7bd2e665cd7e3dcb65cdfe2297370cc6e8c3757813cdfea3d3bcf9b2819941222522cb02662e9fc8e5749f9b1e9f7bfcb653baedec1f03dbe66bb4eed96cc2eab259bc67ff0c514ff3f8dfc86ed98c6ef2779f322da37c2afa5d7adcea6c02b49bd9c5eff4ca4695dbe476da148a9dd7dddcbbdfe1899cf40d73bb7a05764cf7ff49e5d9751e2f6caef4faacf2fe2a5dbb5dcae9e8cc386541359357e937491d7a12221a952b8ff93155ea6555afcfe97f75dc61f7664e3cf9865ecdeba6ccb85c54b0a9b42c9846fe029e9e7fe279f4f227827ce0507189bcf7cf914818fa25dde1befa65115d9ef3218c3976665dffe6ccee4093a7ae4451c25dfbc1ef1c96ab6f8e7226bbbcc6e44232ebf0c4669e2f13a7bf5)
(br 105
(pk 7 16 0xcc6e334fcd96cfe9943722d76f62f117b21b9adfe9eddcab3e09407de2e6d95db370e084dcb63fa5379ac6635c3fbdff74811f1bcd6ff9dc3303b35bfeed3bb646e64d95d7bd7627199bc8a838c5ee1799b0090888b9b94e13daef5dcde6ece81194b)
(pk 9 30 0x199122bfcde8101f75075274b7af49e4b333940b66572a4ad26f2e61de46571392dfe64d5b5c45ac61c8cc6789c2ec792c3b3fa773795dffe618a2b38667c22b0c38ded9c506cdd9ea2c8cfe3713613d7e6f3fe6d32eda1c8a816d747613d1043fe6d9c8a8b40d1e1ac33ba270bb1ebb2595d9c925d889eca87f4ce8562b2556bbc3bdbf3d11db786e44cd951be1d11e8b40ec6585c20e5748e2752574b85d561d9fd3b8476cd66f1538e8522a1dff771fcba672627ad903cff9b2eec6f1db313efce48987d3bb38aaa26f6299b333850e994494ffb8ce350ff3ff15ef5e9beea5d7789b18aae7adf4eeaa38efe570ce1d328924f6ee8b4f9c2bf2f0672e2395179bc9a7fb5afd7aab174bd7671d26ab19874f86aaa6e5f8f855fc2e0591c47752ddc93e970ba3417cbab8e48c2eff178dc88a45e375faf4fe42c30f8a5cb4c2f06aa4691d5fbecbd2b9928e8a0cc9a4574399f26aacd60f6f9fdfeba9e25d937866872f851ecff371522c8a1738e557f8cce43d54577bfb647f9e88ede19978df0e43cf9c299449f701)))))
(br 224
(br 113
(pk 8 26 0x9740ac530b443e06456190eb6752127cf754f15539cab8f08f550c0f3a88a68333dff37954651a23b149ec6a7711298aaade711e04233e58a5b58564c69aa878df30b449706bb268c8964425cf5e55f4eedfff3f9cad5269f4a0ccb8f6e5261261ea5558d38edf5b2290232932275c1cebab27b8f58ad6f44ee977b3fbdeb17fad5d61ee0ebbd6affab13d39ee8bb3d468bc24b79efdf01f8a938731593d3790929fe73aaa1c236a49cf8b60b4ee6fd5032592b59272e19bd2e976f5ee70a4d55be6b3abfcde4b8125ce7ac410ff9ee2bce931efc9143c3762abfc6a8ee395d0a40cb92c5d92d3f613ab8cae49d893ee50e941abd8b70a1f234ae71c8ab15adeed7)
(br 185
(br 24
(pk 7 28 0x8864e5496cc6553755a64b7b3971a3ddf88eea249a7efa72c568d1504793d87144528ab495cb143b8e148e9d51f208e3cef14c285b3758ad5e652c6a056917afcd3a988f41498c6a3f58e50dee0b3dc6f3726a344914ad576bf40a7dac29f2c28e44eee40d567c2e6f750f3e6e7b0e6a69c4575e30cb957ec6aed07550ead963260f1ee06f4855d85d558d43a5)
(pk 9 28 0x378bac69b83cfe2ef873a72a9ada4c9e9ceb575afc490e71718dcd89262b16de449698e72681afd3bad4fe22bbde217498478a637810d5ee71d26173d92d1a2051cfe557a1b8fe745dd1c5c235b16d29fd7e06d35ea590e544b933adbe7c758aa773f9105d2c5e11b508c3bcae87b3a6f2b82c940c1e1ce6eb56b0a4e8cf6353b90928771ecbc0edfda6c307aaded8e8afce395d8a4d19e9f23235ee4a32df589149322f29dd6a9e97a452519796fa4eec9f8711f59bc2e8cbddbef6d3bd2686bca450595cea4ee44dff25fc993f3d43ad4de30ca4c9bec4c53da302f3d469d10e3ddff291b4d765aa69bda24a6ee44b110b73d4fb1a7f87759ca9a1d431fcf77e16d49ad5f4a0ebfda88e2e933ae0487bd0dfb08abd916bae31abdd26557f2295c7f4693f3d5a8498712da6e5689bd7ebabb22a324d28f6bb036291abf2b915ee0b125a6e323689bc964a6ee441))
(pk 9 25 0x251e163cea4258dfd5588a1ef79ccf555027b204a8f77a23df90ed67f4984a0cf2e58a8116d1cf20339c765cea6e4f4d6376f1ac258bdcb5f68a4c6f2e552ad310ca6e2f69a4d65156192d56ab7a73623364b036995f671fdec64dc11e43bff65763d9d0ddbc2dcf5145399417cf496464f2be28b77a2991e04813367b9eaaaac9e7f0930ebd22b905e25d7c6f2ec35947b836b699654bde9ca219737e899b45b1bec527917aa5e5ec64ea6e45125261b9d0eaa423c81aac69e61d8a170bde46ede16187976992fd65712a5a7c52f27b5e8f73e4a1af2b4c5eb65d3fa0439dec969f46258b9d6f29e99cba6e813fad5c9a745f31d674295b3a9ba771ce43a593d3dd589737ba1d0ddfc5b9f25896a53b86f749aabe52a8b8b64fa3555f92af48ae53fc7)))
(br 254
(br 113
(pk 8 20 0x12d55586496256b3d4087b32a633e180f1376294d2ebcebb2a04b38aad5eebbbd1effa5d258a93dff49ac5ef2e3d9bdfec57b94c51964c4baed4b6c8f02248aad56c530a96c9a3dc0a7a460f7f9922bdd3c40a4ef5e4676b25903b6709350ec692914eaf7223faad26157b2292776629ed276537cf823a13a8d44fa1e949a07dda2ca62a22136eed4dfaa55cf89604bc07cb81f8d63de7239bd56299979eb)
(br 185
(pk 8 24 0x27a174397e174ef55ca1d2a22b55d4995ce9e8c89526b059262e4d151accf5446b093a63494bd864996e4a0f544885f6a3d91d9b3392ad7ac57daf6229c08c59e8e88aac86934083b4ee4f5b04717eb19634172d87934d68149cf96afe1144ae82589b135bcc748556814f9d548f33a48935830124bb14090aa83bb5a7d4d73894742556935db16a225eb5a975d6e5bf14a688b09279d48806a5eebb558eb0cea456891a5daa4d092fd0b144f9f1ff7c456ab63d9289ce395cdea6c8a857bed73712919d555ee6ff937facab7a29c99ee2e9f6189e446f917f268f69f9dc6193ce92aed888e22c33f95116c5b522b9)
(br 221
(pk 8 20 0x5509c8481278bb1ab5eb72846961892ce85d0e93972a4ad9ede57ef33af7319379e70ecd99c7b8122640c9b90ca7afe1d554dfd675f9115aa7c4f5b3fd045b0b9fd025e19ca67f723fcf45f74bd1fc0b3dfca0f6297b1a7bed9e70e232e5ea93a4849a3a4b5f9ace39d4a53d3e4bf59e635a7a7d728904b79e44af7b95ecdb2f14d48f73e1d59c3b1249e915b370dcf262bbd55d6474ca0edb5d56813945)
(pk 8 22 0x1b231be59b0767b97bfc4915cd16a4dc292fc537a4c64538125c07fb9490a5cdc5e460bd1647076f3fe299cde95d3bb389ea351454f26f39151d49a654083b872a929d29307aade85509650b2a24a0b178acb8a6de73620eaedb257791257e8b68b4e533dc53ee5315f6fcb4e0ec5ef6ff27a33ffa4de639da707672622488dc55e9b88b32796f1a7538119b2f324f28d54523bcbb0cb2e886eb094f6d26504c80dac9eb788ebdd3d88f762bce7acdc3846a9a2df6096c2f7749669f3942b253ea2cd94b5d4baf424dd5ce9dcf77274df89efbcf907bb34f77324ca7d7b1eef6ff313dc6abf5aae9c9eef6f34f92531314e0433a2cb9c5b9164a2a1199b12ccbd350e5ec6ebd66c0c4f2a6f1aa90c5d4cdff8a702b5eb27))))
(br 113
(pk 8 25 0x1e6f126a896874f894588beb27d4c13023791be562552a552f070bda5ac5540c3d2dda2121eff3acca30be1cb61dc84565c8125dfe7f229958aacde2f4f91a9a09589364cd994f6b8975322db5d3d55ac5fe9f6880f5368bfd3d4981e8b5b204492a4f61c88a6ab6a14891be7ac34f888bc53eb14d6e7fd8aa95f43aaaec45a212c692fd6327f61935269dd3e37eab787ad529d645845fd553091556b1618e5629a192a299754908a914d145aab0dee83ad956fea067c4f40ac71e5ddade8a46fb78de674ee535b49bce8b6292c13020cf9ed8866be25e190254324a0c19db5d7b9140de64bab0524bc54701a5114094cbc2f9f6b)
(br 185
(pk 9 28 0x1fe1c2e7b27bae137960edf49abe06c3555d629d31a5e35dabc83c93d918d9eb7d88ab7b815f8747bd95587768841caaad8888775d55b1a3143b14cb0d7ebb07a06f411173fa05273e468de13c5555482c4576421dc966f62992ae0495e64f61cd3c98f7e40ede68766d766f62bce346329d9f171b9bdbae7708b877f1e4161d914e3ad2db42bdcdeaa93dae242ecf4c4fefaa650e936cdb153ba0526daeb607b6cf9489b75576c576874fb0c848d21e611bdd4ab05a682f290792d2831a26d94164a569cdfa92a58643628179895fd3e4f4ff0ebb14c8b4f9feacb16dd527b5112553d9d4a5d2ebbf1e44aaaed309346abf2c5acaa8ecea6fdae13c2f7f5f90a5b15b21efc9d206ac21d105b0c0d567523ba481bf55bad31e71adf8713c74440e7d6ab66e40afd3b934440d6225933dcb69eb95540c1675238abc91a45ba5f8f6479dd26333e10153dbd27b0c0de4ea170e91366e93554951d9bd0e5fa7cb19dc9a675d499bc95161d61ba4960b3a85c45e72519ebb2d9bc63be40bf93d2d88da87b2246bcf6882cc312f7329396a8fe944fcb64d5d8a76a6f12dd229bb9)
(br 221
(pk 9 27 0x87bd2555baeb2684909d62e62cb8f73b90e45f50f77e225b18ad2ba4b94c2e4e40aed074b8892915c903e74653c987fd115ea5de7d6f38bc815b09339d3ac3c45b79732fc814a4d5e8e72121a5c4bc1c967721d6d01417ddcd8c59e9ec3d93b14e4cfd68986f4583af625aace77d558acdf596f1e13667c690f6a796b21dfc4b26394ee39db64a972d8bd267f66c899ad541ec51937ad58d43ed73fad30b92d8f05efc3daef2605b5de76cd9b33b1a315a8d914df8a6be295b136f6f71ab1e455a88916e408b97bf27f0767b0e9e79278e61c856a22d8d5517afd2632fe093f93872f7a643b79c64d17a82c69acebe5179f0f20b1251af4e9092a04d11ce17a55f89f7a3fa10314e1ce93b743f9d223fd58f79deb0f6fe3fcfb0c84944956d65202ca7e6de75045fd7e3fe99d60d2e4b92dd13d2f7ab522b925c5ef732dc7fbd22949d4d642b5729bd34294a75268480d09e7447bd31ff1e5d97149d48a7c9eda9e569dae79e5102f6595167bd6e40e8885ade47fe54f5b37)
(br 176
(pk 9 30 0xf60e47bd979febd976195d4b660f5de2c7949a0b3a818a97889be2eab7d47bc78ce739bf766cb588ede5ddacf453263db919de4446239c208bfcc7b7f0523579ec3136749ad30bbfa46069709254992ec5fe27811e74fee93a52991e589537963268b0f64f23bfaf2727494d6933a9bd74ae620d4ae8538ed3bcf6983b74b7cc8f11618492877b1bd27a1e657edae5f8c9fd273e04a5cea08f268191cfe29f91119155ab9812bef75db45756ad361ba45e223529268242cd675156df2baf475e7b4d30819ac26c50749aecdeff5ff280b79e4ad30312091145f98b17bdae09791ec89340dc9308e52f11558ca0ebbbd33f06f389a9526d197372c4bb1624487075f81962245e995fab9cb907753a1eeff1ecd92fe4b13979e0b55bea06839b863fe04baed97bd3c1e9dde73aafd9cde1cbdaad8f152185cdefff30472e12677b0b92abe4779153aba44604bd5f8dd763df9378962e69d1cb09162422ea05ded28bb9d22c964b9b96379aadd7c7826ec43dffbe79b5eb)
(pk 9 23 0x2a91447f2bb0581b0c81526e437f8475b4208f3d35b0c1dff8b875172f3fc4b3723b2bb4d7a0f3fd4892230ec1cffe532f498ca774a231bbde812bb44f2a629bf2d89efe124bc373a321bc9cb8a9bc216f3f8ea4dd74ca810770e22c1d95ce5556cb3fbd2311a15ee3dcb87711d0aa35f0cecda6725e9514858af8602c6e9397394a1b82d3b9156569b0dd279e1de5bd6cce908f21117fe6b152f14dbec4f7062e3458468b0bd4c1e2dde875c9a7aaab7b124dc9ea28a611ec50b637191782e74a54b9ac1aae7bfe0dda769bdbfca669895ff3d298eb0cea6b1eeaf98ff5b0f3fd08a67b972afb97a7f832f12aba93cb78719ad4dcf5614995d16ebb14648a471d5ea6540c388b391ef00527909b948574f3b2ec32357bd078771b92cb9156512847874974ccdacc4ae1618cffed9909797b6a13f9313d432d56b1adbec6fb))))))))))
(br 106
(br 174
(br 155
(br 186
(pk 5 14 0x5dca20f5941355429592161c1f521eb96f7215cf6b247)
(br 218
(pk 7 18 0xe5fe0f198c99c7ca5652579e09934e7030329e3ac805d2aa1ac38f209528b07c6643f69fdf53d9c8dccbac4f0a75e9cf14f4f332d826baa40278fd2570ccbc331f21dfc2f4d32c5197c7bf3cb194f37ee412575fb4c64dc1f6589fad186a0d1d6d73faace40da6f85d6d3826bed550aaf)
(br 50
(pk 6 17 0x18ff27191da6e48c4e718b997ee27b1ed64498715e0c5799926fe48f1f15fc652c78495c3d035dd9673c6ba1ca8abe4e9461dc7b521900c3bdc138509fea5d2f)
(br 234
(pk 9 28 0x3a48342ab6188f51e68e04a946189906e48657abcc2f96e42a7999ccbe518df08771ab4e476e73241ebc75f6e91dee79e663009da493c79941f67091ea1255e1c0a92c6612f3c1ae526a3d0e5dd74939217e3012e682e305afc9c4f04d9674c29d0483f7e43adb644e57ef9ef3942bc7252174a6543b4e277f073e5ed5556cb15e721a3ad8c1323893ee5d3cebbbf3396d56df3f87c64dc55f9bc9e72cbc670ce582b96e971868c44e709c72619249e7cc0265fb9d252aa124d3a5d57ff37d6517e3ec76f138fcf008ebde12ff2b9849388fee573cc2ce787aaeef333bfc5518346724e489f8f1192c1eff55e90ebfe650a6f70a79e5f5893c90ce24e4994ca7f0030e0ff33841df778c4feb2c1edf3f92ce17ba4deccb3708e73d0b9279c0aab192b892bbc3d1fce496f749bda790e0d2f0e7bdc8f920d5d42aef3a03724aef77c3fe33f58edc9bb97e5227768d7748d447f717892708495ce7a1462933d559)
(pk 8 26 0x313911973827ba7aefd54ebd112d7eabe4bf2bdfe335d82c24963d2b813fe74df3faec38209edd65e19e1c926c7ee4ca1a43c9e48e4bec27708e4c4ce09bd8e7c9f5337fa1c2cb71ab45a64b233fc4b332bc4fbfb28a5be8e3ea66463a1a19f997e2f1d7f0f95c72bb0981f2a5dd2c2e3ac7f91fcdc727f1bbcb7fa410a7f8f0f9251e397b124e1439e6663d84eef18d38cd741f5704c1df3768b9f917e2be6872509722bcbc6ef7041d8f24d70ab0054aaa38495d260d18e4ab209bf35dc4f9679327fd0e333285)))))
(pk 9 34 0x1cb7dfd06dfb596cc75860cbf877f9d53e3505ca8cdb6051954f93a99b0d7624d3aa48d5b67519da866fe3c832dc6a52336df48574c1257a17ddc609270aae45d3c52d613a68d608fa7c9719d4c94f4f96eafaadfea4ff5785c45fb9cf1493b66db42a1178bf06aa42db719ec9ee9428eb4c3e4d391517ad7ac0b9351c2af97bbad1d088e0df52ef9609fca34980fd5619d4d64d477d4e7b66cdc3b6da6238502db6d328a189e1be0c429ea4ba872b92cd8320d5e1579eb2fa8429f962bf8c1bad8f90e5e39eb698eb124e7f8bc5cc904c289cba1284d99c8b9d2ff553fe1464e42eb5199968625858a434ea23abce9d64bacb5b83f23388c5e43b384aa83c12b73a9742c8785688311e98e4249cae57974c84fc62dda8aaa465d22f4f3f9545ca243863832890ce357bac8fb694bf1ec3eed2592b36cb69dd5a8053e5d37199fc07ae93b6635c02cbf7068761cff321a965cb0fbaca8cb060f7bbac515dc28ff0f8a3c62f176d))
(br 111
(pk 7 29 0x277c2bba9b4291f9278bc54b1bad92b08b99c2935f60966724af3aabe46ce6410d51e65ad377458f518851d988c67ea0691a2828cbab465e428912281a54149ac84ca2d755b9665abc0457862bb928e0a65c5123956e8888eeafab2c2ada02e551589de792ab2192172c8bb7dae3)
(br 121
(br 101
(pk 0 0 0x0)
(br 24
(pk 6 11 0x7f2255f5aed11e2f438f79b79f7f2444e2d32ea6eb192277b470692e27248ca1d3c5345)
(pk 9 33 0x2f1e764832f6895c640187239aeb4e554db74ad2226c4788f0044ebbfd08e44bacf763d9ea37c9f8c7b1789c7ae599b2ec3b6672aa47f71c806fcbfeb31e2ddd7bd54738347a849bd77e4bd413f5b25f963df51c9ead31cc3846f464496f9ac9a08f69edd6af91db57e3912aa9e14ee88cb6bd36ab5e7aac88350f0a178ed5322aafe14dfc4e0ec1e24aeced23f24a1cbdf9db61ee9ef6f3c6092477c76a1d4cf51be9e2492b2d76a0dd3fb562bf758a4d369c28749ab4b63d41a2bbf979e597d72e3dfe5daf73fbac1f339125ee80c4529e4f51dacd84126b0dcad3a1405970e192729fa3b6d593c88b2dee87239666f4209569b42999d19ac95ee6d6895d7ebd5571dd37d5e26c2ffe8a4f532fc8f3771e0ceb6f684137a8253c037b27c284fd61b48577a7aeef306a1c940247037f31e0093485b69e795d2dbd89fc6249a2cbeb2eb6ab55657cdaad7597867933841ec7bfa12571979bfcb8f29672399763d9623d5825b9edbec37deeee7a8f749f6c386ddf25bf9145879c383547bea32578c5695699d7ea61b7b6e89c873d5c6472145)))
(br 100
(pk 8 26 0xce5cba2f4cef20b61b696e11f3c864d217a48e8cd6aa23a1f78a47ccc0ced455b05574450740a756cc3ef24533f397764edab3de2fb22015d034ab6fb57eebbf976b42e4b1d2517618e71d5fa0519bde4b85c55cb85fb5b32a26d11e3de9b8c171dba248f63a4e03bf2ded8aab0692dd71ec3b619960226c183d092bd44ebaf64b8097a86a4838f617f2bbaad11e7bf3f0f6c539ed3e5882270f92d263175c748e24bce442af3fd41d3de49ba83bce749258885dd77d5e59db5c83b3f257f0239b791d33ac56eb9cf7d25a753f71b6b80a2b91c8e5fc96430bab556879f)
(br 113
(pk 9 32 0xba6d391c9b64d96eb03bbb1b52cf31211a9b79da7b7f0bacef624aec8adb428f7c65e8090eb21aae92ab22ded7174da2a4b064f2290b2d776914cfe7a8f2255328b4e2adb53f5de3d5f562b8d971f4532ebdbeacb0ac3ddd9fc336f7d69376b6cfeaa542aae49bb5b6cb79978a6eb123fad8dbafdd9708a5c844e4d37a7c3ebb69dee451eadb470df7bded8b74325ed862a817cd9c7a9c21cbdf5bea39386ecbb0a077da45a3c0ac027f238688c25269f5a58a972f31da21e9353e33c550a4f66c2afe126ffbd8f7b88977c98a95ec6fbdbce8e3d85ceea58028a02f677b2ba0e4f975abcfd63d80374de4b249b1e584908c8a0e4f6588f265dc6e96fb1e76b7a4cb6bb7607a454656562663b59006d29b984a7cae7bf1494454771c7d12672f312ba4d178fef327e17a9e932e24a0ee97bca6d9a61269d4dadf7bbb4f9168f17ab7c4963eec9aed49ae9fcde7a8728e1a8b)
(br 107
(pk 7 22 0x9535f90eda8ae379e578132711bd85c8468bdcb88d29751c53bb887532268bdf2e4b6991486068515e450ee4ba4e39fe9c21ec8ae7ae026cfd8f41cdfe6f7924972325238f775d713ddca9da051012504cae12450bf6a78f522622e323868114454c87c76df68a8f51b6d24a57b8de713bae4704cf73e2f1d)
(br 109
(pk 6 25 0x3b4472fded47a14947b272fc9276a314e1dcad53c86064229abc49e3c3e4385d766d56b4462b523a7f8e1ebae2e6ae69949ae424f3272abd90c0c755639c496c613)
(br 60
(pk 9 30 0x21463e140db247741db66f6fa8926cca298989b7191c463da55e9b44763e5d7a83d876fb1de315a30f9cfcb136e30a94c5c47567242f5522a1f7b9718ac4649c92f5579d42e3decd8f25e147b126e8baf6f3cc763da76ccaf4285f4c473a6d2ba788ccd855744fd136935ee5c4f5ff908bc94711bc833b55c04249a7cb2225c8ef63db8d4c476b9566763d0ad975c11c5e27e4abf18dea72f676f963eecbffa9c6741af3f584407d75ed3c55185c4d8195cc57bde7eb18b1e75f5c5dbdc280ef8d5e6f0687b7244cdec7f93d4024e7e4121559bfb45dbd715d718be9213f994ae6745b6ba9fb8da76cdb63d61c3665deddaf246d9a15e39575a6d3791338d291d0e559c6477e4af79591cef399c3be49779533b5bced44d0f92ba4be5ef872a63d42ee32390c8462ebb2d145f9072af7dda6d1b213be737ed9f58e52bcef6cd8bb6c9358f3a87af673e45ea79198a62611bb52d9cde0923bc7744d915964eb5)
(br 86
(pk 6 28 0x23e94ee87c455ad93cdc88bab218727aecf7dafa483d2e6c575df51eaeb66c15b6d4fc73c3241725b25b6c3e8ce7aad7569ed7b95e27d8c83eb36ed708d8c3b471b3d7a7)
(br 123
(pk 8 34 0x25cc785cdabd6c805748c0985f364bf6a8f4f05d4c1dbaebc29da0c66e1d8a12531ce4aed225d2bcb64d092294c3ebb218e92e4a2e06bbfc847745cce15de4e230279b3d4439125914671747d22643092513aefeb2624826e6d300e6c253d929947ca5c699467bfa12c353f41c8a0bf967098e73242ea6437d4172ecb90db5da78f1e5b2698ba784a0ecfd86f66f55975e47385d864d559d48a6df39b2bb8a7be8f19c1897c93df5c53220f85ce9db0fe679c2497461a119b58fc96d91445433cfea0608a8bf33d81f688a4e13d1ed8d7606c39e4547488f57ba3811f252f74287c4ead2f5d9035184d47b15564b25c923abb36f581323797d5478f525b1473aec4387b5)
(pk 8 27 0x5ee17f4f3f2222d74caeb2bc4edae26c159d62ec26eb1f53f1bc9caf6703f3621c8a42225704c3e2709ed4f1eabbc22ecf5d8a339e7e5ef2266d056cdbd87b1d228c47b798eecf5d1e04fea1bf0e2895e27237d254fdf5f37182b51e3d577baec51c2f75655839d77cde72b8e92da753f47d056bb7180beabbd8a3db3bae2286ce1c62e15de857d47d9b64bde7b1382b79d564f6c6f309924f1c00b7ab42e09a8f63f7c74af0d0bd737da6f93026bf026daf7b364af24b027758a5bb5)))))))))))
(br 178
(br 206
(pk 9 30 0xf20c96dfd5617368aab45e9ddb2f62b47b435513991ea42b53c8bf59d6931d1246eb59f09b173ff628233692bd81dbf567bea3dabd8a469084ea494de4ee89d8439c9b394d4b308a318aaacf3fa0292c0764fbee9009823c55ec7c8d0687af78949cfacee3de292c85d3a32a3e817ad151ba61293684af64e429e66c40f1ab4cb355378c5c646908347b9a14f9490def67b148c9f2259fd62f2d998462c43b1f6c6134ee37c98cc73a3e8346d535dd8b0e718abdca5e555d24a4246df85b1155215585d5a2ad97b04d3eeb7f8ccda12f4afc3e5b19b4c8d36d9e18c3b15f5f315a2317eb07633699d6ab221dbf1cf91e489b8af13ff8e61cad7fa3418cfbac137b8cc9376368da5bb3cff4af2bf1e7e45e6d7fb8c8da66e1ba10dd1aad6c82331336f1288e321a91db4ab5a5983235c679a123b11fa7f15395aab5fe337bdb26f5458a7a827b107b15c6f2c7ad47abdc8cfd234262984187ba719fa8a1108e4decb31aae8f686bb1eeb50ad30f69418ce8471bdb6aa8ce5dbd90c86cf00d74daf7690e8271f58a79457d4629baeefc5357de787da774b4c0cb37c2b4bdcfe85368d41dacf87cd)
(br 95
(pk 8 25 0x15f068ee366a4c368be9fa53ab4c850a4690c2ebb96d7e1ed1c2dffa66c4a5b7b0f01b4911cd4a5e4e5559c2383299fb6914fd69cdd44b1c52830a16ded6233e6da2e362a34dcab35950af4287c23952545e6c9ef688a62e329892104f6662ab6aedb2ab37a9f83ca486469c8da742ebf3221a303e6d0301d52569a16c48eb4114dd3dcdb7de78410fd22f9a1467642bda3a5d9173445e288a8d29b4c8ffc8508b545e722a394a7f1bab5279b3cecf3683b29c39678d62d26da095e0edd2b0b45299cb0df83138978c063e55435586eea0d60c6fe787d8ae31399d564322bfeb4504a52b150f772b43e034abf32554610a0f4a468e9144ffe2e51)
(br 182
(pk 7 22 0x752a59b4eb7d394a77bc5ca5a78c66273b4a59c0fa96920bb684ee5f3470a4defcbff7428bb4588b11059ca907ffa24b961c5b8f7230f9a768a95e52439156b9e210329198a6c42eff75ab43c875df561990edb545fa989e81f9b5789d16ab1fbf51888b24856147eb9eaa3fb7c4752aa0f0999)
(br 218
(pk 9 33 0x16c43114a4f337e426a0a2cf2eaaa037379a6687671eb2bb9fa19bd8a7e169c3fa4529ad5e16d2bfeec4a9a10f6126a613381b4e0ecaf1fad3ddb4a6793a54823e7dbe7f57da74c2c31b934f64ab175bdc7c66cd36aaa3118b1f23eeb1710c0ce957da47bc3b4e6d076e33a94c8dd3e79fff501347a66995e232edbed39a7b6e96895e874f9fc9489ac9dd0c6656da46b063e08c5c7c946eff19a79914c1bf95685dfe0b93c73bcbdc1e5362797ea50070e4d07a5cd19a860b17ac42e32bb95e3b82e6bbb3fd0e1746219981eaada08d6ed103059fad38f8cc876b4fa78ff56983e44c9ad3b4d56f1579b48c28377fac2e3199b4e4b37b8e5e7a929a55582da7271a2afa50fb6da77188ee1c86ab16d490bb9c75d6d3b3c2587c7734462f7e0ce15656b2f841d9fa673ab8d6785eaf7bbea8d)
(br 176
(pk 8 21 0x2523bac7eb91c8dbc62a174f4cead12a9f88fe7ac6bb119bd8feb3bc56393ace347bb19bffea55afdfd768f68b56bfcdb7715a474ef0321b4da77b0183dfe943b9a3318f64a22b036b3788b9301e95b57e126da0f795889e6e9f046c5490c521636e9ded565ce78acb12515e14f94a92bfabfa7e35bc5685368f6629f0784c8b1b9cac466df79e537196272985edda948ed3b946a1738e528d46bbcf2cd7e470ec116943758e6d56f2d39ae9f8e6fc8ee3bbc1a9362081e7b6d7e99)
(pk 9 28 0xe47c6e278b4f921841723d9ba501f3722eb21e3128af7b2a2b5ed3d369fc0f910336ddd542e420d07a389238d679bc8fd7f5176948ffe3dd885bf27b36892105f53318a06999fc7a8928b59f0e03b870fe6ebbd8ab104dedfe53f334689e2ecce3eb1226b323d5aed2b455daab62b95da7c86aaf6a7e0f0aff8d17b53f4a18762f64356a7c1eff1b48f6792a267d444c8622f64f07d2aa908622fd6af08e4ad3299342a4769b690c7b0f579fa6613c6a45c61dc6d0f768446a5ceaadf2342e527fcc2173d9ed35f6249fae78171ff3c5314ed22cf3a5e2b078f8cda6f6198fe3f9b0b9fc8569f866b369cf1c7b1f69aac55a7222556a77498e855ac1f6d1accc7b0f08f9027da12a2c0d3d36acfaaaf8513e1c9f469df09cf04c8a3b2cd6908d844f1198c2e752b3c5519906ef746948bc2e2af242218737df96959e0983b29b8de797e6eff1bc555fbb49a0f55b7ded6937154f8de66ff758478da6af057f93691cddd6331f7d48fcc2d2b0966531ceeb59e46f30a35c1af318804d6d5aeb7faec1a1785f73f4cf4fc20bcf2775d8e85d5af679e334fa63da1066af69dd643215885cdaab5683c8c7c17bfcd))))))
(br 186
(br 95
(br 113
(pk 6 15 0xa2d6234de1e46aae9b13fa5393cad93d4516d4c72f658de9ff76179156a8e24cbc8eafb45fe0b5579119597)
(br 107
(pk 6 20 0x3d27dec653d24748ed31785ee17b5441e6f11a2a650c9c2530f8cf1d37bf454373dc993d870cff8e73413)
(br 119
(pk 7 20 0x252306236a80b504180ea95c56b57aaf91ae3a614fae569c549f55e5359e33f299eacf04ce9a7d1113579712acfd33dea201d688e2a5787cc57a8a0359e59eb4a55e8c4a409f1b350e45420327b2e7e9bde3aa2cd0c61d6792e13358523e977bd6797820a34ad4531aaf8503ed92be5c55a60f836192e84166b0de8d471ed8a7e8313b7a13718176799)
(pk 9 30 0x1fe87a2b37ba4861fe870694472e51152bcf27fcb9c7378aa1d5118fffc52150d3131bdfe7b154995e47dc551ea89c7f71240697727ea2c7bb3cd908d2acf38e87569bdc652fe9b9fa792f3d4ff4bb14fdd33c8f8de1321c137fa4df49545da0ac7a87abb6c8377faa9c90db28d8fc53f4554fd4795e71f3412e1321c3bc9c945febba8f1559ec68877b9458d192312aee5c495f9c92ffe2b8a31a0decaf994718cabf2e6f7f8aa1d09c671978b89e63fccf742d31e694bc3eb55443714549ac1e92e5f5abf314a92e62bcf361c22d5e8623214bc5c2bcdfde082e30fafc2e293772291787c722f763f4c80dee1300d28a9e47d96430b95e72df9b028df68c37cd45053ff067ea1ce42e8e4ba16f4873da990b4c9e57a154fd9b1738a256531820e341fe32b5143172f338e323dd20cf45ea9d44c68f2630e63a5d7e2293df731d1c18c38cb911d0e74f771d1611d7e2f0f8e9c74594cdefd0ccca1eae79fe7ee2817e6dbd8a32b555a5c268d))))
(br 100
(br 113
(pk 8 26 0x1549a090b048f4839c916196e49bfa55e73fb769f13456acb67f07996933958e987e895891b6b98b264a5b6f04519d554848d27a4db5c952e26dc67eb14342287a38f6cd883a90c4164f5b74b0d0290aa957b5b0c4d544218c6aa89fa0f439c74599b9dc299733f46e4464daacde38e8dcb11a0f26a5c4da0e6f3fa18cb224326a5cfe958bef3de29cd924311ef850a52a1bf5d2188a2448e2a91d0a22a0a2d86b146afb17d94d191ac32b9cf214527bc666c856591cc72688bf49b077e284acdbf45562bec4d8c53ddae0e3bf44dafb536a09cfcd88bb1033aa0ee318918a9247557ff828ad273d4fd0afd299fe0ce3249ecf3956b02b0769c5072d5e032a91ed8e18e328af930c42c2e74d1de0f0489ac72b95e2bcab4e15a083c9b718e7f591ecf)
(br 86
(pk 8 31 0x794b9ba7769bdeab56acf1acba48569791e6393c5302b4cde434a71c1283291379e71d1673da65646aa6cc7469197da295e447cca47363531dff3b4a825b64dea6f36b0806517e98edf1ae26c2a2c625782bcc48bda33f23d20ef6b278d7534c4c7f4fd63516d923a62653268353d970a23139e35c3e452bce393611584934c769a1c8e6b21b3ec4299356781889a72cc549a0c6068b5f629abc636259e223f54b2415f7fe3b4779fa7b21918d7720d239da0d4504516422a0f3f40f0d3923b3dacf9e94566ca2c8a8d3a6fc73e1eef1371454928a5c86a2b05b649aa6d18d4fd612bce38c7044b9a337e6c9ec2b7d32a62620fb9b3a88bf4542352aa7550454d753f1ed5e189a3e8c4b1d85b194d920aa28b13676df6425f68a4759ec5eb)
(br 32
(pk 7 18 0x85eb66cfe66e1cde1ac26cf14d3f0311568dec4faa1d77b159c77d83f3286e8a7e99b1b898dcf15e1f0994c6e996c47eb78377ebfa1d592cfff5a4eb3376213f360995ad63e27d3f6410df37620b556f917c72d875c822031f236c64cd90f077c38fd6f04da6337936c4f7911513ce889b907bf81bfe8b)
(br 239
(pk 9 24 0x2cf0c4d69e26d3292cdecd89f0e27f9391cbf89e971138ca29948a6e6980b43e38d717391c748d748973b7a4b945328134501397ad3588d88f6d33af9462f78a92cb67f3783ee44b90a3b23251bacf3588a65b11fb3e870af09a2e8ca25c4bd9f624708d694a79ca652cf27d5841a4d27d73da78571a9b5a57d92ead3790de4a24734e8a3e80a254bff82562977496c961ecdc622a66c63d65a71a87115d26bb11ecb9ceb35cb4a149b1efe9287adcd8184ceabbb1a377598eb0835b27eacf31ae39447c099fab11d7491a7f3afc91c44548a8706cca0aa5c194b31ba7d6904c4bd6bf4ca28abc9e917fd163c9b8a5a2d326d8aeccfc35f50f647b13f836cf7184fb1099633b8c41f6b08d69fd0f10888c67cb3ffc2784e1eef0dc2b2f60993da64db11883d0e1ce9de7c09b7bff1407cafeb7b7935b8cc6ab44f7b719b88a5ce35a18f68d3cb788d07dc90e7c46510e47c898fd971db11161c97ff53)
(br 248
(pk 7 21 0x458970f84ec53e727b218183d3191326ca2370268d7f9592981f14d5f6216926c1e131d873a4dc7b98dfe3bc144890f18afeb0b63af1b3d21c26ab4ee0c48d889b391f0b77a4f51aacaf3ac3c162bea9cf8e06ff45)
(br 257
(pk 9 27 0x10d9f6253078846ee95050a43114f1fd505560fb3ddbfe98989eb30894dc8e3f5967f18a7329157e1121a5c0c8ed679fd0e46a146b831b0a694d30b94deb11fa6b9d60f593facf439c72391ac82a92ac8a67bfa485655e71df49229fa2d729acf31d905512391a5ce4fa3171bfaf27f1b88ec1deeb38e873fa2de78e771e6c8a0efb3ca227d71bdacf0e9ac8672cd9bd30945263d9b853eb852341a473b5142331498dd0e44c099ae6f39eac9fc2b2f6fdfa93b8f7be3a5b0ddc9fc3a6bb143cca18856e6c9e5135908d70781a3b1b9e2b06b644babecf16367a0e3a7eab445132348e235149b1f086c41e9f29915d63fa7c5b37095584d5791ad335d8a79d732895cf8e499169e94d9b5d92c8a59e1a088f91a857e84727d884c3b5a3113c6ed60f13cff3e04cfaa7c3967a7bff77926374b9c8ac8acbda65b13ac3c62ffc5)
(br 266
(pk 8 20 0xe5d635d8bd914e38d57aaf116fd2913d1c57b144947d4caff56b1cae4671aa2a60a955081889155e7ea1cae3523967a348fea69ccdabc8d235646383eb3d5e04f8caca633f4d769d88e8ddf543bfd3132c6cf026b311cc6eb1edfa59f9053289e8ad388aa6641566142787d620f83cd8eb209a73188d2238fd66383e57a823a7f7fbac448fea0279b9948a59fc6079bce5263713c71c7c0ec5ff8a51)
(pk 9 22 0x159226e075141374b146b93c3a22377b031f11346b4ea66f62a9fb6b8a7e742656a5117b41de45b0d1338ee35784d2bcde71c8d592289f4fccd8313d1a7d4565ed4e4c5649e469bdaec423b1bd3f299268a98c22cdd62b23b53f1ae0b7bc1349bf4a7e229bc1c45114dd3186f9b155644f6b38c3dfcb108b623e1b94ce3b8d5e0fac6650d6f1c8db10986e753fe4cd90a27a284e1c22d3210478189b62b8c8508cb1318522b7c54deac88ec57b9e63e34237bd9136c5719c7238f83e12aa43214b83c8a47f1c27d56614a6fdeb117fc2bd280da6e383f0e4d1513efc4c6aca9f8abfc1eeb299723d9e2788face5e5263d9d1cbf846e90ee57bc757c2416579731da66b062a62bc26e905bde6b224513d1b621148d31584ddfe02658a79d40c43e9137f889cca8ecae03b084f099d4aeff220ff58b093f36e3932b1c9798c4f4680ca46ff1592b8920b2cde3d88463193d870ae3ee3a632350148a8b2ee27918c7cb146936e34c6eb2bd9e51))))))))
(br 80
(br 113
(pk 7 27 0xf201f96b2e323526241ec53c83e1c86bb21c3d6a934a2a46851da27fcf28a70b157643cdaacfe4d7f49ebd4b84df22908e5c8d0d13ea935560f5acf44f7c91c479c2c7b15fd4faf4a6b616d4c88859e88a657d4b1535da777183d6a4555f58de6b62bfcb649094a48d6f5d934457a974fbf41bc0ed297cda3976477b)
(br 121
(pk 9 31 0x2a8afbf2951e4aa88899373d032abe2225d5e06d311294ca0655322a1d67b8ce39191c3179378c5cb22a65b17d4f6eb13d96f24769aee5d567ff1cbf252c65d8ab3ce391c8d3d89b3ff696792418eb252f2c51159ee323914cb8725d1df69ef5a7ab4deff2bd1f58a6275ddc31b73385b189f479965ae0acebdaea7ee359e76837ea59f32895ecb12492e6b3d627bc915a9c6848d38e45239fd0e37df9ea18b2c4557937a3292e7fabcb67b3cf8eab37dbcfe80a7e8299ed8b8df52c5ecfd75acf5faac3dd8ba5fd27aa27e88a1d765b79972398a8d00ec5bc228a7f1f0a2b3d0ab522b448d0e4a7f9fd1a062112abde3ad48fc80e82e36989ea4cb2bc896788bc9fa4670a58fdad10723467afe7ad962acf4baa23e7ff58fe2912de25badecf737b91ad65c6461f545a6571125fac8a7e91ec7367586209bbed195ed36e7288a68a4246b6b9fae3f3)
(pk 9 28 0xbec3ae5ce39ff67e58fd468a8e3b3d5eb515f5a9df36365a72e464d8cdcb8ab2d67f980f136c5d68b59ee37d528c75f6f1d67a77799e3f198854459594a22c522a8ac8d56ad3f67ceb25f2d4c97366c526f66c93d32faec56a313ad2b8c8d2293d758b95b3e27a0f358cfb10d05eec4d25b3cebab1f314eb1afe3a38fff33dcb69bcdc626c2dfc963fd2978f6790d5a38eb1468551431472cfa89c22bf144903d6247228abf4214a3ebb12cf8af65a1484948fd6de793595a4c713671fdcaf718a889fa476294ca56c11ec4b1139b5e83d3baed5a3a40caf151142e6c8d6fbcb4c20beb2eab2da7c067e6ca2e5b17f57afaa14de4683d3e5b4a3cf629f2396de556f6131b2096fcb35ad48f7e15f9b27bca5c456a455fa7dfc19bb1378f914b627936c7aac26263852bb4efeac5ef678457f6a3f813b179994b3f2c6fb1956cde624f7cc6f5387)))
(br 120
(br 42
(pk 7 21 0x589734f47f099cffaac406de1e8dd9fb656c6ead6ca6e66f226d8d3be3c3304fdea3f3618cca0fb844f59f770a2fe91dde0fa7b8a0822898ebbdbe314cadcefa9cf237cc468bba4eef699cc28d779b4ef7cb075e76f9fc669e71da739ebba7759e492b5961053291645ab)
(br 238
(pk 8 24 0x23cb27a22cbac576c3156c92c2ab72c759354547851dae70bcf3449115090a66f98890834f2c7a775f6f7aec1eb578e330ef06ab563963539eacaa8ae42cf485aaae66f269190a867f02c665b08b2f357e6fe908aac852148cf4cd0f58ab99bc5b1133269fc874565f88df627a8c1a8539e47452c2bee4c06cb90d3e6f5301244628d6131d2eaa4d29b739cf6590f996139e3124a2cb118fd48539f6795567914acb4d262494ce7bea8d)
(br 152
(pk 5 13 0xab62f26f0982f5656359ea3d773df14c5334ca0f9245359fe6e3)
(pk 9 30 0x37def63d6a6c81e3f629f379fc534bafd762f6ca7c86429e0f7d8e598aac411267a65e285f6628ef544499ea9f8d732d15be7f37a2cb9ce781ae16d74cafaa4c452c67a9f2ef27d3bac53d76249621eab1f045169f9bcdf5fcca18b8423b23a2aeffa8729f8a131ef63cd6b519b63de388a2ec67a9f37a4cfefa8267a8cd97ab1f96df3f8926f9e9cf6d7385f549a2616c7275568a8d71f21a5d4fd1d9fc89f1803452d93c558acb5de995d2433592a5c846ba2fcc6f12e1aae7594fec7bcc3bcde472521ba57788a2d6abb0628a24cfb6ba4dc6661ee0c248ad3bd5cd86752195c8d76d9698c433cde28e96351e49053d31474c532996c70328868eccbbb336cbd90570a42bdd2ea7e0ac86316caec3e5351f69074e594d768bdce63ac2b734f4c5936d718d44f7708a40efb0c70697112153f69ca6312cdb9cac9ae089ba2845629d27a5ce7f0be775598bb22088a2da77cd9fe7c45fa81eb6562df0824fbed18db9c6ba655de3a63b17ccad314488f193e451d4a09d49487ee4528963f51178c3a25be117210e7c07c1d18db9d617b8f55d802a651ae44852edf13fc8b9db2147156c279a31c66cc7857bb7cfe42832e75f60d08235c8ef307f8ecf))))
(br 105
(br 160
(pk 6 16 0x58bfc6b37313a9d3fe7f531faaca29ed3e7fb908d174fcbbd3e131bdfe985629704dd25bd9e04fac4533)
(br 104
(pk 8 24 0x5da29b39604c33123a4cbac47b7f6f8545c2563fbdb9927479cb2d6abb04dd70a9731e6b02c4a912ccc973711d888f59394bc4bda7dc5221a3b453ad5c2b85c2614ae6c4b85507d6f7b0a4c0ca435a73659f18cae63b8e068e105eb9b5932d35a7cd90c9e42bdbcd7da8f228561991508a41f98489b1ed10564507d2ffd1521e305b0905acaf7ff04c55628c63f5a31b73997612c5ecb09ae06503bd844f8eec761b738d7688ddee4d1505a5ceae55b8d415910739b549b48d49abec62a3c8ab0bcc45c6af)
(pk 9 25 0xff094311f5ac29bb8dd6566ee18897cb0413d8fb8deeb09ba654fbfc17eb196621a5b99aef3063fed937977532ef72b10a32e0c7ac7f370ecfad52676b7ac47c11b1594222f4f8b917c7459627213463da3446d9e07ada4b52f37a7de6d64acbaeee53578fd17728e5b8e59e231966ef371dddeddabbc8a469c72ef7ea6263f6dcd1f4131a82b26c11ddb99e61a8c6feb235c67eacf3324d96564af130b440c870a57826ae64b8fd04c195c6b9cf71cb1a501499b8e7b6e768bc5e65116f0abec195ce5c523eaa241237a144f418bccc851f035fd7e931be7b967f7fa8f7bd3ba4fb56a0983fe64f25fc7162514bbfd457d2097d7ee37d8bcc545d168c130a50327ad4fe1726ac41345da508b48b90aa948195e8a077826ed578d769cae7081a7b678b3ffa47c60d7145c779aeebedb9d4d9cf3dd5e1f6b23542aa914f68d10a3705a94c223065261d640c9ac36883f3e35234af239b)))
(pk 8 27 0xb8e337166fff7335484bdd4568c3e5368b949a2becf18f58a7ac9fb2e0b9537a7c0191853565ca2b3c97026af66f8cbba16b2b5ebbf128a273cff458a8264427ad9965e72431563d3e6f74998851431758ccf7cdb0d7ee30cd8e370dfc7034703e4b3e1799a4de628b2caf39e22c8ebf71cbfb3cf6211125370ecb8268d0346e2b53610faa48551dcb8b9de3a8250488950c134f98e45851fe2f6c95dd23a39ccd37152ed5e5df9554bb732e6f2fe7c864510d1c4f098738321b487bc9e6ee32685ce715179ef67826feb1))))))
(br 82
(br 218
(br 155
(br 171
(pk 7 26 0x10e5a4b187df19e9dd291af4f74d0ee7bda4b71d6980145d3b80cbc93bd764f33673566589e687573b2530a336b45a6857b928772ccdc4653ef118afd9ff0761c8ee8bb6246d1725d7e85e5787c726e5712c2918e75eabd7bda2e395a870f95ecb1b99085521f17d884c373ddcdf89a525897afd57d60f4b12f7bc94ae6d38ebad133)
(pk 9 31 0x12a159ad1128f9ff3bb4e063442cd53e82636f5afb5779e07a3422bb6112abc35f73dc95341fab0b60c8d649666cb8e7b85b1ead28affc75d6e369c6aa43a3cf4d5a4a4b41c62854f4bcda93278bd5d35b8f0bb7d747577d942956209e6622f52f12402b1a002e6c998d49841188e71d03c484ec4d3b8d6c104c932aaefcf3018d3f9b3fe97f50742b1ebb25cd337dcf7bf3353cb13d400bda6e04de60142fbcb17236548c99b374cbfe0c9ff8d4fae95d31a1311761b14cab2a77c901eafa7d5dc738e9f32266e935958f07f1b62bf2da772e84c64e576f6116c6d896cf75d9ee6f9a26c672c124fa4cf5073d81f7699462c6979626433fecb331263d991bb1f62723ab2a1d769dc9e4ee5b193304c881f371d63cb1cb5953b8019eb92ee64ab3963d624b79c7844fd7766ce3bdebf33bdf637f88eccc67f306816f7265df5f8e779935a6062f520837347213eb4601c2bfd9246acaf175b8da71a9b5eefd))
(br 145
(pk 5 15 0x37cd66d269dcaf658bc74078366b682efe9fb3e75da86deb4f14dd5e93e8d)
(br 112
(pk 5 13 0x62e4dcd6aabd4ee6f0b8fbfd9635bf4af0ddc7)
(pk 9 32 0x67ad3c256e6bcf368268dce1ce49df1e258cb2de63739c5266b5013460fab465e612d9870cdec67f5b9ab52adac9b627e95e69cb16faac9f125b1eccc1e8cf31fd58a32793eda3e202cca27a1e6658e5c390ed6579fa44329f65ad475e66715e7a0b116667e8dcafbd21c27e74de7e888a4cd0c2f1b2178db62edaf90ec6aad8f099e6de1ce877692eca56805190605cc2b8ac0745666ba9628733b63ad25bce320cf609823dbe9857a8f90eb68d86aa2c419b4493d99dac7b333971af49e7edd2d4b59e9b4ea985965b5c56335569b7d8f279342447fc277ad19e0983c16ab3595ecb1d5a917f9b576ec588bd18b8c6fb955a79b71a1419d53af9e8d08c88bc52149bd3e9df1a0ce5c656990471a7a8e45db5d6a3e31b3d0ecc6bdfc70c7b1f331a9e924799630e3e9f0981f35b1e0f79d892dec870b8ca79fa37dd85e04cb6a56af79c9ec9ee3ba2974b4df0a61269c73a8193dfee34fa34c6807625b87768ba55f0593de6727545aec44f7ff71abc12589b9756c06e5fe0d21cf7372bd5f06b3aed3e4f71e68cb22126f4308daa0bffc01b11499095a85f7418fd72037b01f6272459a43cf999549f589cbfc8aba5))))
(br 54
(pk 0 0 0x0)
(br 94
(pk 6 15 0xc4f61eb56989397c698d1766aec4b3e75b925efc4707990c9c766d0c4bd89108e9f8c4cd9787)
(br 202
(br 212
(pk 7 20 0x7b86a78ee9ab2e6b7180ec4e55cc85d72e9deb0a9b5ef2b0c357508b35bb11dcaf3c45c6a6c6477022643b08f544484ab7a239ea6b11dd51619a6dc62e7032f69f65969c6bad6a6b353a808eb7b4bb357ac3391bdd8f86e3dd17d6758b8befc2ae6b8de7cb9d57a324771cff12f556ac335af4e6c4de3233ba008dbe7a9bc9)
(br 244
(pk 6 20 0x72e49cf1f3241b2d9abed0e9ecb80d8e00abb8cb16b3a992da27b92860cf29ad30ba462becda9eb34aec92239e63d3f083af5b22f1f31d96ba334fbdb342f87463646e02bdbf)
(br 160
(pk 7 19 0xce3a39bb2c6eb1ef6423d41a32c6ad4d671c06cca069f5db73889edfa79ffa1d16cb3dc397b8faed53a977fcf3eb01c38da75330c73d9fb542ee978be1c91742e3e86558f6b537a7d7ef719aa877fed70b666c926a1d6217cb9ee2e842dd082c2ed63add46672b164910755b54deff31c351cf96ab2ad2c733e87e501)
(pk 9 25 0x2fc4f5b45eff759c71916b76b4188b4243de9e3a1866445739e42584fd20e0f335d7b4eeaf804b1327e90aaa2caae3e493eaaf286637721cee963dd64b1d757c7cd9630e72bdca2b19e4ff823c91988278ebd7e9ae3da3b2ac2fbabb068f6e58f0e7ff2d8eb646e19eb047a1dd30b2e25cdc970651671f259b173a14323a7385e32963de347b63d8956bdbf3ac65cad432120f33113279cad53b8ceec299719ad5a24b833a9acda5b392185d7f74bf19096f16220c3801855d98df72682e445ead9f1f1cf0c92f772eeba8d762f1ae3d4de0733d7992d1cbf592ffe11dcbe34ea31c0516bf38e428061f2ce56f81ecb87974f92fbe5dc7832ea1bac33cbdd98f7b19c923df193fe7b0deeda4f2d9b25ef17c2b0a0ebb42b36e375b1e8c17a30fbad3f7a879d6ac20d62e31a93dbed62c32e9a4bac596c91725d76244b9b9930e17bf3368531cae6b71b2d09612275cd))))
(br 242
(pk 8 24 0xeba21cf75bdabd5f12ef7d23de1a1c8e9e8d7212318ef4d482352bcbf73c4abf5dbb759cf5fb65765c6792f3b8560c608cfa5c463b62eb359756266e19b357ebaeaf657d2e1e0c8a91ab0cd0c7e9caf68d25c0ad7ef684e521463598e7f5c041095ef69eb346b91b626995a29848e8b08dd3216392e72f8e321a8ba1c73ee99aaf2b50c688cd1a38505ec6adcec6a957cb72185cc3ebcd9ae945818d1a6e743921519b4a57cb849cab42e5bbc46aa6c1d92fca7531d8600a32191d8af3940586127515e8d31c874dc725cea63a1d5abd23390b993a22a2debee96695e6df7)
(br 206
(br 244
(pk 7 17 0x1f2f4eab526ff4387e5f94de0f25c574c8e6890c7483d8816a53b92f7e2b9d4a38013dcb8cfa4b8aca8377b6691c5575fe87636b5197e3287238ab682e0fa31aa0e47c30f76272368ccbc74326e19dd8afff669e70e443dcb88b4411e2926b4ee07a55738d43ac05ed9ab17f9c71aa1d192f7a13c565dcf5721d628d)
(br 26
(pk 6 15 0x6e79d886f763d83c6e64b147634cd57abf2e43619085c8e2b74de1ec7d9a6f9f31abab666aeff9f0c387bfc53075d918359a976350ebd11747ad4626666afd748e58cb9fa876d)
(br 274
(pk 9 25 0x19a934383441d16479e9479ea320acae6f305da2f6847b66b58bd43ca05c1e8b6d05f4ccd431ec64cdf3056b522335e73d2b9cf38e0d43a4c15e3ca3f6b9e6bf4383d26c7b6b8c90d2e0ac4d91e3e9e68d19c8e0f6d70ef51e6219ab9ce3a1cdeeb2191a8fb8d3f4635d2437b5d239fa4246888a95e71eee1988bc77ba772396ea6d5f0cd088c858fba23433dd1a2c4d1dc71a88d116b47d522909b467fcc229c31d31ab6425706ef6759d5d1998dfffe97775cee136358ebd85c332bd1cfea349f508a6be1ed1ab8904375d195fa7d3b91cf387ab0c878e52ec69cb3baecf3ab3cc784a93f7e87239b76ba3e88f349771c26cc40425095ec3d5608f73c6abd15ce7952d807abbde89c72be575946aa3d7db1a7b9eb345f68bf720ebb0b8ddfe331921a33ac177b4fad53b96cdebb7e49)
(pk 9 25 0x250b52b095e55b9ecd42bf43ba57a35110b9c8943e8ccd255d0babe472bcd75a08ab918cc867e85d6c21a311d095f44468651abe1788a95ebabf57c8edbeead1bafc25e2b0823cfd63b0eef3d5f2dc23290858d40b573af440b6d00cb6123b8e579a257047a7736909fa3e199b4acb9ee7b1256126173d1a1502b467fcc229c31d31ab642570dc377b3aceae8cc0affffa6343b779dc23cf5774b93bf993d469093bab92e7e9c9f49f375877a1dfe3383930d7c4821cf6b0de5d7e19f9815dd3ce1eac321e16fc70f72eba35699e391523954a342e236d1cf579755c35a6dfe43175ed3e9dc9ee34b5332beae8987b150eea4da41d28fd431494957caea6c7cb5c3f5563e2a3adee5c97f319873a525c3d0e4736ed747d10e684d989c71fe26e6f6ffab198f61ec338ee780b1f3507d5d9a19cee4b97707155d19bfc868c814f6ad3f491eda4901))))
(pk 7 17 0x35589175b7d8f0781685864372b4c9f0f099ac497fe83e8c73f4c861ade2beb1e2b0f2c509d6758fac45c041bad8763c560f1b90aeb1c421f2cba272b6fb80f1e14abd3aafce49dc7d1a58bad8f31c1ecd1cf3357)))))))
(br 190
(pk 0 0 0x0)
(br 202
(br 74
(br 121
(pk 8 26 0x1860fca0e0fb9226fbf92c3bbde58b951cf7b44967f1e1090b1e48ad9d61146729f08bf89cea9a03b3c5e27d1b688ed60f0e5b6aaf43f9136b1edf7bd7b8d019c949acb6e97966dd0c4ffa61127ecf094203f7c6b7f792ea1558d37f7bc76aba4137a21537e36bc9cdd8cd5200a0ed0a4b27b4c4ef79caef75d6842fe59f5240d9f83d2f268f32f3abb345679a495c0d5f69908535f631fef2902c280ec23659c57323af791d8d3dee90d51743ed379e995e47d9e72af95c460d615ff8fd23cf6258979550b3f5d8fd5b3cee423c08f3cec4551ddfd76eb6d3de7fab19c33a783d9f90bf88b1e8541cbb8d75b2c75d8990edd975c9d77e0bbd97)
(br 145
(pk 7 25 0x125b9fd065dcb876f49611c06acaae93b99ce4bc1c5547c788f36d3eb3cdde71da41ec699c47395ea5c9e5b559b4cef7991cacd2de5cf1da4b1ac7b446b8e5e58eda2517bcb6a4d92f3f81e84d6ba93)
(br 119
(pk 8 29 0x4b99c173f2bb8e91e0ebd3a4e5391f1d3ef2759e57d7b54e91715f1e93e7364772f49e5c16223c3263313c0d26270b98e29d974b3fcb25c0608f52249711136f48e84232208f11dee1990ebc82e1396a3fcc0ca4e5ebe0b2161dd0ce3c2aa17428195c978caab7133ab2b369f4f4941c621eb2c465cbc2ea95ebae76b4424d61af59fe3c2478fae98f675685c453d0f4664717e3419e825705bde3a5e8bd02dd15e4d8659e2577ec8e70f00b32474b9d2eece33f9ab43d63c015fd07b1a0ee25b43a08f232fb0482767a03cd8c4126675eac27f4e3293d1d18b1cdf30ce9ce33f3acd8cd1c9613f18961ef31784706224befa776731b8f05f2f5bd626aac11e23d5210792d75862f6b)
(pk 8 37 0x23a323e4a43ed3037f5ca0e52d339e7559eaa44d8caf3d9a4f11eac11e749623deb8c84bb1e6055e9d2b877219717bbeb3c6265b1c48bd52e1f632996d1ef814db3e3df561fd65b0839199bd23bdde59a7e85eb9cb40abbd11ef5b6d6328da72bb51ed3e91ce79c78252c5b9f333ad9ceb4be345e8665fac3a8e39f793dee4b5db3473e58f2ad084709eb3ad19d5678b99cb7b213bf5b7c0ca5b28e4f18b2de720f566d2dd68838e67de7279d5e9b556ad07f982736a3b0d3ecd4ee5212ad2db593b8e92e4c637ac9fad31de73afc9ad072daad86931d2f1ef15ee48aade77991c96f763c5e6b1d7f1ad3d1d6cdd))))
(br 174
(pk 9 28 0x13e42723e3a47d5e2af4dd07ebe4b8583cf2589abdfd07aef989d1c25524ae289524dc5ef787acd3e1eb5d992ae75a1abe4bd3fe96189c374d199bc3723df9be37120833e8c4b8bd19bcb67535934bb7e5069fa9b21aee17217b9ee8fac8a45edf0babec3594d25d2d30f8059f95eba373590afd2dc6210932e5789cc974c939199365cde375f8bfe9eb3267ca6caf1f31aff17698ff46eb271971b68b14728ad195dee5b11c9c5e4bae95fe4c7e69ff3e7fe99c92e662b29307b3466753682e91e3e1bdfe6c2f2c532a395907c04bf527517e8e844732f7b8c9ac706f2e2d9ff2e23abc4fd22db1da6791f25d2c4775df8475b19172a9928db4a08045e52199775b1f624bb911a5ccc52bf31c57a58911f36095fb632bcc711eee066c467d233deeff1ce4d8bdd78d3ce697e970fcb)
(br 104
(pk 8 20 0x71f29fe67e44226e3374ac45e8d692156823dd69ddfe3324e15185e9633ad874ce57806d2a3dc72e6b0120abece8c969f65915b41ba30936941688495e5cb71e7d696794b8c73c2579d24e3cd2d744e375bfc2e34ff9e4bbfa3775c96330ef588d2f9637e5c3445a3d3e7386e52c9095a4e929179ac4837e5f8ba5e972d88a32c68f35947aff36eb19b2d3e1e2e9ba7ce4b6bf19bac2ff243213c89aa65ab56a33bc8dd96bd49665c2978489725fdcea0e0119aaada7ccbcd8376d4fa2b8c4ef3e861ba187)
(br 64
(br 234
(pk 8 26 0x15d9b42ac2f856925d7a63725bea463d9413e5c67599208e495ac72685f1a332fb127fcc6da8e8828c6d25c069f94fd5e2ee6c3a65d72711ba86351882752b83ccdbc93f9e17a9fc900ad275c6a399b4b83c27e4a9fb1edf375dbf1e5fe57e488ad43d0789b75c5266274fac5c6eb19c37465b4f19f1e2bdd34fc0d852e64b92e838778190c104756c2e5f7eeaa6390f5a8c1f6f04b6961bf3598d21de97e85eb2c2af0ca68d684ea2c7366f7b9aeafd777c2f7272a8180e58b63726ab6fb21b2410f83ede3a58f9c4e1db506a7d19f0b23c29ff36811f626b470e86d4665e4d6aa9fe92a88e6f7a5d0bdd86de907af4d6c7ad49636dd332c68f07cd64221bd27db56b0e41c2733d636b2c4e87bf45)
(pk 9 27 0x5a48ed143fccd1fc223bbf11aa49ae117c223b335e945d2d311c7943a3e58086e8dd6bd19935a6e953f5c5601539706bfbe6c3300ab962c708eaa3379ea7f4d8037a4761fd5ea7e9b4775877455fdf610ef397e3c28ba8eaf3dd0af33bc23833372e4600df600a1908b9bcf5facc4527023ad95e0d525775d90c2eeb19cb40ab28d779ebf32d77248ec84464f6117a20a9fac2872486619874f90e8a438630dec5d258de8479361114b137ba58d31bef969f0127cb76a00b927efc1bc6e96ad748e9ca7d4d61173eb2148745cd8514f9bd0e491f27d457f08b9a1cb353f10fa8d3bd7a07d16d235deef1caf5f66593ac22cc04094fab41ee94baf50a5795c644e015f6a6598a6fcb0c3e496124859c0b9b14dac85aaac81bad95c663a725988e57882870113bdd2e47c6138b179195f601139d796a62bd36ff4543b3624ab43b))
(pk 0 0 0x0)))))
(br 121
(pk 8 24 0x97959ef7d8962962f2383ed60fad83d7a29ad4f84b5200ae9c681287ac5899112563c965b3fbdef3df0f0aad7a27bb1ff3442f2f787c02eb74b3473df8955a5bba09568e774b369f5e8899d9a1e1f2bae49f2110d8bc8ea257aad468457eeb078bc94239b41c8e9f09ec576afb1ada79e597a4e908f0efb84f5ce7f4babb08e6f489411e4e8c57367fa0f2a49d689a885caf37e3f5c80fb15d9cf584374a67843b561d3943aceb29b5fd5642f3b64bd7ac465049c25d657b11ff1b7a3383d62eb68aece93a12ab1f97)
(br 152
(pk 5 20 0x1aacf52bd2992cb9ada212ad11b16981e8443ee9f5dafcea1f)
(pk 9 32 0x2f4970248fbe4b4f9b592c7ba447bf1517e9f2e2bc4e13e651f9a74942736b581e844b8f91da2e57bd3ecd8a8c58f0b9b71bd6671118e4b6989c952e57c8e1ea613a90c843e33d3b928caca63b0d07eb749ef9f1579b1e726619ba119772e57b0cea0bb91af593d8d25112d8cd7484b1f901edf337f08bca5c797f5fa5c667849658d8d3f42b74321e793a2f6cc980131fdf0b9acc9b2945439df18b1e57b46056698f5db4473aae5d8d11c322f3e196deb1149bcd76b4bd7483ed9bd33be5b9cf688c71720e6a6fe99fae502d754cc37f0cd9e5ed59132705c4b34e8755e1d0137d2947845992741f4fd1a9b5b5de62f930ad524ed675e342552feaad0b1e09138e87817273f9133f473b7c2b83ea6b3cda2bfea7bdca2e5e2056fa9e9569d05ca8df2495facd9c681e08f635ca2abb8e75694c49b22a2974d6e3c0787b74c42b94877212509047b38e736aec98df13a32e09c49ad2ec787be425149cf49a361b3f689091c07ce8d75eacfd3d00546d12536bfabd6709f25a6648765eabc52d60f809904e09a34ee4b7935bdc026231ccd8f7983c1d1ab3ba43e9f5ee57976691b1))))))))))
(br 104
(br 120
(br 172
(pk 9 34 0x499756a1af563d5f619d5be6d7284ab9dd7e3555f62e719c6a0df566c75a7e4bfecfe3698e55bd452cf608d74c7f4fe24bed16b480ce3127555432511db693c63cb83b46749d2674363cf1582b573bf61859b1739597d54fcfe0d43c1bae6b82cd1df663acf1ab15820ec6bb739293f2406ad2579ebf4bc285a1284b48f1558290a8652214f3254d2eb498b9b2f535458bef05328d755b36565f5698d4a61f3065ecf3898a8cc1db15f1b212353f4bf18748612853893d141fbb2a059928ceac35def12b41b4c64e9d3f5a86ba9fb0cea1f2309720fab26491fd4a418445ee70f820b1c7f4b0a61eb20a4e2e6c532ae176c67f92d3030f94ca426fb2f53690ab711f198ed33cf06521f14890c76c6d6b45221114a141659b6c53ca7125359b6240f7391429a3b473b0e932ead64b8dd21f0050cf712925eead4b522114534c760e38a12b41ece17dbc2275e5e764bd52f)
(br 214
(br 137
(pk 8 22 0x970285a728a22ef4fe93f9473f1585aad72f5fc7d616ef1befe229692f3f2f579c24fe4a6984a5864b42dbb1fe7cd6b52a27d589e2a9f35a5ee84b975e90289f1116258a96aca0b0379c2467ad5b2ab0d82a1b85bb5a5d0623672670fa79d4246744c817a44f4bc14469607830be93bbc97cb25cfeb3ef9fc35189c5678bfe62e8d87d5ae925b66b3c0f7fe33a345e28b264b18baef84b322a14a43b9ac9412e4c051d3f11e5896f742bb7f61518a77b20935654bad2d65960b2503bec46fda2c234b9242d68548dd2dce93188630bb6d991)
(pk 9 29 0x3442e9787c361168cab6eb5ee7533b7c4f9786d6a1e92d2934252afe0c2da54f0541b1efe87c9e7f723f87dd37a3def78c2d8ab6cea3a073b0c6fd147f429b3fd188269d80ce72778f1153b6582b25b8ceaec066b0d928de3e7519f1ee525a0ee357f7c48ad598c05fa87463cfa299cf8afaebbdb9c6bbdc31cfc45b4f18528cc706cb1155a8b08b47920331d281e520ac65b18d7234156518b73aefdb16a020b157c2eb9cb6cb36e79d91b4d76323a5b68ad4a5ee0b0fb7dda7d78d0511f9bae0239ab3fb2c8b6d8be6ad98c708a628b31dfd5904feed063b6d9b473f75c45069de6cdca4606b336eb46a230260dcac7612451d6cca09a97c53f18a30185220bf0a2632a2f896cf459d2fdedb4e3953ce24adf03c10cf3b58e5e609895a59e5f3a0aafb5972c6ad3905c13272861e32d3e60c2ce0c566d381fd7389597ed678082fd9e46af8046795a5ef31894427bf628b91731783f3a1734b2148b8cfe4adf6d8822d244545edaeaf804308c4ebef8a2b3fea09f92df503cb53cd91b08892b4e86785897be13013522fb1f744a70aeb6c0c245e3b3b97))
(br 186
(pk 8 20 0x2591475a70798e22838309147f4f9bfea29bb2593187830d59611de17e6c85712afb8b1598a39336310ac1f7031841de209ee85cdbcc033b0517a8c25e094bcec63d9b0ac1f54815a2984a4df07f52148d7d81ad263b364422cd83c225e458a8e2adc1f1c51267d6d305bbc8288b368db9d5f1a8bf6325cfeb9521121ad97a857634a116f96ee5179c5e47a0533c39d8eac971120a8658d8f0acafacb5a19e1fd5067e2f133ddc4d82289668a0f20a5f6aa158d4c72c7f5cb0afe2ac28ecb3e4c54adc1214edee715a78c81431d159b07a5e1ae2098b8d5a347dc548c24c7972c56b3fea07e83a2876d24588ff6cb6f8e50a936892a5d5a1edce35d778e48bee35222a92ab52e356e711587ea931de13)
(br 242
(br 222
(pk 7 20 0x10a28a5d9222526b57e14b99ee8a715f60c6aab56895357a3f72e4a35d3086584fdcbfebc2802e13dcc497b290a21fbe497e8abef94357b83b4631da37bf18229881ecebbde6c506ad2191eccd9cecc7)
(br 32
(pk 7 26 0xc10ac284d87ae9ded3bea98c6a1de030f5df58518fc26714445e4bdc5e17f5f0424ebc288baafaa778b9c5133b4ef0fa22116c9f7f846a1de0da6648a22b18c2a02b3175df54c72ee260861d98eb831aba822f12abf5494ef2b2bd094c6afb05a7145fb450ebe0ab7978c3ae4b0931154c6d1394ef72a15c7617d5fb1ab6bb66333b)
(pk 9 25 0x1790aa425e396e4a19c3c96d3b2ca2b55eb8159d3892e6a0c64a938df603388c74caa034a6b699c50c8569c2ab774a686a428bef369addd24d22fd8434f9c9aaef3a41b36b4b4ebecf7fdf2825438518ecd577aab24d6288492a95fad53bc369492be14ef551d5aad2b7183d7e9144181240451749a8bebed694c6fdaef60b89d7d3971590c023aa2b094b9bd7e55a7851787799ceb92f0a6d5a8490d7bee71458da14a2e14898ac5159aba85142ecc061314298fc4da7154c72580a99596045caf41dad5e6027569d926a98d3bdf57ed181851811b28ce135de8de62f88ebe0928bafc4ce2261013892ea4d443c11a698405d5a77d78c433dc2be27bd560b4e0eee238a9458e36531cf1205431d18af8c71c053af7e026e36890ce50549812866f67e26c050f53ebf19fcc6531a33ae21b8cef0ce5bea8a3a81ac231093d71c615e646c0518adb5db322beb3b)))
(br 188
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 69
(pk 0 0 0x0)
(br 256
(pk 8 22 0x17b8c6238f66e95072455d71159efda7674e910f4d142bf69aef788099d1788833b451cb090a3fb0a39b01e029542b05e0e5c3121eb99b11793679778be18b8cefdc03218e86d92a0b95e2bd6b264aa87c36f3c077e8b0a22476a2c8fba76528a019094888611ea9766d162928aef076b3cd7154eae5156ccac9a86b3b16e52e9c922dfb59e29421679556aa48a496e8b0c2fd85baea90c2afcbb8c62e569b1c63a285f18b8c9de4864a1528b1b7665e9b5b325288ce815e3be4ec517505a5e6719c6ceaab12d84bb2e1259e184ea764b9ab660c7175d3b0ea76df25acaa0abe6228b24c757379e12e53a88bbd45f70e7dc0c3a8acda766b3ab2dbe0f2556bcc8f13)
(pk 8 28 0x10a5f1d9591633131e7420b3621e599d31983b30ee065b08b77ed5f0773b69875e766242cbd39697b8b9c196959852af8553d54c1d9b3698cce1dda7032d84b345825b0834eda6e35ee496922c0dba4942f94b94655cd65069d89e8783611b74e671cb615a7f60bf2e32930fdfd07af531bf6c94ed96749dacefb2d2fd9d53b2241475b369dc660f5cce226a76b3622ff6352dcea01e4e584d9e1666d0db4dfb5e87d5f21afb26a76c172fba28c763b822dd4a63649acda29069de4a6714d9e7b9825567a2ce2352ccc17511644c9f84d70b28310a5c0ca99ec2d3076f8531966fda76b3c448b22f87d)))))))))
(br 100
(br 161
(br 186
(pk 8 29 0xaf0c51df6534c6b19fc6a571732b21deb735a48b53f125c4d778d763a144f9d89ef61edcd583c83846b522de795e2a8a1f3128cacb7ed18c3bcf625895caac7e159becd703d1d8c757231c28c239c53141e31cdbfcb2ec60c60ecb14893fb14158dde72da7c33b50d869dea59d44fdc8a4c5721b6cd9bad03bf17fca48c71fd0f1bbea334faadc98b3b20ef629fecd366cd40ef57bfc66313a49ed7663915be9dd9406fe33f828cc4fc1eff31ccda28778052fb2dc6bb3ed)
(pk 8 29 0xe9d73925ad94b94a51606d11569a7789fa7dfd69dca751d06bea5a7f11b4ef3d18c3e277c2e531db556d98b703c8c014febb2ba3e8b9a0a4b79e3975ef47ee52901e30efaac25d68356336bb3f18e31fced960620c6963a7490fd053396897d73abceab1188cd4da9db6334cc495c875e7b50d48531033f89f66151705adf4b9b42e24ad40f333133bcebb0619f4149fc50c5ed96354c28b1b4fe4f168c4de0e3d9c83d8a6393b3575dacb2c3fa625acb71367e7b6281e669f5d8dcfe8b33f69073fae4ce3abb62bce36768c7fc65ff42d7f52d9f86215aef117ea37198415aa0a7f3d8b2ffddbce67cd8ce2282b149ca764a6d83949713728397b7fa7d766390cd577b015b1b7c0158ae26c829deb4bb44f09ded1639671c94c1652b4808ce8a9dd957d8ef))
(br 175
(pk 8 28 0x2deba7c679348d32abecdbea83b6318b6641c18a34f6c6960f5072264d4ca0c52d7a87cda99547b940b050d8d0c84f6eb9132d1634f4ca00a17cb1b6d45ea9621a5c2e995d7cbd907a6b1893c2e7f3a12c7b7e3ae5eb96e511e976c9ed073f9ad3e390d212c22eaaab278fc15f129719ee6ac9e9db66b54fb3f1dcd5645ba4f8f40d311b006e7ae451391a0ed99ec9e3ace3fa19e3639c1fdd5575cd9673650d6ae59fe2aec4a0d3303189ea44bc1c3576cb628a59c46e43bc0acced8cd4d3eb95a97fe9779b09f83a35da292ee94eea98a0c7566293c856799d57b3035f56cd8acb5d9d4869d80292fb7fc814360fd6db30f5b2bf5685d564b01a76456c6ab4b8c5cbafe7)
(pk 9 38 0x17ab28e44b9496ab048d88ffc1a07db45cff3972bcfad12d560f0dd6c66ff3904adc4622c7d5612bdad2b7c42723f3d862dc8dd40636cce5d25798e62b197a5cd967f869e70d848ebcf65aac18137daf56960b0caf31cf3c18869dbaed88c0c369da6975e7a76c326b6496756d84aad76cb75dcac1ed3fd080c73cb7e7c219cc5fd06da8a4a9710c9e0f69dd29da372834f6fe90ab576db0ef97205bad95a897be0ec1e23c27ffb7c6c81715da5d2be1ecb6fb659cafcf9078289e25dde1b5aa7d286b57c3d3e2d769992fe70cb396cadf4f2d76b16ac0efff5b3ae5d4f370eab483cbaca4ae4330cce8def42b49e1e1d4b46d94ec4be5199cbcec33ceeaab2054d5d85aedeb9d70d41cbb7e4212cce5706a0aab4fa760df55ebae7515f8c85da242358f2d15481bbd3ab956a9daeb643ebbcbacb585b5c67b3f2bcfece25fd4feb68cfe712e0abf19f8d767b056c5cd8ce3555b66855dedb18a767695a62b53f80faebf4ed56d9a2bea14b3aef7d43ddf005b1e280cfaa78685a0d3919bd89e07cb9ec2e9d91afc177218e7e7f8566b5a9d2d5d72b8fc453982d5)))
(br 170
(br 70
(pk 9 32 0xb7eeaa173f9bc11e2d7fa4dbe0ec9ad10a8545b7f9f9bfd6252f1ca90f44becf8896822d8ae1977778ab75fe0b3d9ee46b73a8a4a0eb29d0b3725ba2894898f3979c1b3a5b37998952e0b17a5a725256bbc5d624877fc9733465e953585ebe0a4af4d42e312cdca47601326be29d38b34a3900a311df62ef1918cce5155c75f4e4a5a54cf63568bcec31ece9755c8a2a0c723a0cce4049346ae02d8a729455e2233bee23066f8e48bc64a64f5d5f550f2ca0adecf7ed125e8bd74f1a512ba8bd35af9611241da30c4564d55cb2bd80cb60b09166ae35150b88e49392e0795c8a5dde81e741e9a9345e33cb4d65fafb4b8ab0ce906b60da503dede70b85bba7579c0c5d0dfbdf97efe0b61b4e57023c362e69d349406bb2ee45a577dcae1b3a9085c52bbc6c32cba75b98bc068aaf8a52ff97e5b6f83c0cbf52bb018db0d4106d34bb373dd155f2517ecc3798baec55d8d4f6d9eb71)
(br 78
(pk 8 26 0x212d2ea4a6b5e9935424aa2ea7b1d82caee26b135a6ab7aaf8484ef729b4cd68657482f24a84ff7bec37a08b60e1eb7db2bb5513f1cdd3a9c4d616ff472b65d371c87820cf92a902ab7712979e0b5569d0af12fcc4d64d648496d1416b94fb159f83c0156a526b257f436441be9ebaa5e722988a72485828a4d4945513cb4c592451a8dfdc45630b53e72df85c532e5e3a86cd609447cf83ce24a0de7e1525d3ee9760bdd2fff0e26a4557de2f3dca7525555f89d82d3966c9092e97831ca227ba50780576af91554b3628e5f157c93a9c50a390458f2d0bad52cc4c93daed8ab5cffac397281af494450a454b6f8afa10ba5dbe3c262b56c977265d9b86d56ef)
(br 30
(br 112
(pk 7 22 0x2213dec7b1e8883a5f3336bdd9fda3d0725f152c17ded8cad8c73af5ab1fd762e2305c7ec51b1b036d8bd6541c849aaa1755b635db3697ff12d9b7097af7584661b298a622598c5768c53ff0baa81e498a3155b78ab7bd908a0e39d8ad95dafc363fa969e177faaa55a8afe7)
(br 125
(pk 8 23 0x89e741d3dec624bf4af43971751d76c9fa09ca121679ce5b60c717f03f114635f6712f9ecdcfb685570883f4f59857bd0fc0b11944825fcd60fe5cdeff773156f63a6f5c9ac33971edfc72b30b82fb9ff2927baf5b657231383b3502f893a88b951f8a233055c55615a97ab3298185cd792749fbd4723abbf644f4a054ede9d485fe6b25ba15cd85aa53c3f7b93413a7749d416d95aafc9f225997ded9ff8a6f27c5c2d70a5d75e7bb)
(pk 8 25 0x18f2e82fbb8abbcba749edaffe7092e6207b12baa42e59802dd81a0a2f2dbfaab4b6c9bcbafe7b1ea157d02824cd2e967f03552f45e12c4cf9fc27e443d27d3ceaaa759f85b86e6b31773e3f0bee22790ff82f4b2787b74de6d819d4aec78bc85743f2ceacb412dee5c3e7555291a28d2e3538934eaaa1fbf98ed081929befc0373ab13c5f935fdd8c45e5b414859f9fcf631dbc4b322cfce27f4ccfebf04ae52fa5b6c54e25b4f1febe5a1284a4cbede06035ddd62aab66f579d6a5d4bb3f38bfcbb26bf1892a7c0d6a6e729a7127f2507a661693f15ffc535611fe85c0c16a9117f55606cfcae5593cacbaa9bd6ad90be2f4ae2a23c952631ba41d650fc5255f05af4ea2a19d5609c49ac56196cc5bf030b98b6a74bff3b9)))
(br 54
(pk 8 22 0xbe97052b5de6150eaae3d92e0be25dc0a27e6f5decfd74b42dfe818d963deecfd7496e43f5de284b723dff4cc6e0f5fd3a4a0558554e20642121b4b9fcdeab5dff3faab5fabeaa6f6cae8784b1f86c8a224acfc662ddd89355dd88a679caa90b3f18a5c1e39c5ff2ecdc572312bf1aa5d5f0beaedb2fdc582012d8aa8dcd2c6783d54b407c0ac55045576374f87b753c49ffaac9639dfd030fc1e2ddf03d970b794b6c35f85abf4b2ec88aaa9745cbf7f2ecf8e2de55ef98a66d92f)
(pk 9 29 0xf20579c74d6c82829bd6a7b1ea2bf02818db9c0a839134b4ca25cc4c31256f05ed424d5977e7e32f873cef2055dad3b63db6be28f398b168f2ef7c5de5f258f555255aaac6793d0512c31718976a6b0b9d0c53c57eb2fd2e6b2d818b9d3e375ef9d576e6cd98aeb7189c8b47b7c7e22801124e98b660efc53cf9b36eac0fdf13a8f1b0bb576cc5aab0ecc4cbed8c9467b6dbe01f307462a6bed9b145d6456f805e6989ac60ea7c24b4122d1fb66bedf0afd313145c642e028746c312738d6946570e808e23a46f845100a1411cf915992846f4e30f08f8ebe641aa0625836d8cebccc5ab37bcedf5d95f0f536e616aec639b1a20d8920f7a7550577b659720a7792eb32c6cdb015b325b0c98017b17b26ae564a79217c8a5cb5e719e0f27cae8c6a7ec326c1c5cc2ff9b7db6521d750b5ecdbe56285cb520f2f7e067c28386e616dea138723f2f9485c0d5633dbe0dcd7a9ec6d7603b570ef75e6c75b86be0bed257428725fb0b8846f693aa116b35)))))
(br 180
(br 155
(br 218
(pk 9 27 0xed15f1da0ad20ec5b890c6fcb3c8ac27f753018cbcd456aeadc3d789d77e27b957d8a358518a15afd5f22c1ef3f4841fea09856eb4cbc62dc1045e6257e61007dd7f6e67588adef9b3a41a821f83b3a4c2b281bdd8e504dc1a29bf1b5a6e413f368563633a838f34c3d4a16ba50c3a09dd1161f0342bb40ae77d69d79b1d60de719818feae338dfd74077e5955ceb483b7c2afaea90c71e75e6ceb372ab9261355b9f53975bdc8bc516583e941ad7f4cef714c296e25ec169cafb4f57cc71ab1dbdc2dba671b9b436ad0ea17fcf705a99412dc456638815e29fd2675d86c865dd6f5c3280df599dbe6200c410accf67bdf4e5981303730743732d7b94c0dce82a45baadf8dc4f7271ec8e47e504d3e3121cb3e6c458d72c7b57de398e45862afbdf8d9604dbecb66d7e0798f1302b53eb2ff4f4fc11df49d79ac567259bad61116c7299e2af8456a60b269715f48c70659a610fd556fb602b1b4bd8e7f0d82f017fab9823c180d5ae4a1217abe72ae6f11f07f8ce9cd9c6d30b261db3af4e3557)
(br 186
(pk 5 13 0x18f4fc63e9c6afd82dd22f3ad5c16ea5d2af8d615541f2f22b11df18a5661117df611f7)
(br 172
(pk 6 26 0x152445e20574fc054820652cf8d3bde78474d54d90631cb3298be8b3a54ff20815e6c7288fede7bc40da61d930f6863f59894fdfbbec78f1916fdda4f3c165ce047b4c3e6b803ac8474e35)
(br 242
(pk 8 33 0xd35222e978ad2c764d7c20e8a4048ade2c77ee29d1629a60091968216dd036fc274c2f168ba516d39a682c2823fe11ef3818596b355b4ee3047bce363dcc5a6667f8fdb229718a5162422bf3508b8c5bacdeed38cf74b66b9c1a3c4cc7f759b1d97eff5ba82f10694da7428cff61d5fbf8b13458d453c65469e884fcaaa156d2526a195a7364d9458cd4813850cccec76b321419d22d569348804e82d392f1892fb34dd2021ae406b979cf739e937148b317c4e035481b7e5f835b87614b58ad91b978b30e98eb0affdd8a010479efa271f886b80411e440fc1cc231cae730fa08ffdf4862f7f841f8535b834ce186b9991e0786ce426d909cc7f716f3bd8aaba671891a24e07a734c02ae757c3f0cb0ad8e0122d4c5bcc2f1007a457d4d31861b09fbf842fec84b4e69f6385eb)
(pk 9 27 0x689acf4a82d3aca638194a6f70c7e95a54169ea48c7220fd845f4ef077c6ed65a632cd9046b90a789158b3d30b1c13032b44160ed617b06b36b484e6a11580930f4b4e59ef1580222be314fdc67598d8c7aa996335cf392cc57da2ce92be3e5989c5f66c131aed3fa898423ee047f4a1561097dc4413cd8a65e58404bfb48f6741bc51dbef626094c258c497c2bec30bdd8ed3a2c1f59f3bda65b8cdac682b14afb1976baef0c239c7f839d7765b98dbd97d94eb47b3158931856366d742b124bf62b8405863748dcd374beae45e14835f0afacc51d2158feca5f87c02bbc66cfc1f30868a60df317e1583f535d24c617f83d67b36df1259c082b1a2ccd82b24d8a308b186bfc1eb3f8981a930980b72dbbde73876bbd92aed8a35c494c4d1f47d42bb7371319e0f5d22cce391d7131ae6387a8fa33c1e70892ba132ff1967fb)))))
(br 137
(pk 8 26 0xae54b6452dc16e5358b754eadf4fdd56bac07d155ceb568955268a8ce56f8912b4244fa613a50815497dfd5d3c6ee7c75d694928893f3c5260d759e24614df20a96256f068973f03e9744244b568512fcf95b560c124a4f14b78de1a66295e82cb71527ce488bba3cce0ac48545f04c1d3c9fb3cad65a693f54e96874079d27d69be3a4fc2fa537c356ad951e8380ebebb5d55af424f6bb7b94aef22b3f931883c5b9b2d4d779bcbe40af6ba7f8695c3bfd3fc2b04d59bfca20ef60fa3cbdf12d0dfff9b156242f9d49a0567e2affb7a62a69a60c6d387729619355644cff943bfe1dba66c34ff5d68878c523e2e4659bd9bad11f39fe69bfc3d26fe0f81acf7b80c8b94256ad919e7f9f1b)
(br 161
(pk 9 26 0xdd8ec3eb651632984d071c85f196618ab858c5f7b64829fed92e6ca3dddafb3acbedc9496c1fd6b94ebbb27d666989a7e53fd647506158130d0fdf1bd8374e05641cc46b1f41d35cb12c745ae18577aadbe8283576989b2cf3e26d3a4d1427c7e7b93252783c7b2587e4f256faee0e1a8691d818436fb22de7478720b5323b3258e59818d7324050a1527e15a4aea60363afb1a8063e8f747f69696529fd42b1a949264e0c21379ef77134ca8538994caf92499e6134594ff5969ca7e35713cb0e4daf37d5ca2a0f838261a648ebc60600b26dccae71a2c477ac801e378818585b5a057a742bd83b980b27ea0f0c21684cda0d5abce620685aff295a85b2662d3b2d14f114eb4b7393628a7fb3d9b50a3551fda3624e7dc6a0afb06b0d8a5b98d82664c7d1aecc390d7bb4e984a462ab08ed14a6fd91f41a72d8d77bea7b7ec26ab2d2fbf303c76a3b0d056f396eecb77f88b65098d4cb70596dd21fa92b49ee4c2d5f6937ed16c51cab5fe98434d8ec55c4d158e22b7fba4b41bd8d8ab2b0f2c5331d2ed84f8fc0d0f65ad5e73feb44ebb1b1cc996c334bcd8ad17ac9dd93c3a1e05831786694b586c52d9fde767)
(br 176
(pk 9 25 0xfa84d6542b25a76581875660e436184fe336d2d81878134f16797c4c2f99cd1458195243b351b437bf2927135ed7c458360c263c4d96242a5b85666f369e7de2ab659c968b3c625a0d754785d72cb6d2555bce4fb297736659b99c52445d7c7534efecd82d41338dc4866120fc0acb5fdda67eb7b2e8e95f5d7b04d7e57c6c3eb56fdd80f3df1abecb032f5658139f3d88bd12dc278993e5493df1ec5e1e8aaef1d7c25b9880c7c7b151f8f61bbb76d697435c19c6065a29bf1fc48ccbb7a7f97ae5b24d4f929fcea2d3444afc6c52bd1aff098e0e8ff7e648d967e589ece2416506f43d9afca39eb04835d0b4bc9a63fb9a25bbc59606c957c6a346828b2a2c206babf04dd68b31c35f4d9044585acf0969c6b0a2cf5235156d7179fdc6f306fb462bb07d532e86c3eeb4f876a8f1b6f8aa99b416f3dd2f75494596e72b53f8e4cc6994d8e4582ddaf8566597c43909bc43094f8c62b45)
(br 125
(pk 8 27 0x7fbb4f6e557da275f49edda1633d6ad979d745b5a317ae0a18f8845bb6b47cfeb580274a2b68311ae25a3ee2cc0f459f116778da45b45e21f35b37678253e18a2b6547af535a77bddd472ed1883c0fe91b60a08f294f84fe4d56bb7e368a7f415fba4bed6929aba2c8a54639a8a67f869ed3bdda9a1155ad1a0966985e2e91a9d49a79ca9fd69ba6fb7bed8a09ff9208f1194b34fa2c513aba52694f388a3f04cf60f69b6526335d3a4b57eab393f9d46af788f)
(pk 8 29 0xeda082c3da2c579d3e0982b4ef1d25dd3fcab65960f41bdd1443d3ec53592d963ab314fce925dd69d65226df2d659ac07d3f2e8692d97fef3804fa6e92dfe6b65a823b85aea1f6d15a5e355eab3deeaa3a2acb78e3c749198a948bfac451549a0522639c166f1bb2d8aeb3aa0ec79db3e1ddc83e28bff6c4dcc754aac1a4b758cf7a8747c459f2be55fd120692c74de35ef87db2f3b2c256c9a03cdedf6c82cff1e978a92c2ae4d117fac2bb694749d2579c6e44da76dab49a6b056ebfaf741c9ac792ff87c33eb0a891f867fd63b88b3e4a34cb5d6544a3f2daadfe0c672f3934d62f7f1ac6d3ad29bf076c9ac3cb66fc9bce3384b9558a4e6ea23c67edaf39d1e745950ecf8ba5a4a5f7e550eddb5))))))
(br 70
(br 210
(br 153
(pk 7 22 0x5ea0bbaad2d85e743f69b0ceb952ea792a050fdbe8a6d7b8d43a4ebf4b9d7112ae53ae846c39ba3a4f7f08a5f142b77faed361afc361fb6b82b188a93d8a73d62e87e97eb889d709b0c75a6c796eec9775b97640f4bb7ccc12f615f39b24bdd37)
(pk 9 24 0x2187549a62d089ccbd94aead05a13569385443972bb7e0e53f144c4843ad94bbf65b3fac25b8ddbead1f66cad11450d4b2a5dcdf8271aabdd8aeb28fc52d316b66f72b8a2752118bf6c956916be37b7d289e0d9dce5c3ff5729b4eafcbf99464dfdea0fccf09eb41f92ffe275f9dcc857aa4c3b5a33cb4276f1ca65d925c40bd7996e85704d3d4cf395a86c30f4de3379e750fc5bb69fc85f51c9109efd14bf07efa84d2b362b46c4a4486086e2365d59b66527f910fc6796bade708af5333fd2e2ebfbb03e2e427b9447397644a7f2e7bfecc769c23b3c52f8628be7567ff9b48aa3d076cb1e7f799741b723f2e8ddfe72173f88a0ebbd2fd71ca51cb79b2cfd761325fce2efeb915e7be397bfe9f50749c262583b363fc5c0b9731c3f67930b4e35572b52f5f04e970c7d4be4acdab50c2d99bad099b369885a0b6cd8a575fabe42c36996c25485a44f72b52e16a1932995dd718b88457e4329f8d94ca514bf6b0f))
(br 240
(pk 9 27 0x8a7213f5cd985e93e7e4f2b488f95f21c1cd1151e1060c4c9c823ed322b1cbd424a2748c4a43bbaf4fc271109568f45e391141b66d1144124fe7968cb357ec5157d6117c13ca3979ef49aba72b4f5a296fac206c362ecc1e6b023925cdb4c309769b57afd8a2276cfcf0b57a4f6287794d67f6cae8450d5a22ec212f603710544b4caf37ae8e89db3269c6cf1e7a995e36f8af454716b008c562731c534fdca75451b086d12ab3dcaeb1b84594969bc53ed59e7b12173ff09db41bc32d867e7b16ec4f758a8b8a639145e765b15caaabad99b431ca61eaae5294511404c9b08d418edbee649a9edb3047d3f1b49c0ee8ae929370607db5d6eb8489c6a2f7e030832b24f5d9d459f2967e597facfb941afbea13fdc488b7b059d25126159e12cb13a634596eae60d7ab0b590c3ea9d7cb3c2c062e53faa22d54cc3119058f67945ca7bc96188bc500798a2d964fdd75db591493c4b147c0f0b42fba0d7611272a9c9ce74df8a93c0e925ba2ba1e4f1cebb1f15f8bb33249e52b3d6913e9a5)
(pk 9 36 0xe928b365b90da41322ac4db323b2bc557a7eca73bc30beacb1eeaf2be6d395687a431dd99b322a0914f3c6c45bd5a631afbfd9fb2e706f20969dce5f809fb638af06503b92d3f0f416985e793b4e1690c3ef4fce2bd758195e79082e5c113974ffb570db2e4a42c3035899c5e78fde9d5c17ac855e27ee455eb7398ebeda7289a75269d4d667b0c72729fabdee0b40a331d00843efe2212ffc514f7256b2b42e271175108868a174b95e571d17d52aa5cf7550b598c71d5e25992f554ffdc8ada06d57ae226b0897c1f97059c74e36918c1f5ffbb14446bf6b4e3abef6631c1711f72f6fc4354eb95e94ed976cc255eaebc4778981eaf7d25b33ab4e4e02c848b18c5115c3b787d69c8ed7d98e57acfcf07caf5e8eaa6f115fcf02d2a5c1d0353f8c6995961e966eb8432d79e0ddd03453dfb98f693b46ba9facaf3c0cd14a69d5cb375c45d988af47b2a63a945962666d16c82d6586fa8a2030f85d865b38af40645f5724baf466bb169d5863d95432aecc435ee481f976490c2e2228adce57baf45e2aa65735166326319edac94dd228b954fc3ffb908f812a64e3a219087c2bfd8a6c7188d5a7b0843b30b92e511164ecb2fd2e759b0bc24ae092769e49a656cf)))
(br 210
(br 40
(br 182
(pk 6 17 0x53f1d57a3ea4166b05abd1f1de55a54db5cfaac65e83c7cb5e75d5a4daa7e3a62f3caf1a65a430d18fb6169503193faa2671)
(br 62
(pk 5 10 0xd45bdb59e6e797578558e5244ecad13f7a641ecf0791d9074f8ee64560f5fa9b36f327)
(br 50
(pk 3 2 0xbd932d5d)
(br 28
(pk 6 18 0x61ab57d7aa7c667f16b8c7cb83fbf08dd992b1a5956eb3f8b5e0e27f9c1858fba395f7a77b0785debd4f08e77b13f250fe74b43c3072c64b87aee4c4979a65)
(br 196
(pk 8 24 0x5d0aebebb13a7c858f1b8cc5a310797d82e0faf92ee4cfee8eb3e3927eb82e7bc510f49d72215615b15b6423b9a5acf71379dec30bd949b444943e422ae2635173841ae6c05385b31ec30ad5fedf5d3113e7262df6292aed77ae1ecafbec4e828d430b66293144eca26e6d34b4f8dc66f3bfc1e58c2757cc1b285faf92291c8f0977ae4a337b148e719ecfc3f5d8821e144d8a7098f3160283aab4157a90c964b071843da47a9f9dcc4eb3c3e4c22172bc62c921853fab749cb7b2ec92fc5c899d70f2188df629609fb02bc19722618878ee65a430d723b9c34726f97fd72d385b233c3b747b3ae1e53112ca4e75ff6c795f41eac9f98f20e22765970b888695fc52d7)
(pk 8 23 0x12e138e82e7f2ae45ec909cdc1fa10f6af138c41ef360963eb03f7b5d06bccb1882975fad6b997afec96995f420f7f90cff17eb84e447f3336db37107f6909d5ff3c09bf2bf2e3db05b6e241c9c44ebc92be66b48f8737a5e8bcaf87f5c1f8c22252334a10878557820f1559e7b4995fbbd70c4e8ebd7c44343157da64f384c7c1c898342b3af6915ee25a41d74271d2d0e8685c39c3a5b2e1695fba57c3d8a0d0b979652275c62e260da4b5cc93ae433cc8bd8678a5fddec051ef6b98ae138b6615b49d793bb03eaf3952e252a69b1ce5ae6e920e1e74e1e09a3a72aecf3ac5c0fe0a9116cefb))))))
(pk 8 23 0x3acd9972d9fd3e378d837e63ac6fea3707e4b727d4de0d3ac26bb12c8a0ef32d12cb5c9f117d4def3ff0de963084b088d877892b50ac4b17eef14313d8be0fc261e259fdb2bb5a815be2bf396b9fdfbcf2e3c21b75b3f2fcbe52814feb781b6ad916eec056bf4b1b86d281a5ae0560d5d889697616bad2c679ed6379b160a12c8387896557e5ab56cbce21888d8de09dd8af2707f05451825f682912f87785f450c2bf04c1e417164cff25bce9307dd017e6e61ea59ec5ae09a65226f3068da5b0f2d1b9bd5a5d034b7fc22308faa58d4f69319bf85cbf3685fade72f))
(pk 8 27 0xd5da3134c352c4bcb7f96ad5b2658d81a4fc1ff9d86397f92f1471bb06a5f6591686aa7f452361f21aed14391b17183612d732098bb7f52b4a56642bdcb70af6dacab37c294d153f7bde8af0ec023b53e9676bcf453088ac0f57373d94f3c052ec4118b4e1965bdbfd79d6a8b2f4eae50db662a22d0cb761b6cae6a44bb3d87ec30f5e6f383c2a9779c1e1f3a487f5496b66947387acfd86169c8d91098d8c5b7288f1ca183dff799bcffc52a16f9e1733f970add85b263724dfe36f383ee84a7f9167e25cba0eaa25a29bc0cb5e6b50b6edb2371ee5a1e67e7fddc525cffbb4127c0c6eff0ba5d4162ad7ea62e5831937984c29ffc379cbca7e0d5de48f67ecb0f946540a00a753f8dae54b01a5d96543637bf)))))))
(br 174
(br 155
(br 210
(br 62
(pk 8 24 0xe9fd92bc7295367392476f840271b91e78ec71ca9e33470d55e27ed90825c90630ee2a53536712fafc03a60cd48495e23add7e424a4e058755c6ebf2bc2e3e2392ef83525c90b94d0e5e64804c73251c84161476c0d2f3255e392715e934a0905c7db6ae18950e7c713907436f92b6caee113cfe4395cd94913c48f7596e1fa4c4f72cecfcab3925b3f8fa0d37d1ceb39272102d5e67e95b629cd874bc39522b0e13)
(br 70
(pk 8 24 0x5b8a3d2270916f7e3dfb977cf66c845ba5391fe86bf29bc50e723321092566d482fe4e984704119a189f259b14bda1cc972bf2995da761f47f1eee8cdbe294a0eeae0bf91b8f8bb98e5705923ca22f8d705a294348f5f6bbbfc6e29724a5f67f0d55c8f7e78e272421bd96e5327462b9d286ff07cae04eeff502adc8c89891e43feae73de667495940c62e5eb0e2de9b19ebb97cbaa62dcdc4f69bcf7884b9345777ba5fd866ff5f9d25e37cea9438dcbae42484e478746a13a919e5310dec6604d297e63bc95c3f7ed76e46c3314a78e8f68e5775c62709fb6497cdf16ae84c372f0f05739bb92bd8cc621996bceff17dd7eb1ec6a1233138df4abaf12b8261997c2c75bd8cdbe4a3dddef1522529423d)
(pk 9 23 0x759498f5d431a48b85a43df0754bb985f03ff6a60be1eae5d8bef3b646c3a1f7f3acfe6e295d720f69ed9bb85d8f1ce17eed1f5759f91369d6e2fbc9116f72be0c384e43aee097724d429c93c705e3804af0b8f7d67f0a46a8663f4817be6d02fcf2116fca182861627fda39a6a095ef24a125715148784b46cf3745dfebce1eb4c373289efe2397c69bc923c2e7f17d3c556e438788613cbf0edb3a2ff365e0c53c5f7989dbfd613eb98e52105fe2d75f908d22f79153fc13ba370d97e27aef52eb0fbc9fdc85f15570e728b6c1f87ab16ebf1d0c45a355d5724dc9fb5343a31985e1ed1bf82657b042ebbbc866bbb646c538f51e231986de7363fd58724683e4b6b841384933110d56747bcd8a482a35dc4daef66cbbf6bbfa1a4dccd206c3a5a86532f88d297766c5f72ab83652421f5fb1e3d8bf92fc5f75a4c2600a9074e9e102a1a79283b07291b128fccfefc661cbdc98f77f34b4e53273cbac66421f250b92cc792c7479cbe36b2a0a7279f361775a799b708d2898c91b82682ab9c2e2af25f19bfcbf522973742b)))
(br 218
(pk 9 22 0x3380415819d20d83648b7d3aac1f4d12c9c015058f69d0d551cbb0023d59531d730310dd23619f9d190a0da31223ed8eee37e125df1c1665826323f4d18c7331a7073269df60ef54f3ab9ce436d319e8866710631a82dd2c7b4c036517518b7a2b55ff004c7eb2ca258374b443e5378e1d8766ce3f08e204c757785c153609675199d7ed31a4c72b2c11a8776893a902fdf77702c1f0146aaae2fd1d0ab2b36f78c7875d02d4568c515df95c74bb91d4d934af827b98f8083bfe3678996a4485c472bcc72ba15ef0b86c6e98c6abacd8c70987d115c57ff036881a961732393fc496d567b05afc2dff7447412865714ef866129678e3e595fe0c0d6f848d9761b278b99fafca6ed07c80c07e463f9e337ec3e290b0eed314119c2e889ea0cc67fe7ea6cae42e090bb62dca49cd1c760f55e943d99d820ac13fd9a60081dadc9659831a79492a37919f2c3b4132d5fa33899ee97f9b3366d2787db6572596e6dd52aaeb274ca2b7ec5374716d69c29b6ba852509975be030e0c5a68cdacdb2c3d5f666172f)
(br 62
(pk 4 12 0xeefd994386ca59b2cdac9fb2f04dd647)
(br 234
(br 86
(br 120
(pk 8 25 0x52b70d063282e4bb83250d54c85b62df4e216fc7cbf4291dd739bebd6e8e7ae99095ef0bf0845635210ec6481d15aca4d5735c56db0fb4e05c2e885ffba83921f0eef85b7e38e7bdd660fa149a3a32211b573fd992357c2853dff66b80ed4c3e33c1ed385f0d1c90fdcae6ae7595a735c940cb34c6463351cf85466d9e2fdc28d43ec133bcda77128ac74484fc71584bceba1e8ea0e33d4125bae2f8d746304ccef711fec7a8e7b6ca50a1f1b8e99d77976eea62ee865ed32c7)
(pk 9 33 0x4619eba1f5221fed0ac788ccf5313c3c1f5b89b2ed364a5f3899731e68decf39c4c865f829c27130d6d80d4635caf13b634292dee70baeed27b917e5fb15817f20f58992c852d03f367cb92a3a06ffbae64215cf27b9078d5b62d7fa3eb739ec8ed7d89da775ce109b460ca3b7c95ce28ac8caaaf125279e45449e47c12d27242bfb1a2a49cedff00cc567518555e2509b2bee679b158957633a940a254f3fce9a3beb29910a26c18d5ccb7210eeeba611d78e6717395974e4198c125274979c4df3050edff397489d4bf657a820cf98399c1e3777083bcd36a9235cf2c7139907a14e2357be08bafd87fc8c819473b6dbef79b9525c4c252d397bcb7fda3ebfce2674c83daaa0d6db07ac176fd190cbe7b39e7080fa35954d9cffdf59e5d70a0d1c9912f05b7ac819f56ba5f758861a73da73d40f4a977c9e5f493d995f87ec9b6c6bbd77fa1ebce4b75c5cce17988c34679ec663274234f3f64655d74631735de27869ece11eaf37bb90caee6e0694fafe104b321742f97b9867a5b6fd8a80d9532af3f65f037dc231499315b3e6c43029e265fd1594da1b14106a62a70afb462372150d1cdd210beaf66d82db098bf672f))
(br 54
(pk 9 29 0x27ef654a4bf46f708c5ef65f414ab0d04d267ec7b4725f93f672421dc3606db428d75905bfb0dbfce4b378bcf5d6d8d40c6ba1420ab9fb5dc1e565d7498265225f0ac56871be55a32f279920e7e0988d9cab522b99d32b65bf0285ce4c73052054ca11953c4fe44f290305b1e7f1b08d3c4846245e6675cbe017f89374fe0f19b7c2f8d92db18260d86932c39e5fb43ab90e2d1997824c0fb051ef0e828494bc6af89879baf67f032bf6f841a372ec38f6365d4b1ef7eef92239a26a007f68c0d86c3b6c35571cf2beee2eeb32fcd80d66eeaee1b336f679270cf02a8266595fcc829672ea78bc2599b1e1bf209e6cff392764817dd3963cced904dd70de413d9fe6514ef8f42dceeb7c1e2f7f8cd478f727921197d9c131486de4f2f664c41ce4dd6cb7def25a4dd73f89c9e873d44cb905fb3f68ebb87caf71312c23f1df55818ccaf06be13dd1d921ebd8263d7acdf0d81b394f0186fadb68e5d93fdcbb82a4c5374bfd64ae7bae83dbf0e0b92caf7bd76850363cbfdf21cd4578da4fc80f7bfec84af1a8261b7f36de42b74ccdf36ccca50e377f83dd725ae9fcc81da1c1331d9b2fc1)
(br 254
(pk 6 23 0x63a91541eeea3cb187a3572337ecae73c4909de4c9fbd645e3dfb84bd9eb4ca05820837ec94aed64be3245f4f79b7d32bf70e31)
(br 112
(pk 7 21 0x1566f982f64f2ac41470c56cfd77955092f33842675cceb19792bcf05bddd2d3b6d0ad640d54a437c4c4d8af0e51d3de75574a15fe620413060ae26010f44db6c628ef30d1fc2a36570fde60d51e4ac78360c7b852f854ff3287a992f67ed92ab1d7fef9e3809fbc05429130828c7b33)
(pk 9 27 0xf34f3632689e5a5d13c2af1c91d475227fbf5c25c0b758f1364aa7241a57058198209276e95eb8f536ff70e13f1d5fcca0c9dc051fb238761faefe79aee26d778c4525f09ed54c94f2f2fd0f9b156934f031387db185e47499695d0e26d190ef36c69959b498489f8f1df209fd72a0b6d83d8f304f1cea93ae530e29273af32b36337fb4612a78ea1dfc31f2362382deb8bc3655fdaee3d61c47f2ab3ddfc7b46c057f8cef88e6e332052d9fc3fba4a99212cfd77079777b4f07a663dfb8ff32b906549c8f019d24cbc3159777b0bef724b363211950611bda91777b994b464948497cae322999452739755e29c78530299bde1fb7c2be693ff09c3e6e0bd47de38d53cfff4914ccb0e5d1ed3d9b0bbfaff19f90263a44d47baec78cd076fa4ce464c41d937f91323bcb649ef375c6e170dc1b7cbd61c52642a3327bcb9187d7b0cdbf3288215f9213f25d27f1aaea37ec5209d509d6e79250b02674332f7b9fb93282e91a82cb7870b7c9250b97c529850e1f0eea089f0721f7c6a64abce2994c972f309fbd84a18542be2f732dcb302cd5a779e2f66d5d23cbb8c8becda1dfb1b67)))))
(br 186
(pk 7 21 0xc567bb9e2a35cc75585f0a1bcb8720bdadae57a4c2ddcf5d34932313f6bbc267eea4832b7557b0bc3c7684bdf583a13608c465b9cc747215ee1b6f9e2b0328d73d84b457da194165369cb365a9)
(br 120
(pk 7 20 0xd35dee6383b2cde3b7394c17d4c4db381b47804460df35dc65fc229be173cb30095cc56373ddcae49c9384d363b43788cf0a9a6a5c8020c6e7cbab077afe600879052f957fbbb86bfb87596131bf772f00401521d699ae65ee70f455e46472e78b72f2fd087f01853ddc43473c99404a41e43034e8bc0c6ba0a0eda2639a8a40d286a27e48f12b056f83c367f57c1)
(br 133
(pk 5 19 0xfdc1dd6bf29bbae4781bcae8beaa0657c2d64667c392cb0927b31d9c13)
(br 194
(pk 9 23 0x57388eb4c73eac2a20be433ed3b4a4ad89997e5ca0a06ba37ab31df5c0352f7afce990346252ebc7d3c89606549e275d1de39f7d84d95cbe3dbb4b72bf586432b75d1ecbe4b4782d77c5626c1a75e05eb0087795e313b987bdc130b57e65aac0ed6ebf6f9fc3eaf16e6e03333cb92fdee9e7bab2278ee1ec3ebec09d49bf2182c063d15fa298c7b276e7eb0420c5cfade61df7ae8d26fce4011f1931c3c5d3abf0ee333dccb7058abfd5cc1bc548159ec1e8688652d3f5b2d567584cf2e5c4ab156afed5d0c7504182da75276ae9c56520ee7007d73952eb311490fc703b988b5c1dbf6373fbadda14afda2465c96e738adc57e58c75049eee8e397c9483e520b2183479809575d3bc1e8345f098b989c5331a38020c6b8e7d3657384d4477ede5b5cf3826cce5ae8e7bf9e60a3379ff44b3cfed96ba93ed3844fbec525f0a84c6e27fb83f365fbcb951f415b4e98c6bb73959429cf2ba9b51ecd877157b8d759)
(pk 8 16 0x7b9a496e5739ea92077ee9059b23e2cfc7467299ea90e4a18492ceb7256bbdcceb060d7476388e6921270b71a496f928e027b82da28f927089c24c72b9cf032f5c1d55471ef6b8c4e79a496e575647b658f6ce31321559c8ef848ece0d748cb9c90cab2bbc6896ef8d3065b90ce86ce57f95aed306b4424c93aaa64ab2befac2d3396e321b33118c87d309092c1adf1d0d88e32b711de3ae8cc195687e548528ef200b39c2479b)))))))))
(br 143
(pk 8 30 0x507c9b4941e27892e9d5d93416e32583c9f87e796f32c35261e88e06f84ea72f1b1d82ee975b46a3491b558f28ee27906aee0b0d9bf7c2f57619ee4379b6c0d741eaad9b0c1be33a09f8cf2955448d9f96599ff0493efc3e38baefd92bde120d49b3655992a2380ca908319b41e4a336a152ee33bb7cb07f61fafdee350d209e747eac860660e1816e561b6d8f4d7b836d38689d7e61d5254719d740c75a72ae057d44e034a640ab88f9868fc623aaadc719d0d928c86b75b47bdfaabcf0f8c9548ec3ba1ee434caaa88f86b51925722f2fdb41e1211cacf8bf79cac0a719d7f)
(br 137
(pk 9 29 0xa09a20de54139e27f843628aeda6ce06500c3ec72dda6851451b591cb0c4f85699fe1c23eb551e9555d284f4a5bf19d4026b728e34a3dfac7893d04028c4a47651e78e8f1ce6c277f129ac189f3e2565998f2de09fc83d26b2804b4b672aace793c999ee645a7b4e7939cdb8fe1013eb426db4f0e2468d5058a093f6cda76db04167f8dabe0da60cd2e183de312aba7c27e85ca6b3aa93ad55ca429f4d13db257ba5e693034cde704c63c399c16e128bc9009acafcb2176c4ba623091b7187ca82d0db0d188c18261c855b04b59d4a5d2c1268b63eff3a3dcce46bb6c9bc16332ee4655c663b1f16fca50579516bddbe9582f340aaf9bcea0f718f45b2710e19ad3e3ae5ba09fa91571bdd56df3f95ce1f6cdb62b55d60b0ae189485d64e0b548f4d13eab6bac91d376ab1edf3a7fb0ce4df1b0f44a5af383c4aea3aab0a72db61f3c99d54f8347)
(br 179
(br 160
(pk 8 19 0x5bae9190e5bfb9e6a84bf37e1b5e7dc5b952d3a4559c1e5ad597e4a7579c4eab6fbc9beaa5aa412f93a4add619489ffcba5f8bb9397e4dc3ceb57f9d66db6349296fdceaab7fe936b4556a09d270fafeff3a9ef54af791b6d4c14a2adbeb364745a2a305a4f482c01752bdb6ab25791b08b6d75b2cebd39d5b628998b7b32a8a705e76c982de0d2d8b67f37253ca2d6a1b4fb66ba337fa1)
(br 194
(pk 6 20 0x175a4c39e56e17cebfc5bad8a4a2d38a4bc02272bc52e243a114b585e1e0ee28805fe7569caea6c4e71d64829a8af56eb)
(br 186
(pk 5 12 0x1efa8a225743ed6465c2bcdf507c38262f3cd55f6eb)
(br 178
(pk 6 19 0x7baada71b59c2fddc6a532fd5e03d67f86ea55a83b4ef4c6353894d77b130af2f9aefabcc660651499)
(br 218
(pk 8 23 0x15f0b4871bcb12297104f97f8df556a2311e5b69fc52504964a7f46751a5d29f557b9bcf33148693416d1f1b5fed606c665b9b51ba43e9f38a1de4298732d19fefc044675df93862af1a767cd87972a44eab168053e3a579fcdb7412332a902ffa95a9fcc819236ff94a7f1984ad84f75d2d3aee7b13bc4a5190eff5b902b7bac6aaa5523294288d6e352d82c744e572d2eba97554a5e74f9d4b7bf559e7f93cf1f5a9fcaf2f)
(pk 9 28 0x2a805b23dd2659e66d5375b1c62b3c8bca49db9cb303e31e4804f6b159961fd385cea80952eb793d9b4039377324d59b4595c05994dc56aabf36c2afb1a897dda740b968b036242a504cc537eaa56b9416d15cd054b7432e8acbe1312938947c52e9f1c2b8ec524652e47948aafcbc2a6a8b0667b17e2789966f1cbedf086a2c6393b946bef9212d05a714ca8bde3bdc6a59b592b80b4583b34975949a741282b62d0bea941f2d6425a0902a94f8a95c4e49739b6be985e29f358d5d2ff595263164aa9925e1f29792d826023d82da25769f368c31d2b255e11624af2518b2d4d95d5915ec9428a4a804daebb4e350cfe4255635f847900bfcf39fbce0fe263398b363569d551889ed700759327bb88055b56a5f395955f009094aa96eee499ce21236876d48556aa526b392d8744bc70ab3974bc55c923d3e58ba725fb8e5ad7c871331cbadb927169d163d59b0978e3697803ac8d7ce1df5))))))
(pk 9 32 0x1b122fc24ea748b3495582c1e74adc3b87b3b86b56f97e751b3a56c536da5ba38a6cfc6af930b8d28372615bb7db9cb343295e250a73cbfd3728f7a719b126905ad5d2ba257282cbf9319eb5394d2377884a09bc53d7f3eda2d7f6ea12f1b91b42ff282d1fdc6d4f8c8a2720b1b4eb4d3412026fe39fab20b592b239f92955f0cc332cc965796ef113963f75f0b11e9ca6cbbb9289c6ea79d563ad382d346d74a39be1be55af584fe319a1d740ce7f2dd23de50adb4f9bc3d19a53ab4ff6d3b8d5639e750b74db68521f2c48942fdce3321b051fee3492dceaf169da2afe319b59619cf1227429c60263b0b6586facbf4716f95085948e5a1b1c9a895a49c63b3e72e6db556426b0e9290ada14650e21251af9c10b738c595cafb17c5139e35429fc45675b5a726abe424e79470e5da4fcaab389ad54023e32453e90eebf04c6eeb1496d5a909c4424a7575d738977d56aa34d2c395f010b5fc2dd28f97895a225b60b2dcb5657f9bce2270b70aafe3b12dd0eeb53246c034cc4ad7c993d6252f7c2128056d1c5111f0442751f2310f2895c8369af11d35a915)))))
(br 94
(br 120
(br 95
(pk 8 21 0x1878ec0fb68af5a4a0f06f23cedc781ededf1afb4187c2a8a4b40a570fd3ef787a1b63fc84ab6814de840f7c89fb7e5c039f61a5cbcfe8da5e1e95dca4f96aacde36aec1e1fb930cae8407540117d6ba481fb81f463b569a4bc4b9a7c8678c43436852058fa56b79fd6d1b515e47aecf28711e2b9c99fad9ac5e2aad37ca5e45e2b2ef23d3e17d188a3613f6d2b47e17c7a9e123c9fa7c120dd8cf0f4015fd01ba47c971f9bd8f0d872efe0ad41f835db0c06c3aa036d2aaf43e8af23c1f8d81e2fb783ffdb8436efb5902e59d)
(br 77
(br 137
(pk 6 22 0x397911554b8515725ebef3aed4126ad5b215af77cf957c47274362da5ca98234d583672cb8ad681a2c702b6c36a0bc8f0d3bf96729d5552e72699155c363e17a3674963d)
(pk 9 27 0x17782097db68514458fea6886bb43b8f2efcd85fcb0e991e2f81b3f9f8749263b348255bd12685a4be57bde716cabcaac3d2ba10184dbb29d0ee7e4b225ee0bdeaaab931928eb55cd1e521558a96c9a0f2f8497515dc21d3857a30b6c6d0c2ab348af9b1ce7e4467ee72d82ab0287ecb47453c9294c2d10a236f3aac88754fc04221b27e4fc28772ce5f1d82aa2dab5c4b7fa613f14dfb643d368eef83a16f28a5f5721d5eb693f76559c8347a44ad390d9c26d42924722d369c39b6593e54ad69abb7d7eaac1f10735a4d13f0791559d79f27c70d6924943a6781e695fbde0d55b51e772ed3a77d5a1b1c8d3b267f2640be473563cf652fdcb64e9f2788792ab473568fab181a723e558a5cd042a6fbcc7d573ea40a696cb7c7a40a79c7a1436cb117d44956aac4fc3dbbcad6d95d0afd87d92cb03cb4e84672c1cc12a23aa1f727886ab494c17edc68511089455dda15f05e444c755919ee51bbcedcfcad3a5f971b42ae4d6bf0e4c42417686166dfd5591cf93f6adf0eaeda24d1b102b9cfc2fcb55f5365f6d8e4a8049215931187844757e9f7d4ad76f8921dc76b6aac145))
(pk 9 31 0x1d024afbe7f65db36085ce9b1f1b56a6f1a55a739bf65088db1e36a5c3cefe09b55ac78da5e80a6ffd4fa951b746514912d480a361b4a2248a0c17372a5c7cb62a221b55a7d08eb83797ed9fb1ef7b465211015c97c7f4de2f1f797bf361ca028899c73a185e0323d17ec1651943e0fe1472b50db495690cbedf66c2f1510cbfda8b69836b493592a2d9f835ca7561913ceb56c948e8029456fdaa934950bd26390ab73259dbecd90e9f81f19c1a2cd23b435cf1f569afcbecdb0c74a2b219bfc4d9c431f3b434d4a2b0be8b599ee522a47635dfb0376a381a2fbce1e9c8a8bc963a1ab3b361588b20597338fda2cb4960ad08540c8425f22bda2df4c4d3a7b8563510c6c1f82018a2690014d3e4ab16979577d1f4aa5cc3bdf5258eed807bdd1629acc59d3f117fb388b3b5212f9928622e9b3dc7c6e738837ee688797d7ec3353dd0a7100578e6d1ce1d5fda877f64268a1b7def26cdce35c1304511a4942089b47373edec616aa64496110d0b77c45a11e7b5be2d40a4b4302b76acc74041730e38f23152f83622da18446ce368aec659887ef25a2d9b7d48edb45cb)))
(br 123
(br 160
(br 112
(pk 7 17 0x1a338b919b44eebb3f1113c3f02e057b033aefe1adce3a5222c95844edb3b46cb09a9da8c1b18925b1f982d5687a7bd113c1b249d06e055f86724b634b136ed2f9e63a6d91bb4444e578359fa7fd47b03efc741abb79c3)
(pk 9 24 0x25cf6bd234b89d7a97c6c45f563cc13a8452e5aba16ada82d125c9445745d3c8c666e9b3049b00b0fb427a3e9dbb09c4f171126a289ed179ccebafe114eaf7bce7b0782d8636278b9fc0c75b40d83e74ce6885c2a752e229e1eae97db63f1b49455bc6482eba8acfcaf3f8e974197db77e17c2e62f855ca36754f394e876e92e1f670bf8f0e833dede452691a655df90364e22061f6d901427fe41e17cbbd3c1efea65231ab6dd77d47ecd902dd0eb7da81b174b87e524fd3737d5e47a7bc4f679bf02e9e3d13ffa4f83619bd8f2fdfc4f0f489e6d4342e65ea3d95294b89d11e221d1b2e9ec6976f91c4d15197c0226cba113d9e6e97d0287b459d6d7f709fea79db66f630274b82bd649d4da369d10cc74505d593f8bd52baf3ce26d2dcaf971b418fe9a22a325ca43b116463e16fc64d22718293522db1b1e7f26e0cb8a21fc7d0c3f38889d4228c35a7e3d832fb06a9f9fdd731c5160a28088a1776a5c476c4522c8c2efe819fc3f53f67f3))
(br 180
(br 155
(pk 8 19 0x2eee9e46c0d037e4e9231f4a60ef2c226df59fdc6158d91b12dfd749c47deb2949aedb6baf2b33ccd8f2dcf17a89bcbb730315dea5054c8ec967b63f2de693671da8b6d96e9339ee306b95e4f3747c749557d9bbab39e159deba5ded1a9e79f92702b6c2a42a95b99facc29bf0f8d7a440aa43ee9f23c7e929a14ad8144eba3d0a229955703eae73caba0a4dd244ba8141e916d1c206f68be6d13966e3eb4f)
(pk 9 26 0x5f1d1159671f9beac0532cd5b1bb40c5371376f582b2b6d49c45b8de6bd57d843ec9bded995389e6db6570686af636fe822c6c75c6db7ecc8f5ea3de3de2c312bf5aaabc7f234957794fad427c654cac95315feaed1e54c1af61a4914bec82beddabbdf565818763c73f6d24be0d5f65f602272b5c0ca27d7661fb2d8c7b6cfc2d4a296d8ad7296ea0a792d4c4f4a4d36a4c2d0b487d6d83d26e58159f818fb3614f898f66d269a89b2cc0d1d0ac6d7503036d435cb2d42c9fed087dd99e60ddb1b1963673d7dad44e1f8927b1680415e3ccb0921386c6d09caa792da489f9f97cf39313297d977789ea0b2dec73f3613cbe4b65a563c63eda2c17c4e012d9b53c1a47d056dbcb3ce6c4fb547644eb0e523e39da17f898193bce151385636b737f496fe1d6c688f2786d1507a2fb5fd3d82b0a92836ddd02d0ee5bc70376b3f2207dd2f9eff33db6363d26bb67))
(br 101
(pk 3 2 0x1fe7e5fd)
(br 176
(pk 4 6 0xeb0f34deaef4f797f4fe83c9b)
(br 112
(pk 6 21 0x7998bb4fde58e798e8a1ab47cc7158451476228d75967e22abc4593c35cd462ed2b9fcbe2b89bfa9e78f3f6ed79a0524824e8ecc0ad8cacfd8f6895fc622be1d8d9d0adb3cccef6c11d)
(pk 9 25 0x1faeaec22abe41a93dfb1887ecfc8a6d3c25742902f689f7abab083c6c790782b6c670aefb49ed545c6d27aab444f457f07c19e606a7ff426c9efe82bcb25ca52fc640b4fc3d3aa792e3627f91d3dc5c297996c743d4f26b0d9f9109bcd8f3dce575fa5db5cd44fd984dfd4f31d5dc786af32cf2c1235145b9db32b83149ef2e3a29a7e221a72df50b83e63836cdc2b4875e9fb67b9c8ef633e108b2094af4db96175165cc4445a79fb71a189457444b4d97d89699fb9732d92a7ee65b88fdfbd84104e91a966fdb272dda814e90ecc761b8ed212403bad32e7b313c22497f0af3258eb4a5dacb8cd7ea18e5444c9e3297c2ae5f3443496d39e7131954af5a2aa9e29f3cf31732f3f093f53f83617ba6583324c705d5ecfc24a57a73c377e5fe3d14117ecd1974f0f992648bfc92b9d46ad98fa7a2d6904f3c257798c2fd8bfc67b944149d1c744da7f5fa78b514d15f88b0de6c652b8c5c6b0e6c571ca446c5abb21a5c20fd457839309e520f01f989f557b26cb5d3ccda9de52b09c5ee73c8ed7dac65f82b24bf670b637b67))))))
(br 115
(br 160
(pk 9 23 0x3cd2e27a192eb755139b472914a27a0550fb5a12fd6455688e894bfa688d8309cf1d4ba5820b3a9e794949a27b681d7c8140636453a9c5547b435e9029c4fcf2cda7986f7c0737337c3cdf32c6c435206f3c1c31eb536b281a0ef392cb194b8c456f64f63cc7db13cbd1b72889b534e8445b4f72a5c0d5f4221bfa8391a6e62206bd4846793db64a3492c1a6f0fdfc247d6b6d2e7c56b7223c1943e9d7d21edce7f42c0d7f345b1957f15907df0d9bcfe8610e0e745576647b03e9541efe8195cde61b3a4b55dd0be7f2acaf67ee306f989e695730326e64774d9f9cbbd8c1e10d3d5f1b036f6114f57d7a6d0add06f633a13fea00a0f768c5b1b363493621f33e29156744b4f0d89b379561a4a5f114047b1f874e355a7b2c1a4be600ee70b75245f385f14cb89201557f43cc9004a40d97c138d1aa9b4030d451a983b65ebe7d60d48cda01ebd8cbd4464d4f10ef9bcead8c8a9ff2292dc0269bf)
(br 180
(pk 9 26 0x79c1bd61391436d8c07e65700834f1fc8bf7c1bfd8cfc6cf69e13856091d5fbac4773efd804ae4506b20bf8df5236b946239c4fd6f20da79eefe2f7ec8a3e37c488a5c8f0d8913837f45e2a3686d5a74e5154f13e7c5fe585619e9f7f23bd6411621f467bfb3f2f89b1883d2622f7c3b5bc6d99e387c976ccb3c53de7250becb34c7c94135ad25b31176c0fd3d961a9315de2db2ac0c4f98540be62b4f572513f2cbb693458ae2289c78121ad8d26f336ef83ead0692be2b1a4f8aef6ccc7663edb1e06bc51d8daad154581e328249c2a2ba7b2cee6e563c33a7b7c1e09cbad2b49ce88ec966d72bf86926d7f455cabbde453db4f49819fc8fa1b3e448fa2b41b3f6faecf6c7b3a23c9edb2b8aa7d563a0dba07f7c3dabea444b37bccef71515c370767eed25061eb4f092c6ad74aed56f3888a8e876053d97def6fb3f1677f9623bdb0e374e8b6c953dbec6567ecb33f988397c2ff992bf89617efdbebb1dba0cf56929755c1e71dfbb4be0139edbbecf333b6d1f49468a7804540d5fc826f7cae7b7f445da2ae318bcde5e7258694fcb7252baadb62a01291ffcd5a1b9397)
(br 95
(pk 6 19 0x73c39f2d7a87df85fd15d85f4f09d5c0fa198e27451c45eaf0be3ae5f5339eab9fb1e1c7ae5474139d40a4510deac78a65c0fcced1a496432537fbb3a7d560d)
(br 70
(br 210
(pk 7 24 0xfc930f005ad5855f19e36939c4ea1208f08b1f99e77a15ef605163351173f03c7857a2f219ddf084977afe03c9d5e3f8f7279b3cffd0950def0fdd779cbe0b992cda5f0c2f3bea1f9ec6a1ede4e26d0fcaf58fcc678961a4da7158c759fb1e1e9e2051b5ea4b90ef8a79f886fe17340a2724bc4daeae2797caf63cf7d6728ae85a6352bcda756cc6d2710b94ea9497773bf)
(pk 9 25 0xc253df27fd8e7113a94818a34fc209c455bd2527324755c07924be28fecf7579778e95fe657c194ea52068b4ca3b4d39b7d41113bcd5aed29fed9b1895e1f0da5f6495eeb5566cfdb84492979a2ce2068a09227e6c1e43fda6522beae79028777cf34f25079f522dde06ebc78bffd848e8d2255683d779481918ca23ab3032bcc5f9368b967b05117d0c5e638a85728912bcd4ad79e2abf57c4e63cfe2a1b114a1507b306c065e93ef83e86fa9907cce5c782445fc6a7b0a54ce7914b1bcc5ccf6a7e0af2cc82121d88607690887d9fbc81914620fda55c12bd55325b5ca45698a2c73dc4ef25e9fc888b097d5905e60c27ea4512b9ec5e947b10cbd3693ab8184e574a27d69dcc67b2ca85f09af339f5a7121837967f1f3cdece84e75cdf3166de68b3f8b9c679ecafe7869252f27f27144933fbcd16fc1f252d82da62a7f552dd5f5f8457e7115228307cea22d322aaab4362a87b3f84fd8129e8636a5128d8cf1d626b4270609109292d0c9efe38baf2cf679e6a0193df88494d205da759))
(pk 6 19 0x3f2fc7ebb1aab95e9ff3b1e06cfcbd2f09ffa27bfa2f37a5858d3c964367ec7f58a44bb5540629be7695de58fc9e7cb31ebf4989e690f)))))
(pk 9 38 0x5a8463f6587e6b2371d695a9e36839fd388b95b1f4e96b7a9d7df0d5ecc706f0db2571d59c4756a5a7c6c68d3ed963d96670b87aa84b0bf5bae2433f5b2d6af79183efc06c1a3888e74b99db4b61517a54252e7987e5f6dafc2fab893d66f93db63abf7088e96fe6f09afe4672a6e61b1cead06de6aaad2c6bf4ba323edde3c29e79ec615d5a5f6d89b0c2c15de0daffced497056e165d582e7f05eac86d2238f62e6d4b8ffc60ac9ec76cfd3ecb2319c1e39d2d5a25ddad4b66f4a030a3aacabf37f07aed9f9e73e5b2ad2c47be6f658683f0d97e3cfac861a4b557f7bd692d9bccf9b0129e7f462a13d19395ec1219085e4c3b7427862f6cb3076c15996e24a43975aae847eb5ab2dbe4d0d5a47b6725ea85b80de2e5474b8e83a8e1fd519d2fac3501ff52e123a75553dac6573e304b967beb7bd6a33d53a95cbe33e6c1bab2aed223dd19dc22e933796fc95669))))
(br 194
(br 54
(br 133
(pk 8 25 0xcfc348e2afddd5c0c638f42a8acb4edfe576411c45a4bd70b431b6665f9dddb185b05188ae1a93b49260d0378b65fe6f65e6cb4d1e4b92f77144b86210b8bb6906c507cf95f032507b5a01f9b661f66d3b0f50290dd2baec5949f80155d072d618af83219f10b79161c2a713165ccc9d98f875d92c3f3f9d5e79292e0cbada6f2ee6cbb3e27228ab642f7e314c5f197eb1496dfb13a763315e5c5a350b92e5bdf55f9)
(br 105
(pk 8 27 0x35d72424b3788e425aff13f0d9fed61ea7c47397ac0dbeff13ebfb0a9b6f87e84e7b1d9bc5d864580cb69a332b9d4bf17a889833dc5d9b61a0b6109b416ee1ac790fef05c0d2e9dfb20b90d7586c7b636c952ef5d4b169cb1ba1def6f161073b05cb732728d8de6b333de33930b7174bdd941df25dbe7b1ca19fede5b1bcb77444dcf2792f3b2698666a406bf4ba3ea8f66db2bb2dc9ecb11c379ff583eb6724d0dacae979e75618722e3e0b1681adf0761658b6f6330d1b093f047b593ff0ceae54329a1407b6399739ea6d6957a517f2e5fef9ca36c79ca974f396e91675ab)
(br 112
(pk 8 27 0x1ac47df15f64db0298aaf2efcdfe83914f33644a21ddd5bbe8e5762845efa389eee22db9b63384967bbbeb8dfab22ba4af2dc411888e5f0e556ac66d3d8a9c92d1c343c26c8d93f1e14c0a5a15a1755a3928ad72ddf17fe2b1ce7e210bb78df81409fef9e23d62ddd4d95c6bd7082cfcde2fc7d1b61a963bf3146d1c4fc43cfdacd1e1cbd70f47a957a2ad62ef8be5b9b41b6f06168d44fd761f89720b6d6e796068a92c945afe219ecccd95dcff9b)
(br 77
(pk 8 26 0xe6fdfe9f124ea7bd921f2c87828dc5a5ea589f8711decea57dd188e1df0f49de298b9b16c0c33bdb36418766dfe472bc8b3492e175e935cbb65fb143d3ab362fbc48983c34388b9082e1bad1cde9b44727453c49a393721d166b2db3f36ab5e78b694af0dc98841e90dde7211590f77a188b272b969d316f1d8ea574f87ac59d93b5e909b8ea97269293fca0d2b9692e2d316b4841adf1bbfcd7e2a4871ca475f95c8a3643255eb92ad34da2d237fe39cfc7221ff1f98a4d115bfd564fddad9fc3c5fe1c34960b9fd57745065c86270bbf6db2bd3b0d95dfe4ba65d0d9352e6d4ecb4a82dddbfdee7b7bc1e4b3f9ae761f8b48a4733)
(br 170
(pk 4 9 0xefd7ad3babbcad719bc4ea7f)
(br 113
(pk 6 11 0x97bb7255ffef068ff261cc148effc510dbc5d0d49a593e5f0dafeaf526d32dcea57dc321edf)
(pk 9 29 0x21c857e457492cd9065dff61ab6aec4e1fdc9159a72e5ea5eac0642432d9b55a44e7c44ce7043a2f3fba58ceb837880cc58adb25ff65d39cf649095fe8dcc4a97172e85d7aa7d46e6e9472e8bed90bbcd6941c3d1ce7b23cca6cb2d5a47628945ccb434d087fb6f33f5d81a5d74d8e7c00dd4bd6b4cb4366e831ef872ef5c8e8392f3f40a52bfc78ee62197a368a57ad23693ebeca83018cb43e841c72c0d7db91721c5a574f8c58b8f0b422dd06bb3581dd150d3ea421950b85b309493360fee8b496946cab72e5cad116e88a8642292977985d8f51ffe068ba0fc3f5c0f10de9905c56ac271dd15fe9712d28d2fe2290e5783d8f6cb3fcdfb8b299b1b7732135b3f3fa7c96f6b2dd13908a490c3d1242eab799771e2e657336f655fbc6221ee8fc321e5a5bcb2cf8e4ea1f8dbdcfe3bc66dcb3f414ae4a524332f64cb6f05c3d47b14626586bdc65e3e1c5eae59fa8f21b1ed65777b036667dff0717a5ea2ee84564d4a9de6d6d80f666da288b4ef2d3b6e23692b908a0775ee4e0f9a8da1b06397056eb6c5cba032518b3f5d1b25bda3ff452ad0daf77cbf37)))))))
(br 44
(br 112
(pk 5 12 0x23969b4669d9fc9427df0f7ec27ab37f14b189b)
(br 182
(pk 7 26 0x14af50e6d0369e48f5eadf0f3a87197343b950c1dc76e7a6369dfbbb8cde8bd7e570aa2c9a755366b03055e673d6a737769de7d68bf716f8b8a3d6e63b694d902955f97ee79b49c39472f1ef78d3bc1f6d1b74ead03bb84e72a163a3f5db6f7)
(br 38
(br 120
(pk 7 23 0xba01a5ce91f965ceb0cea6b2522c0ee83efe798f0b93ceb4bbb6f5c36efab97448215c3d632be0fab0bc7781f071081eebcb92819b52c38eee9763d9f8a48779d1a46cf5cbd4da0e41fccaffd2fcd34b3fa32350f54fd0567ebbc69473fa75ee8b496ee61df312e0e6f5595)
(pk 9 34 0x3c5dcb7569b52e2d19e7fe35d1e11a9e92cfc4f4b359d198543d36576eecfc3633cbb8fb1e01720f80522698c1b99fd2e38c7d9fa635940f6fa050dccb4d9ff06dacef5c73ceba90792d0719ec61fea3cd7770d87ce89f5629d8ca3e9f95d31cc4c1d7b88f04f0f87aca6f0f4678ccb19dcf8d77a0e88f6c662104eb9b68f8a00b8c7793b7081e6da38cc0f4b67efd9a44d8e5520cfe53aaf46d0f5a831ff6b791e5f6afd1e7433395ead9f78bd3bbe199a440a0f4f155d5ab7db61de72374b1b20f358cce8778d60f4b88f03f14bd56d5991565a373f8e6eb3f2fc64d6d90ce2950d30719c14723646cb1ed8b466a6d80ad8dd7137ee05618bcd56711ec2b1a89b2d6293b25ff0bb771df30b46ec331c5415c0abf4479be3d602b14bbd1e70a0a34f5c16fe65a349490aa8f332caeb9ce5e12cd25713f7bc6683b7cbbae8e7aedf1ce7f4b8b49644db19adfe3308226d778778c4e9c26fc14470a56ad99c93d050f5b1a3dd1992cde1def7a0e54ba2d19fb8f36fddc67aef3850519b6c624b1a5072f20e1698e7f9c8d23722635ba33472ee3641cbce13af05a3c7b11dfeab415b1afee9130efbc524660f0a83cd2df33fd))
(br 78
(pk 9 27 0x7896bcf7f9c8bfc76b656e49cf25d167525d295ad6168b79daada61faf8cf0df2b0c9a43325cbfc4772ad85c0c23abfc61b439350a0657ad07eca2d4196cafab9fc2e72c326b65fee229459cf02ce51f6d1c75a6d7538c0c2ed6741d471ec17ceb7fc6bbc840d3ba3d3bce2b08d61d276990af5a206573e5389d6051130acc9c50459d3af1d3f14da7a765207656c6df0e91e0a0e9ec94b56adf3f8dc5cdc231f70db0e0f57743a7def79c9a73c4ed3ce78d93f6ae403ba5a13efd5f32394b0b1ddff1cbfc0f141b21c0cd651957e43bb9dd7bcc3ab63c6d39b507a5a3302975e6f3b94e79d4da41534a3ff632fe64af5b18a4aca6b39e036d1b5cabd4d20b47b4ceaf716cae6b5fad42e75397fcece8a0956312544db1a6326b66eef728f1d2e6586778638057b7712a266b3d848f13741628da2c52d8c9bd23d9aa39514793f56b7c14ddc799d2bc3cb818a9b42f5f2b581f42dc3e18949a3d1c6ee78a5583cf6575a90bcf2be0c542f7e1febf3e152ea503ff2f)
(pk 8 24 0xf467a6513e4ecfedf9cf2d39f39a4f3e6c4f7f48e44cd8cbe373852cbb3fbe7838572fb784f73b206c7b3337f1a141b5a9d467fb9c574388f73298e6fe342b91cfecbd573a13ceb64dffe1ed778dfeb51889b0ccd22fc53142fa78e3bd2f23a778cdf1ff43d9e7729fe31b317fc41c1e9d17f1b6dfd18937770d2e5a60d9d4cafe8c51b2fb244d91313e7d6a7f06cebee2f37f181869db385fe37ab2ac2a71ddc33995b2f7d323833817633669a371366f28f19988be0a2789e330b44fc3d359136d41d77e73f84ff3dd1134b09ebaf15a8dc968539f3e7e27e6c5dd3ffcabc5326d9cf388d45e2bac26987)))))
(br 34
(br 38
(pk 9 31 0x2d2d6f4791f56c30904787ac5ad9397fabe45156493731f95616e9915d21764a79a7d7bb8bbd592c9e3341dd63144c5ba3956dec5e31c311ecb3e2b67e330c40c6669ba5eaadd623dd658d85df56f3648aad4ded90d9cf18cdfe559e17bbad8a88fdae017d3a3f8cd44f930351b93cd997b18964724eae0a2593d779c466df37fadef37a0acb1a8e4bbdd2ee8adae82bacf32d4dccde5de3633e30628f8acdff458556cffae1fa0aa6c9e3378bcf6d9bd6a75d57b2120bde7f56edae63b19a5b1403472b5c66620638adff36c6ab5362f6d75dcf0847e5352c2ea15933ae3df7eacb701a5a9b1ab632fb93710b4e5742a36391bfb89e66291547bd9d89f724737aac965ac1cfecdb6baeebbcb2ab4ab57e5d0714925ef596b52f1cf4995dee6d3891675e9b7883514fe82b771597058721cb5ab3d92f74ab756c896874a1a4d43482f564a4bff77c43d58aaeb94964c4742e5f9)
(br 112
(pk 7 27 0xe111ce26b36b3f7f40c4b4b7ec52bcfe0d79c5a7b01dad85a2f12fd6e5f9c5373ab27ddc174ecd7ae82b6b93b22f6332cf32aded6acb25bf2fd8e75f14be1de1fc1fd5a3e80cb19132feac5a815b19c2202a58f0efb2fae38cd5055df3f2ef8a4fc57345afb39eae05ed4c46651e4db6d9b)
(br 78
(pk 9 25 0x3d95c533e4eefd772bee8369af78a4a0e79dd7fd9577b633d8b57706a6262925e2fee94d7cba7f4bd2cf32f78d0ecfc2fe72fc2a0d5fb6574365257bc67d1f5373628ded4b526c26c5cd1f415949edb19c3961e1930f65762b665dca6b0692b0c842e4b9b96d5a07be79822c57e3ba31584e7bde26c9a55073841bfd65a4dbe4ba766eb1823dedd210b90c73b1e4b0d8357717c470d8d45255f6296c6f6a23b2c5f7b79d2711e3f85dbe58dfe2b6e91cad5e9b4a78c5fdd36aec361773def28f4b389328e6ec22c541b3fba7f385e637b52f77ffa17c8e73d779636c7968fa8a5f818bde32f0d85cbd721686db27f57c8e6b3a950b63e9fd3f85d8f4ece2df0da23c9a977bdee8fbfecb1375631dad496bae5be1ed1c9f9fc475de5a5deae5de7c2f93e557a975aabc2d2f08f77fb97770b14bbc84f397372ef16869fe3dafd1d31347d2295d8b9f9569f1bb65bec52b8b4ab7983df395fdf6295c3744f8cbbfff89c641eee0d0ac2938d491d3692b99f93ac244f8d3135dc71d8563176ba36ff40bee1ecbedf16ddf3b03d62a7e7726cb4f)
(br 182
(pk 4 13 0x1160347db41f59fa3eaaed2bbcaf66c4e73ce1)
(br 77
(pk 8 22 0xcb169cb0d036ef31cae9f4ed26659130ad7d834be719a49dcc66dfb81a8e1a477aee2b8f406a4ed283cf8cb71e9b4e4d1c8d9e72dbfcd817935d7fbfa0d6d723aeea3d5626d05c522c2f91cc45cc169c8d6bd4e6763973cbbee5ea6e5d0cfcefe5dcb0cee15a70aa773bc28cbe731276f15de0d5ddd24715de315e8cd0af23539e362af8d050686a5f1896eb0bfa2e15bd80d0d1a5ff6124c1aa44b838697490b905ab1c3e40b86dde310c4e11b0f73b9de0f7c6575dbfe760b8698e85584fe5f3ce27ec536c351c4726d961591620837e31a8d27fced3e3119a4d7a5ef3)
(pk 9 25 0x3cc82cbab4a328c71b3de29b2ae45e22eac9b373ec6470aa5f6dbe47068bebb0e370bbfc678ac3073eca753898ec362a0e4717e1cd45846b0f9b094ab94e2a61cdce6af712df638d84adab47d30d2e032a8e439b6548e842adb1704dd58d41a5e83eda44bd85c2151990f243df6d1f4572fadcdb5e1c3f5d9fdc519fc15fe2fe590e4d90f77199ec06e58e25f5a92e666b089cbac234e5d615a8cf1e584a41806fe429a035fdbca882e6c82c3bca8f136bbd8af75dd0c4161cf38d5fd415773fe6cb2de97872e6cd45ed23786de7242b06b0e01bb79bb4a8f1989b5df0145d871c51cc4313d89b498358a339de4b9077f1ec4abf2a3fcbd940fdfe6e617d7c0dbd5d233685bc9de22b472e97a99f910c0df227628d93e7f7f8bf185e8dbfcfe4b2af73a9ac941a5ecbc7b7127d8b6a1ab4e7f872f5e64cb5798fb3b))))))
(br 24
(br 100
(pk 7 19 0x17a8a07968dd6a7256c38752c0fb0b64543abd3d8ab65febbff4153b267f8b50e1f1513e4ce5b22267490f52e3a069618da9cf52498b46e6a1c9dab0dc6617398295666fff1425dec6d1f5b18b9a655e8cc85050c6f50a833f874357189b6285d3d561a1597e0db7c67fd02b7549815836ad6a12084d9e112b5f9)
(br 30
(pk 9 29 0x5dcbd5a9b1c98d9b19a9c2ff3f8ff7bf1a764a1aa4de76c9fc0d331b28fbb0f0e6ce14f28f26c2ee3756cfc8989b6c67f1e1bf0f09b83c2bb86c478bf73050ccc44ee0567e0d379c2ff19e1fa23c624b66d761aa7968e2c651052d0749fb64ae0d4f4ef26e666f68fa70b159fa6512eef06c9b0d623c069379b7ed771328e46c89837ca75569b42e741a430bab4ae7136a3e9d52e7f3a13f66fce1ece868372619b66ed051d171990c1a4ae5063210ea941c83eca4caebf13737306c5b9fa78bd4f5ea7090a3ea23c4da0a7f3aab43f06b16ac82da85a3ade0db3625a26c537b3f558cd32ff93732266fc65f07e1eccdb19c21855a19b90b73f1360fed8366216a2674f3a78fede377f89e27bf8dc34720d2054f136ff3f8ddb19c282d581b763364f721fafc6f6bfd126e32262755bfbfd7606176292666b54ecbc385774f18c384b33729cb647489b1e9d85fbb867266f0345c73564b93494de6b1b13ffc9737438e41a1743daf9)
(pk 9 27 0x6c9fc624b337ee29df16ad4bbd59564b7baef5dc630e5dce53a89cb586f6278bf1ad4d64bfb9c666499a89b47d7fb143b99cc9b1eb523aef5dc0e1ce84d8b51419f8a0f3f8b4c5a3d7abdc8abbdb1ad623cbb97a1f226530e292118aca773032d3d8af0c57a7983c0f3f7f9d3da383beef32289e2e0631629ec547e0dad6ace3439a9fe871691c3d5faef9b0d074969fd8bc626db18ff2629319713f36352297727030b90f6a1699bfcbc971570f8b050e8e6ee2d6c6cdbdc3cf7e1caea6c967b0ff148bfd1ec4ec7ad4898cc9e989bddb18d547b651f58a58c368e89c0c3d6a3626d0566fac16b77524b2dd57c63d9ab634989f47a0a2931035beb587f2199bf2636fdc67b15ed7e82a1c3d9d7f66c1c9dbd7bc849a333f96dfe173a9ac174bb89ef4abf16a79bfe4796fbdb6d47b637f9bc4ef74720a961ca7bc95eee1a979c6f7628b7ad6b3b)))
(br 78
(br 160
(pk 8 23 0x152a48d806d2bedfde5648c4e5ae647605a2d7e2b55fe55faad86569390c878cba3a72d91cb95fd56b703a9f2e1dbf520af2f9e1d0f1c655764b13dcb7c1e9461b9713dcdcd65f81b5683eee6d3acb1cae93a5a6f8fc3a6a1167876308b3a5f06c1f7622c34b098aacd8c17393fafc611a8beab71eb276d3a7cfee50d8547c27154f0a5cd042f94fb836160da1618e5c4f737bd)
(br 193
(pk 8 28 0x15b2f7715ef494e2c33a909772a6b65957b220a4e971f9bf747f6d0a85671cf977725dc1d0feef2e3625852c225c11e754ff2836e244c8b3696ed30787e4a2f1aaff8c5cbd3234c64b42eb086d0a57139c5d620872af65de2c3390b8ca16ee42d64d6713a8d4041b396f5659c586752b9ac4e589b952504b77482ca41e2a754f8ea2fee17bacae1ebc44b7a6b389b53e75619d77e852921370a8311d948be2a2d64b957d97a715720a4e4b9ab73a14d64b3b)
(pk 9 32 0x5ea9d8746dbe6b2ee5dcb72c389d7f1a793295dafce1f72f561bd4b82b65a9b359c4daa3c9dfb8d9164a39d860db2c952f761d36a4c1af3c5ae2d27e1528f1522dee4bc60658ee87bf49c6d2459281df85a9d876ee71fd89e0da5c8606741bbf88f0dabde398c2f4ea82c7645f19ace2a4a3c9ee12b81696bdde0a5f197071775de301b89c6da6b193a51f0527683a7bb98e4dc5703154f87e175da4cbcfdb7c6fff45fd97b9aca43d2baed7e35bb9872a1cb9b4cfd2ab78c3c27387ecb258347103abeb021e98db931d8b9d60de7836a4b63701657036c7d6259565cb8547e38ca95c85be5a16979a613a5eeedf036d2ecdabf1ca197eb6371787e522a2d752fc36d636af4a4c8b62f8b4e526cb068fe64e375a925a5292254b97e4a5f9521974e913e337c4cbc65f2feac6bd617c17cea7425bbecf582f3e5842b2b5c20a8298c02f7558d46c971d278dcc92e271bafc97724a5b520c80474da71729f1abdc5f691fb6d2ef1ab569059d4861f2d0bc94e500a9b75a94ef7b9c46a0c062ff945f2e322a27a53a9ae760f491f1771b2ae4e32d09cdc619b97907337b65)))
(br 112
(pk 6 24 0xb13189dcdbeab0367f774b96e2d1525819c92b6596708c3e5ac83adf6c81b3fbbcec1e7ca6d25389165643f80b7762a6551eab474149d819b55631d8cfee6d761041a1fb6c5f)
(br 234
(pk 8 29 0x3cbfa33d02bc59f87f7436f3279e77cebc641c3caec56588152e5b8bcd6333fb649780a71d1e740b51ce4c7dc2d7084bbd0d1fd4b0793c1b9b0189e4d06fbed8471d4e98adcc31cd86254dff2cb6c8621a7095f5903e742d2f79ab0d2e3793505e6a1387bc96355c9802f3b183a0bcf8b57a9774b1789dbec53842f3719e0283547bdd2656592d8ff630a0a0a4cc4f1b6caac2b3e308628e129d461f251efebbc51f31a176d0528f498028345cd5699577a0a5a3914a7a7d3285cff772b4dcc8a0cc6d8ed211d7afe8e92d6e630bf62eff4539b5db7cae32f736c7ecfde749af5fb58c9b997aad779c282a656c6b4a8f1045f)
(br 86
(pk 7 27 0x17788157aedf972c50fdbe4f238dc361a968615de64187cc1e0612d536176b2a0ddc185d2061707b59bec5ebb707d08216ec641577fd9c20b6ee4f369cf388b9de61912834dae57da9b23ac2df79a0fa375dc97050820564301148d9fd3307da4f2415ca8e7097c2538da41a270babe58c665e1bb63f7)
(br 30
(br 210
(pk 8 24 0xecb96c4218c2d4a6b25cb65e8053307f5a6d12e74dae20cd4831938fe1b79e4ac33a9ca844e5b7915bf0e8b8364eef4ad75def12bcbdf72f71e1d2755a0e475eacd8da9d999fc36a3ab4e24a0dde83726348341f2529434f1569e472e97d130bfe511d489c4fd77a78ce5cab3a92f9722d1b0b79722723b159b2c6a3cf2663492e2d2763e00a0c6272a7495ea425ea1f9d253cc76331d063f3974e467051906ce4342a72fe0d8bff4f244c6abd69aacf1529958f3701f96bfa76293341c97ab7926e726172f)
(pk 9 24 0x2eb91cf914968cc3f14b59d4da6a0d2f48ed8c3f17dace6c1a8081b1b8cea4a3835c41773c0dbc9a9b58aba7f32793a929b6630822ed74525a5e85f471b6c87e73c6613b696523b4cc95aea6b35177957e9f253af92af72ac067495a4841b1f2d12e473a9aca86ccc1bd6447f200cedee07ce86b6933471f2dfce6b6c83e6b0c65208cc7e2780507e2d4b20b56729ad3fe46d11c6fdec20d4b6fc525d9992dc4069d9b8321f2a3a06c785c47f29d86ae2f7725e8c53b1bb595ded8d479c5ef3bec4c2becaf2715f64769d9785a293739bbbf63934d5a0cd348985ca8ec14828c8ce822d254a462dce63a3969d8c931b056b9c57ef1a933b4c673c36691754ddc348669793314c85c52471b08e3756498ca774109793797f4d634ced5633747797a354ed5a1751eab12ddcbcba97373630b57a529a44c9d9fc6c2e297224efbabf7db))
(br 210
(pk 8 22 0xb45528eafd5615bd3ca5cdc973525c6cbd725eb86ad369d493270e4e8b89e9d97a8412f94e2d94ec3fbb86e5c9733368bd1b7206fb8da5d7ea3db24767e1f93b7243628346a332a3a9130df90f3ca751b63b171399b2bccd999b42e2767e3aab5de1aaade68f26e65e210f1699bc0593b1328f1495ebca7647c92ac960d073478b6ade633259dcc014361209630cf37264767e5b98d3fd34ef46441096f3be5df303c6c642e7225c7386571687902f93a1d0d33633260fccf31)
(pk 9 30 0xc911e631b927e4af033cffadf0ace482644733068668f169c22c6f203e43fdf67e00a5aac330f62d84316389c5cc584ea3496e02e20d385478a3c4e64b9c0151e4738663b130f28e974c61fac6753692d778b45cd4783f594ea6d359dcc66dce315f6f3262971069c274fe94a4c749698c4103ccd8dd7e6394c3635cd47536cc62e62d1738348ece1c050520f3934bc8c56c05558e835fd17351f6274d827b137973c196fa823bd8f3fa14750617336472fb1deab24e8f1acecb0f99c24b8697a0f5f65739e57eb3b608e6be4e10fd7a0f11c1fe6852b89c01a6d5672476a3ce7b596dec65848e66d478e46669db559b18c7fa1889fb1325e82f13aaac3d62c9d36279b97a1a70fb8b18975ecedfdf73850a73caea6c1a33fb0692fb5064e76193500947ff4b1b633841afdb014ee618f979cef0b40146e0dd3b1de9e29729de79325dab3f9e5b7bed97eeee3c86f2ef74f9fc2f3b2f)))))))))))
(br 101
(pk 0 0 0x0)
(br 24
(br 38
(br 100
(pk 8 25 0x16a78363d9d6c99c6e6cb96d92c1e3e09ef60d04f92bf8cacbb40d429713682967fb1edbe3affa0b147bcd82e0b53e0e57bb48e4b4140fbf65a37df13c3ed991daa491dda575369dbf6ac8cedf4ecae5641a4b2dcb989e1f7edda4703392b27ef661cf57d3f9de27ed8a77d84f4657b24e7a1dfe72ed13c6db33f7b621cec8f6513f36447b078aaa90c0d2e6f8dbb5b6ad2d9b2e58a4b521ec752e6d0b8e7cbb43d7bc6dbe5583af7befe8cf2dc4db360d1efc968a6966fc3f8e39934b83b61bdef27a4bfa4335818927505136ed06af64f125e4cefebde5a24d3dbeed5b0893bf22afe8e8050a4f788e44869b9819d76bd8343d8aff3313c7b3afe8dd0eff55b64961ec892c3f202ef87b3a34ca4a052259b6c0ffebfd54cd057f1fd136d90ff7cce4f45)
(br 113
(pk 8 32 0xd1e1750692d7af793dfd5566de4b4497b0ce0ace340a023166c497b7bdb323b464ed5903f6767ef26b47d00437cc1d354706a017b66c8a579cf7edef23ec6794a27ce93c967136aa8bde4948e450ec933d44d96679ed0eed9bd8a2612681a76f321127c6a494e2aa396d23b2b2537f4497bdede40f45a8c343a8e26cb3768f67a8a7f2653d8db72e5944aaa6daf8f55ea22453cfc9d20cb3136989a3e8cf06bb43dbdc26bebd48ecee6aa0138d9c4919e0d7947d22a30351c7b5762b6f7c7b1c6099db36bd7b6f9149f26fe877de17a75edef7f124edf26b00e4def7924cabb4f7b97f5b72e1ee4db401ff11cf5378da0a37cb58a3da5bb59b1ed9cfed99bd05eb)
(br 107
(pk 8 22 0xda7bcc1f9d929144923822f61e4b7f8361a0da0287b93cd83e0fcb8183b2538d5e4737b3f25aee26dfd55b94147beb3acab11fec6cf34720286f9b1ed9c1c6020edec1a9e82badcdf81e9e1f17b3f031abdd3b239d4989fd61c6a65775915547c9ece82834934050073629b78f52d7b4ec53974fb650524c8977eb2ee7a9d7daaa47229771bbac041a49a028cf9b083bdb3835caac7b7b888347bcdbfa471eeee6f6c91505758df8e277db0e1fb931575aee828929e171ed5eaa29a29b48e3b434965b9124c3f0649c387b0f11c99590ececde06efaac96670051d0e3e3d513)
(br 71
(pk 5 13 0x49bfa2f1b99dee8286dd687137be391395ec541496bbc74ce9e0d)
(br 68
(pk 7 30 0x55264a22bd138cf3687187e931b76b6c55ec8a27124959f83693d94b8719d51ecfdda277bf257b91b8f51e53c35be2765719efab673e06971ae56592598d5b19d231edda0298989dbe36371368fa93ab3780d53ff08e07aac6a9e747abb45e44c8af22ad3de5fe1eefb361d4995cb309677d4f2678574f7d7de6f11dda1a55add1f44d9681b0ec5)
(br 185
(pk 8 32 0x276157c667930351e27228c4496d9590ab94949a522200a44cac9dcc8af33b7204f1272278fc1edb67ead4c23122627e33a4519e67bb9b46cf32e6f258ddbe1506a3af4c64cdaa3d9f8d94b644e26d11efe918191c7a82e1a45214b892376f8bcaf8d5fd2b89b18b392e966fbf1b603b08a9feca46a278569d841e328f0d7b125f4914f6649ab2009ae4ecc47a802535781d9e5fd5e90f8c9c6d86a2b360043526898df06f1a4c1e3124d9d548a5648e3dcefea5a0d54db645238044db15dbb18a70e76c140af12ceddcdf838cf06b659b7b0ef92c7c6d8d052b2ed0eecc4d93b6fb6592174148e6a14c624f414ea0e6d67ed91ea7f45dda36718b59cdec5eb)
(pk 8 29 0x364e00b667ec044674d6f706c88d530929e56ce26da53c6312b2db24de5c8b9bb7f6973b98779634ef1bb7c461a311aa99b2df297b9590f46af2c54716d08e4749dec49002d9f6ffa79be0b858e4c758a06809b4a5c8a68adf214fbf079e37bdf0e9da3a26db7fb1ea2747d4f1083b11c989b2dd0c1d6d9c4a4b31aa791313c9226d1f4a3e4e5c0c4f6da39b34536d59027e37b27b3876763cef93c02ed310f7bfb189f9b2d24e0a870bbd592aaa5d5a5b3dfdac5233384988fb9144e6d6c8d91d9f92a5c7b06a057f556bbf9725dd2d3dbe13dec0d07a0d7bdf2b8e806a79d21296c6cdbddda5799c0d3b22a4c496e26cb4c5873160be384e0566fb641e1e84e173b771ea0d628412cc6258d054f3659d9beb)))))))
(br 62
(br 107
(pk 9 32 0xaf3af682b6cdb71c98046dbdaaaadfe012f2ee536714d0159b49ed85c840d547aaac3f38c8a23ce32a7087799c0227641125be899261b238926700a78277beb799da19ed869e749aa8779bd694ec1da0a2f2591d7707ef397cce067c6f6bb92dfe741e17b1393d777f4e249808bd4be3c3e76d84e2fdeaa896de1f9681bd6158b2ced7dbcc1aa6d69008431146ea71bb981442b154635f6a7e8cbe29de86dc9bcc1f073b98bebee19554db710f380cb8188b6cced98eb46233b38adc23b0ece149bcc1abd551aea6d69587f60045133afb53f79a329b1c4ec0483a9ab95e24c4c3c657b667445ec7abcd55dae791e779db0e29a28c82dbed438ea9fb364733ab2083f9cf493a37395ea27eab7b12cf6359c4dbc69899599337c96f38fc2d24aa8337b01385d6f30f6028fa1a134beab5fa3b3637c9fe7395eacdaa8779bdfd07bde4b23bcc5f67439a82f93114344ef38e87e675989b)
(br 68
(pk 5 15 0x1ff9b43a2a99265f11adccf5037fa1dee313617c3b14dbc3f79c74cec5)
(br 120
(pk 4 9 0x3df0d0d7158f39ea7ee36db3667)
(br 113
(pk 9 34 0x4b5323b37bfa8283b6ccaea7e9dbde1697de71d7182f0822ef9382804b5543bdef6fbfa117bc0d87c445403c66d0637bcfeecc1b981fb65a6b3a5b37c4f24c6de7553a23292f76b6e5dec7686e29fe2d56411008391b1682d2e6f368ab3f17e4c8ec1d83c5ef7b668dfded51ef3b7c75c6096cfc95a32b1e4f6ccda727a4bc8f5ea220d2f91dbdfc6ed008bdbef6c5bb0749e42498d96c1ef389776f633c94f3a4e5c534987274e33b76bfa26cb35ea5f79c2b2c633d1d86d3a5e1ebde989a3e82227ce84a9a8257a5dcaf57f8183c9626c5e1caef2d93250dd1e17d596faa804dbd8c97c5379c2451f803eed866b0dbd9d76a626b732b28fa03ce808f567ef3834dfd6769d65b3cf3eaa4adf034ef2ccda1d91454dec547044a39b0da9d907220e4889c86425b0065e4f8cd649debfa00d57bdec95764737b2096626c5f67)
(pk 9 34 0x17add87e0f06a795e4713eee2f01a9e741eb38dc03dcafc545e52f6bd48a0d5d89b4ff9cde5dd7e44f7c6fb6c5eaf2590ce12922a0a13c98223af62a52aa01136ed1ed090ca3cc44e83914ce9e9d96851e747ab25fd06b2096626c6a0ffce0415deed64a9aee3d4b189bab1253c105142764b209664556413dec88a9141a3af3abc6e673797c05c57fce2f8d89dbfc64a1bcb9dcc5ffd8a24abd0795d2631536d644e55ef8a66a5201552d193c63539f692ca579ca0fb6f6451efb405a36f674962f22822e5548af23d0776a7d76bbc769687ebf0dd597aef8f6930da7db5fd4f24c6a26c5f6737a31ed590a53daca778a914de3733b7c7aa3872f1b91a8ddbeaa47641145b6248c4df8a3fa5a2a48042e2af6df238d8bc6e3d44da3e9595dc34bb8755f41c4fc6787edf228daecbba5aa96c9f1710705eef2fb6d2616f6b7c6efea79260ef14df3b1f0c83262ffec744db8c7a87ec53395ffe2fc3f1369db6eadef0f57611dec6c7b4f13cc440572ff0af5317305626c623d42e72e31d0d13cbe06b79be4e6779fac1f8bbe4d8abbef8049e2f8344de3d9b)))))
(br 77
(br 182
(pk 6 30 0x9d98b3f06336ab4fea6d9c9d8984e578cc1e33cdaad2d9fd664eead6e649ec87e0c676eb6fdf8b3bbc5aa3cd9ddc6df9869db0e4724f365373bde71d7189b19)
(br 34
(pk 6 24 0x33d77c15479c21eb6577ab7d259b13658d9f8cd1f45cdef18bcdbe25392bbc592db67ebf51e4b05726f39278a0d)
(br 254
(pk 8 34 0xf84f6cec55cafd95db6a7e63b4ed99cf1d2bc4edc8b455d6f3068b9ce7ba4af0169c5f15f479631b4cdc4c434ed9ce102f54ae6d288e7eb220b69768be0ad4c33b3353661133b61d5a464c4004e48d20afb6cc019d8aac4ccebbd1dec768a73bdca0d7ec8feed3b365739e24b6c4113bded087b35250913b31dedb30ed777ece7938012bac3da6389da739edb17f2086d1f0b89c3cf352baadec2e1a9d9d969d995e23d3f3b5b34c26d082c824969ce7e48a09abdce7926a6b3)
(br 170
(pk 8 28 0xfff3ab63c490bb6dfd1891c27e6416743bfa3175fbc3f51e7f97319c2b0b9aad2c930f19d630a7e66725e7ebb9578a17c3b23b1679b06fdabd4861b0fde57e2f16bad7723b077bebbde71d24c1aecc3579e4b39e33e768e856bbced33e6ca0b4eaa465755df67bd1e00968926cdc20beceddebd5fd0ad6e63379536e260f1aa4def79cae5f3b51c16afd764d0bbb4948c2b2705fe35f61db099dc4c02a6ce2249c28ec83aecbbed3105f55f1bce271ba9b6fb898c6ee5dcbee4f6cbbc5df8c62cfd7e7f0d85d05555587a758af2f783c0afcef3317b46e168cf7c3b1c653414be013859b5dc241713023733167edb62a6126af57f5ef07bcb7c20f5bd9927bd4d8a5987e1725bfc1d99)
(br 74
(br 264
(pk 7 17 0x1a32e8caed9844ccafe371321bb56264b84bc1f4f8c2fb6fa423da11769895f17530441b57f4c627515f4e1755768562e71e1e331da71d0904b1841079174b4e57369d48e985d7c4c2eaace98c22510138da66729155596c2ed991c6284113c8b929fc1e47c6df1738a2e26ed27)
(br 198
(pk 8 19 0xe4e880b561100f9db20d768562e711935540acccaedb384a2008eb6c5c12c924bc15da15bcce1f1c82d3f4c61595ce5eb66dd2df69ce7bcdb30b9394fc4e2e6e26f317ce12bdb3530cc759c64f691c3a02b48c8ee666863886cda5054798ed17266e7ccd88a18cea3cc83f3733ff2bf25c36322e5fbc93c982d3957c3e9f219c4ae0d73d482708a205554059caed653f920ae4a385d63)
(pk 9 28 0x3a207d2f8845a4769834a64a9f16cdcdf4302b7255815b91b14cc41bad0ab2a12c90ac4ee52392963749a65f71321078b85f0babe0f238cb6f1bb40ad77191476c0e98bf7b60f8159539e153317bc84652eece125a5dd27be791703ba6e7ba43f1b0523ee7e9c72af1c436ae3fa11cf372052aceb7c1fd649988e267f728f23dbe336fb40ebf83de592ab6fbb54c9e5c0767227e9367e4b2cace4a6d9684fcf09577615ae479561c6742bb2aedfd7bdbe49a5bcea60f2ca4b4983f898c7273c76d95ef771379e1f69c4e4d473fa6249aeecd83bed118a89f897fd0b9cf55f906276a9bca37ecaf2f9934d910bd31b2e9b4431afbcf17d6139eaabede45ce8c31f71aed38972b80bdc5ffd851d981b188083b7ed0dbe2feac2412c63c2537f41eaaf71917177011695c5ce35c9a98dacb66d3a10362328a8f2bac56c538bf61739ed3856d990882054b60d73c640ec7c5f0ac5ced6554c726a630822894da757897f717d62b2b9cf79299095ea3c62d67b40add6f70bedcef)))
(pk 6 34 0x233dd92eb01a8ccd0e20bcfed33ff1c2e272fbfd8c70b99c9b4c6bb802159c5612bdb3288a6b339e357d247b8828e66d1d9dbacb6dc6d383b192153f))))))
(br 30
(pk 9 34 0x89ff44fc257767e5a3b489c988c8997c7bbbaad2c9340504e968e25990bf36207d0d4382f80cfe8457ed99c48e24a8f05f6c6200e282e4fd7a0933db1cfb3f080bc6db67e317217eb4bbdfc7ce977c787a0e8b4014e9289dd8e5b244c2e97558b4dabb3f8fc3acfcfea0fe5dabd43d3ff5875393a7f3387abb79f388e1a06baf36f6271b0c40b45f265f2386c3d79093467139e405a3d77a0a9d8897d5f792b90c1b99c4bb16892772e0637f046a73b1b35873fb6d0bf05e30f0b39c68e741e68f19e7f4b97d4c4eeed2facc792c921e175ec61cf46c90d08cf0ed8d991d2e6acd8c55914d3b0d87ebbed1e4e8028a77a655407cbee50284ffc8caf563d80a202f9ccecd892db76b6367ffd18f39e375a61c57b0727576477975bd8923fb39dabb2be28fffd05eb957c86aa53053a24bb58aff3212e6a312bbdb8c499d8099872f625bf817deccc89b2412b2bb9312f36871050698e271f1b05d278a25a4d76db06abd1f4f5)
(br 186
(pk 6 16 0x157f58f49aacfed907bdc1af62e6899fbeb0ebfdd89d7c7b2265e8fa0c4cd142093b3d95d6139efe834ac8d72bdfbf3)
(br 34
(pk 5 15 0x37bf87bbe5368a79c39bfef139bf922f936c95ea3d776414ca0d)
(br 14
(pk 8 26 0x2ef7d9f87e71f247649ca7c96eb0d004939d9c4c72b2660697c329def61eca3ef0cf147fcd89de33312b2322f8b9d146fe412ccc7fdf687b4663a3b176641288be19fcfde13b31537b6c90e1acdb17b7c716e73b7ecb3271fc9b07c9273caf09def67f6fb44b31448a715f95e27ed3ce1c7766d382a389a313f2599a8f38400a207d47e66f9b9ef72120bd8c43c24e3db6576c5259c9c2e27fd2bc798cdee5723b144014af649c2377bbd7fa1c5fe3)
(br 42
(pk 2 2 0x1a99a63)
(br 66
(pk 7 23 0x14e6315e469df626fa4a9b2bbdc4ed6479333d93bc885e4c1e58999378f65aea6c579c74e33b045339dacc4966c0c8cf7c1a6f6283fefda63b36713cd660f73bedc78b13439bfb58f38b365996b95e02798cf20a9fb4ee3)
(br 222
(pk 6 18 0x4ecd98046ab4a7ce33b13b6645933364a1c19f988a16ecd7da1ce7b20a991c51f1fb46722b363a6457fd8a6af2778ae3)
(br 258
(pk 6 15 0x17dbe476520ed8f28b66639cf259917c1ebb3b4cce7b4ea7ec7b36ce4ed9b7f53bcacbc8bd7783b16b8ef989d8ae3)
(br 74
(pk 9 32 0x8db31c4cde4a5dd2bb5f8b59c1aeb190cd180992ae4eca0a77bad9ec2649da669f21ab4b747324f723bac96df388f95c8e904c712616ab6f8f0af5413aa7c5ef119d2dd69dfe39be464e79b84e7827ad389d4b739fb327c2f6cc016cd9dee6b368b5ccc9d938b9e630052ead0b8195de39c2139bbad3ba7e0cd61ed39ea7eebd64d439ee5d7a70355e8924324c3b2924d6ce724c733169c21dbb93bc052ef377589f8c0053367ed3865e60e8d8cc2d373fae479b233f78e56dd7c6368b836840472afeb2719aef70d76656a68020c1cda405d6d65597683337c89aa637b9c45f3b2766727b130dae789db32b28ec1f0ccf3b1afd47931f996338ac2639a95c71d9809fe8a7d7e0d51e326b690d51f69c60fe9dcf13be369efb2634edc6bb9393b2f85e91bddda06ce02329d93bd9d7d92a64ec17dc9a30b8c90bfac93841f39bb81e362b9cdef19c7d614c0f9d73dee385b423b3e326812e78087a0fdf8c8db4fc4a84b422428ec4999af6635567315593c49ff63ac73c88052e6a79127c7a2d645eeb16d4fc04e3984512681aa95929b4e3f8e5b236af81bc97a6603c955388fe6e298b54fca95f2f759ab39dae323835b32117fdc4eaf)
(pk 6 28 0xa0b7d3ecd9ff898b983b4ca2d71d192389c75d995cd676bb95efd8347994d860ec640db091de38be57352bcc7234c62728be92d3a9f8678abbc8ae3)))))))))))))
(br 74
(br 224
(br 113
(br 210
(pk 8 26 0x41323cc98bca441973aba473c883d9c828355f4faee6c6b578641b48ac6ceae0b9c078f88b3d8996b8b6754202c4adccae2f114fbaceab49c33b2fb638a57496d37f4da97d39fd4edc479b7c74aecf7a0afe55f67c91d4228d1c794ecafe4cb9483ed6069110ef4e4d497163351634ba18a55c934607cca191de49c14e1069c5d673f524c4b0411abcbce4c748dd60d7d4613eb924ed1c186f60fa06d185e4c9eff392d6e6eb4642192be9cf372622dc312a9dafb2babe0c62f792384481f4ae1b00557c8e32a4fe985a26b5d27686395d7969caf2e35a1044746ae90f8c5cb68e7fa2e9a5c424837ac2b)
(pk 9 23 0x13b5b999c014e326bb1a4671b0686165a2c22641856c66ce23162a2dfd65bde543166c7e6fa38f714b383d0a33a78617f59618bdc89cf45b4ee431078e792deef32c62f07c9cef05e9c52e4d74c42b01f584ecc5195d0af739e7175815cef79b159667239d13b7bce24598f9c1f9fd7bcb4ae431188bce73ceae58f3de7496ba18b8975acd147f20781fe60d758a4e3264b8d92664bbda12526e422aa24cfe1b2aba6d1f08e1845b38319f4c978504724540c867517bad626c90519542a16c90d9ac4496462dd61bd03f4e11750e99c648f697587586eb70cef89830a7639e464465bc994ba2c9da39056c698ed224c61414e78563a9b561194bbccce465368e517593b49b885a4d39e459b6be33b873602b75e9893a411d4d2f2eb79919b1924d34b0693e68cede64b0691c89482f34318422ce23e916e06034c33b276ce0c32e032e74904149230a2cae78775d0357d54b647cb0abeaeb33b848545d3f35))
(br 123
(br 95
(pk 7 17 0xbd2a2ae2b2cec17755f630e7617aa15320fa768cab9b0a837280db44741276aa2029a29dfba7cb92e1fafd961af9fc8b721a5c0d55498f1542e9761b3f359d8ce46b65788b060771874e5dc524fd3bcfae63cf79dde855b417e347)
(pk 9 29 0xbf190783fe77f4239661d505eecd3b3f5d96856760f89a451c16e5fb84465497fd653f22c35cb0e1ab5e83c1a3523bddd681527d72908e6be609ed08a300d692342d3f9de1a944359d822ebf9848922a461f82be30c82b1015c4de7d74987e07f69da8cb491c8ca222c648faca7782e23c6389d48d7b3b1f197e74f855fdab79b3f758ee280d7cdda4727ef5db63658442b0055dc931fb3f7f41eebcd8d80f8d8af7195227493967626a386a2a0c43d132f1e1aadafcd11715f2e19654d5c557c9e72260f7998f196dac8a2d38243a29244b63e8522ce5ebb15da231f897760915d13cf48c4f2d39e55fe59d81dd3092dda762a76e5069157dd49db889db8a7d5f42bfa0f728b9e70be6c466291471ca4423e45255f3ab457a2a475da906c24a4ea1d2d72afb57c620de8d69c62de76bd09bf10c3bd5054eb3b552388bf8fef7bae315f8a4b957da155f555d91db439fca221eb14c76487c620f7bbc46a49b38d3d174a828cd122fc73c4c9838a8a4abe28b4ea4468e71916e26cafc3bd53ce0fdfb69ca12473b974f))
(br 121
(pk 7 20 0x9e42b6fd8cf3f88e5a3b4b7ac9dbac7e3fd59b4ebad01ab5d2425e2feedd842ce2d75c67df32c789eed718d45eaf154b7c871a318f983d57b149e711a974c7f72ade7a212327581ba6fcab0d53fde5d0696fccb88e758317bce585aa49e75df79cda932d8166446072e23d73802bde83956b73defe03f2799f0b55c579d91)
(br 115
(br 185
(pk 8 22 0x85071fc7991b28028a7b79412277e600b652dd755aea2f605ae73fa729165f90a77aab005af8324c30ba7aa2b7c45b954700d483d5424d39895ce7b2dda15fd8209592e76b39b25d7a4731c24ae317894422596b5a7c6ad57d779cf768926aa824455b8ec0cbbcb728886573fab496ba0d1955974291d180148528a773bc68ba5190c16baeba5cb7002ba886752b95148190d54587aabfa2af1056466765aed5a37ef52de44fab2763f12fb42387988359beb0975f34f5ce329f0e836d15c9d91af48baf97b7d8dbe25ee6c83a93faea4bd53deca36a39ca84463965f8c8e9db361d6dbbefc5e91792bbae2bdcf3faeafb2b50c857e5f72eaf91cf1aa2339e79e369d3ebf2138c2b66eef11c2863)
(pk 9 26 0x13088b04f6a61cb0567ef4c1143e95508b2e1475f2d0b4e7eefc458d51c1ab63a2b768cb73c8c0da723ddfcced2f7f77d8da5ff5dca479700d1944fde6c759d97aeb8694981b9f696e7d72d97a97bf13db7dceb91c6b9616f2e42f73a97dd16e1a2aee915f4e2c6e782b75d3c5bb6af4ea3f8587ffb2f5090794af50a4f8ce30bdbd69f96ecd86a8ecbe51cf459cb0a1f8e5ebbc98e0b64b4ef7124d079d2d3a7ea9d7550655ed0a8ce6ae32dc18dd403734f350fd961245bb4ea0f25eadf843eb81abe12d3bdd9b769d48e855e08eeadc510f5a213c75a74fa38a29d88f9b75fb818ca4c97dab87e12623dc1823ee5851f2ce79ca8672cb95ceb3dd168c5765eb24bcef1d4af3b3de4ceb85f75e6623dc46bf178ce5a2c3d2b923dcbda799ff8c9f4ec8b4b95d092f2eb296ed3469d82d26cd81b1e7f5e80f7c850af753640522638f955e27d502c6b965ea5f4f7a8b738ca725a66d5569dee853a81b2caa840b22cd95e27c7))
(pk 8 29 0xe59d8190b3f18bae27fbc4965224ec840c8cb737f62837ccbdba175c53b1ad58c45c22da0d7ae22f78c5b242e969c35558ba3874898fcd10b8782ef79183f71f25e83c3f79115de6c3a235a3ae7549d76cafc12430d7cc9e5757c9615bd3a7b86949193baa030f09d91bc7e3238e707ffbbf04b8fcd582390d3eacce0d67e0f2bde6ec0d8fd69e73606a8e2f961d6d1e39fef4e233c6fae466d63c0d8787fef0eff4f1d5d8abb0b8677f0fc7cebec63ff6ab41a4b03f1d3b6ec76c0a8df502b1041ead4f07fe2b2ec9f8159ce79bfd5874368141b0f25a26234ec18e523e30351607e457989b39b97eb)))))
(br 214
(br 105
(pk 9 24 0x5706aec5a44ca76e59dadc8b4e57f7b1edf32dbe112d060352a58b6729f3a114d10dc45bba2f0c8456e7117065285c45b91b9c59c08b96719ce4a4ae173238cec98e14e52710c6622b2bba53e2f2585c18eaeb57c5fbeba6a27a7c6e570f4b6a0bddc627952189e2eeb17aed593b27a7ce78ca617289ca4b713cddbe2dbf36c9a188bbb43d2b8c865299c3a9121ae9a85548cc6ceb019129558bebf1bb59daa3c55913216cec96c7b7c32660fa90e485d660a0c057c6ed4f9388b0cf8cd671673fa6e17120c9da2d278dfde4b0f53e57227563c1996a7db24d063244e069f0d916cb1e545e156b5f83a367ec34edbb0fbfac7b64f7ef8752c29e3ab16f3e37120caefc4c7556e539e5bb4e3d4e27b796390319dd4609f7fca1f95c960d1d13b64ba4440de38ef2834b4cb5d8eb643f39769963d74e599435df277b19ca3671a8feb1ef3266194d3ac0573b42b2ccd772bc6ee25d768b40af2ce5df3b7ac367699b3869c6796993932fce659d3b67665d5997b216ef97765a580d33a09b78f27774184e46c5df8dcf035dacb37f8fac72df84928bcdc6764aba397)
(br 215
(br 61
(pk 8 25 0x7594ad246371996d76cb3392fe707e6463c882343eb8ce7b45b52e13b4fd70f57a84aec3f36c8f2cd3a786a46bd1b1b41b2200abf5e81a76333e33a766599432d3ae7f0db2c8c9e359982d27110d90de727ef1d976c9d43a25e73884fef49a6b0e9787ebb06c25a254df1e977bf06844129f3e6585a9e276f990aa7c4fdb9d9be6e0dbf85a9f5bab25c44b733b2de72766a2e0ee2ee0af2cb53b5fa77875e75fe9cce7f2fe7c4f4a2911323687eeb226673fb3f0685fbb79d2e66191d08e9aeed98187e856c99686f7719562e11eb338db9)
(br 39
(pk 8 23 0x75fdee785c6df2924fb4220b4b87a8c93430925d6e2becf7a14efa583623fd3cd7bd61d79dfcbf31cbc06c7dd2d06d3c7fd90e8f396888fe5e1dcd639c3a36ba4ba5461138db5fd671b47a1c4ead894d3cbcec6d3219bd0cbde24cc20a451bad694dcccb0d9d4ec1ff9c5e4f3cc9e3d3aefcfeba326bab07abf23097bece4f2fdfcbdba13f2bcbc6732126e389a31479d13a14d4f1db2504e559664337e6caade6d8d7eedeb11777036bfab2903191abdda7eb864c4f7094bafc36bd55b6422218d8f9e77f088bf192ed39d4446474173b34c27e17f701a90ef0f4658f0fc76eb9)
(br 193
(pk 8 24 0x74b49ec965be1077b91386ba66b6b23312ead2dc96726b1dea5a72fc5bee16978dc27eb0e793b829a9da8b01a91bbad9c5234f19c6eb1d06fec077a2ca9b5e3bf61f0760c6bb8bdb31cfe30665d5a72db522763bfcc6e0ef1d359286db231eb06a31e7772bd746af717a77d725cf74fa789f7e5f951d3a7a239278cd77413f64bfbf192e1b0eef1c18c2e2419292d0b67cf10c617391de699e2f4974924c5b5a3cf2e558dafcea1726866e24ba90b6b4247a36d0af49d0cdac526e0b73f030d94af53580f6596331d71b749ad3b3a6c6cfd65f8c79319baee32fc1d87cea7616cf85cbd4652144e4bbdcd6dce850976ced4dafb34cbecef193b70b24b134582d0edd64cec8644c9a0ac8bebb2c4593b26f5ff651e23fd8d869d164e9db8eee5f)
(pk 9 30 0x2d82b1abdcd410cd4bdc2ef305eeee30cc2f745b9d9c24ba59265ecb2153bdf0a9f8c728b2446233b2d37db7386ad99389b991d3f0cedb9e76b899b6457ac90bcc46a8b13b9311d3ff711a76757487d2e0b6d90c36bef8cb4931ad3de702b3a16ddce332232f55bf9da039308b4379d3b7b818bcb4f3afc964f65bcc6451384d42d031f8a528af157bb246d9c4f144ab27658ccaf0d9b73beb1da4f19a31b73b6cc73848aee459194832449c2262143e91578c48b3891b1ebeca54fed20da5c2ebbad05519132769ea0b4e13e9b1f0a138cbcebec6aab290ea4d3de6ba138f99f8c3a1b5f94fd5ebb42b2ce1f711e48fe9d79bb43d65f5b9088cc4e0edd144894a764b7bb4e0b2d5e8a976824a67f2e18b1c35d109461ab884e6ea6dfb09f988aaf49676970c6e8233b3b254bbc7faa65366f158b5c5ce0d77c20b3a83b0aff60c676d3aaefb09cdde7863eea6ce207798b1ce1e318e199265b3b11ed0726615bcc5aeed6c9ffacba0d25a2c0b6761223a6112ecec0e6e62f2263860a1deb1ce4b632691637eb8a0b8d19c615bae3653f22f2c699c2e97987c453bc4efc74fc64d033668c510da14e257ad2c965851e4e0669f8fae5dd9a2eee5f))))
(br 193
(br 133
(pk 6 16 0x5fcb98bad6e372bcf7e92f42cea9f6cd925e9d67616f2e546d06759c4d6755eb9556bf1bb67411ca3b2e4ad9b243beb4ed17)
(pk 9 32 0x5f93b2d26a7b44f38f716df85a240c7be9e4d07cce5c13a78f42dbb846e5506761f1b2767be5cc86a164ed7a4b3e6d16ef785048325d3b4b4ec665b9e7e74c256b93b722889c78f3b528caf3968272dd14e488e7cf7e927672a77c6d1258e74cf70c64eefc2752a0de97a9a6b6ccea710fe8d924d6d36e1433fb8d4332e4edc419d0cb8c8c3ef730053a92ee40eb4c769f38ce8b862276cc49994b89c62f85ee3a1cf850346671aa2c459ffae23d6438cb8647c6bed8e33b1acdaebab557415f85cd991a77be15f6c942bf6bbb590973207da468b102ddfae0d8e26665f6c322e149312a4cec5b9d41673d0a45b6c3e57bc5fbf700d1601abcd59dc88cbf9d9a61b1fe32a34c75273df8d5af34f5dc640cdce95d9ad9fbc4df5785c863fa6e60f0bf99bfb244c55ddb645af14f09fb3f2bc55410b8778be7f1b2ecbbef8f40bf569e1b0ac66057966f8680fa76170ffae755ffedee33188d41f3dd3b584e20b6d8ce5f8c436f886331b46199b4fe171ff3f4b04680ad8c4fd7f2f564ec1b47e38f72778ea41b6b659deb))
(br 70
(pk 6 19 0x1d0d21e4a00a1b292366633c9e4a00abd2fb0f9376b3f0a497db1e5bbebb6583a1f7703f645f72611351f823c6bf0b889b91ca5d4b2c72173572992fb179b83feb)
(br 72
(br 86
(pk 5 13 0x4c3d7855f9c27153663be15899eea7e12c9295dd6268dd6beda7)
(br 237
(pk 7 21 0x968d3c1ead221d430313fceed49afc958f11dd8241f29232af3c16f1c4622735a152783de782dfd8f7bcda3606e65e8f9d6ae27897687ed90d9ccb99f97efe6cb979d3e4e155a55e79cdc125b368b62f6765bc636bf8da0c6d1b07e713afea732e45837da71fbc4b4a661a8a9c64e5788bc918b664633f3)
(pk 9 25 0x1ee384ba1fb1f45bff19386c208b5c66b4918a2d987193ecc51fa95e12a2ce2436ce147efaf920eb45a77bac4cbf9713bc41e375b9916eb71a331051e451b597c2b4bad76e906a5db28b3675643324c7b40ac0050ad7e6270b66458361fafdb35ded117d775830ba75c6c7cb54d84b31274b9c4851894df5dc93eaef30711b722d09798461b3138d8995edccb09c50ad989c8dfc4c662bafe9c815f9cae6653f16dcaba973a1d72297116b8afd73a8e21255b315ae94bffdf19ca06bf2edea5cbcc91c4c7acba38f5dd62d2373f770d391153a83eb7b49c4166b034b95cfa9989dd66a1a7479478e30a3644cebbbf5cae1f92c623370cecb0871505ca12333dd1369c311992a194167f4ca7093cec0aff60fe331caf036495d4d805dde760663ab494da6b1cfb90caf2b8ae0af24e3d70adc6bf26ab5a606b4a5c66fa929acdaa6ce235dfb144af31c6cbba9bed38d161d25d9d8dd3091633e3f71ca5ef5cbadaade31169436af7afa7270ada469e774d93b1b1ef3bc92d20d3bdda5d19b8815eccafa3efb)))
(pk 8 24 0x46367f67eeb97fc627078a65ce8469f2649a53aca4444654da57968ebcb929c89df567ec7834860f06f8eec2df39d6feb1e52f7af57b9c6461ba3c477cab3f889b8526da317b4e3490cb4e46a1041af775e59a216b6badef39330fa78492a5c5a2703e377a52467f78eed1fc3e5231fe8d20d85d762d558785a1f8546fdef38eb8bef880b8f3ce6e097f5ef339d8e45a121f03576f380dc951b41f2a4aa7ef1f8c3a46ab7bc9c154f0499a9089b8945cc84e4ae52ac7f0f6fddcd31b1b7c77a5739ae52b488b117d7926de58a4a2332bc1b3929252b8afb73b2f42d07a4e76b4a189df2929c457ed9160c9d93b9713b240cbd4f25395fce517359b46e66fb))))))
(br 244
(br 112
(pk 8 34 0x2ec7f724228e73c1b16f5d7e1f94992649acec0f9d4ae1fafd8f4c6aa0653d77d2516749d998a7e8e4a73c9d95ce78d9a65a6c68c3c3d677b3639c517e745a46bbbc85c3a8b3fa77a5896ce17c4c3b22d075cf1a85c6c8fd705f1f2769e1f95ee58a4b276185f53a90c1e985d266049d4bf921e33f625e6fb7c58ca0b179ac858f0baa8cf41c80a44d864713f219cb641e4d1d2efcdda39c5047a613447ef8acd17c564dbf12c1bcd585dc8f61c929f9abf6d8d4d93b5716b8a25798e46333af96c512fb457cef3b59c352bf8c9d93b3576e028d1eb85c85fb2b8921dec051d47287c2fc7d72178b3fbbb2c66d8c446a76a329f93aab9e0d85dcb7f69d97a94ab578e5210bfec6c0d97d72b2abc4cd14c206713e3f3be044d4ba43d9f8196aeebb0d8f0b1e0ade4717227f5caf31)
(br 210
(pk 9 29 0x2b74def15ead6192afdb3d1115831823de3ba4844317c67802afce79296ef24b15ad1220c6f7afcb7254f1cf0f96eaf048595a14923a61142227e388627915b1ca74ea00ad99091caf5f9296dfd8f2d2b55f253f9b80ea18fe8b90d3b99dab484725b744ec444bc93b72660892abe7156cc2372f0e974ad1f72222e344e835d15dd183c164a33c96c7e4902e02a4cb5626602fd4352f9e218c15837d70ae74e51b21bd0e9a35f344cc849556ba1fb65fc1fbf0f3d1226e5dee41b394b423cbf5b15c47755a4ab08ccc72bcbc0b39ee32e0668c36457e356fabed138ac2c379bcf0905ae95c748be1b058a2a6df0b73b448bcf5f9ac9446255f1cfc33a4668f92749a233c950580a63ee8d55f05b4f2e4b88b4e330cef525ebe4bdfa7cd3b9449cb7a6b2318f93f416e73a8b6e2389a9694753609579d86a1f3a961d395fae78e9dae9b8ae4ed6c250a9)
(br 78
(pk 5 12 0xbc4add1ceb4f249dda59664aba9fa77bf6579cf)
(br 234
(pk 9 28 0x31276cce7857d948ea6d691896573d8ec2e2bc2c888d3c27af9da5e3a11973a93b6c215fda30b4e141b2b44c50fa614f831afeb9d8ed54972f1d02c881b0b2956aed56d96595ae2e71d1221b9e8caf211da445e335717a675f848eaabc8f539ecb1147f0b4e338bbda976c9ca37c2cb16938ad68a4cbad16746af85f55ee652578d26a11b38c4610f2dfa08cd18bc2e2257908623c272d92708ab8614a3c9ee775d21f688496e6b55ab5485d524ed2214999fc4fc0c3e79cb5d63b504abad0bc14315509254b90a7847966b3ad399066060bed0ce4f62f68f3f1292256ba319d6e1845ce08a36c66a4f97c2e0fb586684535446751f242911193525536b08ea2709c0d614662b9e79ba796491e5f683122f297396cb2c7aa3c9552685cb73a908a45ae7a9bf1cc9119895f7d844ce8e112103b486b80a11d9ce8c905a3553aa9b2bd56ba0ef352ddb2cb39e3d40efc93a90b0144979b635f78a1a9d184675a47a8612f08ecc313248298bc70c6b47aa35a42e5bb44af3b76662e594663)
(pk 9 24 0xf7945b3793c49713e7c86572225f9550b83f32fca7d764b5d27b900dcbf81381d3f39e5722d9aa91ae8e5223ed659f96872a7e1b00d1e4b5911da5b9c888ea4d6d385ce0aca27423139695e5e144bd551f35888a4dd9fa82576c657cbc1f3481cec976ccd91d47c5ce5752463239ac0d4d95dac80c6c88e5d98194a76d3798d75365723a7e1794acb96178e68217269188db3224e1397a8ccc4d04e332ba322d17913682066b552c2a42e2968ba94497235a5cf8292e7216e76571739e7270b65c4719a7e168d97ae72562698d4fd96dce711b98e2e739eb192d48d9a99325f59277a70c9ae648ab6169cea5752512fd5f578c8fd9ecc8f6939e97578cc068c4953635cbd6cc9c06b4944721e9d87557a1866ae149659a41de52b85d30ee735910cb28b4e5a715687db31985cbd9cd4290a71e5850ca16e3c11e63cde0a31ea7e169c309052e6415ce49a76389de9d353bd31d89beaa6c2b57518185db31de512bcae7131)))))
(br 54
(br 50
(pk 8 26 0xbfbfd94fb3f721aa3218660d770414733866644feb078bdee372124cb472331681b1e32b616fcb1e960cc3c2ef32387e4986fde4493270e254974f1aecfc510aa585bee0697c737ebb87ad9138966efe8bc3f75bf8642e8159fb1e222707b66ec415fd06aec6e330029167ebd5c8b43f07b1eeb25e58fe17c8e249685e1e1f9d24526e17ff44e3fa78fee42a4f1b1c8e7f20d8bdd)
(br 178
(pk 7 20 0xf275ab2273c8ba66357de7b6c228c5eaa526d0b8322f910949ff90cdd5fa8f094ca10f89e2e2f75c28212a98c41429b45ebb9194d846883de79fd2889b4e2554717ac268f5ba419fb3f6ceb4fb8b7192907939ee26f49fb2721032923d89844d4e91756ece7bd52adcf01a93476c6b97496f222df75c29e4af569b4c9072bc9c57a0ac52f80b57a38af3aaa85cd559)
(pk 9 26 0x5b99c998dc36932583dfd1ca388e723374df3ca3a780d992a16912593d5e499e42edf472b3ee6f8cd758f0d9c8a90da425a37b93c4e372bcea72b4d1e07cb4bc337925aa98e25892bafdb2bbbaeab56fbfdf26cfd76cb17cafa4d2c4fba57069ef07991575cba8e1d60a19bdab2e93cce0f7bffa2ee8ccb3219332ac4137d8f673a7f65b9beea23f723f9324a4470a32f73bf2d0b8361f6f92cd9baf30a999c57efe2ee5aa3c2bb1ff635d0a82a8216cf885bba10b89cbc16ef84f75ef14d536846b464335606bdeab388ccb85a672f19dfc428e6e2397e9e20e1b936732fc88e67432e91c5c175feda1493795f93829151df74bb96fd8a2bd5b377282f22a75145fb06a15b2241de23670053f892176d89cc8ab3226f9198199def0509dee81466073e279d49a6d13c5f25e59173c4c0a3be0f428da11e8a586d30bc8bebb3926fef898340df13472c4c7780fbbd5b259623f843deb2e93c93ad36b3f17dbe4b2daac2e9f1028be06e5d2c7b3f0fd11e0fc9ae974cc334b364e11ae24b1ece541995422937081f4e6ad96377baed9f99cf7aeccc96df22232f0cc22777abebc5)))
(br 78
(pk 9 25 0xb2f4594e96de30b1a938ea79c2d1c47172102dad542705bac452886fc05a38d836b1fad5f155d4c21d05ca9ac444313ba84f5ccae61dc366b1a834c7d38eb7e8e27a1178af7bb936528d55669dd49b9df8bb77bd273dd094d952267bd7c37c62513ab86d474d13e8e6b252118ba5be5717baea8f97444ae6e9c963caa27df2b935a70db2d482706fb81216ad9765c5b727ef442d932775889953dc6f8c0f154a11fdebe0fa6822e45c476b3dea9c6aff083b9bfabe172bf1aa844dd961b3213b245494a4d61daadf799d77717a9fb2cae350603a86fb9b5b18fa3a615940c62377498e573df8d96a7e2f5dca6d220fd61b2ac30a19d7f4910d630b90ba475f132241edcd779c4f0140df5bb9feeee35037c4c44d61843cebf842a4233692909c5f64eeb0ee6b839095e22b5d252b9d75f3ac6cbb950aa906c3e08f112141caf1d75f98513e308abfee7594d573c2e95aa2f8890143252bf63cda177be0ecb107759e2b585a76498e3d4ee6bfbb8fbe157d525ac89c5713928558377ae7ddc898415495732dde7951b48827b6f597cb73b4aaafff6f785)
(br 186
(pk 7 25 0x40ab1356aebde350fccc14722dcd8d219bf259c2370bbcc20b361de06cb111ae638cd6e632a7e35467089234bccaf1842b29385313df015b185b83fdd1d6920a42b1482e6c742d18663155899055790bfb4f91c5ec050b9feeeeb)
(br 18
(br 206
(pk 8 25 0xd76735359b4e7afb252957c6919d5707bbabef749886d657c969449cb8d2ee6156d7484765221ccb88b73909774a5baacaf79fe48c646432bc6bdce9f56892349a835c98773b3ab93e2e07907bd3a51ab4cfd2977724e07abe11d1fe4c78c414d6a843213491888d933f1ddc4b06ab471e62181de784f491737326feaf42ead67035555b63104463c98a3869e796414e44e63ba4be0631a3e527ef5f8dc7965a35db908ba55f211a92a144951e31cfc73c3fe7044978c252e35032169c554926f26d5fab42ef38ddad5624d9ea99)
(pk 8 30 0x147b164c1a4b0904014e17f47b9139eb09e7972b5fc657e71199b7a436a398446ae1b39f263f7fd5bb391c25add08862a221b21bd1e5635785ca3de4375679e5d1d4e94622da4315e87f6ab03294d89839b490d30a7d5aaf29648249c14493842e34835d6326acb1896266d1b4af670baa95c9ad994a61658a231a7e019094f913dd0fef8cc72b86ca54fc51659cac6ab0bbacac8d4d719c2edf112b9cf6b2b7375b66a3d77237ec8430ac4f631ee57ac4dacb36d3bc3e98e35d6523b149584aebedd6d9aee4756420861062bc663b985abba78d1df433a6e95c1067c10575c85c5110dfc4ba956f58308e5183c8e67c638cc5d673d769596565b18d49c566145f))
(br 72
(pk 5 10 0x1ea369511688321ab7245fda7367bab27b97302e65)
(br 100
(pk 8 24 0x3a648d9ac85e74f8dd8a4fa7b01477b3f19c9ac4c1d1a64c4106a6513c92bbd77049a7b7caed99c9880b313aaf4a4e7cc6ab18422fe5de673d259fbcebd532af59b068d2a3dfd1047f1719d6265223c91b08bc9b898c6135e3658005c91de49b90db2666348dd3ec90532aee49deac4c4951efeaac20c149f13c6200a3aad2d2156c2afe4fd04185c9b46706189c8b9a6e67f67ed9415f4919f36c05972af2ccb0d8b8dcd98ce19e30bde4a6d2d32cdd569f0b9266772226721f7f51e4563)
(pk 9 33 0x13184e15f244c2529e1e6273cc998f8c2398fb97474ccbbec9c211cc42e1a131dd06f1e6c4bef90c9e44c6bb2466177967ea3c459b06f5aacc059326816471b2eec664a9fba547a4cea573249c2e721b327ac6b9a825e4caa9f85a478c6e711ae28b667513947ec6173e172f2aa1a51cc9eb084293690d898a239ba145627b3bb84fa757dee29931b9c9c7c27248d4afc69946bb63c056704c2184d655770c49c274a42f3c61890b63759ac95e51d5618d5c93a9375902bfe167144ae35c672724c5cd983e83443eb35215dd592fd9d6131da74f91c6e73ce10ba5cae27e3649c835d682a0fa0f0b3c9aab6355adcd478820478ce273abcef25a5d7283e8546c66d14c209ec3e6eb068464d57fb04ba3ee87ebd44434ef822ea57db46daace288415595c1b2d0a1a9274fdeeaf9c81848e95a629f68a0a7889eba5a3579d56d97b8cf267f01955260a3fb94f8f767584cf2467648826c66b977569fce5b18d92625c3edaf7b1311fd9e5fb0d28f5de141d0d863e7243f3f9cb655653fc0542bf6107ac5dc4ead0c059758cea6d2b9c88a0b27c606eb28993968c0a2292f23bcaefa4b0156e726cb0a3c6b1308d9c413cd1c2e33a153f1ae0d7ed0b69))))))))))
(br 54
(br 224
(br 170
(pk 9 30 0x161a0aa9abf68541548228aef64133f13394c48c6b32ae2afb17ab755b48abc4c2c328e75c6919a1526fa99c6224b88a60cc611961b148ea41355f6c82298d26224d898e26478c6317517ab082cd61703092cd525f518c6372e489a1a46ae25d870c65c24df259d586c5332fcbc5244355f84a0a1f64a985b95bd11f9487326c2669b12e934ef7c27f17f29c55c75e14bab3339d6ee198626763d778ce4c7bc63c53f8a52f74c82c5bb8bd190e9323ad228a15ee10fd7a6da256531ad228a14ce59b848fbf091827accc40dd7828a6643266faa77ac568a0f119cf86b74616417d5acbf623acc0c51a6cce32315919cafb22a1456bab8af695df36059894622bec2ebf3aa986ae21a9514ca29de0d54cb3414445fd73aeae5ee410d6d2114a726316fabe72bf646ae22dd7c257cd7241add472c39b3c9a4e2777f3)
(br 250
(pk 9 28 0x16622a374a7d741ab5692dc64c95f93cb70bd858675118f8639b0d08a8d4577711d4904fe4122a30df841f9de713ae1167c75184340dcb034c44f86e6cfd914623d3dd11e16236708b3f7716103c932037dc48161f749d45687cb79851443222a42e7a2c63bc97b8d231118682ee7d89844ad78e0b338e786af5148e3164ba4cdfbac4d5e749ad3091c5e9f1889842eeb99c657745a2864e7a1114754757bea39e032bdf0bad6147c911606fb91b947cc91997af82339eafa7d167f0cd5ddc66c823149b0c43ee9a0bb86bc5ee3146345f1319a4c1e6a99035b4b3499c4985e28c0d314588ebf9b0851632f70fa4c63904221599067788a23f508b0deb7ec08bbbb957c55d6adcb499fdee9a197ec47ae2fc449e2a468b2b2fd9cf49bea31878506ccec9214e7da445915185132f108c666142ba4e23eae75c061b63c451cbb0edf4999c667ec7a5fe585dc7c5418dcf1981893de39e8a641973dee09bbc0c5e16210f81e4107cac988a2c32bb969b04d469f35ab42e06b495d0fe26d3aba57d9c55f53)
(br 234
(br 172
(pk 7 20 0x6d7133bc9acea433445cda22e7aef7881902818f2bbc1631aea9055f66d189e4369292fb2889346c701a292f227e2e6d5f75e1416efae8c9aa6b0d87c840ca452507792a6478e62bede61f5dd7e52e260ef6975dfb45)
(br 60
(pk 8 23 0xac954565c57a54aa5e036d0bfc4aaaf389d7dd629225df24b93d6665a3853a99615358bc450afc524d796f9fdd63e6d0ba7c42870dbc93e45d79b07d19d77981aac889490ccec59773c57feee969c80ed3967f49f87a23cf8cbcc45d60cab21ea7d5640bd7829c4dfbbece27e518c22061737bfdd61b235693c8e9f3fcc65f8363abfbac9f9b79439b48c8e1a1cf328c6f34291d0e46b304b3a2915e486c79fc5eafbac45e204d1588a650eafe5a612b30ae93a91cce34bcd7d94473c47d220e8c4418d49c4c2c46f2226775d1473db473ebe5d00f4515be8e01f8f318161f30faafe298bb9cafc93ae031793c44becb3325b9d4af08fec2e42d51ba1c5ba1316bf9664b38d2c7)
(br 188
(pk 7 26 0x79b2bdfb74a5c2e5b90c7f994399e4b0c243979fd7bdfc3456485e395ec829f2290c2e1270a788b151f43bdb1836c6331363cb43b1462b38531da44911826d539e46640ce9200a52f71793cda1ab7347d0c90e6312ccd93c34338a22f20832e0d8f4038c6636943c14790d31d31f590536acc33d7)
(pk 9 24 0x336e493c66ee918dace4727b2fdc06c70a990b9d227c14d4290645ad01f91145131dfbeb0650e73dd6f22faa3a9493c49341fad65deae9cbac5e524d5fab58a197538b3654bec645cda36914f77175bc86c0ca332bcea0c525d0629369172576ab0d9577c06511145caf1499471547c8466eb339d58e01952939e5d858bde4ea6b4d89aadad1996ef11ab2dbe0c22cfb69fc2eb480d5e1141ab5fb11462869846aea4fde96922f490ee78ea73cbd0bd542569b42e01e49e64b278cd151c6a3d06ce166f148721fc890840d87d3f91c3e104516490c30a6518aa48cc720db368a6d038280ed21ae6a64183eb7cc8688efd948adfdb9e798c8c82660a1935c90938475e4819473d48b9d7a351c2828361cc71cf1931ff74d9c498c0d9b3f86dd2b4992e7a301aeb3393fdcc41b66566c33abee511189b38467165c870e79943d3675e5df0ad27ba312c334db7f245940e9bab08e319c4d3e67c88d9b78bcc3d1939e31452ad8a6b236fa391))))
(pk 9 27 0x8718e83915dabe2f330cfc9b18cd0cf30e1931c265c53f320b8acda30c59d7e59486cd92e5f74758c49f4568e39e914c2f290cc8a82985e30ad111e999be928af240dbf0634566766fe101a399b034cfdcc738da45159457690718c062e0b88ebf2dcea0e9b1d24b9615d06a929decb0d5361761be1c827101accc729df64985646a69498194661ae496f4dbcdd67bcef7c28529845e4c98e1781df5a4b22eb790c65d18daad57d8612326b25ea9d4061ad696e459b3c8898be10a4d69b7586b3bcf75f84b8446f74319051b4da2ba434b8db30a9b531e5186deeeb0a49121a1e14eb170d1f34c966f1bbfc8ebd55cb4c2659a6450dd28534d6629c7a5d1a779fd9b265ba349bece0b47cb333b2d0e5eebbb8d378ba4bbe51853f19deeb3881bf0b3685536ae658120d59b36674995dee5346a6c23a9b31322ce1ce26e101a9333f13bf3dc7ce22cc5d6945))))
(br 178
(pk 8 18 0xfda2b243e578e7b3869995f5193619d873d2998a4e7916fd938cfd605a82150622eb22bcc15fdb9e4ec9c077b9e8ac95853b671c99d5e3d5a4504555aafa517a61699b47f228c6b3fbdefe83cc9430bab5be28a765584e44ce7b4d6564a6536897f55d85e0e44852cd144bf2642fc9b9496447f6ca306d5eaf90e0c032b7422ab6ca4fc8fe2e2706143819a4224675219ac2296ba06034b3b0441b262722bcf037bc3f07bfa6608a2634aed746218a294152507ead957de4c8962d792f9f19c5a215c991b85f9d80d2bc80cbc0f8723bf)
(br 170
(br 182
(pk 6 16 0x1326628d8ec33b48670ab31674dbdc0de2eb9d42dfae476bec160f7894bc719cc466bd7113c4299a3b536f70795f6c8299)
(pk 9 27 0x5f0e494cd9fbde4b33bdd0504b4f72cfc9a46ff9f1b911e5abf2edbc2e072687097c9ace2fe8965e1f8614390fef2c6cfcafbcbde673499fa7dd3dd0adb233858f7d51f5fd4388bcc3c5dae9507bc992f50889cde97525ff97f4f2679e3aea19b6f7348690f07a5fbe13fae67339d69b688a9cac2414beff4389c6627cffb8e2bf2f27c88eabff217fcc8ec185195f6886ba917acc5a566eb993f61f23570197a3ee523059d4367f2cae1504aedf01c1d5f138f3d133438c8d647e4d1348d1f7184d47239eb8497a5af3ca5bebb9adfe4a333891d91966416a48cfe0a628719850d219ba0c220b24179aec1eafa055de8fa335a45cc231a50707de385cc4ae9eba112b8de242ebf5df206bbe4d77dbe260cd3c93b280727057f49f2f37e1c34dd5dc93f306644bdba0ceed775ded95d4f2fd3e5e7089c1fbecbe13d7d89c662e63486179bdedf93af893bb2ff7c4f19cc6466f2ef644b742e61852c15f90610d28289e5f43fbaee57799ee34aeef3235876c6a79b84df5d076bf07d5cf72df1d8d467e6c4c2716feee57991f4be4ba3c913c935d27fbabe7179f5cf5))
(br 70
(pk 8 20 0x5f9046af241764898485220a58894d9a420a8c2ed1748d4ff904cb1e17d3c33190744c7ba350f464c9bbbad8f6fc7d0f713e4179e57d36751ac988fcce2596ebacbef7c440caee90bfee292f2193cdde26afe496657ad210fee49a35f95c64f7dd289cf1cf18f65358e78aa509f444bd21397c2e7ee172e831cf5e9b40de795ff713c8b7c5e1953c4c2e6ba573104aedef2795c07e6baad75a31f09385d2e068295c8e65c91046a19f990da82722f95e0a7107806da1f2bcae70b1edf3894fc216df9bf0eeb21db2ff39259bc878291bc90e125713c992666b485f416ef130e374d1ebcca8a8b)
(br 234
(br 120
(pk 7 18 0x2331db9d4dac235d7d830250fdcae3cf2b9ca87c941bc80dc4c7dedd32c1edf2692b9e7f7f6150da78d4f71cc14ad433af8f3f8493c6a7122827f70a6cb7c3bba4945ec79b4f2c79efab13c3c2fdfe267bbf85fba3d4ba622335061579718e0828a4142ff72291831e441569b58f31c5e46ae7f25e6318fe6352895a064a1b79359b5d74fa4ccbdf3f8d1450f32cbe6f9891)
(br 112
(pk 6 20 0x1ebfe7218e95bc455a4bdfe5aef1f42fa79fc641708be9637c14ae641ab46a3c453c706a3d9f8cc8657b2c3d0d117ae31)
(br 100
(pk 8 27 0x11938c41be565035f6578f242fbc839ce2544c4a2e6cdd8477cf23d3de3641c0287f9693189e4dd3f053c87221c17c86c0f2cf7ef9b52665ff83ccc5272df0ba822e69f1b91319d7c279940825ba650bafb749d4af2b89db6358290523c92886975dbe1f7f1dcee97abca587d76ab10dfdf78e47e3999452e92293356ae8185d5f0de580283d2609ecaf2333497461007928513a95041e1bdf1ef2afe3bcfd8225242191f2713af9fcea59a35f665ed9be2e6fab8bee0b76a480141bdf258015cbfc2e0ddd45)
(pk 9 27 0x98ec211446dcd9f8cd8f7f9ea0cd7a88a31e250c66bd502f904915fe5bde0f17841605ab2afcd9fa797c2d7f19f87ca40deef24f7bc7a92c82bc81a2bf6146522f963f2cbf7423be22dde0d02fe5e49d732ff6f848de65a4340c0dc93a4be232f0bcb47ecb4fe9f259348de644713125a72fca2809d14be3fcb88a32bc9feb93ef8adbffb33f19e1740b97050460a65d851be15366385ccb272dd7d9cf3c8695f25d20df5c5eb4e411185b0511a289d62b1155ebedf0acc3ca78be3bd0ca2c65bbc5b7651733a8613f85d30ba42fa28121663b6cb73a86179e2e67f748bcf1d141bae79abd7dcc7773e10be32d4a6179e3557cfe7991a0b648fbee37b64fef75d0b7f47f2f14ab956076a92b48b57ebbe5aea155f7ba2b7c09cbe7a8bdc4d0a221040caa92b495def05324351944b4afb115cf31c3bce268c39e8f259044e2fa3ed1e228068aad4bdd11310c45f13f5f9bcfe4b568187a0f33f0909fbb6fb6c8b241689e6f74345041bf078610a83d7ef20c187f71f4f7aea0a510c68f5de0d9304edb2b8c269))))
(pk 9 33 0x6415fbcac271504ea4329db3f6ae35c6206638d42ff2c7910733230550531aca067d4c574c8bc8693db75cfad1e19af8bf0aeb082f74bf95953087d18c5b8331de1f5ee3cda41af85ee5115b97d632ca20ca65a181f22d30350486f0fa1ebdc0ca2ef6985b7320a6b9fbb15827e0dcb3d482988cb7bb8466be587cc7c23128c989de8ed652e70447d477a78e1cb42a779fc8ec6b524faf59d60cb497863318a7dcb4c14be147a3b5857ebb8ca0bfb184e7a31197708fc2323d8e971c23e32235768ba720abe713e13502bf75f634cca050fae5fe3707abe73f898d49ebf0f4c75072d47bea7d4c5d7b6f7578d3a09b4940caeba56ba194525e382c7587e825b8c83b5d432a91a49738a6142ffba0aa6f24c8217c1f83bf7f54c6af9eff22938e5a9b00e31fb820df6c987062d64514c6f1cbec45beff7932fdaee5f673c3ec9054131d052c637199cac56d8ce12187a3396ebdb022852b9cf75ddc646233db022122ba3bb8ced9bf5938ae9b4861a2bce26e37e2e717dd743a29b62cc691b1c9eac82f8592eb8cbad47bdc6a2e0b70ef208c4209594c6854637b8d72bdb9c8ec695f6a6d5f7c24527))))))
(pk 0 0 0x0))))))))))
(br 170
(br 102
(br 113
(br 106
(br 174
(pk 8 28 0x4b84dd83d556af3bde499cc5dfff7c2afe2cd6c0d7feeea2338a93f0add12e3d090b14a135ede2ebdd416747037b3e8b7f249ffd02c5b524311e2908dd2cfa239c24d6db4fa88f18f9854dbc979909ad5514429315059bd8f0a96d2ebb8de26edfd5aae89f8b7e70de24733d81a5c4f13fff7f46abae9df3b44fd2c15099341d5575e6f78f7c9fe971a3bf77268d45555765e1e6dfef37cde798907ff8a935e70add9d4f6720c6ec94ff5d37ea9d59e4c477f2ed6c5f862dcf853070bf7c3145499be93f22a72644ba59beb679b921eb)
(br 184
(br 196
(pk 6 21 0x735e918639b0e774de31584138532aae4923c9af3de2a6ce15055158407d5fd89f825ac93c322886f48d9c975dc5324922987a07)
(br 54
(pk 8 34 0xe4e66f2add3fabe724349ba497bb4f92eb623c311a7944c9f135eb711d492f55307a0c84bd534ab2b2f52dde8b72a5ebe48e4517daa7f2c2b6d60584518f88d6168b20807586a491cc83544f117dec787c9607e43fbfd9cc807195d9527c88aeee92552a2991de891076cc9a5d68ebc975ba33cb791406843e471fdacf32621bd1ce28acef2c235b4c29647af4b723549aaaf94dfb674ef0c87abb279087cbd28bb8588ede39ab9a561f02ff642f1247ac253a6c4fdb)
(pk 9 24 0x5df7ae8c8e7ef629be0779c44cf0b3f6774a7c49d56be23c96bb2a9c98f934f3f63fc23d49c24d111cc969f035d878b7b66be5c4b21393c64c64b6bb7a3cee9fcde3fb140e2e64b7bc317f9beec8a279fd758a6f91325457496bb3380e27c9f9177cc095ea6b556793d8c25aecfe58dbecee1104c56faeaecf7ec64b173428a914de154270ff4aadf00e20979e488f52338820f5e8e7fac593c12b29c82e4c72b0a33cb79fc1cea6a81e8591aec9ecfd869f210f896aeff2f034a6cc4badf98c57a5d89e22f2e53e5b16d0f19c620867bcb0d3ebb391ce06fea59e45bf3ba00e3c2ce85447bfa06de1e1d8c120f4f9bce64b978a9e6c54b9ac39ee8e6af9bf5454aa4653fd2ed169a7c5e5b37818aaabb9974958bb61c92c54853ef4feb149e20e49c21cc2ab6ba72642cd1828e996eb2dea061ce16426f79154ac23fb3147cd7b59c20249)))
(br 14
(pk 7 22 0x24dbe4f3792ce9270a23c23765d92de737aea992ffd1ff165d2486bdf2f1ed77d65d62d1c0114e5d8a2f62dd6b32ec2515bc4ff9d586fea5d54021f2dc0c54d7dd395aaec37ddc9926e114ab92fc8378dfe6bd24ad5fdc55d9635d7bc960b4b9fc8a53039da226281c5bdf16d1424fff27f978f7bdbf87f0149a799)
(pk 9 32 0xb7d237951ce2f0397793fc98bb1aec39ffc9616fe6426b17dd7b816455f13aa896fe8d269f397490d860a4044e4b912ed547af1ef976cc0c974d61ba487e22a390acb9fe4435aa7f7511a29af1730c27f6cc63ee117ba117602de115b12c7c313cfca7c4845fe8e25ae96d54fed7da09ef789cb378e8914448dbe5de187cf7bf89ec34d3dede235b23845ac966b2378fbcc55ef3f83c4a7fb43d39831a9245384ea6b5d37aeef3216285713c6aa47db3c8a4538b6701979fcf3971091088bca42c95fedb62149e463bc4592d9d490254bfa0f64a7d14d19fd2e039c2c34faa90b17dcbbc6941239c7158d7247acaf121bcc9a2a752daece447acbb2584b179fdb68c47bf2e69e3c7311f98a866a832e64caa8e64a4cf14bf2152aaca2f0dcee926df68b1ebac52b26f809d4548eb62db582223d786e6bd58683845c934977f0f8a81d87c5f546da99a6ae22c32ddee94728e0aadb59be7f1216154b96d0bd8d35d55932d9272ec57f437d4dd62b80ddaeaa97514e9228c2995d1a53151cf75d7f1194c0e3def62915ed41d8a647b23ecba1bd))))
(br 112
(pk 6 23 0xb1f7de87c89d5679289de22afe9be96b2866ef92cb703550f13b4567a303eac4b8f5dc73956640798ac715e576726f)
(br 155
(pk 7 25 0x3faaab124c9a6764b5e4f544f7e291a10d46a83d58c625d27ffe33bdeaba6df01726679564b2f7d48d22639a773d93c67b7c5e65ef1ce2ad15d59ee333af497761356326a922aaaf780ee3799389a5513f153b9aff788c489ffcb1224988b5fa603824fd4989d543c3f7fda7762f03ef60e6d9fac93fd265b9143b44932a69d9e83af56cc5f7)
(br 101
(pk 5 13 0x234391ada4eec841662ff93fef1ce03bc93f56bab1)
(br 141
(pk 9 29 0x2775596d5109f81c12092a9591a06349d78cf0afbcf4979e67b5e537969d611cc6bd485aca2f1b75654d78302cd49dd63139576780d1bfe7515625fc0b24d091ab6094a76b7cc47f03883a137c86c48d49d504ff4c3cc833af250780ef7aa9fd8f22bc8add011faf6d9296223e3d265445b9d5417beca70965d79af61accbe966db52d9930ac5af0b7e84b8f88f3c719e3249ceef7b7fc9e438fb68f07366c79487db60b619d4c441c9c95269591a25c30cd058f03c3d7bca6ebdc47f23a9897327d5950738ed9a82db61c290702d2b1586cfd6791db65e2ca8e5405a54245aa1d4c94c864b21ab3cf6dff8c5995e52b33ad885a89e6576489d26f3ca77b9c7f2153238e8e544c5aca8f00f8ad380f7ea9956cf31eb3def4eec52fb8d2aa3b16570794de24ac85e6472bb4d4b386d99c2cb70efeee34a13bc9f92562aac626fedb846738e34e6726c733205a9c5462537b9731e4c4fd4b24d8d544970e25bc122392995de45036bd0e1071799498ab788f8f3daef22a1ea8c58a78919f)
(br 111
(br 161
(pk 5 15 0x5d9ef05d45b64b8a2731abb9303d6705bde2f6df8934db14f268c4aa664cf4cbcc96df)
(br 95
(pk 6 18 0x94fd74832994eb3c69d44a6852c6c3325e9339238a8ce420f3f48f544ef32aad98a86df)
(br 160
(pk 6 21 0x5539a775d994632acef0c9ae216726957c53e85eb664f95584de35e61bd8a4f46ac45e5378aef6cdb37bcecf1bfdc096f6f93963)
(br 58
(pk 6 21 0x5546bf64c731893d6227a28a8920ea615d99d4bbd33388d588c5e2ab5d97926db6becf19c4d464e13a4c8a86644d49adbdef7)
(pk 9 25 0x11bdf070183139926fd122a84314d34e7713f2a2090493f90e6f37bcc47eb1b2649950792d4787ea77167ebc949c9a38fb6a3c9b35f2664553311eab37ffade9312357f4b1b6ca759efaa77079da635fa39cc6ceea3d3d1abeafe83dbc8d564b6f8f403c4b7dd9e49e37e35ef3926aac54968627b8d1bd7639db6188925aac5492f366e295112c99264edb1cc9a5320f67864c41deacf3be55a31cb16ed8a6758bc44fcc894cf69a0e4d6f91aede672e959e2a5521d7e32cca085bdfb279cebc73ba4c5956d96378aadd43f4c9fc550727ad8734ee46df259278d5d8276d47862db6289f4052b22b91fb86f12693eadacf29994686439ebd679e92753f8cf0db32de8391cee4f798a87a788ae2aecb64b55979262a33baedbcf2bb27c1de24ee3986bb1ed383d18ecf61aec6f7e8739af6f4a37ad88c653493f71278a34c6515619c873892dcfa551c70b3a92bfa47b62775dbdf5ed3d99b61921123d0cfccc99fa27dd89eb78a078cbfa452787a5b430c8c5da04997f76c12b60c98a312bf58a58de7ef24c552c1e13f5548ab3c6a85db63454ce3792cc4b1aede25f9b)))))
(pk 9 37 0x9f559fc94f39629e1e83cfe4ad99340f27e0941d1b84edcdebc59f8d0cf7ea5151cf543c3a63876c099dcc8ff9f907398e9049967588794c7ea77d9967a68253ba9c1286619356c96de30ec6f46fc503c0fc55e87a9ddbe4b27b361c0925a59f19cb17e83de670a1c3d63c9df14964a44149dafd58d579b66f288f67ede27e725b6d965bd0f6e823627e90cb14abd6d93c1e9dc19724b54fe2aebeeb1e4b1c82d6de6f633f29231ce4d4f9907b0c3d2d9fd8f25ddf26093933f6f2d9269abbd3bb1e9e962e131e3d0edc6c99bd8f4ee49e2b3bfa4f2584f939f3101c14b789f8c467b349622b3c5459d45b34eebb264f33dd84eed994ca75e85cdfa6437bf57793c447a37b7d9d3ec78a77083c7bba4b1cddc980e4e0955472ac67ed3f58af32592ac42703fbcab2f)))))))
(br 121
(br 155
(br 104
(br 96
(pk 7 27 0xc40b3a2cffe196eedcfd79dc65d994750b09fea5ddf2fcaa7794df12544241d102dd24ba4afe68f98a779c9ebb68f93fc8b39a6ff2eeebe2b2cd6cd15dbea2257094fa44de75def32e9d0f462e11759ce17b8899e7fb6f071ef75ca33c94450ef2e4e535f74450723eff89b0939c53fc75347981764baf71d24ebce10fa9e202c1cf14d6c848895db62779b1)
(br 174
(pk 6 16 0x2add0ee33d8f05975fefceb8e80576975c8e613d44eb5fae80d190907b1394630eccace27aefca1cdfdb)
(pk 9 30 0x2f394dbac453f2ebbf58b3bcc014295acc5bfed0a5a5c703bd8bcd8a5e98c1cbd127f574bec24f4a7be29cca214d6c86203abee3fbfdbed97ba52ebdcbef942cf7189595f53bd0a575949ad97f4bf7ec2c845bb8eaaea13eacde613614cad37bb7cea4d2c2a6445b89f74cc4b097fee07d44a0dea567bdd9614af7d4c1458b2526b47dd5916262444dfd803cf43b465f96216466a107f74645b7df501de61d12874e13926abe07835f51963ac907d91c3d653a6542bcf75fdd512fef447ca3dbfcc7dfaef7d5d7f120e70913c82c5ed9f3531c26a4f5d771d6303c0736f513f403892c4959fa0e72124d7bbc49eff6dcbbb203e288c2ce1f147388d4d55e7797b9d0bbb239c456662cf4bbd4f7c83b1577977eff59b2544070b08adc4ca51467d563bb00d8bc523352ec840b038ff83ac5b29e8e7c571f6c5db3b8db2f396ed37b85367df2efcb4e1ced14ac0da76994fe623c650b1b867d12f9e4c25371934ae5387778bcf69d663aed737f941ce8db75941df96fc17a30301c3bafea8d7a3699d5e24d689a8b70595c53f1db045d05d4bfaae38e1bd27)))
(br 203
(br 119
(pk 8 20 0x18a4cb3f795d0158f748e3f898fc6858fdcaeb0f94ca31fee572394eaf82c21ba0b40509689e6651ddb14c164a4e0168d62bc6a2676f9b7f712938a6e12f4d6fa5f4161daeb5e44fde57d4c189fb82cf7aa978ce5d2f2787aacdb5ddf6c8b76d94de79c74718a79e635140537c9c5df158d6f87657387a4227729183bf3925d2af1555af67ef2179d6cba447926def89c53c9bb4c8841d9fa0169ca76bc4a164d7929acf0c4cb18f6c5928fd5988ecf26b5f2659edbc78bd4214f6d2b5e3a234d1a8942c80a5df67876aa34d79ec9c029fed91d559be64274feb)
(pk 8 28 0xaad9392567e225d0386be4c64ea03b95f8456c736dc16f732517908a295ee675551ccfd38e0ec71f1d8eb444fbf02cf08b7355f7368ca71d088cbeef908cbc7319ef7878752df9bb36e1d357de751d4f21231ceca17afc474c6c97bdf7cd9bd095027eacaf15ff9b3f395d9e64d8a78e3a9e7b9a16f96d7afa877e509e07216dc4dcf1aa3d511ce70aef74f37632ebb141edf438e9fbfd13d5cc7843b83daf17aecdfbf6dc16425f89ea37f77c8e0b66d6c81c579eb1ca0b01da7d623ddabef7d58299453d29cd90ec4ec969a31eeebb676d9e1b29a9e24fe84fb989ebb2df29b7fa89e1eab2bf54af91a235d47737d9b0b1355f2ea31493c238e6dd7ceb32f316e249a752b94ebe91a13167bd9e66fac1ef95d9344e07dd1341285fa62dee4d469e432fd13a9a5ff))
(br 176
(pk 8 23 0x126a0b4ca0bc5d4933579e6bfc9ef5f3af94badfa9239cafb8ec49a554a6bd55e775f980f558cf895daf268d495fd2f0165e7557f6c29e4c2fe52278de874d1a925d97d1477e820385e732a4a824a5b8e6d7d9e2539d260a61e7f178d5634080e248e6d176fb82f83b5e394bd5f25df79c1ef96e28bddfe851aaa934eaf7bce39bcf1dccea4c88baf6931ecc80e39c739f5b65045f7a13601c1ef78e9e41b64515ebcece69e7d3c924b76995ae33ffbafcc29839c5159f413ac1d636d84af78d19411d27b3f1cdaf5d283e4e5f79417fbf)
(br 95
(br 230
(pk 7 25 0xba8afca8962f7e3a9de7252f57eac7dc2e67bc912809e5c88f8cdbffacf675dc994c545c2f79f4b19e8fd5474c9eaa3b6545b6642ad44f73f7df62e33d8ca7af36ca1f1462e49b762ed979516d81c2f119d7c8425fb60e7e4859b0777e797bd9e3cf194908d512fd310a38c929fdda6c52568d581)
(pk 9 28 0x3c9ee7540b469b3b63176fc67f40954e73cc39b6ea063cc2e8279dc6d7df8429416af88ac6a21b3cead3a82038ea42b3efc93c513e07dc876df4cb1bd2c4e99246967e99790e5464db62a2fe03978176169caa03ef9e6fc17a38114e46db71b4e17a9d89d259fb68400a79bf02fde9f554aa9ee99a7466ca12b9ffc70c097f3bd7d01c70bf7dcd3006ae283149d89fa7b4cad93fc859caef3439517f191ef42d318919eff84e58f439b7b38a2b90c0885d2d15848ca61621bf19c3d79c1d8cf6c89f024f4e73f477ce4df67b99c7f253877a8f238d4b3c6b26db4fa5dcf50e38ffe218162fb9e5d24725c957c1d80591bfa1d8aff4094feeb3ca27bbcbf43b7cfbb64f2e13ca3a1cae32c56da0419b7bd15f01e504ffdc9e49edcc5e2afd5f5dd043f82d3efbe9847b6f70c6c2813b43cafd58f746de9e60736714bc0f5fbfa039d3e4bfd7af47857677c7))
(pk 9 23 0x1be3f4b73eb59e7b394391a3990ef33d7fedac47e992cf7691ad8d9da709bc915f538e3a1269d47519d6f679efa74295db69f4fd9309bfef7b6f8a1676110b8e53b6c425e78d9e796dac25ce7514e1d81eae19d081ca623445c884fefff58e4fef7dfd440fe476d633dd9c6458ec5626d38e69f4671457dc9ad2748f762437a544bc7fc91c87607693c52a3d68c539772c639af4514601dfcbbc511efacf16d087324f442449f7004c9c77e3df59fd2f81005fed95050eeb83cf62f1d5587317873f2179d75d0ec68fdab0785e077f1b65fa6c53cec5eb3acc423026993471ffbab94447e8c8e684e503ff8a2145fce3c68ae027be89e43b15e7a01cc8e68c1e2340723bc83bbde4e82097f4fd216dbcd417183c0743b6fb268f9c7281de65e6dce3b4465ef74bce039fa7beb3b4428d79a1c9a0f40a83b45d6d9bd1928d1d7dca0c98bc1d80ef31175ad81ebd79aec8e7b1fd1a03bace82cd183bff210ee5b7f4643a1e03a04e5f38e61c5e49ec9037b8a127ee9e848d4654178abed334fa5fde75d8fe76fd3fc7)))))
(br 139
(br 152
(pk 7 21 0xff27beec9698bc3ba311a9c0c6a7e91dfde3ae9b642f3c0b6b01a6ba88e4767976aad40661926649366db7c688464ce6ddee996f527dd7f749b7b568aec935daebdc4968c3aab16f4f239bcebb0793577b6ec368b4c96c795496850ec55e89e24c41262a1df)
(br 153
(pk 8 26 0x8a672ca4a33db3267e80eab72b1af79e6db9145e039654afe19f8f238caec8166daa0e5eafe48fba4adbaab94b369b4402d3ad4dbf371949a233a2ad556e526e6b64ae83a11860601ed5a74669d0aa875ecbbdb9fac6e292b195d8ff0ecd1d9f0c91facc36981b8c74c345279a6847f461252aa2784a5897ca41f449f41dc429ef38cf0f4757619c07d79c8c9eaa3a45f729dd41dca7bdae688e43d64acc89e45215abae06fcbb2398a427b8131f0e21ab2263a23f59a745640aaff4c7a0f9a01fde79bf9ef5b91)
(br 161
(pk 8 21 0x12b5225feaf56f8ea070ee692b3ae3c8a3fbde4b67ebd47576c7b7ffc45ab1ab4c1ddf7bc89d519bfe29754f37c814f255582fbb6fffbac4f03807f32ba79d4e1f5e71d553d82c3fe4ff34e4f4b4994cf6df55e357a827fa653255587a6fffbf8d3959d494bbffc7895bcd9416c322657f79b6b8ac7b00b7ca72b551fd7b555f6521df4c79532b8f8530ecfd94453f35f48ec4b7fab23d8ee19520fdf7da46507d2671a56fd9d4a2326cf144f4f7fcfe8ee07793ed20e735b9fe7f99c9f8c53b8f559fcff628cf63c3ddf2579cd2ec81039a79a79f9b546252134914d95be12bd43ed101cfeb7c243ec76937f1aaac539a25c793fc7)
(br 160
(pk 7 18 0x6f8328724d24071aac2096b5541c453271cfe0b095c56df428384375456839fc1bcaeffcb70e3a1e52ad8f5da058d1cdd7eeea9f79aca12794ac420d3ea481aaf795796fc127f359753c13655aaabdeff227b64d)
(pk 9 22 0x84a557daff515887f64b13e7de39ee21409fc0fb614a157ecf14f29134399a4f299313445427e9aca5ca066495f930eec2ef7d1b45e3a7c34d3c0efe06c3396fca47c4354937ba05b6df12c3c07bfa11e6f76fbfff4a4f761b7d2bb519c856a79fbdd6df4ca8c039183c03da94833ce6aa8a5ca44def7207eedb253e85eedbcac66a1df43913c78b2efaede56a0843d6adf2379d116bef5bbf9c92ca556fc49918be56cd75b6eebb658afeb7cf30f1929555dff8a50d7fb4a4b2f48532bcdb3b6cc5d933623c6de6ffa505d35407a9365865795bf6b3ce9aae11d20f9342039fcaa72fedfaf53a665672cf29b846797f77ee597de7f94b455cb18777baca84eafe9a4ac25194bc3859cc8f68a7d5c56fdb0db6aabd5be428c2f05bde5b91a4e1d6a03e4d51595765287232ca7f2f5a8f84b79ec35505bfd9c5e44cfd19ccf7bdfd2f5f31c79e8963e55b56cf903d866b33b255453e7bdcc5ef8cf26294217f5e06ea5)))))
(br 123
(pk 9 35 0x16f1c472722b342512edef88b3eb3c4e4fcc20f9ce6fe3c3fa3584b74991ab3c73a7d3d0e699d114180fcaec07d3d309bd0fbe12e989e3fb20b1492dd489018fd71a5236e85942d2991e06cfd864f95853811ee1cd16ca04cfe4fd12fff5e02d9a3dcea954e3d94ab2bf2fe94c96573f45297440ef8c46b70d48c19ef18a06cf191e95b8c8fcf017e6fc23f3e75ea4994a7ebeeb7c7eed8dedfc78def7bf9efa666f59e5d7caf1039ddff4fbc5b6d36fa348a1fe917e1ee01bf07e5a6eb4a2546acf2dd563579e3a52aa3fa3a610fb948a9f0fe8e9e87755a8d367e69cfa1586e9aa4c3e7b6496c7b8cbbd16bc949844975660953032fdbaab23258341c93c50ce0d489ebf66aadb2bb62b44a7c4f362da8597df55a2521206d95dae8c5d28d2fc0cebaef4f2bd6bc7f4a9a594947319c0e05a578d37f14ffcd2add57a3342ed48980385e9895ca3ec79ca9e003e9e3dca0b79f353e4f5dd027f499be83bd89fef1cc6403939a6e5134eb7c83a5bdfe666b7d9c4f0b1f98ca4f97c813e7fe66c26d9c3ee57fb5969cf63da657fe2e35191)
(br 119
(br 105
(pk 8 21 0x12b5a99fecbcee96d98d52f3d8f1bce63b42c7a2ddfa33489094f28ed0b6b08c53b6253c45a264f2912e941cd6708249c95a2926738247c6cbf5028e73592e68fdba22b53194856f7f889afdf540583dcdbf56a46d924c4ae91c3ef383031313888d41f33da9649817da5d6b2687c4e4779edb24f95071102fce7f07c19b71889de7aef4b3f64f465779c74b55138966ac60f681f473a054b31bb75d79d9bfd)
(br 161
(pk 5 14 0x10713b7c9f94c87af78eb157a07c2d6af7d52396642cd09)
(br 100
(pk 8 24 0x39caa3a0b428d9d5f8ac6791b66e95c33d86d364918e6c68b99edbecec65bad94a3591bfbb602cbc7c1f4d1091a9e6bc17fb3b4db4a09ea67b29f6ced6d9ce0ec0d189fca4ad91e4987ea8919baadf6bc6b3dbce1262091f36ff6839348446d446b6bcfd2690a7a38de19e6fd7b3644c13264a6bee816e939bce09eb9269e4fa4a8c95a6938094a4f9589faf7edb683895b5d678f9fa232711e28251c46b73582440fa957796ed789fb46aab4b062339c7ba8d629b2245cc09db4fa35de242899553c0edd672267f1fc776daa9fbd993149384f07bd)
(pk 9 26 0x42fdb3f41dbe7b86713e7af55ab7d26163458592b994b74ae908987af7d56b08e4ca6e17289591c4b4e355579e2f0679e9e29b6c5e068a0325295594c8989f84de927d719b38526ebcaf5e148583eaa150caa2b4acab8ca984abb657d132d4e88d5324d489cd142a3bd02ecf154fded75cd9c549bce62a792ced49b1418cded33c420b1a918cf2bfec2f0f532ab98d58a745546a6168b14aa748ca6522dccfbd02c9f5e2f517deaca7a487af791325bce4f0fb660bf3c527beab584a6796a015b73dbcee94329ac9efe83bd51d6c82f9423716ac271b725aac5259dccae4989c620c67ebdb629f3dcaaf91557be339922731bd2934ca4acc4afaf019798aee635edb94abe7915bc178cf7f9fae53cfed061f5582cffaa6bc9cfe8d73d4fadb38ed9b977c317b9bd3e9c71382db7328d69f54170a3dd025288f866b7889fb6cdb748fa685f6aebd8ecb7006f4eb9af2f2dc47d2ff6d92c161eaf4199b33cd7aee06de2f41f9e552f737ca5e9137732aa2aac3dcf5be8e2537a8ade7a617487d6adf55af5ca078d1134d11c4bc4e7))))
(br 153
(pk 7 33 0x2ebdf41235e79664519e00fa4f4c2b713e044732a73de45d219465fd15a145f5440a9fc73cf25c788d4b215b6f634d3c8ef3d4c69dd2c317e9939748427344b5569f890e4a04a289de7a825338eafb8d8f985d2c317d945593211794c8e81e57f11a6948674f9294d5cdd25d42fe4d1941d02f3b65a64b2e9d5a948bc1bada2c5)
(br 163
(pk 9 25 0x2fcbfeb2dc0710e84dbdf6ce680743b6ede66bccd6d799d7e74dbbcd2c643ad19ac477de6bf03556bc952667271bce637e34433e637c93cf20599dbe0c4eecfaa162be2b2ee04898a42839bc8d78e3cf2d608b0ca5191a0bd318a84c859a129759bc16bbb3c42c6edc79b7d1b6e6f789398d0619fcd2ff84f03d26c5798c8e684fd3c83ff5fa1cdb81cf6cd5d89e2c6fabf627d9e88f420f037f4073da58449c3f9b1bc734f9ede46f19f1f8d6dc39f346f3a236ec4e4f44cc695149b38fdc766dfc73798d4d09d3cdb4711e7c7467498e75983b1cdbec91389b95bca0e49afa9e09e4c8d3a5f5ecbe91321159d67c08fd1d1f36ba7a07f692767b7cdb474097d7b37c3b8719d0227f710ef6eb8e17e83dbf9a1182cde4e27991103c6f9591ea2451fbee13e6951279d0a74511816340e7f47bff58f22fece113c7a29b7a4c746f39c4f1293c3d3c2cd41f5d71ddb8e1db19b6893fde7c6b4727c49a1b3c948e1f4b1092cd6162cf4581bf7f)
(br 169
(pk 1 0 0x7f)
(br 103
(pk 7 23 0x1d2519fef196f83d8a21fdb4d0226f5e19ed1194f5e23ace22681799783efd35e06db19078bda61f2710375328e71d179cdfe14c091a398cf699dcc4651d0f8e7bf4f9b671da759e4ca5ed9ac29ebcdef6497ef717939b7260fafea21d1ea05fea91417721cc44e7edd7fa7f5f558a39dca2f5f8a746bc70fedd8f)
(pk 9 41 0xa08dfd7ffaec738fe164b358942f7bffbc9fa7bdb98a73a1c96db35eeabf79d5f01c1b8c3f9d4b76bdb29656507f6323cd4a63d254829aac53df6a4de74392d76db5fe9842f7076520d7f678b7036bdac429e45ba79f1073b3807978e3e2a4d5496d9b641bf6dfff27aed0e9f4683b8014c8f06f1d3f308845bdfb4e0b75914a53089fde17bfaf379279d02f05aca425546b6cf4935b8c8b752b5d9fffc739d5ef5ff48fe2f0329e503c7c5d1fabb7efeb6446f941c7fdf2610b0375d57694b5e2aebd8ec077f5b61f5ff49ffe23c9fb7462f17589faf01dc64529423fd7e984a6abb5d4525e085fc3f5794968e366eaf525505d6272291dca95bc4d7a34ff8f12b4b6a7f9029e8391d6a671ef2b23e3447df37e1cf39a335081c039ff26745945193247d15926a4e52317b6e473f9399b8a1d01c89b4dd77bc45652c6b14656a1629c7c88217bc07221f66bc48d5d5fd5ab)))))))))
(br 123
(br 111
(pk 8 31 0x1af111e5ef233e19c6867644d1d6c8b9b2b64fe68cf764c816c81934ced37ede393c49b28e195dc52e84ddbfaebf349b15ef1d0930232839037a9309512ddbea2d9cc73a7726ad4feb1699545cfe85e562ddb281272044d2712cad6a44f3251209cd0b18ac6acf5de5d992baac98489dcc9398be619d541d94c73294f8137fad9abafecb839bcc25c624bea067f8124f14f313d7604f7d795d2b2da905e7c8a62d88125761ac4fe1ef6a77258c56c5634893ebb33ae8825de39cf44f793a2bf2e5b114f425af5de644efe576399393be69b3be138cf9bd68c4d2525ba4ead784bccbbf646376714aa973231134e864d9d7bdcb55bba8d025d7e68162a563a4d1533aec65af6f)
(br 106
(br 145
(pk 8 22 0x25ecfc5957191ee9015e3a0ec783b031a72e5564bdc97d7af44767dd2e8fa93ce4ba9f113c2b552b23bf9a68a2559ef715db1e3b3ba43e01a3a2935ee17316970c1e1f7b5ef3848cb0c0d77e4554f619bc128a27cf802fe22803679513fcb6ce63c7ba4bb4d753cfe2c6556789e244f4500f071fb4f29033a7c7f1268fe3e5848a57bd0f6949a2a1fc5b5ea636dca4b9725f4e0b74b4cae1f3f818c83b15271551cf7b3c164f8330fa455a657d4d263465151393ee9d473ebc7b4d093a13f1242ed31deb)
(br 103
(pk 5 18 0x18baa062a435d9c64ee53a916eb6da61495eea5092eaa8f93496097f)
(br 180
(pk 8 28 0x11082d784bdeaa1103b4403a2b63385771fe5d76729d191ccafbce0b6bc9e4b7413678f7a7c052b24c8bce065d3a0c2075df91efac6289f0e45791af2979f46eaee4c0775fb812f67f5d5ea5cf792d763ad8dee708cb1e399ef754e4575ed8e90ede8ea96e98b7f75e19261575f8a8571b3697ba70bea225d7f228cfe47f3203bacc567ec73a5c4463ceb1473bde9f792f4db5279c3ba5df3adccb7367f304a29a664b3dc2f71cc921a69ea76c9358f5ded8df500f772594c8ab3d76f77f5e473b5074ed3f6f35381cf611f26cc3993678f7ee4bf5a78cc1c9738d3d2b5e8411124ccad495d4907639bac0727)
(pk 8 31 0xabcd8f0b95415d7bc49f7653c53bd1afbbda5719c4a7c5d2a4af3bf9742e8a4f9109e4623cd792948cf189eda6db62a7d762779cc8866bd3c2e5b0f873554a064d0e6441f13e47bc7396e4b157d4475e1f69b6c22eae55ebce32bb2d89f3e1726849d933f76a27bcc89bdc3e27e2c64923cd2639c4fc969f5a89c953c93bb7f5e5b19c27bf5819fc660e252cd26e9aa357edc62abb5ea9587c0c8529c3eab79cea2a324b5dd9e618bb94f2944ab6dbba4512a68b3d1ed4a6d325644bafe3fb67b95549af707657195dad40391273ce0e12eb0b))))
(pk 9 29 0xe646b4455d68725b6491eae6f3b4cea2ecd235eb5e2db655f26aec9e13df95795ef2a8bcee2ed1a1b0c7b3a9d3546246ef9548606243deb6c31389e245bdf467ebae311b35b61af5d6f7b7f148ed78a88cc8e6672219bbf070379c555cdd2bb5f80c97af07c491a398590779d762a9f2691ad7b7883a337bced78c454473d8fbae46b159a4f33d883dd889d9fd55d90c2e315f97a64b16fba25c47de4b1cd8f4eebd234194ee58ce763fde4b0c7ce198388d89d429ce7bd78faf162647363c2ef399e58ef8492b1e86de199150c891aaf48d4baebcefe378f807ded74e3d899c27f392c3d4ee65f5385779077e867cb14e8cef3e608e1ad8f79a4f003e8f7a7709ccf32539e14dcc3c3be4ef7abce971a4b153c095eb7c9e4e67839879a7ed1a61c3d887a61b79e58d27b7fcf642a4adfaf39150727df83f76092529236283e0fe35e639bce2712f358f221fdfad9a34226342e7bc8a1d7b510fb653cc7bae7e89c4fde567af5f5234e98a2baf30c1aee7e4c5ec3aa2311ce4711799fc26d77baed91ccfd628c4879313eecc5479f13ae80e0b79b5)))
(br 119
(br 133
(pk 8 32 0x226bd15faa2709ccacf7d40d862bf0725af49ca40d02b1653acf6bcc84ffb1ee1c6d9125e690f8a8c4ba359e2e4384e64172b1f5aaa1f4a77bb64a6172bb663c239d3c2717d09fdf2ed987ca50fbe3c244cab9a1387e56138b99a52959130b0fd67032bb6f1422df27ba56782d8ad35eebc1fc3f134c0b773ba139487d86f3c2216f734ada6f75eb9534e9290b1ab523bb4bbc659a4d1751ad4853d558a83d549a55c68953f150713bc42e4711ff256d959e1e86223959941cf73a355591cc34d0799d0e975ea340c93ebc9a46c5235bc44c95a7b6d54cfdbdbe1d55dd03d29a7215abc4ae063e1d0f83d55b6b50b2a910ee686a6fd5032692bfd6a0f276b)
(br 104
(pk 6 28 0xe9fb2612d175c3d69b143b3d4fd90eebe5c715a0fad195b33faad3bad5e4878575c970f05926243d68d524f0dfeba311ce6b11)
(br 161
(pk 6 18 0xf795556d94a7720e3e2df5e4d930f7665395d9fb45e2122a6d848ab73b66aa4e0a269233d864e166f8d6cfd4eef3a1dff324a5f51c33f1a19c521)
(br 101
(pk 3 6 0x3844e46bad748ec5)
(br 112
(pk 5 17 0x4e4653272c6a89bf54eaf5fa4b75c62f38629ecd929963c858d09ffe47c531ac50f)
(br 103
(pk 8 30 0x14b58fec39300579ec519ef7b7d3b9131721030f93b81a69b3d110abb65d20f85bfa5294757454031d62bcb1a40535b7c87bed53a48cf10ac53c90e887a4999aa61bdefa87b678d6679d2487beadc556cc1bce33def1d78bd2449d50f518d607793aa4a24112b7d7dcc7513128876ce56f169b444fc168559f549346533124d8ac32a251d1cee3033de5f6a83d6b3c285129ada24d3235e984e548d498ca3a39d27070aeed9371a14743c24edf23c7bfbaf1be83b8c3ec5a5e50c83f5aea9387c9a5372b150e2a18e346bb3c84270606355a32b59fa357f456e8771e5d0f4705c00a457bc4e9374a82f742b46a82cb295036c94c846b4ddb2ab143f65655db0cf38e87a6c4b4562cc19af23272b94e4caa8efd89)
(br 100
(pk 9 25 0x25cb849af2ab6d3f7c27e937db3c335e8e6cd77a34540cf55ec7a39b634ee7ebae2b7497090f747a34548e89955d20b79d5cc27c315814bd551f3668389ea23da68a45c2ad7987af3f92c44f1944f405789edbe3a9dca6db38ec5f7867eccc31d05e9873a699fbaeed29c967a49b39dcce33d77b7f665604d73abe48f05b456794c67935b31f04916d7aaaf4e38a4a6e52cc3092b25fa090b1ed186b8615de297b14fc48c6271c67edb3c7b25d99381671c95f15b952eaaae70eedb628b2919e93af71b1d8a889a125c2c8af733633bef2989deaeceec99544f6cb1b263992b46878dcd5f78d5958525482d5cc25a35289f95dca2427d784e4f1cee9554b82ccdec9af4684ed34a4d6cd1894936bd5658c8d3671b2ed344c42932391a3ad99358ae91ce2e78619ed92343d216191473b6c76e812679487ad92117ff3b46a1eb7d55fb17aa5754ab0701ef8cf26ebc9313b6c2c5505a34ba624ac5dda8389d1c84f390950751b561d1f6b)
(pk 7 26 0x4f42e6bd5e766c8983e5c934f5ed8f749391a3da104e18e3b0dface11ace8e9dc1237cafef41d77bae3490f79e5c8ebe8eaf4fd6cd3cdf7084f2993c56989eac62327ba7b888f27cad67c984162ca67e892dbae92ee10cf7b4f507c692b5d2351edba652cf935e8e89f6c29f23e553b7153d87))))))))
(br 120
(br 141
(pk 8 39 0x95aa8d4a4750ca53bc4bdbc9a0b85a4dd2425b93b8de3ef123586420be37c98d27e7937dbf9437a5d327739cf28637e3cdff792b4b79c4d4fda80f554a42afb4ee879aa8e01fdd26ed257190bf89dd8d4d38e8a16e17d52105a55de3a7bdb89af22f4f07f76877258bc0aed6a9f63d8a2f29c8488233f9a5dd90469d1f11cbc6787ac5277bb7bc3a7fba1ff6e469141730bced9278329604d9cd4f846a39fcf3554be459aa90b8c5e4680e451ab0cea3bd22582c88453fa6b62516fcbc4a48a3a4f8b8302d26ba5425b7bde0f19be4fe37879d1518adfb731a07191bf6448d3bbaf)
(br 161
(pk 8 25 0x27a0fe181e0f7fa278f786741ea589fda0781e049307848e91337eee9ebae64429441c5fe644c8f020f2287a0fcac4dbdd8fdf6dd3b8850729c47fd7288f1e4739534543137ba7b1a9ed58173442f562b029ef9cf1bb12c6cd56b61767e7be296ebd7d518776bc574d728a88f1e558918908742f34813fda83a13ce8485e2e4bf346c68caec3da23d6c3a2e26c64cda8b1b26078494b4ee798fbc5ca3d8baee9e9e7e7195db1b028bbdfd3bf6874b65444785c3b935eee546f11457a5ecee12c6e282e42bb3fa77636ac0ef9a562e1f1540aedd712d0dacf8644b96f7c4fc54479af125b1e75b70cceec6893179f215af9)
(br 155
(pk 7 23 0x2f079ab775eb2bc50725909d24bbb6f3aac6d9a68ee90baef15958aaa8397c0902fe103776da6749136f1cd84be677076e95634f3a6c5d323f32692b5b0ba4c967f1518bc954a5b255185e6e81dd4fb64ac7bc5bb8a3dedd7f7135af3dcbc550c091ac6a7a9edb9b693790b9fd74c531765d7f70ee3121cd)
(pk 9 29 0x66c5cf6bb16eee18eb653d191a80efe8bd7aab278a709795d4f464073d93dfc0b4711dbe17375cdf44c1a6cffc7dff3148faece8ffee243cff3124057b9ef1e5e9516c248d0846bd3a4b6c88b5601dd25ee52860937d3e745c3a2b11ecd9bec3216d82ee9bec52f3a81df8606f74a268a92a0f6a2bf7a7f229d5eebb8b646e5719164c8e212af14f1efc31d63d6a2a427989788d49be6043af24f25094682e5bcd31baf13c47c341d7a9187fc92b64640775c437ac516ebd3451d3e04179f27cdf8d1491426ac4f9dc0b2a087fb02f2d991dee6f4f440de91c267dfc3783e8e7c1f23e187f9fbd2f6e83eba1623a7ba4e8f64762915dabbd67bcb664a8d062838a7798101d26f12111374fbc4d8ab1aded9219ed3e4fd781daf7ebeeaf53a9fc8d41e4dbefa87c2e59e2407125bdb2bbedc2dfbbae1ddb701dbeba0b558454642d7ece68749ddbd8d1527bde238b9782e3af2bad1058a81642f23101d1c5ecd6cdad5))))
(br 111
(br 103
(pk 9 24 0x8555ee3a4e9eebd26bd4aa7391a21a885c5e76b582605ca5b1262e6729a04f34eeaa4b31ef31795884b99b72727731aa8a0467a77177bce64eef34f5d62f05a0ebd5b2784c789dd28175bdec56dce709d8a8109d9f7c78fbe2f19e40fad9fe99b3387a516c2713762a0db172dba56ed7f691a3de562704e0d28250b94b6e96bd18d6db729d5b2d374b5e00fa9549761efeaac55342b93a0286182fcd293b8322b6e3a4d55a18db0b82526e77129f5a69e8950d26532754462c52344b8d1521324ee18bdfbe1e1eb7f4860d6aa95cee2f1ce3572acf298c53d273278fb86218f9e34cde28a9e6841ec084f768e3c8b803ee19c769caea092f1a432b129ce0b287d0bceefe8875e62862cfbe4ae040b3f5ef729ac9c13b5fe50caba6ab02e4a46ceeab498e92d865b4f462c57bc2fc6bfa4264432a00d1c94641cf8d291d958976e2e13ebdef1e656d36dadb1e0ba0290c47ab72bfa6db5e84553513)
(br 95
(pk 9 29 0x59b221815b23698cf7189c81f71efb2322e095faed00b8da6c3237bec9b29e17668cf4f714819305b32fd4696129c5032cf151abe6dad88cca5205a20b2dd15865a4896cf3398a0381d918a3fe6d30abe941e692755aa070c4a4ed31aaadd25e1022e4f56d2aa293f22161a282bfee671d6d86843295ac618b9d0c4070255109e617023255932aa34fd358652b8fa4814b03d81c651b3f7fdebc4a1733b7d2658c4e3159e7eaa867217b91a958dd9db8172f13919e7e18d53b82cdbd5218eaad27ca1296d266bc51e796c162e8d6fa0467e922aac75a6d7dd893213a87717afab50b79e33cfe5206cd6db95565b4aca8cd93d27d914d5475ee7285164a37ba9c3a13ebecf12bdd6c574239c09af6c990c8ee628ebf47b98742f6deed3163d946867d96bf6e365ee169366aaacf139597)
(br 104
(pk 7 24 0x1ef2edb2c606c5c651297a88626faa7a3a7e92c4e11ddfbe26cdfdb9be67f36cc46b1874c7adda19e5e4c205bb2789fa771ce2a754d3df194a8d1e9eb5ed37488c1ad4138a703ea0f3e4f93e279cc5244fcae2454fedbad556eb83daf6f96cdbe2a10bbf7cdfc52ec5d9220f2ed311db5ea35f8cbe63cc1c1846d4db43d6930b3ac4405d45afc51cef16dc629f2f)
(br 203
(br 105
(pk 8 27 0x9627cfb360b0e664b62f5d8ebad5100144f7c73810c5bf32889d541748c53bb949a174b8a96d3c04c0fbf7d11e1e885d696b502dfa3f4e8a53ed6252f0178d31bb7b3e640b0c9a2a576dc734f9fc5e7eb64649c276fa05679a8ed4605e7d76c314e44164229c59befd122df664ee6a33a05d5cab5103b67b8095faa7bb8e570ce2c74aafd97109da25ac9f1b3da9ff789be666eec27aaf6c0b66b514cfd58485c6d9a04e3acf6da91daa64ec5a5931510bc193d764b9f05bde7f4b8c4095b9ac9a352327daad994cc99bd96f8fd09b9dc96bb6f9c73a8d)
(br 89
(pk 6 19 0x4bf4d7c24674645d979b1958ad12382c3a571376224705b14898058b79c09e67381aa9b28446bb210355eb618c65d9226d396cebf762a4c8d7631c69768d)
(pk 9 26 0x1108cf8184bde5dc0aa901474462a9f126faa8f1247324faefeddc0b1ad98d65e0b6cdb4d8a9b768d554f04a1336c50f42f1116581235d2f7a7dd84f2f6707a8998bb710da9d22faa119dcfe66c182cb3e5d28755f21554eec650592b3f5ab0cd6316d91a7be7c5fe6092da770e642558c49f51339a32ddad71a971d08dc6f9a04168e27ba4fd62a78a8ce3d3f4ae3afecb8f762cbb0c8a88f7f71e067ba3a7d24ec23153eed773ce7a27ed98d46aef34c8555b7021ee8563db896d76425c6b6c8c62bbd02b08e93cc689f7681c56dfac290fd4f224699d67c98929e9664711be4791bb53282427b38896e4d6504a393edf4228db3037359e4f811097956d6fe152053b9fa4580a937695665237149dc8988997832a27e89f26ed628b8492a24d468a2d92c68159e99444c7efbdb242bbc959fc9bb65ccd99b9304e2b66c9150b9270216179024966df5311b32647229635446238ecda79269a22eb11a5e6d858b3e4d9b673faa649a369c310366d278b8d25cfe94c3bc4ff23d3bbaebbcb0924bbc62023fb3e81a9b2538f67bb426e994e6b75cbc53cca8d11399932432a62f6cacf0aea797125771b1995dbf4bb3991dd69ead5b727)))
(br 176
(pk 8 24 0x795a85745cb9e42f5e7912e91cec36d8f3f2777c26fae3c7676e75e6c7318806b3cf15529971cfbe7f811fa4b949758d6ec94297bb3840f9abec326a1576354f5ef678c7c8734f54c53db85366e7adbf59024518068cbc27f975cf87359ee332793c89019fcc8d794a9cac8a6cf09268fe172e22cacb666a79a051847e4f32e293212576cce3a56dc55795391081ed1cfc8a6cf2c67e824cb6e355336e3f4e612b59f93)
(br 221
(pk 9 29 0x327ea041e846a9ee813acb8a74da22cf5e72d7c97bd4ab3b9ca22264c32fe6bcbd4d7990e69a6bd8ab3dfdd927bf5970eb17ac9726cee26f28770a629d9971494d3bf4dfb20f67b6e69cee457589688467c40c9bf8bd18db11acbee62f598a465c09970efca1267719da49ac5e75d6da2b3eed6a102b3d6ad3b676557caec6b1726463212eb3f493d93b4bd3d17077129eacf1cc976cb6c6bddb338ed16bcce58cb8adb6d78b99fae37925ff6d991464ed81d9049fc2ee52d83d2c1ef02e3563db82cf45123b9ce3f7ea16c3d3d75d8a4b26b45a62233de7aac6473849fbd624c7776a0f3e252f5aa118ace9f63419f1ab1ecbadd29dcfd1d6d884c826ed1c9f0ea7c256c94dbd927dfa62c99fcf354738f791d4121bc5ca3552aa21d14f804fed98776bdc645268bc47173599468b62076cce647b6e4b0789759fd545bf3be1799cfe124aa3d3d059e7656a27d099c67932329e34db1891aa2d994d3d558ef58fd4f8f0bb45e4a4707aac25b3778b61ce5c4f3ac591c16eb845fc4907aae04d91082c8d6109eb3df03be4f5b2473f4a740e28838eb36df25bded9f2c55de8df3)
(pk 8 29 0xeb118917739bb7cc48a82534ae6b671c3d5af955b6471c3df54f53b93deb9b2fd3af6e2f163109cc86d94ef3e3de04e842451269cb9935e6cbc8cad5088a7af317b7dd78d15137ea8c6d52b94eb19ef560f1795132842b2e3a4d80f605d7dfbb1c73c9909256cdaf26a5db22f1d05eeca6092d8ca5eef16dad1a3c44b64f736b7692bcc338d231ad0376468fd3b71ad99194fee4087629ca22dda8cfbe9ee28214bfbcae4b5d9e77a8e702e37d48b09bc5a8f75c4b8d19b67137b24b9d3f4db322d8ca348a4094cfd22792dedc7ee292e22f7359b3468e7728aad576a793)))))))
(br 101
(pk 7 23 0x3f6a87efda6bd21c6a56816191a7a2a2322b62dfbc4ad6de71523908c43e83f9089e6cd9e492948e7ea052c8982be48e4e62dd85b4abd62e69ef19e738bd4f6fcdb8589a8d678e77f4e9cabd22606d37b8d4a5e2752362d9a39c453d59e1378dab)
(br 80
(pk 1 0 0xab)
(br 161
(pk 6 22 0x4e46f67e88e66acdff78760e2a6fa5a7a62e683275d2bd4162a7ebaeb61633be61504f967f8f1ec2ece2dcee6f878073dedc799d62b7fce7bbca1334c4f2179f)
(br 66
(pk 5 14 0x3cd7e4f04a5c5c9483adb152e470bf975cce324adb93bb7d536f86bd2770f21)
(pk 9 31 0x3d8492362c86d3ab7bc0779bcf2daa967f9c23125dcb913238f2d3338e7bf4b2ad6c41dede7cc2bd585cebe25e8e7aa0bbc48e6bf443d79fde3c4481f7c3d938a90de478f09fa1f40adb01fbbbd9facd36c9c73df8b1992040ebb3c8b8813d84a91eef43d3aa5db191366bfae27be71d3d3f5b3bb2daa81d592e81f3809efe5c8d4ab99ec6fec82e04523e06f39b3af1512fe60387cf79b073a25796d811edb26b4efdaf5ebce59f2e844eef2476bea9ee7c5e9015b6f78a628cf76838cbc80e59eabb5c8b2fc046747136534ee13bf59b4f5bcab1385d8b78b1467aec1eb79133c4de73bce03bc88e107f32e2aaa4f8974b5ef38bbdf1579c9b566f272fdb20720f8a25c73ddba5b209d7c09d2cf6690baeb1cca00e26936d37490c2e1f270975d8abd2382eb3e053f5105c33f70c0b4db69e9faaa3dc1cbf5b1ef1e03efb361a76792bced7af605d7236c67ea78fd01f343dc0e296780e350f4e1236d901430804a6471d4f53bb7fb86faa46c572b4c86238b8a93576038f7a50b98a2496e9009575e4ac0e40513c09bf7b865eb5e4b9ec8cde4fb710232de972509c0e1dd917e4b3d25e72d82c67bdebd24b3aed9a9f0f)))))))))))
(br 174
(br 52
(br 157
(pk 7 22 0x2dc7afcb58edb77917bce1edd0b5e75db6ede21a5c497e2d792793ea99a2943f2ab7849b85a371d37a586f4acb5c455ba4b1bf4e12e324cb48684abe2032a4b8bf5b968d9ac7b8483c32ed7c16830ad59f10de7618189e96278ce1e4b5d87e49f5ce2e32ab0cadd2ecac75c1e1fa0efa9d0eddb8c43fea56eb7925848588dfd1b155e6eb7b9)
(br 155
(pk 8 23 0x1a50cf666eebae676096e4f79bf2f8ce8c5ba10eafdbf5406dfcd053759c67bcc99d71731099e1582a86aa958bc4353f533421bf3b548bee90de4f32b510e818bde566058be0ad0701f69efe260acc71dceaa2ed464cba8479a4f4d1bea295d53c385a0d9083122ccd152f2c767f0db6eae74a7d5ee6897a1c755ce712a24e1a5a4aa9b9efd0adbed9b720f5666c4356e928d1064a5e03f26e0d9777b307ae7b83790e887ae5f28f677c27b80bccdb98f7b595ca1f96db22f88756f24b47d67281f5427dfc1c3f43292855d49a53b4ef1c4e598951bccf75d4289c8cd3675263b9584bab3db643bc1e1faaf5852b7594b363b67eeb66dfd338a892efcb9)
(br 165
(pk 7 21 0x5fad95419bdb268c385a3d36f3e6f895d85a238709cfc871d4b7c9745a86d12d0f43ec3595a6cd2ddb29f43887b7bbc55dbda98ec5be93a90db75db6526c15aa78033709db8bdfc092defb356a2dedd8233d55df581e37831b21c53be6dde4527fdf4b16fa610afd2c374643121b16ed42d89d956b8070e60dde2e5d669d29eb5793ab9)
(pk 9 28 0x16ebabe5a968ae4764db6c11265b3ee31d5545cf63924c18d9f50ee1b850beab771481938e7cdf965393ab04de550b4300d4bc9a455390fb8c8af374bf170e93ad406fe95b056caa27213a85f0caa5e21db92668816ea6dc18b64b9336dbc9325b9bf179b8846ad64d1fde203e02d3bf551152775d2db2ac29bc16b5724d168d22f35952a9be3a3a8fdb69f172a968ead64d39150565d278ea23de43ec16db36bbe4cde69c7b99d0fc690f5511726a7cb6cfced933790b07ccc3fa8de1045ae0ac0de7258ebae5f8716cf75537dd49a2a1b03cb4deb56ddb77e25a1eb01875eadb79f338d87693f4f3958f6d8d3e67f4ad9a069f1fffa5a10dd7eb4acab9f5fb1f763fad83b7e2e4f9500fadbcbb3ae271bd913c2e27e5b19e673783a5aff261685a9e3dfd4d6c324e7ccded19e175d90d2cdf258f7d7e43a1dcd799effd21b6c7f2a547cb370e169ecb682bfa9f00f7f6ff8fb737aac6fdfa7f349f2736f0ed931fe5766e27efd30948b5e4757607e4f0f41e7455fd3fbcb64de2775c4fbb1b1499bee0dc89))))
(br 206
(br 157
(br 155
(pk 7 20 0x290d51918c24481948bd268747ee13accf760ee70a49cc9834d8f746230602292a3ea8cb35380d1c03d4a564e5b88ac06645e1df301891543928d42c2dd4b455ceae6121b7482c8c56fcf3bac729e2f048e7db9b83306bf0cffa11c848a6a8dc845e2a9586db7f1)
(pk 9 27 0x15f60827dca70243d743bb05d270faaf8595f05eb229235ff1a9c3e88ca5baca48f7593ca721b453ea40bf3c1b012b9d09e6a0b053e2dfcbdee310d183b5f8c105d15923d7e5391a7c4655229b28d4f6d1c310978ba0dee4729c16f7923cf6434f8d41ed6f10a7fcc16f247bc4360b5fbaca81e12477b89de2c329c16692e91a948e727bfaf79b8a656870734a07b6ef706058cc5394acc02f12103cbffc3b0e2a0e99abef1213dd7383d9f128dca4f62a3a9ff788d8ede2b2abe42354336fd6791237dfd503b7485efb2849e71d80ca56e6f719ee6e31d8321bf17896fdba7ac063212356f9282c1e43ff174de4e365d2a5a04ea4ce01093324db3559a0760593798860243831925dd09343aa9e5d79bc748f2ab784eebbeac793cf6f32cc946c0593f18b72aa907e8ec76d133804a762de7836df2b06c1629ea951486478add077e1d307a53e4b29718497aafca874e9f22a47196699a0e07693156f0cd2bfa83a166f16f7e4a378611f49e6666f21f595f219ed57c4e91efc9bb9))
(br 155
(pk 8 25 0x596825bb65fb5dd30fda70bfd2f2347a6a8a773a9b3dc045e0ea9c1149505374ff4bee161505b04771c8aab9ba4161b2aadc75e3df81646555ba10668c3b8bc16bf4acd372c121f113e90fdc24e443a2bf471d25d420c06e49447cfc4a6424cfc86565d538e973e26e1297549fb437488ac8ea760aabac6baff6c05ed90d9f88ad0cab2aa966724a23062ec738bdb2a4d14a253221f885e827bb44a79f41ce52162f6dc22b54934979fb678d53dcfddca323db61b2396e931ab44860cb674d121e9c1dc469448a0a5758fc537285aa5559f8dd5cc53b67235bf27)
(br 165
(pk 8 27 0x5e466f8921ad42f17395f616e97979ed647158a4a1945f7b99a48a6b7307738e9230b8e79a2942f235cb595b07dc59b5b6ca0d501dacd0caa2b60b739a6511dc5295e19b76197817f75f8b4e41cd486d9d827f0ee32125983b1787e9b1661b8b682d15fab984938316f5f0bd4e7bbade4b313b0c3edb57d655d219fe2d75d510f04eb79bf0b557a4d12f0b71bedd548de4f20ca27968ebeff588cbd6cf734adce7e7f9ef5db7c436f5d78e72e3f2fa9fe9efe9fc13d668f4825ad3e2f33)
(br 163
(pk 9 27 0xb64c9586c55d653e633a4d0837e41cccf6f0ed58c93ed36d8cec83be77627e562e4b03c0f2d7b8cf36faf7db707ef22d5d9b9415f845aa6b75948dda629f6cd3fda13caee4c959d0b7559fc456845a8cf22e3defcd6958da79b62fff69ee44f799d2787e23bf6cbae05833cf57f162a6b1b01e3b595b63ff898652643a7f3953867b783652bf559bd262d423aefca719e3272963386c0c8d7a87ad93792c3f195738dcfe69dfbaf7c520b5f9bd8ede376091e746c5f34bb2378e3acfc366b431860d3e4add65b8e70cdecfc6cafdd8378f15f1b4f13fc9bef26ff5bdd0cf137a7c5c9faa4e37fca7cf62af723b34ff796d9bd49be365d995524c3c6f2d70c8be2bef073e7fc5f12cb45ae2a19ede7f078c4e65d8549726aadf16b9bc4103d3e7fc99c8c8a4a92c8e6f3c47e7429c37bb4cd61b1d03cf75205adebe1cc96e5540b2dff62939c839760f6f499e4f0a18436f2ace004cfe5c6527894a30b5fcc5950ac07e742cdbbb01b790c52f2e58f4f9e4a9fe9e7f9412adb93a881e67eb33)
(pk 7 20 0x16a866faa5ba7ce40d8639012ddeec353606958589dfe5aef93da29f172ca32df5b05cd73dc33521f190b82fe21b05e1d2b1b9ee8ac30cb5bad09b6eb169c89cdb0b10a903c116e2d8f88556692b50d9d6fe1396aaa7ceddb0ce6e8a0c1d297972df0db0485d3861387da24512f0db6a0b7dc67f2117bf)))))
(br 99
(pk 0 0 0x0)
(br 66
(br 189
(br 54
(pk 9 25 0xdcfb66d8906b82405e3cc642e9504b18bf0f5d00aca63b27e78979750cfa00623c5e162c61dd7eebee1e39d6635ba616fa820c2d877f7031bbea3d52b0d83b4632420f4a9b9efe7d3a9660ec32162de8200d7c97433ff0d3e42a56afb0c2e5b0595ae94ff72a31cb5e2a5bc761696dc4174b9662f830bc335b0cdff2e1f415af01808ddca7f8b83ee4012a6e703c774d8bbe9b5fa9044a1da14b1b1db5e472e782069b7329b88f0cc77f73dc48b1b38c87d2b539146f85b7e78c9c2b6e78ff8b982c1d9b6dba9c4b053c52e0216a3231ebc6e3c53dc99c0f464249e669f1b8a756ba0abfa6c8529d140ca27f89e6df99692e4b763242f902edf2b13d0c0619ffba0baecf8ad71b2fcff974f939acba4b713fc4e959cebc3e0305bdc0f1e926e4644e2f5d24d6cde0f41effebc32d6711ccf998948c25af3753)
(br 46
(pk 9 26 0x11fbadc46d7a56c3c109f26867525c9779e0e930b89f768249966166dcb5bb6f0eb9f7dca92e4bacf6c5b93197cdf4d80f98498f056a2dd66f1223e142ce4d3cf77116e8c1dbc561d73efb9e2b470de2d17a564f0f13eb9a1066b5a4103cbefa8775dfde16fefd7016c354957e904d7a36d92ba43b8af994d847e6536e25d4725c10ec29e508cc3383ad57703ce660951ef6c104c81ede5ae233dcc0e4d9c30fb26bb8ca7d79a7c6edb3c56a700514931c90c7727c3bb7383cb19d747d89a0e27c07cc1d909188c0f9f123ff6fee674b6e3719a7de530ab990bccb3008c81e7379c19d272ff7986b81b067d1c4310dc5bd6ba71935d9a6b1bbc475de2b717f97e2466dce95862647659876143927d797fa712a5d6a332f263f3228f60237bae32d7a9c5b16bfc24d7b935e94093a4fc3c2eb9bdfe32453392839309ce50603d35aa566f019b93eb66b46031f53)
(pk 9 26 0x6fa181695ee67b969c8dcde42f1538292b34af5e58c0cc494404552887a1f0a24e1470d7e122a3b8b77151e35ca6d1c8a1ee9467778aaeabec76f10b75e4994ee475dfa38ea5b0ec2ae21448c4f18524020c1929c51a6c6b9acf7c36994db88a7f1230b9dee25d7a703c6e12e6e9873ba1f3fc1e323cb5ca4d2d85c9c7fa5931afba2080d75ac937107ad7a5cdfd1431af9372a65fb7c6b389b874df8e934f702bac54b42a03db89076fe7c23aea5efdd2e45305b7d29029e65b26091aeeaeca637268767caa5b7120b266dd2ad449cf8b80513dfee913dc8ab6ef12ea18564c40a0cdd3e5ff5ebc4728fcd41dbe46358d051ae7f48c6b19a4429bb0c02539c44eb541d3eeb7fddc3703fadbe7f50bda5f5db621afcbbb4ca0b58dc86d78164edb1ae6dd3605ee737cf6b521358dc6ba38f1d1d26467545e3032148a434fb6ca2718dba41336181a506bf186f26e2254f88514de46935392e0b230f7b663b4a722402066b1bb5e0bb892e724ad797e0c3a6433b74f938461e012dafb78a9b3a85c867253a28de3ea7f5)))
(br 171
(br 218
(pk 6 23 0xde0b0157c3ee9138c5b79e42e8216b8bcc6f1bed817f51c4bc67f13c8be142738e9cbaf29774bb518e28a24fccfad42d17aedf866b5788e82cdee4db8e918d9c2b17fb7eb)
(pk 9 28 0x5d13ed443c02e265ddce6dfc97727e2f6b22e64c2123d7f4da7de78797e9425d631dadcb4d665622d042df1131949b293e81e4b9a4fde4c32dc34ebcd25e4240f9f117c5d602252ff705e95d7c9f7dc9c9de12b5f511780518d779f4ce0ee8a8c50773a5657c04c884748de24fad15b8a8bd7ef1d4d87729b06e59702c9f75927a3866ed4ac547dd6e7bb94f81ffb8bffc645afa89dfefd70e68e536cef1cd11dcd34b87c3ba56f12183b5a8b4ce9de348aa7de647413dd154e23ba3779194fb73bdcd4d8048e78ed34b9d599e43b0fbcc4307b7d752e5a7882de647eb9af2f2281fee6dde50caf1c75af228bc3f7eb5114865b6bc744ee96dc5e959bd6a174bb88e22729d2edf0957d3e46349983a1ef26feb00e7dd75d5490782d6a6f09fa5d6e74e167b9c597dc1deffb4a0a9c158e9b9fea471382f6c0b8792bcafce4861f1689eff0087c5f6bc5a72f31c4a8e7cdd19bea233a7c8bc8a1f4ade25d715aafc9f4a9273edb3a2107a38248e4a27ba4014739696a6e07fd48a07ed9b77b19e43df0cd6bd78b))
(br 207
(br 54
(pk 7 19 0x576c3ef14ae14a7338dd86bac11397ee2470252d15070f483a38ce5f0f07f76348e64c292bf2a150b83c04def785f4993f417dc13ffc162929f03f74152b1b89c6587af2fd29fe5465d0517ce25b0481b5ec3155d0b8dafcbb26bb3fd2c3e6fdb89f13dc9285c6e2d93378191c367bee812722a47231de4533bdd7e3703ff7013986e3e06c4e1f9)
(br 81
(pk 8 26 0x1d6f3191996ce56abb1cd7474298978b71090cf9a4f17c73f719c6e8e14fdfc474b9c313c5db6b536f3ef3bf147e6a34acdbaeb79b18b42ea3c25ef1f8bb7edb4f8d22f8cf335bd6a331ccb5def13f0f8e7429c76ecd79c5a3727ccd6a399e71afb6725fec651fd73feee6df983ffe86ede34874b64b0b9c8d242377b036744bedffc662d2ffa5e66f5af5fd47bc7e1d8383f5f97c3233baeb867fa6d99e0fdb720e857eb53963d74e6231cdfa5de707e66375aa5622dd2fc8e276bccc0a0fdb7397b9bfa7be561d4f00908cbd9d2db99c7393c5f7fb1e66f9cdb92412856bd61697fb75d6f2a499b3ee909f5e4a710e7b7e751)
(pk 8 27 0x21d464c3f12ccf6d9ec93ba2a16fbcde1993c6265467cc37b8a4bdfaf13e74459315f30433b515d6db0d63097b74a114b6fc8eb516c5ae233b348a6e21f5bcc94240c2e9722639cf65f196dc69278e64f8c4c0cea24e03e9767580fa15804a89b92db7e4712195133191561afc339f1b8042fe716dcaf22da50b8f9cbae5fb35ef19bcdd6b502c67bab572121d6f2d4cebb4f87a4f608d27317fd783873427997cb55fa7c3e176bde7e73adb74a75affc8e41f2d759f56f00fa334b0747e4b3dae802de1f79afc6eb561a303f0b5fbde5f8c4cbfebbadb707edecd1e64e5f3de84b5462edd8e7fe79b6c4ed35ab0c6e17f38259a17fdeeb9293f0cf1efafdea3fd)))
(pk 9 27 0x3c69cb8dcbdb712fc57e4525fad6a2ec4b786f1275cbf97286f125479cbc992fd71a72e3603470b82ebf1bcf84fc40a5453c678cdd2d7b347e4b8e7eebb2a27466a1eb0f214854d93c5402451929d8bfa8851cebeb9ef5d668e92777c06c3f6eeb1519e5b258eaec86f2ba01411c3de3ae8cdaf13b05e566f7baeeb5d982ba75bffd0e8d217ce7e613f317e64b260b97873256fff0e70df21d1588cab28a49a4b4d7e5b273585bee0de7935caf161885ff498db16f78dcce424993e364a9f511992c5171b7c573f1d4575f79e0bd325218df3a4ef1379ffe4d67f8d2419bc95e213f989f3e66699ba9833f6bebe06e51bff63ccebb49bc8cdff27a52192c6fb7337ac0d832575afde486f34f8deee79191e66eb25ad890b47484d6c3758dc5ed7b6ef63dc0f79ebc1bcf16dad3e9bda64561dd1dba625f921bdee93de2ff738efccd79facdf4fab2b94f6f2bb90d75a6bfdb85eeb5f975d7b73797464b86c330f21a7c97370b909bdaf7139))))
(br 24
(br 262
(br 62
(pk 7 24 0x2746125983b5f667536cd88c067c7bc33a245e16696e50ec5b97335909d42913af1a84f2e8709dc78db70a4d7db7580ca97e4a5078ce3715527d2a504b7eb2568c6a4fbaf3ae2c09c5b5e35d64463160901297287de27523be36dd4c9a35451ec6abf47)
(br 101
(pk 0 0 0x0)
(br 70
(pk 9 35 0x14c3d0355291aa9b1d5f97c6edf34656d8d05394caa3cbfd6435d2e36141a6c7aaf99074d2b4ef299a39b229d46b265041bd78e65d329b74321031ae025f6433f9348a536e3866683f4b6f8a531c99be0c499b71339bafdc1cfdc00dd51e13b75dc3672ebd39d61d86be636fa74766dd2eb31b753635c4a31bcce22a5980cbe33caaaffecfd954dbaddc45e6bba031d74c3e94bf35c585f3896d2b0fb946eeb69cbece2b70329155244aa5fd1aa8f0a8083b231acc8ef8c692f76dc1afa7064d293886b9a9283de376aa8bff712cd4e36bc25542e9b1d5e609afafd554117bac3ee52cc1dfec9c323c4914094b9595252ac56cd8530ecb366fec354d1083d07af14dfb769349531ac56d7afb22ddcf10920894b1390bddaf66f183a95bacb35562ff60904f63a421f4b66cc65a89348a3f463938decabfb228966a35952efb9dbfe6f47)
(br 30
(pk 7 21 0xfcec983f39aed029483b29bdbac24d1cf8a82c66eb2997c17c664f07687c82bb7592c1c1ce4f6e4702df3fb92602f25d1f87c8e34f3e524e1ae6adb2cc7b531fde7c5df9e762c3f42156f14c66a58e4e66dc73bff73891cb3ed003a7bb9862a39bf230f7ee1397c8fb423138bc541dfef44466a4711d2ebb819496635076db9d1ef4e17f1782e3)
(pk 9 25 0x3dae9c90c138b076532ce4f194ebfaf3ae8256dca07bcae81e730621757f9e71cdaf88f17a0b3e6bf0405ebd5436422f9735ede1ad543ed39350400c9d940162dc4934767bafc2dd621aeb791497c11cd772a5f8a85f79e7c6a15c16c68e25e4c246b91daedfd1cc4e2f7591d77dbba757287cd3cad8f2a95179eea6db163524af160f73615790b07ffd13d089e3a1ebb076070e55791a83de88be9e0635977f4714b81a7cbcf2de13dc52fbe4d2e93c1edf47132934e24e973985f2326ddcf71cc7bf9aa6b6988f862f3045ee20260bdc8ebbed9ee7ba3a28931cc969f5ffb9bd772388e8af32a0fc4e875d82c2fa37937b7c9f7cc1d82ffb8309f6cf2b32389ed0c5d5238d7358d69af6d31354dc6450058b12db0d5db4d9910527bb59a66887a3287526662724dc43306cd89efef75116b99a96df006ee6df9dde25e5eec3bc5bebf0e3517ff771b0464737b076bb92d4d89c7b2e9fd771edc48bda6e6f17cf74f90ae8cb7c03fe3fe2dd7b70f7b7169cb1eff1e64c7341577745e698b4eb7e6f36eee118be3f65f93fb987e29831eb7c2e739fb8473ee09af48f14c6cae77511ddc7ba7b6f18c17d1b354da31acc693b7daeb71a5)))))
(br 160
(pk 4 8 0x9e277ba9b147b4d3b3badf5)
(br 70
(pk 8 30 0xf47afdb4cb4b3359c307654998c4e49a329b2180893a6da2510547adba99fe36f12a9d128b78ce37b3ddc64a58dc85e5d7f0581afe0a2324c9717e65d12efde272c7926fe4f3707291f26c3539fe29729a07a8666551285de6e5155ff19c916eed38f3263317856ec2f95954cf79c4f48f6fafc6e423ea3d065fa59a7bb97554552b5d90d7fb70a8d8421eaabf2f92b0d96ebc3fd1a196e35c36a6c020f4ffae76b27f24fdfee7bb887f8f74ebb8a2270617dbe715324c754e71a13449e6e298960efc5fa9793f8a8cf732e257881a565dffc0f9717def1d79aec37a5229fc0c0fdf799db9a666dc0c53f68d891e974324c9613ef9dbe61b2d08726c586db737951ec2a61a5c9b91233494f6aadbb7f16f7eb)
(br 184
(pk 5 15 0x5be2dbb4ef72282c8455e4fabb75eaa975d2393)
(br 224
(pk 6 24 0x464b92e3b2f2624a40c963a0ed442b118dc141e36fdab19052f6f9be5afee4ef4fa17e694dc5d6fa897bbaab3612491effbc59aff31449f78da77b)
(br 30
(pk 7 24 0xc5ba56ac17baea5dda49bdc35f4ea417fdd86db7f44e2892df52cc9372e30d752547ad6ab73fc742f8fcdfb70d64bedb80faeb007dfe93c5faf169dff25fbabe06db6b253144b37183b1ae3d93bfa17fc9ca1dd6e234ef662f6f542d0bf2fe703fc1bb9ee62dc625a77f9cbce1d25bfd55c672f3ebc5afb83b5ddda598a23de9ca4d7f1a7a3)
(br 62
(pk 7 17 0x505b657f8dd60da56bc2fb8a7d4c6719bdb70ec2d7b36daf52ed5dc3de72bbbd8b5f8c5eed6b28c14c48cfc5a31abe43394c6d653eaee8a62db71530d8b1242aa45a6c1298d3e9c41dbb5777f45e52297b87)
(br 68
(pk 3 2 0x1dffcbbda3)
(br 163
(pk 6 21 0x499d199fdece92e30ec14163dff58b06f6e1073beee3151aec5c38cd3a4f718a89cb4843be4dbbb6eced6f1bd9a934b01e5f2d775b7c4777)
(pk 9 28 0x9e2ad78a2d3b8c1d78a7daff783c661d9943bd8b37819a54bc99743f36795d85deccd8af9cbe13e4d2d6adf0ba4b0d967fe5f23db93bc460b210fc4a974ad78aaac9d444a6b8f5290300c764d4cd7e9fdc39d7e2c5ae1f608a2e36fc385f01e73516dc9376bfe4d7643cd818e92d6a18af6e532ffb8d714dedca8bf7313270ef3b4b5cdee32c6df7136e930d91c7d03ae9152976d47dc96e33fa0d9da5a9e79cbc93ff2cc8ad3b8ca6b52f85fdb9ee7bb6f51873ce5ae7b9ea25c7d1fe2f2f91366d11e4ab543ccb479fe935ea44d1f4940d8ff6ef2cd87466f21b7a3de6a27f1b7a8c3c9bd87b2fdd9b74b16b90ad5bf7789eed253785f25dda1eff1738de54e6eb6c96b56dd77b7c9213ebda36b22e68c62894db6e35362a45259c4931d09e1e3a3316d1e768ee4a7697c93bb2a2de178e85c54de3779efcff3f9bce3b70f726422d73fdde16a5ad7dcdba8f1f8bf17c8ddb51292cc54a62d7145c64562c6cf38ec15bf9a07a8f3d92a0ab56dfac033d85c74e2877ed318edff0d85de29f57eb30f6dfed789c65f05d628b6d549fd38a915c777))))))))))
(pk 0 0 0x0))))))
(br 182
(br 153
(br 145
(pk 9 31 0xfe8ebbfa78bc623a0f2d2c901cebb4cf84925f4f8073713cc89f2679809d78c7743d7ea3fdab7c3d76e24c24e9b916ae8de2c7f12c3d40ec7aee3167e060ec157123a14653bdee35eb88cbee472731730d736299b9d72d14c75d3bdcdd6da7c53371cfcc2a37db8550b7c712fed05f40a463ad3bdde7317b212af92446a619370be9edf03b168cb9424fe531b239dae369d5f72848d55cc939857edbb85f78b17dd4987ef39fc6e3994fcd9c2b9ce2cffd6109b252719694137ba3a3987ece06f86ceb786cfca6af91a82fa9c23239a4c3ed34dcce745565ddbbcebb1783ae3ee6e9095c753c2d9f1c77d6a69b1ee342a82f10ee524d6dc84aeab688d8ba363fe1aa90ad5e75d87ec796ca87ba15a21f720f1b5dabe576f8dc48afca34dfd2c07bfb7d6a2debcd)
(br 173
(pk 7 26 0x1497494e22f3f448648f1921aee8805e2f7b6e4f192383ba9c456e68d592d4d93f86e30b4f38e73e4f21aaca93440b74969587ea6c1da7d01bf9b9e787fc90b59d0a549a375705bdea2a5bca0a969194bcf728f887c31bec891ef708ba4b5d6033314e86618fb656cc3316b495317ee6c6ae0df28c5e1d5db)
(pk 9 28 0x72aa8e42d2ef344fd9c377f038b576e97bd9f8cf218f4c5c3a7d4f8ad7852aef8cc66b94f13f9427b91b8b577d589f2d2255db8c87bbb4d4a4059264acda6d3b6c59a9b7c215db1b8e74d4c7f19e7213f474dbe7bd51fea38b192ac28ed2de5f13dc3903b7c0dd7428b4e118e69662479e44c58379a7f1ff3f4289a66542a5dcdaa06db98b215b7cd19be1127ac995f550ecb671302735ca1dea2c904e2c6e2d1cd5151d1648e9511f92c2451063955430ceee27d0b313da6dd9a0c7a87c8c7626e3231e2c70b37e164e9a984f72abe21274e78ab9340a5c89c769f047a61558a7a6310a6965a29c290de2e91a8a7655a413415569c8833e8b91cd5f589aa9da169882576a3267684ef73a6aacdd460e34d4f7c463ed18417d455f4f9a872bba899c5a9592d7493ee23189316b6f3c0d5575ee1d69eb518bce06bbbccf51d63ea27d736f0fa76a3b0eb4d51048c9ef8b29032695efb2cb7734325aedb9f53993ebdd62b0328e68c64914c61db46045a6e64c2ad33164a7cc596b446eed29baa27dd31278faafdacdc6a7)))
(br 161
(br 104
(pk 8 24 0x2d39282d169c9af729d3bfc4ce7d55ce5038be8073b4c54dee6712a08d45ba68c913cad397de2633b94be378e79ffedbaede6ab00f2633ccffb448d55c35aa8c01c734b0d8cbfd54b5c9f3feecae5d827e3d6ae926b903977fe39354604f9df6a268afb10a25ee8d18c12aedb872e555931c8fce2b5199f3dce662efbb619e7289557fef954570cc33db769c675b1b9b6e326dc6cdfff16b8e99f1d9344b4e09f734fc5188393f7fd444b6b688789f39f1eb82d429c664d314f8e1dc48c518d4ab5b06d9dd73feab44504b50e1b192a78b58ebb9e50b18ed19c430dce992c2c4fd13c48c163a675df29acabbe19adacc2d2d8caef78bae0b3880fffaad1618a9d5ca169ff54542b0eb56dc365b79e7cd155671fc4624a45aae3c41e67d5a1)
(pk 8 29 0x2aa1019e638ec48c864789335521a301eacc65efe3f8866d6750069b14ab8755318b448eaa3e2178957c77124c8c866a1990a8edefb61f5b2c9ab20fedc29298083353f1befb41979d8ed3c4fdf12c610d8c7624e42e8716c9926fe3c7faedc46b531dd440fdf0d9fd26073c4ae54518fc932324eec96df01ccc4f598e472aecf8b0b4e50eb5759d06dd0892df8e789269f3e78b9057c47e3ab5eb8a61ac9aed3bd0ae569c04648e2f2687fe229a304abb8cf7db13d66db8e9ee570d966d65b775f160fda8f316e2c2580cf9ee86846b263b0142ac9b6df49998338b29877fb00f12dc99aac1ebfbf6dbf690dd70e3e7a279e195ced1f1d0b0866b1cc3f05d50ce7cd1258adf44f85a8625fe2896572f778f8ee32b8ae3ea7))
(br 169
(pk 7 21 0xc5918e6855f48c6d669b388c7548dbed56b8fe0c6b958a6663fc1f5362d182c75f081a9b11cef4acacfb86ca628e8923ca43e0b213599cbfd31769f39460b5fb4fdcd142aec621f63d8ec657ed3291987e68bfe5eb91d86f11a8254e75)
(br 163
(br 141
(pk 6 20 0xfb51bdde786799ccdb775c754db8d540fc580b526f539a69e0d8cd5c33a34314ca7fd9921ba7f2839a7b16be8ebcf6c07999081afd51595ca2a9f55aedfe19bfc6dd7cd)
(br 179
(pk 6 18 0xcd0ee3369c86af8028571590c11ebf0d808a295fba31a663e63dd8b05e69eff0abed399a51f1d4d966db32518d1afb2318088eca0b7be9a9b6dafa958dc86a653b0dd7)
(pk 9 26 0x3160efb68d8f0b9bc861f99b7e11823bf4f0cfdf6492473278b3f8e65940d989bfc6c96d804623233d8b531f468c6a6d0abee6fd48500be143803b6c01d1bcf4af1d9bf4cad743a9a9b23afbda0378b0c54d1bace592436dbf6b31b676a5a6157d3c6425b927e49b16862be9e53ef3a4bc875bc03f59997e279fd7679cfa3379b9a601db79a1dde7a9b295f46e1614c6c2491f1a154db166fc9afb9a36d1e4b59fa9b6fe124611b6a41476e154dafbda6fa77cc2053d34f79ab9a56dae0ec5171afa8d92c5acc72de3f9b85ffc2985b8ece4ae675e790f4ca4cd3323afa1b67011e3babed3b4508169899f341fa980e66bfc6624b9047b6c9fc58a6860f947dc4301c74a437d729d862780e937bc86d30f9c8e42cc42b77fb4f1d9db7e1f0f0be86fe067fd08b4e4ded30f989778b89e72b2b4dfe2a33c3e9f00e86662cd9f8ccf2e4de3fdf98ec7e6703c0e17399d6219bd7e7fa90bb0efbbe396187c83a197f3e1f9d1fe69968787e8719e9324e7c539d01efee407eb9ee699094e6edd5)))
(br 180
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 184
(pk 0 0 0x0)
(br 156
(br 104
(pk 8 24 0xe4161748437fed65439aa557f2994afaafba420537ba72476aab6bbd6adf0d80fe916ad5d73a81b1194c7a59ca55f1ab65696cee8cf8f1cb87d447a7cabb70616ab8c31bb8db2bb17a57742c961e3b23eaaa4a7d5f2bba4364b6dd08e30db976836eb9a92d56c7ad5760396ca96917cea520af5ea24633518aec745bdb80fd77e03655560b1adf8eaeb8301ca47f0f1fea8bc67ad466df21f1)
(pk 9 31 0xbaebbf74d52a85d0accea2ad3bdcbbac8bc0741d07d1bc35bf01dc6d95defaad430be175e8f2490dbe1f895bfd3e4c376b2e861872907f633b7d27b1e2c02398e49f398cf262d290b526eac30e75407be16a101cba03537f4dc0343fe2f43843fed8ce13f9cbea310c64dbe87378bcad714fc57783d5fcac071700c5d7e0b37bc46e57db8d303bf05b0d2b216ddfe8717f8e0b987550c1a4dfa98762fb7e5ddd56c4f2cc5eff29166b6be90cbfda3aef842e06288eabe81d54b34ef11cd45bdbed1d108e57adf80e5d436fbc4bf28849184a373936c87ef25f979d75b0bfb5ccf8b3c700e37c5b58ea2fd4cabe14ef2cc5169dc6db219ac755418716daffbf30de08ca6f4fb4db6c5fc562b2d9591fce73f3ccebac6e2d96b1d824e2c62e9bf71cc5ef1c75bf54c59acd1e1d82c7c2aaa5b058e60133))
(pk 0 0 0x0)))))))))
(br 198
(br 62
(br 104
(pk 9 31 0x17148b42c344038b33c9bccbd49d7d24d34e24f934b7463165b73862321d6c3cd107ef8555c4b2d81fb9ff03e524a83c751772aab441752164417438316e462d256be70a15e7ba42775728b5fe37551051fed9555f2aabe3f0f0e830547ee47f8fca274a99705b0f22970e8b83eea5eaae065562cf9782ee416c362af54bbaeaa39ab5d80edf5a8e5fc5a1ce1e154b1ed48f65ee21ecea33a9a7ca3764a7efc7f1696cc5b90793e0c273a2debe007c47dd232c331e5b8a875c8e52efcc36d87726962b2746df0afda592c3bf78abde8b617058bd723d656d867950ab96f16c7f1733aac740c077f86d7e376b0b2c2c983cf38cf4d5f619542c33fe85aa42a96bd088452ee55f4fa325c96f139288934bd94e217a30611e982d5f1b3fc9657df06c2b2f7e6f86783dda2f6892d0e2a0de20b3aaca38b96f0cc7130c89563da6976f88d5d23c06d7af)
(br 74
(pk 9 24 0x7549959711d7db9c4f3a51e2d860fd2e9a171194162dd2677a2e6316450146cc9a2f29b4aaabe2a176e76b237c8d947cd1564972303202b5926b0db36e7749d489afb7e571d43322aa95858dcee95f54fcae28bf62fad37e34a1c661de7581b935dbb6d28701713162db8b59d6348e6eb8c96317c4bed51ed9a389cd9b1652273955cfdd7d86114d3597e8e27e29e23e2bb881f710e6e42c5ff5830af2e4b08ecab6d162cd651c1fd5219accc3b09dbe11b1e0216c98bec58710108a37288f291788faccc0fe564b6885bbfe216df85a4b3cee473269e3915e5d860b25af4aa8cb293a479af5e391345c2fad818aabe6fcbbb4d646ba4c2fa3bf17e46ed4f219015690316fe2df137a4af7a4adac160fc1c911796d512b819ac7e972fb7c478b00abedb16dc5da6655833758ff1e63f7dca23f79ef4f3de1607e66542d4b8edf8bb271735c1c13d948c95e984f2e373892b393885afc93f1c4f5977cd7af047c47546065e9511a6abe433585c16bf1f53)
(pk 8 28 0x179194955a4dbe4fd948949a77ab25860585da6c303f1c01e56d9656b02c1f9561b46a8675f073720f1ce2931ecc0c5ba195dc44295c5f2229dfb942eafaad4905f27ecac566c8afc2eafaa81d1599b37a387a98a023e13d4cdfd78195d8a7f829be6bd3c66cdb16f7b409ee48bac028ca47254c765aff0b8e56a370d9ad868e36c92b571032fc7aa1dbc4695ebc37879d792871bbfc448cf3435a5b3df2d22a1f932fdd6fe1af599c5bc91e727527af464d992db69f009116c3bb67651a45526b499e2c11e2daf2195d690eef150416d9b8c5f92708e123fb20a0ca482bb17cf52718a062f27a9b315c8a77ed11736d95c4e93ed97)))
(br 52
(br 38
(pk 7 20 0x389ec61e6f18ace58a9309e2f751d7b4742bba913d40c2aa67b788f696b5304ff26033ae257f946bc2ea9dabae43b9a7bfaaa838d22d17df947801df875abdc92828f7d667eb8f607a0f829319efc3bcbf2ffb58285013afd679a4d6ae466cd97f545bc523bd0b1bdf9)
(pk 9 31 0xf3a2a4fcd37bb43f5ea7b3cc4994dca75bb9a1fa0b7e57f445333c535709c7c93430bee205f357ac314b5e0125c774d8675ba2b2f6f258dc8530f95c4eac9a4ed24f34f6bb7979d9fb0d8a44388314cf72dba1f394bbc889b8863ab92d934cd1bde8f3d94b1bdb0c24f92b217358f7547244e3319da2f11334ebf827b5e5a0f9d34e00adc165febc7a95dc9be47cced1c7e6a6aa3f6281f9d151b9ac8297e08ee60fdaf3ae267987bfae55ebc444dfaa57f0d3e5f55c1fab2077043e4bdf5ac1d8b0e07101f31151e872b274964162a634ba0e03f760f6c997e0b42d69a7dfbfa2a82f1b0d3186bfb8f662b4c4d1f4bf24ad4b0c3a4cd62f115562bb4ce5feb81e5b390b92f89aac3bdb5c5f2fcf50fd80a2d70f58238db9aa86b99c048c3b517b5a969cd37b36248f7e4b1f5954bbd79652ed597258c5a8f68747a35c4493349a6ae2366aa959273ce199a2d6f334926b3304fcd1d2d9bc2e2266b65a64b37b1eafabb399afedb21ad466bce011b86e66b967e3a2e66b930e8fc96f2ebb38cee926e29f75a1c691ea5d179fc5cc6e8387ec5c166c2b))
(br 78
(br 220
(br 104
(pk 8 25 0xdaf74f179f85c367f26a795c152bb9712fe7cbdf8ac0d867883d74b6ce5eef9ac752f54b94dcf15985a712f055c586e52cc5ffefe9beafb0da65facdcacfc2eaab2bfc6797a06e57d3af58bdd938bac3e6b3ae08e5654acae9f3c7fce24b5e954b71b937a4f11b2ff0c6706afbfa39eb13fc725cba570452d62fd7829cff883cae44eb1fd2b5a837f5af552fd34b53735e5b7f8197a0a750a8d8565c976bc0d5436a4d622e50b)
(pk 9 34 0x710e874afe9aa806fca8b8b92be6b551fbdcce37178e48816f7a7582b91b88bdf16c56f87239ba5b3585d548982d2f0547d13cdc72e2189802829da44752fe607f0535e08970daeaee0a6735aabe138973930b7bd57c11ed126b940dc9c52e8fa994546f7e0b7894c53e379849e2c45ef73b045e3058b42bdda6f6aa07055f4cf47847632ecf397608bc8ffe3fc177486224b62bde1b01de75fb163a9f0f6e9bac53fca65c862213ce888d85444ce16e403ff1792c7437bfaf2e9ecc89e1af729ef6ff0e78ce2a6caebe81aa3827b9b89e44aa51fefda17c3b6c62f193d40bfdb262dd3ebf1df30761f1ef510ac7ba3db187e2a9d0af68bcdf224f5f4ae2fe4111324c5f7ef3c5853a3f8c7a83f8271b6317ccef762dc464b479b90377a2d0b9d4f32216d537c7e44c471126a78360c4f6febdecb31340f042e64f2bad51f489b7dc4ffc5eb))
(pk 8 32 0xaaf7127e213df81ba4ac8861ddeb0d8a7baca44ae4ac2c4c77a4bab9c143f826b183e2348ca3962b35e01d501139af0eccd2e613f4dfbcf2bf823914b4c7b83afdea82df7f85f16018bd31b141ddfd3657c56fa5947c270bb051c2fdfef42a1f4c6d357dc6f7bd3f91363c65d627bf536beb91fd1dbe1b7f85f0cc360ab83f5e8a87dd261e0b59032bafbe22911f5ed635ea42c57ef5265716e4ebe805b9cdcf820b0f9af9452d134c16d19321b0cae47240109d4c54f1aa00831241d99dd6e275))
(br 104
(pk 9 25 0x15455d79689c54fe293707e0b970b45b8334586e6f4157161a8252d3b7cb31381fbf2d3782c6c1b9cebdd4d780fd66b1a6e454164423d7aa8bc3ee900d7a770c44063b95682556bdd2ff1178951570efa550b0aba5415f54844b7e30b8ffd7b580f9724c5b4c3ee913afa330d9ad41715561a052d9ada73ab5e15276f9af598bcbd37758ce9047538f8957fdca17af82cea94bdc8ad7d3aabe1f6183b1795f4d7885da23278912fa16748e3af2e83345357d3a8bca6fc11076e51b97661c6fcdaee422165f4abcf3662e159718bbfbd2ff2473b2e53592e8d5c11723acbb0c3a7208f1557c6e52164b9981752bed525cbc710cc2d6c739f92e2f15ca8308e2c01cb466eb7f96c71722f0bb169a4b9cae87757c665b036194b16b330cb77c2eb1795da2ba068c57595bcd90efca116b1fe7f85a565297ba48f113d8cd5f7897a80c2c45c856825de18745e52b31d586c58d8e4dfd6058c968555c3a2f077a88895d180775af5e5d6887277c586bb3f8c97682f383cd7ba5188f7caf7b69)
(br 156
(pk 7 21 0x1839bc96317e9040f0dfbdecdc875c82db185c5f67ef1de7465ba0f7482c5df8d844e78cc5b6622e37682c02490f083f0f0c9902bfb3f7249a59636c61cccf075ec6c6901c6116cbcaa07be00e49eb0d10bc76058313948e95e5ced5d6f018a87ed995c3e0aecf1676a78e86113968b089c03da6f798d239b0c7430b158bff)
(br 74
(pk 8 24 0xf38b64b96aeb5e16cfc221e0b5d5fc19adb598b7a0e63ad331947e57c3e5c95b8ef495bfbdcaa43220ad18e52d4b3cc663a4f0665af1f5e1f35f74bd67eb66b619fcd7a983fd9816d9ab2077de9395c464c23d7bc889ad8a47c585ed7a5c2d4b7296e6b6c87e3a1df325fc87cb64b84b972d7295c53930fa7934f28ed98adf8162bf265a3617097f1c552b0fc677d4140f0b7b98a4475c597f7a0782273ed69b1940791e9006f40111f771873f9d192c751b8cf7f9291519bc3e92fa62f5daf86a3df0b739542db33dde20bb09547cd34d08ad4c3245cb265d8e61e1f3b16bd7f4bf7687b3f595ee1f92d1dc9be06432b8a93c36112d62aedaf39eb)
(pk 9 28 0xaed9b7c3bb5e471ffee83b1e036ff9078b4dfeb2781e5e1f2d88d5166bf68b4deeaf95c3e4b11525f953fc5cd9a686faa4d57c542e061b5fb583adf4c56bd4df42ed8c5dc5829a3e661aae6c33cbc3246d2788789375432cd7eb0974f1f6ba312c73a6c7b90c8d8ede21f536348ba721f27a97ba4c3d9f9e3e887f54aa2a0b0f86d2b5b8a88d357c955af066bebf9253012b98af70c911382f97aa37a3846470c17a32385f44287d3f7a202c3789bdc9513dff6b0a82f3ca4644ffe372d25baf0a92e726fc7557e2603ee48ecc6bd49183cde7f2daa83b5f86c9a471bb5f68179ce3b00557c49a0f91ed364181f4729ecdd657e50c30b7737ef3190da8203da6487637629ee223753f1d46471395cc369a56f307d1b1ef396c6919e2dd77a3cc5a071795c54348aeeb7e19ad9bffe324b1cf2934068cbf170c91316f461)))))))
(br 186
(pk 0 0 0x0)
(br 206
(br 78
(br 153
(pk 9 24 0x238ab34c37496e47c10a939fd4124cb5be01f8ad4e6a9b715bf0b4bc2df0d096509214ac8171dba59f9775e1f8a72f37177a715eb0b7557edb833dd4b942dcfc2fc1247b643f3729c5254552d432fcbf5b16f586f564fb04a62274032df10b55cbbaf07478ac7d6519d7f54e9d3bab51ffc4865380d86a4bfeb0fc45c92669df95daf138b3a4d3b0a827f79ec7bde4ae516888b72ad7923c24846cc3151179e1f3056ee529c9f4263b4a218c6d784e248672ef82924e39c311570a72bacaf75fb9749e2eb43bde5cc15b6bc8714b09cad3c5ad201373ab9afc661908dc72d790e68445f540ec9c3baeed39554e291d0b98832e1d092bf66edce4d9c317e0866b95b8d8bf376188ab97aa5dca06571d2d7c2138494f12304854eaa789113aa2bb8fc41cbf77337089691ca5af61a7c435436628914e7f73da168977fd6b3)
(br 165
(pk 8 20 0x2dfdd414acae1f69b0d6514e5b35b0caef757d2b17c2c2d7b299c8f7bf0dd361e85c0b42a46df16b28930fccb28f97ea093893c5acc0b7be09820b2cf44db9ac2ebf958cdf72ccf61f6182c4e37fcd775a8ce5f149ea1fd84520b53316d32cfe12fc3fabd65954e0be16f741cd1c59497830c1ba42bb43edc362d395f9be0f66f58840cbf3f14e03595d29743a90e30bffdb81fffb455cec5ac295a7ce45b8214dd430dfc1975f8e7392790facff16978dfdb8debc53986ab9f91)
(pk 9 30 0x1e22189c9e1fab29f17f4d32f9e2d678e6a562f04ad9262e16513261b2a0de18a678e2d7d359e2b716f9f915de53c523cdf471ec3922b095d2b5d10d74ae5bcb876ca09c308b5f291cb18583ac9e5d0ebbca0c3f15d2e09eb769dae42de5cddee2be2c076e9971ba7d6acd3f8187d8bf1156191efc0aec5d5966b286c49c9e3da5b0ba5c62f96c22ae923bb996110c2e6bf15950e475d1ee5cbe5b8187fe787f226b0fbdc0c8e125757d083c09d4b0c3e1fbad2b1790e725bbac3f5d498bd85d221e2cc5ad9ac5b9d3e2d389c885054f2e5b90c2d229592f74d6eb598745b93dbedba4da6f652e515283dad383b13df85222a763b3587deea92f8401a6c2c2dfc4e73462878b46edf31e3f0b6fc542d7b0b4fe7408feb1fdc93e8626a863b31ddd019c567bd7cf7422fff7bc252b37c539d190fcb421baf60b4bb616c9d8731657d48adf877ac6ca1b3489bad8f27b1659a56971131fe23ddf9260dcd571ebcd9193674c6e58da21d4721079ca538379ec36bcd7fb95d8bc1)))
(br 210
(pk 9 24 0x331b876bd2bb9149504025ba8f79edce435ebdc88446cf2bdd791cbd5644e72b5833525716c23265dc4a5c735f4bbd1edba31aeeabe5dd1c1bdddbec58b6f54e2f8f72b97de71bafa331e13dbfaf3358251e699a58cf2c5b4d7d5dc36a71fdf1e0eaf867e7af4bb87864f3f17c2e944f129bc424b8b0b97ae52c24ff82cffcd2f4962f8fc972df9cd796fe4c585dfd35c53c980493669c83b2ee58d265dcd0fdb7216bc41d26a713bde5d7b6514ecd05808492f85a738b08aba30488a6119e2f33f394a1f12dec865757ccdbd1ca914eaf8085ff23a6f541c5f2853fd62c952646176b0acbd1ca31686c6eaf8b6941bdddfe72c5a4cf3464aa76685c5f0f16c8c33168bd24cb8e70dd6c2d2e640aba5b3488c57bd1054e314138b24d1e1d35c39950554ed6112b84f286c5b0925735b9489aeb1e2a27e2e623828d239a9cd7978b327ff15face5358b85f37afc2e0172b90f095e4c5243e79ca4611571cde824b9aca5ed7c334a25a3c5b151bddcd31)
(br 222
(br 54
(pk 9 27 0x10954cc86bf17a5c973c8bea9ac283ffe3ad9e44894dc2f499ce4716539cc7f8e1ddb216c24cdadcaa478f54afe2a70192948b8020352976993d746c1a6a92c2e97f3c2507d05fc1f9296e57223f6225354ae13d4a50fdc8db8bda2a7091172847a5a6019cea54560fff66b3e78be2746198f1535f1482c19cba44a4206f730913a1a9b2b8947e2f8539ad867314e696dc29539b918cbcbf14e6f2ea6cae2ff912866a4887614f74e445e7b7cae29330d8bef408f03c353b666b5f8015224aae4aee5018b8a46c732e7f0e7db89488e4a57d4f14e3ca9fc767e226ea2b2a9293894a7a425139ac4aa54e2f91c1985d55fa9b2b87629ef4bef9eac8a55f959af1d3756557ca772bc4846fd3527f1ccff2f5e955075b0fc2e5e8d8cd76239a236bc73e48614e1b9dd2d9555f6892c2418aa03a6035d57d7ed797839aedf65c53ca33631de99b4da5611572d)
(pk 9 23 0x4f0a43ee8e407d1cedb88ffcffc3256ae1bd04f1c88de2e55eb63c321e14a6b235d3963ccc629f5bb2f85c2faaa7888058f3af6e0934856f30181ef27436bd210ff4fdbaf5d2784f1e194ff2a87929106dfc3ae52dc9e2e0887948a6f4d7e2297f86d772eedc062f8f02b231d8491e0563622bd79cfe15d61ff3f8f1d29b82b0f0a1891f74a8de8a46e4c411297a4a44a574b4363f7c989e4b461fbfabd01be27278a7f727fae90dfd5dde7030fcae5d1ba4c3c525a19117262b30c742ef39752c25a5ff57c5a22575e83cbcf39fd3ce695e99873ec64b87a0a0f099990c4de19d52d2f4dc461d18e28cdd18b7424645ce14dd37db8457467fb37c1e4abd27799254e15ffcdebd1cb0caedf1394e0b2d919d2f4b43d7b8a4f313979dfe465d1885bbebb79ef537f64d7856395b9feb6a4bd29421bbf97a367fbcebbe506c3a5a446f3f88b5873044b7455f619bcd632ff79cb6bb330cafde75eaec515d6c84a1eb67f112f3cfd63917cd))
(br 246
(pk 9 30 0x667219396dd3c0c5ccc5395ea8fba1763c0fa35ddf1a46dd47b143f1cffc399684666de1e19330d23c6e1f57c43b092f748e19de8e539d28f1cae8c1ea3c39f15085c4f72a72eaca34b7e9b5f8aa13fe6f2d85cd7848be3a7385e5a1b5ebce0799874cf2f43ee5250972eb37c94f1724439c457aaf9a2dc66a6c8e23d7a194d735e4a1f35e5f4c3ba515cbbf6330e687ee9580cbc5b225f6b0bca51a6947cc33cebdc8443b461efaf097ec08fcd0f92f2b4668978b74a2a1991dbae819bcb62d218bc3e17e9bdc5444072b12bcd23cf2cd55331ee95ac2e1ba0a9c34c1a50bb0cd7d52b20ec6bc51033dbcd0ca03cd619e21db1518915f842ad052a5de2722a5048bcf2e2bbef28240db7334e5613dbc88bdcc56c5697076e52b2865b2abe15470663755a0bcf23abe1b212def4d12a2a71cef3f7393094c29afd6e35c1bc41dabe1f72d363ca35f8bda2c30babe061b729ac55b357ed)
(br 54
(pk 9 21 0xa927eec2191611dd0d7af30339cb72efac8877d95d7d4ca504a4452656518dee2728aa85cb8884a9536a0812ee6275383e195222bf379ce29115fa5c27c70868f6e35aa83cbc7b112384c3295565bd1ed5c1388affcacaaababde50ec2abb1c97a6eee609fd86c47fecfc47af3582f78afb61233307f94031297536aa57415ca7f6ddbef329b292372af4af74e71074655f2722f11789adcaf32380b5d39aae5be9e55fc7026a888aaf57e1f6995d7d92ec7a195f0afad33929229d1c3316ee50ca4368a94f011cae8b96517d539ce270f96e57748a412c37b1387dd223bf2b8a56fe439e0e19e72272b86f45a678e441efb85d28be5d87e5dafd746413be25a09aeca030b96ce4a489e0352bf3d8bc5446a8e5fe5f1745b277a40a29721233c32fe2983974bc425f5d88af4665535e9e29233c5f49af444ae5a1b0fcd)
(pk 7 24 0xa881d8433092ae06dba5d747317da9f1e27461b2fabbf085d4d840b75261bc5d1e324f5d0055e902923d7b47879b71f824a3d645d198797c5e33c55ca3995c16dd9379c48f239a1387c3999a18014735dbde3313ffc4909fff075dc361f85e678494b14fe42e946dc8c5a015d92c3facbd24792aecaef12f5d354164b7bdc8de1a7fd7e37729cbacd7))))))
(br 145
(pk 9 27 0x12ec763aab12831d6be4d0784f7a66e2c57ad75da69891d4d33fb7bd63f9481a51b3a7749a0b34ca894544862ce62c554d92c16752dceb91a2ebaf0529eea3972f5b169f079d6723f8305a525fb43e27d48912eb7259d0974cbcf72d8184de968324a75e3b01890fad8b4bd4f1289c3e13778ea72abfa72e3b9baf3f13f5e293a82cafafbda83a5c3087dcace55aec967f5af89b82796bad6a9f7989e4b5dde6eb5b17bde3a2a172ea4d9ae45eb07fe9883775a7819c8e8a87b97a9eb725723714793bdc0c0244fadec4fbad3c0d6a7f391d158fa12f5bdc5ffe99ced2d0abafeae13ac587aeee93798a9d6e4958eba6093f7baeb3a0ca5e38eb8260ab83f2dc2dec4f2d3dc1f8b153947d6bfac160171b5917cb08040f0475ba2593f4e71abafa07cf9af931cf9e68a93c4d83da15c1ed967fd657cbef35f53e4aba5e2c382526f691d67a9d603aeadde6931d62c9593c7e0ec98dc5afefb9d65e67185c4755d269c45f178eb5e2aab6b)
(br 187
(pk 7 18 0x14bda9b2cca70fcb719094b83ce96c9a6b6bcb301dca53bb46427124b5f5d6cbfa674151f43ef7709da7b0dbaca41dda42294eddb87a126b5a97cc765b997c2f832bbc4f1e5358487ea08ea4ad7d7cf1339a5d8f7e72d9e39115f712f1ec2ea45721b44441e93dbad4a72d252b29b706e557ce73436e0f4529a273af0947e64292b289048e3fed7b5824b63f07)
(pk 9 23 0xa42ae238e2c1849d0ad3847940c245af53876ac08227f6a9558bee110ba671750579448ba1716935dcc17afa0e62030ae9b943e27bd0a8bdd15b0fc74bd12ab16eec2e23b7bd54fbe69ebe95bcf1412bf2cfa17df5d2112925ea9b110bb4569b28112de50308951c890b937160c44ff97a88a56e3139c2ff092f8815bfca0653ba4547c29ef5c6b70a449b857dc9314896b0aebca098b06571ec9dc4226f8541de80e62d4eed0f9ac7e3907ca9c21d9735bfc624d6bdd7c493156dd0ef75a5a257cddc657da21d064d17b89a637e50f8b6d649807a23307279ca51d60c362778ba4b0de90cb32538ebc0bae8f4b6c7622b4fabd1d4a73a57f943b80f465c42b8929d44d688e8c80ef4d36bd2d7d61075eb178ecb8e6f4065ab50f80d6c4a595d43e2e6bcac1c2ccb671bd6dc5eeb7f85c54d375310196c95acf138f9e4b928ab5e2570bcf38cfa3fc1)))))))))
(br 155
(br 120
(br 121
(pk 8 31 0xf0f5ef2100eddb6d7819281f8240522657b34647d8cf4ade731e4acae4a06bd54113f19ef3b8dd79336dd1a4bf49b92f579c7e5dd93b4b4c7ae9b41ed979c2d439607bcece13c34cb2dbdfe707818db744fcba5d065379056cb01adedc1d48ee6fd414ac67b39b72ebfa52aed974fe06c7b2ceb869f65d10a792bc8d275e4cdbb3b6d8e6dec9b713ee55097b59f957ae6741f6fbe7b80fb4ae40be467b64fedf69beaa0b8c7dd58d3d14992ae8182daf7284fdb5b2df03f59b7d56d974974166dae757157075da0977a0e27fb5c544af75b25bcd82ddf20f56bad93263c57dd4fa3d2e89a4a6749b65ca8469f238d52f)
(br 156
(br 52
(pk 7 24 0x1b663a2dc6d394d3eb6c3e7b85b73b456e6dcd7338bc51157b70d8b7e96fbcf07a566d16843e9fc2fe90b1b534c1d30357026df25f9018e8a21f7b9a97e306eb1da7422b8a20b595a6f736fc226b4ea9b64d527994891501bdcab74e53e954a8e534958901)
(br 234
(pk 8 30 0x42bf212261acd788d5c659a56c18569c1dd34da6dc0d850b4635b97e3e0ba5cdee4d0c1b21be16e769de4fe2a8e55214ab9089fb8a64257b0615dadb8d4199626c0c6ae3f302647589a31aa2dbb4e6b8f6430379c961f1ae3a10518cba9f56521a0f511efc87bab79def1d1367f2790d517941c9610518c6bedccb3d4eda3cdbaeffd80dc807519309b248031f90afd072faef3909b1c4714c28a449441b179e2c704f19826a5369c555c1f1ee36f39660b0635c9a21f4b6e05fec06e4fd8d40de2ae6d21670fef6099c8a2dbbdd0ac15d2eedfed0264b931486c5ee960934daba74031d66ee86cfe2b2fde683f7bf6e09aef51010a4f33d59b9642db9ecf7ab23996dbe6caea3cbfa88923dec63d82663bcdb7933047790798c57ddc51db)
(pk 8 27 0x1480b4cbb823ab92982b7d46b86babb59dae8536e1a29e5f66b4cb31aa7d155749aca12523eb268621d445f7824369868f66709058e8bc553eeb231d4cba094301098529f821a33c1667115aebc8a8b9d905554107e7d07a86638eaee1504cc17288f791799c85ec0d1253578bf718f949441d0995c24541863abd3194c1f8d25257b34844d935f86963fb8afdce2bfea2ad30a9ae31e1409877216dd5624609ae2aae28ed8f6d136acaf721298d7544afa7)))
(br 171
(br 218
(pk 6 14 0x537ed3a0a32fcbcb2d58aff78a5ef2bb4fc4bf173f9afba6d1482412f1de56e93936cbd4123282ae6d0b9fd75b2c714e36adc04df74a566d47)
(br 226
(pk 8 19 0x3de9edf2bb361ddd255b7fcc95af10c95b617c9b365a1572558fcfd9b7bfb204d4ff7931d157f37c0244c3f6dc56e8456d78bf2c5dae735fcac761697aacfe7965835c9285ba617ec85e3e68c29ef4d35e04e4d56fa87ed31f657068bcaa33a50a2f6d0cb3ef25a62be15be2df6427b4ecd83de2f1cbd7abde9855c57f2cd0eebc2bc296ebede3bf6157978e65a9c913c7c2ee4f77fbf)
(br 234
(pk 9 30 0x21bf2f5953087729cfe72ba4f2154941f1c9a1159511c7c8c936f80ba52b0b42ed90fd56157f6fae9b42a8c7a234317683b724da2ba565e38868cbbb70fd7e68832160e6d3a42b645b950fd2b0ee53ba484fedf5d3691b6e64f74adb021f615edbebf1d21548b7959b294ba8426a9db36cbc31da8273ef0af314a387c18af16f56d915393f87d2b5d0bceccac736eae168e6fb3b55e95aca3edb24ad9c6889fdd1df336895a7af52a28af5e95a2613ca8f86febd5edbbf1296edb2f37e778010c67d254eae71d368032b0efe38941edf1d7f35e424a521dc1edf1d2565ed93387cfe0fdfedc462fb2baf36b6c63a135e2bfdefc5395e9596e63a0e573d07443b8107cc3f6737db2ab35f742e1f97922178e7f1d5d391ccac862106a4f6d9b3276e5fec8e2b2b93495ebd31bdc6bda2a0e48775f6f7326fce5f0e3b3dcd74e21ae84294bbafd1179a2b711ab8a7173defc7babf6c2f0befc7cbada1d0eebc3d17afcb76df98f1f5eba5ba6126bdccba02639fcf3d21ddb69587c2e6d73fb)
(pk 7 20 0x1e2f68b4ce790abc3874feef61cf2fcb0bfe134caf98df53df6e211cf57fecd1099a7173cace75e2f7bbf66bd13369a71f74ab9d746a639297ef1658770fb44d100bdcbdee6fda13cdf0caf247964e9ce44d6d8bb5e6dcc631ee887456552648a58e7babe140ff73a779523))))
(br 186
(pk 8 25 0x19beedbb4c3e421e8280dff53db749ae8e8d21abb81ef22d3923a172c93959e7fa8757fe63cc3cbc0f64d28cb6dc5ed277c2b9f93fa4dbfee3a958919643c12a1fc1f7e59ae9d582f7860c1c4f8569af52f7bcfe9a178ee04e56b2877c84d69b24a8db7cbf12026fc263edbef3e30a8c71b472149a84099ef66e597e692ff04bab31f7ee27b9ab01f82c70905ba41a077e7993cf682abdeecd1ee4d18c4f3ec120babd0857830dee75d05f7c268bb4c25a2945798ff524c165799a74a265b6e63bdd4e04d1c3a57e4a9)
(pk 9 24 0x2f6dd2b1da1492fc16fbe12994e3542ab8e1b292b4a17a30075ccae73826094929d0a66e56da0d9cf123053424a62fafd75a2852364a916501b91e0be2f570bed16d0bc8675258399b0a5f6025789448e791a920e52a704d94a26e74c6545ffb91928e88ea259aeed395cdb91bdc94f736cacc1ab2fc7dcf0b725394d52232539e3555d945f0bcfe3edee433dcb42fa5078e6ac6a17a916f646d95e49921f1490eee90094ef72bca4572973d56b2951b7bf1cf46432bbc7254ac48a8b5a71aab8ae5ecd4ac0206353bcc4d598fb7bb44f7ba43392fd485a2f4a0da56669512e19f40f94e83afdc21dda7151a8e7dc28abd822df250bc6269b43a360b2db64d9bf256bf6cbfa511b4bc17a32dc2e94e44d526c93ee6891779d032363dbeba28b6e022bafce4248652062f2a1f6ba0fe8f19a22d0915d0c5e4d25365cbcece13)))))
(br 160
(br 112
(pk 8 21 0x1f490cea36adce94d3f7e6f78ab6c6d9b7823f658fb032913d6c5a0f41fbe396d15d11b6a8c12b9c9c7a098a26bea8430fd053195cea49ae30ecaa02504dd19f53047e6def8c53bcfe6da7bc72add774bce86556f84c09bfdb679435f64b19f962304dca4b7fbaf7609f04fda336c2c5403e6036d3c9f67471030b67d13a11088c7e7510a969c0b29db3f6dbf31d7945ea0ce5b6962a2765e725b8dcaf85b9d4db4ec93ce09851cbdb01f5c0602460e70fc19b4364e371b7653a9a4bcf1c56c761f96cda7f23551bef8f65279add57c88cdbf2aa373ec6fed8fedfa6c276883ab3ce7d4276de4bf67f0d9d4dbaa39d3cfdb6b9bf)
(br 105
(pk 8 23 0x1d0181a3d3cceb7d76120f49eabb7fe37ce90bd954cf7bc138f558264ee51a98e5780ffdfb324a20f8d7043d87d8f06bb21936f510c35d2013a4ffdfaa2a8342068a2e25a3fc0f5e38952dbde09dd0edff0ad56de49ec0189ff1aef9f63a485f6bc1aa87cc1db7bdbe2ddd28cbd4d41355b1e3f01bddca7186ba4037e2edfb64b6ab7f93d765d3edef0d794063ecc99224bfdb3735e0bffe1a2a815ef19ef38cb658f27b7cff467b1a90c13558d8a70084ed916b6daf522897e9a2a754ac3e3ce690635e73279d467b643ef38fcbb323dd18d97e241faa99b9)
(pk 9 29 0x9e02c8d48f484dfd1559fc7ba0ed7aca7f4ad0b7cb46e688ea4ff6c218fbf76d890fb19b69b63f0376d96add56d93f974fb0f89efc198fb4f2310ff991c4f3ed89c4f43559ec2ed93f8cc6c4f5fc478c97991a65789c597fef396c36aabf06059b6058f68671f3728868c6c3f02c5cabc79b4ff75f7cbf6ddd37c7c7983473a0e322f99d413aaea9337f99c66eba978e5ba610fc3e755fbcec79efca6d67ebad10605b943e6d6fbfdfcbb3ec234f19bdcfe9587eff4b0b496436c86d2b1f61fbcdffaf39466ffaa325b7fe5b8d464efd53fdb4135f9c7a4e9e6436f82f96288cb6c3f7d4db5518bea1a33cf61d7f38dd71b0cffe7f74b5965b05a2288310c75b7e7036ac6f052a81398ecd9a717bf0086d76c12dc63ed8cdfea4bf0bec829bf277f8043fca556db4ee53fd189fab990c3e01027af2d394dcc9127f3aa78eada5d325f834ac123f72069c5b62d36c8c1fe0b1c456036d1cd05a22316edbc9aa3276cc8495)))
(br 180
(br 121
(pk 9 25 0xfe1ac7b7c1e7fcd189ed8244ced5fa05546e8e607c99b3ef14d3c25ba1a2abfcda1e64a0afc7f32ae5dab2ad65bbdb81a3f35e673254dc88bf381e9093f6ebb4ac65b27b19e5b16929bffef78343f1cce72c339ccbb0d3ec03192b0113fe5b558b7ba552ebc416aa8574add777e09b293e9afbff780cf713ca20ffe1f9903199374e5ef63c5f55ab8162cfddd2839b70905dfb4fa25d67ef1007d07f775ebf07edbe3c4b761f176fcfb1cff41fad89e5a397fe0eaba0f904d0fb4a0797d2639d3e3804df1f07b2b1383ede75de5c0a227b710d5880afe312f506b7c158c4cec651cec7b6e069f65b37db77f4f2ac1e81a15075f868be57056f3aa2069ce311ff6e67cdeb0fb5d0f8d52b69cdbe898e1c928fb676484fb911e289ffb75588233bc96b89e15862eb0d24d5d83c640a5d59a0eaad916bacab5d5de6b7de41599abace5d1f8e91ebcb646786301ad97418d3cab5d63cda1a5d7f1fcfb2f)
(br 171
(pk 9 26 0xbbfe1af2831a612cc9f7dde78a2853dc1b443f6573a1955c56f1c1ea693caffe15e50acac0f75e1acadbed35ea5107a2afe1441b47a43e27de908be9f764a6163b032dc3e53b4da29468bcf0aadf24512189c525e398e95855340da6f10f9fccc289343e7f13a56d119e9cff421d2f1fefce93ad0b4c6ae501ebc424ef1d0a432b8f675e4bf65e3ac2f692ae4d06367ef794eba511d29ad15d1ab4ca703fde630e8747b2613ea2147fc3e4334ccc45dd010a22df244f2f139092bf685958bbcb74aff2b8afbee515f4eb29960c4a4e6bd0c3e7bccfc8660f7a45e5b952d3c9087dcad3b2cdb868e71d268a8fb21bdebaffab3f62de919795581a4c3efba437d4d7e59531fe794e2833e96641f5fa279bf10cbb3efb99bd6649989fa6748327d0632dc02334d0f83ee96ca4cd3f74a6889baf271ef6494e855975e4a511d3a23fa6f8e1165a4d7d4645656135afe9d3b9)
(br 176
(pk 9 29 0x1ee4295923de3bcf78aeda705893cddde652279f635632ff8cf3d825290ebc4a25d7e887d7e2f365fe42b63044bd10fa5217f0276e1fcfbfdb4e64792b6382633cf6195b1d68a68d793425a2ce7ff943137ce026f33ec5edb81d583a9a124ad29af7b835f8c826a890b4526f3aac6c1444aade7030f94b045fa601bff5fca2986c95b40c60b2ddd129cf4ada7505e21f29148eebc33ebee96c9a17d0cd303839d625a93ecba4b12cbe3f9d2f1a20d2b0fbc5e78956e4d1a803ffed3ecb61add21f933282255052d2b7287c73819774ef2325dbf05974e94bc4033a4abfd79e4f2940c3e1e94a4d0c25e982c0673bade717a562552f369c9f794816e9a236df5f895b48591e17d344a120603f710fc46d35639ee53652d012e7b5ee579f412dcb31a824f157343296652d7a2fdcd1c13ac95b436d058e6bca26bf4e79056eb3ea7db4fc69588519ed9f2f788ca6d57383df53fa6b9)
(pk 9 32 0x544f2839095cf04340cf2cd02f24b30634ac0ce449fb14f2596432cc1ed44be07a5f4ad820600f9eb27d22b01bb7256259b26544125f8c637d761b0d41f899927305646304aed459c6494f5e22b7eca8addaca56f274a6997826d056740d035d0f4cde59f6109cdd6cd4accb060ef1cc494fa5f327594636387d94f8c2f04bc70368f5a560b3f612542f31d96b240d2894a095c1025e3a5144cc1deb0b4bd7e5b5d0becbdcabacfd5de77f0e9983185aa71a8965632d1391f0a96d76f71d3dc4ff8258cd3deebb78e198d892d8bc75b7035d14e64a0e88ab0486a4692559fbc4b729c5116cfabaff3acbe350635c564af1cb365a634296ca45e0b68bdfa44af1cfef3ab986c4bb7058431252f129bdd83d62f214a87dd3c61d3fb360644de616e3285b9a03ba3ecba4ae4eb1b1c8b40fb4e3ff15ccc2f9580c9704d11d1f1ff6edba609327dc5af23a1e8e71529608e7ebcc726874c7608d5e6d1e90342a566986309fa1144644d2503145b48bb2874544bf92cd8fb2594e796739fa7))))
(br 100
(pk 9 29 0x5e570bccc94377f55b5e4b6996b655682908fe6e69f884a5a4e14a79fe6315f944d1b8081eda1fbde173fa330cd49d839be2d3a4ecacbf291fcdc740de217a08d9ba52f119ef7afd070b92c4997afcda7f2b8196e6ce91b4eff92b1fe1eda268fc16bf6f9dcf6e14ff8ce83969fcda367f9fe05a552f3aac6d9d2d009fc6f6513449a6ff8b425af5f9b4a8ce1374efdfe1fb04b331c2983ba4252b66ffa0f36ecad7928dc4e6d7209c187c9a26a9305cba457370b4e4f6011787d823574bc736d295de22699dea5d87e2a351d7bc6e4f51945f8b509c8dc922683fff170e67f47e4b3dedc7356930e636251aeff93fcf20352d38043b95daf178e94ad7a12d14a689a2b96b6b64935ea33169ffda5417c99b5fc3abad90ee7f1780db4847e1240d7297b4cdaba6e0a53ffa5703db52600fbc3f5d0b8fb6c9fc56fc3699d0706e7ea0bc719e9b9b657a8575e28b4edb2cc269f6f1da2cd524a5d3fc9aac1e95b9109287ed95043b8dc5e7f2b89f875b49a17031dd3cff85f7e73ac9fe6bcfe85be5dbfdbd5)
(br 210
(br 70
(pk 7 21 0x2918ed10b4df27ffd0935e749c3f07db57457ac629d304a1a1b4ffe4d771d06302d08cf07a6be4ee9fb533fc5ada2513feb2f8f1dee7df88942574dc31c9cf7ff3c9b9a8c70bea65786c26fc368dd6ee238bfa1489d378b934495d24b211f61bdd35fe2c761490d2136dd4e1720e20f7da55dff07ee2bf3910c95ee1fb6ebf748d74c4582672da3886eda3e1e03c7cb757)
(pk 9 27 0x2cac729de3ae87d7dbf68395fb62531fcd32b5ec107d90c1a72ae6331cd3289f105b563b9b4e5ba143e1beb10d48bdb760ae8c74a1f652849c75db712fa8ab0b77360e99a6177f8dce5b70dafc1a1e09d4f92fc0f55977b72fd3dbe5dd0c4f3ec48727dff427638a41e94ab078fc2793e98ea42e5fff5b7127989f7faf04f7f744a3f0b5f50b14856295fd94df3aefdfe3716d5bb995cc3b07c13ea1fb5e3ed08699f6db8969cdcfb607ebcc77b9072539272caab0ac8b02725afbed823bcf7306f9a3cfa87731d5b9f56924faa4dce1a7f556e44ae916f2c15f6e239198f7ee6a1f616e850d8d5b70f8381ee4545bd940f638f73ed0a63877acab1876e8e42b1493ea3ec6619dd0e6bae4bf390affa1f6d245dc3d281eb28f5b41f3ebb67d5c416c1795704cbf3cb6cdae424fe369c87dbcd7734feb7ec797f0714939d284098fffa04dfb1aac61afb87d9e7fa6e6685cfe8143c0f2154bfa66791c950a96bdc6c1ccfbff41409ffdbe6c25579a2123a4ef73fe4de43651e665d377883ada0edb7710b5e62ad7bc94cdaf728fba1a1d05b26250cdb8fc430fc7a1b98ed7b25e39a7eeae6eb69d9a3995e6dc9cfe2bc486efcdb81a6243cd9e2c164ab8265f))
(br 230
(br 70
(pk 8 23 0x5955ce05ff8493ba45b8d473ccf4c33f116e36f79e6b2ba65609179b85f7e385c4573a4fbeb0ab5ef30dfde1f754846a935367db36cb6dd4e63885d4271b8f955d24361b7ddaf2d75841f7d549f86e3d04f6cd55386e1684538a4b69ef02cdd54be944afdc847db7c480b36e9a6beac98a7df37c9f8487cdfeb4310c6eff7105f3737cb6fc538663eae8b0ae8b1b43e5397aebd96bf25aa127bba8c771759ee1ed372e5)
(pk 9 37 0x22c7130475a489d960d1cc95dd2197c6dcd876a50586dd22f2261e4b6bda4b3f1cde71d7d5d7658fd9b5dae88b3721edc0afd7a64329bc731c2e98c02ba838bda481e6e2d393894935e0bb2bc4eb10cc92fb4900a5671f30dbb49f730dcbf6cee66095d93e40bf6da4a105bd713c663acb516f7f6ef98254027aeb987717827cef9fc5737155d15c3e375d1f8eb1fb1efa85c54863ed962d59534eb64bc7218b4af1384bc4be07e9a9f487fe4ac3bbc4546c09db4273561368239e19a821b0bcdce4abeb27d127d5784d1eb1c4fff4c67593f3af6c07fd656b9d47d967b62f98ea0ab992db9583d010cf4c838ea0b6d94caf68a147eb2bcdc49583678f93cbc76c2d3e8909c3f1963fdb749f57107e5ed79d2820b2141fedb1e1d277287fad764aee83ff2013af4cba6fb73ac5a13a7d2f06f6ec9789a6857139595b42b8588b6d2ab704fcbdaf0fb0bf4509b49a1b4bdb71f6f2d7ab8a87db96dd5))
(pk 0 0 0x0)))))))
(br 143
(br 120
(br 156
(br 160
(pk 7 23 0x3fa06af027e390d093cf7af88b2b6d88a3e6de19becb125587cd732ea8d44f22b6cb6d161aa99d3e84a915fb9c38f07ce2ccdecc63baec1658d554e8f2c760beacb288af2a3ceba958b7bea8a2db5dd26ff182633c7bc122b2dd701)
(br 145
(pk 9 33 0xb7091efe3bc8f74f3381b96bbabc5deb77b32cd769d093e512ef6394c522be823a22b1aea2b0592c180c349db9fc96d3af5278bdc60b57e69a75f2be7badd5cc6ad1293dd09e3be1d9beaeb826e3335b33ebe3fb85366db68abe3e36d0e18b7215a6f1ce369c967f42353cf3f87c3ebe69a988b062be870c1f0b34ff60ad319fb57808af6d86af6547efddc9bed30fab8def279fc6f35045ec3291d1a87c57a50cba2e9618a94b4d6579ebbbc46af845171a15a72b9a9845a7cf924162ccb37d5ee96d8a2f12ae2dc77d80c04d3d7dd732c267087c5bb90aaba28db7babee34221f27b97c423e7b82c3e5b595c6c3526d81a7de4af396397781f5c75e235c116acb092bd596dbe27bf99ade2dc9eaf08434e2b34d82579d3cf0672f1750aff8fb88aca6ed12e055de57033041355036fb34f7cb0f9d3dcf6ce2dde725b2d76df0376815da9bf6e2dd3ecb2f6d)
(pk 8 24 0x2bdf57889e21c32d8bc1616f6e9f17b6cf733e8f89d41c57e224064f37adc42ddea4ae350bc142aad3887dcc4fd984213e3157c6822122a913eef13d77c9960c6390b3a5634e7d86066d1a80986ae3cabba8e179138ec5b813db25633c49567d74826145cc0d82729f306ee2894cead3abfcf04a2c2f27cd16f88ca1f97986167f22a12eab8ae2b915ba9a22fbb18754cf0bd6c5b066ddb47ccb1448afdb04025d98755a49567c6d724329b6ccb578da0c6aab7b95c1e522b94b0d6557dd424e92b669fd553e22d7d960b2b95)))
(br 159
(pk 8 31 0xe3c12057895cb506e34291db1673ff6015f6d38a2a08f55dc0c5e1d0fc96724b9a03c12ff2ce3f15be9909b75de36018cb1f7a67206a2b5bdfb25141bba06cbf2b36e6dcb72f8d25868a07672c70bfe285728f8f31f058487af799c366f5a95c5e2beddac1f17a2c692ed01b1e3ed76cd78916debadf30fcfe797d8a2d980d4f9d0daee6f3d9c6b76cdb9c94bedf768753c8b472fc4f7bd146df37dc1fcb07ee8bb5f959e7a11fb4f3da8ac898cf749081a56cd379784d95a3d5)
(br 160
(pk 8 23 0x3c92e4bea28a567f728049a3566dfb5d01b7de46f4a61a7c9a95a194dea5d20baa658930cab8c4af0c13251537bb7044d2ff6cdae24c97f37996ceba61957929c8b4518245bf4f0eaa914af5d6cd9255061267151a923c7e22c278f776ab2dfbe26f16d704d9b1ea05e4162cc35386766d1091aec1719fd4542148589a3f3cca49ecb04cea0e219a92c306be16db2a15aabadf10b6c4843e6828d23517d82de9f10a56b)
(pk 9 22 0x595b6debbc7d9ecc71d114abc4d315f31e7b7a119a848afefe9766df6c7da0a2967116be29571534fdde37e026367f36efde7c28069ef6c7dbc46790d87563dfb7f3cced34ac179624d159a2bc347d83c1338cfe3c273c73a5666953a433e2be5354f3c7d9d5e24b38413db4f8d63635cac75c62be43dbc704da273da6af9d5e29fbf36f352b35b4ec3065de692de7b5de839fc7fed75d27b7414ce1b757bfa7c67bcf036b1a2b6df19ed32f0bd2b60adc6587b4cfeb5379f618edb4f8336c7c1fb2afca08bcde33f05fd39c334c95e0957900d9a0f0dbca72b9fd850fa194b721a7c9ee93194b2a27a65944fbf31c0c3ec35d65935cad4bff24fae98ec16cd6a9855f689cf7496e854975e47bcb6bbee84b55de93dd9cf2de2eac7b7215925766abecbd3144afb0db7959869f791f01a6f931bc3d6aebb2c6f1f7bebfa08f37edff8ac63afd0ca5bba467a569f2fca20c4261923f1e5e4ada69848b5a885fab35d73ddf9596ddd2639e72d74ad54a35))))
(br 123
(pk 8 31 0x19caa7fa287bd49cc7496f3aec451f609863635bf036b28185c1cfe04c3e9e13cac1b5a8fc1f9c4aa38555c47e33a81e8af90fd86f714a797e715957cdac839a15e644df5febafc655677ed2b4a7183ece716b2fd897cbc4ea459146a3a1208ceb7305364c27cceb54d5d3d97e1b40a839d27ea93d1cae039371879fd2390288e2387bebc60fcac0dff7897f8671e9b2ce90fb384e238fb4cc8b5f758ce986e9aaed0e6f78edf8f513f1e1428cf5db1eeb87b3e0987e9360a0e82bce0fb388e7be9a56e53aab99a64e9e3fffb2c3afeda83987826cb09de67d97e0f1ce475b79def035a96a784fef6dd07eaa28f14fa29358622d6bfd031b256d01f47aac10ea6bcf5da56e3791542b4cea57ab)
(pk 9 28 0xd31384e0f4766b04124560c6f3c65e2e90fb94ab04edd081be5752b2fc713af227094ad9a570f43edbbcf798320e9409f7b68664c9f0caee27cf9e7fd7b864aece65f9123c896f1b6caf103268da212d8d25b4c93e3613908919ccf366a8bf86418641ebb1f87ecb7dae3270fdbedb7f7c8ced98a4252b42f90d83c0d96c1f74a5dcbbf1d59e79a85e4f0fc516b27f1cd414ac39c1df0bcdfb37dbc0def5421178cfee71ed8649cafe19e73e190603c116db528955df158af7105dd1a6274fa1415a4c49bc12ce744237cda0df74f14582db05819be6ce082cce3ed05728ceda2be7d95f7431eea189fb61489068a0d99d76c1789b70c3ec4fbb3e01853da3ec9d0b0d2b369907ede19f7d827f659d26b595e3892bb6d2ecfb117746d44c4dfe849030fd6e78d5976a9767ce99606b74a25bd82295b226baaf83576fe884515d9130b72a7c7439aed3403430293e4d4f6f874dbf301efc1c3cd290951f778adc0157474e288f6f8fc218e928353e57c1e48a3549f35f22bcc1f2fdb0c752b36b8f668ffe24cc95)))
(br 137
(br 160
(pk 9 27 0x2d275d94bc805825b390248aaf949ac9ad7aa84fff0700b052b2563687466bc4a6bffd57ccea128722bc483e3c185b2700b8d86d99fe4a4635789ad867f26aa85917a412963ce3a0f1d84a35f252256af851f7d509c496914d6f3ad42789ab6cb0cea16ebd965bf23edd707b1ec76639ec679d424961ebced9675d9fe36037fdf1bed1290b04831abc5af5532cf7068cd78cd0535aef04469ee9b28d661f995028efd561b0402b286cd67515ba02d281774962a6b1f6c86d07122df0cf278f58c6ece40f3a61efbce6fd58d445037501e0866b6520f7a4ab4d0b4e47c68892a5dda85afe0317c96d955bde0f068e672795b1f63a45ff1e678f919a2b5ae874e575657880c3d16e0a7d15d7b7801ff048ab93a25a3f756ca1f3c8584e9664b7b66f730b78c1266cd827ea09673cb0de67b66d960cf7ba167a206ae6e3594b763b059a295b26b3392cdea432fc96c39ff8227bcf1982cd1c96cbc4cec313fc8ded6e95d450f79ef8f2d4f19beae9058e731ece958189ef7c3975bde27ff584ad85f648fb139bde206c304dfe04cb4ebf5bf90e7596827c948da1)
(br 157
(pk 8 20 0x61f28f2e5e24b4f8cc0d9396896f90b545daa72b8c1ed51925a24f30a16ef956631ca9270e9e61b720b7199f44aad9d94f7b2fca15260d120f258b4ceb29adb76f04f9e8caa09fdda21e9e70c3685460dbc9c5a21eaef1bdcd2b6dd087b8b51f2e09826f6dd26ba1b05bdca8df2779215bdbce71272969ad19bf2b31e74854b1a53e1cf2f4aca078e92e09cb75b7025c7cf15bb021f7f3c24ce524a2afa8a2f365b6f54d6c3871281e36550eb7c46527729d3a2094a1e8e93a365735a30b4d225cf847ffb73dca854c78ac9c388d083)
(br 95
(pk 6 21 0x9d6d286c852d57c27e3e25d31cb78525a68ad9a23bb8cfeaf86c666f79427fab895c387a54433e059d1a285143f0e9f6086dfe336faac6a3eca44e6f71918a8ee1895d4d6e5)
(br 156
(pk 7 20 0x361dc1b31cc7957a24b699fd692dbc38f25ade210acf36f92d651d3f8a27edbde59c43b3aae4c07a28cfe7b6ef39b1206d347c4990e85b7c78e96dd633393dd8ed64167effc3efebdf541b8749969277657ce83bf98870c1b6f7f8dee58210c3858092d57ce5ee0b61b05c2d99175649a1c665b6082d76d9b4c8b751bd5cf3dade46a521fe3)
(br 165
(pk 8 32 0x21125b0877ccb6f1f6b2ba457ac334ad65748a9082fcb6e4289ffc423e1bc48d81e1b4983214f74293030fb4c55d75442df3782b7bb3633415263edfe06dbbf8ae03786aaf1da2d326baee3f84544ef796caece42a4f20b499860d76e4c7a143ec16cdc653a27f6318ccb43d01e0dbc7db656a648845b6cb3466ae77bc9aaa4e4fd8ca1eff9befe14bdd27e52b05ad5b20d0f4723ccee4f25b094b305fb793f9bc7d82c51232827fff6504bc739c05f5bc8d9aceb0cfdeec727596b040f4c31fc84e1977b71e614d6f72a37aba32a8d1df06b35fd79a8295a4c241646c12dcb44fd3150d816bb72d93647a69abb0d6a4999dfc66d9a66d510adbfaed96b56fedc93211f87)
(pk 9 23 0x6f06bdf46cfdc65b27f5976e5b633abe10f597c212776a28ce8b3dcc2d27a6453df563992d071140feb325169e7293465df6c55b1f767445ff4457595ae95bfad65b6b2bae7bd5d519c8554f146010e7d5728ec1d9f9d5c7e4f39b0cede54b443861a63346936689c55a379c934ffa198ee63c77cc93217f119566cb67db705a8c181e2d6fa4dca6f7903dc9b6e3ab1bfe1116ca22bad3f8630d9dfbf738ca893829c83dbe42eb7971a15b715463aefed66dc555611cf8a9d210de8a71b393d9f8e8afef4c234fe98a9160c6cab0f3698ef566725b3f0fb468a2bc6d3e23725599f3495bccf3df0fb6779e36e1fb24b415e203d95b6e8b267f5b7cd7f0e795fe6934ac46b6db832adbef29f669689619f4d1819ace954e346db659518f15930591bfadf24dc88dcf798587))))))
(br 179
(br 160
(br 139
(pk 7 23 0x725d6fddd2b2d5cd5f32dbdca4bf295849e61cff4579c5fa7d15fc6fb52ebfcaade665fba8468a847113aab95e2ff4ac94ffdf63cb44503ff2421f65dfa56127f6f9b9da461f8b5fd04a56d9b65b8796bca6dd519e757f9497e85512b984ecfcdbb5bf2d4be465fd53a9be24f74295e89caae657fce521274e53794b6c245ff2089d5df34f96ce5533eb1295)
(br 145
(pk 8 29 0x1168732f6c1275ca1f0eb443e360263bfd7c21ebce6f432abe4a4774456d06d0fe2828a4de7faac31fc3b863a9c5d714e18d9a23282b4e3ed5e1dab0faa91b9192a586297165b381dd56f3b0eeba53e873fafe46536cedf2885d45aabb5b21fba5656fb07dc7daad8f1a5056d92cde5d72d11449c12228cdd17dca6d55370fb1b87c1360bc4e2e94fa1d562d2aefecc1d5e3b6645231d7374bd435e73b77d56872a8df2cdfe931e9636d4890e73fe425a76d8fb7d5ee6c765b826f3878e70f89689bcb64e46d1b12f1ecb728cbdf6f0b296b94cec313826c7efa93a4e51b2f8e9df259fd1897566d94804af64d537d55567f61bcc250f588ceb3ad383d3e6f550da82ba376cd56db79b5)
(pk 9 32 0xa0fba309618c75b8fb1ce0da507b1ed9ff3c824cdc84ec166df565b660f79d6531da70da930dec6479effe1d7fa919ba6191a281df2451138caca0da5db1e7918fe7c61dd17c96692456091c381e8fcdc47567fae914665a22bf8ff791989594ffc10371e254b75d071f609bced9191ee4c37f55f58a48fc47f3db2c5bdd19915e24aeab5012a55609377f4643e3a6fc7609230f434badbc64121dd15bc4eb6beca69f94ffc1077fee9af04a2f444afe0b745fe32958c4f3450f6cc4b7f49574fe13df27c333c889a2bae09a2c45f36b2cb12093fc14f2958233990dfadb33070d088c243ec5b2c8adb60953ac3a5c7055f4f9d5364675e9c8722b414d3b38770908beb1d3d74128240b3ed3849d4e9411b1a4c5c3fb81df04a269cc83aff9597d9145ff7638964ad967545609b9a722c1bba7dd143ec10ef92067fed243e543bb30b7457f8c8243db30ee2b86da1d1b5924af165074faf0eed12bcd1236f3f98ef15a9a284f3866bcd7f5b4766796cd29b3e50c73a3e7ba96dd5)))
(br 120
(br 159
(pk 8 23 0xf3c944b9625c11b9a4aee7b5055f0ebfe0b3450516c3799c6e98294f7d996ba7114a279ebf7b9b05a70a5f34c6e5e5d1865e6f32cdd3e1b092ebfadc5a349c8de967be48ee1d56e3e1297caef10d975c56a323a9f008747c2fa2b4e2f959fd2565f12d1469658bd9c5735ab5b04b7619723c04ab7cbf24cf61fb4c18d6a06b7bce4bdbbcc6b69bea814bc5a17b388a95ad72ce417d7d7e121e997af0f9d2b9caa335e39450c3c9d9fb8e6fcbbfd2d4bc3be636e451b99cc763bf3cd62f063393f90ad656035bd3e67659c8b4fef1c770fd5)
(br 101
(pk 4 8 0xbffab6c85b360b2de437dfa5)
(pk 9 33 0xfebfa5ada179da6e5379d433968f53feef314453860df7f55145b908598f379d4679787f4a1e94b0e567ba330ce8dfab563fb5abe6d95390db4e0772ac5a5b349420ee5ff9b94feb786cc7668d27641b937f1a4a91ada68d14f604c0d79a4c0f7ccfb117d704cfee59ca6bcd4511d94ab1b6413def9a694371bc1ff688992b4da28fa1e06e9dca0de568dfc6f1b1bf641312fae37ef80fcdab1566f97b73eadf2919f2cdb8d8d2ebc14618d8966b2d8cf72ef91f9037a6527178b2c1bdf1fdad2b619d1bdb66686f52af8ddf951207e2d14f9b94977e5b16ca656ab1d1132f154b44ade4b55b6f9a722a1bd98692c598ef2d1289ace273de7b6685648bc548b570b639f862dadc8b4a12d2ed885ac425babe2d447bf927e46aab324514675390b694de46c91446b5232af8b43d4fa5754024569c74af74348b4499b9b32ee5df6edf545a2fba379e489d5bf344e282bfa6b6ddbec35988dbe1603c5b545e84df618a5c4482435c31b17e8b7d5b7649ac8d8f2baf16da20b0eeafb66ab3969c5ae50d9d5ee62dcbca4557e57008f8377963cbd70c0fdb69a53a8b65437a539c3afb725a57f10adc6a1b559c8048a3a57c1)))
(br 180
(br 159
(pk 9 26 0x1d2f3e827b7bbccf7bf0e5f7c92d0dd155f325ac3e34cd698defb72e9d1fc65be5a851ec1a5e09e08fea7d15c817f4ff8f7c1af9bc3e732b36e25ff914c774aaa563a6bdc84b4f1e0ce0b1ed30bfdd0876d4c1551af2495fb99859fba51b79f3789cfeb579c662d3935826d65051b0044ea412482304c43b04ce7819518cc70c7e14292f59553ebf749d39231dc85fb715f45370dd7faf0f8e7b4c2d49056bd617a1957e3307fadacae635f5891acbf35a28d8bbfe09ad4fe33391f6638b41607e83d64e058275e946b0faeabf2b2883a7bebcba75eef39397ad4be4a3ece4ae6729584c5d178b35fad7dc6a5f370771b018fdc515734ac3b90a14486e022921384826562f14403d6323fc9eca07a37f74535eae36e73759b36ece1fafb5aafebe5d0077c1d38add7b72101a5a5e5d65b7d43eaef4328fb5a9c990771f18fa715cfd2d38d65631e144e74a2d51d26686519e7f259ffda7b4fb6e1dd511195e717418dffb73705ad444fac2f7fa50927d827f97bce64eb1b04dad16183ee5775848cd5ce1bff63b5057e22cc95)
(br 191
(pk 6 19 0x1b3fe6aff6e24ae72f328afac124eb512cccb91f5f7f8d96ec7b19531aca7233788b57e7452bf5a89d419f14adaeba45eaac1)
(br 157
(pk 8 27 0xbdb2af82775e6cd29e9323cf37ec651ce2d196f86e24ffeb2fdc3e9d2745739d291d274e4b768fb85a96350a5bdcb7e6f99051647893445ae1f47f9d2f273dc25083b9e4465144d11dc9c6a12011b0eb443a36127b04a506e0e5d9304c0a5bbce4b729bc1386329091cf4e39d8f2b8dc1dba641bc15fedce963da239dca79216f2537efcebdb8db9e7a45b41ba5f9a39227f70e8d1f706f4b942d501af6ffb055ce2329eee83ce460ff8d8ce7c19833f2aed17b9519f36e945e5d33feeb1cebf556b2e9a3ee1b09378e478cb16c7afdd62d3951595)
(pk 8 28 0x16527e328b295b3defc5e68edcb71e77ffc7fae70b4eb293772bfdacb4e7fd7c8a34e4ed1191dc74f729147c97e79bfbcb5894f97ee425a9253f8e6391e7bf7594b778e2527120932fe8ebce9f17aaba4cccb144e6d43dd6c5ebf43287d16692c59eee78cc5a5205bdd0caf1d8ed8b35cd1273deb9cd6614b7149196e859e884f5cf820d68bc91963b42bad415f9bce45a7f3c892a3dd07558d6fe3a031ffa16be429445a726fa9595ca9f6c96e6f3aca0abe516f8e87769dca4e24eb23284f7e7b60bc5746c98ce792b25515aade386e5a232a7d7e8b3c99867d62f12ad88bf15d7483c44a2ffc77347055508a2b1919b59e549bd41031951afc52b336fc5aae35))))
(br 100
(pk 8 23 0x3f8a83efc5f81e876e2f19a7c525a1490651f097e881fbf8914ad7c9964b0fdc9a65529bf566f9fe97590aab80efb6d394a134efdca139d79e0695256aed9b05beba3635055647df9c3e84a0ee952791b6f954bd3e5ddb818c16575e29178f9e70796aeabe6b1392c84fec3f3cd25b34fbfd6a9587c946b61bfdaf370f256f96e57d145ee52179dd70fd6a3bb70b7fa22b908b451b1161b117fed9956d)
(pk 9 29 0x2aba48a1a4bcf45552eebd86da16ab81bd78df0f1f6724b6deb3ae5675b0c457baa24b39536e29589d747766c3ab695d747cd7aff661bdb76e79e2e9d5b5d6556cdfefd8f1aa566e0a25d63b058f0aa2e52bbafaf2d789c97fa70fa91af6f35ee4961ff22ab69980fdf8ebdd2b6d6b1b71b2822761ebceaaa6bff019d5f3db42dd378b6e37688e2b619adfec79fca4bcdf0fad8b46cb67f0f4aebba562779b361a236f1368796f6e7b06e4c1b098fb3909fae7fe9d8f198e6348e92de56512095736e72aafc5ac914ecae79ee66b9b4349ff16941aa3335b1c458d801716345cf6185aa49cba1f8b57ec7635998a42617db7dc345bea977fc2d0b1a4e2c95ad85eda1bd98967f9161e2d7f3c9e4ccfe6d058486c6b92c1fac99652099fc96eba561b722abfcaf5736ddb369e4b17d6941d6d17bacde72f2522d2d8457af092bbc4febf618af716995)))))
(br 175
(pk 0 0 0x0)
(br 173
(br 139
(pk 9 31 0x63b4ac9f122fa15d2232a8acf7d13aaca8b1e38deb287ea6d156a68dd31d1632d6f11d49dca1bd5b0da623d534909f550e765f1d4d9bc7389d1c87673ea64fa8f91a15d2f15aa908e6e9a15ae238c7f1d967d89d9f9555ec174936fd8639fac239f69f699988b07cc8651ba4f7872148acd25d6756d0969e5dfac876fdb08b4aca5be0feace3eb3783f2f890f88b9f07eaa9b0deeedcba067865457b8ffe3dd1ce3a6bedf1f84f9fc78fec789470ca6bad86dbb6ffc8710e3bbcfe92f3cf2bef1cab57d7459ff49c9faa8e1dd0ef11788e6e2ab6a3066a91e98659c78e9f7e194d6d968a4f7e937c35b6d550ca91eafba41688f6599fedeead43f27e9589c23ba7f5dc87533e2570e522452dbf19b2df3f9b43f5a919913cf3dfd774fdf871df94b64ba530fb774ad4db82ea918fb0fcdccfc6f8e69e9fe9379b50ca33cfe0b2d0caab8d8f0633781eda432e8a566db7c2ca889f9b887d02dfcbc5ff4b66672382d8ed2b14827e968f44bb9f623890977e739cfeb3aa5)
(br 159
(br 207
(pk 8 25 0x9f11c8aafa057f4dc1da6fef0e0f69813a63671992bf920ee0efb7f136e8c6464e0e7373ecc7dd7f07f1bdb91db3c31b7d78630c9ee451bb3fbab534477077eb83c8f546de1c67915f563c36d7b384564391574dc678f806e7ed798e1ea0a34c399c1e33de23edbc1bedd8ed283267257f1f6ba663b41e37d60dee8cd54bc3eb3e0d20feefe7b06306a2bdccea2b13bf66f49d53acdc38abeaa7497f88dcc4f3990144f1cccefa8ce9b5e3debf028641a898e281427114dc45710ee8159fbf9ce698265e7d4972c9f5a20ec4f7f7483199cf1865c91268c9ebb8faa5f19fdef1cde734c349379d96d987ccbc4cc04c8b0af70f8dc3769c391dc6670cebee9d6271b2d)
(pk 8 24 0xe92d65892df338ab3e639d5d224b7c1f74e923551185a66078cc4bc6e616a687d9b9547dc3b0dfc87828339f61dd11ae9d467b38653ffe8a0fc5a8522b1185b550e5e237fba4ebb70fb17dbe8e16ecdf54f7487761b4d74d3851160a1b992aa1dbe5e7b99d6b65155fdaf25b05bef3ad76e0b42d4ff7344bd8224cf0b59ef3eb51f6f385a09dbc393e6b4b2ac29fe8535b452b32cdc6609b8c7d99d3e0c77487d30bf0d189f9590e8a2d1f3ad7c69879b7bbd26ff5d4141363dee471b2195e2856f08e5ad106ed36896b05b731c4e8d866feb074dde22b4ade78e70ffdccee3439ac653cde231a3eb1168719126dcdc2d19c7679e8652f0bcfb3aa5))
(br 183
(pk 6 19 0x16b444ec306304c7db8f6e85bf9ff25a2f758bf9f744ff78f86df0debc5b858f3af7598ed117e0956564fa979e7f35aac9adb)
(br 191
(pk 8 21 0x230bccbdeba17b587eeb7b8fb0b7fd0e178599da7559fd2b0d8fef1cf9c6655f3373f2927b7c32520a6551e0ad26ab63be3ff077f138d1edc66231386d96f151e3ec66ffeb1cf6682623009f5fef8c52e788c05562aff75f4f3de7ce30b14e6da71199439690e06c135feddefc6cb1681a8c8752d3896663edbc6ddd614e95e777129a4de13df8951f18fb658961d9c48a766c1)
(br 99
(pk 7 20 0x7bbf81a5a9f78b6c7da5632ff237584f5b98ec8f8c9eb7bf3ad1c4f1687eb2e885acbf78c7e5b361cde1d4b7fc7f1b19e25afc898dcff1b06a1de6479f1bf0e1b037fc5a814df7b2791c4f9f36edbebfe878e8723df5ea854aeee44cfe9ce9f7f90efe7d81a4f06f2cf6642323ddedf5dcbf814dbd7d3e4f3afc44f328782890936fdde6f04c4824356a2263640a16bbe49f2f)
(br 163
(br 111
(pk 8 25 0x8e5b8f42b8c490773ed9a3c9fb865297189d6e68d7c1f65b94b8e168acafe69c72b46758e693fa82783c730d2594b8df504fc35afeb119f75f3cc1502b1efeef839cf9ce239993eabee36c92d8fdb822a386536e456489ebef1b9a9b78e39c814b52b7d4c8e7b4e477f0b47db7db763de59cfdb2c2de56cd5eae310fa39c66df0ff24167510a4f0ca278afcb6699facebfa9c6525793eb8ff7b73f84e6b32942d12a912d51ee5bfbdb19db719634154d8cf7f5ee671c56472b5c0b3dcaf0f4af2c795f46526df3f3a86792b399fde40f2281b77e6c39e69c61dcdbf9ecd7bbacce524757873f33ce3c39835bcdbc9adcfebaeeb293799de6936fc0a2536c35bef7293f83cccd3b8d4d8c8cf22de75e1194ea33d0a6de0510faf36bd8f9f1b)
(pk 9 26 0x688fb4fa560fc9664467f5b71e16ca2c388fac45622baebe1f7b635b491b6464ad2c391cd1af92c876dc5f53647c76274f93fde259995f21d2b6dd63638f6e5fb6ef16c99d3c1f913320ce1f0f9a55f784776c3cacdb9cc7f71e6dedda2398d836931a4f6ebabe46f1338fb259382608b37f71f60d93a5034cfe66db6e466736f1d826f1eb19adc6de1c87257b77897e46f16687e37e30d49a9b3ad1cbf139d68779fe3a14ebcb3ed051ee709cf04e1c456a6c73296711c6e0df233c5b9980d75adc8e466dc38d81beb291fd1cdbe303f6e3c9f61f82c20b34b192c739fcdc578afdb6b23ee1d2b784e9f8f27d519b7dc6292865059d436afbc744ab65799a49544a9fef11abeb2f59a2c95219aaf912c8b0091565007d4f37064a43f5549e3b79db3c9efa34563fb44cede13c3c1cc9e1f546ecd1940a27e1b81adb1b91a789ce92964293fdeaf88fc50e36d4bda4c44caa4fc7f93c9989e940befe751cc97fd4328cdaf78b790a2a86977dbf1c6fd6115fc959c36b72d))
(pk 8 27 0x36c4fd5f2975b0c645b95ce7b8557b2daca7d23a8ac4e528654a1f1fc2cb295e27058dca465cf0b757f587de9c5bbacfdbf94b89bf5f1bf6c23fbddbf30ca1f7465637bc99bfc65a79fd3eebbf6eb04d8f1b8b71194de7f2d790b61c160b61dc4d63657edec357c65457be0174b4e5e0050e347fcc3875b88ccf069efcb7c7fdddb974dc64ffa6c5bdf974b41691d6e95a1de398ff200c28e77d4673e16b7c8ac465eeb0b4f79f61bac5bcac4f2f438b7bf7b989fa35fd783fa2ff69f45)))))))
(br 159
(br 165
(pk 8 25 0xfeb0fa5632bb4fa4dfe748b5e78c8269360a143ec30e6fe3623d35a9d4078d9d65ab713dc83ef72ccf70df49c70ad64eacbe90f7f378c92d76bf2d8dceb1f1bcb4db97cdbc479d5166df4c9594112752ddfd56b9fdb53c8f6dee9d6e73f02745d2c37f50ca6ddbcbae4732bd786f0f64aca7217f356a39a7d861b49bfd7464cc5dffed16987dbeb55d1bb0cea7febd7e511fc66727d85be4a82ae73a8675e3ec6796db72f)
(br 123
(pk 8 34 0x3519058cee805ff7a51a7c0f1aa4c9af15f9685a4d9760a7d51c1fa798e1e8319cc25ca0b26b0ceae3193846219eb88bbbce9ff37bce09825860b79c670281fe237c152636261fed519636313db633850575d2634fb83e4d749f532cb0d9d7c379c1b0fd0289b788775d2d934de1e22d51a6d433cea229161dde2751aa7a0a07993d86b6aaa34c478b55f87dbfc1316afda6935b9b2d19747e53e938fea9f165059d5876a8e1a6c92d238c557eac7bdd74cce8149e355594eb1ed30edf8770dc282fc361e8c63ec9ffd07e137f813eba2bc4f619c9a0af38d2fe03dfd9a120bfaed550265a3a6f198fbeb)
(pk 9 30 0xdaec7d7ee563ceb746ec32fc6f1b9f62d17c36e529c9a127561ff46a5df9e1681fbefab1e7f61bce4b5abcf3a169e39dff0b48ac37cb4ead7b059b0f52bba1b090eef3d6a0b514dc669e19d52a954ef58d34505bc49ac32e9d30fcf15ce8a3e1986d541632856bc760a168ee233a47c2656eb5b81ccdcfa998b73222b0ed365dfad54fb0fcf732d0da382fdf8bbd28d543effc6eeb2f07e5d1f1688a3634ad5d62f33c5fb943bb5e22b3aa9b63d86aa95bcfba1f175187ce2c7adc8e179bbadec2fd1702bff6e3051cd146169ccfe8dbae5b0f79a3187e2f8332d4b0b4263ff9c1bc7a0a935a87349aecdc1e1cfee927e2193ed147f5f9158b67f78b5e757481e367b1aa9a1406f4c3c7f1f5abae27ee563daf5dbce09bde0ddddb8fe25bcd9a7bded2b0b43c3ff563d26bf5d04c7feb8fb6dd6a742319335f9788e74934e7b0c12a675788d46ffc1b3ae5d7f4f1cc96aa1fc3688f3aaeb0d14ccbb2649c14b6f38fb13cdc1bb54285fbf9d5ee5ac7ad4e8193327d3f96a286cf6851f06d86959d5d2b5728d27b3d244fdef0e6641363d76f3aaae96c3fb704bb52b5d19ef31f65b551dff0b4bfc79f)))
(br 163
(pk 9 25 0x1690aaaae7eb3de95826237f92cde8e399d416933fb7e7197f77d30bfeb4ad3670b6053acceae695f89a67db0dfcdf6491664939f3ab8c16fe4c37ed92db5eff13f1ce3ec2d3247379c87e745f878dd652b5cb7619ff3082daf1d2da7d26959bf6ebb790fb2bec316e95b7e469d1a7df73cbdf8c95b7c3c23f2f129d5f05a15bedb4fd50773ad2a56db4f8cfc63f1d65ba60b65664af9652d450b4473eff6d9bdbee33ab0cd7993a4f9292c4675fc3787f65118ee2bd2a7d1ccc0fdfefe3a33568539ffe4719145c6539e3f9e39e329a19e19d427ffe9b64d97f75c7f27c984553797bdd673dee8cc74ac31c3d1c47a73b4cf19ff0b64c02d17b704db23a9313f7faf8df958269363c9ae33ab4de4dfb657cafe99beac2298e671cef76bcb6fdca32ccc135db7c745aabb28fe7687ebf0f7995f9588c735de3116bb362d1b7f7d454db6c7ff70563326559fc264988e7413eb89e935d99f879d5e6d7bdffc931df33e79e472143bfe02639f68eb672c4598d3ecd46310e6f30f118e7ee23e315ae45df8748d9a477bb8eaccb04dd60feb88cfaa2bdc62ebb6e4c9334efccb91b)
(pk 8 26 0x33adb6d5f7fb0cd12cab6751cf2abef792c7f5bb1e0cd7496f3ad8c49bd2648cff8fb61a3a560fabe3e7f344b58f4995ee33792751292a979d6379586f8623bf5b13e7c6f3309eb6e42fff25608fa4dedf5bf20f6dca73ab0cfe1f1b8b42d2f2979f747da516547397882d6a5ba56337fb0cea719841af28d8663a51bca3a827946df55865dc1c6423858fd3e39371788cdfd61185968e3794726066f7ff462d294f128ce672b78b04d19586329f23a23c6e93e538c74f19ee63b91c9e647bddfd0e87b916e3f03bb99586a32738cf01da39f251b036748e4f7c677941e3775b4496f252f1c95309bd56fc6fdb9ee52958ddd6bf0cc0f4633cde39cb4ff4a4b61efebc68a50fe95caebbfd3))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4.result
