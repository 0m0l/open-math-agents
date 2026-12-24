import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4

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

private def cellTable : Nat := 0x10009f80019c0006a00215000273d2f41ea79e0005e799e53d6f240036cf1bc47b1e1800269e077e000a1000c63baee4001ecedbb4779d980048c0021a0019e759d53aeea40022e00149000883a2e81d273ce9b9c761cd80022400358e5b9500059392e44003aa001df000c238ae21c670e00192709c180064400150dfb7c701bd38ede4002ae0018a6e9b98005bc0034e001ff00016800034002d8d9b6500116362d84004560021a6b9ad35ed61b46ae001ea6a9a936ad440006e0002b0000f34ad240001200000689a1346d040042ccfb3c6999d8001019c66cd3b35000e9332cc1b665cdbb2d000bf32aca1b864cddb24731918002ec00334c7b1d0007e31ac64000ca001c4629898001a98861e0006d0009e30ac218660e0015d000d5302c01825fcc5afd000b08003117c5ee0017d000432f2bc4001d0bbaec5e9752faba400232001a3000d02e2b81725be000db0001e8000e16c5ae001d05a9698007696859e001d70009a2cab216658e00164589612dab016e57e0011f0005e2baae4001dcadab4579592e6ac19055e000b50004f8006d4000f8a9aa4551512aaa84002aa0010a5394d29ea640030e000c0529498001ec000ea00071001148000914450e0020a5094128aa04003dc9fa7c5193d8001f93c4eca3a75000532729c1484dca5a6d000cb8002a9344ce000b10009b2629840024a0019c4b92d25e961324ae000df000a0800844003ec93a4d001018000440041e001390006624290400042000164791d23e8e12246c91a350001d2328c4004088ba2c4911524a8a4001cc89a25000398007c91043e000544390d8003e90c42c88a144a1092528412a41c9aa0d000c48005310440e000c300087202801023fe000d5000a18004b8fc3ec7e9f43f8f980072c000ae0004b00021800820f43cc7a9e43d8f11ee7840010a001e7000fe1da760ee3ac779d5000571d2744002cc739cd000af800328e438c729c43e0e120a7015637e001af000c01ba6e4003ba00044368d98004c8d835e0008c358d51b66a40012200095000f01a2680d233e001b30002380089400064659950000e8000540001c6398d00005800018c430c6298500002800008c02fe000122f8bd1825e0c82ec6497500103800130b82dc5c96c330b5800258b42ce001c62c8b119a580ce2bc6995d0005f8005c8ac2ac56955000ba8006f4003505394d000c714a520a828e00169000e0800528a027c5093d0007c8003189c26c4e934288991524c400116001b0258958007309424e000a424891800694003720006e2388d800764000904591500030112444003d04390c2308511e4209020e000cf000728005e0801fc408fc2087d80038c001d83d8f500051800518781de001bb0003c8005c0741cc3a8e41d8710f23807c1bc4b8dd00056800164003da002270010c0d23440003600018198650ce32400438318c41a8618000c4004260003e1785d0be2e06016c358b5000f18001a05815c2c8ad0008d0aa2a06c14e0016a148518002dc0032a0009d000e1800144000c425895000fa0922404c11c2688c1384509e2205010e00183000e4800790400fe000b80f83d0821e4001a41d87500079800548380dc1c86c108358003c400402000520c8318007e8300be001f90002e05a1602e0ae000820a8298006602809c1984d000648005dc001260008e088210461002407c1283d000ad8003401c06e001bf000e70320c4000ec0b82d000148000981404e0002e048118008301003e0005a0380d8007c00c02e000800280902a044002f40380c0680503a0203400c3680437801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10000300000000000000000000000000000000, 0x210042169421c04210800000000000000000000000000) :=
(br 102
(br 182
(br 153
(br 126
(br 159
(br 135
(pk 7 19 0x176509a997422d6851d2ebf9446b4a8c4686b2eb0e3583a29441d946cb27f076f045cae48d226f75922d79b1c88a7f0e177139a3e608321bace41e9fc5a06ca478403c2914c98a94bf0798736e79f0fe3a574ae6e5aeba1848c6b229b6bb295c24df709976cc378c0aa2a303d95cd447f094ba7b4e2339a65b54e753b)
(br 140
(pk 8 29 0x3beea3f4c2b0329c36d82fd94c856c5079b77f486c29bb167c17edd394c3dd9c8fac4cf616ba6e12db4f29ce8114617af969b5a8e85e9b9d532dade539379fdf25d14ca7cc6c5516f4b68b0bc05d368f962df915c5edca7959d4c11a4deba91678d80ab7b648e9d1c2cd312c7b6d9e17a1919c9118f9ada228945dfb4cac3fd947dd2bf13e6e6284ed11d9e9785e02e133603b26befa2db4db758d3d2c36a014ea129b86c8b321cd585f4322d3356862fe1230d8e9d5bea3f61169b3d370bcc10de5)
(br 113
(pk 4 7 0x1a298297b3c36a771)
(pk 9 29 0x19e306c964e91c116286d74db9d6257b4881bcad32fb530457b0dbe5ac0c8a0306ed68509975ca5185b65b159b7ea4753358220f0da3e61bb3e03b3c0afb2bd8f56ed5882b55347c8e9b81f13883a9abefe12b0e13629d23094b614f1fd2b4f81e73c43a3645257ae9323126e6194f08c33e95fded89bcac258a6b07a4d7b036d2ba598dae710985657433b4e35acc91f69396375edc54f0db54d51629bc47372e892b86d654ce6d727a641e71db3fa49d886eb2fdbf96bd8ff6da4ab7239fcc6288735919bc9e375af66f09a1826bbfa975ae988e44a2c122925229645061b2190d19d8dfd362a38a36a2e073b5f14c9acb59cc22ea2db099cc74366b9f35c241f68613a86739f6d8ff5ec8ab217b5c8c9fdb4e614c8ec1f892c582e4517c1e9ca1b56bda6e63c4b8b6cc61d5cbc153493f91764460df186e6bb1e8a22de3117ac471fc1eb7e75a29ecaeda2445861cd757db5375edb6633b0ed4d2ba7b4e53732cb5c068ee3d288d9c8e9142f434ca6ebdb898e446b919da89bd223fdd49cf1e623dd35a30dcc7a1f583c4ba2978e98468b9b1ced9cc24079e3a27b3ef6a74a9fdf))))
(br 96
(pk 9 34 0x76af899110973dd32d757c49eddbf416986ce78fe5436f9238466b95cc3ac145d971d8364bd11d6c97789f2cb2b23ede1151c186f4a65d5bb8b9a1b7c76450dab9992bb34dcdf11f389722f580acb3db1e09daf8d1c95a50cf8f4734c130cae94f89ea59badee7f55e6d60846f8f7ec98f04edd711abe60ac8bed36579eabaeb73cdcc7e5c173a1311ce5f7590158f59cbf2bc4737861fa8d0f08dbbed71b00699fe01db12ba24672f36ac2602abe3a34a9adb65d3257b888e95b5a6f6db2e3a3fc67230154d4cd9a9b0e78db337336ac89aa36d80a3a01ad3e75969b0aa29cc5787345da666dd72fc0f19db53d854e7d20ae5c1294da271f23e9bb3d2b570e03a2abe9b982cf5ecf70947d85b7246b8197e037f0912e6346234d4cd37511ff0aca56cfa704ca32b67914d67f650348a483e3b93)
(br 87
(pk 9 26 0xc21a91f854e926b9f1d4ccc2e4c38f6d6b86b9f0cc5cade49652abf22c58b02f85ae748b3a871178466a683c1f1a4bf2b8bcfd066ea3791785d64aca3076c45abd192e6e45ff4b523911ba989e31b87289a40f741e0fc32bd373f86dae7b8ed8f358e874a666e76d4b35cf986452615e0346c23a931ba9c30cc5e61924a06f0c3b162cfdcd94e8b131bc3aca177565c37ed4fb15641ea2f8c67534ae74927dcf2c06b34b74b9d4e92a7fd0eaaf0e37ab8d6b565d45254ea6961f8f825915907c8ea6ba566664b8e4393c5a9929c1ee130d349b1e199df0c361876a9a93a71ab06ea51a66f36dd2b9845cbb249f3e2ec5cb1db993720a3a0280ae9cccb6f2c50dc94fd0bc9b91bed8f395d4929d4d49733f42f314373523c3e16b866c529e7c8cfd0bec896450c1e0f8d3be132fe6dc373a88c087304df0f7d88f9dfa9ad4f370dcea7362be48c366083def257393535bec183e095277c1bfa088d20f9c98247c6e7c331775a4447dcf284c0f2673cb45)
(br 186
(br 60
(pk 8 25 0x10e5a3e73007270cfecf097593d8fa654c8ff38e74e499d9f0265e12587c931d09b6d6647eea523f946f0e4dd84de97b6c741e566148d7c73452459446c27553ba5d6b04447eed9598e8758f8323e134e090e1b258cede00a54b071c9ec8b5323385436f0b0e348a2d2f75ee67581fca8a29c8d7ccd8f08a288a8cae4ae9168d286979c9d42828c4874ad22e711d3b0974a7459f114248d852222cf86d745c9b864e9f2517d222d758e834566a6fa609cf27d2f730191bac36db27a5e91048bb09bd9f5fdf)
(br 33
(pk 8 27 0x38bb22074625b68609730d8963e9330830cce660a4514bb3273ace7cf786777ec8f839be1f4c1f37d3f24ba0e262b7df95ff7b0e5635653327919ac33750795e7bb9cafef8eb66a7492b70e37c1a28244c75116440c367b9626b5d73cb6d9bc4756e17aef731cce83aefc75731797cac897de3ad1071199644485d4e6648f3c7c869163dae4509b6d4e8f8386e4cadc974f9141c2ee0b13dbe654657891d66499090bcdc45fd4750ebf723ef03793738b46a30cfa188625183757daecaf94b3065e2323ed8e4e86c260f8d257e4dce619bbac8fb5d15fa15fcec239d1b7ebdb5c36eb43489cf7cd69f6537e9c4bf6229cce70f9ce73098b966f896eab9cebab2c32b22cdf45922f)
(pk 8 24 0x47d268b1ceea49b9cf8af1243ba39e788c1f7c86d7539d45f35a4c8df6ca8a7bcc6a96ca23511c8b28ea5696159b995bca7e72464cc191bcc6befaf8edd4eb70ade51c8bd69cf9e7bc4a8d63e03ef9be66fd04a2cfd3384dc3b5f7c26966fd7d1fda5ef914666d536c1907cfd1052f56eec7a3b4ad2607e71d6d249a46188d77cebf3c677501707a35334948b29620f98d476da5be20b56c19434bc9f48c5b9a0b1fc512167c1e8932d9c8c85af83b6d05837930bd9ee7758ee1)))
(pk 9 31 0x309cd5f27b8fad5ae15e91749fa5fc30a70525f3c5a7b2b92c49fa5fa307c1ee2731d00bf51695e4b9115ed63ae5c4d505af63a0f20a73abe3e04e1864b4a07a0a86e6923f85ae74e739326b96bd83d1f1d39839f22c919f433f4461cbf2f93e7345a455f6b83f7c6e10e5929fa5fbeee29223a79f1d4883c988c6c077ea731b8eb286c1bbf5158f37c8b9e131cdb487a4f53494ef57c2e979bca7b339432997cda519172477ab8ef070bdd2d5fb85949f38d395d5f1db5cdeca1b9322fec8b071304f3c5d0bcfa9ce3264957650db9c1f1c878f8e69f452fcbaca5d47e7e476c9ecfd2291f7322c0e2be3e462bf083e07d707a19cc59cf6ae47d4e468653c3b63702f456fb1b95d1f05f1bb2fae48849c1439ec260f8e83773ebc57b6c5e94dce648fe3c466d87458288fc1453c22bc495f5a477eb91c031f628dc8fbf50c9edcd3337923ebf4dd6a661d70c66bc6b50db1f0509b6d9f2b)))))
(br 146
(br 159
(br 145
(pk 7 25 0x230e176d937430e8ce656b5cb8f6db4b3e6e2e484db6ba55ed22eb1fa9fb3674bd8974b740bdd0fe99193dc5ac6b83b992121faa63bc480ac7bcdd29b9ac1e908b57b4f2bd0d752522fe29ddfb93709786e3d14d8708d2f241e8b4b2da2e43074a23635ec24363339832444a1fd36d6ac843675f29bb8a7a0fcf0cd247e1f9da7)
(br 140
(pk 7 26 0x71029943a7e15cadf9de03b3376d9651a64eaa611f1c34e016e90c5e26e7e8e1feb93cc629f0b28fac783c9e07bbdd32c1b53d11472c89c4d68451979e035d12090ff4d2f382da85078fc2f23679ab5372996b8490d9222db805fb87)
(br 200
(pk 7 23 0x1c50c257b7d9ac0d4e66f5b28427ab2edc9927223354f45773c8672a73a2d4769d9e53e693d323ea4574fc43070956e1be2664346278df23ae4ca4ab4bda7a850290dae3ac516a45754e8e070978585e4f6f43659cd7491909ad7b29c9f2c2e332ec88fd257e094313e44e42f798fde166bc92fc87694efd)
(br 135
(pk 6 16 0x23489bd677592ebd8e4ea1f15d07aeb169fcc11f4de17c24f0c6a7eb7f5748e42d707a460ca394247f1b00f36fb9b73f83d0d9187)
(pk 9 33 0x5d35d2fdc854c9125c1885bb0cbecba12cf5ed9bca5d967484d2dac07e94990a246e4b072527a3097ba1384132c99e262092ef048ebd85ecd4dd2673a2652d05fd2250677b09d26e2466f75b45cfd40c06971cbef9ecdaf1822eb3f9446e129cdd66be305cfa5d75a31ccf18478e736fbd901cb1d60c486903bd83723031e63ad709b6dd4f53c7d61dbdb6d78df76b0ebeeb5f26359cb3f285fa5c8d37445b59abd9824297f61fadbd6bc6fb9084806fd3fd95b786185f6d2f335a4cae6fb30c0ee5d23ae19fe07fb9649b1ac220f42d91022946f424dfec01bfd33abec94df4cd1220ab721ba6799b76220966de305fba1f59a7545fd3592f7b0de0c1d8582758ffd681192072d79fafbc307a7a4f42a64053967a31263ed9014b21d9ed5a449e5d6b2cdef6c1d9b8db2f126e4258bedd6d77f59b7eaf8c8c0c860ec317c154f1f4d94f4cd757f4705195e59cd875c82239888110f21cb01c98e44d257b3361413489fd3d1683d2d115ef3cbda78bb5bb9887775c09b5e5a67e185d6cf36efbc3047ed83c1f8b4e69a0f930d84f138ff43fdfb5c942f8fef63e78b58ff941ec0dbf6bb08fd93253a1798c7f9657a7)))))
(br 161
(pk 7 22 0x429de421ebfa2bfcce16b50144c48d1169292d7e595b076dc3014e3245b49e6d61b6d9fe436db698f345186a70b4ec056d95e7073c57eb4134373123445b84ca6d96fd3e50d19f721d9e221b343727a4d329f12ce0fa73bca6b64346022db91ca1b99bdb41f3f)
(br 169
(pk 9 32 0x6d2e919c6f0c9e29ccd01dd434bdf2e77566d4d3bc0519e0a704335f8bf1b4671432f90c3c04e38f12d186d940d9b223df225d8ccdd9e132f619e891d7ce41ea9a330e536aeb73bca20511a78cd0ff7066875f015dca7cb59091c2f87c46669984d7b4b3dd0cd63fd2366a71180a57bfad719a449eca942f9449ed6acc052b45f390c2c672bce087cf2cc94c10629b66a703a1030144377890c334370ab3442ee93bc8eba75c307aecaf390e066b53cdccd23a983cef17c73372bc04720d22a765e75b1190e03818ed9b53432ebad8f0bd656d1afcc7a1aecdc4722118741522861a23cd05f5fa1405ad4dc5a911ba9d9fbe16c381d473c1a1bb98ba08a34325ada45242e48cdf08079e0779a57b7e872d4e8dbe0be0cdf3b217c61b95a979eacacf74a19ee025d723ddfcdfc799e1e2eb7c0d1dd87335fd4f16bc851b2b7dac4165b283dfb21a190121b583e44baca7f0ac045365693cf7385aef083b2525df28c2bcfeea1def88f34381b8446c322074f1225b5ed4446413b61014dcb2ff2c0adfd912783e532d399897919de1c07a37d9ad22b285be9bb0a9f9f68e623678d8e767f5)
(br 170
(br 135
(pk 8 27 0xf47fba42db216b96da184c594f4e4afdadb414ec73ad3372813ca08d3a985a1a86eeb63c7f96c9e1cd672cadb4ca9d66a602bf09ed9dd5647d5ecd6c25b6692f4a0d4c6c10dfeb6d87532bd84854e0daf83b3ac78d8eb4765591f4260d1fea64bd28b85a5399ce643c21b962db6d9a0f49902c34d299b6f36b482b3e22195fb4854366f87bfad6b1e3eb355353202979cd38c7fb6c6d33adbbcdb028a66343539865987687acd399b80fb4dbbe6b3bcda8e630e6ea5182f36f0eed7966014b0a5ddb03ad9bf8403969ca9a7647d69661791f9ca6976bf4c0ea66337cdc0526e30dd072ded172cca6d32df10180e5d3a3)
(br 184
(pk 6 17 0x1373f3be6f0c5f03ef9c7adb790bce979b2a5e994b2bf6916cdff18ff0e816d93c8c267561)
(br 151
(pk 7 23 0x17e673a756c9eb50eb59c12e8cfb5b6a6bcc630f1f83f6b5785419d7ee45797cb433c31b6ebee42a73593cbade212fd5e255b4657c424a4765109dcd414ca2f1f85f5bf78766b12b5a416cd48eb63fabc57ccf440f3d32a78beb5b38652dcd7c6b38ff0bdb67275359aad4edcde3a9f80e4875338b85a8ff6211d63c96d692e61bcceef)
(pk 9 23 0x5d31879e69c9cef47b51901ad99b65241ba716dfc46422d3186d0ade7b964769e1ad3f1e668106786b51fe4f0163c2a9926e5b84b327e794728879e4dd0d4d0ddd20dcb60de6eda0663ceceb64af1de9b8d8ea3b5d0d288ec9e8c47e7338dee243ca432f0cae76dafdbfcc75d1213ceeb8808e96c3a0ce375ec1e60b319fddb8edf6cf779b6f4e69764975e71919d052d9eea0a650c33bd4056bc97f586e7f73ad497ae9fdb79430df68f34738c0325d241e5a23e90dbe3069d204fe7b86f9a2fdd6777c3866d96d9de938f06bcd2f396142b299b9ee615f9e01d6d6642e2b586ca59878b647a73394f2f79b6c86bbb40f53e6859dd70c6e857c6fea9ae2b56dbcd9a93d2f6b5de0205d4cce9619e18b4eb5789e84074e8c9bbad9abaa66b3dc86fe02239781fb419d1c5c739e0b5183e9f7c02cd67b9803cd4657c93f))))
(pk 8 20 0x7d330bc33ca43978274e06efc33c7a490c87b66d9d0cd6ccae426199c9ee97810e3299b596456c3966d81ccce46c0f8f09ed9756c47a65392912782794cad697a9d2c370756df71dbaf0821c8e16b181a9b2a9ccb0ccf341eeef8692021c9ee1d4d045242ed6ef84c9e7e27838ce59da86e97a1a9a9c0f2e8874ba1fc30e966b53b2a10389e5185488ea5e3b59a9dbf9a966f9fa327073cb286b31d21069c994ef24508df0db67e2334d75ef365669b6b6662d5dec2856537d596ded224a9ddefd03e7f1)))))
(br 134
(br 180
(br 145
(pk 7 35 0x1112d4bc1ebccdb66db35d6d674563d456445923b12e9e1dec53c19966a97acfb49e9c60f5b63b0acf749021b2cdef46cb8a21bd38b11dd1b517fe6bab845d79b9b61805d44784da036ba2892191abc59daeffaed31dbcc5a4f65d249ba3430f0e4206e783ea7)
(br 119
(pk 9 26 0x13a62d0b5fcc159971c97b765c49aed832cf6bad8261fdd73d417bd6404b2e77acc260f6bd5feb7edc66d8323b5980c84dad56ef797a18d15413ad1c670aed08f77f62fd6ccb606b799fedc5bb21d6fe78cfd44ddec7f4b825d69e3fa1acb18dee0b2deb85b84f7d6e613fa757f2bc1ed75d84b98596dedc66fde6ddfd439663828de75382d848d0dff23507b37bf888d04f79d3490c26123f233a83dec4454bcb4c46456d8ea1a6dfbacaec699202d99f6fb65f447fcea0d7f50c7595b693a7e659a884bac9fc1effdb6b301effc7f80b6e2cc6923fb14dbad87f1379ba8372d069ae7e4f73e999e06a277663cc646fd040479893b7dc5a06cf056d70967c910413bb25f46640add835168787dd1893ff9e1533eef6b2f7423ed096bb0b6d16ff8562d1ae8ab2228125db603c34d973a805f70f2bccc6bf9ba4259ebda1acc8ac29357)
(br 98
(pk 5 17 0x12753b3ff26583edb67b2e0d3781b0a9cdb0c8a3a93)
(br 111
(pk 8 26 0x4994e0a2464c93d71a493f7d1115bdad00c2bcc179990c18b7662dcdc9e51229183e850cc0a4acd4e3b59031219c5a5bc25996d4e9258a147559b0a5edbc83dada223195fd169b1e1fe9d658532f333bb1bebec335b4243650ec6ba78cd6d9763fcd3726e1ef8c0c4124b6eb337dd1ae8b1635e4c9eca465d8bc93b223a25ddd1166e23c2c6499e6458b23090449e920f96d4e4dc6d666f03210d6b202fb65129ba156ad76d079fdefba5135b2964ff4c1376ec8612bb65e9a7e1fb68fe127de5136f8c774d97234989edb8137f860649d3b0e79374c8ff4f46f2323dfd19db53da5fe613492143c4de9a675c9be785e6f65434989bb6cca9d111b3f09141b07ff)
(pk 8 28 0x328cb76538b236ba6e6f614bc8e86c63fe09e53796e9dd04c3eb32ec6bca9b91c910f678d7ae41609b36832463fed35d761897b365cba93444665a32626f943e655b379f8933f24d46ec1392d722f1e1249e78a39571c361a707f01937de52626c8d5ba2837bd99b631fe48ff667efb8ea1a34a2209fbd84de1f9ff3ac9ba2472bdeb3068d26f49a34d97fb03426c26e90598c8e8b53a104dff0fc1f5125c0f89dd16c110359a2905927eca37b4598c5e4884c2516cf24eecec0ff45224f4c85e266286af6a731bcf2822b8c0d756653c5908ec6c03213f27a248a3fe6c1a13077ed0e4c49b362d3f27ae3538ea8c59756c1f834984d9b516b610d9bec853a306b6c0437766d4504c4b5c2f14e4d87a6ec28b33)))))
(br 174
(pk 9 25 0xe40c1d9f0cf31beeecb5d674c731f6acff8707b916cffd3861b21e3cb28d1fa6fb8b4367f0173ca7aec52ed672e883ea700facff2446bb3b176594b8fc841f655383e1892eca61c349619c3bec1effa29643bff81e0fe99da243cf06a49164411b9a2138422bf9facf0439796ed9e0788b0c38e566fbb5dab07c842ecaa7359d03eb5f187eaf5b117ec07bbc251911dbdcca5125d36f5c60e3b53a49f620bd6911d2328ed265456f52492df9ca887a6495c6dfa88d89bc2b6b839dffc7257dd9ff2451e18b2b8feb209228d68d0e98bb4e59b54ecc7dffebd8698b21651051f3fa5830bd8c85a861b65230722dd95cdacb4e661db94665df5a6d169c60f4748fef72140a293d84e45f1981a8d0cffdda639bb22ce88aae1d4efb3fe84ffe7a441fdf)
(br 186
(br 145
(pk 8 24 0x19d327bfe4b9186cf73ff22db3ff9e37d6bfdc79ffe3e230f8ff2476678ec8a25662e63612b85e09e2462e6a0c04ba768cc67b9fc743fbe359c9e0213475c125a5922ed8b0b45c78451bc335d0cfd9780732235860f62b5c27fe078067ba2a9eb9cda8d368a8f98a13ae571d8d8d74bcaedfbccf74516b6c691da18684711d346a504f3eb23cebfd054565259a874ce185dd825e6d76de10ea7)
(pk 9 23 0x76a61d8389183263bed484a3f6eb5906867911187d660fcf6f26b6eb06ad46e29ffd95660f8332d381e1ba9c1a068a47d9e679f1c331b5c8e0fff83e3b598cab35b5c60fb145a0206b28a42a7069d02f0e5e53391cffdf71ca78183eb30147cd62991df7449e3f59a3e2e1fc888a09c339ca979f77195c849396de07e974e4617aead83b36fb3ec8a7242a70923b31d9bfbaeb17923941428ebcc8d8adfa4d6c8d59b1bf33fdd30ceda59aa0aba02078484d7b4441ec5ec56bfc8d51930575057b75ba2531da9dad2bc7fa3ef0af24e9adaead5ad69b393c7c032fbb14c5d9a689f7941f86854921678ee13fe5d91629f7957b6bffcf720c93c057b445f7091ffdf8706d304899090cde4657cb1becc0e03761b10391544afa6862e3452bdbe99644a7ff031790f6e8affa88707a45651c842eb603adb2bdeb51b166a6f28fd818bc85d7665d371f10eec244be51fe44f706e1308b79424fd47c754c1e4626e9c5b5733))
(br 98
(pk 2 1 0xfe133)
(br 121
(pk 6 20 0x9907ff6d85bd656a5e8c13ff6b9fa608ff678723e1a2d89974fc03e7dd95e6feb84bf88e44fec99158597)
(br 192
(pk 8 23 0x1645c48462e5b867bfecc7ff2da384c749726d583595ae3365d851f0386dd4f73bc1ad362e9ec651793591a58a7fe5b7c6c41709b3dad7fd8565ae2688ebedc17304febac79bdae8676ec3661d0f8cf0f6742433b7c183d9ff0efae18b5a31f1d7ff1504e101baccc3897ca3dc04766dd8a6b3fbee33a3ec32666aa207ba9321e52cc7d18663ac5ee91b6dbebdfd874230fff67beeb33dd840e66db030ee5bc6233083a4c8ccad66f199ffba3fd99ff6386d6af1a3f2c0ec2e975919ac66d6aea5b7c3698665319cb59a715e3f8d3ff1d079ee25e4c1f538b207a6e4d6a72316acc240e179ad9b0bacedb7bb5b44fb979d7c7d973f)
(pk 9 30 0x28b7c48947fe7ff7d9efd571a330b3c9d5bb067edbd47c5c6c4b6a707237f47fa452dad0aacbee7b6bfd719bfff144cc267b82fd73297b6c998b1445cfcda6d45bcf22ce8a30e4c849345d39450dab48af615bcd71a2f29442adf01516979b104c7eba1f05c267bbf56db1e9307d6a3affa2cb5cf8fba845b9ffa4c76e9069ff46a0f83d9edfa5a443a93077fea737b6cc6a2692451a8dfae7fc2e91eb11ae522dffda4ca1e03c98fc69cf07e18759f1f3fea775a31ffd74348b3d4fbe3ac1e0cffef90f3c0ffd5381e590f284ccf7b89197fedb59818354e96674c0fcffb351530ce8563c3aba26b653bf87e1a0e44cfc93a70da5b1eaf0744c5b0e877999dfd5387f8b52d6bd4ef8cf76b40413fe9f87a4b4237a63d13c7fb1574c1136b4361f8798f289eabd674c8b4058f39eb289fd5b59909669c762da3a5e8c5352fa24cdd0b75b9e4bc8c57e3f7c1705d8c9675ae982461725c3ad90b2a9ccc13dbbb)))))))
(br 118
(br 161
(pk 7 26 0x6d67b7b2837da3fe14f4d62f2c191de3fe05a34cdb225736ab619b586edad3ec7d1fb4c2b07c8ac28fba98736798ceb54bcfd730cec27505e7dbf5e606a786916b77e25d11cc4c040231bbeec77c9534690336f795390db65e32fda89944cbbfd4b3efceaa74723cd65c7de32f7b3522ffb7e6f65e236e6cae416b8caf616da19bebde2f29109bfe867cb60e8b)
(br 145
(br 139
(pk 9 35 0x2ed9e378784a183d03db715ffa1787447dd7bcaf42ace089a0b3667867aef6b5aeb25def75b6fe3ffdc73240f0231f2417b998fdadb4336c243d4894f3c3f90405238be123f9e1fb58323e9dee916a9af34301ba0295a7a90c4b2e97bdbbacbf6f5b6633f56acd228343e2997dc56a5f9add66f669ea022d3698d32733d405d65f8e4486ecdbb049eecba5eb501669eb22c7b6dff369d1d685df9ac7d2fc04e6c7b6d974bd6a7eb34f51d0f95e9e36aecc2a0b36e92614f3cf0166cdb4c8c8924eb492ad29fdc8adb46614dd9a09f196f5fc7ffd48e4dc6e86573cc0a23bd59b7663d9a74ebdcc9b8fa9ea197e46912b4df4fd0158c6d7f6b437014fd457fc7f1cc5fddb356795eda59736eb51a8fefd3ac6e5731a84f4c97c0574919ca45196786e578facbc145fffcba22bf8aedf43ad048cde56cdc457586864effc7b1f1ec57b1d5f71f60ac23f8fad680a7ded24b905edd6a349779a13c697f60cbde7beed0d9b370fa8c8e82c18e6575aaed09b43fe6c6931e10bf1f07bfe8641923212b8bc89ba7)
(br 135
(pk 7 23 0x4919740ddb4888f0a6fb43fc7dcc1f6e30f81a1e81efdc4bfb7598255cbc6998fa2d9b7bd0c25195e3a7f39b6d660d7511837ec5b12e2f761fd766b0bd0c34b7d626e5e3ba8e986908f8bed4dd9ab52baec38746e46a66b0e87c7fc5451ae11a723e4d4054e0882fbb430f)
(pk 9 32 0x917f59b8f80eed4d015c59a912d83e725797ecf4dd662f9765d914b9d01334242f3dc37014967968cf4883ea69d37a9a78d3d7059eea7015d95cfe2db38df8f09e836686bee1b95e730c7dbf844137ae734dd3db65d11fba26d2e390bd3c08dd848e6195e0f931ee7a9caeb301214604b83463b757b5ab5c3dbde5c6db88c22425736b78e53cb13faef8f42616e59e1ec23350c3bd0eef69c80a0213d6a67ea6e0f47c368345c7d9a575da8925174c5da5dff14d8b49bc5b91b52fc7a176320c34bc604ffc32e9ce12ebfe1e23e5f9ca880b0dd171c100eeed0bcb624920bcea9766a14605d1ce33ad0f5c17496d534361db36d85cc9b89b87d325caedb75807ade170959dee5736ef8c3ead59a0cb30bd7ba3ae15f5dbf9242094902750eb2cc0edf790a300d8c8e1759a0a7f1a42f629464ad49a9d4ae1a20aa203b57185c99208dfccd33b74f6da5f1b5a2b715ff0ac5ab395d974bd6acd2390b98042da5c3ee2bf8180a9bbdba490dda287)))
(br 176
(pk 7 19 0x21a65d25b6d19a9bbf8fd728a29ba76ee99d4e726b0bd75197d95e1a39073ecce01cd8b0b645da659bbfe0273222cffc1d7193287b43c47e4483248ffc5fa6eeb47dc8b7662d8774a78057fd0db4fdc21f44365661780a4f2283891c848df22a7615992d155ce666cf)
(br 139
(br 101
(pk 7 21 0x41cd6136e5d634dc053cdc171eb37766f3f482cae216166bfe0297e9bb3e19768a5d334e776ff991e191f1f6d63c04f575e42a6b354beecbf0fe4241663bb23cd2b8c6de578cf7f7321ffcfd2ec7ffa08d51fbb37ed48bfe3fa988ee63ea6ecf7fcde91cd6f439c37e97e7597)
(pk 9 28 0x90c6179ba59ccfd2bcf3cd54eb3b49bb93fbff7122b1e663687bd54cbaa63e9fab20d2bb897e29f1fd4d619dfca2a6b2c6a73a711c5ccaf3aeb0cc3d32912ff6c19b79b6e3951c7c91978e69951cbad44fcd29e185362f9c119c6f6503c3b9a8f849ca9e3c607812b9ef42978753f681d7366dd4b0bb185d63cd49eb11e36b07ab3bef365d18dfab7a305c264f0139594b337edfa995eef8c06b7d11f5059ef25b9a99de02b3647050132c82f351f4bc37cb3398d474730460aa63e95c2313db318737648e62ffd33492e7c436b993cbfba460280c64464c6de7f414ebdafe8facf2ba48de1f37bb1f62f532b8fad6976db9a6f65caf19a9d942b849fa026dde1687b4bbff5321814af65ce658cd330f813b405105ad1f45c856db515cdb767479b6dd8095e569fa4296bfecd2307d24766e6d2ecff9b9e105332bed9108769b4cde699532b871a9ad6b99375a95d4d8f7ea863e95e72469111a79defff10bb7f490144136e7983ef3923299f4af1cccdbb6f0be8e1))
(pk 9 33 0x17424e60f26e1d6607394df687338fa4de378981e7e95e9bc7c3ac25884d8cccbbff03b27fc26dac2f2b83cbf3bc5dda92eb12b322ec9b6d40f4dcf7319cad4bf6f74905978e44c8f9d65dc40d9b221e68b21393599d97dce6912cd9867941e134ddff035d860b3b9ae83c8427b51f278091f3a07d6bfa5dffba5663e4bbacc16f0b1d0b93df68b7fc7fa191c856aa68b4054bd76e4cb2203ecb29fbc4ccbb5f8264f07a450c1dff39e6a4ed8099b8d604edc2611b9d36a3fdb7766d9104eb446abf6d2573a8ea6f8fb7a179944cdafd07c9123e1307ceddb4ff42b4f6575365ce47dd9b6d52f1fe1c60d54d6f42f730484d4eb375b5a632148a1ae307d4d3745e69994f886802297358133ee58f8bfdb2656c12e1614dc5a5ea6011c937762d97c919b897b31b735cb2cc970e397be18de1a0709c22be9cbb2d83e2f1824ddbd5ccd971943e1337a1a9a6e8b077fd24040df79a137c487651832a44ad47c050b9c9faa6056537cd967fe6680485e61db759c72d67b99995fffb3683bf80f1f3afd54e00870f7333974bcd4ef8c2f35a5e2d669d1feffaced69faa68642e603d7f4eda997883c0d14cdcf)))))
(br 166
(br 120
(pk 8 28 0xa7532d86eeccc8a5ab1ea6a71fe064f5dc7c338653ff93dfc87e99b34fe60bfe0d5729c894729ffcf49856efe45b0b7d1c0f8fd3304366de5309f46f659337d174bb196517537504ddd79a5e930da494c36e3197141a4168286e9262e1590dd3966a7f205fa76a745de57ce68ef45a1b7c74edd9a45daaf697ffc8fad43dabcfaea9dfdd22f8ff136494f1d23eb50f25cde61b330e3d22cf1f33e36867fd15940c1a0e5b66a11081579b2fb69f6d27ea5e72a691cfea793035ec7eb8fba865d3319b76743b225b679d8b2a6094599a75e6bdb360888bbb4eeca7f2531710eca99adf24f0bd367c5da16f06cdf1f0767dfa49e52d43819f8299661c8bbe4f8d874cd4f1f16a487418179fba47e2c67066efc2cdb5317296df23b99)
(br 180
(pk 8 28 0x5de51fd393d9f7caca18fa9127accbb4233e4dd3785d4f63c8a5b31a9eed96581af28bd75669376df27a5b6cc8043bdb5d22d7fdb6061fbefbbe359c9e6fab8d0a1c1e063a121ba186db5b7bebab39fcd64f7fc26cf48a5abb568b02fbb75ea6bfecdac96df2df779076ec3a49d6883299839760fbe07a2fba4b56efadd4eb2064fa631e13db5335b6b5d4d0dcb686ff81a44075319d973aa9a12da3feec94fb3d4e7613dca4519b1482cc73e5b5990a8ac874388a064f21df18cec2433c788b0a1deb81e2d1c0076b6cffbbcdb76a6e53fffaa0a631f9442f5332907e4ff98d0cf9ff9257076ba164c65d72f6ea1f)
(br 133
(pk 6 22 0x8fbe574343ba1ea7a63ece02db3923b693cce81f0aa61d17bb2b41f6fed538ff48b3dbf)
(br 161
(pk 7 26 0x9628f5e518f8ce537ea5e62a3e523e471716c6891f6b4bc8b17bde06b235a88b9465acf760b9ad6b4bc2f53c143a8f9d55a7fd087be2f6e4ed9f2b823e56b1ae3eb23f4942ed11d2fa256cf8fd96a6baf06a47e648445a8bfe0d53291ca855959d25ef2163dae2f6f40bed8295ed4a67d65cb107)
(br 136
(pk 6 21 0x7b7049c8b50c07c7e456a17b2f6db3c8a4f1f85e0b87fa2ba9f169fa0d4323e54bce84808b50d8f0691d676d8fc672b4ef4bc5f7c8fab8ff276b5d9721)
(br 176
(pk 4 10 0x8fad4ae1859dba5ecd59716c5e4765)
(br 228
(pk 8 26 0x13f9a85ed36750c2c5e9dba5ecba89847f17019f1368e51912469967cf11c4c8aff8b4cb1f30a18b4c147dab09a70e9f841969223977be121c0eae2e84e7d8a92968f838bc538fa2d4e574b0671f59c38d8a5ecaa333b44fed4c9dbb3d2c7e92450bdd25db3559cdb025685ea7df1bf3276e74e522863fc5a3ebcd97510f18522619f53a4987283770b1f8455af46b764319c598a1cc556ed1f486242b23ffd29d453f32ef06a2d34d)
(br 104
(pk 5 11 0xbc6bbb2eb919fdeff95d8a56a5eb3b0c943)
(br 94
(pk 7 19 0x6f96574cc741acf65d2f3b75100da61291170cc330cc6b172cd30ab93a5e75ba5ea8dd976a090dfa0baed16767c339fbbe6f8552f3f14ccd22cf7fc263f4193feb60341915458a2f167330787da03d66d5b36b8d4c7f3323509596feda7)
(br 234
(pk 8 25 0x15b1f37d7661df8fd718ca960acfe12824f1de75164ff9904bb5b2899a287799fa2e6b0450f05a6510f49f8b115416ac02067e913167a6fd9c9f08d4ad3f68bf84b56bbca3ffbe9e08a061f7e4a5811f969e3e074bd4cbfb1f3f437613b727f79da415d22ce7da6585d1b51443aecfd06a8b368226ae5aca48faf7be5bf3e1967f6dd19ad45e186ed17b4178296dde48b5d870276aec1a99a9b2e3eeb54d)
(pk 9 39 0x755fe50430b3597a032335af6db354bd97651d3a85e37c5720a0f1b7bec56af7e1ee56b6f26df7e8a2aed160f426c7982131f2788f879f8994f5ee33878beb38b5ff63f7df270b2350a92e4f1fa7e067212868b07b4d9e1cd61668a1272c7bccd6cf7fd6727be47e918f81976dfa1a2e9bde572b45c91228357b3b719c38c5a6fa510e20819ca1bc2f2a5e23ef91448d47ea79a9d798ce97945fa1c6f795a2e2f60bc9bbb23e66fea1a5f967c5d847b568b7f50c8f8bd2fcb4e037bb07a916784c7e5b4328b070660a5f249f1df0d8f59a99be1c63f7e4a459f8419dde4fdd88b1f97b4ff8fe9a33c6613488ef2984dba917f2c1919de6f791a9be8ba89412b4fd9f4323eae53c247f282e411cb7d0d9ec21c9122e7e581d945e97ed0df8fb0b1e91daff83b2f24934dba0addf039f81e4a9c371f305bf65d750c2f24ba83a3f54d9ad131ac7c7bc148f8b9763705d621ddf82f746727f09770c1760ed4b12c3fb6bf43c7dbd53539995b8a77ec7d972b5779415b1f1ec821e168a9f3bc2f67a9c7ebbbe33cc91f4cc59765e1f81b0a5e96df8ccc165d75942fa6da89f198e98db6070d2164ba48a5737d9edf54e9624b3f7cfed435)))))))))))
(br 170
(br 145
(br 109
(pk 4 8 0x1841a631f9096c663a1b)
(br 119
(pk 8 22 0x759bc724dc1f742dafd089bbadcf394ced18e85cfe0eb939d1be34bdd6173f8ed38d8618740f171b3ac461e042fe1a71a486c1eda875a3722d8b92e9c61b3329a5e0f45e3cc787e4dec91c04465a7bb0a64269e683f177994d8cbb24349b809377391c2e1e8a3f80d9a12c9d65f186e025b4bd448c76105641a0c0ddf92e4bd05a39621060aadc02e4b613dfe3e53a2238bfac36369471a4ae76e7537f4c1e3ac7c8ba23a9d634b351c9deb1619e9bced89d6b62e0bc731fe739c8ab5eb38ce3b371c9e7d63fa2a19f8bacd46454de4ed)
(pk 8 41 0x1ef235ba049cf858718354c97b3e2d4595e47d1a180b1e19d147d99ddefd53796b52f23e2f735798b85d63dfaed03cfc8c762e63da47798d6d4da47cf01e373dc04af1d8b4e5f706a181b1e23e7a5fbd23eef2450689b1a48c5ac7a1b3c678285a175b1fc7c6cf8fdd926d2e9de471373e23e3c8a2d36cbcb63bfccaf5ab3faf1fc1a31add3bc2f7deb527e0ade90445867279c9fa6f297bcc4125f6a1face3e59c14db9e023f9ee8afb9b4345d8a4f8317f8f6f4b6636f08c74af229fb3f34514648d6a07bf9fd34050bc5b1fa105c93e7843586b16d3517dad4f70166a0a19c4ace169d1b7cf2c9e821129ad8c68327ee727de612a2fe87758afb8ecae06c2c792e453786c1b3713e3b7793b7da47c355b9d46350cfb5b49b4eb5a8ede96c0533)))
(br 139
(br 173
(pk 7 25 0x9b974979ab24f59c647a9cf723f33aed58f133773c6642863adb35b94675366f5b3c742b0ab1e0249db29efcf37b94f9cea391f2c840db63a4786327ca4320a674e19a79664f763b48cb6d7b4b21eda227bcdb532cd4330286e6b5b51854472f431fedb723ef69c2c7d3ee1c98cf6b63226effe66b64c4f73c597)
(pk 9 26 0x4b00f17a8e9b93d9e992fc5d4d6290a5b1a8d2de9bdfd4f3396f47fb1e1349b3dad3bdceda3f0154d1a486321c83c5c8ce7b2eeb29e3c0bdd1fd90ee28bf599db9df70690599b45e532c990f131445a9af6fbacd8d477b4b9d4d1a4939642c653532eb29e52673c7fb5a5371e3186a134983c07a4c77b49e3d36a2fb81ac93d8f0ac263f535c5de4dc37028e4d2398fc1431ad98bc7a9176cb738e86c3f97e9ed3ca25830db85a64462429b1f1b6833f19f99440f2367d309106e87eda2b25a89fc755b88203a753751de4b8291d9e9bdc6654b421143d8f67974eb37658a5d237c609b2d1f84e566c76fb9ada7130411be981e55114d8ed9b53acc4be28d767f5019944c473341651229ac410bc7642b223a77c63a29b599bc9fb61ef2c07e6c6091acfc9bd33f9758c82dfaa9e488a92538fcea451da6cbc417b3587dab6c2ae297a64975387ec6968a4f085b5faa9fde6f3f5cbe622d193cd))
(br 121
(pk 4 9 0x3af5d46cf7ea090f9a7eb4d0153771)
(br 140
(pk 8 22 0x5333a6ebf72db11f3a90cff4eb6a65377ed11eb56a2c9cafdad5af10860e9d4c054656ae3ef5d0fc0291b95ab5a6b6519b7847a7845333cd1fca7b43433c780f9a8a6d610150a465f8b5ad1f95ecacd00b0f3c2fc8f99d161def3a80ac553916881d9a66e781eef1c8155bbdea73b335b70914360d30a3a737b3c01569725996c36bb110ceda22a6ad601d39bc3639b32228576a1679ac3a6cd764b38b00a8fd319b3747d16c2cf5980bad29afd9717ea6c2cd2cd14cfd6ae33e81e393397f44829dcb)
(pk 9 26 0x1740155e07da22cb10c0b4d1f69807adee8eacb891441cd34db342475b602b8bf83504109cbebc5b3f8e86c1a032b2754cbad7e104e59a131785bdb1f0fa84cd22a1ad404af61396d3ae51ef0ce748794360d09da62876cc69723e88c3c010e0f6120bcd3289975d42f3f9c50a380e6f07b8d94335806cc973048c36ca4566cdc579ad0b8deaf8c80f19069623cd21c9bcc26098743bed0a3afc7849c9181cce6627b9b7423cd01ae87424bc678c84717a60ce1e6fb459b1e1c0eea93fd46f2bd267296864b13633ec4771cd2bf3c3a0f6680a0246864266e781ae526ba05b77354d7d80ab513db0139a7fda9b8e9b5bc9bb1a4cdb8f431fe0df8bf56db3fde7645845cd1353fe55a97e9bb09b51926ac32c8e0cd63a179cbcd6663530d32a5cebb2db1cf1330db3d45274e3f)))))
(pk 9 31 0x12ec99838cd83ffae8b41f5999916916f078d6af22e59ff86a722f0aca31862c370795eb553b88681c1ab224f732e6a48c2068bc5a4bfe4149a8ec7fe127d3ac3e720469ccd1f5ac46fff1431862ec99a8a0f9f3fe8b2d76906a44b14322fa895eda0efe0fa8b3d56a2e4d49e889eea2bd9232d66748707a9c33cd0cd2e19890cd2384fe07597feea4eb93e45fbcfc910ffff9f3a7fdb50f3cba7bc0fb7a7b6d59912c4113deffabdaff0310545cfe553915252c7e99c8b22a4a591a192c7360f1f23eb61143dfd2447fc56f328256a443c0f471f1f746bc7160708a1ffa45991e7b966de2ea311d98641ee8a1efefb15b6a11dd9163d0c473fb40f5159cb60e0fb7519151916c91140e1ef503c11590f81dff3308518c1ff51578d6735bee57ae81ffe1ec23c052224448daa17fe7b809fa7b1e63e4eb8db1f3162c8b72b386ecd5d07cba66d71b43e3d226b7dd3e8647f88688c0f3c0f8b3741ae59efb8181e8716b1e86333a7fc9e7f43c488e9cba48c9c3be08dc42a6f0716b7ce6e8beda633fbe4f5432335385ffe35ffe92066f53b88cc2e2d07ce41e76eda7af5ad4d70f4d7cf3dd3e0d1d3b)))))))
(br 159
(br 146
(br 197
(br 139
(br 171
(pk 8 24 0x1d2ca89f74cca0c24ee07b2c84961a9cca096d53c99267564dee3d55024bda53aca361d4b3fc875e4ca23c978ea47dc332845f183d847547a658eabb63939688e1d72710484d6890ba15cc97996181b68fe4429311ced8827c648bf9d0b618eb4e3ad6e6de121e21d0336e42f8df28892e7717e7e96aa08b083f9c4bca25e53f61a9c4c17a26f4f54c75bff29c89b26a0f288d819c2cee2d25d55647fe24aa76133)
(br 169
(pk 8 24 0x389cc15cd12afc4acd71df51389361a42b5407f6037bddc39ef96e1df938a13bed314a89ddfc0666e3c58df398308877c581aa9ec411428b72149cb1dd373985545d6e2970c1e437de11ffeee72a999d65125c9b892d270c718751c62e1affa6637d26df728bf535b3475f96adf7031b1481e97f818befb9fc4d86e9a04dd79a7399bcc54cd289d17f1651157dc1526dc5ce0b99ebfc4afb2fdab75bc9e82a3db70780dbf9ac5d840d114f1a1bee20a4ed780fd23dd754cd73a2df61125a113517c741e170451657a1b9e5)
(br 166
(pk 7 23 0x3d6a1f420fcd14b430472bcc7e1da609d39275b9231645efcb23a20b7e6f57975ea7c7343aef0a4be3afd03f7c63c6710f7d3b775e996b56aa4b722dad8519a1e867257b1e9c6b5597cbaf0be9106653a853bf9c522e1dc7)
(pk 9 30 0x533a7779a44532d331ab07be088efcefbb892355b6bc60f0b5ce73b971044d653b50ab34cd0f19ade15f30eed8745b221697ba2da065e3a675d55399e505a0ca53d5348a8b6c6736ccd2d6dcb2ca73e4769aa94f2ce2a7eb28afc1cfea7fe2eeda176de394e7226e0d65f24642b4e6336e59e21688f7d8114ba89999756c7066888f2d5a8e5396f278c1ce5e7332b89b596392ff733658ca66955473b784db933c19634a9afcef0ac5a762b53f437337090b7c33f38bfd6bc749652a73f7dc66c9f11bd28cc5f259e611770fe6e008bfacbd45c745fff5ab71e83d3b85ba512e6be5ce3a7572c845af8b16e4d4fe42a68d2a613251fb574e0ce907d06599ba44414f4ea6b0dcfb3f3bc5d9ad58eec2df9fdbe3a3ca984cae3494d39087506532d440282295c7ac3adfbf6155aaf6524b0bfc22753ef9ce4a6decfa34833fdb6975e5b8e7bd8b42a53524d8673eed52c9eeacea7996e682609afe2ce716d38fe7510415a7169c9999a37998b528f54b4dcef0acaf5a86eb0b08f071f58e8cd6be88fb56ffaaf19fccd7575854663c8197b52e7538b4be04408e68fc2fc72c3))))
(br 118
(br 171
(pk 7 27 0x1d1bfd54882088553c6ca960e250c8b5b607293ba585cfd16f0c1b63b29bdb60e2d4b25db71e5843a317209a73bcd30ea164465fb84cde9e8b4722f53a8f331bc66a7652933438f3ad3f553a10ea1831098e91310445aa710d9433f547f1)
(pk 9 33 0x52288d9ec4492e2ff539095c79b25972579d7dcc7593331e113af0985bc33390f0cd9b952c0be273418cde939460ce1c677895ab1e727708faf84c70d54d0146fceafc4119a0d0866de51e13627291c580cc72af5918d9bf7cd76531a8f25d3c608a9c0cde33130e3dbdeff2c9d2b90818843cdb8e3be22358b997a4264bb7e6bef90adf72fb8f2472209512963c747f87fa44627e81b97484dbf1991ac8705f90ebb94f42b66a641ee44fd5309a9a1575e313bc0523db14964ea44fd5ac987583488cc1ec83d23266fbcaf463ac3a9a153bf6cb53a258198d654e29c3d626c0e660156a5b9ad4446de759d4b8061c06de122d09a135c130e6f9d7e8fd936586213289b0ba3246a417d114f5e51209971453a148d454a1931a84c4148b15b7ef328bea60f50d22a2d76ddaa0adf8b70ff3f522429919d6a57a18827417b6c8d4d215aefb98b5458fa84a73786fdeda4f50bcc2b690c48e6745bbeebd9fa045b6627780a6350ea1bb8cd940d98b088242a3488dbc321a5eaf1))
(br 109
(pk 9 33 0xf96390f123459c5fce2aa6c1ed761358e35bbfadfedb6ba188f08fedb43b271a64b53cf31dac9790f8c998e43e2d58911b5d0db6c261b2478b2b70f2c9379a45afc30645fe8cd9e2461370c2f8db5cbf0618ff263cddf183d4f34bf436dbde2fb5d868897c52a8b3848e5a192c9360f2ff9c11e4bf35e6865ecef0674121b73ac9cf7c047e44653726a26f065be7a09be96c8c18bfc248b7f6fc12a63a973335d1656ecfc378c8b130dfff2065b7dc8e7553330d90650c1126ae2559345826d6e731e518a5e4c682936b539749d42d8b4b3d048c18b1436295cd7ab37fb6e5288aa886332d39c54a59e5723c2dfaf6a21790df708bfccc0d2e23db37e7fbc66ac0d16360f21c984c6b0995ca44da5e6ddbf319fc6606b2740612fd5113ab561bcaee33418e808e5137ab3939aba6bd85f1b1b75266ef99a1e1361dcd6b97e97a64e71c37d068c0de6b985f66bc16ace487c64c43527271d2fc1f9e133f)
(br 106
(br 123
(pk 7 20 0x37ec876fd966bed26bdb7e2d3ed26a4371a45bbf84c437f0b84fee638781e5873f7be4d754868c6f44326ce5ab467065bf7491af791ca1963fa91c260eb35d2134896365f65fe75060ce26a3d9e29bd937722d07a1f4a7ac87ae79c883c113983e5)
(pk 9 26 0x6f862fb149aba544e76b390907d6b333cdff2bee170cc4c869732b19f63330f3d91fdf2aa3fd47b3d0aaf91df718b2c9865cddfe330bacc583cd519b3d64e866c3458cdbd196413d646089ac312dd8a756fc26fb31965fd16ca3bcd909a45d2ca1208a2cb5cecd04f8f4183306978e1bea848c737d59b937a6967e4e7297cb7d4998eef7d80a333f8cd1d16e3ea9af9231c9c6719378a6d32731fe16bbecb3c62c7391e8641ea5ec7b1ce686e923913c17ddfa98d850dd246a68b7399bdc8a58f7dc74d6fb319833fa9bea2d2e0c446ad6fc48643749c862ef014bfe74dc3c9fdab37be54831e775334779fd2f379d54d8663391889b678eb2266c580bc4262cba4df48322f9d8be37f1d65394444d949de02d12c89219cdae638931ab289b39232967832bec7330e3140dbfc5b8ce6e59d7165fe890c1746996ba22636f2cdec5a8b2c89389370bd93fb586b31b78f35412d756ebd85cf4137d07a3a2d556d88e471ccd73df))
(br 103
(pk 9 30 0x33d2f39f132d13f5a3c1b4d42a6558b928d97381bca5a5112c5cede37d2d0233c6650461836c60da5c6db99fa8907a775125e4c661e43c8652132ca3c08a5c2dcf17f085ee6ef3433820f4eef92f1d67e3826adedf585446f968b25c44730aeb63be59e8c37fe539169e5f2dfacb3545d671759d63a59620f1991c888c2f98de6b5e3fc1f944c73f0585bbdbb9d78d17a47b15ae122ee26d8afd5b62085e0db9e91eeb3a8fa2dca4454877b7d9144e645c16573bac8983d0437a47b9ca4b1ca247cf05c312d95b41f232609844e0bc7388ef06a737119e57d962b27a088c22eb57cdfe39964dbe533c645acb9d2f39a8b7d0d26fb713ab7e2dca4ae46c6d663b3fee1b7e2716b38efc5f7dc75f1be426eb6b9f87286487bffa95d9e1b0d886f464b844727e571d5c66f8d847be6dc2f4f1b7ef413f5f6e37f563f7829e3705ad99ad6f2df41f7f567fc61c91be3fd5b693678fd79d44ea4b94c3f78044be3f861b62bc1eb074f3220df748f72eb43ca38b791cdff458adf83d9f4ae5258b2c445225f7ff237acf3567e4691519e3fb9f735ab8e8898487)
(pk 9 33 0x3a246ce686523fcb2db14e72826d762bf51f5ceb8c416ff39962e287f72f726396dcc61fc372e22c206dfc66fbb88e9ca5c916f6fd125a30440967bac5f629cd84c6dba2464ba44e71c84cd2886ea683ce6cd3f81bc91d227236088ee79759164753bef335c4c13cf21e51fc484bb1e2826779619fdc38fd71dae76233d2ff50ab14662dceed71b3d8926fe23c249c33a95ca2de348f3e847123dd7238f63efbb9bfd215058f49a8273cd78628fbc648f5999d67d1dc4c96d76fb6dcdfcf91f6324dc26227266b1dd2776f9cc778b63ff5a23bd54db7ac57987038440e6f178b11f4f22343644b12c369b9ddb6e3d910992e5248adaf6b39a6586e76f8e9952c5cca4d96714defb96788bd85fbfd719492eb246130799d1216b2c8cd75a5cebb271eb996449fa593108d2e7d0e6b7d964cc36520cb217293f))))))
(br 187
(br 141
(pk 8 27 0x5ef2c300dad2876496c621d4bc5f09ce6cf4337f8a6e4dd24323b0a723c3c60f5962f90b9fcaafbfb90918b5b2978eb560c6da1c98e9c9d6933e9fdd2172c72f124d3d16b6d6707b1c8c94632c67a6e49eda181f106a5f92b148e921c8607db0ce74d672358781d181f39ae9717c62da8b4c9c84e12861c94868d6763cb3d64223176ff07b880e7df603bdb3df7df)
(br 181
(pk 8 26 0x428df2f923d57f95eb3c330cabd0a15a9a5a5743a5e83e6e17e743d01e6718da81597a495fe6a2143a1d942f371895fb62bd6ad718f39e63121567dfda1b70db28e81892bde0b6b9db66f59d6a2f174383d2bc66ca2d6b848f3ae2db5a8c5679784c9b9085cd606caaa3fdb59aa194bdce7e2c45696bd7e74e32f10ed6b4e7310eb7d8eec43a7f8752f057cf671820ebac76d331e0988bf3c57c2fc38bc4a5edf85c5fabc848e0f5670988768fcdedb5ac58af2cf23c2ace2fa5e632b8ad73f13583c547ab892ee47855b64c5565931af8b355d1fb7ce39e334589c4dcaf798ce924a3f0ac32cd52f4678582b4d73)
(br 101
(pk 8 29 0x530ef23c9bf4a59054a6b79047fc8773433ad23825787ad70490f7dafd6139cc5d60896c90ccdc8f372b85dc4277cdf579bf7b128d9d24d4d6c674d9c2be6e92743a7e09960385e999867134f82e0e4ab2178552c7e13cf0744b56d7ca0d897a4752c8d42f098fd94c65773a7d256719ba9ad138241dce144719c1bdf43461622c6c89199ccb2742696578bf3f0ce7c2767968df9b9dcae4ddbf6453439b8b8fc3606e673bb342a574c86d160fc52c0e75f4a5388d2cd09e78339beb475efed10fa518704e9884e26e5b943ae2e77364e3bc64f373b917c4959a966b97ed61b6d1f9194ccd2f09d3e7ce79cf1c0d5264c3af343aee0ed72ba54912e3bece25a749820e7562abe17b5647537d8fd3e13b5e2c592d931622d57b9fe3)
(pk 9 35 0x9247514b9e8ce8b09c639dcd6b8755e865d4b4319cb11209ca18a09e6e5593858c5ce0d5c4ee573aeb0798c350bdbd6b52f63c6718b690b9adb3b159cafebb9c26139cd0ca69f65e20e99d0cfee87f8e42094332c2cb0e9d34c85d6b3a2c3b0a432339dd938cd3a1a8379657c92190dd1b59d2593a0f0cf0a13867d72cf38776caf0cf247e1c850fc36428acca26c73a47541d015bf53a29646b56dc98eb02b3a966593cd853bc8ce9e47b5d0d28b3f489bd9cc9df213b3daf74e162f45f04e38e82439981d04e54b0fee855ad6d63c3785217ad67498744e0ec2ebb58cd9e17f1cb45d26e079fbc12c475b6eb6d45c295e770db592848371709d0d9e0fbe6f93d49136339d8a7c0fdfba1dc73a55eb209d526e2e0ec94282a1e2425ee8d83b64af0e8fe6624b3c4d7130daa871ac24669f27c6e0eb3e50842f74730e5793f958eb25d5ec8e589ad112baa876c890e83acb8b2a8f59d2fc61381c942e5797b7f591f8ffc5670e8ff7d3e9e3552ea5d8f9e3e35a9d4de181d0d19c4133acf1f9184f27f7))))
(br 87
(br 139
(pk 8 32 0x12452a40c5de09dc2f104ea470b441513a9f4264de9dab66bcce94e110e8da64a7735521079771f58ab226ca46692a74a4324dde242ed817bdf4e177589b63dc407f65f925dcaf0ea54ce3bee7124b5617f1c36179cde6748486955e426e47e89cc7961dcea1818940f34072c961723fd8e59b243b8e3bbec4db35546292bf62c9834a9a9eb36180ee90f8b6d25f742b7d8f166d73a8977a40539e1873edba50db65fd90eb728d53939d098f4e138bbf62e09c9b29e2c37c966a9d0d38ce789cefb7101cc9d5458e49d51d2385d74f7b3694fb13bb94e771f49a9fd454df6470b95cc15ecde0b837dc4d52aa99e1)
(br 83
(pk 6 19 0x31d261e6a89b6fd3b5f7f1e2c277d9353a9578a9d263fc7eb9ae85dc9b6fefb92626538326e3326e1d2d74274992818f2134585d1879eb)
(br 179
(pk 8 23 0xe3d39a74ef9cc2f37cf213dd29fcbc19222fe6c9376f9986fbe7dedea754cd5932739a7a063ccb3364c263ceeb0ab77d8cd65376ad548e17867106f0cb384bf4bdf6314dc276ad2d085dc294ee92c52fccd3b9ca196da1cdc8666d59d226138a5cc97f64393218b9bea63149e23c96e435d08f42993bc12fd2c660d5d2c719d3d5509f59579c435d74efb35c49bd11477f9c9bfdc93d6428b335cc889ca509c53261ce9022057894d919a8e137fc78ce3ab398f20464c9bafc529e9c97ec55192df55098a4cdebc7a7)
(br 145
(pk 6 21 0x1363cbed8acd7dcd65211f6ca52eaaa731d29b78f28f7f168743ca71395e6387a6f2cc35d)
(br 174
(pk 6 15 0x31c6af37a45b276c0c7931c75c8aacbb66601999481e89c64aaa5d90ff651c59331d66a5b29491d469c77aaf38c34e331d0f46ae9a8839c9bd559547c3)
(pk 9 34 0x617de4a5074999ae617651cf8bed7b4b1d4bf628be57b6de0b36fd5458e9e9afadf73909e49754908745c1ccd7349b8a5dce359cccc4a614bbee723a0ebb0cc736e1a52b9c66e2426f1e41e226bb34429373759b70c4c1beec30747308cd8ea206e34e129b77dcaefd4a63eec14bc8f07911e26b657590e58e7e30e916e44c5bb66dd38f35492748330b04b109a7a857dce4fe8e50ad77dc1b1e2ded90d623c9c7a46747838198470b5639d71d62bec3bc55f0981107929714c1b6cd6afa481ec97ad8f6293535936578c875cc1eaa7de8a588ba3c2707a7a49d735e3845969f282a5d193ef6c8c92efb0b905cea29785e60e1c877363cd6295374b1d4e742f9864a14370aa8a59ac1fac53bb9e5542653bee864371e4d67229b7d99a4abd9aca42e3ebecafd307464260ce6710725539d03a38e68aaa5c335c3c399c9d9e9fe1dd9aafb147d4b51c217739626b434f4848e0f0731ccca3dcc7909bf84d619c7ec18f1cd3ec7ae6c905e26ce8957e439651130762c9d9))))))
(br 77
(br 227
(pk 8 31 0x3df4f7adb667fdee86c3a9a94d5e0f66c4131e2242d589712f4c394dacfb999744c19f750fee2e330762bae899ea2889adb5b6576ac26e2ee1d0a73c4d381c3a0e3c8de50e83b040ec7079ba64fd724ba06120f6526a5719d4ef046e63c989eeda4cb2be53b1ce7beb386e13499f843a71f39b259e5d762471d0ba5d95c5f19f633b046613843a831e4732d4b44429db0225aa3d245f1d5ec372665a2054dcddc5321b9d5ec670a0d8f39e1e7ee0dd370f1c4ea1b9c0d161b8ce9c3b73bd61d0eb5a9db68894befbe49e3892629bb1c2a1dcd0eed2673d260f03fee24f30f2e2ba1dfc649681b91e3a570e99cb5029c46ebd9b67d96c30b4ccdb25fc12e893368f048b742b6c5a5dfd619c776e19f)
(br 237
(pk 9 28 0x3b6c0eb324df290dc07b207921e71c26574bdbe9125169ea9e6a1466130cc4d3862270cdb61e12fb66f874bd73e41c194f94293a078ef135c39445c3a3731e2c4babca733650984e97d6150b8d2a695cdf64dbab71361e62257849adf7213ad4af6133ae5a1919a9e1947b1cfb972614c245f7c3a09c7e2a26f8d9bd0a2d048784c8433ca444398f26979e4dccf8667ef9ac371f4c6afb7ddbd37ce9063ab5a9a0ed737f1c7ec994d29a716ed696b0ca2d334c7e898753ab56d5d6b8b43ad775efa8f45c926e621d09c3cfc772e9b66f7dc0f343ab1336cc92b99a924277e253e714eea5ce323851e9700bc69c32c8ee382ec712cf19b2e11b63bcb4028ad32032017c17c6c71fae6bdb34cf1799e26f34584e752c7dc3c79125386eda70411e5f66875db82253d1e97b9c5395b656a2d2d6709cba1fd20e8141ef3eb147884b78b2af181a581374ce6d2168473ce3d02377342f2b9e7b709b60f045f6da1dcf61931faa6969339b09c159c24796d217dcfbe230cb75e689b0f39e3353c39f)
(br 217
(pk 9 28 0x37c6c3cfbe7b6c369f09e9c9f65850b849482f74bb0ce8ee1bc81be942a2ca50e8f06f14129766c63cd60f3f920798f4e110fd7424eea3c1175b7e26329d4375ae998cd3f715149435309b237e6e7359759824b85e08b5c661343b380f3f0bd9e0bca67d95bc12e92b9ccee1749782c7a184cd6850b43cdeaf06b1b09dc8f2bd6bdf6a617490963cdbfb8fe14112b7872653a1ba65817122d09dd25d73137e3b6cd0bdae494209fb8733a58a71bad478b48bc73f356ae24d9099336f2926579649854d9d8638e3a884d3926af04f3947998dc09433f49a9c16ba8f0edd07ba5ce330eed8dd0acf6d2bc36df0987175de86a3c48f0933ec85e5786f4767acef9750c225714b0486e7960f0bf3a1220a227759dab239cd652d9f3e43ca0b9ad65c4a52d946ce32679)
(br 247
(pk 8 21 0x14e3363a5ba41d7485b26fb1d668f59ca3e4cd639b3c2ec7093c88887428184a4df1c92e9371d17a2d1e5ae33d91b893db8629e69cc2613819fa66fbe8b074983786d72173cfcba3350e58fdba53f3b290ccf6d9e5933877d9c709c273e109d164248f0f2e69335848f5217c49c4fa08782e660e8939b08764f2848f048bef8258f28e10eb2969845f3385a2703e22df2f6fb91dcdde3bd26f8c376db0aca4d39b62d07a4c799617c12773cda19d395c792909c7eb99ac2526df1782e03c266dd7130e56fa9e18373f9f)
(pk 9 24 0x1b499a7e2489a62e9fb9f3db40dc5ddc9284730921e20bc78c33867dc0d0b265ec11ca538fef193ea6cab2792cb7c382e3ca88d8fd1d6f94dd69ad0f62a2c662715bb2d303590e86ec5a292c113fbecd437153ab84923d9e17a4b1c1c1e77822b39cc2a1304b3fe303e8f2bc733f04a7c6e1f97fd20f23f3b2732cdc71bc14fce982889d3d63309a193e53943bf76d83fa7df2189dae28fc75e316b283c49d3670fd8f9e0e9fa8f5792426b553b6c114367c990d8e0f6b8e9cc259e1c0b9d0a822d5a49643a8f638b526ca799e33a41bf5b6c265da3cc7fb9c4fd670ec2b9c0ea46609861dcf07fc50e4c169d5787ecf4359d64a42efb83ef89274138ec56ac53db0ebd86d6526d73ca5cb21ea29eb4b95e4b9c7ec3348f7dd0cea93c59e668ea327a08bfd5b89b6fc9751294375d38e23afb5d516aec94bb9c4cc3360b2e1)))))
(br 67
(br 227
(pk 9 23 0xea47831f81b9ff137e9367a19c449dc661bd383743b38ab26a41d92df436f0eb1c26a2922e1be0ce84b6ee93ea7248919b7dd6bad706c1a6f0a09a9d8e0657a6e8cfb961f9c77d261f7d16e21f9d35a9ce38edb237d94c5db46da71d5030985cd6bda9e18c1079337d0e7c4b8a7f6480e172f8908242d6b987ea74312e3e79442e0e8693092ecf9579d24ab4eeee406aa8503b6cea4d9e6f86d9e066be22d0ecf89377a71dd29c99f6703a4dcee643460479d922fe5b5c67ede39e4861a4fbbad5c458afb908da2d08c935646de29a7248322f1c866d0a9dbe6bfa7aad53753d1e1af1695c848bb0c5c0bed9d1997424ba5a579cb365d069ba142e7d9d1bd262c8bc57dcdfd39f7339f14794fb72cea2f8ccc17dcdeeb09513929dd1de725e7e1)
(br 217
(pk 8 25 0x38b1d16776b62a2dbe2eef51e399f85e4a1d1feb8744c23e90887f0d9e5798e24f97dc6c3fcd8fb3f490448c3649db35b3c264c872c1d934ddaea3c1124f3c2417f3d5e2ddce398ea10e8dc13a3430be7766f4d38388747b6c864773937aa0b7861ce6428ce2c7cf1cd37920d98fc69d0a2af10b83c998f3e554f839d39d16b2fb9ac3608a4a9d8e0464cd6b98773cfc86463f63a9d26123339a71b3c5e073991a4de6311d4ae464e6b9fa9b9dd9ae21bd3b9ca50d9b59caf072374f581c11eb30cde1d72f30ec584ea72c83a9a96a70444b5c3a9be385f63b99773c67f1079304b8acefba2d4e4a5fb3ceb86773e8257822973e79)
(br 207
(br 109
(pk 6 16 0x49cd67b8ba47e593a26c425a5f2bdb7e7cd99362955dc739f119d67ec2d75ed8a930609b25fa47b6d17c495aeadf1c9349a21d7484a157bdf08528eb7e7733)
(pk 9 29 0x222e903dc45ab73d1ec51fecf13c774ab26e762984ccaabb0a416ce2ff2ab0a9278f1c74172516e332173849d5cd874661cf726ddeccdb0891fa873f2f63a08ef82757923af1ad786ee97992a9a78cdfdd0ab1c856762a233e5d066bc6bab4a22db0ec29f1f90a61626e17b92ac31f8b511096fa7d8a43f263974cd4a930baf63ff08394c90c7bbc4baa2c549964fc5c8e222bda90bb144d8fb24106e8e89b49a52eacb56e72c4af431d19a7cf052a1169233bcaf6bb1c8ee91bfb8e52686261dbdd66fac1225bacd6fc1cee2504efc86b21f7cb3f6c57c84d7b0e71df79f36bec6c87ab22dd626d64841db4b13f738b259fd5174cb620af6df5de21d1fbe4dfc9b1d9b073a9c77c26bda7cb1922531e490e2d8a7767e106444888b50ee90c433b874939a37239abc8726cd9be0c16f57c124fdc93e26de3987a473498d947895ec13e79845c550e7e0dce40e7c7443f2db948ebec695962b3c0fac6ff58ba8f3ae7ceb2ff0d94c2f0502b0e222d0ea183c99be433a850da53959c93431d731cc95182e7384188759f90a708eb7e4b5ce255dbc7076a9cdaec3ce79))
(pk 9 25 0x3f37945645ce324aa8c36316384e09c764c2dda4df7d164945e1037d7b7dce42aad5b8b1c48f38606db2cdf53d70eaf05548e8bc20bdccd7861b035461d21c59d7848c22a7359861b7c36c70719d6bf9a50eacea3df2fb932585fab215d64a73498a80c4c9f0b658925abe79c9a61f4a66e431d34ea6d5a336e7d8e63ef8c424778e68df176d90aa91a4d9aa21f526498ed3a191ae85a0f89c756d71d8b7c842a57a5128bcaaa7ce25c261979e6d430e74a7c3709494dd2b34276ac256482d057d882b5c266e39373cf08bb9d44064bc40152b8d5018bb2e4fca4cd72349d38bc775f64952c728f3917f29b86c2dc5cd60bef937464df8a9d7b21c984c23d6a4c4e35892f4474dc470c23d0a088553223e959c1bc99de1309758736c861c87becd5673929d18b4dbc729e7d2495aec245bde2e79771624f9aee4fbb9b3c7ec34a2c4822c42f9b11b0cdca75b83ee3f17c97439acdba733))))
(br 57
(br 217
(pk 9 28 0xb8d9b647efb3baa8ccb16b87618ba75b50c1e24a43abb9e0faa120789bfa0becfca86139f33d1811b24233e88b89f6f3f0119f8c95f37b144dac9199f1922c5c26b759fc4985d310dfae745a891d8a3ae667a19cc7d094f19ad47a2d28247dd3333cfb9bb5cdb33c772232e8b873854fb6c48f095946545d2eb7cf143212925df2c83aca428b0ba8f7236463f75e6ce25572861384d8e7723210bb3c111fb7f261c4eed77547badaedf2e8dc26399f044985aabf50e7664d9b920e24d1993be34f83e58e5ae1259860defa3209c50b8a5c5287a0d57732b7d1c86c525a15957e43fb3bf598a21e2e64286cf416fae929be1eeb1ce3ac88f19026a92870be785274cbfd4b758e6ce1794c5cf34a1d12b27139c982e4bbf3e2fdbf24f26f8e99f8a6b59434b2351a7)
(br 207
(br 141
(pk 7 25 0x395ae13bb3cc2e415b2d786eb27ece59e90543c8d8e8b38835390549b36c76281a9d643613a2d55f274246f78c641567822c77117184e7b639d9539b68e488673aaa7e737ee9232248d2439d6b237d3a730ab6d248e141707df)
(pk 9 30 0x7329c9bd98c9beb89cc3a7fd24de4835528f09e501a1b28a81fd3e9250e35bd22704f5c9f608777cdf0f6d8279e3981890d9190c764ceb0c6a0cfc24362c830dae9cdceb3e7b6dbe0ff8c233644a9c270a679c4f055e426139fad36babf942edf25236fa27c3685096fb26c51be84c19c42a8b925532c351e1329ebb7c940ccb3e0ac985cea1384ce3328fe9c716fa9ba2f1d643f2991cb20f7a030b1e89b2c4129bc90980fbb7b018d916dfc501998940d3f9b15c8e9e32712eef8ea5ee745b6c38ca6d325fad10485cdc836e91cdae53b50992b9491ce7ccdb253ef8e4958ea71983837e96f9ce3267a31cc99262a716f89e64863a33ef6738daee5071f5836a47237234909ac8771b24eaba56706c3c376f99f75d653a366a4fea0f442ae567b1582cd81873f11514c658a1ed5f2c5264364cf771c64b34f41239fad11cbbb368c7839a3acf28c373a32e976e6553330a4114593516e92574996365945c5ac90ae39375112388ee26c559e3acd42b14ae4258d95165a72eb3ca4cf9353b2974cc8c85e42aa112887b36ecd84a9ef1919c735a8b5a407d6437a099edf52e1))
(pk 8 27 0x3706e1e0ff9f0607c9650744f3d479569c138e35c98378643b382e078f24a7d4fb65d46650e8d944767ce2a21e45a327e32135385ccade9f93e65db93493ef1c2a1fe9c624089333e4c8d918552f6fb6cb8eea9c9be3e78756ae6e4a32c11e5be58652929942b150ced8e80ac7919bc9f2228d25c93e664b23a71c8900a9e379d1e0b982a7eb12e19ca9dbfd8aaa12a292539b3348f1c08bac74660c6df11caa9d51e158c59ac719bad2f3f08261c866fe787eb28c42a6feadaf9e49f5e6518a6ebf048732e283ae4eb1277a2ddeaa325d1753a4994e2474ddc8b7464ef06d285d1645894953b143bbf3e49467ca2f1c75e56a4a2cefb57317e8b9679)))
(br 47
(br 207
(pk 9 32 0x3d85ef93aabee2c536ea2d7091361b8bdb3c250a17ca3a7716b893e736ba2df7a375be7de4925187e52e21bb5c4db154736511327c8ccc1d0789b3b9b7a23f71231b11ac4721111cca7e1b23712c41167b6d9a1bc98e2a5747f65d6593ee2f8e65596fbee6fdd335bf13490e1d08f6dba4372c8782239ca460e08f862d492f7be0d8cc4c12d7431d49fbcb33eeb63a5094656dc722ec59fba5ddf14e6cb10bc1b576b89b04417b2fb12c58754f9cca2629a1e53329f10e94c2e74f5cf962e27e0fcbdcfc31d09c98e6df536b8ff1c73d93907a3f6f87119b20edf2ccf9d5bf07abdc916495262dd38de6139350a9ccc17233430dbacaf460c01a5b2172f7241edb2ca303f7d95ce2330c18d3cf09dae67b9a4871f7b2367931c52bac76da501e6c8cb14eae2c756e2d1d5ec1ec922284b39ee73344d78b1c1eb3db6e9218ba4d32226667e5c2044771b537bd112c5bf1fbee037dc3a364d83a77b37b31c3f9309613372bacb14316b6eb7027458d94a4e7c463fdf39f1544a2ca2633a7)
(pk 8 29 0x3f6fdb65736e60abea67575242e36e1519756202f65be3fba372ec305c7f261dcf076e9b77eaf78478e636fb63ca47ecf74cf9f73329c377484449e95783609fdd443735aeb3f2894334f8db3ca448df91ee9b766cd6462fc5ccfe2517738d91bc1e11490fe4ca6a266738cc747e6dd194990918d7c46c1267fbd0d65ae9452a233a735a23bf5cdc826ba925257996148d9e3feb24a9a9c277d94e5a0dd137c25d2471673199bf1cba6f65498271e584657abe26513b93574b8b9ca466c56384b904e988fc10dccf7dec9b7491fbadbe1c259f14c90458e0dd3911ca9314ecb3df729490e43e706d26e6099679))
(pk 9 34 0x4b54f20c1b3d52bcdd2af109c2ef34592b92ef488755f7cd98648e43ccaaf33ce860e79cc99116512249462ca3f8ba538d821716e3873250c5b95ee70b8a378c39cc7949a0a8c1711b1ef190b9d7b716d9443be4777c26c3ea536f8905ca173ee1dd2cda32123737d251904e1eb1f75ec115345bfa0f0b92a4dc899f2a2f363a2d6adb72463ac354a34c73116290fa425d6470981e492894d22d2ea88b95f0bfdc08b9d447966df77cc6484e77173182c766c95746953646696bfab52bd9b23a9916e4b37b3c1eb389d33517d2136dea9a7790882df8230c7394b21c0fce136f8320a9367beec5255ec697594b7d45bf11b3f1ccf6dc26cb4e035d0751e1187638185dc986a9f7ca5d2d2bdbe121307a660bdc64eb2b9dc877a41be6805990ec31cc994edf464994dcf99cfae4662c8b1309ce96388e4d9e3a1338b9730e71ce688a1aab3c112d3f024196a733a79f299567432fc9abe58a74067e88bf57117bfbc98b493a230649b78e26d5403d6dc38c625f95e7d046625547e9c6323c0c33dabcc5ab3a19441e261521c99cc427313b92c9f3c474e34dd6464483c07be0bc5a49e4b249d5a79f))))))))
(br 126
(br 106
(br 119
(pk 9 30 0x12267758966a450c919761b7e9e4d4af49965c974e9144f6da19cb29bc9aac4589ce6c6639535f316ab888f8dd555ba1822df99eabfabaf3bccf860f7166feadb3b71883526169e32325ee48d5ad1ce8f36e453c7f471fc49d246d6847ace63091d239d411459de1545e725e39d646e7715d18a9a3a57d1ce9028e7b23a4f3fc5a8148d4d23b8b7adf94b9063676cb33713c667315cd500b9e3f86396d7239ca2f9db474dfe2aab8a292cfee38e0bf9b2ca28499e105f12b5629bc8d648e02b68c245e75d6fff523e8bf79777a22cdc57d2f9a739d1bf887b2c98ccd8e0c25ebe0d59e452c5740c7f7501fea9e95f222a5cc9137c2028e5d645cda3e86069445bfaeb29056f2f1c89d67469316a8dee786436338ef421c46e8198f7e7100b169156e12ea11ac45488f8ac916d29e48b391d116b3dd8626cfd6a914944c26efe3a87d2c7bac5fe39ba51b82d3d1be8dc7f3270de45b622cf27fb23923a20f6467f188fd5bcfec59b9e829e311dcc1e8f2eb11a8a52c894fdf)
(br 113
(pk 9 23 0x26b7b2be3c95472c103498d22ddae553bcf8627a779a7f2e8edac1d7ee18e8f25272c674a4c608c13b86131e59e8c6fa5518dac671ca360c58262ff3f968f7d54aa70c75f0f26baa120f1d0353bfa73079ab0d1412c0ebe134453d259153915562c76cfdfe7d9e5ef6f1151b06473ab2d8bc8d23aefc398fbd48d413321165849dbae8b7af369b6966212ef25b56b8cea34d6e7d9551a38d5fea7f48b351793931aeae36fdf64715114748d52cba454b09f7c580f1165c149e4646a5fb7e1e556e8e81461029de0b454e4de3cb093562a22f7d545bec7b53f393762b7e1cc89cef6cf5d0448899de648813728c9e1384b5dd647308ef3caa5bf637e6fac175073379139a1ba4244d51bde41623cdb0c58c12aa30446286130939b3d28949aa2c751e36bd38eac55edb615168bdabed7d2089fd1203c20451c5e46b5b2e3a77bc4d77e734533)
(br 121
(pk 8 28 0xaf8ec23c261eb39a3ed71821e124f19d3fa4496e8aac257fd92a6efd54426a71de78772667a2c191103089d26faaa7f33cebad116def92238b19d4bc767f36cc69a9c17540c1133ce47b5b6c5aeb445f1822aa737def975be8c4a5d9b82293034be38dbe2df56e08a9dfa8549766a2c268a7059d4631dbc771b3626f7efe877de46a318445e5bd6aca2691c6ebaecefd461ba34bad8ad5a2d45fafd8743c3ad6a737eef26f061372639bd8067549c4ba5344deb59d4ba971d5be837bd984228f81e38733a932dc63cdd9af7b3c2756e13637dc767dd75efcf9b6d587b382521da32bce41e9363cb)
(br 120
(pk 8 23 0x39ef6a4a737b19bf588fffa87f9f0883c9bb1dce0c3d91f5381c598e9737e06f7a33bc928225b93ec7739d51153b92c831eae3014df4c1d58e91a87b6ffec9f53c99ef16e3a1539256d9829f5e35ed6522c701f392e75444cc56f117ea6b30411048f3af792ba8adfde8d4d5f7926e5b916c6fb23d51bd3b7fb28326307822726f9f3a8b71bdb21d72cf047ec6f3fb82390601a23852807376b1374608fea199f676fd49bcf9d4279ec42cfc588dcc393b1d03862798fb68b553045ba22866b8f9fa091d1f39b6ce50c8dfa91a8540503e7097fb3e8243cf21d923e6f439f1bd3537ec74c9beab76f51f7789a923cdfbed372da3e2a3dfbf463eef1bdeea23fef8b3cdd)
(br 118
(pk 8 21 0x979b3ec7ef2aabda22c50eb34676406d67eb44b63067de3ac535a225b6fcebc76f31458748a5897e065b1bfc2794f6053bc9a45bd71571cb6f7866ab8418c1eb91ef8679b0d7bec33e5d6fc1edaf791911c344279989aa38b11fea233ca580e9ceb87373ed71974873726ea4c49bc99c691ea053993796a71777e08919ea0ca75a45a5d7b7d2eeb9bf03cd4df3c96e0e8164cf798d47ea39836283d26c70467f7e4feda5aab361d829696d5396d171f)
(pk 9 35 0x4fb0dd1066be13b69cdaf16b383c8d8e3bc80a5977a3fe676e0de79c2d2cf493f6c2d62d2f6adbd045cedfa7905b1c350ded7c8ec93507b1ccfe79e916ea20b75858edf905c441a6cabd7b0dbc3ceafa29115884c3cd3d9b7448df9895ff8d3d8d2de9766ee473a315bb5a7d37bafb22c31bcfe0f4c30ca7a6b48e6c0799b377e82608b53edb6385b849bd91a4e6e80a0de482cec756fd114310c26bde70964ef39cd1156e6fa9bb3f564b5891a985651c4d43ce76b39cf26fd193fbd09af63ba71153759df1ced6633a97e03477bccfd7444973309bdd3fa7c8b2c8c4556fce229a4e5ab23ac9bcd63cb7d7b1989f8e063aa46f1bcea08e107916a83796f0e4ce71abe74dc6da2bad224f235f7926a4e47634cb35af62f50ccdba0f06f246df1992fc7309d17cdf44935b))))))
(br 186
(br 50
(pk 9 25 0x52ba3627323f3e8b118762d86913367a4f39a2cc7e79651452e9e41a68b8b922d6418ebe188d8f9ae223336fd1f1d73ba9477c060aa5e68ea4cb3446bdb5d01f10b4ed2f4f4790eb91de962dd5f6283c2f4dddb8a5d7b9a2cdfbac932b7d4dd5f76ee0b6bfdad56e911a4ca73923948d3c97842d48e68ed65de0bc47952f1994b992fde1b15b6f93ee7a22eefa2e480d9a658f25b7ca5cfb1b106d6cc7f7f107b389070645706c8b8f8231e31058f198f28415f9173e4b91fc70c6448fcb7c8b75b893ca2f77931e4bad508f288d22763a6b04479037793f866a2ba064be12ac9b7eb2df1d71cab3e34b5d1c47dc9fdd2551df466e13334e7ab162aa7a2de823922cf2121366dcc8b92c23a917be526374947367f69b14c909fea5545a284d51c199a9cf1f3bc8a76e9bcb7eca3c818f651961cc23b01b9fcdd22b9d5edae1d8b3923c73747c333f8b48ae966d9a4fef9ad4516279d06f1ebde28ab1e30d917291f0f0c57b394b198b7372dc462622d86c994cc26aa247cf193a7)
(br 82
(pk 9 30 0x9fef26df9c47469d9a5743499bc1135882df91c264d58e53a3e9173b1c8ccc53c7e2c9f23e73a333fde47e7c110788d150c31c218c9d50839a07cde47f4729c485f881dab1f2442e8b73a1b14c53116e6366cfa648d55b85f74188f23611b163f1617922a3d0dd7ba584245acf56edff3e537d16d5a648ac775e23a3e79099fd84240c38829e5852f2396c0dbf6acfe1724c4bbca642f079161d9a11f8e39d7f38a9954e1b2fd22df83967731175462661dd6e16ee0b5666ccbbc94e2df7cdf1780570dcaf6ebaa060ace94fbe7361045bf0956ee3ce5d1cc7f1c8298d8a5fa89ac369325ebdb7c2faa53a3aeb1d5bcf8128e8b5147c5c719c54edf926f8486322156d8e63e48998242a8fb588c2736a70c5d6a77c660b28b7cd0c708728acd67b0b1c2431866f8337e5a47dcc2be618923745e11c8f88542f3c8662639668491e2d280c13746b2dc2a3ca4c078e6fc9458671f0bd99b35170523882088542f1e527943bd588d4ca41e2175bc0d161547d2efc0bc976fc0dd31fe73fa88247641476df96e1c618f5e8b62a88bfd9bf45a8962468f8e5d79dcb)
(br 90
(pk 9 26 0xa0b351a4d7ff5e76ef91de5045f541545083ef21d7c2357ea89893032bcf9bc4f39dc84bdec35466d13903af9771c66c78cfef7a2cec311858ef77963abecd73a35966da2d4412cb0dad198e8b2a31e36acedc412353bd9ae687774cadfa6c77c7c07bf60cb7c638f23b37e7fd5a9082edcdfa2ba8b14b0666e9bc8760672df5922d7d1f2e8be48cd4f7f5e18f6aa48bfcdf4ae0198fac9fdf206badff10f7d517f854df482c6c5bfcad368e37c764589730b47415832528fa888ea2d6e2296fa4396ca348b7171e482339cb7d16b29f1da8a4c639065b54d825db863d0f6157791bec34de46fa2f0b8251c1297bf47d7e37f1c1eeb6549b5c6f2f679593a7054448b6f0c653ccf18794c2c8c36e8fcc261e62cdf4fe6d9a6f9bf16120c3a4fdd2a8dbacbf033af932ae528a335c2479305efc7fd429731f13d8e3483d0c245bb5ca2cda3330a4488dd5828825f867ae25f1c2de4956ca58349041b5866fe8eb6cc6cd1e4b0bd74911c192e4346c7b1f0a5)
(pk 9 30 0x105fd43d8a5261303a74f8a5379216e9cccc1935f7d29f3bf1de8fb983b246b035ece6956476c117b4a122158208d575854e6467c9d8ab11c2106c97b060f2c17cc7c1f894e0799a5e3485e156686d224909e2fe251b1414795531c1d229f179fc76b37406b2bdae8b86fa82905fd417c582f45d966c2e3c9be0d282f4fbdec293a25d3b22dfc19ac9be98d241a8904f7ae85cf62c2a3ef379fe3c61b63c935b8c7b49adfa89b23528ada904182ab9247b20a2dc1e99668185ff245eac1d0b989def79ef4a1504a662cdf5b1dfab5d14cdca23b31d6e49afe0c85b11a399a0aaf85ed5aee513e19bfe10d80dad9a99a8d1f1fe884c47ca93a70c7d960c9c16c64ce6c660dac51f65a727d2eb394fe653a906d193f1127dad169129ef65b5137b1d779cb530b5c8a729119d122208b2896298f2492ba79027e4a2de632bb56a4e719879160c6be2b0a38b70fa6c3b5d595392a7c6126f3440fcf1cd3a2dae73e71d849374fc3133de5b48bcbdf9a4155ca701a6169273b58bc358bd1a876513785f9a410bfc2f56e6af9f1f4d80330539cc59a88227e0b164a34a5ec73991aa0b0d27bd74edf4d905d7d1f31f7f2cbf))))
(br 178
(br 222
(pk 7 25 0x1b32ba4778436667f75d762c722e5d46a0b6afda896a62cf3ecb730a2d545f488bd66a73749ae7c913c8e4b2593b305ab51c26164e53cfa453de21d8e463c53f24e96ba4870aa8dfd3bc117c9d8baf885d65954e7f03078f93e25260db8fd509e20e065217e399e39d716efb18bac17574f9af4ee213be1c1c2465782fae9ecb)
(br 204
(pk 8 22 0x3a49f192a755148b89f86761ec862a5a9147c8cdb0d43ca472ace0ec7d0ce3261b87b782133d05dc689547476f053e0b94e10306b8e17a851febadb09b0854db4bb3de097ee455e20eb94cbdb962cd4ec48e7909848350e1698e581a8545a61735f1ca7c8c3b0927f08b8fb174b9942fcf8234e2c8b8227f444743b3ea40dfedd63a1da953cf42a5b1cd133c6b463a360d873311bad7437628e8af2dcc712a707df)
(pk 9 28 0x3de4bdae6696230b83a5c32be520e9363917242e973d33d0d22d753ef8dffb23ea78b48a5efe2597a2f2afa2d4d0159a9d417c7d8c7506c2f45a35435c6fb21cb31a85e89ae3997a2f06433dcd15b613330cfa453d3959c3b6b0da3e6f5d1821b67be3ca60c8790ebe22c366652574fd53ac373d93d07a9cf2c7498639f63a4574aa360de53a2ead8821ed4f44199d50e88771cfe063c88e5b52de870df55264158dab0aae91c36172b8eb1f0545e47eca8fd994c22bd7d4a7c9193328bdf6ba0f05e1d8f2c0e6f54a8bed229363854decf96cae51a73ab3e483feb870d8becf018ba7c5ba180e9f7c7780a49a445584e430fdcbd0a029dedb3f85ca41c0d4ecd4e4820146e0f1c85526923c9de86762a2c775c7c61aa60c598e0f61e90a720e11d40aa2df4f4e6733261654886c75d60c2f1dab1d7ed1c6f4953a64e42e5bf1b5)))
(br 98
(pk 9 31 0x1284b559b5edab0a8b55f079610a8b73e4955ad2dd2a4c7461333c75d21331b36d5954391b7e6b3abe40d76199a7f57f7f954362d35a7a29ba7f3a9d8cd705a93f8e84ceaafa287901a5b21d948b879a7167ed841374fe9923f55244b8ea79f0d676a8b48a12dfa229b93cf29979af655d59261e35b9612c4eb08879b23ccbcaf697935079ac26e88fcfa4dc16ab243b7932cdd3b12aaa333cef0b8be9f3d04c3d2f326ecf3b0eb3fac3b4661453a584b45d9bb59c1624918fe38d5a5eba1b52b3f26384bf94798e767f3983c8d279a3fac9c8ea1be419220af05849350fc4ba20a48e3a1915ad28d68d64c73b1acbfcfb36e2e35b18221db78e41f3e1d849141159c25511b5a905fe408f4a74b2fe4fd389fa702f6acd05ef6dfe0c9d4b3224146c3bfb2971060e66295ec74ea1b2780c77da8cc0345c75d39415bf399d7d22f8ef9f43678cdba8d281f36638935f5613ce849cdf3c4cf27d7c75a78befb31a453f649f7f27d569c4ddb74e765d08364052317df)
(br 90
(br 164
(pk 6 19 0x35998824f955c97b4bbf54f65233bc2774cb6a6bfebf3dac9fc0cba06472cab245eccf1c717542ba48c0cd620ac9de4952173c905591b1e714aab3744654f518b)
(br 226
(pk 9 32 0x63d1e464577967b356d83d3e1b2f78e06639d49a56ac473b1fd5526cd52fa213e6e13bee72892957096966ad5a4e18c22eea1da8ede4a2471378b2d286bd84c24f52f7d670529fd5f66a02b576c437a67170abcc9ba357d16e70157e238b166c8b3c9ac0c74f5015832cd529167fb9c4b0cea8d49f04e3e6974fed58ec1eaa4777963a4d5f1177d9e97b35f2e7d68dfde32e971d57533e226b16822bdba4330eea8d8f38626125593054668a1159f848e1b49919e406fde3ac16a848c68a1d5183dd293e0b219d67845aac1923eacbbbdaf88b2fdc8b51167ba57b09098ea4d9a94332ff3fe5219156a129321d7c4b859a5889a99b7c6fc731e7c4f6b591297fa892e7f03178089ff096227dd0db29ef466fa3621db583c5fe1784d7b378d5f386df23baa1da197ebacd4f86d654d4f602ba9848baf91a293e3ba2337ab1da1e78cd3050f08229e97eaaca0f122b5f2cf669fc264cf97395a755dc721a59627c5277e3e68f25d6683ea845c73a2c64c25d65559ea6be25df922ae385c8ef6edf8ea464ab5ba6b12832ac99fdf22311cef288aeb23d696a0511ceaba33b34055c6f96fcfe06f7f3f1)
(br 218
(pk 8 34 0x37b93582234d7c933c86d9a2bed63cbbc9719d9ef8de6cd45bae905afb4da226b6ae194175e9e80a470ce6e23a921bbcca0f12432d3b04d92ae38baeb3e3786c8aba7f037f58e3a2f8b774b4dacf38de1da363ba48a15499ca7cd5c45de5bf593f8dfa3bbcba59a02dd7bc5fe06f9e21d85b88e37488d29ec33bca43b124531ec88f371d1711f5ce2246eb93d5e0915ae029dedb294fb342f4dc416af7c388d8d54fbde75015fd6ac97ce9bcdc61c8ee7914c6b23cb1dced7714fe6a1defdbf3211475beb56da949ae9e4e6f9fcafdd23575fa6dbd0bcde752ef192336a99fe633233375c2a19a5c33910ed9492f6fd6e8db9d66bbd91e390d3f2666d0a3cb34484f120c72072c3c89a5)
(br 87
(pk 8 22 0x2472a7d74bb25e6c7079184c9bf48f23572dca5e639d1d4cdbe32cdf88978ed7235d2a9b66b09be33f3337c42ff1859d40c2694c266f38cdbe3ae2ca198a9bf6fd7d14cd9331def35673b35d3329396ba45efcea3ac30b8a466cbc20dd507a4dae335d73b7ca3d761bbc106a8bfd116135b4d81e8b9431782b226ed76355d749159b228b0bdc245830c5bf9b01529d72b341e1b63b4daca8915843b16e72579964ca2db83d8ebb2caa4d89f8606bac2cda2d295f229c8f2ba0626d832d36ca65d5eb922e925b1c23d5e3ca2c87ae0f22aee3cc2b3ce22efc144193db9043d9975673ba895be83dd10bf11af548ae7178fdf95ab590ba38730c74794913b5)
(br 210
(pk 8 27 0xee44ba3ce7b9dd4867618f20f73b1c0549a2e7a6b33d489f370ab9e3335e57484c74b4ef25d3e1d9de55330447945b099756069f0ed2ec720994d7a6c4f1050ec86dea86c3762a389f16e2fc32cc593f9e593a619b8b87322cf238b5675c720f748eb1d221b8d23cac9fc0d143bdf37c60e173a4c779d24c5e7525c327dbc8f449132978c635bdb7d8ee0a5b375ceb0d4d7ba43336f72606ab131ff50f2c741931fc12ec59260c58e6c868a2ec59bc2e9606c74fe10cdbed72dc91e92e89a50eb7e29c72ec5b344a1a87b6acba6f639140c2693589d649748e229bd2f882ef23b4fa449739f1c36445de7de23ddaa1d6ed937c19fc336397f85c60d12aaea7e4f1)
(pk 9 22 0x5b5426721699915ce22c9669373399b64319bcb7d3e0c57595affebf8831aa33af61783dced74997e7f668d344caaa6c17fb7d8324f53bf09e75b6df1df8e0d48a936ba44bf0902dc8230b19a4c2a02f5e4606b9a6fc184d2809bac727a90db88ccc757cd58d8a79ab926b1da2ea99b3e63eb9c6889e5f9159a189e40c26a68bd75e9735082090ec773f2bbcb7caa8a27f3a48236faf79880bc54526ea43266b7f16283ce45dd0a09879cc4a35f3091c5895bd4985ae3139db00cf5e19c8bd7fb3495466e0ec3bcd7385e9f556fd692fcf2737e4127f56db25f79ab79cbc311859163b75eeb2c256f8cecd229880a25a2a68cc5ec4f4ba551379be8edab1bee59b99482978678b73876e7356621db9dd2ef39a45bbcc720a5f2c3f41d7fd5015de5453796fcd7fa57bd4d73f19361563d17a9bc92bbc9c9c262dcad2f1bbcef3c44fdb45a9a97b5c0519baf3fee3))))))
(br 82
(br 218
(pk 8 23 0x3c73343a557c8f999bcfe6b318cd752b35b67f0eb5af778dce79e5087e61c6df1d260dbf5ca3303722d622b7dfa9e6e532c7e239978f7cde8ea85d82a5171cc8eb39b0f2e73cdce36df1cf7e933fd39ce55391b2566d0d26af8a9c446c74a22e6d5f920366f154cf3b1dbf234939b7d5fd585e3a733130cdef63ae8b77591e06317796f9ea991b7bf4e931055f49433b08a6625df127b716e5d4885ba3e0c2f1e42ddad282f64173b66c17136ad4e53c99bec7748ec8a1324bdf3cf824cdafcb)
(pk 9 27 0x381eab28ec0f76be57ccd64104ce9ccf1b3922ce92e480c0a552dc8b19cf8f20967ef88ca7336130cf8f296154a4595f960f59d4e57ba4056d9c8b70d928eb7c794fafc4a978e33522f05442ad5a363a6f20a9d90ae966a9e7cda5862f88ba4d48cc42aca0ef32354886236cd45f381e4c63d343696a2ba534350e373bde9bca4dcd9fce4b9ad223b51054e4764c1b453fac82a0dbf5d19abe0de380c5bb7d945c3690aa4d75e0a45cd574b7c8acd8cc37030e3c1e763abe060d4d609999350ac7c09d7c5bc33283b9d4e1703c22a9570b2f3ba46f867f6680f552213229ad66be1cea99b7e591e69c2e57ceca70622a9f7e2ca2e32459c2a766d950ada4d6db06a3adf66b3ce6bd8c5262dc2694eb29c3bbb848a9966bdbaa83c87263a719111fe38e358cd284cba031756e1796e5d25df2ab7c5beaccd6147ce6bdf394ebdc99f2e8ecd61fc3af6171d9ad768cbb5))
(pk 9 26 0xf3cf044af0aa8a5e911dba516a69c9de083ab12fe63b4b73a2c45cd1052099c97efc2df06a245ab7997c9e612099e3ae49133af63be5e61e90832defc731d7e66c98033b48e9450993f3431cf30fbcbb3793376cebe5e3397e45d35ce934607294fb354e514aca53f38627677915082c796240719bbd221c60d5959e9bcbdedb1d86c975c8b309b4d39ca5e0d40c94d120f279c119c9f61316fa444bf0a33c2d2f2dcdfdb0f3266d2bf6b814338bb8e27cfa88eb5f34796f80f7e778cee61685cd4de5ae3a2dc56f2247b5fe3cb7a940b7bdb5cdf9bca526a6f99c9fcda22416a8f22f23b6ad58f7de1d9d2594fe196208f2feb7c762c20978f7ecd9986348e6cef2270646fb90979b5664ecd66ca3c6709c26fdab554b26a2479fcdf58ae918223730c58676f9e4254b830e6fdab6692e508b0a02b69232b5d27be7d959bce4f8df52c9709e7534b27903cec46b26622d8c663a53846fa964b8ec74fe29691e589fcc6828dfc8c744209aea8df72d3cdc978ce2556b2b35ae2479de968b7386d75ef73)))))))
(br 134
(br 121
(pk 9 25 0x529bbed64f34645c29ee697e910ec324b429bdacfb30a949a3e136f58a13ed88f3cfb2ce69d43ffdd307fb8de4bc70749fea61296b81c4a6e7663ac830252ea27509d9ead2caa83b08f60b80f41ba5854922c50ee43ed4d67366ecf0dceaa2964dd2c1e8905e6da2e427ba510dc063ac216e39f7648c13279a1d0e72758f613914be28e10389153a4d5a93a84e45093e37296c293421af2d3d30a3cd264f328e6b1bdeaf26699c33c449ba9a6adc31e6eb431a2dc65319d5e18588d532170acc2dfd36f5db824ff02ba6f3518f81229c3e6914bd693341595fd36a14cecf4672d2120d4a61cb23adb07a9ebb75a8ec0d7e2bdae271aebf2281b091a451f36d3747c8ed8b935d6a728f9ae2717c594dfa97439ab5ed48df659b14bf98dd623ed707e3964391897fb75be3060ed34523ed73f45f29cdd9b247eedb7595c6e59234245a9a6e45233195c42a5ac7217c3d5df)
(br 119
(pk 9 23 0x37c756291d6413998a227df72151cc3267346b89d22cd47c25e7163acb4dccf19bf55d6f944aa879e51adc99cd5b1bf57144f779ede4ca21b136416c5239fd3226150b99b2f68cf336669b98d1659459d52d9b09bfd1d36295902a6fa750948a7dd571c866fd537137443313a2f08e4192d44af1bf87447e916d87b25a6f0ceddfc5996db97a791445c24bcd87fb274df86ffd61b9336ab14d737ee4cd0a87f134dca3aedfc317f1f35c488dca79144faa2ff366ff0c5984d5fea6f13dfcc6a4bab213646ad5b5d378b31b364537831bd0626ec66f0a93c2709d574cccd3f818fe3a8aebdfa67b72c49609a20debbf5078af3718d64d847d0537dfcd1d54f7e727984f1629ef9d5a6cef0aa585c2613a4d8439970c8e09e2f7a6da6e4de1a2ca22622f7a916551725f26e1b26c5712f0ccddf45a305c79d325c416d28f124709e688def7213a2cea9361c529ad5b469cf3b)
(br 104
(pk 5 21 0x33c36bb2e684e312bce58496d78b078af376791dbe76936ac74663f)
(br 98
(pk 4 12 0x7db35d6c7036ff0db7ac53fac93743ba45)
(br 116
(pk 9 27 0x19b293f090ab091915b6336fd8a19a5cc7b263328dae83960b1c9b5d6db148d84248aea09e2c06979768b6d17be039ec8bb8d3717f92ed76d3f59b0448e1b144de62cfd516913f5b6cf758e591fb7e0f05b658a0f25d8f7b0922cdd84b3f713518d57eb2f36d3f462deb3d8afe3f53ac556ecd977ee1edf6452e87f3774b14248a8bcac34432b95963936128b3fcbcba8b09b73be17e7556f16bac6594593da786ef307bee5790dcb0a145421bf9c9aeeed82a137371c818f621163fd9e827db78eb44bdfbcb375b6235909d6b164b99809723f9cc33f51e8b13cba750e44cf33183b65d6f3dfb790d89a5d6465ef0866fb3fd11af1ccfdf318f7dec975d31bf56f6ca9a61f7379f8a41e75ca066b62a448d8ee4b3b6630dc99b4428945ad4de13304ad6bb959c276509f0f6c6d2fa33ac8cc13149b094db5bd6286e6ecf22db59f8e767d8c45a9e9cb5cef6294aca6eda0630fe301931a8bd3b775e20a6ec52fe88d8b7a4313cb)
(br 145
(pk 0 0 0x0)
(br 113
(pk 9 23 0x25915376b6296cfe464561394df6d1a29127b3d370ad74b626cc69ee18979a26d2f434f6fb7521f98277184f2dd11fa447f6b1beb91b1369d31aebee475251434b138b6dab8c9e525126d9e1bb0a6e66228124f6122ebcb3ac58ea1b45bed8bab0a43645e0b0881a3f161566b6a7b045e601f9a2f411799f99affaeaa332361146f608a22f366bf51f8bf9e1fcb6d833a584e68c59e634502a3a73f666e88b4de08b6de60996aa33612322c30e9c99e27742ed118df66646fe8df165dd73f905d365db8cbdef4abef26c3f96e91bcfedb0c60ed9168b371f7a279cb55358b64c8666dfa8609d55ba6fd199f2dc8c106d598cfe6fc88b05ac85121379626d8344d7266f68566822914582ff73f737ed6437f033f04916e50d54c65aa6985f0bdcd31ab36bdbe34dca5ae60ae3628192e990d3707837ae737427458c15d3ac72aaeb488487ab38b49e2f9faa35d864b1b29d12ee28192e2fecba49e69d316c2c66d137a34cedce59e13eff3b)
(pk 8 32 0x2191ae0c914ea0e86ecd8662433ae6c188d4eacdad62ceb0896def0fb22b366b860c3b1688efc71ec5fdc734452078e0f3ad1aa8f38619b67869ea44261220a6fae75d53a8a5d76bccd3494ce975d18535daceb4626f446ce466c990fecec6dd372374a7b79b6e384ce6fd8859b91d335d7e7d9d98eeb163587916209c9483963f5b4755fb159e1b4cbac8b06c707ab46dccf1aecf9be9b3276da2d6a152d34c2f43234bf342667a2dd49b905b4a744dba7876db8e27b3b0f19bae46748784ece3a4bf189fa9edb697a1f983c8ceaa22085e370ed4dc8ea0c3f8fe0c8b6b2f6fba2dc7a9e9d4d6d721a2e2235bfb7d22dbf74b3df6bdbd04cd6f5d2722a7ea1e09b6b5ed5b9d6890c756b07b7a521272fd65d33fba14afc8647431726f62d367b6c4e33))))))))
(br 158
(br 135
(br 118
(pk 7 21 0x182fb9186cf38f9f7168932a28df0c8513d2f9e279379a6cdc50bc5367efd28a419211a53e1222e52cdd1f7313e975d58a17e12e3656bad86f25eeaa85e5b33d1811e25dc526e36563d2de59915ed692eebcedc8dae0f1b98474b93dedae6bc683ed453caaabae6532286e0f67a7a9ed32a3d6adf0939870a795de571a1b34af74fdc98585e266782217a7c9759a7)
(pk 9 27 0xfb8ef292e7f034c88bc574da03a76499120bef9334e0f47c3b2784884a6656725d773c09f8ad82bc9f9e4276363363b4151f104690bc37f676e1dfc9b735beec55396ea89e53a1d70ec2499421c679d9fca6740d1174b7f92eb206fdd4276be7e559dd2763a36450953898364c8334ddd8d0ec4edd2452cef9acb34e00ccca1b7fccb49fd6a610332d3070d90d196a8a230d80c3efed36a189ae794d4acbeec50da9ea81c0c9ea7d72149e3ab229d9db29a183d25d74b43659b51045ce70bc6cdc750baa85e8d73013e13aa8f0dd0a0f22a3e5dcf14b1427378db365d6b4303dccaf1713dd2851327b3b70ea1ed27b0ae3188b8b5d2af15e050d8dedfa2be4178f8bf8551e06a76e26530f6681e53044bf436d4f3b77c915719bd67cf0745dcc8d3f44e0d32fb90aa81e3aa7ad59ec55d1b6d419b7705b0bee23b98825d17f8d2f91f58a1ec2ff6b532f7c1676314ece685aa26e8fa3c69e86731d7dd848ade618884e4dd0c174709ce65a3a8821f40d1d1104898b5327304ce84efe171daa7d3e59f))
(br 140
(br 179
(pk 7 20 0xd4671880a753b1ccfa66ad68643ba653450bf8f9ccea9bf490c9cd3876965345117fa5f8d5d5cf2d9ad73117a497e0a9f29f6864ba2f9daaa9e8f0ecdb85d786e7e97e17b883ce6e9cd08a4ff33936b34ad6f74d9d5c53736adba4e676f0c0e36cdd4ced4efbdf0353dff68e228edd2df394322fa6e5fc688d53ed3f)
(pk 9 34 0x33d5e3cb6848e9cc2f23b7c1ff098ccd856fd30d987acd62cb9679d994c73e063ade26a59f28361c741e83ea9559e3c9ad941dbe7309395907a0f089bda71bdf637aad3e267a65b41e5769be7ecbe4b553f0cb3ec276e2d74b694dc03974e31da39a1999265c9cfb3ea1b7c0c70a3f3eb2df6d9ac3571fcae4309897efd659cc30339d32e89165fc6d97958af92d92e066b09432cb98fa590ce76e996dc34c96865d74e6f3b17556990a6ea73196d6a8e0871e309fb4cd356e424753a6ecbc4fb652917f4e473f062a6fd046ddad333e3c96c85d6f931b7f92eb2ea9e4f81ec2d5e12cd3015320d53d63ca7fa93de9359743e7e58c2cf96af29b99759549f7f72396c793eca7b5c9b4e8e59a1c4cb9e200b3e730bd1f25df25b21597519f95c4486cca0e1f47b6fc8e6b03dbf0737dd0389308144bc3309cb690af6d599405398883c24e6b2473a86cdf3e7633c794ca324b89b47e98be1b39be4b6b2e28a076f77c6d433869cba47539fff4ba629849ef34bc6747d0f69b619022bf4cb7b2cea3a678f61b8d))
(br 145
(br 119
(pk 7 17 0x865d6a6628d817b7afc8a3f07a592fb8cdd0c8a1386ce6da36b9a9e6a8c46a63b0d9367f5fc3aa362a10be07d518cf2923fd90fade56f0531508442facb7a2e628e51a51cf3425d189b5931e3717f67091d3909cb29b97c2ff5897173f83)
(pk 9 27 0x5512a30fec8757ea6922f1a31d228946df72fc24797f909d2fe52533b25c3fdc6a7643aafc5c12b1c9d36798bc7d918c54788a1e2e734dd5464fe6cd293f6f17c82b684e094339baf3af691b6a093c84efbcf85ecca19533f07b5df747c238bb790656ac57c85e7eb6533f67da7c79524339a327f34d74f948becd0eb9c90227ea3a58a3e3385b32f3295350c8cb97dc8d24fd656a4bcdc327fd4e66dc7925ea81b85ee69bbac7d37ad5bfc970f34f5a96c2f6bcd05d4fec26feed7094a2382e94ea992dbe51a13beeaa523ca6e178d925f67309d089e46fd4eee8cd711e43f5fa191ba712e11ce6c89e2fef60883d0d92e92479f3ee9a7d814139050c8ba64a7370bf9f236d4dc371a5dcd1bd8c723782e8f9f43ec331cf9e64d99bbfdae47c25ae3694d7495edab536d2452c97dc7adf9fa86cbf1042fdea654d31a1966a6e3b46bf84d4be17ffdf10369f4ad58ecc617e299a23924aba84b2929bd383))
(br 178
(pk 6 15 0x3b38a1db11b97822dcc90c9b0f63a0c4bf3e18b199f2c7e96fbe7cb27688be4ca410edd48c3ca186a625ab90ef9b5fec8675ac5)
(br 141
(pk 7 28 0x39cf3b29848f03dab9fb613f3dc9cdb578975949fb09318ab71a3ef92d80cbcc2e028da9148a6f6475353e53f838a648b47ef493ec615e5fb2133a7d8bc97bec223ed3736e1796242958595ab799bcc6a74907d36965329bedf412382e740bfde9b2f6de16efcd36e36a1cdf419782217a5dd09f9267f9b7a13539fa76b7135395384afd8a75)
(br 139
(br 105
(pk 8 24 0x47da2f8ce3bcf08efe73a6f9105653d4e92eb63dd237fb472cf063f4905f8f8b88e7d99f7a2d0739ff6de27cc8fd4bcde6327bcdb657baf0145a7393067129ea5eb249c651f2bcde2d311ccf05269f9a67d39d02e0cde3159d2f6dba45f451db9ab3f9d0b55e725a4e097649b7ac93e737369b5ab17caf4dc6285cf53b352f4b0e9f44faf2679da4d1adbb50ea5e1fa79b44a9d1a927c62eb547d7e1880c765f8b80cbe4310b47e0ce537fb96bf98c69358ebadabef2327596f15f0505cde9431df92cec8a97bafa649a0aedce61cc98df956bc2fff4c667a5f75d60364e653bda7984fdfbbcd36d01e99c964c779a3572c2e47278fa4a8db529d3c3)
(pk 9 28 0xd2c963f4de9822bd88288927ab24d0a7a17b73c164f6cf4f1ccdd9a29cb9e94faf1fd4f3f11c9bedb51b44c3b173053d53031697f28ebd603451bdd612e7f4d6a3047f7b6ace8fe09aa5db699ffdc06033f13cb5f71fffa4208d905db4e46727bee57ad708f041bee1bb085e72931695a0293db6f984a50cf86f94dd3df739551fccb0f686525fb860c1e4f63a721206c50bb999a734ddb4733f59748ef99faa3d376d4f6282a6d7b3f511e4194f629bc973d547d97f0d47a6e370757eda4dcfdc8de434a0794862d39db12fdc3984da6d47a7adadb16a7ac9d87e4a1f4c27fdbacedc4f1dcd1f9a6e351fb50832dabda7a22e93586e3b2d4842f720284a8f3f4cd7305e27e51d8990fac3b0f17f1f21cb7500aebd6a168ce1243b5d72f1db8ec9086edfcccdda17c3754e99))
(pk 8 28 0x1b45c319bdd465d6375ad57b3ef359e8890882fecfe6b75e02a6f0ca5ab1f5a6c469367b2b6e98466736e7fdfe1cdd014eaedca61acb036edcb72460d4d676e170f447759aeb60975a6dab75b5d9e133aa4d54ec67a432d1f3b4974e5e32b9a6e931b14cea9ece67f6db3c690f6935ed3ec8eacd5ed9e76e2d0d95e931055564e63423baa6a3d9e2d69b37c930ba4e43a9c7226d24e67dd567888e787538fbdbb26dae37cace9b8d90d75086716848e618827321de9f603ae3daab9ede8fb6aadc42fbcde26d4bc0599)))))))
(br 118
(br 135
(br 173
(pk 7 18 0x39b75b9b5db2aa0f4cddedb666e7cda8c4566f3c59bdad9f6e47ba45f23992b824de33dbccd4380507d71685f129fcd81d3c6ffb8dafbb920b3eeb723c1e98c8c26e9b69f67b69bea19491930b550bf9bcb4c454f9197baadb8b21c2945a653aa4f215d094fb3c478575b2cd3a7)
(pk 9 31 0x2196fa191ade9834cfd7d9064ae52fb822d62b948d9f75b4325f5c468a13f5c8a3705d0fa46bddcf0bc2ea3df730a7a7363ad190f2b3c1e1451efa183d956d9b37ea914e71f09e12879e1b654f915d2eb3a1c1774c608a8f4450f5c26c9b42e0d5befb229226f3985c8a4beb94e38a3649722b7d4ce61ca647f2ba4ca5d8fa31ae2ea4cb54526d46e6452449e4b97e76eb54c9569e788c9fef21369064534d94c14322bdeb63a8bc6dd3eae488bfcbf5ab82f3655b22cb7e154d4c848be116146e573fb3c65988948b7616b3ba575942fffb93c3846f7cdd1a73090aa7dd28f878b64615dac241e76eb52b4bf66ccbaef78b88f8be784f8fd9329b5af82c6cd711f851723ee6b20ea6e93a0bb144d89bd3299367336d6c832178e765f6456b1d07c772056a8c117c8324f182c617f8da7c4f4b91f57aafdd4ccd91ad45acd6b8c8f45a78dbc08c3119cab9ccca8a6b8bd65673ee25d22613726b949b16b7c244fd717fba4748a6dc26d62db0233e5ed6c97430bc46ae2bd921a7))
(br 145
(br 143
(pk 8 21 0x13e5f39b90d84dd249c9d314391f5f8ae178ead8f37347cbf1360f4f0eef4725722bd5d62b93ce7ae05ec7cedd6a1b2fc25af745c6d9b8efd7092295fec2fd1ae24775126edc634becae6fcf05f75b5c9b2346b6c8abdbec832aaded33bd23ae72534ca317e248a09ebcea6bab9cc22b19d5f186d6727e69ef336ef488675d1f3984ba4ad392fc8bb4ba479e758410beb9cd9e53f790587a026e459e97ba572f9719d475f6e3e95d4c39373967849cdb67c1974133e4fb9a3edb6baf18c68a46cf5237ec6752f6ae5a98dbfd1925def34a98ad4649758195e7cd71ba7)
(pk 8 27 0x27d39f72da17a1b6c1c3f42fa5dcb6bee57b6c1e2eaa0dada484f937b527af06c2fcfb99257e2c2d327d53154e93652a7cf265089377ac4b9773cbb7b05ec61ec1109b491e7accfdb34dae31b1b21464af096d9cb3dbd0bd44de5b4f67366cd6fb8f2a40603da92db391e4399f4c071b678ba9f5c92cf1e4cf392163f54a54e0671733897ccd0eae244970d833afaf5ed0cb3d54d61e43c5f53a298a7995ae69b8fa5257496f4494baf1fd9b7ac07c7c5cdebee18ba8b7257aa36f59939cd0a0f5bd17d55f6634894b368d43a63ac7d66b1e86aae9ba1793792572ab994b7afb6b2a8cdbafb434ba7a66f484db195caffb8c9d228a3955cf26e7953a3))
(br 139
(pk 8 26 0xc27947ce56c5d22f86df7597f4260ee17ea3cbef24a3942ff66f5ccc2590bb0a4ce94feecd802c99092eb21b3c84f3c57afd2cdba703248cf0be6dcf72933999b26e3e6d1223e0d7e3ca9ce94d26474442f4b7dc0c07b72891cfb504ef5d67da9dd2dea471d491f616dc50731f05ca4485f92a7229d216b48f8339b1575ac01f99df7198e1efb15a8ef678ac03757326efba279d389e737dd2c5ae92cdd539270bacc28a5da2c5da1d46a6f4c4f13cd2994e3eba1c826bf8f826932ffcdc4733700b6a7176ecf329c8197c9627ec3a933eeeab84d526ef19c7fb1e3aeb6d9cbbc8f257aceb8cf331c26103da5329b7e4257933489e2fb0a99dee925cc6b26deb53b8aee6c3)
(br 143
(pk 9 30 0x75b0a4437392798c2d48a885c8a720e299233f6f13a7bc0e3c85d54e92fbd3ec169dfd6e9719b4e85e34a598d7678cfd49b37a1d1bd4fdb58573adb4e0bb6afc0c3105fef141bec9371b5274a29aecf22e12325cd760985c8f759ac16ed4b5aaaa791ba412e6f8cae7482a27f5ba5c60dab9e6e61535ed4690325fbd1a4bd38973a4ae3a124f416e8ae8ab55383d26370fbeb5db8e8e685b595551379d07136d7044695d38aeb589f8a8fa340e98ae590f3d63ab55354f8bbc9b6342f07ba9f6ba6d66a7797a579ccedc9b516fdd7ba48c731f535e68d46bb53a88c5d26f6c15b63ec79eb537c682b6d2274fb41620a46bf68fa9aa45c6750dc9b414415520b2951da46d061374c79e27d96a4b6ba6f2aadf94f59beb89eb4f7a74849eac2f371391d2375cfa01d3510e6d31a83ceba71a8fd8b7906a1ec8c3ae6f8dbd0dd854e2f1938f0bda9e1b8e76a49c21da751cd0ede6ee2ad8b)
(pk 8 27 0x61229cc5694c32c9d5da064603b2e936d2c8c975f97b174dfecfb157ec053f64d37e30c08891e3e61546eddb0bd6532eb66a12171a41e46079e398aea46c467186844dfcd4c60ed0bb189360ced1df2d675c15ec8878c33786d3d07a4b6349656fffa6f4c10e118577186a6172393fb42ace0f0d90b5852ebaa6b8726e9e7e8be0bc15bf3ee4c936df137abf1c6cb598c723642c89d1946fc23efdb690e8bc53bf3ef8839d62c6bfd9ad4f148b2ca313)))))
(br 166
(br 176
(pk 6 21 0x39de0e9252766b53a358eae3a93238fd973477d109c13b915c27027171b489987ec739a617cf2e7)
(br 178
(pk 6 25 0x1b6aaba5050a15ba4aa17cafdf8fa9a126fda91f6f4f29f3356d9d1be645a2bd1ff34bc0e83ed4bf26c78e5fbc41780e66378e0de28fdcf4b)
(br 186
(br 135
(pk 6 15 0x1eaa4476e40647df12f734d3e0f1d1cd390a3afe5347f9c1b120df48ef03b9c702f0a475511d38d)
(br 171
(pk 7 24 0xcadf9d27919e4993aa2f054f89be9f92170737d4e4f0f0fdbedb19c2a0e4213179471522126f9ce398f2f1bf8e8e10a35a9d94ea6ca42e2a263efe699b1a0996862166baf78286bda9a7a60a8aa98e4f8f8e4e93d0f13fcc725a2171122a9ccb8d0fc1d55454cce71dfe7)
(pk 9 24 0x49bbd95bf2b52f4346a8f95cfd03ef88fd5728d04a137cecdf0f11a849bf77a379c924fd528fca341e131791a307ee2353094bcc60f0f050482bfa90ad8b3557433c587e462a129311b178e539327684421e1d1fb04782753d8277dce4bc5516873e7823b912293673b1c5752ba469907a4d447e1fb2a885e8fa37e48db253b7e0c0e3b5b047bf40e5146d52ba7d8d47525f268ff10e848b8d82f6fb91052f75e369a6ebcaaef8b16cec7f4739dd79263f742a596acb6848a1cd60ed173d17c674bc84745a4722e502b967c23cb4e077e9229f4bc8d0c84cc6b2476fd11cef94bc2a17b4dd39059fa578d1bf16a2ca0be8cec9f3a7ea5edf95c5d278a11aa9d1aaaf34bd4d71a3233f38ec2363b9105742ea3b4a7c25267ecb32b89e0a1530a9de0e8b38b29d87fa8f37d176707a915316914242b0a651788df1a445b2429939625cdfc9d5fe4982a9f6bc471ae93a51adb59c5a469122a4c1efb91dbe0e3b49c71174e0f13d3d039359d0a74714681f4fd2469100ced1acae2910f61dbcb53b8cf884553c6af283894140efaf42b6aaa620bedc3db4dbbdef328bc17a593f7e07dfe7cd)))
(br 120
(pk 8 21 0x1ce463ca4871a9a3b16bf539ccd3b426692f66b7d2509262a66cc8b52fc7c4259e72e9e77a23e338564cb3ce47e65767c19ce4e97da855c8f049f72774a463e1c6474bde646acdda40ee5ecdb5105b491a871baf0aa64257b76e2137d0caf3b47c796d272cf3b746ea37a84422fa198f885189142dfcd05fe768612bd8eb3d6b755c2093e8e53aa9183ae8185522f38f998adc17d253e30b8f8b59aebc8ebb6afdf91e4fd27e152f6f9411d73bc2c38d3792d24f874b7ce8e1d8f90b6a990eaee781cda5145e83dd25ed325f4f633a5e1523785be5ad0e3727399d3041460e3b1e53e5aeb4aa66ca3a478b)
(pk 9 41 0x239249e8befea348bc17dc46c5b21f4147be0ad1cb2247fa497a1416fb9dc16abfd221ba374a19fc91e6f319ada6c995276853e73d536ccc75454e4f9bf74914b6630ec6d4eaaea4fc3297ca8e515ceaa7c72890c981dfa669091d260eaa52a27e0bdca3e0dc685c63819b7d25bf0d5463e2e3f0f61987b431cef870ec9b35fa19826f067c4123b563b48e529ee3738760e863e84d1a5292840e3f09a4b357858ce17a34a242c79399b5019d47364d0a5a58aba733e3e736183a190ee7947c10cb3efd7eb6728e38ec47cc7cf75e3f31dde0ef92356691dfbbe5af9ec6632a784ac9d5f282b7f9d32474c2f82f8fd22b29eb383bcbd203c2b749188276450e8d49498eabb8f9a31f3688ccae568a819c832413e64157548b1d18eab70e17a7c7e8d5ac5810477d3465d8d5395f353e48c9853f3e6da94c49cf44213b751329fcd6db568d55512953a4c574ca3477f2a78e210eb8e43762c514fa348735cf9e579c8f256cb)))))
(br 143
(pk 9 28 0x1d7a4ba4b51db847f128fd9497c3f03d9f9367dfec795f9c53fbd3ec2e8d0761539355357538e191d2463e823cbedaa20fc42d445493e1e452fd1aa7db1ca9defc54b79cb5aa8f369dfaea89bd579d31a726f75cf78b81176e0b9bd1a81e4bdebd4795e723385c6f756f9379c85f695123521976f5b8e60a4cfd965f7b40be2a34675aa654e5fb7a6d63526c6f622d7319c8e9bd5565b5458a1cfb79a9bc451ba3a994b9c631abecfca248da9b4b5c5629b278911f335e7197457ebb6dc8d73f2ce2e5a79ba4608b9ca29e6d71fa3664eb19f697c76e75c325debd1c580ed367e8fe7eaa6f3a71fb75b5cfb9bdf606c23b4454ea43f9dda8f855e645234bcf3aceba72e8e6c95e38d9da2f91426f0c58175d8be9147c5893794e0bd9fb9651bf6391cdd3e80ca6fd9d8e76ca7714d446d39d289bc8e34bcc672d6ca2c74db450e1add764c14ca22a71da937f54cc079fb5d6bc8a3a1fe79aff70308b4f1a45d1629c4cca7631b53ee98a3703c7e7d55389c768fc69b2036f04d9f81b93e5bf1f9fdf60631d387ea43fd743239cf018d2dfbe45b7b17edfede7c9fc224fa2aac91bdb2450e594889aeb8b574ecba3b6da3df)
(br 179
(pk 8 24 0xeb1c964fbeb1dbd85a44f275fc567552c9a43ca45f3e6652fb6c31cc29f744ba4db14f3cf6145922aa3b070ee1917c4cfeb3a51445c21f79517fa75c68c65fd39988b7da323b3367ac83cabab53a3524cf3c9c517d6063f4b50459710a8cd78ced459ec2f9319e7547ea7434945917348ab2e906c7a229e301fdc0f455452d6b0b215c4ece2792eaaafdfabec8b6d3f19bc5f63fd5b3c3f0331daf3a4e554af514f6487f1aa7df)
(pk 9 27 0x22a45b4b31611efebed1a05b9ada578e9c8d70ad5aca8a7a32fb9fb3c3defa9d942e1d863ca455907552bdcb7cca240e07eb2472b7ce46faafb5e37dd3c177ddbe88aab3c760f7407632ca7844120e971b51a97b82c69f20472d3999111c848b82f954e45491f97cba52cae0b9637adf6287715113659fb37f3c5fc881c91df92431513c228d1c8b9f62fce9f80ee4bea737ccf0e0cdb43ca7583a29be0887eb50acdeeb67acb6dc6e8ba7eb2cf63c385d942a961e5d1ca95117a5f877a5d7b1554399ee453214ded317ad2de65105ecc594649469ceb451c8789eaa5f87b6f58aa709f754e08879bf7c56f742ffbf8cfc7d3ff6a68550caa9de9252d719ce4e338c64f641c3af3cf10f317bd3176953815c9a24c9c9361db8ec974e68793bd4e729e7ded0ff3e8527b373c2d336cba4975a83d75b3c0519c2eda7276266caa94b29b775bf25cbe3926a7df585f018ba29958c7217030f68d2788b4fae650bba4e59e5a22893ad9e609d99e0ba2b6d2e18a3d83d9a5616cdd6847a640c259e1c6d62bb142a354ebab2f931b8cf99e1)))))))))
(br 141
(br 158
(br 145
(pk 9 35 0x1f86373d3713e8b5ce7509dd68e3b35bee6f21906df9488e9729868974add2b3b1f9a94d3c729bc907fb532e653b326ff618e5d188ddc740e6d1207c78345c4639e3e9c3afec5b5cb238cdc851e108e0a945a46ee0261a69c64ddbd06753591dab7585cbf5980c1112033a4648c3c1f71f7b30b90bd64c212b3590bc7538ee9849796ad56bcaf2fca7375858a6d7b5959869d60f2f85f63c0dbd8b097691dcc77138febda4c7c0ba30690642f1d3f30a11bf774de9e7c75f373f97efb013d42747c5f279ac2efba7ab30782d179f11b99dc0e94b3bda9d163ad7db31e2f83d3907b7e4f6db5d1f1fd502e1e0beb34a8dae737f54db66f31ec608dd67aba5bf4adbda8c9bc5ae71f405c217c1e0463b50340dfecdc0d53239206a10de8d480f7f58f0959dd617a5aa3b8b41eb5495edce52ab4e49b201e2233f45)
(br 140
(pk 8 27 0x2ce4ac0565cebfd6b404cb4d328b0df6608bee4b83709e7b4ca33c7dd60bee4ed5116c86de355cd8f37e24ca7e0912b5323bf51886c8fed954b567fe8ec95cdd84fe439e4b98c38047088f35ae97eda0e8f9cc1efecb11f0870a99da22734dc391c17ce6b72b3798cd6fb598e4fd22b6a3e733588b0c96cbf96cb8fd1b7fff728b5b4808fdc7a67a6af92feabac84a58f2c4fe0653bab246632ce5994edd29e61530365819bc9e6b1d07abc4555a7)
(pk 9 37 0x13f261cd51f88b2616e6e55031295ad4272bc3f88ca4be4cfe4f74a9c1e8ed665784fc4933fdb08afb07a7f2798cb109c77892e9fc237dd2f613c1b6ddf7fed51ccbe20a95dc4a073c69324c49c8f4d4fe271d54b8627679e3cb65592a70b82524384bb7a4ec81c3f1cb417bb9be319c9ba3bee17fa6ab2363ddb2cdd59b7f540eb24a73a6171eeba0eb2d591c8494fe3b4959b78e41facabf6067db69dd4c36b28a7f45f6de56a7ea564a22cdd1f2786c1db61e0ce6d45aa420eb23b9337e4ae4c2e7f121f6d05f7aa5b53035d2fdab039049b9d88f4e7f490fa7e0dd90ba4c3f0fdeede7788db5d16abc93cbaee3b1d3fac8e43f179a7f083108ad56676217498fc4ed6e7834ea961327c7f5f69f4c85a8658d5b96385b67da7b1e613a53726b9b98f751ced195ae058f37c98de7e49afc963ee6f84e5aeaf13726eedc842f596537cfaadd1cc7c2729c498bc851f08f59c9e49a9532392b296272bbb5cc1ccec9254b35f285cc789c3acae48a26098ce829c9620f42f5536e1ec111f8fa9ba4c243926125fb0964384e57ae93f8c584ac3e7a4cb34509495392a32d4fd2d8c2275397)))
(br 160
(br 174
(pk 9 34 0x1fb68b5ae3d4edce9bb79976b495e79ed1768d6a88d5df8ecd94ed4af7c9ac2b0cfef1a4ef00d2ed534fb5a5bf36f179895bc4aedc76520ea76f477d5c74b7392cda6340dd1101557ac84bf4aa70e8b9f75b87fc4e2a7de80d3c75cb537493d4f94aade87bb865527b773202e293b1a888676f6d93eed4eaa578b67c6f0c7a70e350a5a5ce23614edcdf760e996b9e7b43abb8a0097e57a16edce2d6ba9d2eae3c9f14d8f6bd274fd89d3f2c7b5de65aa71c2829ba606430b04b94d99393f22bd8ecb44144564113a71faf05adb07aca7aa19855993d8eedcb48eddde19c36e22e2bd91d4cec58f59488fae0cf867c7bbc2082b7f86443b89621b539bc115d169de4adaaa724f1fef848a9156140ec74c1a4aca17c2d727e1b9ce5b5dc619f4b3052522df37b2b8ace37d553b6b1e860681fd35068d26f864a4b1c24193de59ac847f65633af920bd9c97cea725832ac37163eec12aa360fa5ac7e281a6b6f9bc7d6b996aa6f275b412ab1a9571497bd53acee2c7a1a52580dbc08a50dd9299564922e9614ade805d3c461a75b9d21a5dd39845cbb9c60cf4cad15a95ae15c6e38fe86a65b4bd98c186ccb550dce8fb1eee3f45)
(br 186
(br 145
(pk 4 8 0x228398db63f37ace4f39)
(br 166
(pk 7 26 0x4306c850a2d123ffeb1cb146a4d0553b7e924a46b5a587728687e0e878f0b59437912d79ac4690c986cf843273206d9c778a3cee3a7f14e7537727c24eea3c7fc49e94e9f131f2aa9c7e3a2f9625af12786cdeb3ad7b9cca1d47aea3e04861f9bf0ea6749487945a913b80898af16a456bc7fbe347dd2db37ace4f650121bbb9)
(br 164
(pk 6 21 0x11a29457394ddb568d37d2bd47be47ec7d511449fdbaf8c53ab94729e2ede68b26098704995167cabae99)
(pk 9 26 0x1acdf838951eb38719de6f65759c8b7acce0e75abc2477d1e95f1a9d94939607918609379dc360de35ab56e72a475e2ba167ac36914287b654b11f5d2b1ee2bad5d51d79c244b41c57baa1453264701a55d19c23c8bbb363a2457a44ec431aa3a0a678603a3b90ee2dabd72b31d0ceed69de02ba85278ebfaf8d6739db0341c64f7af489df2b27a4a9d1b3e936b5f2d5fdbfab349539d4d6ca33b7e2512e29f04bae126b937c98fd61df5d1a12a5bfaa02adce5146f27e442a4f5d46b5c8a8429c6f3e2d24eab1ce532b3809f90d9ab692355d6fdab1a438d5b8bd7155a635b8e57a453eb38fd248aa7213a80839ca9b7eba267858c5122522c993f941d4e447574ef0ce250d4927a45b79629cb1e452fd3ede0838ecd4edd3e778540841105bdb96a75cad1c48cf8eacec7d7f9bf3bc3477bb75d1effb07752eb58bc0f71847fb010712b91aff4af30aa5b0677e6b5d3a8ef76eb8d1a84103f5fc434d3aa09e736927fa477abc2a97b6c82b1ee87408db63e4e1420a10edc4f392fac067d9d1ded65fbe348899c926b0b6dbad0a521573a5f67109270afe8ff5af3d58e8a5d4f8dbb))))
(br 189
(pk 8 33 0x18f0949776d834bf27b7657809775d87219330a0a5fb886cc3762e2ff2a9cbb4a2cc890b9c75191d86d7621b3492fc95554fbe12644efc2de0905a6dd57721c206c7a2838aab833e0d6573aed6b84c20eb37398d277ee89e8913d12610dcaf89142fc701c48267c052792cb1976fcf94d072380a779be4c93bb4b0bc5df1c763c744e258d389163e3beb99d0a993822faec2a5af5bc85e7270b4fa3bf3530c89c769534bcdb928d0363c7cc8872ca35660886c954e4207aa25ae48f39ac9fdf8c38f169bf7c9f3a650d4b7318c33c8b6c5a4559d3d599fc272b51f5d75b1c75bf6fb9c76f2b0bdae7e2a8722b7c5ae93984e96e4771d13)
(pk 8 32 0x25c8f9f9766f6b9de294391c727ace3a29bab6c5fc88ee4d749347d24389714c86cde13ad49eb3be4a40f4cef497d82658e81e3ecba9daf54bb09c53696f63463acafc1df737b4d545fa456a5ab39de42940b6568f90a754eb3aaafe7c4ad47afd3fbe0fe4dbe863a9f732a84923267f04d34c63ab206f4e120dbe03cad26a74704dd0dbb89149874317807e2df17d6677a4beddcab2b2483a11dee81e1997bb08e4fbabee52baeebb17639285e8d4bc20ce46a5b16f63e963fcba5e9db92a445abf09d546f63ec74f39a0ad70bc4c4abb45))))
(br 161
(br 120
(br 139
(pk 8 22 0x10ca7731ee0403941e0447ede3a86dac01088ff6c3f911dc748caa6da47b6f23e97e37c33414884ab76f5b6a4912965cf0bedfb2b176a983df60aab5351bd4d9756edea91fdcf48b6bccef958059ecb89c13a44dfc7ed799e104eaad3cf6895156acb99f948ea68fbd40aab4485f36fbccb9f767dac9bd8a6c7a1c65784d72ed84e12da5a91e5d9cf8f452ae256b1d88b47639e13bade41e9119d973f4bf3b5426a63aac56785caeb2f921433fe1)
(pk 9 36 0x74a63b1dbaa4bc547f85db59706cc45f63c1e07224892f9894b486434bef00a7d0569c7beaeac60854493d9dbaca9c672bbe36d611fea6a3ebb0ab2709f3ccbfa95474c10db56ca8880a0547ec31ef4d5fd85290c4be13b693de24da4ed561cf31eef00e245a06b2c39e3fdb61b79b5677ed06e9c065646f914e7dd661cacef3786f02aec1137d53427256ef0165ea95bb9a3e470d849f8aadb17d85e64afee78fca75933e0bef33f1e216a96b2e3df5564910e2747c91bb3991d9cd61772233e79b7f6c7919d954049436c621996ec8f86d766b37bcfec247d11c040536e15d84bbca5356ae305774ea816a3a3e6bdb319939b5dec781a9caea6b3b98adb2f94525686fe096da561dcf076129bab0d8ad0cf2b310831132e76ed68b44e55bb2d877de106c9de6982a864530585d2f7d8835b9fc7f06104745a6303593f9d8fc0331cae9c3f21d3f910cea394e3f8e0bcd3bec8e3df14247d3592a1))
(br 105
(pk 9 29 0x12c48c31de22d5614c909cd286d1fda13895928b556cf93fb547c309c9f770dbf4958aa5ada9959c1daa470321129565f1b1e0889515ad09d873c36bfb5c7532b50776e7a509dad8d04b3d1a045af25845cd38dad7f5f69163c96d64bc25f80b3ca71ab21bdb08a27cbee70d9e1153f54c6dfbb8e6364b8da71295a730454eb5e13a34ee8c596ff01678d65f3fb8f4916316c6d2a984e9645c70e9153e13a352cc4da8d2fc1f31808c4273ba99158e2e6782fe444a561398c4271bd544131bbb5625470fd4bb3cb412362546421c450c406583a7c0997891fb3b1f33ec55675383967cf1ee044539c7cbf3ed2c4502b397e6217d0dbfc8a1b2797e57822c7acb0b3cc691635da25244ee3ddb3c4122a3e5735a1b1e2bbbd5b8bca9ce65b27c4edfb56ee461ace6aefbc769b06ad5eabb871ac5d1ab2469148d9e18bbac8392ecafd4b2112f7797)
(br 192
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 109
(pk 2 1 0xbf4b)
(pk 9 30 0x2d45f0a98d64fe3e9d5e6db5336f28967c2e42451be595e77b0a348c9f35c763555ab211d8951df701b3f222521cf2aa7c481a23a50e3679d5de4691705e06ee4b4612e125ffd7990b5633a29542d8d590341b3d22d58edf74af1c4152d3da8f9644e25e0daa62653f03d0c5f2c4cd87f9f4b094ab21ae7d093e473b53308552c413a8ce2e08a674bfec2e431a0959cef2bc9e72701078671582835bf90a2ac40d59cf47f696c17c04da844267967a81b9efb99ec394af2d988913b70a85fb40509d320d594bf679b484ce578480d9f64fc1328a6204674f49594fa02bb7ef1c11cfc25b67d90b6cb25a82fe1064fe171e7d85ec7ff69c73f1a7058e5fb6c76912110533e52455e5b3a36cedfec9a85682815fb6780c841473a84ed7bc34d325c6b3b1b72a7d9e36b28d21b292e150158edeb3d2831ca7d3df8f299f8deae5bab7655251973d3d31b1d64af550acb64bc7dd90e5ca633ca66084b145f428e8220663db3efb8fc33abcbf1ff1d8f329de76cb65ccf3bbb25eac177707c5d9d7edf762b7a02cf66d9732afd296cda0de0dfb0aed1f4974b59c767bc757e5bbb63cae569778e3f2ee56cbbe6aefc3a42c773))))))
(br 146
(pk 0 0 0x0)
(br 118
(br 185
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 198
(pk 0 0 0x0)
(br 163
(br 145
(pk 7 25 0x3ac57430336f5b7b1e029795aa72c49735c34a4eee27e9bf1f5ae5695c2fac2c629fda419382a3dd62404e67e83ec533cfa4d50cdefe3a66fedc573fd983ed5e206bde57556fc252206d9bb8113f5ef5e36d71489632431b7acd4e11ae1e364e30685e6f489625729598083d8f0d8eec68c189498f46736dcfa1)
(pk 9 30 0x3910fde0611c1bfad7083c6f7bfd9841b94058bb46394e1078ad879e67ad8271cbfb6283404f3aaa72b83d0eec2a569ee4b5b9b985dd8f37acf7e8eb01f78565b233dcfbc26f638b41eb53dcc4c32f62809d6859f31c8dc85769e7edc7fc78bb2edfc7f52b5fb4e30190d22ac79b8f3fb1a41e02b7ab567b1ead3f635ad09bfd81f9ad42acf3dc2b66a7a8be0223cbd8f9100a45671617f68629ddbd59a8543de12d83c052cc7c776c2b3eb48a14b16f03c6c7ddda45ad07e5186355a773f76cc7733ec9b96d558b76d60ff9f76189dc2e068d2d977d63f407099f3218a3520f63f2e3994a107df798d7b2b86352fd4d6fb3a937d68a70a9c5f62b046f4b8c16fddc60c282bae30beb754aaeeef20291f084408ac46d6f3bcad7b70150a47b237d4dc6c91294635b557602a143c209d7edc181f3e732ab098d71b141e4677ca6143c49bb1e97897da99d7))
(pk 0 0 0x0)))))
(br 163
(br 126
(pk 7 31 0x2189be13dd4c1fc469cf7d8d29963c23c05373edde391594f38c39768b3fdebbe54e6b6fd56fd66b273a329c1966c27307ad4c165c9aaf6860d296dbed567c6aeaa9d5ca758861861a609d4aebd96d2252ca2e7dbf8f71579dd7671ceb5f19c4ce2d6165d0cb13f854e60d03c70b45f319d5bf5335a9d8f2c41a0f137b5c79213)
(br 166
(pk 6 19 0x65bbdb2d3223f1c2728f9fd4335948bf3e1b2580a3091027e9091f1b390c199e7e7123709adce42994b43de84c6b0d18bb71e43c7)
(br 170
(br 174
(pk 8 25 0x1fad5613191b6857288659ff6021b63c11520b832d80e348db30fa657dc32869c60f3df0ac703599661f5aa6db43ef5ff6865b7eafe14fbc0cb14a12190167a7e4b1db6dea7d197f7096d7b63d0d9eaa6f0d81d931e9dbe235bc8dbe9241912e0d4eb2aa7e63aaaca9c2f8a4f8fc36c7a183d0a464206c7e253863c47d388bb7d2c855c7f6f90a4aab1cc153b2868c1016faaa5b58a78d2131aa8bc8fa4703219e20a85604c54163f2173c470d237ec2dbbc7d4353e537ee3e7)
(br 210
(pk 8 24 0x1ea8633cb2cf13599eb6df3ad8549c525db8a4d63d71df6c1238aa778bf4dd234acf388fcb8d31c6c020c63adb7e9c967e6d714fa12a98698a42f03f3571db949f27f286c9fe2992365b1a8034ca79e76e20805105de7532decb28e42a71fa484c5b9113f94fe9163ed8fa3ac0b594f9c93bf718f790a49f771ed67a451a99536fb9c7e6fd38687d7394a44562ce638f)
(pk 8 30 0xaa799b6cffbc27b9d65896d651bfd3ee199ea5242611caa9a88e750a98fed8aa7942eb327d95fc52b10bf1a575949da3f5382b9e7cecb557b4898d192c7094f138a5863ce34a9c2b0f596a447f68cef32da659efd5ff1cda6347d832b38bce57eaa7aae2853a95dce0bd6d19590dfceb20d4651cfeb30ba346cda7a9b722d6016d37ef92d95be842cedea6626d020bcfe03bea7027940567a483d59a35e615a9a195c7ea7aa7bd6c55ca3fe74886fcfe26f8fe05ac03190f1becf619f3dd0cb121a5cc66f0a9ac2696f6e6d3f0107ff68696df3e8045e0ba929e5215953b9c3fe20c6d4903525fd59facda2ec7728506a431a097e7dbe01a74c92f9cdf6d3f36f129e5466d67908de2e9258a1b6cd6ebd4e73ad9480b7d55c5238f)))
(pk 4 7 0x7dc2aa0f23e21fbf9d246c3c711e5))))
(br 173
(pk 0 0 0x0)
(br 187
(pk 0 0 0x0)
(br 179
(pk 8 29 0x1740e3f09f73b43f219bb1e53e389b1c7e0d6d0bc6f425fac83a9c0ea73c138533f2a5dd9e7478464395d4e4bcdd3eb3654b639d4b38fe91be1d8e779d577899fce0291a57b7c48712fa1931b141a0e0fb9c1647e380ed654b09b99b60f7e817cf7c95ae76571074b6383e9edab46e5e3e11134dd9b5607b229a73cd699b95ca7f64dd773db2e0fc7dc40fef9db9d45f096d8637df256b2a1c7c4e2936f10765038903f3a5edf77)
(br 164
(br 178
(pk 4 8 0x57b8848ef3165c861f04f5a72df)
(br 126
(pk 7 25 0xba7bacc1e853f81852c759bdde6360faca4e7815e2254e172a8725f0b9ff3dd252c78e5d4e0b1b09490e53868e6553a5783c113fba4ef19dd692172e899f1cd4cef2a8707d24e459c283ace152bde6c739756f0546bfc3d721582212851353fb985567c40cabf1834735ec24383dadcf650b9969c1f7495fb4fe85d4caf0713)
(br 166
(pk 8 26 0x59ce36a5f39f6b907cab4e068d4936a1e399e2a0d2677c8685d267e3c33cfed54965cef13bc6dcf3f3599ebbbe065d9c60dd387e1a8d9f264db3ee75dba42ac7acc9ee38921cb2d4da5ce3f0a97d0cc60e0d5d5d90a5ba54ea7940d57807da923f538550f3ce70d65cd6df19aa7c7f55b796d25786ec50be74dbbe4f6e5970af8a652cc73041aaa0fa647f8e85fb3baf06a1ddf2ce7186f6a75eef74b1fb675e3adfde8841512b3396f98dd22fa58119f76b39b5c8fab54fb2a59adc4cfe7d68da210e8d4bbacb8354c8be02a713)
(pk 9 30 0x522326827e77834a4416341e156adbffb0365b8b29669c338b80e2ede073bd2d96a83f0cdff314cca1446a963c1ea7597c67fda7f45f6d1bfb538dc67ce48c8558f233be0a989d45f8605e6e97650e95fcdc1a99432b3bac7f8e8be85189d2e41e673cce462425206926d8d37d2e0e072bacc7d3ab7c970d94d5652da9cda5b7880acb8671ced150e4cef8d0c722aa7015970ff7cbe59a9e173d9eaa5fb356de41ac36db1ee292029e9969c0517ce9af285218b9bfb4857b819e1d36d21104bf3a96d254e02c68722e5a5958eaa856de664df77da87ba9f3d94670ba32b54ddc4bf32e05be7780a6d0f0b6242f8fd682e1f93f0dce420eb202b2fb49de7b82ff69cf07df01716d1de3aed536f98ea8058526ed6e50735768ff1dbc3f6daa9d59759d323a721b06b7d0a2f80855b55e4dc2f84f5fa1986670cededb3906b6aaa640597967d966fb650d95c841cca0a87aab2379fe787375658f3bc256bad2ab58abf6af0754cbfaa77b1ee90784ed09f05f3f7aeb6dbec54d0abcdb57eb62106d5050ceb642573965e340331a713bb))))
(pk 5 18 0x1d21543096b56a0d5bd63dd53b1e2f8fa991680b2e77)))))))))))
(br 135
(br 163
(br 186
(br 173
(br 104
(pk 6 16 0x29e592fe522473183e9f29c242b65eddf67cbadf794a7e294ae02bb20c9ee4615464e5f2ca9f0d07fbba77107d220c1d5f)
(br 187
(pk 8 31 0x6fcee53956a3125bc14c95a06471b9645c31f903dff44933194be99fcea2b462ca4b5ab6c9ab6923bec66e0ce064f5990cf9a9416ba5f44df4c97a4dc1ef298cafefd7b23d50310e3d81ddc46b2c2ecd52f32d1c5258ef943e8d1e72c7394fe02978ea5e937476d8387bbb0c4ee7f5b3ecdfb155a573aad576a22b58d5e6d68ef7832c2ea64bae362a15b6eb7bba4ca7f3ad858e09ee7fa6e4dfcc7044b5a18ef8191e68d46f758355446b94ad310c735f79e083f2f0e4c52f46188383e0d31918622ea6785bb8ff64f0b9b95faf0c43f8bb7f8acf07cc6a468e137f7a5e5eeb81a3fcb298d025fcef189b75db1cc6aca3495cb132a31ebef46c1431469cad862572d91c7b4a08f6d819c2c8e854bde0809cb98993dde6bb397587b4bc26c1cc699552b6c8e3be539f1)
(br 227
(pk 9 28 0x3c101723d71b5aeb2b8d2475dba47b1ee12cd469382cf6b83eb277a9b91e4d528f76fc2af9445bc045fd0cc794ea577f239eac7433824190a9c2ce6aabb7cb154d65c44ddeca75f1fe349e319bab97ec6f4dcfbc531a1b8b6953170a65b37aaad7bdcef4a1526a123fc04377491bac4b97df20b8976f1a5f2775536fc16705eff1f64d58e2f64b34e596563524657b59539fcca1f26f1a750607c7f79b5cfd9b9d29bb34fd75edbc8c45baafbcf96bbacff0f5311b9efaf99abe4545b3bb3cc163fc5bbadd20f75f75eb20321b9cde7324dcf915463dc7dbddfcea6f26fd2aaaf918f726c7f772aab9d365351058ee9766d9544a725dfcebb225e22e966e28152b7a40cb01ac8fe7049595469c972c805fc0e58f73bf3511c0565451120ca1982d4d1971748ff31deca7239bc9b1fdf29bb3cc13191808e8b78d2223834e035975f1bc8e8dcbdab90a24705b7d59f)
(br 207
(pk 9 26 0x15638c8d2475aa89620f897caa49b84c293c66d882b82df3a9fa34882117cd90d12ecab6035fcb78a65465182eb2461c60bcdc7b2ce390a8c832cd529acd384a112d9dea27be9dd60d62a19d53c620aec5fe25105bf012d871930b0374acd628d2d75af793f41f56e2ddfc4ba30396234b2b777b992c242aaa4ba2cb5f29c94dfbed4f285bf7925bf87be588f3fbfaaf96ce615f3298acdbd72592ac856fe89258dc65fb4b3ef7ef92dcc92cfb4a1575f825a8183495c9edc074f1c23fd9e0d11711c4bdf8945c8d442b313af46a73015ab6dd5dc1a4fbb272a695113a91cc62dc8c63464df1c1bb7f16ed71731418fd7325fcaa9763bdccb672d74dc7f52474f1a3b8757f9673468945c4a1f2d75c73f935eaab847657c96c22572c8353aab1d6a8cf1)
(pk 8 27 0x3e52e6dd7b62a88a2730d4fac90b1a477f2c8319b03173dd3c677a6463b9fdaef90f6bda881a369c3a171cc1b937f547f3b8bce526e773994e7cae4a47515565e2759ef1ef376f9cc74b7e0ab7105b6254dd4ef6691e049bc4420ba93706779b23fd5f1d51c393e3ad9efe257725dae3833774e6c25fcfec77edb83d6950c3766aec623a3fc8c052f23bed3f4c294a5e4a7e237d5006158acf5107ca00cfa9ba5cc1ed761ba5ef7bec7f9bea89cd3ee463af81116e7ab3d4eab1a11c3be73ea672e24fc68383008929b29cdb53b3536e7e87b25d0dc1382c19cc376bcb)))))
(br 143
(pk 8 19 0x25c7cf723eb6208ff2c20f491c46e694f06be1d12ef70e37dfce6a61b4b8d71334fb556b1efbedb711d7706e679dbb22dd2f7bed1a45cb063e5ee2a3f5bf3737c240f22963fc69d754129bd38de0c968cdb3a1d03cd245370ab5acd59e9e99ac77629b8cdd23f2040e98a3f541cc6b30eaab6e1a69cf6e0caa8e3bcdca71d4b7bcdbc693746fc8eb0e96595885d5f1b74a7bd2e75ad8af54f96b2ab0406985c896616bf6e3ead19dd2473f5763a97b9b9)
(br 179
(pk 8 26 0x3281a730da8bed55dc1badd1a911decd190ee0d8c468326c03ca8b5d92995b74dc380d5c08779932816b13205669b8ee4a134b62a3645ef39ab44b730d81e8a2d71bed3700d50dd1aa7f903e0684aaca739f222aa8fabe6b29191e6085c4be45bf4319dad6d2af83e52b89aa457195ca5c5ad250a9b8fad8ab37f9128454e03ad832aa643738256b5abb6d2e662aa8a9b470360dd57703393a8a5e0880cb61d1923f763bd3431364f64773752ec0d2d5f07d094ca4371ae4994fa5a34e0a1966a860106c592e9cb7095dc8566806658ac7872b8054aaa9c4b3e42b588503d613be17f8396e1307cb6aa0b7cdcb2518b359aa5e2960854b5ee63aa100fc179bca33737382420f84cb6a27366a978c42a8e047889a9c49b6b22d9add81432b92e9f6f)
(br 119
(pk 8 24 0x4bcf7afa6e06a2978b615d6cd2b8c5643735f1e87be472bfd23ddef46699d412cd759083d06fd25b813ae9642a3d3d0a8ff16edb4dd8f67c7c8fb98fe8c58fb9a1a1967bfac86ecd01eb8ce47212b856af967b6a6743b760379ab8cf6f665769b3b747ebebd9d466e65cc95d22e36b6be7719d2225160d2df370ff668e4208f4595a311bcce66ef811ee6df19c84e83d2dc8b11ebe0c97855bf7604b0b12dc6af9fa3acdfb2c285d771f56e2090a5e06a63aa38b75f910ea44ce1d629b79fea9b991f9bb9)
(pk 9 28 0x53128e0dd8b72919ceaf652a67a92b6ceb5a5a407718496dbe1365fe4b8be2e164e8be75061a05c33dd9d0901214ddc94c338bb58b3bba715e581747c1bb8a625779551fe17722d469674f762ff36eaacd6d92e42b3253b8680d6246b79d045d20f45f4dc24d62dffa28aec828e7762dd29dc2bd9ace7a193e8d3825b0123832133f34e91b4e66e58699b9be2dd7625fc2edccdccd02df4cc889566d68ce8d1feaae9536da9c5f489ad2d169b84eb932963bd3a6e12f7a8b6d54e6be488ea6e122dcead720c8220f412773416d28551168e8345bff45b1d7f1fd134e048beff9a67833785b8d75f5da6e726f51539d7a4eb48945c8220f47faf9573cf0449566e539c99c125b861604aa17dcc307f0684d4e953e16ddbfa749f77a1a3c652e96d8be910a9ca5b9e5)))))
(br 174
(br 106
(pk 9 29 0xb9d23d75c1f4caedef63d9eb543669ddbef90612baf5db3d33859a4d4381ecd549907e581f16ec73b8106f17067720a770e965e8e0aed66246f01556b1863277a7076e695aa45bd7158584e1017c9fa2f48cc683e9ed32aae46137acf76b0b3ba19ee56b3522aa0fad4568a9fa2b71c73320383f327aa34250fe477df28f2dcc4dfe631c83ecf5c6d73e838639a0261addd28661016fca18c381dbc63ac6ab5d2d9e7258bed5f0b8b717d54fb77c28536e9ee53097bca67b7b893dc70201d8f0bde9e8bfbe36f66039bf0aaa8f07ce4340458cc2e7acdfa7328d05cb5a1a35f23883ff576eb4b598542eaa6b37d9db235ef5925d112d6a8b73781131a58d2ef2472518c398220b9b4b82e0edba34cdd50e0ab7cdb6cc6de19ccdcbb2444e5623f73c8caf198d1a0f09d2aa9ee380dacf7b095e5dd1a6de7b1c5b81097fb465f2b2aa8d4f4c3220259c7358912819df7c4bc7a703d9a9)
(pk 9 29 0x1e691431be97f6798ef11c23f61551c239917732b36039a3b894c7f7ae4cb79af1a5565e2294a6b6b91c6212c719fed453da354780932e4cbef171cb35551f158ee35d7bc2b2c7fb1a485f24ba746e9b32a8d7cd735ceef92153e125a32ab930bd4abc46f1746ab8e4a51acd6f9ee312650a64f85679e1de77e8fa50ba88ce1f328064fbd767ace641f2dc4716e59b8c18385e1096d2c7b3dd2b20272573b76b462956606addef16e4757c398423c08ebb1d9ae91dd479c8c50ae937b3c1c0c851aae18e66be4b15a57044690142a955f16ec5679bc82dc447063146fd8043f6a2b8cf99c22dda6c1f6b46272e2f7a36321b6e4edc8f8566392501d99adc10d3fd05f5a82869339b6f38d12e7f4f566cac71fe473ca779b6ee3309ca9d9ea43130b7cc8de233840a040131f09876c88bbd4eb397542fba48ee29e993b5ac520b414970b9a32822afba49ff7b8acd9aaa421b073973a9fcd8e243fb28183982022ec6dfbb))
(br 171
(pk 8 28 0x328382bda532af81777f54e8d0fe5b7716e4384de3f85bb60f47facd239a3bb0a656910bb7be35aee243ba9f0b058052463eee9e34f5d6683b6f319c2ab3982c85d6a35855f2d208b900b0cbc4165b14ae8d536ff5d9bc5c16e95b653d36bbecedcae97bf4fb0b841994bc2ab34889729bc1c439a2557395da925e3f548085c251f57c17e277c73348e8d595da9dc45b7eabe0c9166b5d76096b5fc0c4c978cedf5381ee18c94ca5be2ece82a1d1a0416e9a92e10b20cc32cdbf058b87495c80fb89697cb9e5e7791019c898e20e9c1b614b94497282ddee0229dee53a5297c9dc97e6255396f84799d9e87d25df2f72f05b83b330a89b70ce04391f9129c940d2c4c3ae70112fe2441eacc4ac1a65b3fb9df277c731)
(br 181
(pk 0 0 0x0)
(br 195
(pk 7 19 0x77b8ddbd375f85ce65731dce6ebcb710eba59df092c3e9ece69159ab8df1a651b30b5c2fb9abe29d5cee91e901c706c94a73aafb140dc376611cc0f11cc53e6472116ee2fe9d30ad707caeb2df6b3fa279a14cea4ce1774bc5b932e79a61e2176b9855ccdbb3a5fa1d6afb)
(br 78
(pk 4 8 0x3cd6abb11c634d1a1357dae57)
(br 180
(pk 9 25 0x132a6f04090b284aceca03201a3c74751b77828eb8e08c4cc7e446edcca3be6416ec2357d8e574c98ef8748dcc3a4b07d21d064f2dc17e679a57c8b74bcc45fc21d54c312b95f18d382863edc7af994ddbbb9ccc37647210e4b07d704a0eca51e2b8ad842af982bb98ad57676e46b9b5d058eed729c595c94eabbb8c79baf11cc73b087539320df2ea3ac588e5b932b3af85459d7e994f5c843aeb7c919fd84855c2ba51315e34471de412116fc407612535b1c367f23c60426ee4262193b9b290805286e9f57d846376c60dc7fc206f91d4c795ad25f3ad417eb88dccca743e298e95b96b991cbb132ba354ec71fd952d1aeaefa4b0165af8a0e129c261bb2a10cbd7e5eb8ea4cd9b2a9d4ddcdf9af4cb73287c572d7ada6c2a993791b2bde3b96e136b9090509dd80584258ed79607b8c61750d95c3e3a84c31776107d1cd7a6956c0e39b5e58c4851aa71aefe0265dcd28cb9bc7ebff9be42a63c22309591d610f9948d960c348c44aaeadc8eb2061b4facddc969f2dc474cc5a9)
(pk 6 16 0x299320471a60cebd5c46edce36a9105dfc4ca9b9871af5c475fb8c1a75038dca3dbe628fa1b5c246f873a01aa25910494bf8e60f2ddc31bb2597b23b3a7))))))))
(br 158
(br 145
(br 169
(pk 7 23 0x7ddfc041eb5a1ecdb847e3e8f0362f3e64e1d1b9ac0f3b0383614ba0f3703844a407a58b8b6e3f094785ac783d3e1e8ecfd0de718852e9d9843a3fb4fd4628f16dd232ce1434f1b7352d88c1ab32bd37618b8d26e7fa7)
(pk 9 34 0xd03574db6f628d2398d96cfd0e773b38e3c39b68765c081ad60f86bdfe1baa256b8c3a19a0bccdbba4eaba08b36c783e1dbba5ca6da8b4f46b29f2c92b0e0283d3fd606823f7039d0774f1bd4c080a47069eec51059d59b2bc7d59a0bf707d18385e9596ccd0700b6babfa99078f7c7a9ad4fd730ddd63a944bbf82f4c6d686edb189ee032b7da2d08d6022fb1e9c6db212d95e733ec6d2b07a7f7580d0c3a921c69e68b11ceb07c3da2fe566dba45810d80a7e8b8110c4e931a311e3c07670142da68c716eb772c51aaabdacb2e230d034e92edb7f494069c060fae4dc414226f1e62daf34eba029bcac4a1f267ec5d08d301146a429777045b0e26e7537ad51682badf652d77717c184ac2252fb014deef640bdddcc4c98b2eb575e473b76b8b9af1a29cdc8e5b5c6aa59cd27bac2e991c17707e22c9ff1e4323eb06b6c4aeb59d0cbe13cbfd20223b9edc20c67ce6020f3f516d7138459b43ec565d0c7d714a8d068185e5b1cc397e7ea9c27471f))
(br 151
(pk 8 30 0xdb2bf2a8f119dbac1ea70c41c35a8e6b607b85b1eba2d36ce85e8108fa75a6dc5e6bed323998d0f5c3a248d8c9bf0fe5b123fdb6f759dd6e9231cc0a2c0c4686760196011dc68fbfe91a32b50337ba565d61111a116d0f5ca74691b34af2da7ed219cc5c1246c7bf43ee1d734a4223a7599ac1205640c12032cf6f1bb42e871f0c44e0e0811fd3dae420895e5face12dbb33dcfbd56ff1b5fc4f5b39aa91c6f0891dd3353b3ef4ca71a8c83a957197e1383efb23a354caf1d8b91a1da345cfecd0bc8e4273062583a705e2bdbfd75bd6719c0d4e7059b12c948cbf4cba84e95aea9ad8273abec6766c82256d84ea70529c9f54f31d59d1f4319f694e5c755f6a7f22d8edad16882db6691b991f55d729cd709d6c4e5cf)
(br 169
(pk 9 32 0x638f3898f7b95ea6462ee7b8933fd0bb5cb35fa9fdd6c31aa9642b592c170e773b25aec6a9ca73a8275bca15e2f5c43948b7951a4f0ce75328b1dc373e04853b8dce20de65cc4baa4a1b9cdfa1d9754c53953d190b82257a9cfe0f3705f03d42e3cc4edd2ce6d7256e08edc6e18c335d48627f98f7e96c0f5184f84ba5516b3dc42e7f4f53a182251e3dd3c3c4a3b0e47c344d9cf3cb64ba32f94b358bec783dce257712bf88e1a3b2111dbf279044fb2005cdae5fa2297662f92e3b4bc37068711fba4bca76e0e42ea47ce6a696429ba5e1f1ce9c9f4583d2b4b7d93d3718928b9d78963efb18b5d16978ff4faa81e9e9babffa1d650dd4e3b59169fc31173fa38c730e5b213388fff4968b731fe01caa7550693c4787aa5e3b74e605a4b052919ee808b96dcea78d10c349b92b89e0c37d8087a4f07c203bfa5fb35432d8b72b3b1d6a9ef0dd99ad3e25f29169f555de0b16d3cca969fc24ac3e25e1a709abde065160e951ed)
(pk 9 25 0xe0b14e9e9d7f1fcec8c3a00769d73430f47bb78bf578177f7d99395edb530776dbfdad6d4dcec8d19593ba352c115d7dd2e1fe5d98decd2bd1aa68616834b59964ec19caf557cb7a98ef28db1aca869946474af27bdb59ba9544e232eb4e5a95eaadb1f03e57e5d3c7794b971dd26a138087fa9cb29f285d1a25c7d4a4dc3e317d932043d2e811e0ba684e67e5f6c3396bb7acb8c97d60c0f5b619954edf96b1e79882d9a8296baccffe92b86fb63c173aa14e7328d29c4e399e7b667de32cfd6c79d47612f9c30a6e9c84cd635d780ac2f6bf95e426a967dc440f692b2efb9c16ca06cb80a334e2d430f555182478fb3159dd6762ebf6ab709c25f29db1e86fe063f86aaa9b78cd4952f4142edb5d313b7655a8caa73165f34992f5d2535ab6ca78ca666e652334edb17a371d54e97b5a02763b53c02295dc1f3939377f03334b4cddaaca323bb780cfa0bdeccb81459b48ecd3b09c063e9bd74eaf923d336d5399080c2766c6b1e1))))
(br 160
(br 183
(pk 8 26 0xd0759c0fcdbfc4f959ee53c151a4ac5c1cdbd73ce5e538c9192f9bea4da417f39127dbfc49185c2a3c6ba7d2ca41d8e91c2cd46b98ab6bf68e6db761397e8f9c4b307e979b34bf05cbf5227cdcda76772465aaa8f861b73fa1c6e521b48ba40cfb4941b3ee972d03de946b29f369fe452f8525c64290eec4b310b3d96a3cc8f2bcfba8f3b13683a34a614323cff2bc1af721436054e3d59a773dcaf4bde60e11bb83a459a95ea709866e6d5f8947bdd614880a9c52e2ad368dc46b9a6b6719b54fe457c8e0f2b4ddc689b53d293fb9b9f1c48ee23246ec676bb350c0c2e9ea70113)
(br 178
(pk 0 0 0x0)
(br 174
(pk 8 26 0x11d3b695ef7b5d656aa68fa34bed54851a72e3be0a70a8f0d9fddba45aeb53047d668d2420eb2947235cba1b224887bbe5952578df1a59a70ad36b7a136ee1d54f7b6f11f59a5db5e398d1de9f7c9730519bd974d9459a62eeb0995391cdfd3773ce320beb7094a8f38ed46b2b9d1f9f38f4db7203dd4642856d7130cf85d95d77661097c29eacce4db982857040bb8272e7911c16d7f0a5c196511b12a9e5245dcbb1b48ade6e277ed2471caabf2477cb39a6d5792384669697c1131d9a369e48867dac253c70e6d250d9f78ec2535c7761975e0ac218580c9693b766b8aec3dd6817c746ce330b2b9e7c482e77033a64594decd4fa5c3)
(br 186
(pk 9 28 0x72991cd230c867294eb4f31434c33f8b9f2738f95408720295668695a98be737c898e9132791fba0273079608cece40ce6e91ce3e7f2f5f394a6965d4a554f7591d0c2e7f03074cbb9764a841df0a338342a0f522c759c374346a68d3d5d639f49083795e68022695aeceb179f14e171db1437014f9828dd2a64f3d5759485764a7fe263eb895a3ff645547f95e0772c505d3cfecb7c81e981c9e3613ea9fd47bbc3fdee3bf5dce35a15a55566a57a65c5f31f020a512fbc8e5296e223b29ad65745d4dcf2265aacd3bddc0e8fb99661ed09771a2349797d3e7c111cc4ad2df70f0ab5e7cf15519a9d8ba9975be3b550efdeee668691f7dcd6b306b36774a1d882471a5558acd532526b1a7dcbae6441bf3a9c4f55e51914bc79a5cff2791f4a798aa986e34dbbfe43b0f944a9ea1462bd221bc31741defd1e82b5af51fed76695bd55392be28f8df8fa440d2cdd394735ea855282e6d29196a766c69748f4c9e9cb984da31de171c87f9234eaaa34f3e389)
(pk 8 23 0x1323b89210dc4657a9b847bd234d95690d8354795eee7f217581d7cc26507a673d710a57f0efed8254ddb8e6d7867ca644c3628d66255f01c4b0aca93f9876dc4c2c6090ff2d4c8e57e19f30bd4522d4225bfaeb8f5974e67abac85c5b7220929d729c24fee913c3c337c9f63076ba9acc8e9139831222728a6ed9c2d4d662f818b5ad011395829120eaaa709f6bd192dce56e2637588e18eb975f3ad1cef69b46e38c730883beb20a868e72230efa9f6c17bd5d65f8ebc7872b0839452eb434210e1d7469de43134a03efb1d66dfea3d0a73489de13b5)))))
(br 173
(pk 0 0 0x0)
(br 164
(br 171
(br 151
(pk 8 28 0x171dd20b2eb414b6ff2c4114ca7ad4fd6d7d88288b366f57ce62512774f95efef936c9e0ade612733ba56ff13c776aa8dbf772f9ca37e1d5b550bc2a95975136a8dc6d689ede1d51cd95d6af9230f83fa452be5f74f106c8fe9d556b52257abe73385905ad5f246045b6d3bbe5f6572ed548a222bfdcfbb9822250ebfb7d9839bb4a84b225baf98d195d4b74e48a3446e6ca0c4c841755dbec8de775f25d9f0c43e3f8757f1d56cee734af939ca8d031716c33a46ec3bb5456a2d8304b995d1af953abf19)
(pk 9 26 0x9f27b3ed6feee312db5f86b9d99df1d72e73850f35ffdd184624fbbdd9382e4fd369423fbbf403e64b493d941d291810c5be91782eb6526ae4b273e26f83eb25b16f89cc9f960f468e61c3107815703538deaa488ca26ab6c56b7b2e29731d69e7b03aeadbb88539314348817df3a0ba791a0dad5c696ca0ee2a739dd85ed1b3e7ba88bacd4eca0e5bb513f76ca0ee0f9f8507c052ad48d1753a1cdca727b6f8820e9ba9d6b46be2335c8c624cf9a527b7737b7d3701fd88d2d9bd7183c04bf477613dbba36bad23baea6efebe40d65f7c44a02067ba1a6eaf8b91b6a9111b9e3896ea9f07c36489d390708f6bbec3b3ffd00cc3255db3fa8c5dab9aa512825cbac85c52f3627b0991caa72a860b91ee252a9c722a8cad4394aa76dc75fbe389f3af7f7bb36b20e96b559c2aa76d9676da65ca45cc4fb98331d954ed68e1694e6991ced884e8ebceb50227a9e025b6f165f696c52137bcd285df2e78d3880c8dee2779f432add9b46b9cf55a8ecdc0ae44e65f9fdf3078e93eec2cd6c5b82a55aa881f7ab6d3ecdaeca51afb7cac93ef329758b84aff4e062548b94df7ca2aadfafed))
(br 174
(pk 3 3 0x37d3db6a3)
(br 195
(pk 6 27 0x962e9e02ebd3202b2e3eb9d19098fbb6394a9c91ca39b536e7f2fc623ad771070fb9dda52b54f86e729153b2aedc41d758ee68625899ee27)
(br 186
(pk 9 28 0x1e6119ea994a3292d2837bb46e477a23a550f25e3c96fbf912a89cd932839d43d1114bab3e6511ad87c469fdf126f12ae8be568479f25b6585653951e4b8d975dc57847bf9f36665523996651b88de0e3d6407fdce57674ca9611edf1d02255d9eee73fe389147fdc59e3b2b95ec7364704e81e811fe1dcc1c9eece6c78e9d883d3d2bb9df2df131aeb03edfcb15ee473e63103796ad3883ec908e7ce63fd81e38d0ad4a4fa22fde70c8e7321c9cb776f51cfc8f5278566d2bf1883d553e07e7232ebb163b2bb8851d6e90b296dca34bf07bbe9de99399ff3512b29ea730f8bb5bdf127bc88bbf718f590ea94b06a44af15e5c722df0e945175cd47be395c75fb3ec5f7996c418d12a315fe4b3c44fa793e2502fb4b0f23bb2f691ca3d4734a152dbb8912f58b8721726658937b1c13675f0ad3d4955fc73b8ebad3f4e75b8a9c193282b9d9aabfae09195ddc81a9caa97763aefa991ac7522995981b99092e34049691b246ab9661dcdbeeba73212ad12d99b8d15e399d7f1fc26ec3a57b78771e66c7243f73fc89321272047f79a45f70eb9b218d1d3a513)
(pk 6 12 0x2644c44ce77659dd64f13a9cb3a32ed49ad09489cc37719f32efd0e93ed418830de18f5c7)))))
(pk 7 22 0x6f02054e754cd63b3bc36e9ce9ee265de77940ccb2ce9879a66e7ace679673afd15d675391a5c68c7ed8c2c5af3a728b51b1ea7035a84b4e779ee13acccb2b37e054d4d3f56a743b672f47eb821228d5eba023bb40bd1a02d7cd1d1951ed3f448756be323ce568d2317))))))
(br 171
(br 161
(br 120
(pk 9 27 0xdf263e479f0b9b74e0615035fc4a6ad5d498a48bba9d0a2d19d559b4c16b2fb6fba687791028cd3a86923545a8503449894ff2ca14feea7245fd9b3e428abed940eec5dd51efabf61ed4caa1b3df7688b15f73fb8f4f7a6a3bd3be5950e7cec92862d2bd22c57ca118e1e98e5f4f5227bc1a28eee0b044050c5fc08a7894be1527d8e2fb04a595f242c7e1129773ea731f0c643b11d4e956c1b5d8a4bb15aa42272458e068f8080a6f3b722a8b2e1395e5b5542b29f88ca10e0fc8605a666a91050a031237e7c6de87efaa0127818be5a55ca2d8270156a2d7beb71053e63e132b7f54208c7369c066f3f9569c04b60155e3feac4bcc644e80d7de7c9ec24d59b464b616a90e1785f77790dd506c1b4f44aa53ed7dd948c97d050e303590d96ca52894b25a0899b4e5b0fc4ec2c7a12c9546f51f7808ad88be7eeca06421e561d8127d969887b0da0a53ed8fcb676e4722b2e4a0354b7)
(br 105
(br 139
(pk 7 21 0x9651ca1b56efbb2cb0edecfbd1230dad5ef9a6afe4e4356a14965a511765c0fdeefe0cef74f36c8918ca0f43657b6d777b59853eeb25ade1d4b65d5ba22bb530bb4f1bd4748ea66f5efdefe3f0bbef8e09c5bb362fce8f7db13eeccbc16762151fbe41ea4447f7aa18e9e439a7bceb2e2dc5b24bb48810862e85382bb4d4b3e6836847522d5a4c69550d8e5782fd59e3a7)
(pk 9 36 0x97ef32e13b1ebb51e86b6471d3de8594538631216daec74860516e643fca0168f21bb12189c868e4b76f2b16cb73b85c21cae892bfd40c3602421c1789e1d28138b4c35b0f81f09d76a6fb1f839af2c1e8955fa70c4f7cd2bc67432d6b1ea3d3ce09fad5a9a460f576db5aace02cac7b8fc5aa7cac95fdc321a562a0553c1b0ebe44b29180b2b4b7c6db89e395e6c8f93c1d2b0148c95cf184a5ac9b71f8541ef058240d50c1bb65f090c367765c2e96020f81b364b044364adb2bc8e9c24fe5a1559b2cad4321e5afac8e94e859b51e65dddf64ca5890a8b705f95af70befd5986313b9d88c8f42b5a2a96ace02acdd81b0824866dd332c0d8736564ac5c5595acb34412165d2a5cb212e077f678d3c049e3fbb3754fede10d7ccbeb9eaf92a9d2ec4e7719c5b854940c1e484f4bc7e4707ebe49025dbef543fcdac89aa10a899fba50b7692c38ef84920e447b838fc2e92a625e6fd855b6b392b53abf0de6138363a7f4a8f863972f65b066f32e04cbe13e303d3166b0b2eaa13a5f778e1ef9a3aadcde65e3e0f876ec0fb6aef08fc9716e428a8d))
(br 100
(pk 9 28 0x4b3fa9c63ad8ee7eb2c492e984775ed58fff7923942f7ea1c31db958f7b3860b6dc883f5f492bfae4f8cb3e02c701f94edf73bac9628cb6a7b69b67aafa32912bc2f7ea0b8143b2f80876d8aa1dc1958ca269d24e93e3ec9767afb5691305a4acb1c8e0f83e6808551447d82cca3a852b42a7273f467530125e152b40657b4e0a51695f1d659c153a5e8c92e5ca71b627c8d7d65670a8c17aa7e58b35f0e6d5347d289fcd1b6cd5bda4ee6dab466f5fb6570c3dd15b78415259889c3ab6c888a62a756e6f7dd545ed233e1792bab941d3119cfa5ed6ccb9b4917e1c613393d4eadd0cbf4948b365bda4311381d5e0b48acada51f65c05bdac88b4df18e92c5c1d9b32c336c8a4d7c25e62935f0f73153cfe680f94fe97a7d4e8ca98aa850d967dc5d2433c8b34ec3ac26f0718e3dd90c8ab8d24b2a796aa338fa66cf87d6f2db560943554fc89273600b220486270abe41f3f1dc1ca7f925491fa3)
(pk 9 29 0x21b63d3de12869182882ea9d923ad21b780b0824ef9b2ca6569f8975ff8c2fe5c43536adbd0bcfd66cbf30775f7dd97610691d645cb3eb8ea840fea8490d7ff5105c688648cd489fad5614690a5922062d925ec8208f22f347f6a347d25cca0bbb10a5a17e32ef2e7eada584af5946b2e7e8b87eca8537aab08edab4687f7ab56b26f5501617c72e0a7bd5b3e7ea46aacf89df26697b19b2c5880b848e3dcfe98fa8d2ca110c9bb36813b87fc89fa8a2a9b4fc3b266350a79e680591559f0ed0dd9dce99a423fe53295eb5298ed66580c85ecb8352132a3be43b591775e13cf8753b0b85eee5b9763385e3137b565d9d7ea127eb2ef96b84e8d5549669df1c3696695a33bf5da4cc141aad456c69d7b82175c66da6033e773f49f124602b5a4fc7d2817df1819bca72e19f886763bb58e4f9892c4b090c961509cde7f5406538764967c67e3a843f53f900cbb8de95f0c6f31611713d86432bddb9dc2e3a02c3b72b))))
(br 133
(pk 7 26 0xa50c1a7bfbce404af1048eadcea12732c486de4377551d13e75849f6f27f343390eaa5a6f2dfe09d6e9b909b785ae9e022a9d4530c4fdb65e7c1a4bb5cfeaf09356e77339cea3626fcfadca538d0ec95396c1dc4b7)
(br 163
(br 145
(pk 9 30 0x35fd8fb5c054bd5f1f42f3b982d9b3275ad4640ebfa1806fe918f8680acdedc07ae6ddbfdad4a5b6da6e3ae9b9c0c97053766916f0142f5d9057f07df215db5fc5d5f1285edfa44feaf85ddc26e326ad6f0987f502f4b1a29cdc037f7b707adb2385ed7629dcb695faa35c477b357e9c341555edc7084a18eb1e73013adbcb6fd437646dcdefd43c8408be566a42cfefbb4dc856d0966bdd0a73061eb53f519669d4dcb3c7a1bfbe5cedb0c495b709b5863408fea59f1211bea9b408ff4e3fcbce2a7772d7ac8490b9cbe533e63cab86485acdf88bdbfb5cedd6a8d7ebf60b85f2db8b0d30beb50bc758a1b7ea03f617ea9bd294cf7c7ceee2ea7dd7cb324b55705dc5ce3ad7553f44b4c2f21c6a4accbc3a528d6b404b3a67adcf7648937b53ddf6fd5ae3a4baaaecfe1b59a34025a8e4e6220a3e3f8317da081b1927a31eb16ea8317f4b81e35acdcc3ae941b5380aec718b34a7f01556f2aa9c929ebe1c9f0877310ff3e25ee038de5c5b62be4afe9102f917da66a3e7f3bb9e38238bbdd1f213f)
(br 140
(pk 9 24 0xb676f760fcb3ef2e13926a8652b2f9598c3772cdf544fe1061f53ea2d5b8e383c152350ac0cfe7bb7ecd0e075d9d33584052c011577730f36da459a0f0142a1c5a2f8227f4b65bb1cc0a6e7e38f85cbc72315a819693ec0b0baf3b732bba6e52e2965b82f96ccd0780bb742857771a0c7ec1c49c461308e7fa1eccedc1e0639617f58f7822d66ad2d6b296efb0142b11f396ac69032c615f6245ce559771b6ee2d048363c1e02432b17d8a86211e73036b519290156a15855641ab33bcf807bfd05168b331c2d6aca32fd4ff761ab773f4ff95ae39851c9a5f208fb330f58ee251f5932830797cfbc736cef25bad50a9117fa3e159c9bcc2029cdd85b870f3c2ca627ebac04df5ee0f30e3a196d5b9b4b9cb1ee75ffd66848ea59db854b4856c79785bc6d3)
(br 139
(pk 8 22 0x65398f3730070aaa62728cb6c1e0ce692cd0adb653b6ec2ba97e8a5471cbba71c16c7aaca60b66a1567c48d979d15ae28519d666d3a04873701e0fa659ae663d50125ddc0eed4a978116392ecdb78a34b7fb35254e6d429d7f335b7db98ec11effa8c9c11ca6d423fc66ecdae66d3fb67c4e2c777c20771ffad68ce7f0366a6e2431ea4e9b5cc5acd4b0155090450a0f53b096e5d9cc1e5f)
(pk 9 31 0x308eed1fd8e3fa523a3526985c7e6139334ea49fa9b9cc3aee36b6d76c74899b6602be7084cb1fcb33a4b121f2be7e1bf0b1cee0f8bd1144fe743c257f5704cdb5f14cb6c2629b85ffb5f217727e83b5fcd3f53f04c29b70e59f2bac58b2e1af91c1c7e1749251efc29a8bcaf6427d9d468b719ce67707cfd59810aa99314f67e929cd6a579cda257cb83175eb5169696d1365535b2e6eb20eda475221dbb16e8d2101709872e0eb6e04c7121d3f36b95216cc41d61c71fe574a420f651fae66397c243acb81428fc5b8e66e7d0b7843a029bb064ae2fbe4360d2c46756e30ddcb65c4b54ea4baf875cce497c746b28fe9c4891fd7f9b74e319dcac95c5f045f1b6d9aebc2bab41f085f521725e6dd76608d91cc337538a4eff3c437f8e7dd7d2ca65b9f31ae41e0bb2716d543954be36fc4c729a736bf9b5cd9b0c56a6e7f66b5ce2259757c7e5dadb3675432ee3404cd613aa7598b73983))))
(br 120
(pk 8 33 0x11d50f7fe85538df195e9ecae0defb569cfbe9982539dc0d37eb12dd5a872ad7cbe317dd7b62db6acab74dc7e155a9bdfcdfcbe394ecc7ba780a2d30c23aae636d349217c9fd0c0c2e2fac9d01baa72e60da9bbf389700bec0caf1fa9a0ffea65f18becba19feec5ded4ddcb7df26d7700bfb2e86579768e393c2a0d2ecfc1e6d123b8093c7fce1721651d39a16441fde0d1f741ee478ffbe8608bec7f6f44423c3b8f3697c6b25236e5f27e389bd31ca641ecbdd9f8e68c52af1c839ba6f73d34f0fc3c110d94d194d5eb31d6c97684c7df65c6f14dd4bf7125fce7361fc5f29be13674e69ca6df14947b7aecc7abfc2a571a08d822df7db91a0d937e7eb366d8aa765ab3e2de3e33b35852b)
(br 204
(br 146
(pk 5 15 0x39c48199a7ecd80bee7f4cacc2ec2db5384c27)
(br 180
(pk 7 25 0x16779acb54da227620d4f7083949e9686fb4fe4a6ee14d392038d9f2d8ec52f692c5a946d9febcfe8e34f0952c267501c39f4902d46a0ab3b6d3759d327c9ecfe596db4fb1ebd3ee83fc673b6bafc28521daa9d97)
(br 190
(pk 7 27 0x16a0b9be9f46174b3af983b29e6853a79d7c3978206eb63a9fcc4c2b785dd9dc15810f77765071f89f3a276a3909b1d5f99141f937d449525a6d6c99911d7cf8fa170f8f3c7e72d4b78fa342761)
(br 178
(pk 1 0 0x9f)
(br 173
(pk 5 18 0x2d07fcc7fbe4e169bad2185baf3b1214452f6d9d48e3ab5)
(br 124
(pk 6 19 0x53ebca65a0d4441e33bee1858b34d550afbace5780ad21b29a39f02e9aa55ab5637b9dd52532a7)
(br 96
(pk 7 23 0x2ec0ee9ee7aacdb53202569453d22f9c707c2484af9d1fc97146aa53a87fb50ab2428d95c7b8b8738f256a236f2ed6a1b0663d7c877cafe50e71c0fd7e58263a4a0f770bedf01278eb6c36b562a8f4883e42efa75430fb370965e716f1f)
(br 68
(pk 8 30 0x86e79f21b9d0a460e074d2f21f5eb5538caaa1b117d0a73be13515c7763a773ccb748abe6ff3be5df446851f83a4a5b9c2f9547ee594ca8df1834ffe6f7514b73a143f4fbb27ddc7bf5e73abc9bb7e44c7a757c7df7e190cb70ce5daac748a9c4e98b483b544c5bda9fd4937dc9fc0d2242a75aabe553f3b83b9d94efb2c3ae763abe6b794f37f4d83c5bed8f8a5ce8e0f70346af95ab542ef93ca684ce4e80a2d36f345f2a74b6504db792799c1c282f77da88ce137c93f1c6ddf09c89dc2f3239e3e136f813691bee02855393c849765074b1fb3516e3bf3a6e978ca91511fcfb3525d374bdcea749070ac2ec73a13121d7dd4e1be33ddb9489dcdf86f929fcc09a5fd9dc1f5f0967c8d191219cb78fb9c173f218775)
(br 61
(pk 6 19 0x4317c8ca722df5d8958f0441eb560d673eb24f9f8e5dc1324dfa72ee5abe6d59be522122603e4626e7a2390e0981)
(pk 9 27 0x97cf3e04cf96979835432cd4a5674de9baf5ab6d2f0cafe8fd5423ccf3eebd0a73897dce8275a07f0c1fb9df2df943646020619d5f3e9b8616da79b6871a48084ce9e7ad4bdd782be7e1a5ecd474f74dca4134a92d6b6dab6d3cf0b995382781319d3eacf95e93767757d458ea7155dcfe84c7e0e57599d57c130bbe6990a99dcf541c0d663eeae3abe2be263f1d65538185d5f76e4fb73c89763ee4bf73e0e7dd512d103e38bb6f3f3cf9cae2fa9e187255bb48b6bee74435dcf8ce9ea3cbb3b832a8ed7c9f9257e9c4abb1cd7e59fa8721f9b9dd41d5d83e950ad5a5be307b55661d2ecfc5f99d3c960cfe53259112abd4ec79f27c954e0f8bf0d5f522ee7d22c7d6976042823ab2175af9e9c8bee7758341e9fd0d2217cbae5cef8f1c92f8cad3d48474f333b5a86512fcdca61d7252323c8dad3f0fce7ab0a488131c8c869c7291afef87f727019d5ddf11d54aa72987d95241c7e75abd1966a424ba5854514b0cda26d6b9c483d46fdbd269a64ce12a7bfa0d096d494b5d51eaaea1d7f9f6b54e025bc7c0dcf8b41e467f0303f9f2be1b794f9d320292a707c19))))))))))
(br 158
(pk 9 34 0xf3feb7ada56a5f9fb5a23a51055b971e51d21da9584aa9cbfa88954e61f2a81e6c068c1bf93cc5372c7e89f9ad5d95983b370ee523a5f4cbacd53472deeefb8779a646f059735bf44566cd8488ea9fa90f7cd4c9fd73b625037504813f54bc2530de74250ce6f3fba77975614f2bf341ab54cb571a2fe32395eff52aeace794976717f9a37bb86c1e1be5bf8e577de65cd8fb47fb97634469a89ff18184f72339fa70571bcc5afb1f4db4dad239bfd0e132a35371f48e95a9812cd1a0f8bcae32bcdf47d5523a567e07d4ce8bf5347c85ab299cd376ac3eb326a7746bdc6af289e8fb415d752a89e713c46d36d445641e6f13dd482dbfdfae695e37a34c84809cb0c91b5bd6aadc053726ef38d179f09c47d9ae709e7c2ed707d194ce5c13d396c737d8656adcd372fc6f57a597734fbc6a90187975117de32465d4cbce138535288b781b56b2b33a83c2e57861613f61957e9e9795af37c665c3c276d46bc1db9f32ad8179f4694d2b17e2e2ed38d17e1eb8dae5889775fc4737efc95abd1f2344975ccb69e1382fb46f0f80f9dd611d7e2d47ce5376696f29f9b4db0fd553c307)
(br 173
(pk 0 0 0x0)
(br 189
(pk 7 35 0x28246eb53d983d531f5f6913f8345bcbe537078d1ab2b521123373f0ed39b45c550f47be63bf4723f0f9243f17092aa53fa4688bae659220cdfcbb2839dcda3f1d033f48594fe129bacf9c129e138fa5e9f)
(br 101
(pk 8 29 0x852cfa483b2a149be3dd9083c2ecd42462acf8e6f0a83df1ed428269c07a676a9dbd5342f1f4af0fd6befafdee5dda82b52ef83c242fda912bc2a171fe3b98df4a3f4909fb1ce1a593c3fe7653b9ce12921c52dfcb8e9e62666e6f4f6e42a7983d32a685e734f03dd46d2da74b27e02afcdfb691b377e937255794d07bb8cbb4cac163e95e75464f51f9c11227eb45297cea71dcbbfbcb9b44147be3bf8bea65f95e466dd0cd695cfa95bd1fecb566d8d31e4897ee179097b23521da7df9f249c93c24750d191fa5d7c4891abe7327d3eec25973f58e271f0df17c2f8eb336d3b568d2784e3e5df3b2a594f0c7e48d7d971d3b91f1cf7d2d5f494dc4b348e13ad99b2b)
(br 164
(br 145
(pk 8 24 0x1fc1d7f3ef576bac8c1d0f9fdd69721644fbd9857aa0fed8975b431541f9f464b608acdb611eeb2f95435293d4fa884b56b5e5fa15c16b373be549f78d593ee84782ff6c42b7cbc2d6522f3da52db6b45f6d29c611e8897e462e07698bee484af1f1d9c250d66b2aa461eeb0d9762e7e1bf3a7eab4e0dbdd16d5a5fb5d28fc5156b695ef907b6dd65fac8954ed05aee7a625525d39fb857a51fbf9e65b0e3534672b5ced73f538d45f22fa35ee099cd76ab47e66aa083caf1f5975173b993715ee76a17dd6fb590d9625736eb5ef96bad4e45f1ca66d6be3a9c375f)
(br 105
(pk 8 24 0x6ce97ea6b684b36b52336f2ee3f654b07c1c0be9ecba44a3def4dce0b5a7eb959d8e46947f54b61c2c3a30b06a79d9dad36ed2b8c3bb6c71fcf8541d3246e64963fdc639bc5c7e2551399ba58383eab0c1eea6c79f0acbf75bcdae7eed31ddf9c9e2b17c2f63c729e8bfb4909fce617ce89f672af3bac7276d7bb2e17cce278fbad08d3ac79f3980af785f6a2d89da689ebf2d95f7663d394e135f)
(pk 9 36 0x4f2cd747f7b83484bb2cde27e57dc5b0f898fd3773a648db59b5d9763f5ed56e8cefba495e17e893d0d49b873991bb7936da89bf994d95a53a3ca35f2ab694ddb79772b9b4a6ff215b372ef6fd9770c5a477e77e8ebad35b970be390b283ee4a275492be2eca9115f769919d1a735990929d1f677afc290db4769c9b9b4e636cf6e4dbe163edd8f77e8fd33a35bd00666e1fa785e573aa323383c0539ed26d06a24a359c8506a9ec772657b90b8236d8ea3d6719699f8ff3ddc95a3391be4057983cde933b485e5de6a0f535e642f94f3f7ec4a4dd3c856717d94744f918639cd97665dadea32b519c59bb6fd24fd548472fdfb9b5956719c7d36a7eb40edda14fdb55455914e3214742f63fc6b3bcc05db6b57e5121b69a6735785725879736a1bb90ca29ecd95e8d7dc4ae08909e0f9764fca50424ad07a34eef3dade87d5f8defd07d9737e732aed37a79f)))
(pk 7 18 0x5b1de88769a3fc7ed690a15945a469f4f432fea9d4c31f750ca7daf0742b2ad9fdf2bab51f5bf48a64fd958b67ea354d954e9f3a2dc32bc7f9a2ea7ed9772e27d3d4d0cbb67d2b42ddbb)))))))))))
(br 178
(pk 0 0 0x0)
(br 180
(br 163
(br 145
(br 119
(pk 9 25 0x31891c75363cb34bb9c9baccb706366ebc2f16b568b5316ec66bbaebe37213f86d1bd3bb5551432db35cee0b4629411e5bed35d16a66f519903c6c85371dc0d8eae432432de8cda4decd1603ebaf94eec4e303a6da1b1363f2125738b74f4ea4657857bd363d8e12461791d5f1f96d76da2be0d8e4716f8d54d043642865b6a36418c3c6eeb234283448b1e460d6248d9db49a8fea50ca8b6e487bc6e86eb59bdb9fdb695f2b29b8db1298ed56e2d23a4a6e8ba66f2335d6692460d0f6d5aa856865d6f95957369e09b76e1485f8c15848f5763abf32327123bfa48b2d0ff4caed75ab9cfd9b90a8c4a45ba91a5ddc4684691e944b24ee8535c6fb660adaf370336e2cdb68243bfc16bb9361691b6e71ac8a716b323af83a2d3f5b646ee9344633bdb52e5366d2dcdb778463c3f6cdde3bf6c9eace94b0b1b1b76764e0f5eee63aad44ae6b382b12b9cc9b6be1dafa7b6af691cc6b383cb112a37173be44a5b8b45a5ccafd6f4cb3422107dd82515d39b8a3d6ac6e25275fb62c42afbacb3c2ae2922c9eeedfd5f4dd84338781e5b94dfad59ce481)
(pk 9 31 0xef05647b566852c537552167b2db5e9d456afb378312dd6aa25b63c75aeda860facc8e37d4f89f7f4cb6d169ba145668231d15ed55dc773f98c69517cd9a6009fc372d83ed76f29c1879b623039f29e4856e624d56ba9cfe73526ace69c62d553792ebd91c1a8b599d5c71c5563becfeee7eb24deae0a72422bda1e11d035bc1ec7af8c6dab391a1917d8f36bd41e6f39a15227d86aadd924bb9f07cb686d72ba101a5b8058f079fc5b82b3a01c74dc7bed95ddc9f178775d5f5d83e423613f762ddb653250a572dacd7b0d94e1ad78d07f5701dd9ac2f230d1196e3b85eab8a421b3087ce655212bc90bffa86d9686bf53a6de3c02c27f0bfceb1ea6860d823aef6e030d9fc74b72107c1eb18c61e3de7d16e06b9a44c29107bf59206b58d60c6b427f6f011c2a46d8c67f08e10ed50bff1e5db6c3c921e82b02525d8d918e6465f9f06cae0f5b1c8feb2b891eb346baf18ad781e4d831b9aeb159c8cd04db9fc25f18997b8c56723c23bd672ba5e0f16a476c63a71bd22b3069d133ae756d5af019bfac8d6c1b98c2584f70797c45c94883d4e043f70808567b83e89aee78e94927f3f))
(br 140
(br 176
(pk 2 1 0x53c6d3)
(pk 9 30 0x188e68e5387ab727c5e9790a344394f04caef3f2cdfd2dc39acaee9f6c73c729c030e1b83cd6f329713db9f87e8ecca75b8a61ea3e7d1a46aecd362f0dfbbeed1a1ea3cef2c25e592cfc461d082f0843d9b1c5a7aa7c73853b8cf324fa9dc623699dcb7e92ec1e3a63bbb8fd90c5ddc74e8d51e0ee3370fc74ee961f315c4785a4699dba148e42a7189d72be44b2d385be5c5954ca522eb061d4fc1107919de9a9677659b1a5ee62d4b2c473b56ac3b54a43807b9ba67ee31be8ea47a696adc77e50bddc75e91236fca5952dcc1a85ea13bd4c63324f6074ba65b8785b992c1e6b414475bf6f767529c1ad4ee2cc3cc4bb528d2674d80fa79f16e361668ef0b16a5d346a65d78c415b52192de8f14d33943e01f4f718b707d5ba347eaa0e6f7151f371de7707c7194b481e0c75dca58e9929dd8fd1a6ffb02132a73f50d1a2efed6775ea0b5a9783f2c5a5de472131e7c3dc6e64efe8e9491d641f9b560d7c8383d5b4bc107dad5a4edcb6ca9975e77f99beab723d351e153ab8ad49676e53466d8a847e7323a8bc6dd1ffd1abfbc70ce57976e5b3ab5a7da3b8932ef63ad2171e6e5aa9d48eb21f77c24f60f82f997dbf56386d3e428d1f89))
(br 139
(br 170
(pk 8 26 0x3653dd24066701937a7bb4246d7bf986fd6294d58f3cf6cca1bbb724d9c52e94636830c7255b8fc8eb363aa9bd4d49d07648c7b60260b2e10ed3818e10955eb7f4e163a37e386e898e1b725c8d37cd84b1ec50679d3925db91c7e03ca1b31eded66d6559496d8fd6bd2f17d8f46ace9646e627b95e6fead78ea347e4a923e8374b7a83fa63bd285fca327968d06ffd6ded0f03ade4db1c1159e26d38c91facc6d923f0ac0a347d294b1f611ca14f828c0396249663c28429f6d1a0f5f62febbc0c1b97c2a521d1fef77c6b3848758e2f813ccce3ecea29b3f5964a35d3bcdfd3d1790fe48ef3e92e35670f1ee0277ab753e236bfe10bf2f0c63dc3d1b9b7992ec296123e8754a193)
(pk 9 26 0xf3617b80bc15394b08be5c60c112331e3ec928a4c8e9a349253eb7bd8f17c693f8191f982dda84933b7750fe0d4cf70acc3d70c5ed49b69837294ca2e3261e37927090c1e463fc054e635c620acf266dc79694da25a63f1d3a87c93f2248a402748e5c65296857b25d1da8d074c63ea4834d60881b7eef7123d393108e9ad2d66063e9fd4c2f75008585a9932fbfa0f1d3a8b567ca1d6dc7730dbc3e7166d8fe75f97102b08b6fac0f5aca58f0117ba252747a97ca61e0764d8d3d59ad7bec5f43552563c1eeb6088e691276bd196bc746c6d2392eb20d3b77f614f66b59ad497555b88eeb8e434b230c64b1e0f498a4094e75f91d398377369fd733ec6d9fe3a3123aa928a40ed05eee653f25c691608c914a59d4476f59c0447734911e2e98d675a7931b7efa4dafebcdb69b8b40709b68f18768718e82f0bf95254e43972653771285eedcfbadc1aa8f0edf0cdcda49834724c0b2e7b732fdda86296ea105cf7e11be69bd375e2d011d11b9b0a8f5a9f4188dc3cb7))
(br 158
(pk 0 0 0x0)
(br 143
(br 86
(pk 6 28 0x1fecf0bf535bc11b106aa77bd6571a64dbd7cb0103057c29109538180bded777ac8ec9188ae9ee6e6f5152078609fdb8a2cea8d)
(pk 9 31 0x1d406e318af785fec9fcd4459c9379ee0f5a928ac921d1a473cf8dd8b3c974ab8a452af47815da807372b96d673ddb7951f32ee8b28f17cdbe9fb2f6e91796ac536659bb9ef6adc567f62c6a92e34778dd0c06f323558b14925fd551afd5bc928b60ed3cc965b6f2d591c1cd67546b156544eefe6082f3b929c2d0cbac1aa3648068e0d5dbbe31fe124ef852f037f552592ad547de3bb05deb38477f3ad2be33b72ba2d0d4ee2b3d1e3bcdc431ba6ef307710f7a845bddf1a1959acaabfa311fc483b6f25b7992dacefd6260c56aa522752efcd0d16a28d93398c51d42555864a9c5af83269538c5a25731d7c41a971287246ce06d9804bb714aa3cb5774bceb44208772085676e0d593a9cc77c54a3decc9339982c1a9ee02dbc9dbb8dd96e64bb1312769ee106e38b469d06b96123a77eb0729d2d47a5efba2c29345d7c510e14bbc1a818be5b1fe1791cedcf7fda51ea66b320f0be5a9bda8529449b6b71dee68d28d7c3aafa6e125b2b81a496aa5ac256db54dd5f25e9c097da76eef06a9ba575ef8c7fa9ca526990935ab7078bd7))
(br 120
(pk 0 0 0x0)
(br 161
(pk 8 35 0x124b8e2df6862649777955b92e935567127ef5c5b06a10b6fb9764ca8e016d6bfdf19ee3621596d0d954e7e0e57259ef3df0c694898c85cd9676f097ea8b7f1fce83c1c850ec5810fc19ae3aee18cead7b0b0ecf6462f2dec9034d74e2aa1bcc8e6f7bcfe138b5d90d6bd163fd226d024646a0f960e2f2dee51fd6e983f5f0f7cb3584e19191e7bb091bf55906bed55fd850792f6c783f68b2d856cd9d54d4e3fca1fb7897ef1adb6febfc93de02fea191c2f3ab0652f5db2870a0fbcd26da5becb6da1afef28d83f5f32a48fc1dab3af93d68a347d293e34a7ea422a2973)
(br 185
(pk 7 28 0x2eda6cea6f07d718d20682962fbaf8af9f87f258f5670e07db0756fafd6e45e524e12381dde99f6a754074e36d25174cb33fdedcb131ae362bcc0d761cb8e9d947f23837ec770f07ebe07abbf3ed76847d4695c3673252ca9)
(br 166
(pk 2 2 0x11fa9)
(br 100
(pk 8 34 0x19b3b8707ebe537da8fca3589a481dbca576230eb5fca26afd41a97a49b76b87e903efeb5c3693507c5f5f7b949dd24486dc38dc652c43bb68136b786d9717d8f75af6323cd6133dc1f853ef5c035e4a6c6fe83270163e143a4bedfa9ac1bff55e448f7875f0794bf863474e1d7b50c2a9b8ea1abdb5cb37b886db0f65558a0fd7d946969b5c6fb5d962a7290d75b31b7ef757936e36f6a9cc70aa0aaab7136531598d4eb863fcbca61f3ad7c0efb2be2f1f7287b96c4b8bcc6df85626ceb5f4375ac48d8a921d5af0c824ebef3361f2be2ab8c8d0cef7732a666e7bc3dca63d96db62dbaf8f5241fafbfb2854ea4946b8e8f3f477d590a691ead70bd4cb03d6fc2f925)
(pk 8 28 0x1fd0f84de829d5650cf709c589a8c686777ba8f0f7bcdee0d5577e6fe0a138b59e5849853bc25d282ac9d4266f8b6083cd6182c3d086c2662d6796530e49bb36e6096d1899fb215ab7fbf5090d96db41fae1d5dd54d74e0deda4c2d8a4d497b396430e53b046b424b5b06073f909f94cd6c2dfe63378bc91b7afd69906658560f03538fe2612458129872edfd0320c9183c2f09856126f3f29ad83f9461caf37fa626c53cbbf1dc08d25b0bd24de13030d95cc364db42471ae9c7e01238707d635f251af8405e5f0a947adbf9bc057ae782ae5b23c29a9ac7f024dc9774849ac23546045badc2f1bf5f2cb0d8941be56419d19fad485493726f955e56a9206b25a436427d)))))))))))
(br 161
(br 139
(br 170
(pk 8 19 0x2623a9c36c71cd32db4a3129c4df67436c6e77cc251fe76443fa34c1539bce9f9c43617c08977e348fea9324f17d4e1bcb244da74de1ddb52016da44d68d493889b013bcd653b8a4768c43cfb5389924fa9924548483bda08b6cdfe1a6f18226066300b6e4f4faa71fcb42ef3dde63392e3106a76e1b873092f205e9e974897c2f8339ffb41e2617fb44b22a68c41aed9e174e6d069cc3a2617c7fad275f233d05f320936c894d3f56b7300d38fd446b247edbf71475375022079f62697b4a508060f0bd91da7dfea17e5e3f3ec4cdb4ff27ca7de1)
(br 166
(pk 9 26 0x2f6125ee9ab5414472f7d788f71ed36899558ca6d394d773e4fc5ef2a9dde1fc915b8fea3b72ac9c2c84eecb92875d88b5e86ce7eb8e6d6ae9c18f6ce8491c936a5a5e4f3f5b6762b225f306a43a765cb709415339dba5fb41aa9bdf4b8e4548cb45327d1f28696ef11f2b5682a7a3eac88ffabc2ca0a9a4a7516edfbbcd33692c693d6d96854d798866554ec4156db6949013b1a716e29041dbedf2843257b359be905bf555655342f338c6521a9f28f1bf56fd4d7529b0510a49f59719482750be89b4da268e28235eb5236a53698a48efb80a9c1a08b288f4dedd051f4fc50532ee27bb41ac6c59952f3cc2522f04e16925219f689587a8285b4886b7020c3978fd5bbaf6d29eed4f8fbc9951cdadb3a0d92bcb5442239f8c694a5ef56eec7aaa21ca318fc7187eb30cdacb3d97c42ef145f275de69f1)
(pk 9 28 0x1acce9ead216e33b6eb5a6dbcb6cf32fa8856e30c4165c841f22cb519c5f1d867960fac87fd38df442fa2ece19c7ee161b7a6d31ef3f53b6fcc4233bcd19e6474a1fb6cde155159ca5f1f18619c08c65616e1f92f6d94bf50a5bc75974d2d7a36125efe5653497a70a92c2b67356b3c4e344ef04d4ca52c33697ea2dd1a92751bd29ded6a8f0780dab2eedc16f16a75318a5e3572cebe9ca7ca0fb4da88c54e19decba37e4719585bc37707f99c1aa9cedd971d48da6947615517c9df2b50ac1f3bb8cf60263b036f11fde37bbcfb4216f1661b24ae8a9c6f3f05be5cd8a4c495a592cc5d792a8964fdd46b258d1acb287885b8c5d7b8a35f7f212fed4ef331715156e8da63a8b771778603b47c8bd1a43323a4b550678676e3a131892e1d29437bd4d2e8b8e52312d2206477dd47a18ff2bdeaaa088d2ee3fd91d43e7bdedd4d5c66d472e320945be81ad04a238c51f7ce303613de06c223bffd80f5afba982f7571118ab3694826b415fa84c8cedc1aa9af79ddf6adc97431df568b2b777b885e55b20f8aa634fe452bd84c1a08b8be49123a72425a907c94d72b3ab7f85426841b8d1f89)))
(br 143
(pk 8 23 0x4b1ff6c365d22995d8565b79a50eb98fc1c3f5d70eb996c7e3177d124ac838fd4e188d9665854738b279661b0a90ec0adbf65de08edb6ef23c884ce60e15534eaee2eca3e64ea59f63be675cda2a5728a594bb9f66224db1d094bcddf10fbb517927b3be441dbf4a35d286a45d39179771782991f9d42abb0214f2dccdb24627a933ae29fb2bb0a182f3f7146fc8f5238e8ee297f0ee94ead79b6449714644382a31e224f3db08e627f2b1ee8653b9a347f673ec48cae887efe0d6d9dd67610d916132cadf2e875f)
(br 146
(pk 9 32 0x2dc7cbef0c3a498c3b16ea30a6b28f5e0d4b605ff2a52f0316e3b966314be61812a7bca309ec2bdb56a6a7f93e43948b72577951f647be8816f16868d6796630d2886707d4fe6442dc9eb286068e517f244e83b11aa1b0a5d2263460e8419c9112998512ed6d9ee51e74fe2dc84d6a76102368768cf70e0fa9d84c60d6da19acfe43435f002fbc886edb1fe1d855b9098d4e6bca6d21fc87874026d2f0b0aa5c5ed8ce8642d6bf528ed3babe6dca5b0ce15534edcf70ac045e891304d056131b28266d122dc8c1a9dc2f295921860947fb0a6d9c8e072dd4e159fb0d228521492987c05955f098e9f83380ca64f7278ff533de362396075209b5b299644a21377d0dcbf1fe6b3a51fb25a1120fb6c1e3f310671b6ebf60f23a8989b612c7a64ff3b7250701abcc5e9ea3a7fc88edd24fcf3b3825cc04a6ec431f28d0d09fb566fa6d20a44b3d122c8d220584208921d32448cea426fa6b6149539892f1)
(pk 9 32 0x43459fe59168d65ae3a42082cbf68b2ba7b1db7e27bae8516a4f7af2d34e2c86a71d044b60394763b61bffb6533a9c76ec7542210f3f0d87d92ea6f7ad32db6b39d892e448e2192459d90c3519948d16923fcb90c37d3525707b6cea3b5daca7a1ebe1bfd1b5a9a9dae3a5b07a4505731ccfa18d16dba64753436b20fe7a33a44c4db458676b966be5cbb424cd3827bb65ff98ef912586a4899d8f27b26ed47b2e7745b5cb6a73b3ed058d3ec08768c7d22dcc96241c4c77430d691bb2795e5b17c6226a7071504d760e1f9941c4a5c59acf701c74fcff3bc621391075413f41ab503b786f1e0983dd9fd8323f404efdb0483cbd97610a61c48ed4e7bcfd241adb65c268c1e2583729bfdb591a5ef3f91d974f70c4b3feb86cfd4f6755d83c8ecf5f21bd4bb157c9ce88428d764f4898cb68b10fbcfd61531d09430dc63c433b88f347165b8261f25))))
(br 98
(pk 6 32 0x96fd51e3444ea0d3dd47a45bf162b68d0d7b3f9b60d489d3b1df053c2ea98c942f10bf5fb8b4938e120bddc43b44b1a6bba06a7)
(br 158
(br 176
(pk 4 10 0xa3c0899d026dc3da5c5948ff59d3761)
(br 123
(pk 6 19 0x115ddf492bd172b69b0126f3e753f89ba30bd55ce9fc7975490d8f759fe98069ee0f423df1efb9a6efe86efb870365299d4b)
(br 185
(pk 5 15 0xc45adbc257a34c3967cb6da4f32b6cdb165b2ecadcc1e09877129)
(br 215
(pk 7 28 0x1dd1b84f6ed36edd6a2510b7d959d597c2a796177cc4bb52b23e1a629f9d478ce8d9b8c724d63f5c2634946ace86db1630a587aa3caf4dd6169ee517e7c36733098c628d5386c3730abcec3cd8c675858bf3ee74dd974f54795e852c4d66d7f30d386facf8c3c15f2f6b41aba45f9f1fe9ba15b54796db61b3983d3c8bc7838c316e742a7adae93dd8f65c1ce65b07812971)
(br 145
(pk 8 31 0x37e4be6bae9c218f5ad45f599483809d347a2c76859593eaf18f95d512b4f730c67b07b686cf31db6b6dbd57915e0f862d2935bee06b6b6dee4f188179ee1c7bc91f46239838c6ea51ee3baa6d03f995e4f2106aab2f16a71cc021ddc3b79f1de10dbb4b98ce0d438d4d18b7b0a8c1b8eade873faa9ddf7493dc04621287c2294f33652d66d98d08974d8730e0316de3354ad3da33691e1f101c8e86d686e5bdea9aaf20dd64360dda485527735b7e4f5390aa79202c7b0cdc860f2ec9075942834040f164de9d544de56da0b66e86da0fe78416a3436d3c486764ad0d1c0ee74c4a57b694fcc1ecba2c37f653498d)
(pk 8 28 0x7d8c9dbf045549423dd6359cadd6cbe14f612a6e23c2d262eb74f7923d330c6997a72572475e1da2bc3e7cd63b895b9d67f30dd5e67d3d2fcedd1aaf16a8f8679cdd5524d65b6d7483c04369e08e3717b2b429db8ec257847fcf91c369eb380a6ea61dbcfa6e025fedb6a349524d7167307076f2b3dcbf39cc44b3df0f983e7cb14326b65d3d9f6079db95eb335818bf3e8d5389e13c4d5ec6e70dd47c31b73d97656e65b11b1602da5654e3383d670dc5f75987cd0c8f76b2fc628657833cbe716ed3a434013b0e8cc26173bb96c36f0968354f4f795b2ee90124cdd1a6b250d83c1ca6e6bb8f7129))))))
(br 204
(pk 0 0 0x0)
(br 160
(br 151
(pk 7 23 0x31d54748499ca0f5f539ad0c02edc8c46bb4769f14e7edac7aa994ff3fb2c94b0b4692430e6d5a812bfad9592cde851a8d8ef7839249e9d92e7d1aab74bac74a7f2d7ff43a9de51bf5d95a340cc162f4ef658513f5cc7b6dd322493aa9a77839289769d0745633b2e17ab73be8975b619af6a4691e98752b013f732be958388dde2d0163dad1d77)
(br 176
(pk 7 26 0xc2af92b4dae32be410ad973991d1a0ec7a6e7792b36fa4ef6f8ef7346cc9d20f0f1c4dc1b969eeebc71d8397ecb92b021bb50a3fec43b796f531e39bdd63b216ded1d7abf8e25329c6f8de60d1fe8de959d3739b6942a48e87b37b6cc6b563e44867e776553)
(br 106
(pk 6 26 0x11c3f233f57959358d726e95f06e27f1186b6cdbc216cfef985824afe4c2f526e1261aff5984e9be61eb57ce612f9a711a538c330e513746e996da238d)
(br 145
(pk 8 26 0x7c9b6e9658f07a591b83574398feb7ea429f538fc6f1f884a64b1dd6471cd28ec5224a971958fc476336d3db42f2eb7f94d8133765974140324a43b0601da424da7e4afe61442cac4ac0a1216c9b4eec2c07d61c3f63d3a31b656a71f9d11c07464f95aa8353bcf5759fd258f69b5c699538eb6ddd6a124bea727fe4f529fae564fda9c509321cc7bbd0b842995fda34610e850975eb50ad1ad36e257b1c7ea79b83b95b1d556aaf2f32bc1afb31b6d4e07c35f)
(pk 9 34 0x1223b71dd6aa7491791ca70b2839094e7c8a6bbcfa8f63c599334ff2aa58ac9f3447d0b7ae59d724eb3b067460ddb6a0b6963cf5759d888cb6e9254e8425a33b13b9eb3e3bd3aac3c26fd1c5de92780a9dd694c26117967927f3e408ec85c54a44c73a29c1de17523d35ef3baaa497528ebac84be0ae53a5478703b8ed06a8595a34f9732567e3a6563f4cd7c2798e4f4892b9cb5ed0dc5f701b5eaafb15398e8d45acda8838ec9f3a851d5ea3b7cafb3bed613acea9c65d466fa1b48a7c4a4106985d23387d56e7bcd8815daf733a9d7b7d19c4105f0551c706f0e598eabc40da90e1d892d2aa92eadd453d23ebf6836a5f3c7535759a85f15a7a4f99d1d0a2951ca5d2ecf93d0cee3aeb292386d553d3a729bf0e76290450caca3c23cc9def63b893d0aa71d29c9f46179493c4f4221cb2b469d787149dbecef32038373abb2b1d75b5f1976bed24fc48467bc5f493bd54dfd395f323a7ab8ad48e873f37)))))
(pk 8 28 0xa08842472ed86ca7923dfc101d34ab328d2107253a864b27663abcc7e91fe0fcbef3748b48d0c854af1fea7125bbb4289285949f1fa45479fddb3b2b02a4f95b69dea7f3449ef8c1a7f46a44c7069c6db11a4b8e47c79de36899f01c97f5f707a149f492db693d08c6864e8b2a0d511e986ff0ff5b4f19d8f48a9a71a3079dd0cbf523be3534c6778ef3aaa760da9e8c2a767f7ea2d090e6d93f2dd08ed7b29767e18842d92e56a0ad7b6882dd9f045543b850d9752905967e519fc3b772144fdb253ba88728f599d46a9c247e044adfa8d2169b5c6d6bcd22cb8569ed6a3b4c9de863fd7)))))))
(br 163
(br 145
(br 119
(br 126
(pk 8 27 0x1b688cede91cb6feadd8a34aad318a3d91c3634b186e466118e223196c85dafeaa5c78bef1fd1179acc1eb3891e5359822c5d7fd4a679efdea638693fe123523d482ccb5676ebdacd16abf22ccfeb582b0643d809ea5bb9d0c59e1e21b40ace0f462c7bf8b77f48dfaaaac482a8ae36f5c5bf1a40f16e34bdf4c34acf5c7fc52cea8fe36fd5cedb924998b20b59b7e6fcfec72374b8f4f790afeb359fea198ef56bfcbd98efeb331b15bf23c19314fe1b4df22ddcee20c7f5b708d7da313f56af74336be419ea0358b9dc5bf36f9a5c36ba6d4b74c362da3be4c7a229d17bd3d83dce47bf0daadb5d362b62c051fdc7ccdf9febe60cab7019b8fdb9ae82b6c05798c4ad23016fcf557)
(pk 8 31 0xebcb8c69214a02a20f57d54da48c5ae1c707ac545fd616f6e9ecf70bd4607d7cb585026fc180c8078ed3d47ac59d796e2b7ebc0d7abf401006448d0c0262bfbdc03d26d4aa3dc9fded7f81efd6d23dfb47dadc678f8de2dd0a7f9c63dd84c47f54708d20f63cb307ae3f80fde26b19179256aca4694e3078fbe6fd698b5122339efef1fb693bd676151ead62b89fa2dc8c0bfa8606b6591c518bd45a3eafad4029131bdb9bf62bf9878ad403170a429fdea068096e4c86ffd18aad06e387f723c1ead5668f86e85712316e05f27a8c522b3879b585c7cc64e47fa81a6182ebd386406d3bb0b5853f4b58f9eac708cef3f45a043c03f34c45ebb891f9aec025b92ef44aae18c8b0a9b856f291496e04f506804db87e484ae06dd9bff330eb9b71620dfac9))
(pk 9 30 0x29c68d539dc5f31a4402231714bbbbdcb34f71e8d060f43432b3aa836f57681019f4ab251abebb2b8f7d77388d06fe1de9c9aad7851ec6e96d9eefe845c13794e1e879b1b6a4b6ddc7d2b8dd7b1dde0b6b6c087f931ab249e253d98954ea2e2d716ac9c194f5f216ec5308ff4aee7593363f83910229a9bfb35af3fab8c06a6eea2b51dc56046cabebb2b9663fac6958ab5efee72f89576e726adfbec07c6f618e45bc34a620b9217e9dc5ce5363ab843eb8ad925f186e7b9acb6a74363dc4c60de51acd819f2076548fb36d3bbac849bdae6d02f9245488eceb503d5d5f5d9fd1a5b6d8d9c4013080a324d5bf030dd8e4aa835c4a717d228c8d27ff79ef24bfc6856b18c7ae77238351abdacfdace994f7186cae0306ead432e905bae62c8969748be4784e9f8ce92b43c2d6bb8d388cee917b73de1e57025aa19538b4972196f411d79259e19d2db163fb5dc7cd296bc09b52b2deb6e9a4f115b050354e5a018b69b25d4566aab8c92ae5b0adae8df906953b7eb5f26be3af9376e7c70aa925bacc05dfad5aea2f9593d5ce0d0f807241f7142713f))
(br 136
(pk 5 19 0xaada3f4e3720f4281a8b0a7d8a0dca6f6db5a120291)
(br 140
(pk 7 33 0x1f674863ef6d2ebd71a64b3de94b7e349bfa755652dbaf0f98fe1e03123f03c0805159321a01d685b17d945a3bfec1e6b30d91f837cc2b093dc9605448eb8c2a02c8997e324402e43dd82f83fe8475be2f9097f7ef7f53d81acdaff04e53ce9d832adc1c2a1596ddc3baabcd441cda69d5be146bec4b67e854de9ec2b6b68f1de47d7)
(pk 9 27 0xddd65105785d6a7369b53bde7ae53ccbf506e06a5f4e3191e0cd7160f2d82cd178565fdeaf8d4e4aa2e26b1bc18258ab63d43eed6700dfeb6fad0cb0b91bc67020138a2caeb1378ce6dfbc021dae01526dd6761aa432617a85ce5fac68a5321b0dd4e39da170117bc0d4e59ab4d326f14e194677c585b12fa9d453d758bd4cbce99bdfc993385b1a57568a653da8d3d5b6e9721775e7f2dc31c85b48ed819af8849fdaeee16c4a0b8a0a8fc5d329d169b2ac35c6574696fe47998545fdbd96fd699ad0eec36060f30a15396c6f01c73acc1aa19d5a379f9dc09bbca5da6438f36d28f80a3139435383dd96d2547856c707aa95a4263b59df6dae11aeb5ef19ceedea5bfaf6b260b5642aafd4a76a5686c0d06c721e50b8ffecb5a26fcd88ad369f31fba45ecc85629a6467c2aa7de55c63f0753eb8decad71657af9559453db51033b83f63f8686e75c90a6f2dd8dfc4e28b06ff709552c3712c7924f7026d95a46eb5109035c80e38be389ee17016d8b0d84856a272c7772a8ef8ed606c32ecde1e390974a49fc0cab8ea40be1e75fd6d59350921e38371c17be1491ca9fb185fd24e45fdb012b4fb7b78b7c8b78d9f))))
(br 111
(pk 8 34 0x2b795a649eba8d59b6a9c1f2ec16aaa996accf8ce8645ba67ccda5bd1593e2544deeb9769708a384c3bd66d54bf52638b9bd29b1ab6cdee40beda75e9b1edfbe4edc36461705657dd818b766cdf05171dd6d9ee6df9837579bf15974672b5b497eb501308acbd2ad13594bb85ab96f71c2b7cb5e3427a6782ed1e78728a5b44bb0fbc3646b21c2efde2d293dd0c8be032e9f3014ad48b1eb50739e71470aa98ebe14fbd3eca7e2bca693fccc7996b547849325ba1917d556ad730b963d9b6d46826be0e771607a461932628f85bbf4ae5b)
(br 164
(pk 9 33 0x95d6da4aa3ba34fa9d3c7e7a8efd2a69fce90f36d5a0b707a895bb4bfa601929c60f403b66d3f0efb36dd29c62fa1cf9eab55d95cbb42219436297e9efb8c8f4590e71834c9c6bb3be30dc0d7b92565540dd2e8195adb212500ca2c1a2a8762a650cd35d9085b8941a1cb49eefbaaaceea718861a32331a29874cb561e7cab85980875ad3079092f17d974ba8c0caf3e6f40648045fb3b93695d3efb59cbf06aa8d9763f7f3a4291e78a941afb3ec9b6dba572bd645d6d27d33f71219f96d9770c921d4e8c1e537a976ff8fbe0720640cf0b8b17afb5af5da353e868df7de80a658a8d0db7f86eda36d378207061b9364192b8c54afbadac88d4836e80e8ce59be2396d4c9b75ed1bf200f76e5f65292579778e868c0fe258b69bc376d86cfcf52ed090cbfef89eeeab22ca534fbecef2bbe5f62a775e0195f9d2d4e45dae03407fa7ba19212d41a089eaaddbd37aa83e187c5c60fa1eff38ef8f)
(br 98
(pk 0 0 0x0)
(br 160
(br 175
(pk 5 16 0x6d1bd77b51ab625fd3534db227cef473540debf1c065f1d8b73bb9d5f)
(br 145
(br 123
(pk 6 27 0x1ef029c66774a9af35ab567aad897e9f2bdb656b5c46528297e0e578e5ea0956b5f1d8fa67dc90ed386cde7f21248776ad4bf2bc854e1b37b5cb711f1)
(pk 9 31 0x176f35799163d0aa3c76d591cef045660f4edd2e7222375051dc2dd8c2de4872d24bb9c63f91b6ef324218dbf3dfab0ee72114cbe02e9739095ae5f2a518debbbe5b6b307a631761cee5fbe5c8ed5266d4af11a90bb48b71a45382a8a22c71d99c77aab5ee7da4cbe4e4af216f576aa3614a3fb147a66445e8ecd05bd6ff79b1d54b15d7ea8c83d1b64f2175e92a21c76fb99b1a0ed9adf7598c8f026d1b4326f419bdba6f6ed1946fb29b21b5dd8f536ff01e38361e871d95e3b96a71bf546555f6247f249ab7cbdeaa2dc91134c82cc82396e158478ecbbb4a3738ea4768a3c8e9e38e44f1ab7c25880c97e995ab6d3db6f4388e32137f6421a24d3248adf31a08f688ed79eaebcee473afc22dd8f5a8eefe75e857ca64eddad16e5784ab6992e1b29fd88e490f129ae95ec75d8fa1b73ac885db6386e2d63cef232d276e7996e53f929d918c1a0afd57784c75d553786c05b549bd8d099f29924c78b584c34ddc5f63cfa192fc4fe102593abda3416cf869b6aad49576134e1d795b845ba3494ede9923b4dba70b7b5551df8f0d9bdfb39d7))
(pk 9 26 0xda92298b84dc8fbf691b327ddd8977e464fa599f1c9e4bf51a0a9c701bedc7c781774e3bec3db56b31d069cf1264a438e6880f366d2dcbb3b6557cee5d9d3f602eedc676adbd1f7ccec56aa3d4e0babe7dae79b1c53cfc96b8b70943263d92c97cd74fc147dd92cf88b7256f54e921a28b1e4aca9d0509656b9363b717765b629b2fb90b3d75125173912c942b283644f3fd698a6def792870dff6bb390353bcc2baf94d25c54e59175da9244dbc714f1e4a9c8492a50c876ead4a5386b2abe0e8ce2a7445bf1bfa734108be482835d38aefea2ed11708e2e5ebb8f058e57acc5d8f432722f835ae42ca5d8729093bc26d36a531949bc360b52ed8a78f1a63a316e0487af98527e4b34e36d30716e1be22bf24ed8f1e7854df252b8ddd96a9b45d89b8d7dcbf0153a8bcc1caf7117a523a938e2dd9b6557d54fcc7e7)))
(pk 9 34 0x1fdbf27aa94807d1139c2a769b5c6dff3a648d8af9030ba997e3383c5fca860e7d367e9c2d47ed3d5df5c4068e0f54d1f472397bd5abc688be41ac2ebc72637e8672b40a300d34ffc4e38f090faf579d30e0701dcacce30d5462ba34d8777461b0979aca927b7e0f90beca60321fd77460476cfe2f474057b0c71e26ce424db0f1dc1e2d3987f63e8ee032027e8343e396283f6a1f4396ab6e29469b39e65dd6a3bc3a7169d7039dd7554970e47366635918870fb9b5d0b41ba4e30c84728e7735bee8df606e1d54341c99c3bbeb6db4ee0d0219ce862476b95b8f02224727aad473c48651c5f437dae9ddf7359fc0d654b7e4f6153cac278b4c9c2f4065112bd183c067c9e8be2de9014ba0ef043716b927ed50c98f3a75ea721297aaa96dc5664ef82e931a299fca436dd17ab398d0afe96234b8d35926c5f91962c7b6caf17c69552d83e19a0b4d80d3f80d30dcac9737908432f4b6e4361a7f57caf6aa1a0b9b27a8e768eb1e7f0dc2438bfb512b474e3f5461b3790fd8df25afbe73c69f9be0681b0c05654d749faf31fb2b03e135a30361937deab51d7db7e124f539b7941f6b9dd242e528d3b)))))))))))))
(br 174
(br 155
(br 165
(br 146
(pk 9 34 0x925a2e96c2f9888ebacdeffdef012d85792a62bb9bfed6cd8d65b7f0d62e66466cc0e6f7a8fba762ec6598d8aef6efb20b6d2dbfe4d466630d80a110a5c920b4c6ffbe49ab7fab96c364bdde249bd81b2b90a9abe2d9ebfa93ab0b3579ebfe4baf66b7622ed32db34fed586cc617d962d7821bbad244d9bfd5cba76534d5664b31222b63572ccc939b25c171b7fe7a4b4259f13e802cdcf4767eb0bfe4ba9af65b0d9be5437ab337cb099ea579cba630edadce310dbfa0d25f2911012cd8aae0d168dfce4b4206f125d7b0d924ed2b49c4996fe85c972eadb8af6daee6ac92de3129dd651f4fd31873e436f661cc9d8a926f5d3dbe503a48a9fd6b03bf81d7597889e6b37bb99b319d8136d72cee6f4f98d66e28c8d974de3187a965d770683a4826cc13ed1716207927f6d00c96cde2d09e716395b6e263441ce9bf85ac52d85ad60d42a3981ede9e34445dbd3b217fd9b18d8a1cc54479c9ed1e06bb8764d4372a256ebfea2a6e73fbde5b66d47cf911a4e6ffb347)
(br 139
(pk 9 31 0x31b7f89b57ade834de947996dbd6d4abd9b7526b59b564725c68baa7886d8a4915d718fa0f52abd7d8ec45eacf684e471712b6b365a25a9be6043186c5cec25dda7b534f5668d28cabd0d91c5abda91f5660d7109fde65e5431f92b452744960bde3ac525a482b2d0faf78bb7a47ba6d0d59d31bc041a3a0bdd1f5f744704bd82b0faf9a7ade855c13dd3da532f66316ad44ad963b7106a2d29e294e55f2fee71f6c9cff882d59ad442dc94aa5ef169bcfefe91c1a297f45b9b0d85c25fe8b77f82edb8a7fccc4a52f935a0ad59fd297dd162b3475a9ff947bef7a25cb8c3d60237fbcfd669eae72b5abcdcb05c5a9627770fadab15bd2375e5fb3436c247469fa536542e138362a69dde65f9ee032ebd7bb5e138a95e8a6541a5d9296f3568fe4f6fc2405c768ff4ca679da9dcbf65d2dc6af794e7b0e8aa55b52856d336855de885a5acbe773)
(br 135
(pk 8 26 0x762ec525d7b229ac9566964acda8ed616f47d12a38958df2af5ab09c971d84509309bd664b9b1deda61c7da82fe8c5ab1efdac56f42b7cd9bf9b68f6680e2fff2ee340d4b510b90abe950f738f307cb713183b14d6ffb563b5718a1ccbd995d2c2e2bacdfa2b4541e3ae715bb4da07a7e65315b2ada240fff2cc1ada0b870ad4dc4edcc445fd05627683d8a7044ad63b25b79959381f7a1d98b7b3fed6dedd77)
(pk 9 34 0x51ede5b068efef96bd877a63ad6517f36d99669a8dedac25726c0ac52ef2cafff258794cb5ab1b65a1025dc5c12a68beba576ad97616681af8ee6f4b87796523629bb0afb58cdb2ae2ca1464ed1bd9b66e72cf2eca42c50ef325b8b98e60e398e6cb979ba0bd7da6c6c5f665cfa2edacb473d59741f885dc56d2fa5b6acdefb358facd2ec92d30566a4f4c2dcd81d2e6d18c3ce6208686bcd9277a846f463172d90969b5cd4783729759b056da2e0687a224fd926cd481e15839894de66b378823e92e35e551e92cd94b56ee35997b32e3cabb66ca46c530ecd83e54ec01907b08be8c80adb18b342b5f1b52736316f4da2e1b3bc563e95c840f7673ca92cfe3eb1b14a496e6f371654513d65c026ffbadfa32310d8b997a3cc5de85bef7fd9b2932e1cec5d073b12106541b13b5b26aa26d877ff2d9483bbaf645471481f5f3a692765b09cfe3151e527337b97ba0d2ed2e6f50af696458d25))))
(br 116
(br 133
(br 159
(pk 6 22 0x1b137afa12fbd93dcaf0d93f251a0f6d70e1834fecafad27dbb837718b5735715fb2411f74c1cd673da1b1278dede87951bfa68e10728db741c625686cee5a48f4427)
(pk 9 33 0x591e7d6b5e7a9b6064f3029d88de1aa646fd735feee0948c102b02a4ef3614cdd8565133751a6dc20d4bf65f04382445f52b835ba1e606e8351b12fe99ad1a3e94de7ae798a96160500ca98bf73cd4a64b46080693a54d68d7dca532d733431f51358cb680a865fabe152ed98789f36fddd6bace4965273628a64662d6318233b21361ef3257950c2a92af0e0eb976ccf57b7759821cf9222fbdd174aff6fcaef96d95eadd8efba7c1e5d332ff23a54f95d5b13c61c1ea3df6cb1eb293c7bfcbb8d07d2ff7de48dff8aaf748f2eb5827d9fb5218befba8d1ad48d81def56e8d1041e8886cb2a782c59bae0b36e3eb368d2bd8adf86cd65d35a90cf2bee929743120e0b0f983cae0d4bd2827ba547d6b53d9f60f5675af3d50a57bea4aa4a375d33970b59e835ba179cbbee8675df205d7a6475c166bd7a9571aa56da13f2e1f6d4636b5696b24b300397b3d730d1ef9e3d00f3de5d2a6c45d23ab5f29ed2adafb8393dd7f781ab2e2b6ea7b4d0ae7d19aebf4569b54d0d841ec7942bd9b686c6b7715dfa3e6cca96b4c3a66a459b3138506d40c826b4c565a5323a5d13b2a543db6a7be265d4c271d35a5436af595ae568a807dd57acb114331854cd905246c533bf73))
(br 93
(pk 8 27 0xb314ecb8b7e363ef491f767e45f5c10b38ea4094e19672b3defb6157c344580a9d736e6f0db2ae8381c3055a5b18aad1880bef9596778d5f2bf16c28fbfe56f2413abd7b75c663fda1a922d8e5a57eec490f75aecb44950bee6bbcb9664ac3a3966ae4a3de0960d931b7ebdb1cdbb2aebdec23129121559cf747d7193dbf23e75ae4a1c0edb25eb71a40907b3ff1824d9b565acb38a07470795cde66639bf104a4696f56ab8fdbbe4cdd7aadd0d1f57df65716e566f77)
(br 85
(pk 8 31 0xe8372c9b13e81a69264ebb95dd5ecc657bec596f0d17d572cfc8f90dcd80425f2eb7dc29653c36527fe58576347d16db229484836cc95ad92b5d1a1ad734adb44f09fff643612db5ecc65a81430798f2ff1bdb24adb2c8db316ce62fa9219b64fde387d3feaecb914951a4f31a5bdc139296c3137cac8a5739abd6b91ddca79479c694d1a53f3b2579f2a4b34496eecd9772914294f14e5ff8055eb684e7e87b2fa0f4b4ac535a813e854ad732ebfea631e57b8ee596f0d07d09597dabd4a34b697d37fa9573316c1e856d57a1b2bca4a7f22df59bfce834a60fca13d4aeb79bff8f5ff149160736012d04a583d7688b675cb3049584f748eee1cddf15241064835f21dba82a7a888d897d20bf67a8089f763989579f)
(pk 9 30 0x2e9de7c135f59d9709953ef14f9a18395eec52968a4fa9a2d65c8a4a9ed67730568e8f974e7ae7bf14775b04aecc1715dace85450cc8ecd33de943326cf7849f453958a1b116f6571ef330dc5ebb81cde0d47056cae60fa53ef9f08e8c33283ad895af9b70d95c7d17d8a73b3288cc5bb339a1b2c7c12dad6b2e349bf5f36056bb3f67cad37aceb5ed747d0c8b1a29ad8a9397e9eca776b557dc6a4715bcc5aefa1380aa693c8c5beb2d2d69bcb3733f65621dd2294a7d2f1c0831b2966d75aed2a45232634aaecf7a39b6bd6fc63bd916de59979b254c68bc515c27150e4b5212b6e6c39a55226caeb12cc68077073674705194b65d1a9531dd175b55e8c52a6d2ffb2adc8b8e215d7652c1c74ee15af8debd99b3e98f281c7309db5c5f62f5761f654e0cf1ae94a16cc5757cbeaf6524b24a229386f4c7d7d9d8b366315b2c2a5b31ecd6a5d9216c2d90b55c573aca77959760fa8eb326ae0b7bc975ed46ea98e78eca66e484896ee3125d9b491d654a859f17d11769cd6a1509d2a4469af60d27b15d3351ec50e5d8d27d5c63639ec547aea90e61d3efb6d2fad77c95eccbd9767e48033f760391616be492b9d0af7656dbe1))))
(br 207
(br 133
(pk 8 27 0xca2d068adbd212363b7e8cb696d1df75275905889b223b18b4762a09e7bd6fcb3ce06a1ed5f7aa182768703a23663998d4d48e6ee39978caec7bcdef6394d96ac64f4c1cd4cf62256b68a4b4a0f13888ee677294ac730d7db2acd47e11938394116a9a22cda7c1a2d9cd6776494ca5aecacd81a2b23d12224ad98d02714b8bdee76d91cef65b5cd1aaf8b46c2b464ee61db43743079ac5a77469778857b274fc911ece595d52076319b9ee51655e3629c96fcae6dcc61b469bdafa557d2e92e461b3190a352af7ff856cab6a4e5ceb0dc74a6e54a91acc2a8d59d973dc1e6200f2b711590caede86893bbcc740e620742b391bee633583d668d29df)
(br 173
(pk 9 29 0x7620ae583f5d89459398c15c58c47b0b6eccd67697d4595ad718a9a63399dd28e625da958d054bacee85df945195c5da55270f657adcb646564a48d76d72da3a8f2c9452d74625285f791c96b607c556e9551e2cb996ca462ba971c4cb9f38ec4132cf55dc69ee63a341cc773920db8247b3bbbc397d2b9494d2a2dce425b4ad1a2995df02b2b4fd233dc392a5532eb38aee568d2572dae6bc592bce921cec6db8ee7661dc977642632b8b5e6ec4961d24635f3887a87b5a9eeef16b30cdccbe95dce59af8e72a1ddea56bcc8caefb57c852ad775ad5cfb40e4aa253768d650b5f310dda65b60d3f77cbb2d6b9cdd72463abe5b2cb1bb132dd9aeaee73d65e9b2be56b7e8d7d8567ab2a556aa3daee74ad24543bd96f8345da9b7e4b9ee4294cc52db99b950a9bb357dce1faf97a9c17587b230ab7e9c6cd8a6ca89b58e048baf9326257db59b771cf9caf2c4adaa673717c98c972de545)
(br 93
(pk 8 29 0x264cdf6db45f186e7bbfec52d9672b35911c77983d0c95c92cd318f642a6b57cb4739f2ceec92849fca03b661ad957cd69f950e604585b9cfa56d9586ec71d24b8220a22a4eefaf96295d5f2ecae07734957ec9085be69f2498e069927e303e503ca8bb33494a250f15ccaef254fabe0f2bddcbb2562b2be18901d3e7bb9e5cb34f97b5b7fc97430d98d655f5f46db37cbcc84b32b2cf893e6dd764834b2b1df)
(br 85
(pk 8 26 0x15e6f98f753e12f8e764bff758ac79144db6e298f97562291b0eb18ee66abbe41ec575ac90868ee3aec4532a253337c9374ae526825b7f4367635f3dc57b147392c786dd65bb30ef757d31cba0ddf4a8ce3428d7dfcee7366cb0cd3e96b3115b77994b1d1ab3fc61d862df38b67f53e3abb2d99b9613c2e51ff15eec911695cc84275db698eb60dbbbc979ef9b6be49152ed4e340d6317d6d2dcb27dd8894e70ccd95e5426166dc973044af66359c8b3aa49e95c75d7ae4be7049492e3a13b5cee63ca370bdb3666e7213bb9835ae66dce5367e58e71a468ef9b4a66ccdb9a37fa5d5712d6eecd7b23165e3abe433bef81)
(br 77
(pk 9 30 0x17d733faee88b8a1bfe1b15f94df4506abebb13f47915be867044557836caa3d8daec71ad57be5b642a6df0d06d6cf7d918fb36651e9539dd0beef95d16eb22b1dbf513b835671410ddbbeae95a73959dd1f73824a71dbfc40f76473ba525b6fc69762828aeb0d9fa8b3addc4afbe3e3bd358acbb9c8b7339ce79a0f71a19aed675cb2da52feb2edb22e38f3bb1ce8cae5810dbd64acd13673652ce3b9cb595b5cc76dcdb0dbe04cb6737c0158f6b40cade776157fc7438be875ddf1c90a2cb95c95c5940a8f7ca4cf9ef16a4e6cb695b5d5f07875a6dcdff095bbcd306b3647f79ccb64a8d7fc88cf57b07a4d918eef5f9479ce71d867156edaf9c14f59b534ee953aca6dc74d92e56ca0d1678bbc77afcd73ba56f536decae79a570c9eb695c8e4bbdcf9af1a4f9cd47a48af64b1434a6bf3890ec615616fe8351166ce60f49036be8a53511d7fc977c6c5169283c8a93672f6a3dff1501ea32c2aff9778a5597169293ee6473fb94b3ce7f634968abe813b9b6a56d70757c4f57d922d015d915ee37)
(pk 8 22 0x29a22a69cd489b0d95e5b5c1a2be292d479c972b214528aee39aedae9587258394aeb1d5f5b25c318a1c48fecb5885a43bb0bfc4a3e45ca092b53e098547d67478ee58be5fd46929496757ef96a39896ef696ceb959ee0d4fd0cd6a5a39e5c6b4b7356732fce65e193fdf442d9b1e42953baf6e712a3dd959d0d3f16534ad2adf96c5acbb9d5a1991143738f8d6fbd2a1bb6ac96cae0adcd140561ddcb12ee57bf9b))))))
(br 179
(br 133
(pk 7 27 0x3ebc4bea1d357cb623ed214ab9c742a568a376951d2faf953d7358ffd965c77366d0d6532e2cecdd66c86ad069ffcaefa27b2739f6b98cb9de95b82a266e99ee2d51f8459420d5da56cb83ed9ca97d6fa88d8e71a1cf2bb81dc54d853ebb069ffbb25640427716fcaee6afaecd60d5bed58b59b23a35454cbb669f0272b808e8b46dddf65dca8633526531)
(br 173
(pk 7 25 0xdddc7e9ee57a97e60fb52d5f71297c9eeee25edb5e8a4ba3c382affc97d92152669a65d5c0faefbe274a9bf7623a2d4795c705765f64dd009de7c0e96a3d09e62d4b499588bce65c1a4cf3b1c8a423821d1a952525b9ccc4f22c326d0de488af7730398cf73ba8f0dcb64ff3e5)
(pk 9 38 0x851f45e9eecd5da2a7197d0dd2acb95c6d4573304f7daf03adb143612f6b9f392c73e78619a380f665f4372b3e4859594d90f3b396734a422fa4f4c6a21b97744b9592839fa1586d747b1e70df5c37e1df26f0de6ddcb331c692f1c0ed70f70ed7252b9490ddf361b1df9c845f7fa63b7fdd03cad1bbe12c4fe77366dfd5db6e5b6fa992ac2cfeae9772cee8d3414e33f4670a3bab67c28a9e6d1428c4659b7167c9f5b6b9dcc64394087313f6bec273bcb00bdcaf2362273d102796b6ff806ecf35889604c6665146afa47116992e1b3045a3b80a5216b8198100cfcb2c47d213186c977ff293e7446cb30485f286572925ad9bd8a3b8e22e98ded74a3a952295e5f6c9ff3b94aecf72b8ebcc86be535dbfe42771d27cac5d01214a250f2c4de9f09bb23ae77cb36c52ecaf7c95b9d5f1898c74ae43df4686b5b89be57ec9143737ffe27e389f2b0ad6b42aed8a8cb7facc971d9f7f436e9ea4d041a7b83c90b7660766ec97724d6af9dc92a465ece545a429dc032b3e49ff8cc6b2ea195f3e946300dd079dd66927623a867bef90d757d17dcbf7)))
(br 221
(br 133
(pk 9 31 0x3463614acad49df75919b6115b7e1c0eae596f53c7afc81c47a24bbee633598b6532952c8ded12a2545673ddf75271d2787acca436eb7c20f244652b765721650706856476d9efda63290df12c9629ea226b4fb883d7525bfd956c63ad9bd63b6cbfcd6fdcb363238350ace2f7809ad8f23ca8375bb361b50ae95d5b86f1d492a662b4339ebb127af906aaf48e71a69556ecdebfcb3ce4f4340cd8fc766ec835749a870c9cfd2b43b8b7a888f6076dc07f107df9c72b99c4b6574e3069c5cd9545dc19b1c3763ca5bf59d75ccad7c8b41e1cd93b7a7babd925d07adc11e74474ad1e3995be3a8ae835bf493d709e7f613abeca77cbac93caedebcdaefb6fc85748e7f2c4af35bee2495ca9496d8e0f59b7fa7194d8ceedb0def8ee0edaa695e7e80a56badf62083dae4f509ac7dd9924907a207b3945ee139f6535f35f7c7cb989a94ebabe0f952ee5165ddf73ee13b99eeaf8dffc37b2466fb2398cb1b2ba39a927c66f791cc74dbe0d8d)
(br 77
(br 145
(pk 8 35 0x629158ddd5f6fc27115ae34ed51e9e966af36d9c704e9b53cb224395d2a9f03cac4abd06e88ab11c104b4eeacc5a22fe95edb4e322eff1dc3cdb5d116cdee63bcc977cb36db3195e88915652b6b0d88bbab27abccae63fb87715361d8adfa9abdae9ad671d4adae570d36cdf87308698d8fc43697e048ecba237571bfacd92e1b11ec95e0dbb133b5752a9c6f04b49ac9eafaed3d5353e2da50786dce578f92a4a84bbff1dc097727b47d76db4d9ac2574a6ff957fd9b38fc9b61d4853af1a3f5f707aed38d8a4fb6e6134dc5993b1cafffee9f76821d444976daced637fe3b340516aec4d92e704f707b155e075dd922c9)
(br 169
(pk 9 28 0x95768657b458e9eae26da2b39f25df727a1a6dcda1e2557128955ca49e8115c35ff27b1ac374da95beef37624ba4e51e725498f6592c7b4925b2309b68cf8354ab5cae7366b8a35f2255b25c925c36a4eb226ffa5109f65666de569eb0a4bfa4a1c0ae56ba06877f51aff95c94b44fed2baec96c26d774a5195a55668d15b38c7761467ee4fffc014357ddad01597992a7998ee96574503507a192b85aa2fb93c9b712fc7bd3c95e1330ad0d68f235c7ecf78356102250dc66975b96493f729dd4b0da7c92a51a4b95ff944bf2bb9dc457969dde6d68a479280ad8667fddd2b6b83e7a592d9ad668a25a7ab73ff2457d9993a894f8a7a514722ce3c724914f3da1628a570235d6e59ffbee4b949eea7a79cac3633169ef414a53d46495c928ffccd8cdff2b5e69364a2a6b22d5b1ff998b0e16eca12572b5f)
(br 173
(pk 7 19 0xdb66e207929f469616fe8572cb39533794497327f36fb59a51ccd7f30b6565aab4fd4ab9d5fde8b3bb5253638cceed77380a95a387757497bbbb5ce6fbae978c391d4d2a072d29468a69395bd9b283df12c4962c92772887d8b96c5069cc99332b90867ae498d23b28bbcda51cf9c339545)
(pk 9 28 0x19ac7b24bda7bccc8e577121294ab28c7774a4bb3258fa4716a22e24252cb8cd9a4acbe663b696d1f0dd94afae2cd4e5d6e199294b2a54979bbd92cbb4ab2acc8e5fadb5897768f9148d4277cb152a0d298d3696c8b3b95e5cf8a2efce0acbc62d45cfb15673b8668a19eb9f7b2e60afc6cb294e59efa4e2dacd45b51cee0f2b28acbee881f6664e1b57bef62be48e3bbcc9658cf41e9f32723d31cf656cdbadc2f72f7a9f0dbee64f2b65c5a5359f1212592ecd49e64fbdbb7b1166a2d64b3334a6d3ff2b9511766777b9ff57d1633668372b3b944824765c845a4fa559b594c63a7affcb779f316a2e34af9dd641d196d015e6d69b74789b7db159a8b4ae49f209d3d037cd17a9e9f532fadb536d7f8e5358e6c4d6b822ff88a48e0784f3e57b1564f777166a7de2b54d5ab159ab3a3c9ecacb322ecb34feafd479ee1c927d4ee6b43b8a57e659a7c087b87e7734f0abfd38db78e6351e29b15e7c5ae766cf73367a4aa4b2b82e649251ce7dc5dcc70f04ee78f8fbd99981ebe14965ac9f1bc903ca93ea71a4fe5ff9d))))
(br 93
(pk 8 20 0xa5743da9a3e9c58ee6d72c4b3571672b2b2eac8cbddc77fce0b7e49654d4ef8af2a59b1f88a4d88b404b3716351238a5297f9be49c7533ff2b5ed2e10cac8effb7c9f52d71b2561a6b95ccc33666a728ba526625e486d648b490683f7cdfe5328f665cc6fb017bdbe470de3a56ee2ec95931808354ebe59d96d092c5c5cd74a4a4e6636201a9ef2bfe8e93e8997c2167268d7cb32a516d445bd2d949357725617fd94724ac91d8a95799685ffff15d287)
(br 85
(pk 8 26 0x57ba217ccb1d737fe4accbfc36260cf0591d67771c92c166c494f4b8d096efffaf8a55e14cb1c14a069d14e6d1adb98f673352d6654f358877ff9992c953b2b16ca6ec533052b774abdc4ae579c95e52292b4b4a92e8aeacb1c84ae6b9cd1f2fd292be7329495e7e95af9739dd1645cacf97447d7629f32dcf1a1cccd14538d0d12a8a20a89752d9812e8533edb940db25d5ecdba98347d925114c92d28b98b12ed959ca966ae19a5634adc17fffd1a9e3adabd95c5a608ccdbaeacc97c73fe537307b5cae9ecd6e685ff1915d6c52745a5dd94ffac42ffb5e6bca9c177616f5bb433b34a3ff4538c859a0d599dd117df381a3345126fca724b17f423c7d210947d76023ba483db78e95a34b32af9228ee955715ecc2ff525de731dae36490ddf)
(br 61
(pk 8 25 0x2c594e095b4c377d84e0cd15d7b5672bf1f14a5acb2e63d715f15ca8b14b5b0568e6522f381d663eac9dd2aafacedb2b289dd94636d888ad452959e2335d7bf4a1ce56e7570560dcf9456fd5f432cb911fe89b59d2b210e4ac7f7c6d4acb8b67c6d52cd27cd2c790834364fe562a88afd99595c0ddf71bb1dc4669a9ff5bf3f5ae77da1c992d1661d49668e53589094f282437292daca9a15f109cd739ca88aae4b9f1bf33654b294a4b2cd1648665214f9d7cf71695d96ec2d5da4cac29b1769b76fca4b68b1dd8cf6e948453ae1395d243a557695963bf85ff)
(pk 8 25 0x5ecb38e3313644659652a7c9692c1255ee59494f91d2bba2c5110d31d757b4f964cc7ac688e1a966ff4fb1d2d29678f1c12235f4fb7d3324a9b2cacd972529705abe59e3a7c660ae586675a5124b45127fa1bf1b29c4ae6c7abc6cba228d705a54a72c94b2df52254b965741a9fdfe22e5ea4788a6d96d72bb152b23a3445e73b974495f1bb1ca2c757ab8cee5b2b9cc374a6dad5970695db4c7b9a984cfe2e2c9432777d9af2c5fe4725fbc1a519592ccc969477222967c735714e5fc997514ff3894a52e54025773c6e13cd2b1682b4ab389aeb9f24fdedcdc166347cb794b5253a3194accdfe4ae2a57841bc98a3725c0f7b2cd5e018d2ee498adfe57acd3c1fbedb8ee9f16e546dff))))))
(br 186
(br 145
(pk 8 28 0x116f377d47d8576d73ff6b24f9cd8fbbbb183702527578bb24d26b89148d8c677614909e20f3fe6301c52ea9d92c83d76cc3b89b0dd6708f23abed75da6b2bb29c90d35628f0da535dd59ab87abfa3ecd95e0f3f4ad7cca8bb76ff9fa31958ad86599d92bce315f2568ad705df5e6b3bfa23b058febdd76f363bc12c423c3759caff18d29484db15b743a60c78e05868f31e026298fb26f293d8a8f7ce159dff7700a8f6fd8ec78479ee6ff16cc0d3140bc108f0dd6bd5e12e15d949ea8b9237acdff3de561f54af1412c2524aee62814f2be4f5d8e0d9148f31a3eff836e8d371695847b0a3ec54af3976ff87b18976f6e31959d87)
(br 173
(pk 8 26 0x19bae57361c0e665f4b6025701d14ad3b165ddc8594132c3366c33b294b579b9ff42b52a57fe9cc13bbcf895b32b1d87bffaa4ee2e63be719bfea8bf49909a3d74e70af144a2b4057bc8544b67ea2acc764aaca98df95cc73a3d2b471143da595d669222e3a563b12d15cea0eb92c66b33b110594855f65ca4e45a27373806547051dc437b9a89d8a72b761ec5c100ccb7daccae5b714a39d1ea45da563b393a649e7ed271443b6dc4fd4aa2b9ce6cacb92b5c1347b272640f5f4aa7c76e763d2b31)
(br 133
(pk 7 25 0x194a5f65a4bacd49cc614f16f63be5ff2b90a54cdb5d8abb0e7fc6c535f1888e3166d5f59a54238b7de6fca6fa13cac52caeea3cff83ae81b77245aab5cc568c4f90f9724aebde6f0ad441a770d91d7d)
(pk 9 26 0x48ca590e37095fbdfe5d1598e79506a5642a6ca86f727cb4af848b6485b06ede8b595f58e9428c95f5e6e73b1654b0759ff9e6b6264e952ddd8feab564a41d0de63dfe31690b9dcc2992af826cef26cbec8e59a624d7d66c7629ce58d74473e275ffcb3ef2be1c9565c1ccc0f2faa3c84ff99bec1def3d8a50d8c4664a259f04ab65896e83c128b4fa8f2b597146c8704a5772be5a3bfcb140784bbf122d3f2a42414fac91d6531f5b2c96c94271c65ddcd6beac57315f962d59ffbf812fb96e9381cb42795944f7bba54b6ffa5612422d2938771e74f35c2b03796924aca775f4e68a1fd288b44cd86824f7af6139b7c85f52bf998dec72943e22cdd952ebfa4d5f256b1d9704f128fb2ead9647945b743960cc4ad576455d65d1664e1b23a55c6cc846c7aa22b44aceeb7123aee50ccdec7fb8db949d6616b0b6d8af12c77dc4b94f73acb4b30b650e37d1e099565cae665bd711c64eb6d666cf7cb5d7ca2d973bcf8ee96cb9bde6b393cad5922a3ed707c51dc0f479c59fbc16bbc376b9ddceefa13d12dcac51e74fb981))))
(br 121
(pk 8 19 0x779b0b77a5728ff4411763285972eef64515c1bfff7c35ffdd6ba8ca5592323b8ae4adf5d7ff6e9ebadff1dace391f6f8df3ddacc9c273d5c5f7ff8ecc45721283645a8f1b6c84764f6ff327616f84ef4eefe8c6566fa564f13e8badf24227efcc3bd13deeba8f9626fb08ee9eb320bf737a373fe128f989bf7b20b9b0e89dfcffb7aa2138c4ec3eb78d44e3b9db7abd9119f16b2e4afb5d8eeb3be27dcfee63e6949c95bdc237f0a28a2e69f124bcd93dffa9)
(br 146
(pk 8 30 0x165bd4d950abceed3d764ad98b5ab537c9eed681c6e1b06ec63a31ebbcf7c630d0c566330db3637d96b0bb3b95422cf7fee0c6ccded3964a92bef56e157c6ad37cdfba2d31bcd1106e13f47be54b3df0dcde539fe201424375342a1eee0e1188edbe7ea8fdb3b837b19f59ea587658897dd842a5f57b714335e513dcd9af78dbd0fb2c64fce531bb7e6b33711256e9646c2bfffa73a39cead0ef6cfecf8c6dbcac20069f12d733296c4545a7d4decd8c65eb5ce2ad15b2c4f318d8e7ad13d8e6b6fd2cc496ee3780788c5be77c3444f0d69e5f658c7c4a09d88255a1b23a5496139b2233e516dc0e4fdf254b5f728bef94afff)
(br 126
(pk 8 27 0x51f3ede86d3c273797d3273dc6b331d13c0b36fb9670abd7391c5a39849d8f624f6eac8271b27f8f41afb0f6cbc597023f094c0a3e5f5ce8a1171cfed36f44552114cdb77dc31cd9ee864773871488298e98c4a48e13877db5c1fbe1dab8828dcde7b9d785e895376dbe0f6b8df99638ebee4f4f9bd8c627bd1f00d32bb35bed737f1df79ec31ab856d40f4b6b94a8f0765ffa5)
(pk 8 24 0x1677c533cf1f0b1e0f2bd768f96af72fa29ef817fc4aa6d663fdf5cb295072ec09eeffb151f3315a9e0952fe95edef986d1a63aec08c5451f432fa2bb1c3c311b9aef713fff2c02a24b31ebe50129ef9cb657ca54c9c740d5ee4aefb09ab5716bfe43fb9497604978b3e27861b30ac8faeca122d7c6028bce1bd9716825be7b8ea895ea3dff56e6323870b6341e0f794beb090eb8c4ec59dd84bfe4563f10274f83e500d98f39fe286a4e4f71cb303e7b2fa139d93db52d5c48203d8b3d570fa3095cec421dff0554f113ed453744d4b43a3d95a0cc3d1b25e32cc844f05778cbc61c5384eecb2966e98e5a9f2b654c74f82b671a1995a0f2bcbe90a289edaaca64b3c45ad5a35479c6b8107855fd2b564372d4c785ce214f27a033e638dcb73))))))))))
(br 159
(br 179
(br 87
(pk 9 27 0x22dd65f84a0f34b26b2fd4bee293b8e27afa4baa293337f3679a48ea7adfaf978c8af7148d8df5715e481dd3ee5296db80657c7711b88bc74b513dc74aa6645cf5c8ae6f6f9342bf11989ab7c9b2b11728532690a2927add2ca13657d152418e53c72db9be958d9be8e66e2203b256ff70e135753295abe4f20b20c84e9513617511f54d0319975677c3e7c84b87adcc7fb2bb8b29e4bad72ec939a2c2a36f454cc17cbac6dce91c9a84a0d1453646f9d7595c4b9a8b0dcf709d5f4acc16b31ea84fc703965d2da586cde062e0ed539250dc8f946f7bc74c10db2aaabde2070db69357d855ae477585c95948af34918f45f364f2ee1ec6eabe51e57efaa954e8f27ddbe1c6b6080c797d9095af7a22aa976488e5861b74ab913d37d52126ae83895a3ef916734537cf22a935a6c7d433bb7d324f1e48e6f0f879b216952998d12a7746d5595771e7)
(br 57
(pk 9 24 0x31d3d5525be19934be98e74df72531989a1f178eaaca595a762483d3534151989aa6a599dd6fb07d6c4be969cd11f4cbee14339d9ad4ca7916be95a6fed3909adf8644f5a7cc7307e186617570e67316da33299d8763d9086cbe9bffb37e1876afc4a6530ec53c9741cf745a189a8679c86caba8651627e68d7ce49df31ce8eb33a8a9a2c0c8adf2680dce1f1e4c50797d74b1d9b279c819ad74a41f6fa89987b9e44d5d49032ca2a195d5438663b177714a984d88974e4f79626c970c86767dd7a8c94c45df873ef69bf57a3b1b117165acef44bb9427bcd07fd83b7c4d0bb68d815c5925dc8baddb4fd431380c763be9b57af84d1cccc2e068b3a6cb5cd73397d1ace98e5d3335b90b173be2937b7d743e17e5ebacfd0795c2a2735f681f13476df6d45c31b69ac8eae8778e07dfe21110d87ea949d8a58d71a9904da3dc8362f97d43199d87749c26a28778e07f7cab941f9c73c313474f32a9e9cd56d1f47e33a1a0ae2771aec967a2c711f7c33a88703d7c35f3cb289e49684b22e358385d2d9b1e47e0df1e490c1c18f3badf0bb8838cc4d1d6d70d247939a72b)
(br 67
(pk 9 40 0x19baa061f15a740fca9277cb32b3dd2b39aa4d549cad66ace57ba475ae9927b91e0d47935915ad2fad59ccee42fb6fa8f38b6b237b35f2dff14903213b1cea40e341352bce3b25468aff590aff6b1e52b148349960d9dc962c0fa889adf6ac7526be3783ee47b5d0c8f26b514b3dc755f45d30e8b9cec57166c8a6b3337ce94b39465497d0ddd67babe2fb4c7726c0764b32a24a16cac2c1ecad1a17711af9c29df331cee47d07a1b3dcdfeef3d8aca2ea8e7ee25a9b3d9ee56ad886cb491c4f2fb32773ecbef157a39aa42710a83e92b62af5cc0af11384dda3917336344266e76f9d96524e4edd3353d12b4cad2799a94b10b86d1adf8cc07be6dfcc77961b8efd60f495e73ecec958a90cabc735433fb8e8f38e6f8e9cc072b2b4a75f033dd9595a372593423c531125f3827532587cec35b7ecbb114d974ba76f7256df5786bb39b2e92fdc738edbd9baa09b47998b20cf30c95af193d8e3c8a4f2b4f5e6a6a2c69256fa0b341eb4dabd0f332da6d4bbe2137eeca83cd1a674a4a9711481a284d33430f287112563bed5d1348a730f333ce17c661e49adf5957d0cec589149aaca0ac76693c7686ba738a9678a2ca55f446a87)
(br 47
(pk 8 25 0x25b9ca474a94ac1f469c88b6b2996e738a59e48645c71a7be0d80cefdec916e766cae5226dc4797de225122c1916e514c70d9d8e91c9d2b95e078efbb360f99a3ade629e4beb7c77240f93d114ad5b97d6fc8ae2df739f9be3b28f3bdc22a3344952ae2df4691ca4c11363a4d05e87c07be6f93437714acae27a524d8883626d8adfa58a55f269bd4517d614c45eee71dc95ab88fbe4ae2a27142963d67b9bfced66fa57f742d9516b99386c84ae71733b8eea41f3923a342eda669dc9a3b89c99e76f9ddd29abe37efa89cdb4af46b9c5f582033c9b72cfddbf019f9749a7b976221e528ee18774a6fab8eccce21decefb9d5b966896714a3f7199496648e6e9bea2ba4d14f34fc036fa29361e44fb25942f90362a5a49d87)
(br 27
(pk 9 28 0x14d2af7908ae943614ddaf97454e68d0bb882a772bcace90daca885c3e13ce54d6fb7ec5061bc715ceee92296419283e5793cde527bf59bf9b31d451bceca2fa7126a3426b9b69c5ee7db351a1775be4a5ae06654f5273dc3dd363b9cb32a3df7cec27dda67639bcca6ee4d2b4b2ae35d276d432599589ab96fc26c91827ba906f1d9b2284d6f115662cb2516b1df38760e585195dd01a487d1a3befb1dceca74b26087bb5dd6f8e2ca6bba770c35d7d2b4a9cfbe6fe6c53245f5c9be874c29afe563875be5f3ac18924d358de15b28673f33f00e590dcff63adf0eeb76d37b8ebc659924977629e46f0f399dd2bcd4589a5f8dfbd20bc46f864aa56da1dd9e7289d6fc845a6e905960de51bc36a4828320a7e6f63e2c59bf259c52c837be8a592c4b27653d65d921c6ff3b3592839beaed5a341f0ee8b9ca49ab3603454333)
(pk 9 33 0x3b9d6332b49a1ba2c9e8895462d566ce453660b7eee43946bc741622f7962dfbedab3b9cc2a8c90b14f952a24bc719914731ae3ce136481f2962914fa5509ac5ca5885cab4d255f3b6f82773a8b8a19483eaf9ec4be9dc5276fbb2135ce4f5374a2c2751714ac7d1d8cc2edf7b83b8ebc6790ec52c1fb94c7909d0db4c11d7dc5f2fcbea56af83efb491d9eedf6fd8a3306256de2fafbb26fe3b2a327e3348f1934ed0c93c8891e195f8b0ef7f95ebb8cdce27d92c9d1820c63bb8ef5f2b73eb5a3f430ff9df76b0edbf1c8ed826ddf6888eed61db3544a8ca18eca77c724d4b2d6df2aa35679d2cdf889ee4193acec3bf9037df16e845bb9779c9a173d8a32fb9b71c93dce95527292f1bdcec4b8e3f430ecaad764bab23a8b43238d6941f47c18dfbef55be8cd3b73c68fb9d47f36451452ef954bb44941f639e826fa5f48acdf58b3747ecd8779622595146abd07c66f78edbf0d766a9b70ec9a12d9c50ff8f4bc7be45589360787ee4cdd9031cef495248a29269f73c88a6629035ddf2ccb29acb56f94b3b39c66df5d4b1de287))))))
(br 164
(br 143
(pk 8 28 0x7f28a7ace11e459977d3a6be4a5a467f485c96bd4f5f6527daaa6dcb24f9529a272b62c9253464deba4f29de80f6b1484924a9edb75ca6fdb3f7c5937cbd5799e5fed86ff7096c998d617a954f0322fc6388183a555570381cbeaa96e47ab7516d8ad4f79e6fb6e331fae932d69e8e3b6aefb722558a9f0627b5f583f726f8369b2194f19b6cd66d9f57a572129077db8a8f38fefb4f184e39332bcb4819b705dceb2a6524f0781ed77)
(br 119
(pk 6 16 0x77b3746efec57125199be39334537c8a0cafc337dbd67914672a6de71cf9b1daa51fb8954b9343fa23a6dbefb8558b24df57)
(br 113
(pk 6 17 0xc60a2ea89aa27366ce5dd32fb81b56a266759f82aa2fe0dcfbb06184d1b3692e55f64207ce29a73510a94e19d7119933164f7d6daf30ef384f3e251d0f215cedb45)
(pk 9 28 0x36ea4577721094e5f33eb2a626b5c1e0fba5bd1a359c8b9c44e37ca9d7a662cfe459f9d09a3f392c5b6d725d672131aaa2e49277c0f393dc4d3fb7cee92f32bd7c2685ccc554ab685c36f36f1ffdc0fcb01f14b93a7f0ad671d79d7b8a6547332b2a207f5bcc3fe72d24fed12a983ef8df66dc7e92be8e41f75e5a532b3acb9c6e3f8feee57af97b25d1a88928fa6b4f8cfee0198b03c2b379334d5f25d44a77c598b292579d54ef0a8d7b60f944ebecafd32be33fb8944b3fc479d334dd7ca3ce0fbf90c9ee3ae7df149f8522577a68d534aee2954f41ec53cdac66af94f7d45ce4d4f14d3da590a7ce67795a5a4dbb9d1a4aaa7729fd95c96d6df4f02e9ff78657df7458e49ae20799b7d2d0c4f74a65af74109d4795caf3f7ae1bbe81fda59af95a597a95f8b03fab12b5896349f5f40fd9c73330781ee413c3f2a4aacb9e712abf24afa2b89ce8d29492543df128a6ebac1e727db7e33af8a4fcad1343ebed5cebcad09d5f7707f3e7aabeb24324ebdae73469dc94275d8b7173b7ce83))))
(br 176
(br 140
(pk 8 26 0x3a7b7a2d65864e47bb915f6159e44acf32c4f289d6b2add37afb08f3bd271fa15b9137917995b4dae331856e64a89f94fe456b549d3d9c879159ad1c736d51e7211e7f36bbed2070acbe4b0f32adb8e669acfc1d4f13db766ce677758f2d5a887c6dc2a59123f4cb6be4e677228d2fb063913c0e2d3795f8f641f0cc18ef378f68898e4f293dc5a0f039625836b1ca22cfca328f68e37afa4bbad5a89d8334f4cfaa030f382ceaf6bb2a45293b8d2ae2147e95b52accb6c589e95ef87b70de6b6bde0326ca48d52c660162cbe8b4e780d142b2afb8d)
(br 135
(pk 9 30 0x31c0f0b9755dac1f67a566c3bd906ebd5f16460cbdf6a0cde12db173f5becd553dccdbbd32cb37321281a7a91641b56a2aacd3f532df17dd79d01b7db67a9b73915cec744b6acd3faac6a564208b6a0cd60d5f36e46a7a8bfdef57a424bb6c06afbd3dc39212fb64976d9ef74594f4ad8ad583efe2141b7b68be93525c8ac73f48d41f6d8bb365ab373c6f0ed6419091a9fadb578a69eb39cbe4af444e6cdbcc95562cc725c8a7f67b367a8e55ea43fe38905a2f83d755f09b2573d5ab25429ee72c7553b2a6392edf1d8e81905b27f2137aaa57f70277f84a9e063b777dce44f2559cbe8ebec41446e87672c11c9ac764f521d9297deb2d689d68a7fca1354ac2ace0f4ef2795e3ada772bdaf9f74a1def8e7ab37e561dd375876f721514de8ed8a8c9fc180d087)
(br 133
(pk 6 22 0xaf80f74e58bd2ccaa7a7b8559c4f0f1ddbc27cae393349cba778701eeab81e5f11e34574b925d5f5bf9a176d)
(br 145
(pk 7 22 0x4a530eda9e9ac791f614d2829e5b5457b7d896e8948e0cba4c87b8c06b8dace47a4d3777dca65311c6cdb877f0f603a9c2d7c7f2d43a10f446dbd79b3663831df683ea66b7dc77ba1ec23d5f5edf6cf958450da512877dd755caf8fe9e3c80e4949c95df66b7dc86c8957634a6fb3cd3c366f073f)
(pk 9 30 0x27a2f9d27a9e0ea568d6557d47f7d17df1acf0c98e4f0d9bd3d650789f5f25674148985864124f17c3d86df6a2ca6f3eacfd653758546751baaf9bd2c7e9e95fdea579aca373acaee08afa56079a4a52aa570e3594e6c0e53afa57f70ce2f6fb1f9d57e88efde95d49c77a903cbe66d9cafe6c3a0ed40e17d0aa40f2b255783fa27795d7d2140387a9611c3d63dd22bee15b4e68994ba3a6caf31d44fca4e0b9072a5d75f072386d3d8ab2c7524fd1f85675cc97dcd3bc948af727a4f6451df55a993a0285657ed614276c96524ac6a9838375f2d52a7a4297d676511c3cbe81ff6453bfcc3a0617c11e7b915ab36eab9b2a7d9f9d79b01cb1749e632fa776adf63f3df35fd444ac28be3f39253dd321e214b2bea6487c07d5f29b50ac052b4733d9fa772b8b84cb5d7caffdc2e0bda97d3dc8e068d251ac851695e07ebc727aceb513d7d2d548a5ee27abecd3b4c46834c89f5f2fab4879d7cbe93c5ecc8f73ba93da9558eb48fa4a47fb09ef3c759d49cf76d9495e2f8eb98b1de8b149165b4a17072bbb9fa45ca9bd3ba2f6928e28a41c1ef74acf203bbb1d4409c7fb17d74beed)))))
(br 146
(br 185
(br 60
(pk 7 24 0x510707b8abacfd1f58f755fa61aeeafb0dbecd66c9e0dc0cfce4797dcbc61ca6dfaf82bf607df707331fd759b1e68d929968608735ab4779fa2f98c7e0e9ee52f6b2cd81b7e13bed0c4d66b8a7b656fbb964d60ad13b9d7c5f65783e3f9237b25be6b2facf6fdf633430db355c2de7)
(pk 9 33 0x1f8cdb2432418f21b5529a785b3d3dc1fc4ba4d23b287e1cb2661b1e72bfac9a8416fa176cf595736e7429ee6dccf3cbee0bb59572d10542de79f15c2eb559722bb9f7ce7126cb37ac3e0df579d95756a92e913e8b7c1f01484e7b2a6e4e4f5d6df3ae93b3c0ff4bee7595edf3f07860385aa357acde2085b94e4e135c8bfc720c0f240f9adf771e0d90dce671adaa7b15dc9c5a57c02abc28b262ef2e934a4ea2920f86d3eaa95134e4e2d151745d25dcb2a20ff394c26b94f8fc2eaf883945270295e2f4e90f9c9e18bb3e5d4f1b9d64e6a9fdf7431f818ff24855bf18c119ba41f7dd759e391e60bbdbeeea4e3f2ed3490372ffb275ab8af0e2693d722fa14ce07c2fc33aef195aaf879339beb280dcb7dfa652486d54a39454ae2b65470bdf9083e075937d319a1d9eca3f7dba6be079c823dc157c77b98ef5707dd6e77e8ad15b454ca75f4f01e895d2a3f668fdebc7f9))
(br 197
(pk 8 34 0x1d65a42e633bdb4deb5e5683c364ba227bb6c4d09432c978cdf4c37bee73b8e9478ec93521bf911233bfbd0d95e55a6dce96d8cd2e73bbd5f5e3465d688b7a9e37137ab11981d9136df978d2e511b629b736263dc9445ca3b47e0db7a3f2695f748ccdbb15b5b62686c4873bc8b35f1fcb4de88af195f4ce5ce56b141eda770da8b582171dfe889a1b6d3ddce2d5ec0cde6b961064cd4fee25d095f168354f50cb6c3cd1710d8827731945c9bddff94e2135c479223ce4d5459f949728a221caf06dcb1cdbb2fb8fc26b3e1d51bc1d5c09a5ae3d6d069503cc31f50a762dae7bda5e5396d97b739980ddcc64baa3b8d81eaec701efcf86d95b28caf6df84abefb3dc4d4303cfccd53445f226d78e7ce4db867f7216ac36a296aa1f)
(pk 8 29 0x4f584d0dcad3395789b70e6f7dc121723b3e8877dcfd74975ee9f857d92dac413add364af31c13c76de609331d6665891de6268f25795a0f4f73ba7d8e0cdf8f257b6cf7513b969e6550f94330f93e6b55e72c8479ee920fd9c0eaaae59199bcee577dcf7515f43a4cc2f736e964e4381c3d288d9765938ea85549b21b2fb9a7e4f87f579c0ee9214cf295466af0f70e927915c482d38b7b6bac23d2596a98c2e968c9fc134c8cd1210efaa1c967e4d108d6e71c4add36e09b5e43b7a9f57caf6381e495c877c29935f1855d61b97df331a5b56a2925d73d955390f878961f3277c6e2e7593595a88aaa884d0e7bbee3c9bd9e3dc15f5f4c3)))
(br 143
(br 186
(pk 4 9 0x13c955a76777fdf21758efce42bf4c9c79)
(br 185
(pk 9 27 0x126d4ee339fa99534ef668fc9e334ac2964854f6ff6f55b8cceee62c97faaa4e78eefb4ab3f14924aaa77a64e68d210bb8d47ec52cfc6fb4a8dc5fbec9746a559e2fb7d5e7dd5f6fdbe82becaf0b8cd2acf3eea55ce249568cd9a950d9faaa1e5113ea871dc77ba9524d90724878fce3d52074957812a47e29772bcde530e4b95d273c4f1dee9ec4e162d35a34ae33d4c9056a764527e53490e399bd771b89eaf2487c1403e0b4f7dfc3f38856da6d53229e78553d49ce657aa94f23c3bb595e3bd3c7e0f74f58fb77e70af5495a259257abfc2ba5fb678ef03caf77d312b4e615e479c5450b3d3a7de4f62cfbf93efacb2e2c5079446c4e1df7bda51a12a9534583c5a2e7dfdc532a55e728aa83c94f9770e791df4da1937b159e332fc2745b34fd8507f6bb48ee5f211ac2eae0bf23d2a2b5d88aff2aa123c381d5e3cb9dc892a473742705dfdf71f892a6be4942e7468a655b7)
(pk 8 27 0x3a4660ee8c29b6ad0322364fbcd153619afc952fc7ee256a224fe739d9a5a4a1ded407e6d60669fd2731c6257349e568901a28e2760bead0a8c4de762db5669ddf61dd10eea9990b2df73ecfbe717df7468ccad0bb592a999a435f25448fd2401e791e54c67120a1e99dc771b03c933d08ae0e977c3c119172c87b54453d229994908b494672c5747e7ebcc0f96921ac3c334a7f19c5aba03fa68f2c43779e684f592a4aba52c9e4a1c656ed9de71fb07b14bf2c5d6da549cf28b)))
(br 118
(pk 0 0 0x0)
(br 83
(pk 7 27 0x678ba726b1e41e547e9f511fc7f1a0ac7b15cbe83e3f9911d08afb5be1e52dfabd58d07c6f5f5bf162a5ab2399e7eaf5169f5e356e4fb1909678b7d44e81cf6e15aaee6d81f1a4cb9aacbe715455bf0f27544e6db94713adf1da7c851a3ffb09c2e4f)
(pk 9 38 0x955a90824fb90dfec9ee336fc430f9f8ce2d2cabc591fdedc9767a5a93403b39ba66312bf7aa2d657562bd75ac87be555d433fd101f1354b4d8a5fcaf0a6d418a58e481bc90ce981f95eb066e4af43551cb5b7f98dd7946b5d030f1bf5ab90adf6138825557b7d650cb51507d442eee24d957145bc971cc90571912fbf1be556a3a7e77cfbd52af595c383fabdd09a07d3e8f751a991f57b25d3c0f6b1b772590a9bd2ece35b049f574315d628b66c763ccab8b56a24aed2ef598ca404bef43e9e27e796cc6967e95af79c84fa7b58cdb70ee9a03ecab88e4fc6dec967790f8fa56f585adf2a8b0672ab3b5ab064ad7a18a4d35a35b59e7375169755f67db6905bdb81b7d5e95c0fd591caf6abb82a7f25ded3d1a4c66f6fd8323e88fa6cdb5eb5639cc9140fa207bb82bf7941141ac9de43f2a5892b5e975bc843d9492b95bf7da64fccd2cca8972a4ae9b1e454b3b4976ac8aa26d03eabb8ab2a8edf458705a07ce57d0f6432a307298c0fdc6a2bc6df2551b3e0783e7e2aca872562c0fbf26595dcaa1ec072a42ae4ffd9de7))))))))
(br 153
(br 135
(pk 9 32 0x95750546982b3214bb28629b192895fc6b838d599332c172b905abd468761a82a1accc32dbd6773298a863f326a7b30bde1577229af94993af86571d84b16ee8c776bb295c572c5856528541e3a43f66f8070890992bb7a5265cd94863e03deb69acc97433fa3e57e2e729d7ca2513b7f57b59a992e4b464f2e9d03ec84b340b849de5773135cf84bbc4968595be77959fd8fbb9ea1209a2025d6b7dc774fe5293c589737eb9ae8a0107cf77cb1435642d6cb7ef34aa084517af8e6d70630ac868965aeab967a415a39ef03dbeccbbbe7b765c068babba48e8b3d634d74230dd6522d337c570f9586b25dddab4ac1f2392bb3532c4c394851906a351994eb652b51c308c9a767f53e65a2b32cd4146f3ed073b2c56bdd23fd65d573dec14322f9cbae7468d66c4f09ae75d2c42e8fa991f5aa56af80d9c20baba19744967e905e2c9f472cba86c274762d4cbeb85647169c8ea56156683e2351d7323e1f64d747cce39c36faebde46934868d2c4673e10790595e7cdea103cec18de03cdacef789adf399ee28205147f613957d4c1e3a8f9ae58abe95a993c080519ae8a07d086f0ff3e595)
(br 139
(pk 9 34 0x4606bd946ebba35c524af464e7165b1fb68efbe2b72e0be7a7b3d494ae2b8b4299e6b5e941febd8c6751712d8aff67ae10bdcbebd6afb20b4f6ee613b83e0dfcd24041eec784d6a29ec0f17685371511f5fcf3b50b55f08d25ad363275e7e4d0cbbbed492b92e320d3af631ddadab468fdc5321fc5782b88cfd631daf4c87f269bd71ad9978c91956a514e7b165da213c4d8beb5ea2947ee246f9df8f8ebe99c42e96ee2a5dcd05d74e41f398e76acf06a323f3a09a23d6bc26cf18e8a6df72be18fe03e7371c25b1c9cc2b15fee94f6cf2b528ce26c4717759a8661151cb58eca874de763b83e471db5647dfd44de9923f1645a34684d3f1d7106f38a71f23fb52a1e5139a55ce361fb3c1e151d4aa3ee7ca611879f6bac5f6fdf6e23b06a8a34eea62b52a18547e928b74b352c2e2689)
(pk 9 29 0x1ecf2c486de35e52cfcd265643b3be30d9c809dcb39d84d4f65c3b57c85ef2224b8d877ab2b92a346fb3490772a92feacdf6a24a866fcb8deee06ca8d8f458475f4503eba2bc957d44e4e6b53dd8f09c2459175e592c979e87641bcb28c6f25eed99623fc692bbd9660d8f511fc1f86598688dacbd8d886516349b707ca86cfe57459622a3509616a27f3b1df291c279dc474bdb340f037f4967b2ed75145914493f9341e8fb2ed70f9ee169d46835b7818548a1f51c859b7be55c4b375ab09a35dcdd2320c3603e23a5d421db24162df645b32f795479ce708e1e6b03efe4d4975ee56b28d59c6bca3b0c960f436fd45f69217536512591b74f4759b2c45a6b654907ad70315ade714f392eff46b032b514cb6a2d1f733f01e35dd23a8ac88d66992b024509459f88f5c46b125635f708e9c923e7476570357cee1b6125df)))
(br 165
(br 139
(br 179
(br 89
(pk 8 23 0x25a919aafbd9a5ddd28faa3f716283e62c9338ae964baa33d7f84d8f206aa96c519b341f2f26d732e954c6bbd6af6994dd69253f35355a296f4d058b19178e984da5863369aa8f206b34683e3f495350fe41792fd8c7e333a53139f686c566c976adf2aadfb35448e1b1fa98ecac17314cc36aa92763cc9769bfc6b60abd25c36a4525367d8b9755c179582ed37f237fd559b1788a4e81bcb92138f25b770c5dade9498aae732da6df64b42a2d38c365b66b4d9fabd03ed597766d8d1b65bb8e4a6c8edf51e7)
(br 121
(pk 7 21 0x4bcb3b52adcbf11779341613bacc53c16c50322220ab766a35de5c164b81b18ae53bf745274f9cd8522facd4ee91aae6b1addd8456ea4752ecdb6e31d7adfe0e6cd889ac0c76eaf19dcdb8a634038476d592f15bfc6125cd61b97f751962a8b1b36c1095c452cfa2d6acd6f93f)
(pk 9 30 0xbb661cf159a88152fa8f1f56776a8af1a73dc64f3d88c5598eb82c3774d6476ff517bc5cab9b18c3e1a5dc631dcc6a3eea528f6fb7ae707c333b557d9df08f23158d1923accf7198301a5c09c2e634abfaf3ba09d5d160dddc061f1755d28d79b1b7d5975165f8c42efb6ac7d06acb9c92b353d84e348cf1aab2c5709ed6b37f4aeadcc13de5b69d63b333a91ec5c2e2cd86dbfc170be5cfd4ad9b3dc2b2b4faeb390307cc5df6ac8ca52db34a6a562bca9be92b965d5692f9c13c5b34bc87da233b8b19dc955d3946b083e975408476b514440695616e71b7b31d8f2e30c6d70584efb51e4f5d8fa34a34b3f7928eb344a6221f5bc95ce08ece4750a3707cf058474db83ee7633eddeeb7d55bfd9b26c8d7bc3b1747cc6df12ad8efc554bb2a4b4b9441f86cdd314cf04466344796c8d4baccf79647ba3a720beff35b363c8ad86255da9a34634ba54636b23832584dd33b2e9ec788df36ef62536394aa344da9a5d5521e4e5295533413583791d3dce40ee9ce3eb56af544d7f6cd86c8d7f40cf6233a8f0d9cb36b36ff047bdc09755bbad1aa2474aabd06f27b144474e47966dbfc365a1ec4094d8e63410626dce3cc3553f)))
(br 173
(br 77
(pk 9 23 0x3ca22062b8a95be2392868e9bbc45775e5c4b4df31287c1726d44b0b03ba94ba8ef91fbd662d11c69ab407fd15aeba694c3e045705d1d4c1f1a4c6a2de0b9ccae0bfdc6834dd80656736d5344a1f7cb8a89981b1c5ba76e729bec274ac760d4589b036d05b444166c0c5c8e416dfe331e5dcc100cb140c6945b2ef907cb67bb36535ec3da2247df01f391aae608ee54ba738ce541a976ac171ef95bd9769a32c52eef9cf1a6ff7a09c5824b8344dd99e637e1f03fcea3195a89ea3def02799041abd85bcdaceb747c0fbb9f6e711918cac31e9695aefcef22b0bbe57756f253db11fb32d98cf51f43da326f6ed7b1a52b97278d1173c688de40e14db1929ab5cb8b5b67e9cc1bbdc18f43e79caa5222e95d3990a23c1a6dcf1a55192cf14cba54b77b168cdab4adceae53585a9aa2e93b5351e11e310baf64d46e4ad661ec3e06537b98334d1045dbb4a534a6d9ab85eb2efb02304698d458ae66628d34451c52b9d85bba3b019533cb)
(pk 9 34 0x5dfdb6bbd71b4df3be4573ea2c691b109c664d58a2ba57bc97318b475c7a1b5dd8a255796253b9b112e7835164d4660d2a47255cf1a182ee0fc90af2ab306a4ef9278a88ae15ccdbdf22e3b128973c766415bd77458829de234d5c63bd7a46a3bb6cfa4b4b92b2d4657b7bca3e3544cb9d8db92bb32518bdf61649df135250f8aeb64b3491c168b96c469dc6516473b82f44696f83f8a6296dbd9503ec692e4ab9356f98ae3d4a253483ea247cf147c4566c5e7235be4a0ee85d7731b565b7bc5bc4691de59cd16bb0c5772ef96fc774be71d63cb79dcb67d2589c775d6fcb6e7b5166bbc4e67637d10e7ce1f4698b2b544643b3edd6f92badfd2787b5ecab5e8d206e96deaae2dfdf98a19c95bd825d0f957e40c2e95a63051a0d3ac62d6e94ee5684e958c65a629a463df02d3ebac2745bfae09fad6b88ce0677a631ed0569587cbb1a636e8967d432bda8f759d8bfa4f6d2e9a566df304670698aeea689bf78ee95a9fc8aedf169291a660fa99668e34967f22795e596a67716ac772a07d8b54952561f6ff381))
(br 185
(pk 8 21 0x1f534521e5258eeceb2d24936169d9cd2b0a58c77661698c3409d25bc5f6691f1b398f2ee09d1aa54d62a8b2eeb71148fa8ca8bde028bdd8968f15d46561be56a613be5973bb896cec4a1f0ed241f2d2d5cee8ee0d8e2a6ef3cef31acc5a3b06cf2516d98d4d7677cad6a8d39be41faa4f45a39b549399f8baaa958f2c52db2ea6dd8952b65d4d1da8f59b5613ab8a5ac7e8b95036e47e52060fa8f38bb2a4d5975107c2e774692a3ee733)
(pk 9 31 0x53256b547abd23b88419f30b64b891d479f61f2ed7ea46f4696c9aa8f57095b7cdd7df5547bb347e5f86c456fe8bf8f9e65a332b5df73c2710c86fe6d697edb2a16d56ed1a476697e5d93656baddf4272987c54291fe787fe664e4a257b1516fbaccd2fe491ed471ebe9a5d96cd6032a68353ea5f856aabd9ec571a3ee2a2476fa8f07f9c52bda58342762f5ae8be6826f7f5bd23a3c629bdb3ce975cb3d041a3ed48d8fd67761fae8a87d67bde6793d469d79aebdc7a7bc5d973a48eb6b3f3082af762ecfd2c3db56630aaccaf193ac4833dde6dbe0fbf82fdecc63dfed751e307d822edb5fd9e72d59b7535a99be4ad15ccf6fddf3831113686c1823f3d24f3cd55057d65fa79c982a681298965894cbf58366d6a3cb6c31d8922086c5b4a03175157a3e8de96fed356e03138b606deabd7c83436dbef33f8b1415ab1f5abb9cc009fc8e1b5d5efde19f360f8540fad9bc17fa786def095d91f9c7fa636fbe27bb88ee4df574906a2aae32b))))
(br 135
(br 114
(pk 9 29 0x67583e03c2177f4449a849bff2966c66099a4691c954df24d567e6e29ed14cb0ceb7203e470b93544578cdf319ac0e3260b284bf879cc8fb0d53360f61093991454279fcdbfbce60f37a2239cac2435d83f3d565637d9b6ac0b2a5642af4e62d115bcca6f21459165b1518e9bd12baab8ee967051a4abab3e6348d06631bd1bd24b11b98d2d5fb712eaac5be4203e5bf974e694062eae0e92bc2fe9712b629356ace41f55c5b46f888ab96bd0146a584ba5795ad191acf7ddba58c37b0a0ade9cbe59e4794745cf9573295c8e6f1d7f32a111aad98208bca0b2b46a9a32172366cae9658de33b076cdabafae83ea962d363e93cdecb02d6faad63a37e1430926a8c98c9edc6471de76758ed985afe378ef28e7148a39358317518eb0a14e41e3eb2b3665b8cc137a3db14fe0637a6a6f6598c3e03ede84960669e7045a69613962ba8c6f5dbb57c9e22dec74b38f88579d373906484ff84bc61e86534b12617bdcc4553df08f95d32b3144bcb1b1012b98dd62d078df9e76391d6ad95751f07b2e86965d9db043e6f63b30698b87)
(br 186
(br 33
(pk 7 21 0xe43b096503eaaf60e18e145b05be6b66c60835997b5137ba43e175acce6464d4f7b911c3e03770955451820e7bf2b0c7c3b03a3c4a174f09ebbca4baa3b2efa47b14ad1c0fb7a9b365dc29714790c3ea97b4ad7794e93b1c2dfca24f4448d1f22fbc6b2bdaabda6a37bd882ee63fb97090bbecd8aa8dc99698d6df064582e954c771a3790a228d2522a9d9eff)
(br 63
(pk 9 24 0xa776770ba5625ced5c6937982bae73ba586982962889053b07a301fc14f2ce3e074b2bb9c84fe2083d7597278e79747099b379cee61f08a8d769592e2307be30417bb1a231143bc107909cd28cf6f5c69583ec57ca34948b546f0784b9d1f358bfc0fe11dd1f23ae3394ad6af30173aec76e3d62d539e57f51a63d4b38b092a827f2112f2b2b88ebe37d9b9c4ad2e9e5362a38c277455559b2b9d2beb32abf1f03dd88a238706650f1edf2a34de3b036080f0eca0fb140caeb34f64f211fae68f92eec7ecac4f8d25cf0ce778b12b141f65304470c5d058de6b444c6df1decc1f5ed6aafaec050cfe8d7c8ec2e1de9832ef387684f973819140fdece7c2426081f0d38495fc24b11d9ef398c51f532361ba29c162e59aff35fe73dec2701aa093b0ce2e1dac48e35bfa2c47423ba503dcf2eff)
(pk 9 35 0x477f519ef3b8797b4a5891f7f39b7d5f25dd88f3603ee76f250793c272a92e52a9da8abedfc27cd99660cd590511f0bbd3258ee3434825fae2723b79a3e310ef141e1c33c58c21c042469512b5160fae909fc943fdd8b98406656076101efa07614f47d5f3982b7cabe733ea9590aec766b4f1982a282808d20f98bc5168c470c0ea3ce0bab896347f075320b76afa3e35f38961a3461e716b98e6af2e3239a5714f6779f5056fd03e63d16bcd479cb15d625dfe65472cc47af58a8c37a5cd8471f5d8b30979097732830c2971683ddd065d231213290cac6f611704d7cb3bb0d62ecdb3ce5f25d777587b3993553711cc346b6333ea90accec4607e503861d92b0fa2ce51f233283eeebb59b36f90361e71dd457b47d9ebb2cc192e7307848ecdf25d8a72472b20a6fa0b116f6af5195d84d30e5dc6a35)))
(pk 9 30 0x1c99c3f1cf06b2b7f996aa8f0ef155e4dfe9e7f29831ea19cf79dc165cacbc6e21e28cb114393c5c95b143bca828d76a0d0bb56473faf6df0307588c2aa27e5537f65673f13bed34241fe64b8d03f0c0f43d3625cac1e4f469fdcff62187af8ab2b570b101fe71de52bb7c0fc154656511707432af146ad265423941529bfe3e612588439ad5e6ec9e29b82f921758105f88f50f8c4629bca28e07bbef35a22230219f0cac1db30618af6a24aeccd61707ebd256a26b091f2dc5fc0739467f27b0ad40e1ecf07f7c61bc642310a8fe17857583e3ae2d6a50191c312c7c7aa19ad1f257c79c9606175dd7c0569f143731cdd26f1a5bd189fcc106b09085d5cb58d8c8ca9682b8a34ed5f4347c1c4e1d92a1bdee739289c8cd73764f47d841e6fa32983336f7abec28a8b0e4adfc60aec3b3a4f1821eafa3e1f519354450c0f6b11418b8ef3937a1166c3740c3e0bb157b075cdc8c4476f7c9841e9a8f3d890a195bb58183f292b31476fb39dc92a9a2c62f907a1e52bd51288dcd4c9751e0f6fa18eacd5476e7218d63)))
(br 163
(pk 9 31 0x56fcabecbed37ee4f7d7ae2473994d5ebb87253e65ad79ac4c2facdbe637c38dbecc107c0e7d2103f940f81b2a91f3beae2ba9834f20dd255e95a474685d7b7179948a202934ca20f37e5b926334dc16be3ea77568a7f3c4a28e3b9f44d5494c4d76f98e34d6b8a29ed1736e7863a72cdaafab731bdb94b147d4b49305f2ebb8ccf150e57d2d5c174b3c9092dcc57368701290abdb982e2fb4a2f6773c83e514dfdedca42a019af9087f081f03b18fe54df8dbbe7d57186cb685217dbac6ffd9e40e2e0bc6a547db7fcd2bfa49d744f6edf42bedef2126c0e7e6b03a59f5c4df615275abe8cdf7581035255eec33879da569186ccb76857bcee3f079adc46f75ab96226c1ea9c4cacdb141eeb2c41ce48ea82b5d83359df516569f51b17d962ca7e0d18cbc631cab29fc36425b6fcb16352ecd89bdfb9667ef8961eeb77d297f48c848eaafb06a7b3eb1a4adc6f90de8d31935359c83c36072aae657715f5619f775e45b123bb3c9bcaa0eefa0fb30b57af9a21f9dcf50f95e4b55773e7)
(br 141
(br 119
(pk 9 30 0x22dbf4dc4a524852c3d8fade9695a8d962633fb7c0d31a5c7d769822a8df05a592a49b50bceecca6ffca33083388a396edbf7b1adc2c5712d27261df0327a9a9efde6f8b10daf475a557125573def1da7b06919d0eb0af7e589fc3aeba3765257036f877ef2d86a551db7c4e30e7a594ca8cb9e579630684ef79f3be8b4b5f8c6c53056acda0a8b2c47d4f4f73974849497e3b3f908e86dc5ccfd0435fd5353def84ede9c8fae2eb2783ce095c2a52aaca60b3c750c257b0dbb994fe060d553f2f1817bf2f7d54b1353b71655a9698c034353ad6be48595c8c6ad38f058debd99f541eeb4b2a86919b69e63a23dfad6798c8c77b4238341e4744c70c6d876b1a2722719baa7e513937c9030fdb61d86ba4aebb492103df958fa96c2af357ab8c652d33ef191c0f0d230377cc1288db14cf72382ea9f98d2e560795eefaab1462963b30505b5177bfa6c0f0d91b7ce6bb304c696c5da2d22db15f24bd5304694b95336863b4f4de3a1d7227ef92b46c25ec762ad37ab03e7)
(pk 8 29 0x959cf0ce746535ef2a4bba0a5e39519de7978a7a713b39c562bdcb440db9f2a78d265f971e81fbf316983f0fbb359954a3524946f3e8ca1e25f093c5eb8f5669e836764a53ef111c24abb27be55c0f8663aa157fab5e0f3f9c8493559e7a3495be6b2c42e060f484ae92461a7381b2f584f436f5f69ef380cfeca0f16cac874d24947fa28b21b692a15d64f094959ba52aaa57033fa9056a916a33b119b688d8766f73aa9c2cb615015bd01c327fbb39d970cb194cda8f1533b83ecb94a2c0fe11bd3d8a5aa575d516876e70d2ac92c4fe06466b319d))
(br 171
(pk 8 33 0x4acea141e96ce6dfe536f3a99dd195995dc42baecdb82cb6ff0cede3858681f8c976ca1edf29f12d8b70908741f1046765ce7c546511536acfedf9530d7c2e8d183243a609bf338080ddadea5a9ac529bd709844e3099eecdfe5cf95716db6829f69b6c625b3d42a0f5341e8354f6138e9086d3d2b9cd97e25df3984abcf2a06ebee438e0b7e19c7a0db7a93b5ed7453bb3f0571f217fa064f)
(br 99
(pk 8 31 0x6c6218dd37a9a9a6a676adbe766337f15fd031e4f24b10ef7a23616f56a1b213fc594528a6837a7be60928c1daf31a41e96c5cd9be53f90ee565d0658a5a5c18d18c4f276dba4addf6120b4719a95efa3e151d07b0a2cf7cb49b337ac2c5212398a76bbe27bdbe062482b16a87058ef9bf475db0905b6c2a3b2b0318ebd21657daf66b557146a23ce3561dc40d1a4a0792ae4ac0e8dcc5c61c510f057d9adc4db81929ea6dbf98207ba4773a56bdb2bac2a8f8e83d55dc510f86433f87c2e6d3df19328dccb8566e93fb6f7f80fa349393f)
(br 83
(pk 8 29 0x5157dbe734b278df5b510918a59bfb47e62c646c43c3ab115c67150c78a9e6fa5c15139f2cddece601fbefab151c38b754ab2b2b03ddd113583e6d12f68d3442ebb1b65ac49e3a738edf68b2b5d66090a226b6f37db6e92d481ddd9472e64b572565263e271445ab9516c3e01f2ff6d9754633f03c18936da725213acc2cb67623f1d9af7c1f1d6ff55b3462da512abf1f03)
(br 67
(pk 8 33 0xd23f6acdbd5af1db145f2526cb6dbdf4f6726d8f8772a04f5f9651ff612ccea4e9566b8a3a66db48f3fb36c2953a236d730e92b879c0cedf0ee76ad5e5b51ba46f4f7d882888b6d623bbb0a8b8819fd9656071cee0efa56fb2fdd2723a07a65b6d8bf76039ac8ec54ab2ab7222b16d66d19fdbfcdee3d612c9398eb895bd15373b291ca4de1360c60bbc9766889ad1afb6301df6673b9eae26365c54df87c7e2ec93b9189e9215935095d91ba577690a95b6498f81d0a35c52adfea3c491bb97d83ffd01d253d6bcfe0f55f738563eb84e48cd68d07d112d018b606e51a9259e13b83f7b12b0e6f36dd7394becc62083f5416236ed65264e8cf62df239d98d666f5ed55bfdceaf27f7f49e8f81c3)
(pk 9 37 0x1a47a30c6c2db136f7b040f6cda6bb517bdce424f3f6f58a3fa6a126d08e7ea25765d249b3de423b6362d98cdd32c4b3737b2f18b88e7f65d455eaf65797f4059b5d85475845f23b36d9beb10ba4b7ac54b5b11a49fd49dc6160b98c794943887943e65dfe8d01c8c588fdc9ad1a077fa6c2c52b8b39587dc4545bf968c99a5fee25725d9a3235bff14fe6d6b256b6df3b00fbe959cd347182889ad1a570a93c487e1f87decc2289f9ad66c2609cd19769e3a8fc903863451ae2952bf38dfb14d72ddc58a511c9ecf557abda541e7fa603e9c7cc10ab09cdd63a7765250b87c9588e5b8a352a7311e52543e468abfae70fdfc3f4f47d7b2587740eb05766ff095dab7d96dbe7652889bf32c455ea55196acb6df6131b368c4626d24ae7739304759b6b5eebe078c6015f870366a3d9afd05718d8ba5ab21b5aea8a2df67e4aa1536d84d83e728b51dfe07528d29a56109b77df62a4a585595d63aaf982de37ae0919bcc9c8efb6d949ad0cc754c2589bdab18e983)))))))))
(br 133
(pk 0 0 0x0)
(br 163
(br 143
(br 141
(pk 8 24 0x542aee3eae357a957bea9b75c0df1e70314d99aa6e592e347bf9fa44b4452e655a671170ac00ac81abd0ae14b3fd527292d2f9216be14ab69ef9eb9e2c77b5d17d63790cf3879ae289298dfd5bf4a1459f4f392dde4b5739f1462f3f114b6d2c089508d7e78d0058e48e95267ff463fb4e31d29acb25b599e06972c442fb779678b647bfeca4eb17f7aeec37a973a9852c6468135a71a48cf7673bba3)
(br 173
(br 140
(pk 7 28 0x598fa5d9b7e779bfaabc7e6b51a55b98ce94b65c8d0a4d55df27c8192cdae9c602dff3267acd7a237fa1eb8c5ee55c895b20cb12377c63472af17d9552c990eee5c7ab0b8dde66897b57a5773)
(pk 9 26 0xd69ad293d43ded99a4a582a6b54af797723c0f5f298303a554dfc0f6619aafd932e27aacca5f744188ceb395cad0e0759eba5464e0cd752462fb3f7d4c7b6b8f66656b6ce682aa966a4b6588950e17f7c6294316faab2ec517e880642fbd45c8f7495cce5833a6b32c52d46be12ac8cdbfca40c5f67efaa8a76cafcb7705f67efc900ccf7e0cc1abe1ec7f97f63d5d23119c9788e354a4fe92afacd836a4a8db85713d4e96d9ebb49f57d86e2f948b59718da94fe40ee48c2f164285ebea2d264ce15bb047bec6649df71422b42b0ba2c07b92c7b6bdad78679e67a2c1ed511a9be5492b76074236dd8ce5877b20c094c7f29c28567ccac58fe8e42dd8ee94294a734253d7468a452db81f14e96f2220564b31a295735a7f43cf191a0c8e0929077f1feec84cc7f1eff952772d90ac95ecc2dedaec4da4819f517d9e3f96baecf4a0faff2a01d9a2fe495294249589b494cc4b1a1350e5a4ae93c77c59b3c39cd1a92424a1299dc667cb36c5c17710352cb8a6668e3d48ffc8bd2d2470ae2c445dce6db464f53fa5accc6aeadf3))
(br 181
(pk 8 25 0x6b3145b6b15a579eab56b8d06938bd6d20f4c622eef9ea8d7b45dcb0eb1079ce6bb325614840bfda0a4a541cafaa8c90adaa692e68d1a0f38d05629e32ab180e58bec4d80ac9ada08369531b6bad6754e734882d5d1a9e39642985af1c2edcf2ed9396662de91cbbd71cf348d5f0d92e5892c1d9ad78b2507becd65b493de8b0db2e0f73909ac8e92cde20c7101fbcfafebe46bda576b92f9c06fb538d3fa0286654e229a563e4716bb36f9cc61dbc19832da2c5d166f0757ab8dab7d91f3a8809acb6074a077303d37c8e68b56894ad53772ed2cee9e96cafaa39dac3ca637cbaf8398733da458b81daf25b7)
(pk 9 30 0x749626d2ecbb1bf4a7a770ba541c51bbf799bf60de3e8d67bf829f7aaeb930b6d47d6172c2ecd57c952a92378b0d72d248562edbad9ede490857f96fb5abfa9273079dcad551b962db95525a0954cd971df8894bd8dd67be45b7ece748eeb62a75abceb2ba32c98d9e64eaa0ee3ce1998c2f993fbc1c336f2c407d70795e373b82d1ba9358c9c95bc62be2d73ef1c29dd49d8aca718b59e470debabcad23508ad23e2f92f1f399e1b0f026e159e5242fb2366b8abc5f291e3bb9ca6ce1b8634ab319aceb2e77990b59ae2fdaf0ce5884db91fb51a1b712673c4ef9c49495169decfc62d4d6956625da4babe6d776ad1ae73a42439cf2ab673b9833e9171bd672c0d7d2772bc985be593b1ac84da9716784c9060941ed46ace46cb515512a17c92c6b297f559249535699adaee3f88c394ef9b65596eb2b79c8b1701c0f69aed6161b7f7599edaa4523716e54668d1fc5cee3f9178b2c49bb4b42b141893bed64cf392caf305ef492ec3daa3e41bde33076faaa71a8f18f81))))
(br 119
(br 140
(pk 7 23 0x7de96d9eeeb16b5b7677a148d32af53d976c238c2977d39e5296cd31abd56e58ad88d767f0347c8e58eb954562cd9e5e7e4b5735c657a0d09013a4250a1b9cad9326630bebf2557ad1135df1656732ee2b1eb1a3fab)
(br 135
(pk 9 29 0xda2d567ef0357337905db0aefaa2eb2540b88196263a6c54c9080658cdfbe2caed7749dc02e6336e72e1cc0e6a318cde2569fbebe37a558a573271cebb6ece669d6045a385ab48494f559ca6e50cad5b6cbabc37a557d440642ed7bd64de7ebcc2b732545c35cbfdcd5cef8f8629ef6df6b966badd79d7b6a3f9b18ed4a7d35b846518307a11e59ff4daf54a87b1b7de7b92e59ebb6e14d78f9290b177cf7b3ce63df5dfcb3bfaeb6d4b393f85eecaf8a9ae24165a6f3732a4e6f1a51609963e93371d162a557625519c52937dbd78c85b2ca4a8e0a3297b433a936e78c1889659f78cbb0d37e95c54e31187b64e6283d89adc338a9b5194af11181cd956f27c8f6c62bd651ecf7a93b79b6b735d352d55a4ae28de1a5963719e3232de849cb7ed5a22c530472a4c637bdf166befaedb7a628bfbb59e6f1a42e6addeb51f4a35ebcc63735270ab152abb7f2b85efdeaf59e2e77238df645a65854b32a39ab98bbe1be8a0ade85dbf0ad32f655ffd776943416f9b73059ebb0a97bcdacb7a8cbe48b1e9d8b15c16465bcdf0d278ce60699fd2c190e1)
(pk 9 29 0x36dc15a9338404e9235d882a30259e130bd446622c58d2b160f35675fbf2d272bb79b2e8ca7b2bb6a54b65783e3e37832f6c52394962a2b207ba602e28b5af4a94deadfe6c850567e882d5acba2f682d2b47ecd0ae9f9969002addb6bcb61bf924cf6b395c6fe98c68cc5233e77ebded0d8feab6d79e64767316d4341b357770561bd2a6ff144327be6c0d32565d4527695e3e0a76784af03da316f597669bf920382962498b336ad0d885994ab35b69ad7c59378e083c25790cbe5186d24c63f6687aecc518c3c1ebcd5f7f5240bbea93b2e4d56a3821e3491c95e6c50bd06efc995275a83dbd1a48eb8c958af326ba6ca67d2be7ad7a59a903c694957dbf090507ca9e6937637ee0aecdf868afafb1ecd063f7f1dc526f445195ecb6536303628efb784639500cf6578fe42816f40e3e575da486db737acd0e0b7b1e0df203af80eca487041b2710ab53183fe966ae37aef14b388f0a1a57ddc06c78aff31b6c7edb8db89a95c95ddb6920f629458ade45868a546192883dbd490379ba4a2e0d7f08c68c771bd7df309bd61bb0680b8a55098517d66115)))
(br 113
(pk 9 29 0xbfcfe614b52cf629552e00a91b22cb44b53ae42f82af8790d17c1ded8f5d22d758fa8b3c9cff43c92dfd74a93faf76acc547210ab6d8c45d50abb95f516ad164762818befe83519463e0f1df34633fb58c6962ff1bfe593571e9821c808df77a47a3ee0bbd88e892c5caf4d2614b88c065ac6b15f558d48615273390f615a68e12f2cc14f5670695e732398c09dab3948becd4a98c0b56fe25e139935319551854736b211ce3e7f0692ff206e28f9aa83262b68c6afc441acd2bd3daf67bdb71cb59aee63ddefe922204fe32f555ec7c55c26b1a51ca62a7dabe57ace027f290ab34d647b577336debde3e833311c1e633f1bf527a984eef70cf341aa275c7d3d23e041e6101b340bfa8c527eb557c3e2a99a3e951f9bc05765dad85df20f03e20b62debdda2cdf45bcf00cbdf2c2a865cb5dfd6d8f21592dea47e645be26c45523eee7b069bbb507ea92a24db07d5e91ccc6b07dccaa1a4266fedd2d363f1ef966b0f354e60dbd5bb5b0b7771f1983e1344c56106bfa4723e1e330d98d2b7185a7fad367a85661b5770e733ab03e7)
(br 173
(br 77
(pk 8 34 0x6d4aeef34680d17b24193dc2a6f2bad4e6889b47b6799b561fa940cf77c96ce61ecdf7b1f5bf57cfb25a626c9a90acc5d8624a9e3469fa13b4ccfb3c89a8f2e91981c5916b24a635162accad3b9cf6c57c66db2d9fbef47d9736d5a04a6f72bcb28928027996e3d30548532d051f4df48d5f25b2387b216ad4d663cca84aa897f9ef76d72b9dce6d5b8f4c17f48e53ce3ed287b7cabd51593b92bce1f079ded448e5fe0cc2cb6520f9b76fc05c7a944d83d26ab359df0f7bb6d5277591c1f254ab7d643c0fc9)
(pk 8 32 0xb2ab64eb95398566dc2adfb5cb22e59f6e05d4fcd301ead8a5707b0b92eeb7caac69640c59062eb12980c5c341779bb28d7df58c538cebf967b6ceb02066dc9717f95e591a068ba3908042edb0f999dd6612a4bf7acfcda6eed7195d5e898587cf7fcb5cb61d72ef60c1e37869cdab2392ce684abc4efce38b6f9c97596fd4d1652633afecdb83e8d212c42e37b6c1f7583db54d2a5796773c82e0da21196f5bf1f517ef056c1337d82933f783c2a727b96eec0297b65de5cbb29e26b9d6675e83cf1573aecc0ce2cbaed441eaa4731a0afb46566bd9ee8b0d7b707c6f42774a716b9089b3b9483649765953512c55eb7e8c98dab39213b85ccebe01a54a9083d6629b2e7df))
(pk 8 27 0x86edc40f2ab548f3bb68b46f8b59cb25ac90a55349258f27e4a9bd454db525162de273b0477af896771bcd1664ae237d22579c3e2a92b2ce60d712b9167d02668c4abb39f395c95b45a73c580b56772ed632cbb4625b22cc3db516527e4739f881f4d244af387c3f2bd7cd705c57b79b40a595c8be76fc96958f976e16efa53464a87cad1691a2a0bd7facee53210bf115ae97333067384b5256963ce4b4aa692067387d188cdf5f6d856b7835ce032c5469dcb13925cc9ccdb73fa8b19b343352758dabea2923f73bf92c1e0f890665707a55194ad47e31810dacb9cf37fdf)))))
(br 164
(br 134
(pk 8 27 0x7c92e39f7a326dd763a63936af5f71480e5a64376a9a5113efbccdf8537be4d81f76150e31919be1d49c1ab35d81c2eb24ab967ec20bbef78795359669374664b86289181a9a9435ed74d672ee4aa581fbf6d7dc03246be14f5ed74af35d516c5cd71b1f861aafb81e2c97762ef0c92493cfc52c32a064593ddd723cc05469efe39ee6f878f53dd2c036be18952979a7a86fba8bded5d5073316c5c773c1f65)
(br 145
(br 171
(pk 8 28 0x1b45d4d5f64257a69b18dd4e34ad597ba229b32ea155c37ddbecfd65c625f95d673d1b78d2ecaea694cf90a9f5995e9ea9ada7ee2bb9c736b826142a9a0f97c341c73820f58af907dab512bce50a8d59d3d4b90a8cbdeba214294b7bec972ec6a8d927ac24a66798d80d4bccbf2bc625b74b1495b2a2fb2b80528cf1c8472364b8be9f59f1369ee4652b843c2ec5b696dab034dbf7d90a7d249700b7a8acdd2a4e0fc717c6826fa762f36d74a93acb566f2ee78d4805bf59d25456643c4367e00cfe46b7b147f5b4f69e97e42abcbddc6593f30c448d2bc6c4fff38e61027bba41f95290db56a29fe72e9d03fe9c78612e10d)
(pk 9 32 0xa603337847ee48c832fdbd629b52e578a7e5e68c4b24f50e53dfe0fd869bee6825f89b7d94a4d9315ab35abd7daca112ab965fcb292136469c63f0e017f1eadfea2b2a57b2ecf5efbb0fc0c2ccfd19ef5dc537d32157e8d2b81e4bec953d6ff0f038d85312e0c397e0392b5e8d65f257213fbed8c7f0b34fde4b870391a50d88c08fcdab2513fba5d571ef46a42795fb4067a1f4aeb28442817d95c4a42316f4ae8caf14d907923f92aa544aeb3077d8fc0697210da4fce398494f52d2cbbed1a3d89676c92c8dca4f3d806bd3913d879925c3657264ff5c0e4a515d465bf4149e3b8d16d7faecd7fa52bc7e259207d7a662cf4aebdace1a31948a6256f137e657a88fc1b245f29dec3707cf8b24ab6a340eb785b61bd988d95ba021b1f98f113588e894b8a7b2fdf657b560d4fb5f9c950159250f83f9ca97bdf762be4aebb4f8351b841c0c0f66a2e26614c0fbbc29c61b1869a7183278fc0f1ba8f256d95e1dd794f5df65f8cc1f4fa7a74064f83f743f878cd8ee30c92a8405ceefa56c3))
(br 143
(br 173
(pk 9 29 0x92a2199fddacb8ceee51b8c11f4c318b2cc29b8b99063321c6dbcf2d2af42e5992c5398b078bd7d929dd971c5dd5c079909ccc4a7717aa233397d99713dd0e7e46765d5e8bd7da8209deb4d29966f79281b56e2de85c2b6d3f90b5d4ca899cf4933eedd92ddb5a31445b6957c8ded912c95db79bd730197f85ce2b6adcf7c6976b34b997632ee58977e393886edbd6ad666f6555c8b0e388fdbda5331c72eee379a09c5fd334583acd775439ba73d162f9c77aa645fbcb66dadd327103775d9117c67f216fc1c2e66a43eb765def42e772b5ad6d82e064fd531896ccfe61ae6694eeda25a63ce55b42b2c2cbd0ddadbb12f6894ee17bb5ab0ba37cd45766d99cb89677cbb56a21717dd3b634dc955338110c88eea56ad66068d4b7bdf2173b15119d173e6f451f2c6d950659aae4b3ae595b26a1b10326a1cef0d779c283e5462cf3bc8ddb972aefc95425552d5867ab5327d5d277bcd5ea93ed737d92d66ee599fe7c4b3999a23bacf1e7)
(br 140
(pk 7 33 0x5dd52bbec5f465a6d74840c9766e83e179777d5918acef3217bc5f430784797f2b9e4281936dcdab2bc371c92a720cb13190b7571b7e03576d2427276acaa5b964b7357afb4f3bc4ac3e90cf7bd9795b36d4b3780bf8cb89ecadb36d2e4fe5d6fc1eda8d979e730dd5b80bedab3f21e3ca4733e67d132fc532466b)
(pk 9 27 0xc694ee888e61bd93783c3feb86505aea24ac2a6525b49903fbce9f31cf6d7acf4a94d2bcc8415f12b8aefaa2dbd7d9664aee530f16c5ca3d70ca6d692459f68b09db532c5baeb8d3cc95cf75e9909db516a2e3970b79e0e8d492575a71a93b91e97553c28a7a868b6d39e43aad765c5b12b9ddfd32da43257276bb999f1a6b63d3de7b66d2562d3271db724281dcc5f2bdc42e63236589f671fd4bac4aeefba89ac8c777c94a552cc9caf3bc5f6b91baea9bccc1412bacee4975373d4c2a96579b73f8e421430a97edfbec1ecbe79fa4a595ef5511eaa554b30a0e6b230ddd7761bdb72eb8d8a952bd8b7cd51beec6dba520f646de596418defe2569c647deceb442ddad895bbe92ed16d727b2efe94aa95f24f7c30b94d650d973f0cc9576e2ba59379fb5d3c686174921bfd11bd0a2bbeeec66172ec64b0b86971b9e2f911463bb581)))
(pk 9 25 0x3789377e67b8ea9a8b3b115c8de7177cee4672cb3771dd2df6bb46d501eac7f4aa66e9da0681b7b74aa815ffc72e4d556eab92e199f45edf6ae5bbb0cc7d74834977bdee3f831d4a16777d639395cad6b4fd1896dd28b537ccce32ff6997987c4a12ed777c8e8ee7ba6474cf4cdac57b7748ea4a2c2e11e3ea329919dad5ed71abd1feee8976a6829ee3a26cb6baaa7257af35ed4c95cd47284f5eb76853bb9d9431557da35242ee90a419f8e6648672c50db0587fb624a919a1b6e7d81a4bc174bb8de4a1b492de6cbbe73a25435a40f3bed1dc4b0aa5ad46a485d38dd374aa74a67ec7a5877ba661d8b14dd97467f303e99516ad552c1e29a6e50b6fe5737976752cad8655329ce5f391a1f69aed165db2f32430f2eccdb4cbce0d3c36f1aad5a3524e7ca3b87d4c7d1fde771a2215dfecda2ea68cbf3ed2e919c778b36ce9ad6dbb36e670e78ee27))))
(br 145
(br 173
(pk 9 27 0x132a788eae87b7ddb4808718a6df74d76425ed292e8d0a57b3cc859e2fbf83e3be47d4f9634b9760ac3d918ce85da67a89b21ebd6a5a4975957e8f14fdc929a85b309513832cd301ad27ca9f9869b4b91877beec8677fbed9ee495250779872a405c40ff34c97332c9bc943b76791335f010ced4a76649ba5a51a42fb2563d9fae0522756b5c631758db662d6e976fc4cb1a304fc61474f50e4a15e82b13e9b3d474388eec447c5bf2f974b319e65bf71ebcaf71edfe251e826f136635d23297dd8fb2dfe934c6ffb0c73ddc09f4d8bd5a8ce37e15873d58f07b56949c951bb82f8ce7a8725591d57cdee41ecf2fb01ee85f3b7619905acc7971f32675c33428ca359e1a0859231a6fe4f1e5bf37925dcb4925187fa60c9706a367c59caa349ea2e92357afb4c8353ed73a5dc79e7)
(pk 9 37 0x3ee1b59d3d26ab323834f70319bde64e2fbc12bd64024fd240e38cc1a0e92f51b1e9a4b6c3765c053dd327f0e5a75cd72c87e1f89496f54e3975c10686c3f319b70dc381dfc0e07069f76013dc11e1f895b14ceb81d3c3dbecfe5a55a31cfdea013fa48ce3436992334ca3668c508928fe4250252f9068043becf7a681db44e53e25da9ca9247e0fe9d935c5da3ba1c6d0ef52b40e0284bb29a34e3330fd2a270de068c9e630dac84e33526b9b71cb4a34970da4fcb90023d8b1be58a1c8eb2b0b392b4bbe08c566e21b35bee8cd70d0ddb6fb2ea50183ed5af3d5dc66dab397dcd61b465668cbb95213fd7c1b7934cfe959f01a48e5dc3737b1cdb9adf73fb6c1beba7caf3a073cad44cbba8aec7908f6b8fdd25f88c340e11ee92fd5ba7c791fa935b56428d7dad79c6d02dfbe4b4ace029ee5f847ba4855f03535e6139c17822f8b46695738299fca409facd8a066d924a5972e71d212981ef71cf71e6ec360d713be78b3e78f2f9799ddc5d20f8f))
(br 143
(br 173
(pk 9 31 0x32ff19d4aa8e72c4294daa50f25242aaadc253e93c47cd5950a5cf2e2d0bee41c6dbd7165487b0becf6d2addcc24ade4a553e2e748568cecdabece4e6adcb131b782ff4a0c53c956357aa4953390af56fd3e2c97fc9264e6639605df3efe27bce59e9376591cb3f89cdb6df8ccb131b79c42e9f39ac9622f98d8a379298c2ecba5526ea6466fe6fc664aaf467a0c92a599f6aa4524d9d7eb5abadfcc292fb7ac5714f8cd24e5f68ca20cf46986835474b7d956e95b49765a7dc0cc696fb09d2a2e0f6ade492a341aa79dd84f97176cbc94619c5b3e043e82742d917c4ad96b99ba439b3767a8c48e347918b5ce5b663279bc5a034c01ade493238cb483dd7a4ced229e9067a623ccbacabcb982b4a392516b2e5a7ccdb3411eaa6d45ed675a993794998e61380967a4bd1b766b22e17c3ddd95b9458cdb1899aede69713dc6543396abb09d8b67544d4a51871c86bde37a98c853f2af91628dd2add44992c51ae6515a8f2729efbe7)
(br 181
(pk 6 20 0x32e51e7cb8565fb5a058f36c6ab70bee75896bcce3a6d465ce3c976543ed6e1e4ce7bcfc1f40b6d85964e89bb2ed2df206636d0e5685f4a9cfef77d7d95bae09173984e464f)
(br 169
(pk 8 25 0xaf2da414ebbb3391bb4805c9caa75bc9df577d523f3fad8a32d6b3c2e93e6555f92cf3d7992a97eeb9501d34eb00eed49ad1a2502588fc2e953c8c4a4e338f24a5a50ada52aad4fa8b56349adbf96fb95acf2162be4022e0329231aa5adcaa5d064735bac8482c4dab749e25529a6555d67f35933ab52743c8fdf701252d20df6a540d761c11e2f5323a312fde63335f6952774804b4c6a9a0329e4cad887b7c97e032da27d35df4b48f23cf5e55cc39856027273ca8f553ad5e56bccb48c49edb0c954c9adf6bbe7264e64afbcd)
(pk 8 32 0x468ade6b52c45f4c92ad76f497a419b7104db11492c545b6219e9013eada4f26d31a7bfee5279919399c5f65eec589c4b13cafcb301f8c0afa4a566f373acf5b819f4d9579b4ab45983fdd251a58be3739d00ad5ce5fab7535e66b87716d213a22929e74a7a9565c767c4ca7b9871a6528d73839bcf205679732ed295a147a69f59e6b4ace67fc91874274f0e8b8b38ccfa9c9eec976853cf070dcafbb278f24206194d232535a484e02b5cd06dc9e33cacee77ce7811d079419444274f257e312d98a6f3cfe26bc931a586e6b758e68c5faa2d404b29e11ecb8faafc6f0efea9a1e406ce495689e963f7f5974b9d2bbb31bfcdce9f4318e786e6b66bace78f))))
(br 141
(pk 8 30 0x1d1aaa59067b2716f2d2a69293cdb848f174aaa82f761cabbf7d87f53fe8b5567cb2fb598328a149fdf9bd642f2cd5a32bdb8f5f22d63d540c683bf0bbed666f595384b113d66aa361d67f39576976c25207a9c657b1edee92c4fe8d7dc55cf9228ed0d7587b2ec5d2c993a63d841ae9090f765666b1bfec0f5cda71c2e43aabb4bc163d32338775c9779b7a7d668d7bd0a735349214ab89fcd6fb4b7587419f8030a03a15d6d7aa889352c52da09f41278970ba6c740ec2fe962eb1d16a587a4be9392bc7e25e12bdae2f94966f06b7ee3d39592c41eacd558c1d369a2510e3ddd71106aa4e5a56610634578e83d9368e87a25b7a53cc9fca3a15b8b695b107e907e741cdee4e32ed25ed2fa41c053c3ae7ab7656c3)
(pk 9 29 0x1653ca62edc152297277c22ee18c9d39a990e3856c7af3fb9969188a45dd30e6b3fae93d3d952149f6635f0c6977ce2e81f52ada56b9ecb8a5bc37015d69e0bf998e14cf3a3cf3c752d8f7398fa6ecaf399dc25d17f03169f766d591c6faf4f529ad6490bc416dd8ff4c0ca7192d203cd9bdab18a67cd1a6de51ddcce99595535d8faa22d62a49c7ee598689b2d24f7598c62c289f973bb299757afbb29f6e8fe4c99fa4338ef7582493de674683020facb8551e732172f3e19f19419e985c3d8139f7a63d5b177d4f5e6e72bccc36069918b7e256739ed184d70ae23abb37a5984ee2786b52ba86615ce5dd1123b9d30b7b41491873c96cc535f1aec9871e10b2b75c93eaf0da9383d505c298e6ef085cad3330fdacc7aa7cad952eebee76d030db3c495e46f5ace5f2640bdc665d5aee3bf39e7768cbb65c5adb3dcdefb9fc03fd3f0e913c742b3586e889f5338be17e8bac8e7db5ceaf92aa95eb3760f0c6318b2a55254790b9e27)))))))))))
(br 166
(br 180
(br 140
(br 124
(pk 6 26 0x5a07a8dfffbedc0cb8f1da6c371692f0f24d4ba7687b09a47765de785a8a5d89aa0ae9762b4316ca0856534c15aae5b2eaf4ae47)
(br 111
(pk 8 22 0x557783bd1a4cdf6a81956baae6b69b2acacb498ee829959598a437cf8abb32f24acdf54d6db2c5658e7c9e4c1c8e30dc7649aac0c1e5e4738ee96788d27bf27ed09b766d0e5aaece5ff233a098f54b399499acb15945178f395a821351356dc7d2b8bfab0bef31f5567fe4cbc68a79ad8959db4db58afbd057760ef9420e556ca1fd58b43626a573b2d81a5685bd3fb7e3e8357795d5d9ad7bb8cadc16d35edd71c45b4df48adfac9cd3)
(br 119
(pk 8 25 0x1415597e3f236d5d854ff8ac1584d636d2cc3d0a0b1aceb56dcdbfe3f5dba9ff0f09a360659dae88aedfd296db68fc1e93cff8901722ac55bac31c956746d9de781adecffb6e3a7a7934bf3eabdbcd6a36f67233fe767fc7e0d50c8c26bd09bad12bffd27296da6576dab301aa02b9e5043d95e3aa6760df113ce656b30ed8d0c5076aec3155676738e0edc998b60d5a088418fec8ab392d1190b6e5c150ff7202f0b07acb3601e271421776617813907bfe2d59633f81a284d019df40d6c7ec7296daed994c56b23b430904d6355bfedaef)
(pk 9 29 0x785a7a9b3e329bdcd33a88f4d9f65df207c427cfd7a11f2975b6133eee278bc65ffb2ef907d08ea1a5346c78ca4d07b5c2a12f93fb6c1a52065a53d919993ea642777c83e778b4064a4a675b555815aa42bb2ad5c5793e8c1e4f5daa9c8ef0bd5eaf6ab2662bfe4d19be4eea7b4653b550963c5572e9ff9ff2d071a918c3ef905eee3332bbcaf69cc82b798fa3a7e82ea520d0949aaaedf2a633b26d7fd4cc6baa6bcdf264e773bc31e5430cba060a8ccb4e53058ebb6576d0693f779e0a87b378ab013799b6cb39ede985ecd9fd0c0ffe2d84aaa18e87c558ab034363fe95e73c03761f404d72635a7887ff04adcf8ffd57c957c43b71422ac8505530d5995b1c433fe0effd3557b3e46ba6bca2926927b576c77caaac9f88e16eed6affbc2cefcad59d5f2b27f2109a6b590dc340cbb3f532ba28778579e915088f543bdb11dc8b6df4067eda52cbf1b3))))
(br 143
(br 119
(pk 7 23 0x1ff4f297f1fe59b710c7fb51ff4576952b957ae29426d6f198fe45d9cefb328d5033b33a1b7fc25673a2d3fe27095da656b45972d75c4f2bb1566da2d09722cf67f27779a18ab3bd0d16c559df2dacbc9916a4865b5c7a77b1e4f232568b55b3e49ff04ecf5287ee6d7fd672116ba48d284aa446660c5277493d970ab6d1155b7e3fcc6ffa5a184d9eda1b393b)
(br 114
(pk 7 21 0x7dffe1791d0c26467b9b73a8277fc1e7b95e575d834faa8d765d56da765d4ff999710b2ebc6d5a1b5c8e9f7bd55113b4b524f9fcb42f75ed93ee5a062445a9199e62528ab451480d2c98badb6a9322b9)
(br 118
(pk 8 32 0x174a615b4df51acbbe374acc971b9e73ec7bfad42d13678ff59c8c8a42ffc736bcfd3dd2627848b4aeb391b6c7fbfe7427bf36d5abfe7b8feaf756526844f79a4c8a7bace631fe46ff9de64ba773cf5d767059d598da0d7fea4f8ca78f4fe11e2b9b5dc097f13657aa538d669f3bf989f6ae3d0785fda9d36cb5585759528b6d9317bffaea58b566c7a7c8dee11ee8ea2dc892a44f6d559faa698ce566472f215648cf7393fa4d15ac4f5a826c2caf0c472e331a9433a9058591e8d2b825fc533e0f3b83)
(pk 9 38 0x5902720bcc24aeda959eeb5bad7079744df2578ccab4583bff1e7675d4d07aec522d2c406a2d4288a7859429795fcc1a84eadd4d691e6fbf75581dff89d762adb0b65645e789e2d078ff6b9ff3abb3dcaf3bc7ecf45daaf674b19d227aacf796df8278ffe684d052b36edb7dd566d035da4e6ddbfd09a09ee578e8ff6da5676bd8fc4f1567a0a58b7e637509e5a2604d3e7e487609b2ec4b29637f93d2c2a58d955beecf036d0b44db69f1571659332c9fc688426cc8b1754a5aacf763d9e991fe5c29b5a20565b6a2dc9252b1d9d463bb0da343b558760c8d9f0865bfedb72296d8b0854a56cba7d47ee51df86de0b424b9fcef6d9bdbf51094ae14429f3bce80ef6213f93076a2996d59948832ddc03b24b95603967b8cce5148e4985bae5ab6c591c3b8d19aed543))))
(br 146
(br 114
(br 135
(pk 8 22 0x8b02f31683ccd873f8185a750c09b859d80476a6a197d56edd4a0ec7ba42a0d578c1f011da1a22a4e8b03268553a46db59d640eeb363b0b48d11f792f1d7f07855173d27a125f41d16a6b9174ae74b49560e1545f7d137cd6abdb1eb359ce95589b2bc246ffbaf04254cfe059e2aec837099d00b91d8260c47160ff5e3b31682ae564ae6f7fc3c2804aed5af6aa17a1aca7c76cd8d755855fc0c1f2c79838d606ec1eb3a7c58e7bfe6f7484c6dd7d45b88762a59e1e5)
(pk 9 26 0x18a9617966cd9bcd587b2ca4b9f36df270f81ffb8b40ecfa149a5f44a96ab12c305f544a55f9391c36c7af6857fd49e4c6bcb1fa7d56ccaaae134ab5563cec85232aec85a26956ec4dac934fb927c2092b5fe179bfd8a1babbee099f558260e184c1ebeea6c786ed7093f95d6774f99d29e8355270ac5a1e099d119f91613030e032acff6413aa15c084a187d9e169aa0bdac3fb2a6067f07d3e151acab862b8915c1ffbffc9e83a2d6767b284bfabb017221a50e81d91be98049a67890089806cd7dba09aa9c8e64cf6ef9b26ac6c73de4e3d2082794bb237797c9bcb4ab1e68795767cbd99757aff213bc978c0c75765dbbcc32efaba8b2c8a97d730b9e9bce5affb310be59e065f5263a59dd16977feae2a84d5df70159818ff8d9ac4d01de956f7826ab267bcb794639f0af75fd2f1))
(br 104
(pk 8 22 0x124ff9ff1fc9b2c1a7fce8ab46ae755917909c26f6ee9637dc920c9f1b6527cec4a8ed65ab6c3eb31ac2696b62fdff0e3f0ab2321ffcd672121d3fe57fab8b62f036780c3a52c98eecffa1b6e3a9d8760f2c558e80cf81ecc7e798f3deffd166dc8c769f118701009f87ebe87ffd7b75dc9ba5c6579d5bd5996c1689bf9649e3bb6727fdac57cf38f4fa25498fb3e4f9f8b8d67fe5f42426559ffdb2bd660257923facacdde52f2ccfdb6932bc318c3f1)
(br 94
(pk 8 25 0x3b23ff0ee96cb2ba15430959c9e06df8ebf88bab262e3bb4d07f9d56c56dff289b10cc087fad88d8a2152ad270bad16c1824c7747fd8dfcffaec31ffa29e2d9ef1c6bbbf0e4faec048c9e134996cfcf3017b1a183a8f13d6b5d3b49aacf706a3c64f0260b09aab3c2fcf81d3ee912b385a9f24d2aa9ca883c66b507ff90c2f33e7f947fc384c3bf0b4f83e0595ae9f7858ff59d3d3f58f071d6784bfe1539430ec9a53ff54635b13f4272f8ff80857115916d31acfd2fdb)
(br 224
(pk 9 31 0xb606393aa4db5eef2af413930e4d099d4366f07bfa7fd6c8d672822d01f94f97da2bb13d6c5562d98cfa7fccc5b6b1d81a0e94162ffff12adf11f2c6ffa5d3004ff9345a7d5d2578759aa92c93e493a67e2ac1c19934ab4f8ea76b2b62d95fe072082b8b0edca9827c4be82a97f4ace3a477ad39070b49a9f436bfd643c132aebd29e781e480eb67f09679ca2d82c852a838d8fb878b6782a25650c460c85b397d03c0d674f615a7ab0b28292e7fe0743392fa7f74559fd0aee85e0ad18549e06370ffc34a58856067f3dcaf2fa3e93c8675a672bb4982f072d15ed30bc9e049e9c838084cbe957ab03a4caa4131bbcf117b178b75fe2ac710e4fffaed261b8b46b02dff448609a7cf944bdaad0c1ec0ba4af6ec2afe86e24027260b59c3700cf4ecd5b89fe5)
(br 118
(pk 9 22 0x1d82d9156416e8cd5d26860e2add24289ed9bf6da7dbd5136cedaf3de7fdfe3f423df7ff8632e8989bd7bfeb5432bdeca2ffa4de66b24f7f83ecde515e5e1ad9b829fd9b0eaab2bd91aeb7e577bd6c5ab8d5f5e92eb2f858f0bb577d4349bcdefff84d433fe38f3cfe83c049e9366c8cff84d382fffcc2de675ef3f8e82fa9ffd683e4b6506acd65563632703a4bcc373a46f7877a45bbadfedb2e87d2d95658c6b650d9bff79fdf275da1ef47d482de6319d5b13cfff1642cbc5e6b5e69ed32b5d703a0a86db010353fe1ed792d5c26c980dd56334fa4e0afe037989a71937bcae1c67f3cc6e861db5e02261d652fa5e6d854dbafff80fd7dc65d0f9d7e2805ff931579b36dff3319b828681c2b5c0dee9f7ca7bc9b7103436beff21475d20e5724bf81cb497156513a57f9475c17877afba2821a7b766c1e3af3499c81a18afffe9ff35a056c5271609ae8eabd00b0482cbe8cc02070c925a0bd5c55bf916850d00baf42982db69949fefc63a438cc260f3fcffb5a86134bc0d267fcea33373ec641)
(br 123
(pk 5 11 0x2480a3078e94f29c8d7649fbb32f111c981793ffe135987)
(br 234
(pk 9 25 0x5d6d8759e15561b85585576264f09962c8bd6c5b6fe4c92d6cf10b3d332cafa5af9f2488297ff3dbb277f455efc386cbeb3d1637e1ecd0c47766b08ed7cb24cf8c6ff99ba88c1cab2d17e8b083ff59d3e0c6137f43810d86ed757935aacd78627da81df7069eeff90aa0a7c266b434b932fa2d893c4d8cd261cc66dcd65f4373b442ad1854bf79b1eb559c15863a231985ec16cf6d8ab1227a4ffc209411d5f7a442c58d63a920d0da7c963ea9a4d9aac5a9040fff2daf6af53eaf2cf435981e997dba4f8ecbe84dff6b99d6e3ef45f2026829362819ffcdf104dff71437cb5d3e331698b04dff922d0eb586e635335e5d52993c0e26174de059eff83616d89bff898cffd52fa86b38660ad12784cf7e924e7f28ca42815955bfe93230f88b6520ba419b021b15bfe1df2e955035a3d4d958c55aecfd0a8e982dd24f237d415bfe5ff113ca4e2af70576a3183b29694c76370ed943e4d)
(pk 8 27 0x559f759a98b4bf27b7e72ba1d6b9410dae9d80424b126a2dd21cbe87f80898b6372c8c62724ba55ab826874959c5b548597b8d45b04c3da8279e31cf89d1aa09dd6ff13dac665f50c37069ff5596572581222965f41b05030eb95111d43882765116e158cd7555d1f3ffca077b07f87552d1675516e50f9967cd716e148d3eb38825f437b303a5acc77aff162137fede86f24f90ccecc7b9552786eba06926bb20100b7fbff947caed52fa55f9acc01ca767fe49477e59b5c77052eab92daf0c1562b6dc2b295ce5e686156b982c7f9ad93098eb3ca2e94359035abff02b0292063b461996871c62f71))))))))
(br 135
(br 155
(pk 9 30 0x59136ccd6a213698054805ec4b5995042a46a4d45a1ec033e29f306967883f81358049aa0a525eee29cd8ea953b2e8ec382b74c586f169b525dd966a3eebe4e95d570257aee1df2fccb30e3a2fa0e77ae598afae2da9a17a993adb7fcbbad4bf70fadded0b6d74bc1eba4b8ae26104dbb6a5eef2deb58a6ed6694fb87dab628574a7707b259cb3bb4713296888e952dbde7615dfcb62d5d298d1297b0e2363a635fee9b33147777897b2ba99b7318ae1a9a8a6dbc5916076d07a9abb3bd1a3b717fdfce34c7b27b2ce645a46741795dd79483e8d4a9acdbfc86b4a2ed4bf8268bfb8952e25b0b37d23526a1ecfd2d2268348b250e3bdfc294c471de9a952da565d441f1ae7a451aed4976722d2f25f3e46bb0e0b475bbfadb3f9626d9787d7bd3f76d79636a94a91aecb70ae24b6d0d08e20b8bde26c2f07df72c52b18125e2cc96c3da7afea2c5bb62291e60b4e317dff78264edb3d8a8f59c2ac525dd2e21c1e5114151e950a8892e0e15629344a749798c4d2db6db58a1b8e8541ebe826a54f53e265d069de5)
(pk 8 25 0x1343ea4dca5d25592b9dce994544f6ec7b0eece6f7fe1340514757fc4d2ec74274c9eefb8096bbea9b68547686774fb8b78f33abb525da7cbe8312abadacf3a9feed3e7212774301292fb6602f4a8ecaf394f6edb60f50f28257d59d057c854a48b2cefabb385aeb68b48ec78ec24043a3b66c9a0b425b5b652b2d759eedc967cf5107a18704c1e2c1f585024bcbe2d2fcf751e0f2b8540e072159b4a1ba581e365ec2df532f2a08f8b382d162a4d32cc90b6705ea2995bcaea3d5e15e0574afd251e74dbf7075bc61dbd7d51766b385549d97169483eca963b5d468312a4d1d9f1df41eb90ae25700eb929dc2832c2a764ffc92a7497944acaaf6d1315e6bc582a4d29864583cbf294bd674c917d23b03ffa3))
(br 139
(br 155
(pk 8 26 0x521396c23d2f53576f9530dabd238b47f133e4272a3f84f89110dc2646db24ebc954d4afdc7f5f41e3fa35c4941372e492c36935d98d480fcb5d8a78a54f3b314c9078c13c1bb9314d7a2949fca82847f57d17d6c57646097fa0f8b40b2fb4bbc42d5f927ff0983c9608f02872938dff0bcc6e217a360f2fa4d566a20f84e754aa4c1aca746fec2ccd9616d68c7e8a8a6cbf7dcc9c1e931fd3c2786265298ddc7ff883576c7976c6a65f403972ec68372a773b18a9613a992dd52a4d25c992afd14d12b70fa65973c1da2d63c1eb395e4bd7d6da1daf)
(pk 9 31 0xc605416d5af17caf5d877951b6c27b69ee86a6bb4660a7a4ad67704d767507d6a5d9d9d29afe651da24f54807e43b1563d9e979c8744beeee90a2227e5d6cd617af6dfad7a7b598b5829d444e4a7f19de60a88af46d97bf0bcde37bd88edd0fade8fc18df5518e52cba8c4a907a29031294ca9d427717c8fcdb6a3613628cbd4de6b62b50ac5a6086dc47f57bba158b4d607f7e1b5552211384d8f5042f0206d74ea59d92b0c9edb5dc2525a167b7eb5e3a134f7162a99bceaa23b7f0ff25e7d4ef6b5fd5348c63efa03f91da901c329bb84e2a7e935672faff87e0fdbd7b92515260bee71aa06359b4e54d5a84e3bb5ebb53964f5dc424b9e8fe34471b085ac741baaf7af6fb8fca6547559db63f012386ca09fcdb24432a7ee5c95550f9548f136fb9dc0d86bfa89497b92da96941f8907e04af3dd3215ebd0d16514677a9a2f2d696d2a17c8e865f1a9a7792e8b15f226c4fdeb368b0d84d0c276b368065e2fad785615534ef36a306acb8f7860fa2d48a6d15f464e27a9ff83c13297fd1684128b3a09b14bbdfe779b4be7e82fed5a50c73ff06e88ea7ecb9b4b63d98a37eeab6f3291581bbb4b8844e0d28fca2f8e593))
(br 160
(pk 0 0 0x0)
(br 136
(pk 9 28 0xa4294510ffe58fd19fc1b24a99304d97bf24c3c1b1f9d3fe24952359a58ec3d84abd3ab695c1e0201453fd909a1a09b2565547e4ad74c8e6540fb52d5327409ffe2a1fe3c9e891d4088c760f6dc37cacd96e895960d4925214f6b0b282151d651691532756d5f59e3184f7f239b4098dff2d85497445b61b8edf7ba3566dc4d3f91e5575ff2db36a459966ae425b1dbef757d17d17db56b871baf134ef6d278491f4b7b743ee3d050a576cb7a6f66d62bdc92ec30f615e8a00dd8631d98b5532453947f5dfb966268da5328ecba9286cda5df8a4bea493df7930ed054324ed49acacccac64161a05f747d09d64a5dc0da20af24dedf84783c8c2b4aa8217a8815d9daf05e6f4d41f43721bb6497a2af64bc7dcd87b12a636d4bc0e52e8086ecd9157b6dc1b9664d15328093e19d796a991beb96499d77796ab)
(br 155
(pk 9 33 0xca6513097fd672795db5f746965498a2bca8ebc41a1f50ec60aa32556cd6cb9d3750db4b292a45b5d88a36cc1dfc5ede56cd9a1a223fb1a4c635892b9b15d26b66ff472237186e4f7fe596f027010704f6b65aff1ff2df17504f323becd5eaed0c6f63389189dd18d52bf7257565988cb3ff2ff3fedf49ebea04f3ddb1c7fe7d4ef64e134440ffd66e49ff5d27c6888dd09df72d9bdff2ba348ed598d0d4b687d5d35e572e31b6b2e1a13dff9ff5d5b5d89b924d5113b137b977f59b09b68091d0c3663296b06ce2c6d5a65b41a6bca842cfe4e7d23b2ebc6155db2835ab5c6da8d32ed6e23d93d92a933d0696c4d4cb698d975f49e854d6ee71ebbca340f2a5d0713d2f3f4a0edaceb5e608bed8587454b35a4b3a484c1cb131bfe12e3d7f9e8747b6bb2d318d74631bfcc66d0365ffe2578c6263a931bc36b67b7fba5423aee2bee7f13688bfe0f6ff0dcde1b3e8b613ca5d65cb81f56650dae96dad085be2b8d7d0c7652aa4ee5da68d3fe5f48cef3a6ce1dde8f7aec9eda8664b3fd0a6f4bfa1342413de1a07d69762221152ea91f56d2fc1e57ad4ef5d91abfad6b7e159fa1517c1b2f65d4e4d27)
(pk 8 28 0x5b2495e21bb2e8706a58541bc15198db42e8ddb1db02b9e89975f7437a4eda06baef05b7ff3ff8f3fe156bc32226d2e8737b2bffb53da1a34eee292a6bb3055e95cdeaa856b467f27a749a23711ad0acb5c7b12c97b5324f46bb63c754806bff0e34694a9982db54d1feb0b37dd59d2a7ff2b88e93dc9245b25ffc964d531d46db43df84d162524f76bfedf9ec47fcb11c288f887b3fa18eb6d32064f5913f5c480e2b81ffe84fe3a898b4d511e7b1d08655192a077510fffe4e03cbf68270aa35e2711ec03d9779ca0a3eacf769953468432aa6ca55ffb58ff241b15db59fa721381bdf2c0d860349a57b1e636da64fd09e5daf261d06c13ba5d0ef04cbcca36d997dfb5d8f13e1ace52736635d2a26b36d4365d1a7fe5afacf)))))))))
(br 141
(br 120
(pk 9 26 0x2360e8c270a8428def1693c264d094363cb3e78135942d9e2cb20da331837fc13519165e071348d3274678d80a2ca47d3ba5e862aa91f5ff63c276b5b4ee63268ae4677909dc276d4359c5ac7b2bfedf3e27d0c8b0ede6545592b9deb32c40c87084d45a1b7a63651d17a027bb697eb33fe364509fc8369f1d07612ec9a122d0183be6ca5effbf826870331aaac84df22d4f56a4504c0b1ecf3f09a77bf4c784ef929b92318d9618093f76570310e1155f55aa64fd4a8df1674bb0aa5ed69f52bbbcb14fd27876a91d921bfe46c27e9541cb56a02b2ef958954ac046cea8bfe5f8b585b59701aa86a64ad9009048677a654700a1b1e12da7e0107657c8ec58c5da47464fe6f65433aa10ae1ddc1b6b36b2a506ff79df5436d58495cd63bdff3a2d15c4e7f217cbee464ba1cf842299f024f92e2b0b1e86ffb184b95164c7fc2d231d8735d6e4bd1d8526cb8368a520622d91bcfc77d9a65b4ffa1e7)
(br 140
(pk 8 29 0x97b2f2d3d970c1fda43aa3ea56a5fb6154ac5fe3caddc81b5c740dc253230e1377a59b562b3c55852783e472146b7a7f031d6ba656584b4aa8dc7118874d4ca59b5de460f95eb92ca14691d7e07da495da94ceb5ffe49d9c97666d7fc1a9f53aa650c2f2123ad45fc9b5d76c2b359e2cc224b5169153182fc2cbb5c0bfff320a86a46120379e26d5ca86da077795d66ee2780e74b6e7afeec4f967516b1e0f8ed3206b3390bd67096116a1ddc84ef0fe35ae46046345)
(br 105
(pk 9 24 0x727ac98ccf22e12b81fe5fd1b413cfa9b5bad48acab213e432b7613b0b1eb27ca281930068ab317f93c0a33689f16cb919f567c31bcf36d3190a7d114c84e0f8b5664c8aad0391454778b5bf3781849193c2acf268930efe80b7f9ef9f14e4e15675939598f71b04dc28a65f3dfa49aecdebf4e81c1204fd5927804ef863a47ae36c593c2a56b5cc7e5cfd49228c367cf1fa748b867791e3804f272a5f6b98c1c4171d292b0cadd0a2d25ad27a196d4b23ff876864fb7a352566f3460e3bef67f2688c181db6a9a087fe781f1eb25da15479bc0cb13184e978ebe50c9f8e65027e865873e633bc04daca4b0376138ad2d21fcac98f1684a262cdb2f1cc74b4342430f8952a4bcba3219824626aedf2cb954b48438d64cbf4ec9994add453e15b2a1f4c908b64d64f8c393f0a513ac745b3ffebf06c0ee3d7ac2d74a31a31d78df052dbef5511368929bab51230e535c9ff0562c4d9275e99534c3167246d76d228e301daedeae31d4a8e22bbc7be2c3765662303553bcfe479f77)
(br 100
(pk 9 25 0xffc309a63e2c45ac44ecba7dff0dc999e74fec924d284655429ca7c0e51de75258fbb15efcb3ec926137fccb0dfcbb49b6c2d376131794124e1597329f5435d93409d5b3d24f693afefa658b07b758b0a4c5f95f32f30bfa46934bd059df7dfb4bb2ecad1d9322b085f320e5f24a96c7848bd0bc2716045f9375a1f83b28ad866d678aaa6b8ce48ac5ca97b352d813985f5e3feec8bb38efc28288b02931fa1acd32b292964a2f1db54b652d4ebe5b64563d6766e4d972d53e12da4d24f14931521d99c96a365989d32cf017e8931f92c59541b319287723d478fd3d84e749945a491d3d85e59ed5f52cf152d778e4591726990ab1cfe4a7be9bb824cf06b284d2486ac4b627f93cc61c8d3e7ca1813295b2c0eb202b615e9344166a3eac9197a03d784dffcac7743d7)
(pk 8 33 0xea4c1dffacc937f228083417e4d3b3e136b05fef24dfa09a74fc4a3a3f3f6188b934363cb16791426c731acc1a3ff92ec63d97435f8858f4f7b45fe1386cc19324ecef79fb2c16a2c364a9ece56a4d09a7426c32b9de7f65c056763b6aec3885bb1de2a9e3fb2c5a1b63c6bff91d8a0f8e98c9a46a56ac984c8a3f492524f1ce41fe3d92555c930eb393c5076b3d5a03c5bb896b38067c5edd97e4506a9ec2b2b54d1685475ff3b9fa77e50861da16b2bba65a14ee7fe48761c269d65591f87e8a5781a058e3ea26da519b58a2f5b4914a68b5671fef7856ebed5bd4ad763a021d6577c2d7)))))
(br 153
(br 146
(pk 9 26 0x1d430cdfa574a5b12c1455b28bcef3bc9f4569cb5c741bab55b5ad70dce41ac21b032790ccc76cc4a96844f35ffc879e2c5662625472e9f8af7af534b29e25931f854330eb2c3335558fc2acfa8e2ae4dfb4cb5e130a8cc3f6eaccebe77e499d92f1de656b6d97a17bd78973512ad804cd9e25651f9beaccc24b759efd15bbbf5a3f50f7e2afbc8d62af1e72cf2e934fe8e1988e77c3134e8b8b27d4af2cacd568882f3d2565862d67a658f07965c8432af6aebc23cb597eb96a2be3dfd1d8484c7ea68b59e72065fbcc2b07eb4861255934829f5157678407a5aad3c4b55c98baa697fb7391695cf6e769325f05159530be42a0f1d9fc9e2ae4d9a9d3ae420212979c98c7e0625c4e48955d5586dad2d7e3c5044c2d3a72cf1f895f33949b3c7f4c19cab3c24e4ea2095d949ed98a98f49a1857fe05eb7798eb2bf788ef3fa05ee92a5a4cffe56dc315b6a2d39015f803675a476bd1)
(br 135
(pk 8 21 0x70b32ad2e91dcfd992ea54f61c63f43505706fd4f6cbc68fdebd163f56ac7ff4b3bea6512022369b5d5e94d5718ed51916597b509950568959c5c048fb5c4dad7090ff66e8072a82596d9d2eb9368955732f9a192f4a1362d5a6d504c7fc8fd5a9d0fa7706a1ed84d1792d940cfe12fc6d4ab2e9f512581c27259e7a9ec133b1f02aad6511e5e2cbba58952fda8d0fb2b841e1792a760572a3eab33f92bbe83ce0beeaf6c82eee9ecb53bff42af305cef5c95965b4692bfe6b79835f70ba7bd73bb7e2d096d5723ecbc4c23b3aab)
(br 139
(pk 8 23 0x47e991f57acb9bcb526bb87b7ca1908ef1349787941213593d17b414f8a820696773f6e810d8db0de6ba8b391fbfe6b0ae511fda15179970171991d8b513406ea64a0894e85c2a061b35ab8da78cf6678eafcca92752d2fd47c2a8b6fd3dbccef4cffe2be4721e0d8ff88ebd79c56b84c3b4e284df81ab8bf0f875b733266d1d4cb693ea5ef8854bf21daf21ab467dd4f38fdc5dc3165d0f0e0b3d2db4bde0f53bada7785ecc7e71ca1b95056edc28d255af00ca9acf3e27ccf484bab5eae3f54d7822fbfe0d42ab5e56a7a2497cf64bc177eb6a7bb50797e63cec57aad0f66b24fdc369edc425dcda3185dff585ae33bad783c772f10aba981756bee3b012f995b5df0c578ef0f3aab)
(pk 8 34 0x934c95d243e952100afdae152d9bcd04030c7f424ba22fbdd18fb2bacb90ace127658a481f7ea3545955607f7e3f44d394521acb36269c81a4c8a947ee1328474affacd46ebb8421dab4a0b8d53db7e268ab92cba8b29cbe6e819147e93da31e05844aeed71fc7cca1ded1351a927242151d289f819ae72269095e4d1f610d0b28f74e50d2b4c92595dda7e9dcbb4cb31a1b7dc1ab34ab2e3a8606d60824295b20d4440d2f0786ce5974f687c59e59d4d1feffa65b4049ecf1318f6b8176b9fa179aeeeab65c36fe83cdb844b9b139678fee8c2ab56802aba22ac7b030240e5024bf71a95aab656fc8a3f0acde067ba9a155ab2ecf394ccf63b0f80365bf0f67765cfd0ab095db4c3747606bd8ab01135297bcaa277a35670d4cd693968b))))
(br 159
(br 126
(pk 9 26 0x13eae7553adf896929a3882178a63e2d5d26b2322f3a18828fcb04e97ab4964f6ef0bd1ff302fe72b47466e332055d427ebcac7a5ab5ff2f2857aa2b659488d69a5e99da1d42f96bf09a6b6fcab4932deebd264e7daebd6a9f598b29a4757a8b47c5c2bd6d72a7ce55a4d1f09d8e7f032ba5a4a8870763e36e57ad6359ced2d55c17b3d8a97b87bf60c82a3599f1510562c468b6d268a73e0c39ba150f80abce9adaebdef03dfb8a8cca52d40fcc9cfad75e171d8cc95475c17e5ea998f9aad5aea2e29456cbc5591c581f4589c0f9ced156cd89a3611fa297ed57aca556b4f66fab20d5ae152384d35d307c26abb881f399e4469abd2b8410fa491c7594b316177119bf92d0db639e2b23363956760a9c9244e1b04e731f5509b2c9306f3638a5740d8e8bda21c981f558186f9c2fe990a8284d1f712ba53b3fedc2d45fedd440eae4bf8b7e0bf9c38c82d71a98a696ed42f5107dbf66ab621c75b8ef5692f2bed24fc580fd342a1c75e8af58d8ee727b7a1c62b5decf432bda673c5afc328bda6d4d242e451c622ab42766a3315b3db8ed0a7cfb42745871a146dc39285c0dc4ae9ec66151d6bc7c7b)
(br 198
(br 140
(pk 8 24 0x434bcfa2931d0d9491c7606bdcac749e278781b1d745f7cb914d3e97947f969de0f82d45caf1e4367a2f693ecf8f98fb23a7144dcc807cb9f11dc83ec75d18d6c8ea1052dbbe52b4c9ae58cd648e8c17aaa4c8d65b41f36a12957a993f11d163f9df321c87daa8a192fda534ff2b13caf4eca5d247178ff1f2c9d11c18f9aada4d0e394b4bd6a0d565e652b8c8e8f9095e9def47493ec9f2e45abaaa523a15abd8d)
(br 135
(pk 6 18 0x1e1fdd2a17cacb26b0bd959b723cce83d1a0cf346268951c86fe469d90d4874e4a76c4613aacf39f1cc59331f)
(br 143
(pk 7 22 0x1f75523e93929f469267e953e6592b6b1e0642ba49b27f494f42f8b5a96654852c940d8f15a4ca7c7c120d64db5484f0d4851389e956bd49c744a241c5a09deedaab3a43fceabca3e7f036d079179fe60ed273dd19e63736838549ea7a7cec0e123ce8fd2d1a95215d036dabc9745e0f236d1db9)
(br 146
(pk 8 21 0x5e84aaa6b07c5d1bd92be190c2e273e5c9d0f33a869783ec1915268d61b9ca30499b4b860fa49ee490e4bc9aab25549d4d4b550763c558dc1ea14e44db53a4fe1e25d0c9486b62ab1ff2645a992dd217036b1fb2928548ce53c1779b1e6f4bc272325f2606d59fcc6558ab4f07c6c8615cf33ca6855d7c593ddb0791a5e966b49b148b5ecfe0bdd74b2a59345889a9f4b5d0791b3562b6ebc81d56076305d6ccf4b3dc138dc4d4991c3a2c58b1356a978b4ea7ea22bd81bcdab3583e03aa935f727a2c0d2894ebce9de935186255587eb963cab49c90c117ef40ecf97bf)
(pk 8 29 0x2359427ea4c967823eaac3e2d3dd6adb1483e99530b9ee7e84d978f00fa3960ef33f5744dc307895993a15bedd29323b03f2f168a82adb8fa549e9ed5ea99ee8fb69d4371fa9a23cf407761a1497a1956cd5742a3a4d02b1db52d798a44d7c9ee2d0bcaf3f42af3c783c773e0708ceeea58ea3e07e7c971455b681f87bf14d0fe1cf8ab96460f445d9f6d2552716b7e6da20aa4d3d92a58189a1f0eccb1e243e46c26a50bb7f263f1d877743b49cb13e96a5b4192f1de50ec3c978709a3b4c83b7fb6b2e42153ce9faf307ba40dbfcf03531f3d0909c55ba89a062d8b)))))
(br 186
(pk 7 22 0x9f4f6125f254b515581a2dc6a8fba49f721da313e1b01a82e4ca24b3b274682fa38b04aadd20f71e71188e4d47af11b9c3e499188f9c249f2d4592ba5b60f26835c592a35abcc23c1eb6d3e5589a120f749988c76e74f1464c4f2149552559e3e0fa7f1e10aac948d2dd30cb380ff38bf1f13dcbee7274cb88ccfd798ed2f0943cf)
(br 192
(pk 8 30 0x86595131a65e6e285494fb361b9acab3a63c9a570fb2667891563a2ac3ace123fcae97a1b8b7a4d83ce4a4799d8fb5c1b3b24c3e2d53d359eecaa21b81a195e270550cab6fc954d3584d8aa252744e55a56f9516fc2aca23f14c8ad4adb3895ae4852ace8e50a2b264ef75fb486b4cac89c7edb5adaf32e2c98e2e6ce0a827930f25655eb81587d2219ccf890275589ae9527092ce9f7286762910a24e8c6e52b2489c0f1ce25d639d07a8e790c763e5f166566f075111475292b9e9fc8d13aa8d73e2b934cfe965799553ea30cd75212b96b8187b8f9953e7639124aaaccc511fd563fca56747dae87d7cb)
(br 234
(pk 6 28 0x49919eeb39e6056144e5fd682a2b35a9e49cf9170c24740d6875f5d8a6dc1c2ec76db352d856990e9983ea69ee829562fcac27b513c542426a335b172a49ed24af3d1f)
(br 228
(pk 6 30 0x1b733037dd167f3583d2d8f2adc50c72769f74ca88b95470f6778354f6a6a644c95b260deba2d8ee997b9ed4251f39d192fcf)
(br 252
(pk 6 23 0x8fa56729e95e8b3dc3736eaff282e73bc13ccad75acd5e64f09431d156264931583cd755daabd4b1991abe44e9593cef1af6be615f262a79a347cc721f98ec5ca9c73d8f)
(pk 9 28 0x1c9c2bc8593978e9de5f3dce7330ddc6a452782497a5e5fe5f0ddd27bad413c585f7f07a4fa694125fbd29a97bbdcfad63c1990a27a6a5e72737d63c256901ad373854979de7412d2ec7a5e827464a8b470543a2763e640a86a97e6a6b817c6d563a0f4b13894cc1772169d795a2c869e13e421f55c74be9627930ab43d7c78b2076a5acadf24f04e2a5a42f71e17c9519ede2c8a5a91ccf19504fe22b4e9ee8646af9978573c26e3e28f2f51f1ad1ace1783dae6b9fe9ed0cad35c8cbe0a999ae7424e39e45f308674bd054725d95a18ecbe0a9994113e5f3a5ac58773dce6f4db1517a454363ddfc42f6bd37b1a235ab1d0c74679a8722b5681597bae459773c5e25e13ea9b17b2c13c7c960a3929a274286e7b9149e0f71ab9c23423317c209c8de9da11573eb54c150e89e6409c55c9c26c274f79a9ad470839e2517c9e436f52c0faac94979348aae135c8cd164bc765613c6e2fad2214bce49e5a56aba43958e96b548e4a0acff10ee7caa3fe162adae9596906627c72783387e679e3cc7cf73a7b5b))))))))
(br 165
(br 139
(br 155
(pk 8 24 0x75f5e4c697b2eb515b2c56a79852a7b15a52bb2a79a7b462bf3be497a139cde4695f951e7f09b9d3cee8d4f6a62d629298b741a921bafcadcaeb530a53f4e8ae174b1bdb33abe6542a3b0125bea0bbbb351384f467e877469586df51218df50c6bf06a48b65ef3bb00b155ebe323a98374a75e2e2d25e24f31b05ced8f1f32de6ef0adcb83f2a07c7d5dfce16bf7681d8b95c361310ef4fa92f74ef1f57b6ad4c92bdb686cc6a6a4a64a0de0a0df69744868bf5342a3a93442d7e8ae4b2a3f98f02cd9113b27a8dce13b0b694d9f1)
(br 161
(pk 8 33 0x1adb2b9ad4d4584e1b3dfb7885e829c54d55ed0ce2262a929d435ecea636fdb5cec2db57ab61ff6a4294bf9767f9612baa13cbf909435b48ed5a5a1128ebf452dfb6b2ebd9c9d5455a2b9485fbfaa95e5aed6a6dcee7d0cbb7cb57a427e6288e434d0635a9a3e8a41c692d555ea343f7fa67bd2deddbd5153212992250f944ee3b5329b252df253789c4d63ea388e0db47ec683e2e4b278eaf64686632bb680997250317e1f32f7b3f41b7286a58a382eaad7a190f1611fca9113bde0a9a782a69296e2956317ed66f39f081f535dce2763bcaf2ad1cb7f2d4d250173d52594a8b2e8d5edf185d8404fd1dd2a4ed336b8c1f5edf2139ca32da63379dc8401aa942e68226c6c8bc505f6b2906c1)
(br 192
(pk 6 25 0x857f36ff191d0aaf26d9bf65fce22773dc573b2364dd0cc192a2b9fd2b0431fbdc2c56c30ff2bc49692569ee15537790a021f0a6e5eeb7f6625799d29d1c2da52121b)
(br 173
(pk 7 25 0x1762175e5048fade2762b33a9779738d34b0329b6a2bab416b74086e569de47e69e371237bd4d0dd8f19f9be474b4ec4f73a8ba570baadabe566cbcbd0c772a38f9ad577ce53a20f96a316ecbccf569bcf34a99b7e23537d51fe88ee370087c0ff38e70fbbf69e65aa5e5addb353b12b47686b33cf2f2a7d41f15801e25a951394c4b2b5db2ea21383e069515)
(br 126
(pk 5 14 0x214faed65d2f0ea9430ba95362a485eaf42f741b5697659c79d1b6cfeb5)
(pk 9 31 0x6f76c79bc2765c2a09129ee3cd3cb6ec7d3aa8a5e3b0ad8f3909d977d4720ec48f17cef3a2f15f9982778ed4d35a22a544524f0e8bdbc1d8acf717c6c3fed403099d7c60d535116b7fa0b9f43bd4d214656a4a758a5b179891f4061b3f6b52df50ff5a43d81320b2e889d544e25a12af2fe4a87b7625020052cef715137aadda7cbd7e8612b76156bd4554bb9ec7ed3892a125f509ba9613b3533c076976d47d4f0374f06a68eeed413cc97affe4551fb92d288aeb5ada0fa8ad51a31ebf97ce0b6563b1602f41c3490bb6afd5a27b1f47e63278b497f38dea4726f1382dbbf3e28d1f54a5d9217a59fd2905ecbf99e6925a296f3179ca213f9de6aded7cb39de69617333af4f6e75692a76bf2e86cd6a541f7cd529468de2ecda495a96ae062fc0ccbcaa995c27861bd0cbaf4f64dbfa17094a9ee1b0fce3ce120fafc7824da321295571fde71b9750a761f56f7bd2f238efe7331ee2c8f15c19ce070c7839b1d94bfa7b86ec2c0f97e474f52a1749034f12f72e24f1689c3bd7e979ee5de709d6160429b3dd0a0613b2f17b4520b65ffc56168f1a0a2bc64b4b9d4cad0bf172bb19263488a54add31574759baa39496dc5fcb43032fa3))))))
(br 135
(pk 9 32 0xef44545566de707945d4dae59707c0ce7020177b300e51979db4b4158d0bb08172bcbcb5a6a326de775e5f85a2763d3d8351d7ff4cb2b763ea2b33c3c559f5121970ac4cb760f2ba32c9cbae77265464546dc30e582a67a582eb0b07aba705662dbeaaa04e41c9550426cda9b142d0f03cff15f8dd8571275ad03aae11540bf453c2ee8694cf3914c0dd9e7547f854aabb7795d0caf2a286aa6b06a5e1b956b312432ed8c5cca03842af283cfd43614a2d8b4371b16f48e704ae74610943078556cfabbcb9c4175f2c2d3081829192cc39fa6b0698cef0353552d81c3d85950c77f3f13a538ddf423cef3f4bf7c95ac2168a8ff0ae5a1e3a4bc2f2b96c47f8a89431bfceb083b6a065a7eb1e3055a86d6f9cacac029501c4cadb519038b1fd4a2a8f6c6139142a4b8ed75cbcd0f283447770301aed990faf12cacf6f0511d5a3152e5f8ec1e0659b18718d5437cda346f2508f4c395d1b19054652ad7ec9caf2ca64bbd1c95d94371d1f4768656ca894f62f9168186e1ec7d6560f653966cad4b5044b3b432b9dc5c55e286778b2cd75951a4a0f234b59aa195c2e46cbd2a28316e73bf6a3)
(br 133
(pk 9 29 0x55afd7455854faa358a5e0d5985885d7b58097ec52386b42366f5992ea81dce1a8df1a2252c25583f68ab097e8cb2ddc423e4fd727f32a11d714aa41530e17c3c390f666d86a23c4610ad272b5b5262db6cf355cf71e0825d93c4b644654ee7e86d54bbdaef097cb32f3ed2ebf457aa952595d2a0f3ead5bf63c3e4f4ba2fc1f6de298afa81c54a675cdaac0e1a4ae49b60fc99c9842a95963a0f55630fa9ca307b5a5688d2b0f64349c93778e6d4ff0848f742e0f25ed6ebd1bb4373dd198c5f0ad4d0db8b2f49a14fe17078561bdd85435957e085654f96296c1e2f85615e23a3eb8f1f5db3bad4fdcb80d054052f46a984ebf3bad4fd3eb2db67f15adf893798ccba95af3e7892f9c9603540f3fcef59c32cd2cbbe7444fd7820f9c94836725b6fcfd43ca7f2b474dfcac1e15cf1762ae2202c78ff4a9fada568ee74b37567cf59713)
(br 140
(pk 7 29 0x7ad6b1aa8cdaab06a23a6af6b8c0bd578f61960bcab1d7981ae34f6a7de4ae723f5d9d55e91cab6acf59839ddc47858352b43dd983ce52f0e37c856574b57a178ee77cf68a4ac480ed6f1422ac97a7bdaaacf431fa4c3e444e48a3f8d)
(pk 9 35 0x27804383c2702c794df5282570712f1239087d5e6c6e20b98bc52f4b4a8fa049edad98270f83cb342b886e8c4ad1c90047d51710795e500e5c57328709d616422a5688d2a02a4dfb352576acba883d2f7eaac0f9e073fc027e25652f37e967c56b843cd7e1385ff98aa5e56cac137e92b9e15c2f2395ab5f34a9acfd0767e3c09a8b56473f59ef91f52f09c2f38872b41f958d81e2cbb964a809f84da92551b0969c8570779af65bb30ab6d1135977959b06a483c4a81070dca095e58bf52569fa249eb2d502afd45156010e34f455028c1f2fda4f62b52f23da1b395a84ecf14d5771e6517783f2b2565a0bf7d4bd9717e2703a35342db53f5842fa92f6ee25483542d3f39679147f9d1de569092b2c308209bbcd60f2118eaa5e550ad2d5b2ed281aa9b242d6b0782719215f8c7d109e58266b57e7f98f07b51f504d7ebb0263cea978e92bf4215fa3119d4fd848caf6a256ad5b66fdfa472135b90d6272a0f8a32b35b2a5b2e4ab5218608f1f503eefc7bc11af28ad1b0701fc7bf52a3a4aa31fb8556776d2993)))))
(br 161
(pk 0 0 0x0)
(br 133
(pk 6 25 0x33950bac8bf959ee7f652bd5609878065e4fa9738afae19c31d278e0a57082daaf1f49c570f9859e2a2396421b3909)
(br 136
(pk 7 30 0x4b70547aaa485ca0acc070a5fb4cf9525ff74f427210ac2aa6ad52b6b87d4c9417ca895ac2db65dbf217385525547e9f2fdb436138f0cc3cb53a23724f4309eb3835f71f94aee79c84b2cfa485ccb847cf76a548a46992ac3322812669a65f1e158fa8a8670dae5113c7c6d8f83)
(br 171
(br 151
(pk 7 24 0x56a791f2fd3cc16d69ee576dc7108a9fab53ba16e8fe1c4ce3ba5442a7eefc45e38def75791fca5da3ee2db1f9d16b673f4bf95807d39b0f74ca9a74c16954fb5ada6600eeb1d3d0d0a332bcfb873fca4e952d0381)
(br 163
(pk 7 23 0x3e6cea48f9cbf51f0c2cc167045795c2f8d9725f0acd81acc038f8a9991fe2388fa9d33bb2d5976b4e79ccac2e74b3b9cfe6617e90811f9fd638beb54bcfe95af35d8ff17d6a9785eb371c243b4254ae1739691f0f)
(pk 9 30 0x13257a01a9951f8fadf993a8a65b6bf17fd2da4f759c275a827dd03554b2195254909eaafbcfd996c45db490bc4b39d1497c7eb20e57ba6ecb38092b8eaad693d641dbf959fd279bd8f431fec7da2fd7606660eacf3f9b2d40f76e42bce2a9982f96381908e95a159f1ff88f3c76d2023fece9583e12563a3fcbb02c3ce75eee1d650aa11ea4c16a3dad382db0a1d0696777629c6158a6d6bc2a992ed34aaae11e3ac783d2d3c27d34fc9953f30771b3adb6d1fbeef32f8e5ad6d9c10793c947eaacf4eadb94f3715db69c33eb2459c847b28567e85474ae1c9f17c4f3f860ad51f97394f6122f9b7295e3a15997f313d7f3e0fce07957484aa9c5916af4f664ebf4cace4594db532a50575e5b1fa7842fca9282424aab42b4f6570aa65f527a86f713d5287970869efbafd97393b696b42a9959caf79ed9d2fd2142a8bc22cfb4505f53dd0eec86ee0772216cc4a729ebdf6439bb550d16458936dd95e5f99997039c8be55db3baec66617b9973fc85755ea7d1a4f8794ace69ba4fb5d21587fa6bf369ff3997215d78ccf765d762fafcfda38e7f516729657a64fd031f)))
(br 185
(pk 0 0 0x0)
(br 151
(pk 5 13 0x7a171e1709d2dae712fe569ec8afeaaa18181)
(br 175
(pk 4 9 0x2d5b52f3bc8c059707a598f9f)
(br 198
(pk 7 29 0x2ecbbb302a2aa9f5319519f555782997c61b8ee12ff446ec44c7d3d1fecaac4acc8caf6fde09bc857f55029e8393dc7bb10b1f0f3c1c7ed369b67a97ab4851538cac25dda141e9bd8f63eddb0a42f3bbe53da64fa95a0e95c283c2b23e93273dc47ce42bf4273903)
(pk 9 28 0xc206ff95022b559dcaf1fe2d45b8aedb67bc28547e8af651f6d855e699168ffd711645caaee1448ab1f512ad1df9c53542aca425c6167c7138d995a8fb15562d6da8f3dcaf5535a7c25de1adf1a82f92573bcc276b95a3ffa40c8fb92ed67390aa2857a5e8c1cf72bc0f2f854c92b2c0d8e8aba229feb32c86e1ed4790aaf6d9dc1d322413f27e8faab4c31a2363bbebe35a83d3b9fc04aef93dc0dc6a9ecb4467bbbcbb9f114ee292eff4af391f7646292143a7b2bc478458280cabd56a8f4a65d58962c1c8914165c28b09d5e9bdc1a222c483d1fbfd9e818c30a57818a518101c8c2516bb4a2e5d63bdbbe40d2ca634724294874ca59e6a081c0d985ed5f084e06a27257a7b3f1f097cc06ce0732eaae273840c5ab3b1ca54c9fca09af452ef4bf9c4acbd3eb25765c0701bb2d85cbb6495af4ee574a5df98967b0f3b295074b6b4fadd9ee993f7af2edde0fa896da652897facbace7bc7c4507f908c263ec791db49fac297d1259ddf747cb54a25f32bd5a2512816384ec7ad52d8a7b916cc4fc7f9d566117624d6c74c87b382774695c8a94fd3eac784e9ef48af23ba41332b387ed))))))))))))))
(br 146
(br 160
(br 180
(br 202
(pk 8 34 0x2a80d3d552c2a6b4330ae47bfacadb19893fff73dd672bc6bffdf180ad5b1ce8240d2c12668c5a409ffa4e6fcfb1e05632818512fe9adf759c2a578e82407bea7d49c8d560efa23061ceed7558512f8d672bc15814b0aa938b4f72f9ffe911ba45a26359f80fbca88f0ddbf6b8ebff0a24bfdf3bb565580856e26d9f654b5509f98f7099576a7c64f28c2c98fbc2819644d3e07333b9f70aa58be7debe31a2428c5d4933f2cd77a43ff0a2fb6d149a540fe33a5ee748e9eeb359f5cb3be2dcf085d7642f4142aa2a6633b824df09ff874b1f80ed53e134982a620280c912692e2ff90ed748b42627)
(br 222
(pk 9 31 0x95fbff3d6d0e336e9a3fcff8982b2d29a7cd1ca656b4f4f86b132624d3ed40e624997c7e01d3ccdfde93fef7056dbbe1697f740df68bee97ffcce90917a11e93abfca083fd3cf313678fc5f7f423c2adb74eb9261ef9e9e6bef9cd9c16ed6b941535670a9ee3174a3126df63ed782e9394a98c62b513c4c4fc78fd3eb38137cdf4619d3d4d7f59a895f53fe6c54d5f169c9d5e6316fc2f8ac2a42afd27d63b88e4a7c8351bfdeee7f75a78aa774f1ed444bbf5d1d70a3f5ed66fe8ff189669e251313c66de09849688e92c5df0e3e44dfd5c6333bb3c1adfe423f036f89e8f5f175e63ff2fac8e2b094cc389648f32ef5eddf18b89e72a493f1dc4715cfbe518a22a6ce4afcb6291cfab3c1a3f716fbccf7a337b2a1ca0d304c0cdf0d847a7d1b2a556a3f3b810264f0756f4cd6d587f552ae2362cf23212aed11d55254d2b3e23074b264d13d2fd5bb88adf70177d2559d942a254147b49b6c848e4613749e7b4c642b6b5e556aab07e32d531933bacc93cf075d09b446627bac0cbf212d4f80f7cebf684dff94d5627)
(br 242
(br 178
(pk 7 22 0x553959072ccb6391cee620e8521934f89ee2a27366866d7a89e31534e50a370576705e80a17aca6326474facd4c5a1bba5f527a51269cae81aaad672492aa7f3f0ff434f956923f3967e6a2aace1b8cc1cc59e8677782a68bcb1dd7a159aa7c5a2a07df2181c9bff)
(br 210
(pk 7 21 0x3d6151986e28f5ffd64622d59cf511c261e99f7aa7243937c6b32cc6dc524cb3e9e03653fe1c33f1169c6c90a5f59e78de93c71951d092a0983bccfa9c9973c846f9f04f1c26c9956153c5f17e7e7d1df49ab2b384d73747fd3cff8713cff07ff7d1fe3bfa16e7b69df4089f0f5c0df5d2aba158beb3b88ff7c9eac81423a994d80aab)
(pk 9 30 0x19ce54ffee9710153c93310c7ccb259758bd1bbcceef8c050370ec71fe8c5a7fc064d96798b47fa7b94120453473e318bd131df88be0900c8c9aaaf8e580a2f8ff01305ad79ffe2cb0ccd426a2df10b7a7d7194566fee2924d034f7c63fdfd63837b27717cc4e40e71163448cc4264c562784ae8b5666fb7ca8867ddea2b358b59578dc4dedf4a98d2646137480d45602af2e355359abccfa98d261358591a4a54853d563d4074f0690a7d2dbf6381c67efa0692953ccee8c1bc32864fffc278ce177c85ba24f905ecaaa9355fe1cf05952ae94f8125595fc0e5e8e5bef5047fc674d988e7af9a18ca8eee4d023d0a2b7997ee92789fbe0aecc845a92ab067498aa1ce16b379f7d21fc62d12df5770ceebffe7a9358e55f5ed08e17ab3159344638d94855f90afe714b9661d65d2722d57cf5639f8715fb6acc2fcce54853c7edf5dcf12687b48ece3dc3717d0c6217d0b9e031887bf584d8693753a0a482f36257b4c650bd0aeae2338dc562bd498fdf67f4326ba58c1781932a3a5454654766a95d7)))
(br 262
(pk 9 33 0xbf269f5078d6bcfef8c2f57efbcfe2b059660ceb4692099d7c63fd3c0506e042684da227033634f3ea4666abf2d2184d135d18c7f834fa9dd6676938469f65672bcffb906e073a5f0e83a480a59f8add782083bcc7f9cffed4722d11c2f4f47f9cabe2d3ba7c6715ace4f5975ee92bc5415ad4667d4af17c4d09cb5b3bfa5073c4f10a313fac771c2bce78ea93b8d40566a7d5e69e04d0e373ce7c3fc3d09df18b41bf5bfab52bce5676785a5f1585fc77a80646cf26a7d641a60b639ffbab38fc777c3ae7c291e04fc0559c8c03449f715f90d3cd6cf9306e0ac0ba45a02bcc8d56650a6ffe3fd729ae35799ea6dc7ab795e09d7c6fa4eb382754b57fc07a487265af5e71aabe4d17e7e27ef8e91ca89f02bd6f35342d4f4b07bff7f58e7dd56758101492848c56cf2bd2aebd26d7748913c268ac05653beaad6c5c6a2386cf1d41e4c4fb519471a191f98fea3d524cfcca17ebb353afaf0b4ea84baeb1f5d7923af1b151753b8faf7de204a194159dd6d749a3ca823c2f7ac2b0141b94112095589f9e2d5f5d731c7d75fa4475a856ee2ac8f1937cc49bd7af4a15e027326271095e2d5980c8df856eb7dd9a8be1b95fdf5415abaf3f9d567678975cee673355fed)
(br 178
(pk 6 23 0x1d6ffd3650bc527ff87156d8a6c3b8fdf44f5fa143ff354f89e056f8189ff26ebc377fd9ad90c5dc1e313c0567b350a80cd34ab3be8128b358650567)
(pk 9 29 0x9ebab22fb5ffef319e33e50c4f76bbaf748aac9fe3780f5caf1f982ba7f29b3a46b8994d9eeba2f95e3f8613dc6af76b8be578a9b593914df58fe89813be9eb3e055ee3fc1de67725439333605214e4269bf0ce0c0e4dff96bdd2629ef310bff53549cc9d8f723c1368f1bbaf17c7eaf2f32bce53fd64fb6ccf3d4c5e68519c964c7d8ffdd6869fba02afc596bffdd2febaf2bc269318a7dd602878e19b5c7e68227b7b1c04051890b4d67baf5117f7cd77495e5f8bd6da1462936faaca3c3becae6ae2774951256fc2a6fc0a5274f69a33c29ffe909b0de6db17d262479bd5e0bb1eaaff75e5f82f4bf79b2a5aca8885bc5f4f4df8147ef506fc6a039e12857fd8ef8d5e41e30e36bbaf01405741e956fe88fefa35c71daa19413fed7eb0499c2827a9359f2633cbf66af50104878dd8f557f8fcf7282ebc674375da071bcc7f6af0423c3766a0dc03b75cea03202b6c43b5eb369885467b390a397987f26b32d7d14f93426878c3d6143fdc862ee2f9ef9e42ef95e339d06e21926b91e9ebc107a2f86e578c5bf513380a179e6d7cd4ee2194f50acd7bef5e0099e1aaff0193aa3))))))
(br 159
(br 186
(pk 7 25 0x1ce56f80a6b78211efbb1e069e2685dd613a4ae8e4e2f433cd5320bcc43115ace3bb939c3d25fd95eb22fbee8ccf03b2bb89a1b6db5c670158c53c3cbd257448af09c71dc2f45eefacd5e080a33b7e170add27231136d4762269195e02ad427e22375b8d594f5394bdd202b1e5f95e0f58eb3f98fc97a8c303a149eeb63cf72309daeab)
(br 198
(pk 8 34 0xa683575ed6ac2c6e3fc5a11e3c9ee75d275a8fcaf17c86b5e729e070f41ba19d2181c977e3f0bbd4673beab43822685de89fce03f7d4447e6b4b37ad594c686569d41e8b4f73f84793dd642f39343aa99d77d5a9696b4433f0541a8f6f873bed7c2e339ea0f7cc7a95a622789e771c1fe059905c4f3353a77d5689f47a64872c3aaf1881f1cadc5ca4e24993c8fc573c075a827ac627b96a0f5c93c54673d47d4ce3c798942f86af9d79b11d40a72e75377d1512fbc3a6218ad2434f6b4af38e338ac17fe33dcd60be158f6f55600c354f6f50a015ee513c90f1e499e8249adf19ccf732f0ef0cefa8794847324625a52d4d67b1c2e27)
(pk 8 35 0x9f2ebe6b032bf245e95f6a5a8cf943d835d72517c62ee1374847a9aebcebc274979a93a9a2f426e917c854e647edf85c4d0ac0e74cf29a124a527aa1ba65d7b6c26921de66b13dd78350e3d72d49e130b8fc2b2f4857b847bacd7c78e8b51fe3f432fb19ab7532c4c6e49a0767a0afb358b431b381945623f4b0c7ac2e271503ffa555258f394bcf71f8a8ee38af41215a149e4bdf420d358f5abacb5adde67b8af10f71fe7415a783d379af6a1763c270282b559d6e72501c9a1ba5fad59cf7748ce57bcd324f7dd640546279c7a47e5789a97909ead786067ae0f4af1684db66b2c9cb9d0d3c2e531f40d75df5d656cbd0531cbe25e933f88d6e2794fb7ce7759341502da89eab1d092395)))
(br 141
(br 171
(pk 9 31 0xbd8f9723793dae3a15533ab157637927440ade85f64f9df824187069097b1703b1f78eaedb5ae82d156e4243470e07f703ca90d2e49cf83bfadfe4766e8a93a7ade81b14626086ce44d3410bc5a5892834bda18350b113be5195b61909c8b5658ffb0f7d31d43f15ab361b0bc845a349bc8edfb5db52a7e63d981ab3840e628aab77bdaeda429549aec1ac3ce6d014e2ec47d17c0efa8c44d2b4270a82a0ff27126b64e24f651352acc2f00a1549b091ca2efce1048e178faf95def46de76f4275c26ae36d66c275d896c9cb5df2c135df26dbe64fecfb3dfc6982abb6dc717f0c652b5ae1ffce33ff4271f5fa086760a64d7de9471c130cded39782a0af393d8efb61df8ad0ab5cfc156525e051f5bf27b8863c8f428fc0ff2d73a6573b5d8ad6be4d5dec2f95aadf)
(pk 9 37 0x13e4f81afd2e3dd80a57be4b12b5d6240324bb03e263daa54aade6d3136d9c4fed139bfa4e63ed8b15274f0679fc21536cbf1d62f9bc2f76b3b6c9ea4ee94ca5e310bde7fd0145fed09d571e36dd8350a92c4e9ee524c6b13ace9215610d73804e2151d7690892cd9dd25147251f5d651bb04e9ee7490e6d09c1c6bc775855ee2fc2f92d2fda95712193652b7c725e277484bd7f2c84dff66549cf92fde95a49ed93e9e0737b1d667f27810be2a71c30cb20186950daa9d61c33a64d6b318b284e9eed24f1c5a7e03774ad49e2fb1ffd86c2c7d731daec2e47406c0d2496ef1ed759d6ae21398c626f278eef94d2589611893c752f056e4473f0e87f26eb24e7c0e9e517f6143139346d89f0c60893187127457b7dace1ab2026b0359966a22edf2513c2bae7206e103c91d77))
(br 135
(br 165
(pk 8 30 0x1df68be7413eab6256a176bbea9aaf9095ab622f75ac7b3cf51f4fe21651ea07463e95ad698b1ea6a7b7a17a1994084a8cc6de85e3120b57cf563fac4658b7c5e4853ea22704f4c6781f6bad55ce77434f5f81cc62e1187279b619df883ea8988352e85fd7abea695a9780dce0d31abd0bdc67c2aa70500c64cf4323950de4a8dfd0dc6f4f5352a313f84bb43a185ec797fe63b80a1b9cf519d194abcf0985e6720e86da3e808b4bfb5)
(pk 9 35 0x8c93c0c941d7e95437380a1b82665e601708de42f11502bb6ee255561351d714e0a2712acc2f6e0a5704352be53d4b03d36e1dd4fba3b56df9947b3af9788ffd13cab6b00af3cd81df28c7d4079c48128d6b7212cb7b1e0625134a8771bfbeaac275c7d44e8637a1849d79ee13a1fbc0f1c028ee0e3ea9e278adce339189129a4af6658f09dae6f03099d70c12078e95828273ab9da2791a9a9f0a84eb52fdd6bb1f56585ce954313f6d8f54076bae918911d2f79856e40c2721531fdf73792e5690badae5fa526708bf0f56ade9840c5e07e25798c0fb7be25e2573e54cbcdfd748be60ae994952f585a543daac841581126f57c4fc771aa9aabfd670568dad2b5b61575ad426139881c2a3b994b3c7da4fdd81c55ce9e3de1c05c9973639aa06394477aa9a7042b0c508cee92b50a996b42edb4f015195d66c48f789d701839fd9b950ef6ad68c709aeb3dfcf))
(br 155
(pk 0 0 0x0)
(br 165
(pk 9 29 0xc412f96653111e338bdda631fe49020acfc27260adb4bd7596631682b978fc362f85d188d1c7d539f0e64c371ad9f463ea9bc4cfaf82b234f1c84ce815a34bd94ad5355f27c312ca9278f33c960e3f9324d8c2dadc2d9503bf92a2f0bce52b7fe93e9e074aaf927d671770560af3d75d7b43fe18729f9375a1bbeaeb9fde4bd3e047d5f93e7396b8aebace5ea1185fb47e06156d908e9ab9f24f28fad33ac33e89be58ff2aed1fc9a7db6623bdd28aeaa8e819cc90629e568ea5eeb0aa991acc7e1cf794431aa0e869f6d6b5ab56e0693264fae81a3210fd0c05667f3bb6dbf889c9609c1c7ab23acddf4f5494acf8cf8418baf4f5f18b47f80acc9e97a7cee3627ab1e5f92ed118570d87cc4749a7d84ee4aeb430de7bc98bd1dfad0f697ef31f6d4175536aacb6da4a54481c05e8d58a1f6ad79ea568be3bdd11a12ea9cf98b7b17614481dfd2a6dc780d7e39493d4fe239f2fd8ff31d79ce3859eb5df)
(pk 9 29 0xe898c43dc0a5f815c4673ea741f8140f0a2b0c4ff4bd67126051febaf8eed2ad6ba7ee2d07e1dc955f2e7169caeed4b2a9b63a1c5d8782875269519434a90b9c0f669e3680b260436c3d113c7f54e56642ba2702089a504cfdab5957c2f217db9cee170a4f26bb4f40a6fa339c855b49487889e8e6fd672dbfd2a0c1d5db15321c1fe88739037d8ea79dc02c991d54e7956ff1f80e50be957c84f84019513cc4bb0e7cc992a7f8e92d2a390e8606853f96b7454a65f9f870b024f7dbe567b71c01c6706a5ff64df675eaa4f9790b9c8e8607b4ad5d1d59862e2e90b8a8038fbfc0ee52a24935109d754c27bb463054657b5136ebaa6eadfe0d0d8e96602b1c745cbaa2189d5ab8e531c9eca0d5bc63d1fb9279b1dc62bbc23baea382a3a349faa8db034bd669923b9eec9355da3133802e1959f25475ceca992189612e873beb8d6cf84edb17cbf6d4bcbbb24a0d3bb5cb27e739ddf)))))))
(br 170
(br 155
(br 135
(pk 9 28 0x6db31f57f5842ad7748ae2839b07b2dae909de032f0b17aaf59a9c9cfebeb64eb0e01d73df2fda3af68557e176ced2b8ba501cf56f652ce54c7fbcec3596f691cfaa7a25e25fabeaf2cc7d7684e5f96d3e9eeb409eaeb3826366a99009c13fd274645a798dc028b9b4719b75aaf85ea68f54f6a69d89ececff948e36a55348eb39f05a021db82e2b32ded7a0a7a6b4357500a36e0f2a156bd33a470b0eb34f431838fb9b464ae704f2723a5097695d5f176f44b051d495efe26dc2255b03d329ace54eb152685db2257f6b83a5fb49e996b5f7049da7ae2a7b66515e0280b18c620ca8ebb6bd8ca4d7493c8c4c5d3b74d92cd999b3a8d2ca762dfed1741ab33a9dacfbc4ad92ba2201cab65276d17f3d5365e271014acf94d0149ef685e954fcb29a59b695b2fbb6d7c0ac0646e1414aa5e465781990357598c24faa5e01990192f47d4af090e0df882d2f57e2db05899591c60325fa7ad7db08e06e806769bd2dab932b57589a0f27982db7a44f7dc24124d7a838cf52bd2cc165b1db2fc5ef9a5cd)
(br 180
(br 114
(pk 8 23 0x75d657de986c2f35fc9cfa046c52f5ec2b0bdbc67417859d7b49eb78b47f16c089afba985774bbc4eb5f8bc765f737b6657b684c3a535ab2ba8e166052fbc6b31894395d49d5f5c6ba4b8b57b59279041f52895add21b2387db37dc260f9f258994a7d57c2fd39301ecb6c976b5f2757db53e1b7dd94ec6dba63378d2572bcbf3d4b34242a50790a371bd64ecc52dae366fde0798f0b052eb1eb23b2bdacb3f7df)
(pk 9 32 0x2c8958d4158b40285beaf48e1b535d52709ba49e26a5635379273e25aea5f793e857506ec161de56318d41e49051050e1ad7c495920a99d21d6613d69653fc40e3995b0c6a37490570a2fa5e5fbcdc448076c158d70d6df5d1786a7a8dc06526f34bc12b3cca50be26a5ee9a682fb25f8c7ad18d8a763ad31fd662bc3b7ebe141d68ed260f2bc26e95344d278c6bc62b258d9334cba94bf4be88e996d69bdf706b28ed4cb3bd67c5a856c64f2bc254cf56f42ab3a5eafa3816e156471a5e5fa5654b42318050acfc49ebccf7847a65293d2f09ed8a23753413d66f214f5be9f933d8f34f6f527baf856d6bec76865159ea9ea167b12b0593dcc93dd7c1a9616760516def32de34f4bf5a86e652d1d95c2deb16c394d6da99669f23b18bd7dc3227f364b075bd682b6b78815a501578ccbad2bab76fdc5059941c72c2b16abd2b83c14470bf5c637103de36f038db838dc5a2f2362db7dc766f23982ebe6bacf7c1c6fb117a7d59abc2cbf57dc4470e363b47b07d21025f9b706e9413216d0ee24b2dab8854dac432499d73693caf5af429097e159059da3))
(pk 8 22 0xb3753bd4c5ac9dbd79ba436533a8df67c41b1dba5249ee349d0512dedc1dd201e2ea033b4afb680c95c247f9926af78ad54cb3cd45c3b05d4d5e5055c65ae3943b3aa387d4b70824e25a3b23ad4547d5c56c2d3597eda15612dca8363491c633af6b5ad4b66f04dc9422fc54e244437bfb316d2794f6ee279ed0d89b0b9f549ba0be547274166171535056f4fa96c2aae05ee9256282a5438635ed2abf6fc7d45626c1a80baf282a692b2f2b9f52857f6bc9cda2f2b1eb189f8475ca653e9194165b1a682454c6a650bdbc136ef7dc14c529c9b2f100add1)))
(br 176
(pk 0 0 0x0)
(br 165
(br 180
(br 222
(pk 8 27 0x738493c048d660d6d8b6ad5ce339cfbd20b414c10118c351046c447ebcdf9f8700c985b75b2b9c38351f9ac5e9f328ed4d2754530f2449d31db9c2f534065836de9be7e934f8d2f785efb444d66f4b4942e25981ca705628cf7d2def2f6decf88e4139dac2d1b11b7df18be2090590659e9f8880f7f20b67e6a72036facd1137a5a5e2f1ce53de19dd3786ea86f2d130cccdcb06eaacca69a995c8877cecab272a57056656303ed329fec50359827bfc3b6d75892aad89e0f23df1fd2d25a3926d23057bfce3c9e98afc46f439f80c773e4b495393035739ee5b5794281a58fd269f7153748be97817502f1bd969a855883c60329b32a1054bc8853c47ebd9e3f01cf82b2627)
(br 242
(pk 8 30 0x38fabccbf57c966d16afd19d9e69ee217fb44c0395a682f0cced8c333ac843ad81c0e70b49599ac1fd6852790ef9973c07df3f214bb3d07679d37a8b790e319f58267ad3566fe6d12ef512be69f3e11cbf38598cfe238bd240e7e2f96b696c3bcd4238cef50e3f3b55fb8d5d27bb353ea154bd6bd3d8be60bde4f2159a1544b6b622f5b53d71094f994a72ada11e0f40d0a469e93c7f5f3fc75ad42a17a123fc1cceb8e54ea4fb181d6c38c8d2c9f3f4f6da033ce1fe3f494b079301)
(br 262
(pk 9 25 0x5aa9a1cce2f5cec78540e5f2d0ce8d250c82b1b833473d92a2d03496f9267c5897a5b1fb2b9c5e329fe76230e3da390c6da2f4b4474d17c57d63c17593c374925fb53d837a68ac48844e79a9a7825eb8d7af0ec132887232103832d03efba4fee7893be7e1fe579463b9f1d4de0eb36f93dfc3f4f9e72a43ce0bc1dd6233b4f6a68939c1d6c7f69a275f80c74a693f2a11ea7e612cf00ee99a482658261b81a8931aa84787023c3a4a9a2d7d9d97b3584c7d969de506e0e1e27ce5b7acfc2d19abc9acc659cfae8fd4d259e88ef93e3309b3cdf5b16d24fc0c4fff79d3d93fb5d2def50753b6fa7c0ca6b8589e1e309496d15baf022d8088e7e4fca8be0f27e5b2aab1ecf07930542607da9535b7c6609d98473fcea2f03e78772d2427499267e6d1246035f)
(pk 8 26 0x478c39d8be07951ba3a36571330cfe30fbf620ac3519aed7a9bf4c090d9bd95241ea22b8290a17e6615a34a4f5ceeb037be8d6c5b2303e0a7f9c4952d8c0f8f214fd9e134984725ba06e279b79d44724a59324e99c79e7cf34b2fceb4b6a118cd054aa7d9e2b255591e092de49f3f49432f0b0a82bda064722701b3b62b7f8193dc5052511ef8672a6fc92da4d3e4f7b456238a0a5785a5daa8813ec47e93534a081c1eb52399c2717c3fd3d252db425d6035f))))
(br 186
(br 196
(pk 7 29 0x1d61baecf84796213652fc363f35a5bfa469219cbf3b2b8661c3faae71283ef8ef23b08718fc0e4a8d77e3d446a8ee4e3354247752f43be911c5d2f076bf23846677792faf082474a0e31f97e46a2e0befb9df50bd0fdd4a08d68e52c7a1ce41b7494135a7f7c47df8fef7b7c0f759484fe89a54bc5e57a36275336945fa1032ec90bf1)
(pk 9 29 0x2112d7aaebd95e87515520aea2a875b05b779099c5e8ffbf9310f790ce41605ccf05056eaf6e4f7d2659bc86742cf552352084bd7875571187252a8686c2ecf57a673d4bfe216641338669435bbcec5b72767a4e5433d7c5b2552f2dbc9c263f7d8351c65aa3f07758e4e8d5f1781c793e520b3f85e7527be30ce2bbbcb584574619cecf5e3502f4f75a5fad89ea7781d296f350854bdd266b5e672bd82a1911e7b2d2159ea2d3c6a21977fd885b33b93bec7e0e3cf57d9abe32545f6a599d4879c15a7c7e576b40877bc9e0dd52d85e02c22e30f2607ebcb55b10bc07fa1da31e40c9ed9836ae759d736098f2065759e7a7c59cf9d88ce2d1da7b63d6a1d67d6a411de26231b2887198073e5954fc078ee81a8b363cef9d67b7ba49cf40cd6df920718cdbbcd88bdb23c677d892c0cb1e1b19f653c9c7e337797f59e5a45e79c5d92178797781246ea471e4ecd99b3cec19dd47fbe33bc0c8ae3cbb1598373d0ba76ea1c16c93f0ed71a7d2c7fce84471821c17a137d5c0e33021de272637c5fd796c73ccd56ab4a51ceea9316809decf512557a727e227b208134447ba1c34da93db58ef3324a5d98febe2e99818352c7eb30f274757a7aad43808a28fd795d245df5))
(br 198
(br 216
(pk 9 23 0x7e75b276daa83e873ca587609c38fc4c0e667581cf931e81d08cd9a81a7d5e8b79535c7e6358846dc64c0e930c7ab8ebe37d57aceb9f66d25c4768c931de795f170eeda7c06e80d69aea5d3fcba30b16d18765b33039f1998ff06a1859c67c8c41bc66d8cdbe0f5c6cd46901230c2ebe3271de1c76f36d8dc13925341c370cd1a98ce3fdb7fd06e2f5b62e01cf1c43a4a4c77d2757cfc5b198903b7d55247e9f0bb3d2679b623a8b11387f4c5e5c4fe9fd8c5b4a67e516c7e2f2363a8bc86e322d8ef2f47f718b35b3586e4b9bd2c5e962635c63b465095f171de1b498ef139185d9e795a43b3fa461c3b079219dde35a781c04ef7f27a3b588a6835753bcc6664b1fc981f892675cb23198eea8663b7c63c8fc043ba4f945b5c6f79bc6771653ac8237e6c17bc9d268812ea3f3fa7a9365535f18ea36de841b8d9e9eebe3c9d49c5c7fa7ad0350b5459eef39ab6c2b3c9db23d71994bc8efe23bcd88fde657a671df4d1445fbe6fa1e7)
(br 188
(pk 7 19 0xb6331f81a7a3796c9a55c5fd1fe26c663faacd471ca1d240f7417dc9ceff307e208b5e6efeb066db2d2d886ddecfa68b607a75f0f2aa9f120749bac3c9d9273e0be5a1375bcce85afe4f24f88e21c4ba80f6f5de0e3f179e7)
(pk 9 29 0x4a9ccfa7a2fb1ede8f2b0b078cceb460eb5eca393b24c1c8e88d32a31cf866de0d01e6646941bc9119d8c72609ca319bc381a7f81c1b8eccd269fa68cac67be544c065395fb11c9d9b3fadfc43fc6fe2f2730642f25493a919e4efb71aa17a4ffb7db21907233c9c42dcd9f93e8c806bdbbc6b4b2a7513f7b3c8e45a7e3df2a1c74f7a27ea93e944a7f1307711793a8e4fb611ba9d8fc6fcc3afcd1884df9b1e4fe1f8798a36b8d4464f24490e1b738300e567c9fbe1fdf30ee763c1e8943dbe3f4f84d449fd25b00f9c6faa335981e4a9183f9f3639cefcd870cee8ef03e6c4c9f517f24c421d2b28943621c8dce57b455f16dd47e253e8d856e26b69fe91ad2594ec1da55de42799e49e4adf03d7d3e16a7c841df63f531aebf2637c3f49fd4296d5e42b49cf46f87125b147bd3383b2087d1077aeb0100fbeeb7bd26134b1dcaf98f33b751bda6548f1bd952b793ce6f2a21eff3a693c495123cde8d4247e6a1e5661058d59aa509cb635f2d8b85a3fc042d0ef8c1e3a1ff5fcf)))
(pk 9 36 0xcf1fbe317de65ae703b0ae8e8be4f1f95d26131f62506d89691fa5e2df37386dde4f833f9bbdd60d5e167273e8a0813092f37bbc7781aaff71a84f7599a4c7d17e5e3fc0477fc63bcfc7789b9f7aa6b350a97a6f8b9bec2690d6cbdde2d3a0b9c8e6b48e3b742f471a58a0e1071b7cfa27e5fe162f005de9f6125098eb9e0a1f512f0f2faef436fed52ac92aa51f559e177a320eb9df56783969c95688b48ef15a7c4019978ce12463eb355b13ea138fce141e8b47fda9c9cf36f4ce4231af38bef8d9a8ebae5505068fdb6934f9ce1fc9bea9246a2ef09fbcb505f2f7bdbe42ebc0648c7d0901141f366a7d4ef9ec039286ecd5df2a1313f3ce4952d1f849f5515b25e134fa4dcea64292a202ea1aa6e192d0338ed55beb496a220f42b8d4cd6c40e9f07aab2a4c779fba53d9ef17a823a3bce82aab623f17d263bd787ff182ff74decff05e267bd5e93f4ceafe95c2eaddf56da9a12f537c675f2b71661d4d849fad2321013d44e04772775b0a0b6ab621112d5b16b47e1b84dd682da97a3fc4a1aa9b2a9249ba80c806449196cef09d443310eb4269f533bc2519393baf2573bea6b4ce393e6a2b))))
(br 141
(pk 7 23 0x63b9d84cf33f0f1069c4099e2e056d6e780ba8052fe1910cf10cebf3bc8e7e63f9813fbd32778572f25fd95ed680e5593ec2bf7967cc77afca32f0fafd80ab26713effbf63c0161f5954efe255952c4e38e4b556b036eab2cdb291c95083632f9c59aa7fb4a23a02df9087)
(pk 9 29 0x3de61278ee5a98fbd5e20655e727b6d0317cbf0a9578ca93e7e17f3ee2aac2513bca21597685e413e6c7e5703e23ea64820148e13fd8db46be195f5155a8fcea1584e990bb7e33a5edbad13e9508da761c7d4e8f7d5034963c3f0523cfdb6f54bccbb58f0ac71a6cb9e6dcf40a09a658f6791cb6636da11054f605133b75f36e632da9a2f81cb11cbd0fcd64751c711dc473fd32767a7bad2587ecfca1b2115fdb3b37e8ec729f13fce21dd595288fc2735afc96e2aa9497b68a9aabe33058055b534c62f52ad68fcb12ba4818fa42df8beb3870e838848e5783ed2897df624963fe70bfda0d6948edffb47d36d32a6f8e8a0a0f0aa9b94a2b6359c8547d17e54c66d23f3847ca7e6d29bad6dcbd24da4a9d93dc47ea273d67118d2a4a54fb3f6796c6825f1f5ce843fcbf6d9d9fcd0e0c2b890b24741da5a42ea4e0acbe6dd693e925fa64fcc7af8137b0e04ef)))))
(br 173
(pk 7 39 0x15625aa82fcaba3138aec90124e99268e3baac7a8f5a642db0a8e8563fc63313b2d0c5245c3b1316da18ce88558ce8a7d24fd18ed634147d27b6c62156796cdeaf856462f5450c3f4632ccc6b65b3ced26168c55f49e505e98a11fb4c97543e38bea7ee6a37974cc934f7c9a273919d32f3014952a5f44c9283f694157dbd17d278123897a5542a2455e3b1eb5)
(br 176
(br 151
(pk 6 21 0x1d94953ba7f2791d95f696293da99f941f2386279f90d284e19a1ed2ca1d1ff87ba795f67b1c9e75673f405234309cd040cfab69de1c76e901)
(br 178
(pk 5 16 0x516b5b58f6386e571f54d240efd7dd9fffdf1d1f809f5)
(br 171
(pk 6 18 0x3bb49f557b257dc17ac42787333ef74b5250631d3cbecb7d83b57280cfc3c93e190f7ffe3b01)
(br 175
(pk 8 29 0x16a4f19a7b77d070695cde7713ea91808ed663c874247e7995eb3a5ffcab75a88ddde6f4388feedf1d8f24f018f25f5dc4fdb3fe06660204ffc1e4fcd64e072d77adb0163cab2366b6a56396b94255f42ae76d9faafbec04ff918ff3455e506aa8ee46b29ec74716a08f2ca57591b271faab2d4f24f512c92a8bbb2ffc64fdf47ee3db602327cd01cee4a95ff9ffca3b01329e41e46c7472de42addefa897edfe8daabe9)
(br 186
(pk 7 24 0xfe8febbacb9d74a09fc1c95073b167fdc73355c4a36ab0358e8e0f81f7d3d0ccceaa5a956592ad7d077d98eb20f7f09432e3d5e32ac8c380db72fafb1f9adf7df03ab80ccc03cdb7f9cba7dc39567bb9c4faa37ff27b23997acf22facde9)
(br 189
(pk 1 0 0x77)
(br 202
(pk 9 25 0xcc360abde1de6cd62492e69ad451b7d2f382ab46455ed9deaa3c92ae7212daab1ce77f00ae70a93cfe2f39e599a1c0fef8eb96123c3d11563c9ad44bea510a150ee74a9cf2c1e03f38303b7ebe6fe28ee6b08f759560fb4c19999aefa3f79d4407d6774625512ac5a065fcd9bfcdfe6657d83944339b3f25e4b03651561d55be922ae0a3fb50b533530bc8d2f0fe666b3b2a927d1ad954b491f9190a5eebfcddf6c95c55872ec957cba248d2cbebacca9e25df033f92aaf89e2b4cbadf0f8744b8e9ec23cfe46ca5584867d65f14d415549654b279fe680cd61f5289f55dc6ffca467b125cba1dbe97cfbd1c8391b563c95e4f1d2fa4a838f27f35a5f38ee505947b9410e704ef2adce0283f440bd29de029097d7dcfddf1f8dffccd1ac7677073eeae02aac740c9e77aa8f2dffe8eb2faabe9)
(pk 9 32 0x495f477e707d4c559d1df7c661d6fa509e21aafddf4bcdf06a64f7dd4439ae140e4f741cd336581df195e7ba5aac0e33f5f71e524af3dddf4416d909561d2f5a029defb0db8ebf48eefabe80d9a6657c74ae77b1caf2fa3c8ccbe167df856d97d078e956570cd69055de02a50dbe71fc6fa9fbef6eeb3ace80a571de3b5f0e393795cf775b1eeaf63bc2f66c9eb2d6fb06cdf60a13d2998e4334bbd07d0bd052bb57be6b0666d9a07dec912aac4f35cb77b537d4cab35aa9cf2c95181e51c4175e0289eef17c3a3653afda848dfe1b23daa503d12af299a477dcd6cd99386d8e63efa593c053bd94fc056991c7be68f3a6d62080dce1f2b46b03758826dcb3d5ba27aca5e746f3e9411cab9571ccd9ac77d94a7392b563cb6c9e6f1b105b35fb50375f556132bff156fabfae9))))))))
(br 178
(br 161
(br 120
(pk 8 31 0x7789ace0291a5fd64b9ec426e51dfef1d3a8791d579968ffdfdaaa61db2135947face0295e979bd658f3dd3c35bff5734feb284c761957eef93f85c041d3ff0cb698e5ecd7f4fbbdd0c3a9e1312e511b105f286632680871ef3c9bcad0609a1dff5584d3582d0f554c34445fc79134e616ea0217030db2b69be9bcfc51cd1f9efaa5f9ea35ab5b40755132affcae2f253682209bc5363f2699bd6067ff2b9212c8e40d9b445ab0efdcc67e0f0a9820d1fc4c3f3f5ad6d2fd8e2e0bd1034b40d597781ada4f558dec71fd592550f27e8565fc31d797ea6cbe14ae43fe8ff9a18a789f940cca4d012a9690e78361791e4e59e572bcd63a60d57dcca7ecd15fe0de3a483f922e378f367219f)
(br 155
(pk 7 28 0xa25b58ab73d43b126a79fa704aed5b1e0d6b5f76d65328355b8fa576b4c63a209c166df76b2381d8efb98cec96de8fa571d7dcea47ff9ff27c332a11ff96ee1d84c1a862e1f5ff75be4fe6b6d2be6f0bdff9643641d9b4349a534395c049eb25a9f0fa5b0f8424d2c9bd6b214f89b25ffe2d66c2edafbaf6210f83c9)
(br 100
(pk 8 25 0x2f758fa34bff0c7625ea9ff2f59b239ff1b05c4d626f7dc25e7cd35624d04ffe1c172c648052b6999f647fc39d04d0eee05fff8e17e4dca151659b55ffbbcbee3a0d4317a209bd8e7757a60b36baf3413367f5677215f9037ff3a7fc0a1c7fcea2697eaf96c86aab3f32d93876fb982c4dcf3fefea39b72e687f8f2da021363cfe6b3bc8cad678dfe7cb05549a7ce6c2b3342f7fd5f1d1b18d2e9abd336defb96bdd6a61a470ecf22b73d620a8ebacac8f67beec7a65b4bf07cef171fd2f75e399a09a0d58a22fb9a08709b2cffb6e36f8eb3b1e0bf5b7f99bb4ff24cd4b776531)
(pk 8 29 0xd58ecbfdb2d24b4841a854ebcc4c6a6470982ff9615233054ffe14d921b2d8d24fd53b9fcb47ae52a86c7ae5ff954f2d6210327ff342479fdf62e864d329f8cbb5ff063545a461df55ff2a8da9fd99a5e4fb427fd1c0c9a7fdc8269d8b99b2f63817e18f23495af955a67f49ca667bfa0f3f06ff107e485ef589fcaaf6ec16ac9a433c81cb3de178d8de92f2d4cc13b97912d54de3cfd86cec8e37a18bc96def170ff2b1e7a5329e6d9218bf170f87dafd9a5895c7f9c1232105e4834ee4d0b4f2499e83ec701f5ec9aa4ea60283cf77dce479553f2bd64e8097362d58823b069546d3e064d2d9fd4dae594cfc74e48e391db34053d06a7c7e3ce507d64bd07))))
(br 191
(pk 3 6 0x77ff8f23a467213)
(br 175
(pk 7 26 0x568f27e908ecab3275f81ddc55cb28e5711d64da3c051c11500dd5a7e89abf51ee3ff2bc4c47fd0f24bc9bb4df59aaae85c1f1fe97af66dcde239f3fb29ea56a8beac76dace74e3c040ac7f8aacedf63bfb9a0151e469ecf)
(br 145
(pk 7 25 0x144767f3b90a37588f8be53c6ba599d848f7511de311c344bdec311b8379a00835634438eb06de335be5d24288b1edfe26d7b31a7e4b3c5d0e7e4bf6c9ab23ff0a9f1fb8a9a979ea23eb2b59a7f1183592ae9acec71d)
(br 91
(pk 3 4 0x25fc52cae33)
(br 217
(pk 9 33 0x7631173bc7f8ae8c1a0e92e628459aaf8817558129ad9fdb40f91d4566660ba492e9e09831562f07fb691d119bb8f20af9ada569fa5fa8b89def054c979277ff926e8c578c4126acd8fa0bdacdb96cc6ab0125c665f9fc3137d98aba2a60b95cec35a8accdf75ffda2ac2bd7cdeea3618ab4928509ba4970d8554d6bcf56d1e4ad4f0ebf7fd992e3c83960efff1fe3a8c9e3cb1e4751198f049eaeef2588f2f6fc6a9679e37bfee27e179429ee3fc4b8547f1b1fe569f53fecdeb04f5a16c29ee020d67ac484b0bdb3febf177fe8c3aee0bd46fd15dff23e218296af257312b52f3dc7f809199b0a1dff9ea5f9c5dcfd1792141618cc6cc6f1464dd06acc691f9b4b6338251af20eed89817bab56b3571bf8aac92512ad6642b69e28a7b34e4fa9fa7aa152f5990ae8de77b47cd99f9542a3a7931e3052cec1a3bd2e4b2d0e6cf6bfea2661c9acac7)
(br 136
(pk 7 24 0x31876cc05d6d68193c1d05fadd52f1febd9de2ad6d549e17a04fdcacf4fbfe463ead9d446b156e4f2be2e349abff818ccde2ad5a42aa55ca2ae5e7acb3352f318a875e6aac1a3a060bcbd555c57378afff6d8eaaa98efec37cb17c82d052b42a9f7c8e8762e1d86b6d7b3193c0d540648cd027e4d)
(br 199
(pk 8 23 0x33772a875d0d818d68d25ff2493d56039fe492f4de063a2637cf87fae9c13f5552fa61e4bd8763328a35e59b0efe073ae7d5c9f3f329560e040e2e0703aadea329bc1b3a25c38fea96257b4c0cfe37d113c094c5c1984cae704380bfe29b232ad3e623bc9e21d6e98dde4db86cdeca7f07420ee52b81e318ce8f27a8737f999fada42856a6db2d97e06f595a3a7f55f1d2bb18de36155581ea9754e7d9e076d461fbb659dc2e764d)
(pk 9 27 0x3a40ee458a5a9acc967d8bb6d9e330205f2d181834d5bb866ae1da3874ff3eea88c4b91b28e95a155584d5439ea07ff836feb341ab3c74aa9ea67fc540d7bc99a8e099db3c972ac3b69ac6b4f2e9ad18040e76eba6bd81fbc8cd0fff3283d5588b63cb6b781c966255b693c076c4f1b6cd85daee230cf3b588aaf6af2024f59b68bd10626f012ad4d5892c5e77922ac3365ac4093ceb7f55e49e0394cb9e337fd66aa0abac020b88cecad3d658abb37512e6f5377835ff2baab6e93949ddc17931103a5a1009f8ee1e438084c58aeb28de05256744dfe87887fd621d9447b4ef1fe4f712b4ee7065e0a9fa5fbe317e3c84cc431cf38a111aa82aab61618e53ba899b6c03b197eaa5b06a5e7050a766b14c2a62aa5fa89c103598bc998b0b31db0cf8876066f51428d26b4692713c9ea719f3b9d2e9f8af8bf3fc2e632bbecd6e2754d29be4d68c847fff0be379881724d)))))))))
(br 165
(br 186
(br 208
(pk 8 28 0x12426a2473b8ec7b86e317d9683eb56fd6686cf1d5c7a0e9f1f967ce8d450bdf415f5e070607a39d7cbcdf5abaf514a03baf03efa1591dd040f860d7df5188d1c367618919ce86062b5f9dc6fd68aeffbf9ffcb1bc80e7413059dfbead50d0bfd35a0f42857d68bd08f429fd288c76bf32718b3ceecbe087e3635f0eb75ebdfd28277154c4845e4410c7fa28e56b47fb8898fce7219fefa4f9d84246311dba941f04ffa387f5f3283a14852836beb3e4c25020e7b91dad59bcc24b5e5a4b256b4aee2af5ce10fbdd7b9d5e873babe8d9ee91e6d04eb3f4f69eaccc9d5f317d41f8118aabfe92afb9)
(br 238
(br 242
(pk 8 22 0x1030effa384cee96099f1661e89741c1e13aa4f8f270e1311ac4ee073f08d6357fa3b1216ae521437c44aa397903c8e8479398a8e12ff9dd3ee29555826492c23c4942b5e8c0fce18d527a3676239cb5be072a16bf85a92ab03f8e6c0e3eaab13c56cd9d62623dd1f818ec518eaa2b8f7cfebec64a556c5e638c5f42d4f4fe787e18cb557179949c394408b1952567e4c0e23cab9)
(br 222
(pk 8 22 0x71ffaa1b97f0a4b1b14160a7aa2a4e4aabfc7e8d3d445f60f4abeb12f13acecff9563f6fa7a5f4df3b032b81c6dc6e8f7ca27b7d4a0badfc28259f5a8f7997e8c929e577113d469f97b2897f99195dc6ab50bd29ca11bd49dd61e1f53a0aaff5af078d6c5e7d79410e83d7cbce64ceb283f621414a19870997d1fa7c7675cf457e22ac479c4b49c5df6fbe27fd893eb335b9c76ab1283c99cca89e0f09cf)
(br 252
(pk 8 28 0xb31945e0bd6292ba05f49e14e82af493bf459e37d936c8f1f9664f951417581dd6f70afaf078dc6a1b84d86e7b849897e8c793e53adeab53c2d3d0cee75b3606fe6fd45955e93de1601febe379ad4bf3d64d9e947bde1611e7a86d412f23ac1783a151a827f4328c981ed431cd4ebf33b85c74541ca7a8f54f1fa39d64f66a5fb98583c6158780568f7dff1f86efebe309679eae70eaaca97ab1c6ab1fb110b3d9ea75fd6f30c7ec44a2b06f29f6246f966a2f2857938e7313d49efc2dbef37d8b27679d7c983c4f2575a3ba9941c07654a665add1fa5bec7692f6e8403311c2c188ad18589098bb1e93ce1726385b05be32f44f4a4f7e160f1ad464f9a9eb3d0b1eb42b9)
(pk 8 30 0x1a444eaf3965d3f5985a38c3672df516c8f06d269493472e9fcde1c63f49d7aaa239288f4482c25f2793e5157c40f2ac0d55661296929e9296684e4585be519bdd5261c1e4af67623f4fa5ad7acd54eecab579a22239694127bb23c92773372cd89d6e5bea223078bdc421cda53ade4e411563f874906e588e7eaa2acee7f553d56bc7f217587f6e07e23c9c8ea3949fe74f1751f3c3fb7cd69eba7b712c1519d70c760f0945e5e5c4abf25d7cf38d64b263592abd432a51e49878c5e80947ec49ed3c2f7cd49c5a3fd3d0dc38cca5584a88fd49d3d1fe2d7d59ab3faf))))
(pk 9 31 0x35a5f5fd07838ac76f054791e37ba191fe3f955a96a5a66a3708d1facfa88dff093a08b52d6c5d42d29ea3dfd2ade0a4df1acd6a7c7d61b9884f0ecfb576571ea4d3ef8df255f5b3c24e82fe80eb45a31ebc9e83d0a466c4cd7a45041da32ac7e0e72f06d8be371a9d050d6a5a87cf604115f58d60e8e315a8e31f54374bac1e49a829f18b9d6ab622f45af5149cb42f53d3a09d8b88fd2a0320f1ad8b8d41f66a8c3af4f2f4eb474f6a3fc15a83fb6bfc173bad0af8c0675b2f25eeb13cb47aa529b03a8f379d72f66a3f11e7f442474f258d9ce8d6aab27aaf23fd6b26047a78dce7e900fb7eb55a5ea9ecc40e393507cc75e12b629ec3701a4dce621c62f56af51b12b23c048c5be166511837f3471eb9a83d2f770cd77ce4841f498fcab470d8d1af811eb10c45a029eb53ddd211d63d650415b5b260f4eb188e33352f21ad1e5e7fc3c623bb8cd5d6ea314a94d837749415dfe8a0890c4d896a2aa78c9e496a5e50475df27b2611e7231f332d7c3fc5a1ff622d891b5a7771abcf352d21d7cd5615a55d2fb149abe97b3c9ebf)))
(br 198
(br 238
(br 242
(pk 8 24 0x5f3dcf3f0dcf2779b5aa4ec19257897905e549fc2de7ef04cbc2f2cf18a4b2b933f7d44178bcad9cc2caf4b74d4bd26e305bfd3898a107fb5a1e8503a7a4dd6798dc935b4bcf3df0ff74123de85a3107068cc253e9324f3c7e46f28c73ce2dbd4472f339c4d6712f23f1b0eccdbfb8a4def73ae83684a6231b870ef2a484bcd8ec2f75d68cdb9ffa7ec603c1fd9d7c3aa8ecf0b154bc3f71a69565da2208622f3ba48667f518fd2f390a84d4cd64f2ad5e58ceb1fb9d2f0abbcb7fbccf31b95657e14dfe410ec26f94373b1cb09df8ab038ff7c6937983d3d4c4136160f187f7abad82c97a11565ae70cf0a0dd18aca69de5efa617909bd92f0b3a0a5e2e83e63d493d4ce5c61b436514dd129aafa9a553d212f3ff)
(br 222
(pk 7 19 0x1d66f4540eebe5e931893dee2f86e20d342d24d348cbeabcd7c0f49a8f24e15094d17dd76bc859e8a6f1a8b42d854f59aa5e385d7907aa3ffa0785bfd06a7b8c4e164bdcabcb3525f3d51ec9c3fcbe82b6c4ec579fb1118b78d4152f6989526653bcf01e2d098de497b906a313394d1db2a4c945e8ced58677f536f7cc5b7725e33a9a7bcbc8c5bf6ac4f17ae3e7)
(pk 9 29 0x1ff07f9d0ff4f217af66aeb293daf98f44bfd19abd5938b5e77e30e81d2d26f3390e9d8ade16397a9083d14db7c94673112a1ede167a92bccc53eab03198f85856f50dd5e5bd7f5f1ae379b5fea27fcce4a0f1879d7b351d2c5554d957b1dbcc94f5738adbe66ae5479881593dcef3315582b0f14d89e677826ffe34283c65e872073af973e6c18b5af60ebafb256fcbeef5ab7107af0b193da87f9e4e55a783c6719f0ff7f5e167f1da5b2bc12575ee2b52ac1ff186273edcfe97912662950c4ed667773895ffdea7c7ed5bc2c1e317912dab88d8a855bfe7587534315bcc4315039d51e36f944a776ad47bcd56425e8f539f0b03ef87f99c483a5e9e4e0ac3d5af75e11e327857823fde161fbc2c55185a33519c0e9a72a3d2616e9ac162315ae8482f4b4eb288f7ac9c0d099fe3f03dff94d33553526ebcbd078a8e764ea3d9a96f2e353ac0f3c13a5a0ad188651cbc97d1e66a3fe35056e160ac1e2a4aa8f13fd3fe2f18b655ac17f38bc90ca17db7ea20efe8ff8bd8cdf9085f74ffef93ea277753292a556c17a15cd547ad4ba5e4b7925788473e7e36e821d0ff1bf0e952564c94b662df19ed88b4b621e305d352fcf)))
(br 118
(pk 8 27 0x10d94f5429fa42b336e08f3a6f05efedf0321a14de3a068cf6ec9c66ffe55b7c381ed487d20b4bd3d75a2793d94785ea3c6ffe9f27e18b484bdeb230b12315abd66a7f7e931ef1a8131593c373c9cfe7ea481bdba1d34ded7903bac3c4fc3168c61cebdfc74255e593877a42c4fd158a6dd7b8d41f6a02a5e83c8c845ee356c8f310d455805fbf431f43df5825fc7f8b45587d6a1a8ac8455f85abc8aba69ff85399e8e8260b9780d390ac39fcce0856dad9f0701d626bff867922dbc9c19ffe55ef52b262ea366c4636d681842d7264987712546ee90bfcc47ea4dfc7fe9aab1fa77cc3f43e783c9ffe2f22f77)
(br 106
(pk 8 23 0x3fc9eef49e3fc74e90f0d4fffc835f18b7966a631d870ff863c9e4c954619f9c11cab9e63d65032acde633ff995f0ac0c9e86979185449ad3285474d6db1af8fa3f035e74bc9e9f43074359324bcc7e1fc373a318255a7d260749a5ea35efc61686ef8c1aca3f9657cbb2a79c3123cc67e74fefffe8de96338f50ac3c1ea887b57c25e16464f4f697854df926ebc38185e9d2d894d83c8cde71ba75f94ff891199c5a5bfe71f62f27d686a3d53de6a620e89799ccf9d0aebd5f7581e264fc98260d1ccab8f5bef8d78c381eab3e41a243fe18fe9343f30b4988d2741434a8b48b4f1ab8baf078d3df9a364e57c62950ec3c9e6ffe716e4c959f24cfc5ab5cf)
(br 82
(pk 8 23 0x1fa7c5e9319a18bb249fff19d667fea80f27d1be5954d3f197fadfad99390dfc0fe96786cffaac2d233393e3586d47ff267981ac9a88be06b37cae8b12179aced78fe67652aad98cb00f2a4c7e82c3eb2a892e4c936b19dbe41626cdf86eaa4b1826cd5e62d8832d9e239f199f754db9bfc35666f259566f927f3b0561aabe7606362bd9c84a18ce2da89984c0d77a2daf7ab49288e9fa74121930559a86cb66366c0c2f7483c67eb7a336ad0ffe495990f988f1b7a8f7c8f196d8b5419ecc5acf3f0e74838675eb2bb8414fa48fc315ddfe7f0feb76521a13bf1)
(pk 8 25 0x19c5afe97d7d8993a7b3d4e169e88ebc81dc856494f4bc921f21cf833cb074ac981e1bbaf0aced9e0d72662a6b9d718483e536eb88371087a314d0f2d0d44bdff4309ab940f9ad2595561743d6975e1c61593c742ac563a33a222ae155e67a7c9c3e4f857ab11ef8ffcf47edf57907d0a3b92071db91c2cb48674655a7bf3b623b8392cec2b4bd247f9f4981e7aa1a4c6766a4697ffc9519f9c339d127572bf44fca8cc67090dc1eba46559dc0c122d5d9616a104c38370f957292cec5ec3b89bc3765a275c932b36031f96af1a4ba58c632577a1bba59e5b7383f7c4f45b2c671d5d57a06510e6ac3e4237b31ea4e49bdcbff741)))))
(br 210
(br 118
(pk 8 25 0x2bcffc7ad1eca51eee863d439fdabfc4f069f13c9f14daac0d4543107d61ffe4ebdb2c9bff47a7bb83de65890baf3ae540cffc33f839e629b933fe06a1f24ff9f5f8dd04eb2ac70b0331282a2baf8cefef108ebe375e85279f5158de0e1c64bb3c0d241bbe978747a87a5efd24c1c614d98aad94080fba065353c6b933be8dd660a9889f9405ee0793dc6af7b7d2f1c2fbe8564bc1fe62ac6e0302312b9682a14df581ba52f19c7f9faf332bae4c9e652d3fe9f1ae4d66ba02317b842b357554b7bc5f65428b417f59c7adf15d82cf0e7fddccb261fad)
(br 106
(pk 8 20 0x1a7875d0387877fa16aac29b0a6fe4e33a7e4cefa558313f94da795360704ffedf35a5d7c312bfff6783e510b27f1807ffecf1f41134297d0f7c69f2af5a0fc1ffe5f55f598a870f6e8a9b2c50a07f8c7d75e682b31a5e63f92073fa6f6b47d5d317fd5f0a998fead2151a53e55a4cec4329f0c3385a3f4f07d3e157c64f93df5b2c98af99cecbe9d70c1570b054be27d9bdc77d29b2aceb79eb594081e1fcf6b37c615678cc54d9563af37f4622bff8b4aa75e64f1f55f598081a4d3e0d1f9941f861d92011dd137e5d5b255bdab6298c933f12fff0c79c3f2d0127870fc0d43ef50ff7cff)
(br 70
(pk 8 23 0x7619b7f96c4f759541e5a3a1aa38158bc676f83fff432b9f27930a6c0e62ffaac7fea8ffd535a3b7e574990956df0398acfcc188e31fe422dcd46b6fd26fb03f740cfc061b555d9f03cab3ff27245d950216a7aa2032c179ff8ed6675c916f2415ea15bcc0f0a7fe7c05dc2d3f41ef727a0eca198a0878e82743fdee2ae14561d75efd032628386b54be9ad26b30b4fbd2ae0b3b2e3fb51e0607df2a8edbeb3073303aea104c29bffbb89e2bb1c924e186293cf0180e49fc4f0edfa4cfc930dbca839f1261794d9ff7b96c4f429551e0665073f13e7a49cfbe396654983810765a92b355f7d)
(pk 8 33 0xb405ff5105ea25b2e3e0b4bc04a35f318bc9dc0f292d08413f6ac2d2d882b8c767f6ac04bb669f0351b0b556179072a5d328093cff75e51ff8fd9e2d6ac38ae0fbe5d1bdffbecc662d791a436b8f9dbf517f58f4d5ab31882a2178d27b17bcb61ec3bb8c310d7fdbf3332bf9ad0d5f0106275f6df86d4d0a8ff2143d0d26ff834044dbe73e6cbb3e1db327aca0f5580fcfb9c263337b7c4d834189f09bdf2adf0a6c2f4d59b136935557df6df9f97485394b935288d9ef0d06c085aab28898fedeffcb33f04c198bbe1c6fa6a0758ae9ad5f7d9bd08d62ac3bba39748566a25f4b12798c74d05ab0bdedd55be151fc9))))
(br 222
(br 82
(pk 8 27 0x6623872318246ba46ab6ff908d7261feeb8962427e6ff11d74fca7fd0a926ab2b98255ca5990ad84fb630515cef7a23b14c52398c7e1d26a7ce5346651fce73cbc1e823e4c3c9e9b6bca6a10ff46150357d4c4de8ce6ffff838fc8dce23e57f4ab0f11c625888e66423f3d41eff9579aaad2f57935818ab58854ae3fcf71888ed781dfc5588f09a7c92de35bd40e55c98de55f11f81c55d7c671fc546b0657379ee432c2d18bfe465587885660a956936f0781f395bbdeef20fa79b2889544383edf01e1ced266ff38975bad8768c07df12d53fc1307b320a65afbb80987a1dee3bcf8470e13034b3f10f11b39c121dbeba1fe2a210f6ffcf)
(br 118
(pk 8 20 0x3ac2a7b8ff2e9ff55ab905978c0e2f66a9e3fe7bef1fc2f59b78186213f7a1fcceb3ad5de6b5e8c1ecfff9b3ca09fa4acbc2b942f1b85f592be611e27e6a0327b8c48ed88ba70beb05fe6cd88f18e3798d8a59821c032019ba634d04c62462c4465a9ed75570afe8497d13f28c4f70d4a088f35020b7ad08de1e3cc1d3d557426b366ca0ad8bfe07a8c2a576799c1507bde6f210c6ec90ba1badd6dde59abcd259e7f46e47771ffeb6f5ef93)
(pk 9 27 0xbd97a11ea23f16c656eb7e2553c1dfc46f71e4e1523af87e7f0f0ec9b02a779e05b2a6ff7b7dff0698cd6169a5ab6ff9e98821d8c61cfe7fdac0a6bce0e4f9683ce42679b9dac2d3b9500fbd6af9f7cffd16fc331f27df0e9f5b1779cb30e08f0f653f0391a863d1181afa380087df1da389f3e23d1679821de50febf4d073941f135b36fc0c1a59a8dd471f83c5e5701f7f2616d661ddc3dc95deb3655a4c2d0fa7c45d3793f9c8d66ebc2f1ce8dab105719ce3d84c2d0f35b88676f9502bff3d5c5ce4f16872b95e5dcba7e93aa1620e3485a671db7e6f43c31cf038b7af498ab4983ebf4d44ee575342f104372c1c6e75348dbf6facc32ada3bdeac7aef23f5d37ffe82873287ca646abda9aef234a0ac19af88f440e3f097bc82070e33620723accc4eb1951cede6073f03d35de6a8793d7e58772637f5f1a47e82cae5797729f1d91e03969bcd695714b57cca7693421895bffcc63f0195c6d59dcae20a9a1790c9)))
(br 192
(pk 8 23 0x498725eae330bdf1854b5e5f0e351e86758dc93850eb4aca5ea58ce552ef58cdbe1c851c642847c9837861a92a3395685e727aa3cab4f62f86ef05bfe625293ca86e79949cce03967412f475032924987a75a9a58fd3d86e504bb2ae73a090be73d3eaf051a55572cbae8272df3b81a5e9ec9594bd498ce3f7c6927d40875e2a1c67017b94c1c8cf76fb292606be51e5d461e4b31eea0697b8a4c75a4edf1d52a49c9eeaf83e9acf)
(br 242
(br 94
(pk 7 26 0x12a852eb79fc4d8ed0d9b328a996f672430f2546c33cf1adce3942dd653f32a98992b263ac5448ffe532c2aac3f0d0548f7e18bff444f2acf3baeb5153498356223738fc3b0f3e4f267fe8b7f5433421d98c1e4f1d6cd0ce40c55c9bfe2ac4c32b6fff16af693aa26a8423de8180ef9ce1a030784d267e1c5b77)
(br 106
(pk 8 24 0x37c9eaa65f79821cab1dad88ab2e9dff59b1f57f0bd17faccdcf80e4d9820ddfffe329fe58c985be63b159a198f2f46702217bebccb10117a1e307d7bf36ca57f7a278fa937fcce1f42b742ad265e91f9f5e2783f3ccf168ff7f79c8688acd547e9357cea06dfa0ac63f8553d9f5739269e60bfa2d07a462c4e72b35678ff3ceeabe0f3101ccd3e11eba5592abeb895eaeffc7fa1837fe89f9eaf89)
(pk 9 27 0x5d15c3b7a313b9f4e42a6f2ad78ecd5f1b11680bffe42df0e888353e379fc90d8a54559f6f60ab5d635b31b12a0f234b23dff2dbaf57a70b169f78879aceef31f8b4049e93047aacc62227db31db9def2d86b20a6a2ae7c0fbd8bbdf43b07a7cfe4f499f411eab03ef619f9de4e1b9637e5182c462d0e02312bf2c5e95f18ffc032243e904ee18fbe9621f448bc31e2ebe8863cab927d59a557b16b2a1a4d5f0f9661b831b34983e58b3315588cb6ca760ee58d8ab66c76d61997d0b4ab079db2abd35b18f051ef9bd66d08631d8b5940dfd3de583898ab6f8ec05dc5f48cfc338c45a7a90a8cf8310e87ff15c7663432783d940637214f8fdff0f974eb315ec9efeacc0f420d8abfbd59af6cd93cf5011d97d966ff069ea2666d05a7cba7e0763922112685bc1dbfe2ea2d80f31b309cf2543dffe957c6cd85b47ef1686acf2eb2cbc33dec4f168bcba7e3abaf651f44788e7c79ba989d64f0c5189063ff494ac98ea1b4b4a88547cecacf0c45ec9ac47d4ff87391683c612e3d1b15edc8f1fa5e07ba5041e073380f3fc7e979410dd3e12fe92f472a33cc64fbed5)))
(br 234
(pk 9 32 0x3ec42c454e169ecec50a0dc9effa7aa8f579093fed85b91eaf2853d67a1a80c8d76bc9ea4c7e153d4c16470d9269eb5eaf285ff9ee03deb30580e7aaf2a3cf5863fe37f32147e0f55e50d3d5af3b12828de4088d3fbe5ebc13faeb4f6b5e3affbc107a6701e9252dff9ea7d6bc24a0809ee33abcbfa078e14313f51e51932f71e01a6b3c9eabca8f534eb3270217b0a7abc10a47afa214c9e7b3d54d782ffb858abc79eeaf94d20affa195d5e52a0f855e64a3ad1e3393cbd01fc9c33f1e80f7c46f757c6e06e5e9d679992a75c55f1a58f4fa1b565f4f707c867aaf24f03f8270b14cc67b653d41b7319e9bd941ebc14f670b57cfe8711e185e87d3e49a11d9ff758ed3eab0d48de5e09567aa7bf305ec45d88378527aefaa3d5f0ddfd516ac765f4f73859ea8507d4119c070334d077ac769ec1dff06f0c2f43ea68cef31206a8de4671f9fd933ddd60f54d070207df11e24f2a4bdeb31d0d83ae9192695650706e15dea49279b11ff436279d2ff3fe4f17a92a69414f98c461b4f8166e0a11e4c340692a6428500ef83e07f29fb3cff)
(br 171
(pk 6 30 0x23dd52a3f19b2b7d62c7a9aa3d6670b05f9a83d7829ecf51bd3c38ca0a7187ee822d7c66f87808f1d8cce494f52b98941b625f58f7c62d4e31411c6523c30596878c2d3389e3fd93a14f7)
(br 262
(pk 9 23 0x475984d2435c94b282074bff3f41d583e3b2ecfabe3a8fc1d66af93f2dc417c9cd9be4a6b1da54beabeca35cb711b27a2d279ce370fff043fc8f3524d5f0dcfaa0a23cafbd4ebc788e864f73b1e930701f6bc4dd7ff04d0c9e3b63dd62d0edce76540f2306ffec7bac5b4d33947be327947b7c6efe89e1b95617fcd9aa5e16afa3d4ce932938a97a29a5ee3d5f00d2e1509e9688993a4a8f5353d86af8c6eaf25588f12e0f89e660e19d539f7d5f2ac3511d88e2619d6c5c6acd43befa3486e2a7fac41fadc41a9606ca03152f18f608fc79938ccff9fe03f3216fa5e63e54963fd245a06474f06e96152f18f6fa866ff93c0e8e1b11111eabaf8ea3fc5f4624108ceea7f13f29bf07b740fbe2c71e13db75b4917df8cbd0265e841eb4f6f8c5f66c1e90a4bfa23c2d09a4839fe4b0bd95124ac981)
(br 61
(pk 8 24 0x4a98c086ea6ba9ac1ab329b0ae2e3d3ec47beb05e474af38967bcea1cab2f54d1f92a31b717af50fc374b423f8eb0ade198305f79c29fe075303a54ee0d8a83c497bec9817a05186e673e4e53060e55cb23c66bd611e7f7fd0af7118efa2f562e2627b8ff1506326cd438c7fa1424315588c6e0221a693d7bc0e846753504eb7a9ee17a2b243fb78554578cab1ee8c3c82978c0c1e33945d427df57b05567c49e8cf2a77255c2c0d554c6bdc92543e743a151ea627b908621f5f)
(br 224
(pk 6 21 0x12d8f782e24700e6a9f05e81463fc6707bfe60b0dc46620d8ff3dc67fb11d7c46233a58bd032070c46d2c0508ab21af9ff16262951f8bd9301cf27415ab06aeae74f49)
(br 83
(pk 7 18 0x6f9fe55a5bcf287fa57584dc4e167f1283074bff87fa567c3fc47d615122ac9565ff8267ceae297f621fe35ffebe4995696afe3c934f8ed455eb1455aecab7cc7a583d3dc7fb7c8463463f4fadabe047a8eacd3d9183b7c179bd2adf07715888d29c6b8f213a83c0bc382685941f162ab4f818751b17bd62c79ea420f659264255ca97a213f1eb5f31)
(br 72
(pk 8 23 0x3a225e37255b9df624a99c3f6b196f19f40e6c4411ff7c96de4aeacbc6a6760bc1262931d73b7c1cb62d9db88b6671fba8ea0e3b422796dbfc1e3aa31f848f930ffe4f540d52a4b6f96c25635105be1abfe3f2f4670f82df584d2eff81ef6dfe73867ff84c675453f939bcea316507cfc310d4701d6d2c6707c93a6dfe8292a541e55a821fa54d7fb8d43eaf4b65e34b092fa0f432232b4dc495ca59878ca6b139c692dae3432144c7ea60f549e32d9d876845b6281efdd37fa141e558e8ce06a63dfbfd9383b741a4a93422f842ebdfe853d4577fcdb86adf031b8314a963ea9a821f527053fe1790879214ccf3dbec4dedf3a905055bf9247039facdbfdf5c6b5f)
(pk 8 22 0xba6f2acfa09a60f0ce045f4fc82808db9412fa1babd598e83d6cba41091fef214ffbe9f98d7526ff83e79b8581fe4e650d54df627a8850f8d2222a08fa0fba6b1416f499ef1047df939744e54ba1e30410d52a650f83c7ab4711c23a0acbfd5c6b606e8fef03fff0196fd7ca23fde6558ecae7fe5a9882bc9c39ea623dffd6fd45f63c4af9183a13fe17b89ad5bb7cde020f1a14af4fe4975941f358fadfa0a7753494b04abd57df6202fff30b6adc4e616ca96f7b9cfe42d583e7eea0824b7511098e93cb628255a193f2848f07ea8c61a93141a601af95756105bea2bc672936ad5f31bec467068732a103eeab1))))))))))))))
(br 169
(br 161
(pk 9 32 0xe50c91ceef8dd64acae3457b3aabe4b8bf0f9fcaf014b25a30a81b5a9508d49c3a5b2b8bfeab3593ca201558549995798bf27ffc152386455c93882bff85f559d1e16ab014558ae7b14d0c86d949556f31f4672397a0d850ab3b860ab073b8372d241f36f3c629edab7a91e8933df55b95c2ae58ab6de50aa147484561ae8ba0949cbfd69ad4a6ff157ff553a0f143036ab4b55959780d0acf6dfd994cae4d04b1215325ceee24f359fc057b2f60c061aa4e4655a19e7128067de0ad79ea72db7c96cee4b9a0b3c9e3b2c5649eca21597cbf28abc855881ee7bfe01864cbb61de8a78728fd8bde56b12c9214a81f881b9c0739a25792e519f35b7efba4a55f62168ffdc6a9444f9919c2b039da5484940e58ab25c70ed44ca672528fc70c86558edce2adad1ed)
(br 155
(br 186
(pk 8 23 0x42ebc62ca032028e7efb3d8aedb9f77abc12397e0dc0231ba1ec073be715e51e015041df7779cd86d2f29745b028e73ff42d0f4cd5df6d78ac5af1584781cef1c964b0ee77cefc1ec0332dfbfa04993b2bae8ac4a36f0b0b52d441f1c61de6a070324f61ed1cefbce63a11cee27a982d6c4af2fd3dbfe6b4b1591c0ae98510a585fdf92f1d95fdf310bdf494853a0cbdad0adb603f7d25afadb7a8f37aab81f9cb3df28ffc333b4f254042b019af92f18b9c975f77259938ec8ee90dc0fd1f0c2bdbedfbe5fd51ed585f79d94959870d91d2a4f31dadc4fba53b8d72cfbdaf0ee1a3)
(br 206
(pk 9 28 0x9565477132877dccb9b49598de8bd798dcd0594c9d672c95578c9d7e32adacd752caee22bfdd62d136b5ec70211d3d97ad6982ccdbfed692a3de0804a6c64e050a9bd5f807ee0141617aaf9782dcabde07fa0d777fe0086f32c6c66d6257491ad1ba9380b2c758ddea6b46bebff9f71b4300afa0155e0d9ff98f53e0a33695454d254d37fbe8684b58b2d1e92eb25be82ba3f80aaeb3037debd4b359473ee9724ab70d33664fc459be82ca0dfe8dba546cfb85ebdb36af2e21bff806197c5b3d5ab5b2b8b41f432f9059692ccbd110fa097d47145ba6e479acaf3044db7f9dcbb941a921b3b06e16ee8bd95ce03ad9daccb3fba482fff8c75a4953b2551e9257bdeffcbcf8cb7c4f053c923b3a62216ebcdce2b9da18753c5fabc955f56bd18be98aca76e24a3a7f7dc0365f1a586e01df06f24af0ed82cd64fdb)
(pk 8 34 0x16c59b0e92967f3bad7a939eae9437c69ea9acaff8faf5876ca3b3b1783d2789b2fe6566e923870beee14df383414d8dd66772fddf48f38c29b17d9389ecd8faad83e66864c164cffd3d7d89d74d3352f4291e05856d80e0d653ea7605f0e06f0a2a6ce160dfee5764e2f664c16fb13ba8f6d86d49d9a91fbebad3d3a097feb24f99f32cdce2b8b59aa5b8a33b982dad2d29edf1bec549dd227f9b2a7aa6bacc4e73ade70a2f8bd65af2749d6df8507a330150c83c670b17adb18bcd47a7b024c8a842847efbac11e5a773d664eb73a1abc80baf9ec95962faaf2e701414ee865ea7aa68523c357d8a492b4780a60b3e31dabcb2a5ba09adff9bfe620b32b491c632f06c5e81d19410abcdd297b291d241a316d80aaf)))
(pk 8 29 0x1f70e92f169e6efb329e4cc32960add25c305693bac2f4f566a64e3fd47a5e994322ffbe92a3ff9df6738bf3a6663d13cc1f1fe97b5bf75353d0661d3e17fe27a3259d8092f0be6e76b58e7716a9aa29ea5ffc8e13c1cc1494b03ffad2e4796619759d749d0c1a469f2157e0affa371ff4f0ac5aa4e155b10dc0476feed8e32f73bcc7532624c8eea22f1681bedc417f383eeb2f9ce2fa66460286585dd42a7d8fb4c7356061c05c54df763d0c664acf4f8ed660d23df)))
(br 121
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 171
(pk 9 32 0x3bee3f0cea8d20f7364baf6fb5d214f966985e5ed284bef1fde78cb20caa4aee3baae501839ee11ecbce073f3a552d21de74bcfbabbe344497211f8381a5b6eda385abe11e5f9eee736edbd20eb907a423f4b2b9ee9fc70385e0706e74b2bbf80c1e847acf4d064f6a741372be8be9ee1e06ce80cfce53e0dbdc2f03ed9dc66ca594a4fb6e25c2bf738ab83e06c3d54f2eb9ca364efbe018fc1dc4070cb6d3c07ce4bd45939cef73f45f6d5d6f97d8627c86789f27e77f36e0fec94e18820cb2e74727c9e1f25356e725da4f93e88bf8512d3e65547bd66ab1e3fc842f9b710fc9cb32a20cb034312e886b1cda314bc38a274fec7b1d640c852d0ad6b7fa1ba81f7e417ecee761d03426befabc53c688af61fbfa7c9ff92138f7284ffb8629f106189db5bf7368b61dedb68b6e82592f9969b7fbfe8677a23f032107d2b5f93)
(pk 7 25 0x2a6ce16e275432dfe9664efeaf213550fd7b075925d2c1be5ce0af288e8db69e7eb36235f4ca1583956978be462a4bc2b1ebd2df79afc46dfda5a8055aa79fd7b83e2de47b8acfbaac7bd16d03ff6e56ff723d8e7e83e636da5484ecffbf8671d83e4f16f2b26d75e72544bb49f51250683c8c84ab96aa4b513b288764e0979f7ff2a54caab2890874793)))))))))))
(br 134
(br 180
(br 119
(br 160
(pk 8 36 0x10ab0b3dcfb9d4b5275596b40dbf0179a0a996d9327f261d53ff8991226b3dfc2fc76984e49d559f28ff8909c044deb09a1ea273a99131dccb27c6a06e0d2cfa96971a9ee934504d15a159ee353dd0c8a722a24e1426268fde6cf0aacf2e04f9e930995ed93975e06f34bc70eeab33289dcdf89827cf393eaf3199694159763fb71d627638eb7e453ab5ab282dc62ad9709c63eb05795057fcc715054ced429a679d9ca8993ddf7392c89c9eb8d57feb31fb5a5a4c6b50eb3e550c66cbdd024f7016384e2fccef892060193090abee9509cca3255262bd593bfdcba0c2f1677bbfcc8b37f0345049ffdf43013917def3323ae3d7)
(br 111
(pk 9 31 0x9dbbfa677189356779862635d84e26b2812ed2f16ace57ac4f72ccc6da9e098a834dfb904cfc3627a26330bdd61b31a9af359d2e229563f0d84d951809aadfd25d2a463709cf71f8ab0981888ab860f2ee788b8e09ffc269cc9888c986cf737854416789affb1c5acba924c9332e2dbaaac970698c9a2ad9e13ff14dbb67bf8ab3fa2c92e88ccc187d54c9ab3444ec123993254ccf7d98184c761bd714dbd55a49a084e1367aec8af90791a4d9b6b9cd91b4093cf709a9a865f948fdff07847b5949a1344e3b39114270edd64cb39e3bda8eadad7fdd9b48a18d4eafeab430acb3b2c9827f78cc93ff8262a0f04cea8c933b37d5b2c8d2f904e9e75156c62ac55b6311f8ab5b7fd0c0226a31eabb1367977942687975c84d3b1ef726dc76ff8d2b263444eacb274c4509598fc97592956e6339079a09b7233aeed26f7e396a31ffd26f90d84c4517809279737d5debd1)
(pk 9 30 0x31833eb9d9fdd651452785577322f2470989a2287eda4d499d58ed71d8b134108a7c8089cda25bf65936782777a479764d24c3b9b00fbd3c61fe3927ff278ecdbbeeca330a88b9e07934daa624134edd98fd63d81ee4c8a124f6b59e0f16eec1ff2674f9597dffe7cc441ecb27e247fbdae9a84d75a235fffbee4a2da35c31be64c26b6df1dfff3f689977e771b4a95c275c622a4e98550c67b6925594576da3fcc604d15673902572ed3c7609b698c36577bc2b7c93439268ff097980adb5f87d52a743cdbcb84d1144d1855d11b68a9dd9eede8bb5b0689b2b9d49a6db1c90e9b67bace4626c1e952bac8ff31a293f1c00ed22d3638e83f7c3fa288a75bf531f98292130613426b6fe4cbbf9444cbf31bb964997206632b8ffbe2f24aef48c8ef7eb84d13a1d98ab5d8d8a22a3c9a91dae72138492e46bb6537d5b3bb7e0de5f1930b444db98c044d935c6136985466c74367827fe7fea81a901e3b09b6ae326b5cd7b26d559b6482a0cffe7a1dd)))
(br 121
(br 111
(pk 9 25 0x1dbfea68fde609a8f695e021344ad4e576c797626cf59d321353d16139147c948621a4d18d3c0dbdaaac9ff6b1625fe35eb8a48c083c53d6453fa60b91d45e57b5336bba2d32139ac8a632bac9fdbb6f9366cbb0fc411d8b567de139825b7cb366f16daca26bff9ff6dd6657ba4937fd7d091ad14d7157f29a649ea9837f3bb58595cb3b41f3a4ebf78355859bd149ec8adb9b5d6be96736b59de45931d2377e81fff8262d9718862db7fc4e09464f41f03e7af5982a20929ba7bd1451534c889b749b36da65d4915bf5703f7b1d7b6ccba3eb115ecdeee222a4694148af7a8a99ad7b5c6bb0bd6c9aab7fe142af78ed54ea6f2bb7efb7486e7d9d4d0555ef3d89825895c6d558dc7624930f13f3c8c53ae2c4e94536e4c83246cf16dd81a9155e499ffa2f72ec8aaab32bb6b6dc8bb15c3555b5ee88a4193dc8c09d61245233ee65aef38bc7)
(pk 9 28 0x26d267ebaf78ec1f5d8a47e5b996792e0ac457183db44bc9ffcffa342cb9f68a498997d1496caedb1fffe5f452af4e9753fb7a31ba45057fcf6fb6f084fe24de75fb8eadf59b19389b2eab1113a8d88bc91dd9acab6ff7cae36f4625f59e4161a5defc558460f2cbaffcab42db06b365f44d99e456fbbe1decb96a7ebb0fd6d087e2b57a77055dd42ae2fa4655bc17fce769342910dd6fd5675392fa3f6b916ccba6799ff6065f4ab0922808a64d9b0fdbe64bf3b88d4bc84d719f61a363167fe88c73f304ae0efdc9eaddef6dbab30b5563627fdad975d96d9b135640ef60571d8c7a8847e4d0a6c98cde55c98343a2609b75d544f724dffb62db1ef9345cc83dbe29591f834c6dbbb3f44e0c776ea6f169566b237fcba25ae362169345fc5976269fd1655aed109a12bb02df00727f6ff83c8c4d6f8ff1655a28260d151a6e4dc9763faaeccbb6b8ea881849ca4d9e5d8b1fc049e06727ea4931f956db3a8b41ecf1daec4e09bec9ebdb3cfe12039301eb88aab77a624cbbff1f9ee0f723ef1c26ffe7559fbaecff9db367fdbc68226b322d5))
(br 111
(br 133
(pk 8 27 0x2e856be95e0d5af4286cde8824d6b9fc1049ad7ca1343c208ab1e3a5189b2e1394ca68eed9e65798824257030db7f841dfacb2e99171ed67b5c0cd6dff76952dc994c93a23fd9288d9443cd6efd327fee857e3288ba41ff91e398e27eb8186caecba654de613aed484d1ae99294303f8d3d95cc109ffe3fe3cd7c724d3de79bff79ffcd8b74c53e67bd4eedb724cdfb58a46cc747545346137bd6ada129967a5e49caaeace0618e399e1e4f62a53d7292f84db3)
(br 136
(pk 7 23 0x144ffd65d573a96259a29dc9a1d5574c7f6d3b86c4827cc26c33cc4109c366dc832772bffc7527b6d9709cd04c1295db27b8559350d18268eb517f4bc24eaf6ec9d670ddb6609184eab43020922a11144dca7222831b7cf55)
(br 106
(pk 8 22 0x479197d1dd15648b3e7fe130ab3ee83cffafc776d269e776b6beed6fdbd36e52a2099e83c1a84c8c4d1bdddf209ff89f0c131609990dbd636814c8570a42b6c48c9ddcf3b3a2d2f12fda4d0ab7afe01f945559b426bb7fc5aca72cf138da4d4a9f27e1343472de5b318e5488cbe1340aa848decad635f9945768a1d5ff3ba8b5835b67b12dbde6dd561d7e6c8f7decdeaa6b6fcd218bbc672bf6a14690ab6f6556e6575f96f5767ceda54de8c5146f633e4fcf909e2c4b9ad48269891567093597c9922aefcc456dc2adb70c515fd295b1b764ca8a41909a54458b291342735817f93)
(br 103
(pk 7 27 0x36b593c6c2a5706316d6db3794bae4dff0bfd6677121b9ee0d6279325d3cae3334131c57e4f62608db84fef0a28b116fdb6ff93c972c57189b19849a085728273919878caeb6b863db86ca517f65b31e540452aea3c99f7ae3d767824267b76519b1c8daeec42bfa0f09d9f9413479b)
(pk 9 26 0x8c458bdbf063fe397eda278d368bb4c69545aac3309535bf571bddc5b5275c31fcde52fe93d746777d3a8fa89a7a86a6ad455afd2f04c54e4de832682bf59343c136d2bc0cee72b2270ab7f2783cde7260b06532752558d40c273cd6c07ae16dfecaedd9f2b7266b66c1eb31352f0ab5fe5f48c25ae450d745f6e1348a937f10566ba34dd9be82716e4c9e46456bffc77efc77049f726775d45eb8beb3199567cafa359c9dcab1dfe514272ecd880b7e63aec3fd148cbeadcc9f649bbcf6158b35dfb74337d00ebb2e596565cb16ba2995fc116c89b115dca5973d7db84bfeab09cf6e130d74bfdbcc8577b1523cd91f766fa7705f9756e2c44f267fcdf9be8ce15bee4c26a5e158194f613acd76d769266d1fd56b3777d9ff993de88bc9c8bba09a3119b456fe9cb3c972c53de6cf9ca3587827153ff8e3a0b3d16cdeb9b413ffeb715797369adf663445af763fab766dfd0a83dae4b8ff3d9199b49bfb94db76c75d598bf4d8241f8905f934501997d8c6cf7fc4e27b9386359143c4549da8abbab324cf7a2dd932b326affa1a3027ad9e499f919ddff435a9149a237fd320f390aad577945b156eecf3965cdbad1)))))
(br 104
(pk 6 20 0x4d575ef5c6de1b07d943bc77dcb16f92aa59e02fb25584d7655f233ffa4c11d94589a459549b1cde9983e59dd5c60cb27e5da38c7f60d)
(br 113
(pk 9 31 0xeffe0fd15c856f3ae4609bfe458575e1d126823c117cef2bc8c6355ac09b935ed8d6fe37ff2fb86d15c607ce47fbfe466b069d9b63b19ba23b37982e69826c60726117aece1cffc27136b8c1f53318359e2a17693131feff8bc97ba67fcedc962121de79fc8a466326835c9bec4d03533f8fde08b514080bd415796ff937827d45aeb0793cb11d59d324612950dd9e3f7bcb7e606bb9270caa42890d91c5a13a185474370e93405f72324dac26ad8183e4baecc63b52278ff2fce44d17e3b553acb84e1ddddd01862ee660691ed70a4bbba54e4bf67a19ffb5aa26baf030fc749313168cc49eb8ea264f2919c5889679ae6622ef6644c9f80d10fc8ee99aad45699ae063a8e0c64d444f1609a26632bc742b5c606720fe1d36ba543f31bfedb43239ced24f3d3249c5933e6135142407746b0253331ac1a631b7444c8a33011456dd56a06f34a8bd7d)
(pk 8 29 0x31898d3d17c5afe9add6bf2317dd70f635e662d443a4d0105619ff0f0984ebb00a29f2cd97d1345dd93183538c4d459f7f77f0d77a8bc9489a3b6a1234be4184e4e373265f75cf38b534269ebacf36fa5735d1b7c041e866bed65c2713435c5c9806de8db367f016f8e89a721f22d26df1fa280cec499ddd82bdaad61783e3b2fa26beede1b3f88bffb7cb61b5ec18f61c9d14ebaed74ccba5909e2c1e86bb498fcfe13036fe38b2be8ed560199956608ecfe1b3a9cb1c33df0ce98670c243ad715c9abbba1354fde0bd6ca46f6f9143f672a77))))))
(br 153
(pk 9 32 0x55f716a2257ff741e458977d36cbcb3b69ebcc075c138422d3798bedb6ad2f0d834273203ae95ca093f29bf59e45917ff3a572ce46024bc2e967c300a4ac35f984052561aac6bca967853d95d9e86dacb971b75d1c1fb33ae756b4ae9edbf79856474a97e558471686056d9310dbc07ff0f92c47ff9d8457fc5d6a86cf615ecc6cb97e55ef82adff77034642f16cf6d83426cb8fcfd924b269166ff58759ebf3bb082f2699f3d2648c08bf9324d167f3f58f09396bb0c924ceef8d8f6d9ee2684b09152dde009ff7717f268dd6179fceb01078152ac7aac9937c0cb56b36b85eca023f66ab22fe2d2a2b16d9524a0856f37f4decf22b6c7ea6b4dabd4c83db48e83ec7b5d8516956fe5c269dd5c4b011207d579a8183ca326eb3d4eeb62afed3d00a2835b61363c467e7bdc9eed70ff3caf4abcb9ef79ca8ee2e305b3d8f3bc374c83c057991565aede06eeef89e7b81ffd876944ea8cae34a8eb6475ae57a2effb566f25e136f288f7cae671f0d72fcb7672a0fa5a4a1)
(br 159
(br 178
(pk 8 29 0x6b258c7c129ad656a4cb1f83e49558383f58d124dd0e57e2fcfd3b466f5092f31269b6ce0f17e6d1341e06520d526ee7257aac7c77992d45435aeb28368dd655934559cf829959c1e5793610c98a574857b31bacf52ade0934be17eb62daab09a64af390a9fac7db10977dbbe4eaa82a3e0bd128bbbaf3a0f62fe3fbe071dd701ee9854f5295ec1f2cf45aeaa57accb6d89b0ecbe3adf860725ebe78cae41cfe572975a199949c1d23565304c63e5205e152b63f4d2997c46a7e5106eef0c8e170e87e4d2975f243a726923e66994a89274bf63a58b6a85fabf7d6a2643baf5cd7cf8b)
(pk 8 28 0x4da6678735729158f2f189e3b975c724d2a89a7f4bd8edf4ba1ac9755623396bace7bb5a97b6a19fb96b84a5e0f35ccc74ab534db0d263b3bb7a2e75f7d14d3b8c664762a47fb01f6bed4c8d94d0cab6f8cce42f07dad59550bb1eea6bab9b62b0d6b91ec8fef956861c55b7e542fdadbd2b833a89de3e0fbf9b766c8a3c1dade84cf7298ab368ca6d72b9b722a4aae3c5fe7a5e99032e9d87624e6589917e17c622a974cf9e350b93d4fcf23eeeeb2ac134675ef3978bf5a499159f7c78de8a956174bdd217969864a934a6e453deeb932fb15c6e350bb5a1585e770dd44ab09234bde695da48f16550cb4fec2d8b6d3bd260f8eca744fb5ddf0ea98ec3d95c1e9322f2bd8874fcdf0e174b0ee186c8fae751897e5585626da8bf1da1))
(br 135
(br 165
(pk 7 29 0xdb9fc9ee951e0f1376606452ad85766f444c68613069aceef781f3695305118f826ab229ac2a589fc24de86b50782776c32c07b3d592f3cfb09c3de511a562c5d872da390da6d5e85427464c6955da2c5c775db3ceb1d010aa15cb7f90582726d053183cfd188273ba3610bbec970d174cdf37c4eae45a1)
(pk 9 31 0x1b5970a91825c9dcea06a766421701f6a982659daab21bb06d815589ce5a6c1d5e89673b4482664961efb459bd8e155aa9d10276eb98f63c31d368e5c12bbbea9a15798ebad0c85975a95613aed2b841395b5660f6dae9fd5e875c6fb6ba7b2fc2f3a95cb312cba547576b52130d3433bef855c5a39ae2ecbb023df2e8b2e6cee20b5df48a29785765b172cd65c95f6809d747cfe57dacbb6c258779ed1703e502ebb63ed02dea6a594264e3a4709a9ddef21b3612ce9ace64edb3dba38eef9ef8b0e76919ac0cde7574b7d2f6d90b28e91d4c2a0298a2837f2d66775edf61391dd78e13da6b14e55d534345bef54fb15c1e588b675303dd8ee8fff48fbfbee5d835d1c9d2ea783c4b2f2a217d58fad5ef1d18aeaedf7032cd33fa1af64b0f8e1b65c7c48fba2bf0bf79a9d5036d2e966d0c82873362653313f8bfa222bb92c4bde8cc59165d8d065d5037484c5fd31d750ee4aebc583dc7f5645a597e5b2891f5fba8eab57994bde5fb903116ec5c956118aa89c2fe2f7ca6095fa390e78614f4eeeb8517c2eba060e0f233bd9474c3b4862412ab264e77c4b4ae7afe3eb55309c8efd))
(br 163
(pk 7 28 0x3f874b0e1792f19f7e59a3818b6e4f5268a660b1d947edb0903f64b36fee4ccaa754eb6b01fae48924d4376dfda5d83c0c8497f7646149edf322c563a1500aa60f7485d9a8ff3dd5ea5bec03976fb690854e576b59924d778f2b933ae4cb6862db47c372bd3d95c1bda1d943d6665aa91f02c7accc66b2addc6b95)
(br 165
(br 160
(pk 7 22 0xb55271d169c8e4c1cb8748f98b6e3ecabf2380a93b3647cfd256a29a62630b9dd264c3f0c64dbd3b870e8a926692913859871395298a4a4e13414ee1bd12ed9b6c4e3f1a5adf79254c2e0297fbe12063be1c690dc2ad6a5a337cfbcbe1)
(br 164
(pk 9 28 0x9c6ded499dc1e09db4db49d9763c9328edbb32ef524b78a2f7ed2bd99b6627ecb32f2aab4f467052c1963aeb65032bb560f7d925f6a6debb2f61a9535b901b266b758e81b2a5576bad593db31fa307ecda2246635d59d10fc1e58d81e7ea554ca413bb8a8536675090a83413b93b87c6d96571bd1106fc81aec773c29abf967ab560fc3027db369fa3366cdb5a5109dbc7fbb2ee0a5706d62b8c0c1bba1c7503a19ddb62091a87b4668b7e2e36ecd563909d4d0cafab144fe6f5d8bb58eabb1d69fd94cea1f0eb4576f783b7acf3ba9a1e51bf0f2409c09fdb93df504f26ebdad1d5b633a321796c2a5f9ee627e94c27014fd87446b7aae3379d6da0fefcdb27857ec56b6ceb865593c2ad68fdfbcb8750ecd81fa79e2ad5c09dd6485ed6c2e77882fb6fcf53aee926d6deafc0f66a7772c5f977b61b2c4fd415ab2edc83ecf951324b6f08b33116f6a9a5413afd24fe39dbdf)
(br 145
(pk 4 11 0x954addbb0acb3853b99bc2924f0780adb)
(br 188
(pk 7 21 0x35aec26271faa56a860f3b8572d62a67e8bcaec4e2d23211d63c241eab2ecfdad7d8ab2496c49e3616fdacd4c4d6a1d9fe1fee43bcf09295f8eabb432bad50ad683df67702a54149dcb07e1)
(pk 9 29 0x31b6d98a4f6bd0b444d24de571aecc2c44f1e59a4a9126266916c3e1b86b5980aad3c15eda5f2c634b14c9ca817189be8b90276672740c96a394524994b29fc0c1a636d6ad4d623ac90dc3bb375a54589ea6f319b6cc5a3aab4bcb3098ea787036b1cf0571f5020f66a2ab21239485c5590949d81b287be0ab32956e3483aacc6da03243b1b0ab923b29655ec2edaa6f056c49559bddc1372cfba3584bd107fc106c3058d10d9fe59d5666b214aaeb6cfc5f9ea3d40a477820f391c9d1d47f8bc245fb5aeacc85d602522ff356782f415bd3b0ec7fb3509017d91a84ecb8b8ef558cb8be5e27b27b961de5130107290b8245a42ab2d99f9704c3b03f580a4c415eca4def7cb03b904e481c3652ef7d81fe312e49ea0f558e4e855c94203add98db073b3fc3b12bf2892cb79443f18e81a994809fcebb335ae849fbea4bc67498eca656ec14e5df519796d60d0ea762d7239f780e52764bbc14998cd60d34d9d41a09b3b2acc70a548f25bbd12565e2fc653b5307db762af7e1de5f9dfd89786393f460389c558fe77db2c2487db659dd49c671693552299314e790927ec2cc3e9555b3ef64b86dfe1)))))
(br 104
(pk 5 17 0xc62c36baa44ebb3ab695c1ed74323a54da761309)
(pk 9 31 0x14afc2b3275e3523efa9be2e5b37ce5fa2fe7a2ffccee2fed4951595c520197b4999792a3f493d4b6da0f7617e04b3dd8df5fc2a7b258ad54aa9e2fed44f153ce5e4bc2da7239614a96c0de6aada5defc39f6fd3bd337c3c528b7980997b55deb8a6bb59d2f27be42ad78b860a8bec260b0359db6860e92013f309889c27afd1f1c31d56542b4c9c1068fc0d0cef1675940e492e9690e72bb4662c5d81e2d7f44ba996b5f6b3b1c083ae654cbbf45dafed4baf3da5708b13e5bfc7c050159d2aaadb0c7dd0eec4e2543a7f4c4116b2eca1386d2d9b23836b8981ef3fa686dfc73058183c74e096cfd4bc45e3ca9cafdb595b602892ec2edfd56480f52622bb3fb6e341bda7a7513ec83d190396172aca92438e83b24ab76065dd33aa7a7e4b4ab56ca7bb6cfe06361a51c8f8909fb6aa070c29d507ed368196fcd79256be5df4ea15862274cd9c53078f8b4b2b14b214094c185fc247ddcc27f9bfd24628ca78059bca05f963f7f03867bd245caf436a72a2880afdf1a5bcc5fa7a938b40c4c58cb85d952aa50d6709c3f264b014fa9aef92b4fab2ecd9dcfd382aa75a21396dbf4652a311d3b))))))))
(br 170
(br 180
(br 163
(br 145
(pk 7 18 0x9b74c90701f5ecc3f950f5b38b4a73db47f496b81a427f6336c14d7a649b398f2a070f03ad8052556cf29999f54a77ad5d617a56f4495b42b27d98c66762b3595257b4dce21023f4ab3cf7992981f2ad71fb3cae528d16808c7275a6d2907016b4ab1b)
(br 143
(pk 8 29 0xdee527bd1d31bfa0f6fc39e75b6d7492f5c2637e78e51c2a426d2cdc849620c09b31d41872918cf50a81c912dfc0dee550318c5f72df80438d83d566fe72feaab3f6966a475ce3fa4f5cb30647fb2480aac12db0136dc9264c8f4496215b49b14de4d4757a982d75ec3662d5738e91dac1bd496c19ae29929693557c6d6011aca41b91e0dc05b709a0a35b052a0375fbdd0474fa8840d7b516fdef2c55405f635ab8d75e8b6ea2ae5664758114c98e93da8894a8353c2dee2dbea06eef1ae4f5c7b809687d46fe62906fe59cb6db4abde4b33516bb94a3de525b067b9d44b5544b2e41c07ad73f1)
(pk 8 25 0xf0b5e30e3495d1bedcab292c406e42beb12c1fbcc11c2cf0b0e7460b7896da4d294cb6c2acf6b95ef8d671d7f1ce51f53694b295cd72ca6e475d9833ae3409943d88f6d53ac8db564a59e7f6bace5784968021c741a1335919bc6fe2559d45aca9684588f78365e57f4cade2f72d564bc500d92104995ceb8d79535f6bf90b9e32bbc4c72740226b6a34a259342a7d5322ce9977aabef5c1581215c80c1dd47275cf08f5d693e4e0d8ae4c06dbe203b5ddeb5ef8d9e03b38e4ff651bcdf870d8565e3072c1581f676da6405aa25cdf1a036b8fc48d6db1fc98150e3f65210dba99e0f212d7a8b61354cd63fe5b5c8eb2990fdd40c370729d9b6c71ac3267d9d33d246127d9f2746cb03ade75149)))
(br 155
(br 145
(pk 7 23 0xbe4f2e8dd448e8d26a14cfb5c9adedbfd8f2bc1a1598c0436dd27b17dfe495e46490d15cde5bcd8390a4f634a0bf243c27beea6fb938a23072966c9aa980d9038f6012be54d7017dd8f2bd98d70e761b)
(br 135
(pk 7 25 0x1667bcb5da7d5b62b799de13ae5f9aef53eeae994a25c1de6baf7a99d854a63b0f0052a7895d44bc43b9eae335c1f140f9f1345f89f6402a509aef128936a302693d34ebd7166db4f94fbcc9c08e9d7134351ac9ec78395e025226b6e7b2c2d95c9a0295efb93c5ab21f50d533b0ed184d3de77949ff313)
(pk 9 23 0x3ee1d71a9b6c981f662d2918a0e0f1364d43d91e55975cb23659532cfd9ad66539536e6cea599d4383746267d88de6841e6b8711ed07543b482d8f4c8541e93b37240edfedacd86e4765293363663a259bec4f427dd38d3ac9726477dc7675ae89b3649a5882475a85e4178a0f29a4d2cb64986a0fca53f32ea3035232da4c2d53244f42b6630dc26ba3b069bde2223e7d25f83c2b238b63662bdb91c761b0ad4dac4b15a91267794067a3186e4f53c2405263b8d12e4c2f598eca6541275fea4179792686c520d4a7e6950f6fe3afcc4cfa83c6d26c989f322979fdc0d29423a46f947c7b423d3d7486efbb3579b8b1e2d215795d02967c211204fbd4929d615598ec3d86cc646db37a8eb852772a12bcc6e762a4e47d274d9c523b9316c08f92943dae33b1628355986cc623d737bee3b098b5ac42a56dbeca4d6c98101e637d9f500c452a941de3707ba50aff64b2273ec768041ade32b81c0688d6262bc9bd6bcf549a59f59cbc7)))
(br 165
(br 222
(pk 8 27 0x1741e570acb0994c9ee5e501d8d0b8a23aa1bc3d994dea6de23eaa4ec0eb8d4d722984d776e78771a73b3c8d765439dbf96dfef7aaa359e6f7d9d92f15c4dae482ca4d893c0cb61dfd63bc11e074c8e8d0f6792ea94f88091a96e4249ed2a26008b4edceba7f3a85e26a1c0f28e7028243bac053c02eb4f51999d61b23068e41e8d67ed7def85d0e760f292dbde8503898e6cc0c9f2467bea72ca06154b3f0ecdaef1fc992492723362a54925a682155508f2544c5983961b5101786f32df627784c82df19fd4dbfac36f583599b7513f8173803b406dbd6e75523926986d1a134f11f10b73c7619ce34d2911d09c4ff4a809de4b4bd2405b7939f)
(br 242
(pk 8 30 0x1b689beb37ad4c6a775eb3e8506c53e590accc66352eadb7e0d23b1ef57f510de95f355211da99987633e279e793e36530772c8e13278b5ea13af6a2aa09eccb606721c7daacb1dea62606a25bca015d6125bc9e6f047fa885471808679c8ecde88aa86dc44d89f267c1ab1e63542bd41d489ff375e8640545c4371fe8c950be339d6e5467c0438e4c0bc1eb1e7f7a8cc760d07230db3c38f7c24c2d5aa7cf9bf66f8dea3ea8c7ac29e61e02390eca7e4f9c93f9eca3b16cef0e7583ef8f53f16f221399337f2c38c8d71f38337be591af69784e4b0646ada894bec266d11f9cf81e1a93edbbe5317afb12901915017cff99f89ff3e727c2ddb9e4287e1e97a7b0ec483d7219c5f105e6953a90c9feda0f26bf)
(br 216
(pk 0 0 0x0)
(br 262
(pk 9 27 0x1754d2ae751358365a34975566fb254e44ca62a035c9d0371e4ae79d9c16cf3689a5e4f23010ae0a4a065b3291125e02d61b8d6e74f59996f641436581b8a08f2513003e694c60d5c6cd8ed664762bf89e4a1ec8ecd8392ea60d4858a60b781c3d2cc26029de3930529d1949e5a2a3bdb417a552739211687875f9eff014042b278e84c1a0ee2caa60c4f07e79e68ccc0de5a4a911ca51a9571a8355af3d4fe4d43dacd5e41ee77d86d9e290db9df0e77cfccf292d80909c8ef13930e3168ce97bac7eaf2df78215aaf9b9d6616b32fd7191c7a9b528343ec7afce5abc856415b77385ae4738f3ac2a0d4ea727ee351cd306e2082a446a92fd3c159c982044f132eb6e6f926d16d8a73746c760b7cdcf9e0dba979c9198b4c1613678dbcaaa8eb179fa894c2f6f6291b718b6361f936493b1bf899e67a57f1dea7ce7411e3eb7e635c6e3536b781abc856aa4a9f83536d3713ac15a825d53245274368c4a2ff883fe192f52ca6ca80a02252192f5de3bee30ce3fd2a2b1b7522fc7f8fdd60202ed939f)
(pk 9 32 0x7104d4c37ca2f4ec2404157793d8f023cec27017824161c0e0196cf92071ea260215c14940cb6493953df1c6a2a0ec842728761d66e51a37996eb14f78ec23c057bdfe554f3fa345bb313d2e1eb1a0c6fcd8fe4b84e1c15b686cb369cbc1cf2583a9a0f67823e153d32a541e81213cc4c416580b684d3cf30ac13778ffb41d4fad299873d696f04fe857f511657db9df1854754801723c0fc17391f683cc60d4b63303c9466f9c9f83b963f399396120d47f854670ac4a00b25b54833ae982fc557aa682495c80c4f158112a12554c944c158c9fcdde1f82b9692de09daf1d80d4f9c13396080a8bfac7b105491fe0233dd4456bd4dcedb86d06946c4a44508b7906a15530576bdce13af24b09f1a82096e78da72f3491fe0d6bc247633b3d7e01904cdbcab7e39a633826ef136751b73b73a89bc6f67f133c3b131b04dfce8de9238d4e16132d45482a6ca497ac2f57ee3536e0c159d1486aa688423c1a810ce7637f386d1867128cfb43fcfc9e9284d0805c8ebce49e214b5ca8c6da553ae7711f97936d1939f)))))
(br 139
(pk 9 27 0x14c33a0b0142a994f6e353bc94b5148f305835d619d3cef014c93d5a7cc5a5f56d86725adeb45c68e261237b593d9b010300ade52934d9be5b9c9602066c4778cf1a553f28a36982f5155019759a6e580a9b91de393b950418d04d1d2a840327bd4d6db390100cf581eb62ef19cf72fd452ed27184cef514c9f56d8054f3a329d7bbcf500f596900cb90cfcfb477c2cca358d6b663aafb0d8a9f110868e7b53f1ca5c731a7da35cea613cb00a338ac4b8ff2cb62d9d3dd054c9edf6cb555362d8e31fd114cb15ef34195298a9f54bf2737f9059ea42c74141b5b10e2af6630d756542de53f1b729ac187f1a530a8d6b694476d56e3e97e3b3d5de4050bccb2a3621fd3255fc5b5332fb767d137e41254a689a7a742ded424ac6874b6953500526a6bdade80cfd2a63212dcb751fc692914c444da35ef0ecf727b6c6901963f36e6f1ef9e1fe6df71fcdefb1bcfd099e1a19cebc7531d6783c269e834841c9)
(pk 9 33 0x57a858aaa1509d328298c7d6fdae13c0e54fd94261dd34935bec6d427db5aa7b68d4c8d72adfa88fce21dde5275e57036b4270763dbd1fe95282e73a849ccb251249295ca88ce1d04ce19d4a542a033bcfab6bd47f614fcb3d3493441c64e779acdb0a96191ca652fc783beb73ae3750355f9323b3a36bbdee10d9d0a3a7b8ac04df71d3271ef26d8a8bbc779d9f77539db02f52bbc77c297e0d4f7390acea39291e3ff8c339d73d8e4bef8d49c1dafad1defb964ed5544eaaf0ec6dedd2f0acaf0a982df76f5ad5ee93b7edb3dc8e632906a7551711ad28e8761df18fcff0ebc4e7aa36e1ded7c6474c92855ac7afd8e838d6aaa4067e1fd1138e067da7414ca54271d4f5e67615a3571a99d7bacaf4ca9b7e13856951fa7a6dd8f07965975291ad13925b25028d69283512ed92548fd2ae704fc71d941c0e8e3adf664ee796b5657139cfc3fdeb3647f938ef7c9c1d2a92e77dea8a688ef62bec5256438d952cfabe3073a969015addaa4ea60d024b2d9490bce7115a89d40d24944bf193cbfcf)))))
(br 141
(br 165
(br 186
(pk 8 22 0x1e6e74f5b63f4280f3f12fef09ce0d26c50190871147ee7df779c9d63f0d21ba54240e593537c38c78a0f650faba83cd6c56137b7c7facced18f377b9d26cb7b1de3bcbf3a85dfd7d584e5f1e3e887c55ed8f0793c7fa9949fd26b54f5f1b6df6859780dbbc3a599515ef4bea8063ff14374b2fc77a125ca92b9a8fff19272f3cd3c8c267c35afb3fe5779d79b1bcfc0cea79c6bde6562a11310e78fe941f30dc673ddb697b5a1588ced8f07a7a4fc99278a19c1e4f130faa306f382b39dfc948439e6e7e23cd0adbfe9fd3f748761e0e424fe3c279e05)
(pk 8 33 0x1ce6b1261c0e5e3523a0f0383319bd5e84efa8e70fe6bf599e61a07b8cbc62b1281ea9c8191c072a2386acdf74cf337c6966722fd0a4db629c9cfbecfc077dacc7ebf17027d55fb6c84a43e507ebf06be31fe1795cc64f37a4d95d403ef83cc117d1afe8a41a851135bed66bf1c2e7d198a05610ff0393ea6573caa1b4514c4fafc1e75f6b8ce09ea15bbd0a42eb03799d4050bcae261bdd4a4e90585dbf25c9a98caed68339d3192e1bf59553e7dce0f3f90b1e739faccb1030fa9d1fe5890b5a3f59898a227940f4527ceb5edbd49dce3ea8a4a52589fc0c8708f39f12461d448768cef2153610fc4a68ef4f93e6b93298716c1bfb46759d688948d486f0f78caf2bc6f93f3afc05619607511d2963c26b37da15ef678fd3e5ef8c9))
(br 163
(pk 9 28 0xcdb894badad9579b2e15c59acebb217210ff964b7f2c58f022a86f9cc1513ddd6d74685dbe58909ff14ca7ab2e4aa24b85d67ecdb7da6516a615a8928e0f59fdae4235cb2596bf8e50bc982a028becbb5a58b7d1ac79ad52422aa971979fdd217cf389cf8f6663c908de77f5d6d7217d96257ac9ad2f1d958f064996aca3eacdbe6b03953f0fae38faf165c3c63d959a318f54a48594f5631c73c4c1a1ad8b27b4ab30affae90dc63eb2bd2a31f8249832112653634a542ffc32ccf62e3cf30572f3f0982b6fa5878ab94aa532d6606f586d2ae26de28c193facb3579aa95fed28975c7e30419f6840f5858e65d4856fe83c960f63a6a7d8e6a7b9ad75e0fd710a3c6b7dde46b098ef52541b06fecfb7a9ae581982c5719335cfcf78e172cd69e982df7821a4b0f24de684481795fadef6fc3ffeb5c9a8dec56b12d16f8c7fb523cd4e507a30bfceb0a6d7e50dd507a72635981919d78e63c64ae63bf98ecabd94f826394a10567e0bc38d5b8d8b4da9a352a828565242235a32c0ed)
(br 179
(pk 0 0 0x0)
(br 160
(br 186
(pk 9 30 0x369b38accaf507a7f7c1157694abc13f0338929eb8f9e4f4da4943a5a55e080b0c0ac0ba4e1657b3559de63719ce2239d4941ec35f87a815f65f85603d6758f5b3e3ca21d71a9a49fdfb3face7b9d8eebc842e068d4a9acc75259f1ee2eb4bd693d3dd95d2028be58b1ea23394c289406032d241cfb3f1ef4ac6a7bf5cc79535ea87b1c5d6320d3fbce6bd1120389bcc0f8f3973bad1a634b4f2190f2994cf3e37ee7212c4fe8c81b89ea15a93ff4faa63d4f40e9e2f8ce130dd8f4b75e5c8d1d89bcc1653287aaeb32f8e66d549ad9caaa50c6bbaeab150a4bace2fb1dee7dcf4cd8f7aa672892a54857e5517e065802e7b9c84fe06ca9e98caa1dd7f18058acf073fc176b9fd2d2a42e707122aa992e371c050b835ce956b2590a6732e298cc104cf4840d873f260187df)
(pk 9 29 0xb3ef94eaa1a58a448fc74029ecf855ce67bcf2e37f1ef36b09f7d4a3edd2a6fdd51a6c5543fa144962066f6791d1adb5a8c5eb499679e9f068190ac60443027f927cf4c4bc73ab36951adbd66920d1c9f90b545f0abafccf792605d6498975e9663e345c67cfa49cba5ceb29e009f9f54bcc6a721763c2a0f49e43eb73873a465a6a7a93b49d31e7581397383d429bc9e09bdefafc022f85d9a86e241e855fd318ce4f6d8ff0ac87cedf67807cc12338fcc6df27c2803273ebf6124ceace82dc60bcf317db6faae34b2bc15f0afa85e040a2fdb6f3593f95ec76fc1c05130dea584c60293d660dd50b819543b6c5fa4cf565dad5c60e8455939f0ff2985c8e85c7efaa3a552aa99f1fd3f8f2c9fc75975c65fe3815c9439e67808192b8d54c2e3a1380b0c67d90ac2acbb5a57bacbf433cd0c0a27c4299339c39571c750cd6721213d7))
(br 186
(pk 8 20 0xbf95aaeb5131818350c127e71426de50b9648438560ecb9eac792eb3bec60a9b3eb73ef1dd75424d66280bed9eca0ccf37bee19ae1a38b28aca0962df83cfe42eb35becf5030902a50ce778e127db5825f53cd287fbf510cea42e3fa673fafac33ef5ca72f3dec7023affb3ea176fd7b5101b38a7f61fb276b4366b0191d9410ad8f4a83c0a56e1c0f42b070159c2f0d961eafe7f4d072a985cef079daf612061789717c7efec54d426b9405e25c6c52a97c77f14685c7e0f03e3d0bfd663258345f65cc60665fee18097ffb5525e56298c5f7597b86c102eeae20f6b0be5f92cbffb67a324f744d04c6a5edfc0d97520d8d72cc684aa2fe581b08fdef65959f)
(pk 8 27 0x2aa91d79c020aba8eb8f79afc63172ab1c7f83cb18d39d94fcf796c25c2a3b1fd5753bdad31858ba94e3ca60f883fa21fd52b962b2c70373dec25f1e4f80acaea171fa883658c7afc2ff3c5f7165c95d618ea3ad50e6d956540d976b484c60a52a8e3beec894392e38819f2c4532d0c1b84a6a55bf510bb8b3d2acee70e37584e0473b1d7e2fc4eb3a5e3bfcdf5128144bae7159c201a4e151eef51d04ce9e8e77d4670ab5d67cb8b625e3a7c1df571210aa7a33eb47274bd3d19c85cb98f49c1c25517981014ef991d5c6d88bfebcb622fe676903868facb43db3897e19))))))
(br 135
(br 186
(br 155
(pk 8 20 0x1ae4d7bd95749523c2d7a6fb965ac5f968a7ecdfa0b1a6e93b152a52e2fe25a0bcb8a7168e75899ef4205d4cf9aeae5d2ca7c9abee6b3a8b8af1374a54a4a4f660ed73b12f2cee8774823fac5fdecb3f6759d04053bd977994117f940ad48420b5bd716c40a1704c7c1eb54a908e0979337c7bef2ca38051e4f2a0e42b2828c58f408b96d9700cf9ad48ea4b51344cd74b572995f8a5)
(br 163
(pk 8 28 0xeb3d4f7d3c2338beaa9e8949a0601a9936cceb8b7c63fd974bcaf3acefe9309df8e134b417121d79b2c5d2c7074bf08ff1695e1261428b039604bfed964fed66383b93de217bc9a850194c3b94610adee923861670b2be10731dfd9e2542b3156176c85724691afef785cc14b61064b030ba9a30231a2247458a78439d5f69e9ac0ca6c29606720466c97c2fe290701416018525a0c8b68729d25a83d7)
(br 160
(pk 7 22 0x9ed61edce25e78eb539ecef792a8d216dc33cfbee091729e6c416b62cad70bbcd6a1edceb3b1efe598625534379a3167b30aca45af8c9e34a19ac8d9b710625016f1d4fefbb5c0d9e423491d670eeb119743ba58f59d8e07eb2373daeb5df00b7f2e2cc0cdf659482caf234313)
(pk 9 25 0x33d5ca58e254f2bccb8166d2a1fd2a0f66d2bde26cc60ddf3ac8c1908978f6659f12ae530872eb5984cba52fc1c1e705cedb2bc9eeb66c2eab642ef990cb57ac510b845c574613c5e7acd83c03944b5d4a447287391fce2457279ea0f59caf1303a5798091aa228d4a91bec97ba59e7aa8edce035fc33f395cb34a077a85c4bdec460f6b3a4e9753b03cf58d12f9e7f6acb0e4e947ff04f51fd6dcf840f6b075ecf069bac3d82e956a0d96017a41c630b0ed9766a4168fb9dea075b25e292f3c1747ca16ecdcfc4071d5f5282cbb3cf537cb424b35967bfc1a46a10bb29183328ea766f552bacccd87a9a540c4c3eb2c764bf79fd42473fa26060345f7c4688ad88c771ae425d113aa0b2a4a01ff58f098342efe6f298eff31b98a2f48265fe306e8e19ce77fb300f0bace408a78788958a4d92dce95464b66d8a1339f0d51bce9c53f9d89e267c9ad7))))
(br 176
(pk 4 13 0xc4c04abc79de465b7bc4d4ec8ae91d09)
(br 165
(pk 9 23 0x5c6d68efa63a424aeb0adce533fdf19e604ae131e0bbd3e4a027f8893c5fe3a3fc852f4fbe32f54d7584e53153cc4d8d4050f54f9092a2203e60d58f4bdbe1382bd7f8bc4a1312ef6b3f3076fbacf3720144e0242b64b2b808b92c3b17532535bbe021c8aa34946fd30e0bcf93f8a650609bcc1c0dfc858c5363e706c5ad962f2cd4dcf3283dc68ebadd2cd9091c7205f3df9a557a238b88d974c9646b0b27bac080d7b3184edf0eb601b9652795619c25be1e9e87b37c3908f7ad56d29e67996dfd97d66507b8c5b67a3275030ad2f1f45bf31bcd34cfe9193d2f3974956eb023a9d8fe4b3b170eb2a5bac76272abf41407d32d9c8e4ba273e2da119f4c093efe2dab8cf6f0e55ebccbf60c6768ecdbde5b26aca0e4fd3171c9fcae075b061fd6d2f1)
(pk 9 29 0x299f56db2e2d03f13a7ccab7dcfe77e397eeb653593c2e2d47af9957164a778561b8be74afcb657759c9840cab8fcf8ec5f9d1d39f0c3b4a8e23bba6b7dc372ea556e9663e34de3ea208edc482cfee3d46835533d6c778ff1f5f8faa2c05382868fed95e9e7dce83a4ff3ca2625c287879e3b0bee9ec74ae863bcf25df2300cb79e779ac02ba79c74f53ea5b3f8ce4bcb6ce4f5d2704ab213fcb0b4e55e2d27af9b2e3d5d2d695e07c47d63e67ba566579fc5bb61b8fa8b8be779184db4bacd72a8a2c9c93d9b59c2ba45f6f80a97ad5e6a625b9799ad6661df33f9c5f8b7583b5f8bb2997657999e0c5f3bc2b2b92bace67c63f1cab654fbcd6d0c8c4bd321b8b42b3f95efb214b06ace15e6e912b0af365b517cef2ac8c2eeb45022fc8b0e0f423cfec2451263))))
(br 165
(br 139
(br 186
(pk 9 30 0x61297b796e923855eb9652e706f9716b7f36cf3914dc5be4c4f61bcb06ba48e2f4bf8d39cfe55d7a2530476ae4232eab59be31bef6c7ad53d19c05168ee481a6fea898f7cb3f2aad8ae6f171e6afbff6d6a7ad5ce3b15e1925e105badfeaa8dc214fe909f2c76e70de4f625b39dd78ce97be31fe2d79afc96c105c348e49723d57f9820d1d899c85b9f74019393f5aab9cb32f48e5b25d31bf97e63b2ad1944e37408b646360bcc7b5fea5667a88e8497ce5b2b830fe174bd0a158ffc4de03bdb1f8406ae035b2ea3161784ec06a2475984d74b62f118d8968ea820fd92e891cd6a66f06c196c8426e20dd533d7f265d0bcdbba64863ba0bc8bab85e7f0dba5578a168a4e4e5a4937f5f817a35978047b3ccce5dc53cf9c528475afdc4a5ea25028b7f19be17290d80ae25b3fb6c26888ce7ad9974032c2e3b63d55260382e1096add1aac2c933f3b1612825f810f61721759ea134f096eb1e79e12eefb9cb333be3cf25e4a5faae5446062fcedd2e73cce544976f9f975fc366fded8a1daac1aaac789)
(br 120
(pk 8 22 0x5888b7ccf316899269435a0cba89ae7926f727a4f032a20d493723cd26ef550d86160325a43aba8327041a99c933aacc67e70410bacc67b629eb9dd61040648764c560a84e02559e61525b621da69699ec490bdb17396955534697b2e33ee8ab17013164c258f0f7b7c9ae80d50b43ab7ce0da4d3c26d182ff5d6b57905e4c058f720dd547f2acec4d7e0baaacdbf1053bba0bb783792460ba920b2bf5e2ac3b133591d4c05ce722929a7726950b72653609bea857923b461be4d9eb419cef65dadba3eb547f4a1b96c5ad174ae1)
(pk 9 28 0xcf19c7a84e15969d55474ef4f3904e267c78a0315ea84e978fe4c4a01721584fac4b4a7784ea6cdacd8f55499d708cfc27f75ef88dcf7589e04ef4986d48ba030a01171f9d58f59b7d2ce4252f493bc130bc7cfb52024f06abd649b5e3193f9c5dcf0db6e12f99c91d8a1b0bbfa26c26cf553fb78ec2939db3c18cae33ad6c527e0d217af6bafecf677a3ea696dbc725f05c4d8a291b1bc7b0fc182e3f532109297f096ee7826cfaa3f9498d973593cea09f58ee5495e73a0cf2d54952aa22db1975246f723a97a3e390642d3544b6a49676031b14812a5f7e6922e31bfa049553256eb15be8fa8acc779c9e8c34908b6526b238ed8d54adc672781b7a3b559635e297be718d2d46990c85ab72a16834ff3eca52aa67e492daa8df2cfede90a9c7c96aaa2553f537505ade8fbedef17935f86de585b931dabd16949086d7571b151a4b75f99e68f9be48692347c762e099ea9e25f9894aafcaeab)))
(br 163
(pk 6 22 0x530b874a4d58adfec798dfd2acf0bcb63fda4216ed45b1b502ae371a8fc2b2306bec84a6faf39ca484cab1d)
(br 120
(pk 7 20 0x2f678bbd0bbed97498782f8f36e780f4ea8379b1568451b3923afd969de926daa955995699ef17057364643898238bb14c5a2aa5aa6b2eb34903d372072112070d9ac9706aa895b31da68cec940cb63f)
(br 188
(pk 6 25 0x3fadeb1ecf66c852d1a525ae0b04e496bcff08f4bd2a06d7ebb542d41438bfe70ec0a8f87625840cb63f)
(br 145
(pk 7 28 0x25d7e1363ff683c5dbdca223625892e6b6ff1bc085e5259e6d71966b6394d45a7e0b9667e361fc3fde0b9c94c29b4b62fa9e286d4ba542c92981e2ff62483c386d9b0362becfec6070b882a57f1d9c95d0afb0d018a61d756c0506bef9c44648352ac20f42009bd4a2fffa3995530e252b8687fe09669ef7b9c0ad7e84725f7de3cf3cf)
(pk 9 33 0x3157f2c08b4050f67f6135b9c0f9e52f79bdf68d3cea8bf3cd6476d96b7f847be31fe23d3534daeb7792c0a53c208f52758be51873dd70a6d5357a1723a35f6137c63fc050f1de17949d1d6e7da7aa146701474da268d17e1e725366396167b9dc8f06a13bde528d4942bec26038f3fa1a4042e3eac60ea6ed80a7985c6c1e8d5581325f698d2c7d598abbac23a2586c27b59e4731876f4a5082adad656fc3b9dd4da704ab73edaaa350aeb1d29537d89005672d4d1acd9bc8e1b08cbacb295f8bf36c9599ad4d8ade91c1bcd9bdf52b836e366bdadfe3a6f5d62a34ae93549ed741c74deca8d79a491c34b33fc75e02ed1710aad181b1317f2ccab32ba300a1cab21953b031f96c08276c32d7b06c3b0ec266c45f96eb1d5c66317b5467abd3ba6de836e7473ae351904e559b33f1e7dbcd5625dc16b60da9032584c5c961c3b245fbdebd8184e97a54d652cb96d1a9202e45897b727e33d1a92470d8faf8c74ed2a06525b1f83a19325))))))
(br 161
(pk 9 30 0x31cb572779ed4b1f52acbe31fe57a97a83519d4d5109c2a9781d54b4db028538fad28eb9c4e92f28050ac751fda4da2d7985c7d292547c27fb3896f25acc92d542d79915549ef8f6838050d6bb28fd1f1d74135a6dc71f5191f96c2a991d212559cdaa4718f7259db093d1af8c74a68d17fccf3450ed08673eaf3fb2a9f854a7c49646f9ed3ce06c6aeb48fbcdb67d4c9d6bc9ec233ed31f691f5f8c7d69a3a99cb8e73de3eca853ecec87f71fe0e06c273baa3a3fa7afc4afb3368d7c64ac5bec840de7ce0d0bac8fd4436f3be31fd566c0c2e97a6494fe42bf10c92a97e1c23a1e20452c55313dbeaca06154313e2ca24105f85db5f92fed1a19d451aaaf8dcef79f8bf4f49fe627c925802bf2ba9c2cbc8d4973a101fbfafd977b8755f8ff06aa02982c76747b86d956a0d17e0c044ff7b5a3b61176fc024f515532fdc7616d3148b98a1ac21372788f707818fe46e2aa9bc360d7dd3516f88d04fc02c92145cf7a581b63d316d79541f9412bf87b8a4a34c16db2f1e84124a5fda10eaa7ce4a47650be5407afd9786557dc0d4ed9f)
(br 133
(pk 0 0 0x0)
(br 163
(pk 7 23 0x1d36a7d45f06a58fc2b2bdbe3a0adc806e91ffe6f54ca5e852195305b5a7f6be3967717b82b2cfce044581f2c1c7f2b94e202170a96c38cfecad73059c1015287b816fe5c4b5aa5f84b4978b4b8beadb1f9c13ddad65c5a02b5d97af26597da471024f614670197d8f0998ef710b91f83452421cf3febe3015aeaa0f16b2ed)
(br 189
(pk 7 25 0xdfbb2a17834a41f0a35ef5af21491facb5cb10d9bc94bf038b0eae4edb02b859910f99e67d4fc15a64feaca48fc2b5fc582b79cbc257d52f504964ac5f38f72fcfae5c03e7514bc7e1c72df593e38fa59567b492174a5fad0382b87af8e5d1670a17cab6b9d85e6aa929e2fc4143713aa8e5)
(pk 9 34 0x37cdf16364a5c52c7fdd1777d451a921706b6d3f844fa1d35fc1dae10bb4fab6ece156b8ffe737d84562c8301c78f2a15e15506b5cfe948794af3081421e3d9d944c9f3a6dcb9f196821c742b9ece130b8eb690ac038fcf1d0ac79ee2db3ed6db2eca52e4428e982b50d83d6d90bfac573a55940ae7d4c1a5aa8744c3be74d7dd642eda57839c8ff5f8df30f3bcc7fb49f5fb5ab29529071cb09ee8d42b8ba4159fb2e464954dbf7dca51611f672cec9c7faa9c9d3d95c38cffe60f2fccbc29efb45553b4932156db6946a5b88fc85e93965c57f9d347ba9a29421cdfd6873b41ee946871be34294f6919cf3cb8df7bafc6fafd5e4aa9512cce4393fc44fd9d1a0e9c60f7c61c698f56c5b67275153467c26fb2fade7c70063f7d5ad382f7a8b942bec4cdb612bdad2c52a0ee25394555b2ad3490b8347ef36db09c1597dcae0e133a27cf73a15acb6d67072bd2adf1ef8e96ab0e3e59c21f3bee1b496b52a52bf8facaabcc9555b575e73969c87ee707a5b5d2f5a86cae2d59da6b52a97e1074f)))))))))
(br 126
(br 186
(br 164
(br 135
(br 118
(br 116
(pk 6 15 0x453595e0259559757d134b39e3ab04bae4fb571d595ae1ed7b62cb1acab0f0b7110f6af4fe57120ac85af482ab92e6f0f657a416b8af5b9975b6fa7dd1)
(pk 9 27 0x46af485fb06175efda9119889ee475cf2d8f5adc6c44bfc9d3f9e5f4e44133e0a2adf5188e5ea7f63f350c7a6567bacdb9bf6f59964396f5fe2ad9e85e233dbc56bacc5fd0ac05598ab0e5b4160c7ad7f8fdaf4a74d9a6c7b1c4fe4563cbeb1c9e0e73fd3089af0bdf8490b9e093138f7d15b9a8a5df60ab48ea1859ef3abbca5cab123d5b86dd2e6f4163faea24755a46c473f2769b2bd0961563de22f21edc9c126f57105cf11988414b87b071ec5fccf6f00ca9194561ef36adcbdb366f25da6d6dbe95b96cdfe410f6af482d945b38b7fbc0f9b290ab0d075d1d7de2bd53de9766e0ac568267947abb0863d629ac62ca6f0067b799effe95fec7be0bd637f3dbacdf5ea0053d5d60a382d677537af66bfebf41159052b9b70c7a6f6bfcdf4416520bdfe0abcdfd9bd487b9657a77eb85eb362f27a856c791b4d9faaf5c44f082e7f85e38bd66c1d944d37c2984821075cabcb9a6c120e07bed8a96baffef5edd66fa46dfd10e0bceeb3c8ab38af5193c5ebcf290afe657b8ab235f40563cbae4d69cf58f7d7bae57aebe3d2bd235959a0b08f29bdaebaa2df4df8737e6dc8c5f7983acacd475fe056ab7a836fef15bac41628dbd7ad7f9ef6fd362ac1c7b8b))
(pk 8 30 0x55fbdbf292b9ac7f9f963f8791bfe73a2c8daed36527f516fdbc6fe5e296c09e5b3ce6f6516357a13424558baa8ab9f390d7dc25897f3dd3d09af60902269c82f8afb8ea5b6b7995d5ebeca556e8ba4754d645bfaf6b2456394557c4121ff1c3c05f73936e09b96b252bddd0f64ba8b4dabd66cb7664f549dae46c722b4db36c2ffb5fe6089b7bd8a17064f96eb3d05c4d04ef65cdf40d136eba2d72325905c7a4b558ea9730459ba9bf72079b28ad99b37d92f6723d8132f0bfe36e521ed49d1169b77d37ac9dfef156271d55cb21ec50e15ee5cea8c274f4e4e4ecf7793fe20b7974d8917c4b7940c5edecc31eb0cb0f6d7fbee37d92bab731948105be5d525e2bfeaf4b61f))
(br 116
(pk 6 22 0x7d93c9a25edd9aa93b2e72468b09bf24b94b88c24d379ea93290dbac1ae3d5ec1f442707228136eb086e7c970683914decba93e7b2b5d65ff)
(br 139
(pk 9 31 0x292dd55306a592edfba526f93f819744165dd61be17bca4e41ba3136416aa51be4c851b01bcd5e24989837bd8a7e49a07c67b906a7a0296cc6ba1b57a752307ea8192fce2a8ef65c1b859e4d69b5363d98968dac96936783e1b2aa515ff44166cba8bdf2cde4dc251aa738f09ae27f0158f75ba58fff1c5bdd22bfd8f118db1c638a03fce1e13494e50c89e06e91bb6cf517c1afbaaa4d8e0f63d84492c979e67b781acec7bff163fa24a41ae96398c366f12b595acb9eeeb07beec7aacba3d40d9e5b514a0f09ad67ffe426b78e59767ab5ce0323095135aeb661ad56c673a9accaff6da2c36fbafa0e49a953d33d852c3eb3895567f6280f9293425f735a7af9393fafa1331a4d8e0f0f7cb26a345bff2432f25ef3f86c9a7246c749b1452e21b37d9a983d167fd5627)
(pk 8 25 0x9355f7037220bec2fc709590e331d74a65e79ac96b273982cf5daa7df10c71e01f26f39fc0c6ce2940f8142689dae135c9ffe06d4ffe9e9ee63393ae92e506fffbcdcb5c0c253d8b2586825532d8909d8f0d935c5ae8b11e3aacefb66534b0a5cffc75b3094989a55a4928719e4a0fb7825c7cf7163de62f52614d6b32a83f2d674584e479733d95241d26eb717dcd6b39f545bfe467226391d72e46eb6563d166b4532bfe2cf9d8f493187abaaadff7bd172c07def9764b36b37e8a078986d7d039ffb6f2c968d7446139ca4e7b39f3c5f4beb3104ffb3d75973fb7ff25b6125a284cde1cffc392b8d1))))
(br 160
(pk 9 31 0x344d5d3b16d2fb8be2b097384e2283462fba1917caf739698cbeb2a5aaa184c6b557998ab309ce463d6df514c90aca096fd1c2ee2960287b3055b994c4af6184e2b3afe40e02f3999946711f2e1e68879b2fb95ea67f7481ae9ac6f75ed5ba43736fbeb303b7c8c48dbb7d14df1be1ffe3365172cd957d0f2cf59bec24ff832797d92194af439e51c5e48a46cd4be8cc2b4a7be5882eaf9caadf7c85d45f63d81f375c0285620bcdd784c8a0f207ffd17bdf645669ad5e97d238d7975c0c2387b310c38f67fca279923d528c5bf1799ac55357a475af4caa85c36e2e71884c42a4dd73899f10e58e7aa46df9fc0c1aa6c526bde4b3117d5eb885c8ec798c948a0e1bc43af7ec075d0d8f59d693af42bd44d7cbac3dd50a73dedc3dbeec53fa8d30389c07aa240c4a0e1a0add40e4bbf0345c02b18eb3e6b329ea8606c784bac8a7fe218f39e4268084e069ee693d926684e265125492284d7d931f29e5f45f4abfc852377debc38c493cf75a99bbeeb56e09208ad672897d6d257cbcde415bfae6fc5e358d6df13ff03c9009fe7d8f3fe2749806181263ceab)
(br 176
(pk 9 31 0x3af96860293038d84ea64a2b9057df49483f9a8aa2ca4b1d6a73584566f0254a32d4c9c07fa2bb1dfdf6e6f9ac1c0c55e38bcf78b89aad4af327cb8df7b8d93c57aa5f60efbc98edce49c3778ebd158e864a1b49ed8ef470fb49ab974c91bde0d0e3096fb9cf249e3cebc8726ba434ae701cf04a6646932932723aa8f292ca8a96c79ee97aeb6d0c0a6780a2d63cfe5581ac882af5d791d75942e4a0e0fb7c663cd9c6b0cd9a13d55d0307517b70399b4a2f5305e86caaf4793bc274bdedc38d45541f53074715c17a50f60bfd8140acf273c985d776cdf13d47efaf11c02edbf894fb63956a55648a4ec296b3fa492882860f8ef3b26448d6ab66c2e1df5f2ffe167fe2e3e40b757b3ff9b6dbfa5947230bd0c1f2e92f5d3305d56e937cb156363792d322abd3ff2433fb9fd22bfe64e47cacb88b9e4b0319f392e4d7d144fe99efb360f8354d24a52c9eb3bee023b1e555850dceba6fb3)
(br 153
(pk 0 0 0x0)
(br 178
(pk 8 20 0x1b3dbe3cb34052783306ff95d195675e237d7ae59bc2e47713af46779682f97379974bf0aab34c2e2051bf7e7cdf37ca43d86c792aeade4383d9d4de55e50de179231b9573e0ecacd4f02b55ed9c9341ec715a2bd0c2f66fd9d89d549f3ddf9a8659d9a76ffbde569d884da4f2c528e01cf94b1cffc44ad66d30ec5c719f43069e41cfbca3dd0c7965c2b0f67d59a268bccf43cd133546644766b993)
(pk 9 29 0x314380d15bf7bd0df68d8e234f96918d37fd94ff9ff7bc0c05bf4bc33cf91405199bf6286d97e759188aac5ca24af46c7961579e5acdea1313eaf2e7b73bbc9a2d18a5e4f83ee751120957b7ce354f914083869a6fb8ec970cca36af48e37f15587bc8fbe8a11f85934eb0ade6579187c26cf9e1624466737c0a0ef558ac230394f509a1ba41eff867090149ae820acabd68632f4a3bf6ca62512b34fbec45af4ea1560fb9c762b4fb7df638c261b785ad4b48c415bd52f74cc9c88ece4b27d1c966f81476ca25ffb9d188f8eb3a6496ffb88392919884db6729e031d6efc718a1438c031bd2e3c9068ebc736f54eba643029f34413ce53ca4b463d4f93393f6bc3be7fac33c293e1a53cacdb89c9291c9a739191d3e36094b43037d9d9f21e4c3fec796aa3b49930cecba9071819ee3bca0176ca2b5f32473959812fe940287167930ac9edb4c9cace1459fff748a13cf))))))
(br 169
(pk 0 0 0x0)
(br 178
(br 159
(pk 8 34 0xe2fbaa3cbc1014621e4554ca5464cab0cfe175ed3249aad640c269cdd24ceb6c86661e4e75c3135d1c5857d7436d8c4abdf07cd5a9aa9beab9f2e8d627b546c2ea6bd9fdbe9f3903595d6df16b8d63d85f8e36cff394345afc6b4f8e9fcaa66268df940cc7b21ec1f8f86539934fae8bcb6d3202f138e7a1ac81a2f340a9bcea9ea887b63c7c5278263390fa7aa3262e93527548ff4a2c56e78a51fd71add72ad17642f9231dcb5d24664cef9fc37030f2df717487b1d8b119350c338f9561c055b75137935550d670d85c2657919c83c2d9309a51867666fcacb6c854bcae75248829f59558195edb5dc72bca1e78c794b5d70745cb)
(pk 9 29 0x1be75e290143279b72fc20655ca6b71308b8068f6077cf237f58632caf35b8f2fd9a131d27f36ab0bee060d238cd961b3b5314a7df70691d8f1da9c296c790cbcfd52ab3df286791791d67e8ae381b1fc4a3324fa5b93899acf43ab16758c72df22605f16638aa9a584c8e721c1a0e6b1ee3d2de3a7d6bcad9245eb8cf0e45c34b39ca03948da7d16029d13f9a1f9337ccce28c6f078f80fd924d0d3e75c7329da2db6d72db7d855627d48afc4c27f8b62629a60d238ffde4ef394134f8f6099e58f2e805979e3df3e13238ec361ed4dc595563b12e9d8b984384784364f678377c960d8b62e0d4b0b62eea32e2f854e7c0fc327eab3c4b559f1dc999f949f0d9e41b93f2655899777c9613330f2a6bab355391987ab7903e1303f2c36533b65553f52f1956bc3e3ae2174f00fc28ac7477841386720a8ef3caa792bc870377f6c2ae7c1f650bd0d662996cd0ce2c9f4b4f258a93e2602855c91993fc52c2f1f0b41f15cece5576cca0f72d6a1745b8e114e79877c555217491d87b65458364c5b612ad268f870a43a493fc48c26792f24d))
(pk 9 33 0x12915b61afad930acfb0cc9a3fcea65319cb8b5ac73b59dce3acf8b6263bf7e7b24c1bba09cfad16a493dabd23df01bd7afb16a5daad24b37d2b297a75451176ceb129fb270f3445c23bcc445ebc6322afa127f7aef0b1fe3ab33a993bc1390997d0a89a314fe789ec2f23aadcf8ec673f8564d7ca1447be7a88d5cc6316db1dcf4d1549f539e132283a4dd61b8097d2ac8525a96d202b28d0dae4fe3b14a6b6c5e86e0a5191dd67ad9342689bfa2d87293bf8eacfcab38e3564f5a42a29955657894e8e09767c704e83a9a93da426c30ba949a86b37f5672bcfe7a9563a79399f2c2e2d9199bf4462bfdbd590316e7d7d0279e47245d4686252ac9a045f75c3f76cde2f85cdbe249fb81a9b8f3d84d099142a92935d6397d67e3c6f5109a0a2bd52acbeb7fb1e295b57aca1f27cfe99b1874c40e7ab2b5d0cbfe78f8cf936f967031df3fb9d2d943515657817f42a934567b8e6b1e23136133d7d3aa9b3215b55320e4fcbc2999caba336f8a3d0a42da89a15ebd6bcfab5aabfdedcad739eaf937c4d2153e014c8717a269e4be84d962fa674dc20763ece5593f9a3a59dc95e8073d2c2e5f52fd730988c68d1f8b))))
(br 178
(br 159
(pk 8 29 0x2c9db1c3a3d86c794b0562f5cd755ba48c1e75cabdadf119b42bd64b0a9626f65074f4d76a3a8b268edbeebde08f252d69ee15bad749a969f213d44dad4758a8b2afbe8853e3a3c957c40a9373466ccd7485b4794b0f06cd78b4b66bbea7c1f396fa1e793e0553ea63a5fe20de6a64217cb291c754f890a426081bef3ee4712d558b286938f921723af054d967a0db85e196b3963cb431b67d9a1723a9a93aca90365f3c8d635cf8f38a3d4790f33f9e3f4978faad2ac263b43530f6b206423f3a87e4ce26d8b22e9a58fb1f1561db927c37d7296423f269629e92ced649f55b693f0e4c56ea7e5b64990c3d9f5f21f29a7ee90f7c0726998761e07e3e01dc9f51fcd4721b0983c7ebae9168ab0fa1b7f35164593eabc7334679ebf)
(br 165
(br 161
(pk 8 29 0xf97be58fe5a155c6063fa38791585c7fa66f63c9f87f23a570ac2e3f969fa08b408b6c6c50363c3cc36693eea3fa39569a9390ae4ded665c2a17437ca984d49ce40cffc4ab943a1562b891d1aa688896cd1fec798dadd45360dd273911e5679bcec152926a066f4b5ec386de583b568407553b9e8c6a66093c693fa221ed1a86bd9487613691e8d0162af60e64ef7a7af04e516cf3054e5ac49f5580dbe4eadaa5587ca69f3f)
(pk 9 30 0x3e4b0bc96668b52725d547f2dc225d56f00e530c31fdacb10729389e4cfdf10a7c9fb31582b02aa7ba5e42b33d403d62fa2ca479c20ecd2fcd6c793e14ca1737acdbee242766785a66ba9ea1a2c3cc28790e42cd758a8fc3f1bf661cd68d5529721cc7ce86c17933598e52c961f14a7b0bc2b212b80a6f65f7496522f3e378617c45f908ebe42e82a5e7eb8b6b29f92e7a038621549e47823f1e77c661c1b554b359bcec0e42175d0d652e6592cf286e21b1fac40f9542f2666b42948d2e454daf9431f62d19669f5d4b3593fbeda3a1b392fc7fb65993d551626759fdde43d85cde2eaba0a1f67dc4179987d3f87b2b85604c21b63c27b7664727cec0f9687647ca25e14faebde47525d04d673e974c332b948ec2749c961351edb25ca4633b239ae7a4f438551aab))
(pk 9 33 0xf21bdc4f39e166ce72e27f4f4073db45a1375e3805563d6197f162ae7d9a3e75a11e028b42931653cb373c3db2e1795716db3ea5b0ba1b5dd6779fa2a3b07d3d85657078e89a9f25709b59622d2ae781e62d1a9aec8ab8e133f59b49dae16c698e74a4f0ccd896db9759087f38f9e3bc0b8d51f3546c8e4fc68659faaa68dcd06d9e1cbdbfbde3aa496c7071f84cea3a9ad97e2cdc783c871faa8e87b09b352cfd9e98e6d52e4ab0393f55670998c74e4fb9567cb11aec95d4f343d818eb32c7a1a59d82b9d43e8af9a1f8a2276528602963f45a10f23acd0babd3fa1b14c65b3790ac84ceac7962063f19e791b0fc985d292ac762c62678f6db032107ce4c61595c767ee1077593c1e87be71591d59aa83e3b63ae956df462cdc7ac1307d97c7b283caf2312ee5558ec28d1d1bf7d0c2b1f)))
(br 164
(br 161
(pk 6 22 0x26afea86c0509af75ed4485642645072b516715910c59f7853df541a290ea226e79ac5526be359c8c1c8a3fc5f012b5c5c9160624e3ff33f1e22f3f5d94ab)
(br 135
(pk 9 31 0x1c85d0a2b73cf938fff62b935df98ab64b41620b82967de4267f1c267c59e62b9e764af092798c2e31e98d4db9ad6163ce59be7b0ac3dabd3df1c4fa22fa7a85d561d5fc9eda462d365b4abed3dabd7274b66c2b08f2283eaafb982b351cf59c4d026e8b95c12b2fdeff85d65d27bc7e263a1156050999ee4097192cfd2c5059093d8e45d7a7a8072ef9389b59a55f6577dd559e2ba2eeeb8ad638c7385b7efbcf1be8ba2c8a5db3130b609630ad53659c6f24ba8975bcc7b390af515fad9b06cf42f99f3d5136e6b66dae1e1eb8424abca7599ab2e2bfc62793bfeaf4d0406e95642136bb8a3308e087d05592bcf732a79ac8cc2dfeb6b9ae4f8b3ad8688371ff0a3215914f796558ab1ef37e26e37d95e59478bace9926a0f8ab5f88b971173cc3be4b236157a63c7025d2345cffad8b72d5eacb0b95233ef6b2cd8c5116a9b393a2c8dd68c95622d9e728a1288905b306ae905b2416322db7e3d947ab9ef379d482ce0bd65964b60d7dcc657444eff9392f1441516c5750f620e5c8bd719e3db5c129e26bfefb98c5c682d6c116e35b6dc8dbf37da25e325f7cfb8ab25eeac847b7ccbe12ed128b78eab8d167abf8b63d8b87)
(pk 9 31 0x2b80e1426aad759b54d916067f523dc0316e4e4b8f7979e6bc7382eb2fa2bae8e7fe79899346fc8df707ab70c5bee95aca52d7014f577d759adff45b8bdec7aac2bedbec9713f2e27919e7f67dcb41457df897e615997208ae0c96fe3917a0d3fcf671425f98b19eb02f5d71c2f526eb53d98bd63fcad2fc0dc9a9e798dbee798335a7a9959c26b92bceb557c6f7656d83d8e2fba4c7898509a12ab13d8f032bffe7c0952cfa23de6f52c5393a96dff464ab0e05e4650a70b17d6679e14f819ea0929a979cf4e406af8e7073cf34f07baccf0d03cfe1c7f5d63105c2569840a7f7ac9e26ccf72970121d8549c1ecf6293688a3fd748561705d5d7d1664bdd2b1e8d8348ba4e0bc3e0f0f6af4ae5f4ad462b43780e3bf9acc646eb4533d8a0f86e0f2bd32b398c9e46ebd70393c4d2286cf7e39e0b92fcbea7cf3cfff85681758afe612abdf1167db9393b5c8b538e63e10f6572c41e466b13fac7226960ea25f5b63ed7d55d9)))
(br 160
(pk 9 31 0x759992c4aabfe1b067aefbbfe0f48a056291c629535d1ace7abff9b0e6bc935c24ff8ba486dac0e0c4fc7862e4265f4416df57a1749305c557f91c9a42759080505c39175d758f39b237c482b594b495357acd214aa348d130cd05eb8189afe11afa1226c305fcc1ec3cd6955fed7f87b6fae309ade661762ad7867747baad1a49fc7f5f40d64f52100a8d03d713f1f2f3ec7f4f7dc3d81e79ae2f4982ec516906707ae96fe7acef70af5c7ae3c3ddad7dc9a7af335c085ceadf8503d90bfcf4f1efd649abd1229592c634846207ff9fcdf590683127af2c6bd56f8b4cb9500a550eb2ec7a1217a54d65890b88c5be06ff8f619b46b1e4fab9e4d1bc4ce4f24b0f2cf01acef51687b937fc65d0a300d0c69272a390840bfe724fcdeb21dd1bcf78a6c2c2e8e063d02123366a1231fc18fb3cffc18f77c331ec17fc2c7919aab58560bcb36163583236f8cc063cbfa56375c25810327b2e8d8f1e59e7f31c7)
(br 176
(pk 8 27 0x3ad579aef023787cf70304b59c166a2bdab2e4f550483ad78ff74b6c1f25e04b6cbace17e11d6660e1596c0a0836a02add5ed105f409c1515583f753d17d8631dd6a2f79482e061d14a60ea3c1e9206b30bcabc2ba66cf5f7278ab022ae1ef81f334cddf4565d449ec2aa8e2385ca4364f2335ae80a181c68b2054b0db2eaae9638388a273c55e3c261481a483811ac493cf723546b3d0e4c4b028050e2f9f6ef35b1c0831bf6420222e78372edf6284cf25d17cf77c6679991cfb98e9ea42417f9ad4c98dbcf42fa6744df5d4b179be1c7dccf360333d2aaa4729fb8485e1f3e3866fb6c5f03e793d32b3b14f3ff)
(br 171
(pk 5 24 0x3fbeec7078be860d5113c4be359dff71595593075d2283e336f9c8b40f85)
(br 161
(pk 7 21 0xe2f57f520d7dc0d553d122adbe8ab471eade4b806053d9eeb5f6ab383c57957d65503494b10887fe4b02d7fabd06cff06eaa92693d80956029ea3fdff55097dd6707e6c01559ce508220b127a9b74cd13ed2ca4d642a20f55e84a3019ee0327d4a98a658bfd6e21368956650d31c8593884aff25b1cf759c25fd5453f7072bacc3)
(br 197
(pk 7 29 0x19bc127b269bdfd7486c1f2fa1ed41265e0c28072e5f8372fafba486c130a2b27b6b5fd5986d0a57e3506d616f55af03197df485032cbf5aa8461f04cfffc26a480ef9ff06156064d39210d872153d96be5ecbcf488806ccbf74a48389804f549c725f6a5b1070f65)
(pk 9 34 0x454bc314a80c0fef6519aebee9f43218f70f72c1e0d5537ffe45214381f423ea6607ca4d59c332ea1bac8ab23396ffafa1be91c7ba33d92a31e8499f428372d4808961ccc138e4f8bc7bffc9f86fbace03e2f5f4ffd9158c9d670cd7d6fa1b1d5c2d070109654285ae824524d124b5beeb35ea3115c5ea42bf88a264f65b115848fecf67d5decd59777d75eb52b9ade462abfdc6ada45e805b6265cd407a055f45608f97896a3df5efa07f6c15bbeb6c4d97022b966a524254ddf5ea5951e578f551ef045f2be58701f77d42b5a2b32ffd1b8fe333ad14af0ac3c32774badb65f40ef8333fa2b582f8acdb8a9b14db8d4af09908a52c07ad6a0f9f00849d213271c07cae05bff759ccd8049ab26b494fbeedf09464f67f43e07dd04fef48bedb2bc1307c09d73edf25ff76386eb3f9811fd6b5077dffe23bfe099664e6f2108f7f565677495d8e1307bae1aac559641cae06efa292a462312a4337b827fa53fb8067cfeda8071c366f87b06ff8ab133918ba56799)))))))))))))))
(br 156
(br 163
(br 134
(br 135
(pk 7 22 0xfe2ded17fa5464e9db18b5a9bb5d0c4ba318b4e469ba7a2f84daee4136f36f581642c1dc51b4d7b92b9de7f010e211b1c91b693bc5f4bdd6d70d8d27f3a9bdd2cd25c708f4e02c8f4b617becde0cfb53aa08dc9af2fa2b834ddb686d723d3d884dd67f29c0aa9be5842ed727702ff72dfe97adcc60657379090b012faeb1d91)
(br 153
(pk 5 17 0x4b1f908354ef786d0a864f721a3d07009d6dc596ce60f)
(pk 9 27 0x613ac5dab7b7304ee6dd38d8e3a5683cae6b0d587572395b8b81ddc4172cc68cbf5304ae34e12384d57ec57cd1b51c94ebfb31e282e7e3df2dab596b9dcf4171e982862ff318ed390c3eaba10aede85efb07c22beac85223acb83c263ff6e2142bed9a60ba5ad39a453d95acb99a17238353273050acbba4d7a31ef15d0813b9eeaa178939fc6d0b258325ba92d55d7a718e95afd4ef4ce9030c62f51810d7ed8051e805bc4607543a474e0bec6323c63db491d316a909f61742dab2234e6fc382fc658e0e31d30dc26153a440c63d337b183a33373ec2ea71d6ae1954fe2c3fc2fc322c5cb631556d369d2130d38095ce6e4011307da42edbee994e3607bd826db424bb5653cdce086e668ea163122e324ceb94c8421642046ca981130d78d8a61c340f463bc6ee6075cc4b9b2d8d789b56a7e914f68d224e66d9c1a7b8c537232167e1d66b6e196a43202b386edeb98e61efb09b9232732d8347ed5b7866bb4ad4286e705ab4dc62044ab2b61af3f436b9c97c5b00735290baa3db9dcc16b8221b35eaaeb3789394c381d295c0c3f42c46e609bfeb421684eefb532b94d6a6fa1525cee8c9bc39ab0620bab840b)))
(br 158
(br 106
(pk 8 32 0x13fb4265b02c0e66f4b3c74de8c805efc1d35ea723b981cfa6daa7a998059e4016db069deda4eeeb7826bd2f1d4c9b4ccd7baf7eac5432cd2d29ecef0eed8be46420d3bb995a31005ee1b9ea865d62f4b672718cdc35e73d6b3caae4aa1e37e149e23780b1d8629430066e67f629c0b55136eb494b3183ce584df1a0e8162e08c8edf615de469213de8296c8565bcfd4e28c0c5f3d5f69f06c64cd7f29a02c19acf14600b855e329079df6ca6e6bcc6f631bdea4322fbcdb4e2f57d836323d5fe6e11ad20dc503e9c9f8d0be07467e1c16f04564a51aa737d0167fdf89405eb81c0fb4fd1d53b5df67a88cbe2e0dcde6d02c7436f19c272775f0c6329a47016dfb15bd17d541bc54e073f250b96dad00b3abb8b4a173df)
(pk 8 36 0x62da3fbe5d7adb5a991a40c791fa485cda5b3bc0d8d290b8d29bb5642b23fdf0223307a16108bcee416f6e0d4ef4dd1a963f492163db7e60cb7ab7119f5191371fed392155534de3e9b52a389b8c7877d674c9c819bcd6521755494b0163c9af29d976680b1f9bd1a92aa9642339f0ff881a4b837bd478d7ab723a323cb365b2a8443f529f58a8285ebdaceef3be1ed64666fa1634b562aef9c9d56479df8954885bf80e30ddf4317098530e7d243ccbfb082a50ba590b2e3ee9b0e7b7415bf3d55b8fa3f4b07292168cbe46bcee1f))
(br 143
(br 121
(pk 5 18 0x97033956e6f5546b08d784cb6cb8e95ce6d58939d4e977)
(br 118
(br 151
(pk 2 1 0xc40bcd)
(br 116
(pk 7 25 0xcd74d905b7d4c5e87b434be0a6102dbf1ad7f849fde6ff5e7bd4b5369103fb18cfa59c8c62cf6b98cd63e94bdec3ad2372e7dc58d05bdef26b4d27c90424e8e439b9832ee31ba80cdea93b98df6cbab8417165ecf2db7d7b34d86a1b5cc6cba2c8e9bd39229bb0cb)
(pk 9 29 0x7d82a8b7938fa1b1a41cc26d8b74a9adb65df7f2a6b6cedd2f06aab0e68fa970ff55330cd5c9c673613b736e55da0580ff23ca32fb5219daa64e912efbda7b7631feef25739d305ea60c61a342f4bdd6d69ccdecb86c8f59a571ec548972bba5d605a3608e3de9617f1d6068ca3dc12995ca3def549b8ddb60f3f94b3f7c8d0325fca9aea26f4c0d9afbd71f70ce6cd459f7be34aa8058bdea2355ce6df459b720b0c8784ea4652c8f418fdf79f6edece379d0bd26f316573989b81eddf66a7ab348320dff565c7f03978d68e3a6d2bd5118bce9556f998631d77c19041fe369868da66c32f143f8163485e5b7d87236c0bc3b48f4dad677ba59e970ff9c662c892ff6e570331658fa5249c3a59fa5b49de462fad447be1df6b4c4155f5a317e4b0b61520f23b34693a91ed1f3b5bd2b86c411a45f669d5be7c8eed8754862b6d6918161271fa97d337aae43752357bc576fa349b4826f834c634da9bd2ba92d56c57cb9bd475694c23f9751d8b093eb932d76174cdc5302c3f5b5ebf2063492f4177c8e46fb72da2d972ceeb19a7)))
(br 141
(pk 4 12 0x1b62c6be99bd22aacb96bf34b645a38be75)
(br 103
(pk 5 13 0xe55ce7be0647a632937a05becf717e99854ddc268d)
(br 154
(pk 8 35 0xadc2f26bc8c9ddfb53646a235416f6e15cfeda40bded3805fc9cdf8f6d3620897d3fbc3619837ea37e7ad3b3dfab7acd45ff93785717c0b06bf5751cb19bd19b5836817bf318bda6154dfa47d0bc8f4a734866a4a766a52b6d598a8efb21ab7399b639edf936f5e4347ad69b67d319856c0c865f6a4c33714e784be12f82a06ea35ae6fb5711aa3805ea6cc5396b65c0d3996cea4735e2e6bb2e313a76c647807d247a6b7ba6eeb07b3cf98d7d9bcfe34b0b561796076d74a6ec21791)
(pk 9 32 0x11a06461794b987b4b18badef6b8d6c6b68c7e496693bc973715d2ce5ef379de9bb7c0c39053e82e293366bde6f1df7c2fd385e45e0171a9b9af29d1d160d2db155e9cfeeb1d1af0ef5e0586bd37dfa44c6966fc58df6fcb61edef26a63489ae6e5f29e19be15799a0bdbbaf56e8b319fa7ba18eef48f41af37ae6637be9fa59e1ccd78059d2b7576b51647a6f6f998f919816966237e0595bd3871a9acf17e5e1a4b68e073e9b4fd749b4d7986d786be5e4beb463e474cddfdef7b76781d39352b8e6f948b7cde06f6e572d998ae4d965183fd3c64af2f0d7c591e87b23c68dfa0b36cf9dadf17a25e6e349ae0a86474598c62cf171bea594f370730f796791dbea446ee1af13a62bb34174b0d799982f783417a620be59ae6eb29c5e865b05d1d168d753af01606349ea476f8cc52df23bba18e95d2f3796c26cdfb))))))
(br 154
(pk 6 25 0x4176a44e67523d2d9add22fa34914a929653e5dbf556acdf8fa2b97cd6cb80b53a16fb4f85c7e1af0f4371)
(br 126
(pk 8 29 0x10b0725c360677a9c956a172fa86cb94fc516016a7a6d36fb3570a85e14658ab2994f95434be52635ec1e23464c26bc381eea00b60d301c0f4e0bedc8c9d46c18247859e4b55edd3e17061af4b8c26bc1b30585d5edc858115718c19861af74fbe077243017d215f7c35fd29107d710b0ae8cbedab03c27529017befe7487bd37b7290a8a61d290b1bf3aaba9cb3340b12cd7b369c47a970bee603fb467f3315d85f635e0f9d18d4e3113)
(br 118
(pk 9 28 0x290c40499df36eb5d7a6e2e7db7ece3a0f16c970e6dc840683e102fc3a6c0c7f97dc50dbef7ce4360e0f17c8f4d6528280b65c054d0ad57100b62d9628737d759eae3d6a6c64786efd482cdb8fae252cf4bd55ae85877e299829be48597cc6cf6a6c0f0ef8ce9cfb5a90a98cc07375350a1b0f367378ea9c1e0242fa4611f5054b0be2a9c96790cfa4df73715737c33a7f6e0b8fa8696b2ea317690b290f9222359b4caf050084477afae93687318fa17c1522b391c69464b6f781cd61a553343bbcd3df01e997d4b8a4c55939571b182c575378e0b14be831052d85fd7bde8c99b4c3e37b4c05aaa34e602e9610bcae7515f7c07e9c648594a12a8ae117b71991d2d226f37ca52ff643293687172180b07aca5805d303a7002e99ce1a5b7c2f318fa4352067562a9c751b42bdb90b895cf28c23d668c5ad7dbc10339465f41f07216db1d13)
(pk 9 33 0x5f0d7887696be5e047b8ab5a293cbcc3ca7bb38861905f3df7f342fab435e0ee292d585cc1217219f485f11d5008737d4a34840582f38d9e914953a5e137dfc59c6247a6348947869b7382862f9ef20b377c83435e02c50e4580438bef318cb0faa4cc335f4fd0dcb392e6e47069fa5690f4a354e37cf8fd243f3c937291a5162e8c3e58a078ca3389fefa354edb0457b11c37481a0ea73335c5c6d73724dd3e793f40b0136de6631290b80b62a34fa4b6d0c1e62b343ad7ac3834ef90228c4d94868a70d6081d8ac7be53c375908d259d5c35e77b5a3e95ca4536b3a1ad65e0386d57481af97b9854ae3eacb3dd6fb458be2e118718bcd32fb4317d9ec56dc704180598a1ca50c522eb48704386eaa02b567b6cdba2dd2978be47afb299105d55bcdf8d6ba4a5e13081d22aacd46a9ccc35ea43cf590818225f4e9d74b89b96ca59acd8717d4e868b2ba4b5d3e06fe13a62981539d19bab299b7142f06a590b0ef9396a7f06b563a42c67191bf4d1ca4a7f2074b8059f8df649d4261f)))))))
(br 153
(br 173
(pk 8 34 0x859bc76fd65793ae5dd033dc5786a762d73f94eb6185857a30d35c2a49dad21b82e2379d189c9646fbb4dc3490c321d9a97a19bd579305290c56382ad0beef1290b8f1b56fba323d0dc49c861aa71d0107a7bef8859c893ed99aaed2f0acef21635f160173f6181a1912737f5a146bc1d4f2ebe734c8df6b4fd7b95e4f6dac81a99c15ec1a72979e127399296cef4b6d396687c67a164b95c9042c938ebbaafa54bc1a3fc630d32762c507c24f9e92bda2db63ae272df91)
(br 170
(pk 9 36 0x1311974ccf06595f779fc3619d91df370106e68273d12711c5a642ecb8670dc4f7390d6af06a9d1921531d62d74fc233f04ccf5a7822f8084d0b15e39330e10c1dbc2a855790bf8c0b873a9d826473e0b8fd4edb23d2169613236b5753f9e3cce974cc15db3f95c8581f0acd1de76da0229e985ce090c19690686db485a4a5a5e77cf8762609a781e4f1dcf73026c373bc3d3e8507a5784d893e79058e51b53634b367eb23b7dc042f304b6fb1ee173bd972d8229e95eb20286fe39aba9c53dd42ca71b1cc1877946b2eb3bd327e064b9355eca6de5b4ac84110d8095d3cfb62a52e998361a0cdef20d186e3b3dc8cc4af6d1f4bf5790dc971a42f087bccac1ead7be3535374c96d1e3726f03ce9de022e97cdeda5b4ef2d8fdedc86c99aab8727e77a5e49cba571711976c81bdb9285e4ba6a5e31b3041a17dfc8587df)
(pk 8 24 0x19970125491de6b3c4a74b56b95f1fd32bb6c883c1f12721cacb63f81bec8e573b92b6d163be242c57aea9ccc239153a14f76db2e42cae4a24e9596c1e23cdd68028cde27def9e08b6cfe6b9187849fad0f7c432afbad9a9969b6adf6177c91d7b1da7cb3ae42e6e6bc1762e5d3211766e0895e66062f8ec5a507d3e6b8b94f88977cae752d8fc49d2b4f003bf3729d7c859dd972bcb65726e96f8c2f2b1270e07874a74a265d3f09f9b2ca707834de4f7212719a58743c37308ee817d74ac3ccf0ebd98c266b57c661af8b1b)))
(br 151
(br 166
(pk 8 35 0xba2ce9f5f2b53e4f96ebb17c663f9bc0cfd3183404d7b685ebecd5d0bd197c8ec8e06bbbcc025b94f6736d9aaeaa2ed7cc626c973b85e475340c5f0d835220f516948b86036be661af5d927dc7e8b4363872ce79ed6ddd9d15fcba1838cd4dac8c90a9a851980e787df6d47a9cde01aa2f86c7e5b433a3fcef09d9e9f0096e888746bc5f444d7d2858f27c9c02db3bee905a32f7b692f35e56b1c25afabd0c4a8c89ef36e90c47961604af00b857bcdb35e014f716e916e9e6d89c9286ba479f09e0595fba1595d3f763ee8cab7425b0458e6f0d81882778fa17b7e472b80658d7a49e4756691c2ed64586806b3cb7ea47045754e852b4af7dc059988cb685366bcef0202d7613bf535919b209e9cb62dd0b36d479dec76694f4d3d1995e568b705e95dcdb4fe7a3)
(pk 9 31 0xa79a13a78e82e02d4ecd5d2309c7e960e2bf1e189f2265dac064bd274a1616faeaf86da359cef4f15f00b5797a9242d97e91195e77b82033f3ece84f161d02433c8538b786426b1dc969a44360eaf55219880ae84ed7726bcc8ef188e91ed36cdb46ae0eea77dc368ccd3e916b96c76139deaf9ad672bc1eda3cba40590bd683c95e572121673d60f879638be5f81643045d2b5e7a83485a9ccc426b458059982256f4d6380dbc57fd834bf01f3f47a617c665fa9cae314fbf922394ae9016a71e463742bc9e728b66a8c115d0359d6a3117dad4f9fdf1c28e466764f8e71c06679e1b4c4cd5eaa6083871ad5f1a9ac74adf9adf6189fae90b032ba485ce4e2bced9aa7ce8e946079eb0ad3d2bd1a45b52cf55d36998556a94fe3b4c8ee68366093c058dfef0b38169509238e92a73db8715efe15f0cec859f626375e48afee88640b358398f55f618c9216175d0366a7466a7f6b4af2fc1e91eb3a65ea77c6a68be6f5a8ec2a99cdafdd94ecd4059af))
(br 145
(br 173
(br 143
(pk 9 25 0x5c34a78d7d84eba53b23fb8582f5e76c37595d24e4347a5d537ca32d4c4fb3e88c1a73037e42f56e5d26c976ac698c849d48db47a16c54351c1c18df32d948bd1d4156a474ccddb6a3dbf82ed18a5e13a198a49e985e472905caff36ed592e1cc52dd51645cc6bdbcc8f5190bdab3ef4e8d436d905538faba47a17b04a5f6ae56f9a36c2e53cc9c9274dc7ecaca5573ca7bb2983d05d1b348e4bb3d54c50b92ecd1a4eaaafb0d7729c173ba329874c8c71a5b3346ed767893aa8301d927a6d4d96ca5bd17678be77318eea6959bd5cdb876c125cdf477f933f5617d180d16bdcdcbb1abb910634e0c4bf8a2b8b96c372451e9493c916343182a7db024e5f59e9c3451f2b35a49d76ba7766bedde67eb9478af23370e6860f052b90d8c536bd897aa4d4a5d781897915d1ae0d1e9b6d0576cdda2795c57da2b9de98774bfc8622ea715a1a2b76cda1caaa4f366aedf6153f73d1a5)
(br 109
(pk 6 19 0x174c44dc2ac9e608d1e7eacecf7dd1a6449c53652023a9c629db0bedb5af597ea8c808ebf86e8b)
(pk 9 35 0x1d6385b3d65fa028656a34ace35e271d4e307aa3c059fc254acbe7717aaf2cf3f96c77cc49dd63f4f733c23cf1a46bdb50b74b7e69c664e6deb14d893eb43708ce624e11759e0a1547d5db4c8c7166f42c5e3bae09b62be7a92e831eb4c57378ae277ea9bbed194ac1a8da9b6ff66cb68585f24e4aa653c5291d211bdc1093830bf64d5bf88fb40896e02f88c54b7b1755ce6dfeaf21b9496db51624e2e4f0c58a6391433155e45b8d79c44e2da78c957604f6ed36ee16fb49b64f233bd3b84e5d8be734284ea3c2adbde414da5ee604de908b7006335e6ce398b723215393edb6a6e02cd79f1174bef71bd9e308f18bdeeb213896ebb669ee153f5e6139e0810da6398d7b7a9b8e6ee66a275dbac3def1b92166b155c0d05ddc026dd4a6ea3c940d05d29183fb45b0938ba32b2777b720b0df140b918d7a3297061d3d6ec4dc60ab9b6ec9e591513d6c3723c50345cc5233e9056dc8cb7a9936ed7304febd8d20378c27a33fa9a618c6de334ca6e964a78ae2864416f4c5f6ad64ae7329ace1394eca45dca79a4b99bb42def6ecadc939b449cdae424f4d761b0c384d95cd5927292e89d16913f9bc378d)))
(br 171
(pk 9 26 0x216a73a2510b07cadf6e26203216723b7dd2f176ac95eb49beb842ce81f5933b63ac5ce476de0d09598f5b6ea96c216317b95e8d0bbc159ce54efb8edd60d6d96dc4be52534d77b90b2939893beea73f06f42cba36ae0d531cd8a7ba51c11677bdd53068ccf040d38bf5781b5575a7a6f62ab95e6dfcc3355063152896eb91f88587d425b591f83554a5f6079bdf605d6a65521062ff1461273ee1f5b49fb7f4d9b7ea9792ec5236ad7475cd5970bfc91cda49724e7272576a25deabb14c5dcdae7c99aed38b61bf6de986ce67eba17b5646af2e4531f574fca79b9ccba470d9fd5e423daeeb3924e53a36ac698c8da4f720adb0aad59abb4bd76ce7e91759194ef18faa4adcfd61fd81d24e17a6e475db14ff4e7329573782e31533697ca99ee8c9c92706aa1c112707c64aeebc62dd311f42f5523d7d831fd45c1753ed849df647a1b378195ad753556a6d6c31093862769dfc9792f24ef72ecdc7b81b4eeb462abdd4a50da47d24e9591c5cdefb030fbed9272d8369854e50d769baa9d88c7f0bd19535d11a9314ddf71dab777c7)
(br 176
(pk 4 8 0x296688e2ea71988e940f27bbc4faafb)
(br 154
(pk 6 26 0xe0dbb0efa70c8ea5f2bc0586f760d2b42f379f8d2f925cde9d4aef92bc30b173f5fb46b894e9427dda915fab2b74676c2dddbe5c5f755b4bb33)
(br 175
(pk 9 35 0x5f0705fba37fde55b9ef476fee9829ecb61ec9ec7f1ec38af4bcd23bdcc1a75ad78d28e99bcfcba0c3175bb0704e63ada4adc398d4b77637a73ba8c76fbd3359a08226f032906a131e9cfb842189c2d2b5d6dcd5370ac5b2f227c142ad4d9bcfc95d3882533485eebce77605977346f43b355c1fd6e8c8825b210bfe4aa3480b2fcdeada5cbaa78d6ac6f51a1a51e981a9ac72d95c5c31fb03bad54cc43c40b7d69753bde7fbb5d2ec63fb553f9de9b8b61aa6524f36e6df911ae93c74373820fa7c736ed97677a9a2e94e20e6f0348c816171a40da47822df89b23d31aa9bd74176fc372782202d740c8f5ace639a326f06a9ccc3410ec12ec680d3f9f11b190ede328dd79b6059cc2fbd0d60edf9a379dd309f4d4e42db7c8355b85c0589c13bdba5e5054db50313fa6dfb53617468ed6a6f035519ba8de392bd3d7dce0a31d0191a7b68d2235223ba1fefc3f4640b11c687e2e537511d38ba02dbd3f4142f9f9581706ba505e663464b65d52aa2db78d3f6368160f18a6e37d30dc8f5f753819d575f637a7a52dcaddde4eab54ad37104dffd85ed58d2472b94b1c7d9d4b71a52b1777)
(br 166
(pk 9 27 0x1eede8ae3f53976778b8850fc48597cdb0d0385f573335a5b974f7712929bbddc3960c80c94edad8b353bd47a9a978f21859af1db85e6b67b5da532e2d8f2632b5ab0bcef5df98b71afebc03a109cef59ca09489b639de99e6a6daf1650a7d5c7735e9ec299f97cb715d2a79b6f375ecb8a09afda45690c9af75e2b6a82f3e52331f90b36ecee259d2aecdea1169851540b00bc70daec34e25bb561c9db9af17cef59d38d6c5ad2b5d78bd15ad5b1e7b09c2a8b775780ea58a0d1746bd77193b9bdb74df701f6c1a75215d98ea8ccae113bcf74bd8325785eb3b36fbbe564a58a0d5d90a167dc5c1858d796e7de9ca75b2ed4c2fcbc2a9479021f9059c6b76adf2701f5a6aeb7571d5dc1aa729cf84b771c772ef5adb75e5b1fbee859c4b49dba7bf7877d32df34a619bc2dbe88e30b763d59cef4143d86bc71a2c77e68543fba03a3f5e5694d6c35e471fb7e332d8f7d3628fc2e0fb7ed58721669b2dc5775adc571785b474a0e32b85e75fc4ef20ed)
(pk 9 46 0xc71e77606ae4a4f72fdfa0dd1af0f6f7a3538caf4d16020d09f372be38d3190bdab2d820b373bc82c7d1af8cb7ecd012da343d8d2608b72b8369c28221b26e0c9ba11378ca2c2f0441a1b3a95d1d54663169a44ef239ee0d0db5617808f2fbacb69e87d420d3dd8e3354f56701505353bd1bc94d2bc897569a641652f6f197bdf29c675c595a35e45a44b6636695de086c1abb0aa3c380f4d4edf4851718d8e47adea7cea1790a35191fb7923f648b682dc1f4d38c66e462f329c653e57e2d4d92e2e8fdab0bc3e97ed595e27c65089e0cba977bdf235e850e0d294681c5df61fc580f76068b4680b556305f6a8f2ed174ee32b2325da719e5c32ebb0ab26f95822865b657a3793ef1672751e1095dc6568bf3257f2859b40e13c679aa7b729e9353bd16cb9eeb3a44eb0cea83d229ba9af04ba04ef4f5677059a070d2bcc163cb54d8de53b4393f5e39b6379bb29fc8666f573141cb6cd823d2b4e366d4bec0f4c797dc915701606f93041af0615c4c74de9c2e79a2c05aabadfab895df742ca6ad16e942ba90722d8ddc2fe9808be57ad79bcc142bde8d2bae90b7d9745c575da707f4d0537d6a6c0c5f2bc974690b1ec4e15)))))))
(br 158
(pk 5 23 0xbb9b4df71de7975dc75d6aa92fecaf013594ccc13a16eb9f1af7107016e93961)
(br 143
(br 171
(pk 9 33 0xda61a791d5522078b79acb893834cd520647a3e90ea89f2294973e19cdc07f627a6e24ecbbf5557c69f03c512bb8a75613d4c93561c2ec31d4bd2d24f77eacda913f34fc48c647433b5eaa48818395cc4ee73378fdf194c6617becae772b5f20f4d1f4963f7c6917c9ccee93bf2da6e2338b194a1b2fdb79035553635fa9b6e64b7ceb4b55b7580fec57cacee660e923f1f433df8e7f194f37da5ab7208dba93b4ad7839295dcbee47a6f2db34af1299a5eaa1ff59fca6ec11a49d3743da5ae60bde7f7c6d58d34eaacd4ac8ebb073ba49d92f16cee12e81c4f52a34b6fb09d2b03074f04f4e733e41d76af331faddcd1f8f752f04bb3e926db370a33ec4f1b73acbaea9035390fdeadc3b75393ec1edbcc68a4fdad15f0918b8db390fb118e1bb7b8fc8cc929f2ea3cee4f4f87e31759dba0e5785cb65f)
(br 173
(br 125
(pk 9 30 0x21953b345f038f7e4eb05045ae94b635ea74e3d8efcf057b4309ba3c5c62d31270e1a13e1b6a19de947d0f6df8734f374bc2726f8a59dcc08ba8e52f09ce66be8f29f560687127b205c77a8f6a6c4dfcaec3578db68659a2c90c2288af1b6e9d2bed8a0e7f851ff34e978a6c793194eb63e85efb6ad826f1d41717db44dfd897add9a17b14de3cdd3ed4ddc9bb3519253350c49d0c85e88ed4bc7d7d9dc1ccdead7549647f9194f5e330464fb66b8bcde0bdd29e182edb52394b87938253617db68b66aed374ac3d06fb347a5ecd35e2505ec9bddfa4a6256089b3a6327ba1bee770737b342f7d98ca55c35e86d70601a97695ca47f811ba5b3ad50beb20a83d14d93c5d1e8ea36fcbdb8fab25b1a41cea9516cd62818af4e4691b554ea08ee274dcc5bb2a8d7cac4bcfb9c67fa78c8f516aa2f9c847a941af7070a6e6e7ddd93777a62ab9fba3)
(br 160
(pk 8 26 0x76e0d1fe46139d4695da5e736ac41293bc06a6535f6f42f465f226edb72731b7396d86bdcc2b3dca5761a94cd23fc3494d7df21788277b572c3ed51bf29960bfc8d2c193aa19de2085ed5abf4e2568c1a1d76e539c106a1d926fb617c68865c948729df6751f42f46554a48f51c34e69d246154ddd90e5659feee99bf20d1d52b17119b3bc2d6c48dad7c8d34cf918fee6e3b762ef486b574d3a5)
(pk 9 26 0x1be99aaa7c8ef754aec9717c7f0c59b75b75d468abf3b565fa8970629dd7f2e9d15bd25dd7235d4a7bd8636d1818938ff4948ba5322fb6a788d5c7bd1a4ba5ae24e77a64b66dcfea7ec3a414c1554e33ba4a32f9ba56b5d47e2a5174ea9554762379cad1a5b12fdabe2b72b74df7a505ef3798b1aebc8dfb0bcb48fb8d4a09cc6ea34dd15f34b7772c4b53ab14d9afb3bb565a5f18d78d375240d54ad1d7ca1efc66a34be46a4b9491d192d84dd312e94bb4649757d4791c977a0ef4b9b0c4a758b4e29cf9dabb7da93a89399394f4cd047672978be8d551f3b52e966f23d6fd8a1a06b561c1e4fa12893938cfa5213a565711eebfdb7987f69e33b94d5f4dcd229a74b21de30fd4be1a9ce48dbf0d0db568719f71a314bc754e522b7692bbe619de9a1ce8f993a4b323d7b145f17)))
(pk 9 29 0x14795e3c9c83cea348fe4a2d9fc3d7e7af6fc2f4add6b6205b5647a2718162e2be6e34868733f1f42f74ba0c66b6a4a15231db694d524b8d2bf034058eb6abcfd6d8fbf2978ecef16c94752fe90adc943e9d6a3ea5fef5d8d27f034dc9e47aeb330cdbc6ffb0fb3cba5295af91d4e36ac663f05fa5bb19d391175d4aed5a7cef1f80b57f3477bb866461276d2fc62865f70dcaedea8f199d48a6e4f668ec38949b83a5ca575f1b34ef1d93dab3bd56b82bcfcfebb4cb3f246ab702d2253521794cd20d5ab7d875afab76d09c8e77834593ad38d2369df25373171cc38d7a77591ebed22660d2eaedc636f14e69f2da753f8d2470bcd63ebecfbba5366a929df33723d2bede53bbd227d9e44639636d1e4ef066d2fc5d28946d4a8d4619bbc7f8eabe0d4ea5376ed5d58b)))
(pk 9 42 0x14ef04e80a5e2fe78ecc696061bf3fecd6524acccaa0072e0c4eb5a49f3c57ebc9fb267c687f2bbb30e683fcf9607a16127a701bba8f19ba47774a7550d8349f171f8d7bc12161e0cfdd4b3183d547e9e8f733068d7b9a4a6e595df4a4518a52294317202d1636fdbb73f56a3e9d4e5ab3d427c32ca4d661ba23310fe9a6ee2a7212fc1e610fe07f6253bd3d65c1b2218ba923541e6feb290195d07dba5f83d374f42e074d6bc85f1b8a9eec3145abc4f235970448d76ee7c3aeed970794be495f6c242af46816235356bc1e02dab5d7121554dc7f9a0329eea3894737584116acfeaa77b999a4af092a985c8e7f189ac841ee202d372bd1aaaae791bf3c95a44e8bb4f7dd2c1e49cee42c670c0fe7c1ee95553b2e9e1f9d0d94e859ac666f4c34c697c8fc6bc3691465b2392805dce40c058ec3e678938e82792746b2efbbae7ece921b3bc6bd373590b7480929b709c8ec6602f5d5f07)))))))
(br 153
(br 126
(br 163
(pk 8 30 0xdbed35d5f01078466fdfc2ae21f7cd6fb45a8e283e23e717c8f53e1ae0c8d9e2fb1e7b809d77dc5b63ab18b8ebd733433abfadf83bbee08079d4d09305f2470b96cbd92ea6088becf0974b9dfc63d5a2c33460234c3c1b8d3a484177ce68fba43a50389875ef8ea7b3ee937d939cd7b0147ce4f707d5f1d79db68b1996d241c6ce791065db7df2da373bed4e8581d4e07467b83483868b1cdfdce42cdbcb)
(br 160
(pk 8 21 0x2efbd70be7d371be3e29dd6184c6d3ae613731f1f06139f911322ec7e10afa3b42eb591247569bb5dcef935b8482c11022ba51c3f631b691e9cb56df2cc3bd3687490ba8daeb533071d61034a4f96b85f6060fc423f7544bb4e933eaf9ceeb57ccc4fdd19eb82fdd63cdefe1990f0a3e7f27b8832be263f84d5f31ba4e522866f253a37e8c75ae7f7eada4731a8bd7109837de87a601c6604268744d6fb9ccdee173a9d0b)
(br 164
(pk 7 23 0x145b61f42cbf1dabe7f3a824e4751fd5d3cdb8224bbec968db6390e3ad366637f39b7073dcfe123acf5ef9db6c79cdbd0992f4c4b9f685ad81e486f9f0139b1e72cf1d8cf88c1011b0cbabcb399bd9e3a12e24b96d2418037db680a573b3e02d6b6d5f077991a588d0b170fe6f330cdccf767af65b7153036d83a531e72390ecf92ecd9984bacb6cf7390b23a7)
(pk 9 31 0x1b77c0f1e3b3f89e176f879d4a75324457d70bd0b1b69c2e1b83d4bd0a6da166095fbe65dbc1e96bd8cc5f37d2f6d8627839f03e9129ef9c9c117c949fd727e9c1e335ecc2c796c9419d00d2c8e5b6ac2e1f5f2490e9c9e2635764263a8b94c2633afa58730b5c044ebb41b5cbad679d3905eb18cb3988f58fdf5ec039fb26ddf78653d311e822952417f0bdc27a7daedfe9142ef85f63cdfba9f29e1a4e142c539fe727cdf064ad6b9c3c6fe17f39cbb858f6f92a9d2be204f96e247b2208a224b81f65fa8ff25cfdd2bce642ccc42d6c29acaf1c642f714bdab3f90bdf1d45cb62e9fd7bdfa26fb04df4b8072b8663deed71c127a8ba5752b3a9c2dae032f83c05f74e307a7f4bdabe73985b9595dedebe3925ccc872c384f39782c78be6bc1eeb2bc47b0cb67f131227d5c1c0dc4b6756d098cc6c2160e73120746d704ad928265a9c26db0d9bc74a6e1cf))))
(br 120
(br 146
(pk 8 29 0x23a6e75b7ddbd0d9fcc1068829785e1eec0c42c5cae42234a049cfdad18bafa6924a074342ea03c6485f7743f0f69b80e6b7c6bc08b3c8f0b562ed0b5ec665d4a75a730c8be429ad5fa3a42d5b9090e327e21024f6163ce082a3df0b7c02e41a1ba5fad3140f74cc159124735cc3995dbf0bc8f714b64b87b66a4965d59b10fc8ea2e6ff0a1bec8c830e51809eecd19af63fcb686fb35beec247b4c42e4442c0e2e439e07d5866c2bda5298689e42b346479ef8f5ec3774a191e83495ab48b0bf8674e10b47fa89)
(pk 9 35 0x16a0d6b4eaf32bdefc22e72332d8ae768c93e846b41cfd6d2e919b9c7d248c24e3b2fc8c7d629fab53393f9bef3a4f779eb4e9bda495e720239890ed39c8f231f424fd18b3619760d1635edf4880469d759f3e578ec43424054c86e860cf3e7b85686cf4c80b6acd18bad229267976e6df094324e2f9c9251e10fd736784b1e0631013927f7d4e471f2d9141d0117c3caf2eb989aa31cc18e48d2e01ddd3a44bb45434599d327c27fafd6e1f9122468ba619eec0f456acbb472ed399ee40c84a666cd2d842d30f390d9fc971d6af7ca72424e5d177ead596c5f39032153e19b83f517a64b805253766dd105b0919ba9297bfb5660be5467cb67206379995fec0452516fb5d8486e914670919ba1b072281e3e4ba9cc30cdf9bb14b62ecea38cdd2468585d9187937737524fec2942ec8d9ecdbfa3e9167d0c730e394323d48927a617b56fb093ad88c49dd4a68e0d304a2de1b5390b033f0cc46ba6fbb08eedbe921b48b921e118b4c8d14bb22834b6079e093ea5ed5a6e3f216f9e7))
(br 96
(br 146
(pk 8 32 0xda963f03288e8b885b0af6d69fa95976fa980e9c3a4b2589afc4be9cd6f9d3ce3a65cdc13331de24e477b7045d6c54dc7ee7a674b9d08667f73d389e1342ccf238cd641aa642ca73f150cc8c462e3fa14b0a90b118fc2e42df786216a27791b9cff3221672261c9624f8597038afcf02dd88cd11f83442d08d8694c86cde0f0cf37d711c0f198704e59081a2e3f7e4ea70310b1b29e32217846bdcc37015bf3585eaddad59013aeee5b088f69b74dc874e43cf239853ca709decc21aa6422ec1a53dc36df02a02028c70a6e3e93dae852fd22cf09a164b669183d4dd192399e5146c54a1b1b70d10fdf4c84fba161c42c8d879c1b6fa182247a426b53bedce1e25d4c4685a71a5af6f048f5650c1e3fd2213539989)
(br 83
(pk 3 5 0x6f8feedbe33af90b)
(br 134
(pk 8 29 0x3a8f831d16f66dd91d7b2edace612f6e753ec961f8947ce6451d62b566a6c8f48d45e43d8bb9b9f4fb7f1704c49d9ad6c11175c0ffd413bdb7e04d2e304fc8a5ded7ea4762b563bedc979706b23de7f6f564691796ac3db7e7e9cc8e2e1a1b713a606ff6bfa5d4d86cbe121b0b1e6dc1e13318e8fdfa982db237be9c844f04c8a472c24972133018fe4867be0416c297feb095e0f1ec3a7eebdad56e7bdbcc74c2f0fdd4f7c65bf448e5325496bb08939f5970f7863a0dc7e8a3b7dd873485c7866c7ec2bb2a9ba7bf123c111a519bfc56ac4a751712ea6533f17956e1ed9a0ffdba306b7a8cb142ad58d33702776751276288a2e3fc8dab1bcfc18451f5b623fd46225c34bfa66f279b63e02fb9fcebbb3a819987)
(pk 8 33 0x11f232fd22cf6bba46d45724f6f94e3e86fb98baec242c388e8b3ca642dbd2b9c3783f3a6e07df1ad08e8112fc8714dae66fa17766b8e9aee642453f01f6b7c8d9ff203e2b9dd46ba16c156fae7ef327ef9beea22f597b3e8becf0963d0c848f54522e935be44b999bdfca2a60bd150ce6f6e126b7dce57b3a898864b56a736a88b8a642c6241974b6a1aece59a9ba0acf4ae762b56923f590961fb011099fc7f76d5b5d842f5397685b9d1c75530f8da63c8a24dae6fb98fc25f885dd919cf0efb4dc337389773871f5192383dbc0bd1d598649ab19cb10b0f872e70e7e37d641a73b42475975da8a1b9e9c93847e98739a5919d91f237b711dd88e6e3ad2afcbb634e32ec3d6ac0fe7246584d4ff3d9a734907c7633210983))))
(br 174
(br 72
(pk 8 27 0xbb04dd37b572e0a27e5e1478c82c75bee7105bac2e70e2ba0a85bee21617fb298cdbe0bb7a2849cbb39ba12456ad0dbee7cf4937d0511999bc2e94baa74211874729a16be534163e8b01142c8b3bd8f07a15ae7ba718ed0c8acf17f9ae90ddab0e2162e0bb7a4fea2163a86df4fa9ca74f927458cc8aaf928183fd9df431d8cd9b6ba3eaf8d24a4506ba52dcecf210e4b6f496ae3237c1a8c84df4aa708e1f0867224acae859764b560f9f62e25c5cf84a33ddb7c938dfa71f63)
(br 78
(pk 9 32 0x97748c4f9751ea4449c23d47ee99cb01c922b36127e7310d8953ecf47c1f57d2b12729923dcede09571d23866846f146e90fbc8e577491ea163485d4acc4334aaffbc8a5d46538b2b792e9c52590bd5821ed6baf74d772c5dcb95819d3966f5db3d3ccfc2e715ce849c6c24e0c23d334ad5c14a66d27e0af9212384abf847494374e0d799b9c7576cf614f866851a845a1d3913790b25d7d2b5da9cfc0fb2b47d5f6f092291a8cc6bcaf73870d7b9c75fa8fa153e2f9ee7a9fd6a0d0f6151a48ee743539fa566f6110b6147f3c661274a530e392821b62a9dce99460fd1c581c8d140028ee87b3b14c90834bf3f5ecfe45044dea7a6074a3309397f3e2342c3f4cb0b14364242c8a08e78d376611fc02468f91438edf761a6a7b259228310b228269d5c0f5fdf)
(pk 8 25 0x1adaf819be9a3d5ecafdd0e6eef88b9a5dcf01e7e244f99b5f3f5ed8f3490c2245a1a38c64757cc74cde82a2220ac91e9696a6eedd947088a4686df0d23e76e7176f37c8e9cb683c248a2ed773b7c938fd6e9bc0e563083127511da56e7925167bee451af6693c4db7d8a92b247230450b049d0b035d57c42cd2ae37a512ae9990c95a44bb8672d76f62b563f219bdfc866bc177b90b01a7c771607fb23d054ae453e57216cf31893aec7647b742395849e7f088c130dfa127e71aecf22d31f9bdced58195cf3099592e6cb)))
(br 180
(pk 9 38 0xa24aeb71042ffb3a86da9b03798c6ed223af93b5642030edb6d430ac8a0f8630ee6d7009398dc1db6586d64632b535717e1f88b44bb0dae60fd88a74baa35b822df19834de1b072125b984f96730dac8e905bf56da9abd7c958d7a6451d65cd61583edf199bebe1b0683909cd5bb57bd1fcfb02f066b4b593f9fa8dd06a7caf8710a57ae075715c6cdfe73de977cf2457e8b9d4d976fb6d3f84e0b116edcef36bb685e427361cf2be95b5c05f763ecffd6c35fa2df9bcafd320a112561c672c6f2b83a575b8c34f7a6bb98ef3ae7210d8f6259ce56a7f23a4250c26d725d38d6a427e0ed34547146ec47b75ce3a1b6f909ce9c1144d2dbc1f6fb146fd74303b992f3c0e24114154e31426f9398e639b5b3d4f2d0c1e7ea1cda73b57d8bc6d076ba1b3df22f07f6ca77ea08b14663af948b5d0d8c4346e8ba0f896fb6d9f8409d7dae0c1322d3013444d2f5a945dfb2783b5c48f1a5ef73be5bd1af212399efb0983ec29582294363f42c1af5ffb4a4209b5e9b5601d34921233f0739b6a9cafe14153e3b8b)
(pk 9 32 0x171fa5e35e4721ddaf95db63b65d3ee767813e3e9587b57caf51a67e5706b5697b1edb65c75ce49c134a5392330eae95d0b1291a289709848d4511864f3aac9ee13124525b7a3e43cf30b98de1a09a104ce827e413db0d91c61961af95b3df2476d8712ebecf47db6f93f07c24fbe1873d0afb95e4566f7c8cdf60b152d0d76250e398d9091d0b11d2d845d4b24e0f5ec0d8aae752159239f0fd2b0922b5d9e8fbe4ea9f12707c6bd232435e42c95cbe7458861eeb67a3e4f3de37aed3eebd1f3f46bc8a12a23fb0d7c674c86bb062088d0d5c1ef565db09fa17a5e6081ba875bb093893f41eba6f95cb3088c7697b1e0f6ba3f2c6bd2b092babe1322a46487fbb6bbe469df01fbe74c21afba8f9adf71991576858dfa65dbfa3843972b08e49c24efe46a5731e15315bec8f2354b51591a4ae75bb10e5a7caea23f35e0495b9fae51216bb18a5c7cbb453f42bc1ec781b7b093c8d1f5d335911ff7cfdaf8cf3a4f078aea3be37c7c69f92ecec5c8f82f058b244bb0ccd20ba598d4410bda9b7cb5c8c35bc47a24348324466454164b8b0377cdf42c8642dfabe475b682af6635d59c26c8f06e7975d52fded))))))
(br 141
(br 158
(br 151
(pk 5 14 0xe64247250b9162ccd66b9a94e516d597ed70b81666a309c4a259e0f)
(br 163
(pk 8 26 0x2e08f21997844bfba69fa8c96c45aaaf6cd59532fbb92ece7da6ecf65d9ab3fd21490228c6f3edb6608befe819de9f39546d4e0be3c1dc5c185e5b5aa192123bfa0d6db2e924a6f0f1ce8cfcfb5374982db63d4d3794c3d977f5f2031731e8c854eb2770df1017c2f9088fa34b5617a32617716d82bdacaa90877dafe475353b8b1e9f521fe6cdf8937fb7c81a32c53791ed36d3ec5e1be99367d844ee09b7f9f29b1e2e1b0fff6d58c3b5dc17474642f0d09c74f8ad42f39a32fb52cb87e8c5ef89be5b39c7cc7ed0f626c8327c868188217b561b044df64cd2d80aadd1f0db5608be42f239ddd43aac89b3f65d085207b4367f37908efa6d78cfe8b92e4ddc165ca7658a46940b)
(pk 8 32 0x6c8f3f519a0aadd3a87b669f9cd2f6db9e9839a603125d73465f255608ef89d73c47089f6b68b063dcd3e62cde9aa91e819d446fea1965d6a4f7598c0ce56c73cd6d9f85e0587e365d776b8241f44b5cfd0106cbb6d376796d6a3b318b82e1a37dd67ea3217ad52f65ce6433e5b6686eb395edb278edd2fe2af3b1eb21b044ea5b3bb35970ba2c1b24420fd65f3c4ee17cf0369a7c05b5d16de3965cb69bbac973f81b1edf016463ba6e2e6fed9bf16036306ac9573709be37d19091e8bfdbd45982a67e5b3909a7071bacba796d64fe17cf538368c241a02d4853e73f4a447374640556ecbad709fc2f0363cbf4bc1c1a60d55bad42f65f0c58fc1f2c06120d45b7c05aca5)))
(br 160
(pk 9 41 0x18f3f0488e24eadb6a6d65d7bac411fe34b1420bbf1d5576025242950a72d5a9c7e1b04dd0fc0b59c9fb44f9f2ef7d844f1153ff60be129a3ace5daa593f0edc4a5317452bd8f393193cd8f40fed765f94aeaa9de6f1f82e7ca34ad228da7a4719c9cedc3f8c9c9b4a79f7769949bd5618bfa72e8d7aecefc2d58a6bd8d2d59b7b55564ef5dfb538ff171c9636f2c55dbbe9dbb4dc68fa9929491da5b0e38d28530cf9693bd54ded59091f7a1f9b71d84a40b0fd4ebad5be53e56b7d6727f0f19b94ca605cc4320b390963c7f80b59cea538ea72780b08bc1f7d2866f552920bc742bfaa602d2b7c25672780a458f3ab08078eab8a734fb56e2ba3fcd09c66c329c8d7da0a5aa563d239ac52fdab1f85d4cdf8e02c539f295390b6f136b1c7e63fdbbcdb0a094f92b8e10142fd9ce2c553a79877c0b8163bf092a9c9e04c7732b1f7554d22a75d9143666b797e02ace725da380908d7cd6adf2473586d4d51e9f21014058fd4eb3914042f06ba730b84e8f8998ad75384e8f85eb3a9beca565c574e631ae8be8784bb54751b035c90dbc0d4a921377)
(br 146
(pk 0 0 0x0)
(br 90
(br 178
(pk 3 4 0x5ddd1adf4b)
(br 151
(pk 5 17 0x36914110365c0591c6bdf2095a9bcfe39bb65d674a2557012173c01776bf6bb56ba17)
(br 98
(pk 5 15 0x33d7b0d7cfb35250a157105496aa326f45595d9ad66cb5d)
(br 95
(pk 6 14 0x2a8240591d30fc2e778becbb1e470c469fddb5a9696aab30c2f104ea1292cb80b9cce555220a7ef343189bc76aaf96a6dbddf)
(br 163
(pk 9 34 0x309191ab5adeb1e025b42ddb365818f614ad7c8311b1f1704d41ad4dfbdf32dbdbe176fe35fbe8cbadbd25c8f4ea5b48b0b1cbb8d7c87e7d29232f9b2cd02dce119af3fe13e54849bdfd67a64868f41e06c8b7e4304dfc8160bb788f5fcefa60c9dc9c34d788d0d7bcd275dacb87f2f9b61ef964bb37e3b2ec6378d36a0354a159ed761595b31c43a6973abfad7078d39a6a6c5d8df6af19c11f47f9b73cfeb52d8be0c6f8b8163c63a5c690bb1ed73341a6ef90227f4f69e83d373dd76d76d9cb1f0c7f8c7170317fbdbbe58c3ea446bdbc0bc35b30e5d6b2d289b8331ebb0352b2e2e19cc7be06a0cb5c7d0bdce528e638951bfad77cb1e0f0bb2ee7921840b10da9b7bd37034a6fc70d3768f8487b1f83d241129db549b98ed701694f93f01bf8956c83263ea6c3fb29217b9f144a2ec7d067ef90ba7d84110bdcfc5ab218c7c223b4da3d6f4b669b3398ceacf175ab2e026d3fe681b4c0d7e1173183dab63b2ed705f3d6ac56681a7cbec790daf7b105c76f42f7cd903444434c6df8b9befe0177b66a9ac91dab63c6952083f234d536c7cd5c9739cedeb2e7525230bf177)
(pk 7 26 0x2a94f1c6bc411fdd50505e4802e9e283dc68017649a9f919be99cb3d547d0feedbd712d30cdb3ee70ff7c478a46c91066e137889bc25b5640591ee3b7dce92aacb882750d05d49772dab))))))
(br 178
(pk 4 11 0x2184ce5cedf4b25dd9fac2cf2391f3f)
(br 163
(pk 9 34 0x15426e247ade8d7be4696fcbb86aa8fb6dbe7ebda7dd6234b9de70834b61cece2d9fdb24b85fec123d0685b0d17e1818d2f92ef7a6fef67e2b6ab081625dbc2637c9a6c7469f2a45b1be6e3f9671d582f71a700b714367b1e7ea34eadf3784db49b9f8b86b460d1fe017b43fc4cae978262f026d76117a1a6f54f92db3c048eb54bcdfd36db2e0dddb5c84aebdb1eaa7f52236381131f681ad4fd07b2e0bd6e0a0d3784e58bb9b8b89be13780b53550b8195cab8bbe36e395d0dbe16d4dd91ea14260fa712e6d07c52814abab723a321ecc6e96fc2fc75671016c2cd04518d4da956e1575af68c85e3491d8ab52daab3417756af1c9703675a30bd19428162bfdbe526314cffb714d93344c308bfc96d975a8d78d21a6381d7171cb6e2868ca51a4058f42b353e77963a146909a302c1b4c0902ca4c7177f11e9ce3e251cd5f5c2363f7ce6eb17cb6a64fb1af68fb6d0ca4274e3f86c1109aac9771dc8c7e96a7e7)
(pk 8 33 0x39d5da994e306a02d68e67eb5e0f09098ce718635edfba0fce6cbb6d8f390bdbe02c56af881621c7dbe0c77e72eeb8e3b4fd7bc0c7e63078cedf430684d2235e8d1a10dc67ce59b7bc8425cedf06aee3e3f46d38d2471080b23a9e68259b8e0cdc71317cb18f09bb8eb8ed587b1f4047e9652cf46b7c5c23d23044413186d9a02857723a50639fadf83e7f1f3b8d34cbbcd6bb9d9e3fef94a5a9c0df2d585c2335e9402d1d6c16746c55506ef9fdd2c797405b8919ca0a77aa8fe1acf86964ba73788dbbc71cc93bd31bee34f698e35e2ed594cdf86af3761)))))))
(br 135
(br 171
(br 158
(pk 8 25 0x6d96c5b9589383e591c749ba127c6ca5f711d31169c5246e6379fab566b6a6edb2d2fea9f892c973f747f656a69e9c6d69cc4c1113e5909fdc537669488e9df74307a50094dcdfd0e018a7056f217f514977dca41e4f12e0285b144508a9c8d75ee4ddc41c133aaf14e8b1a01c1f6b50cac8ed3624e139fa47a9bae9ddf612f4ae206a9d44abb1a2daaa35fad31fe58e74e249f3b)
(br 154
(pk 8 28 0xba29a0e9f8b6d8e63eb45b4a526d31a2525e3fd83c7c9ce29f34eeb29e3792b448f6ba54bdf71d8e6581e386faf6d741438c76fb03c75b95b9c25da9b4ba774f7b9c566fa59cc7578d648f5f7488ec0d748efe5727d55bfc42ec6529cd2d4ed0241cc6fd93f1c0d4fb407c406fe2334ec7df11b8fbd2be6e03ded6da3e6fa4169bab725c7d464eaa2e7e252365d6fb79b5be6f42c2da5ee4df4fe3b7ea57b7afb9bd452cc59b9487)
(pk 8 36 0x21429dccde42c578781fb4e48a3f8904e440755dcbf06d6d331f36f3805d7073dacd8cef7b7cdeaa4ba64631f2fcb78e34aec2ca1d39ee3e95d45548cda5b6f1fc6f5b1786cdb76e85ecdbee8cb5c416fc113f9cc1f0795e5b026aa353823ce90b0eb798f45de3e6d7d9bceedf3274280a028a94463be3a38e6c723cd0daef540d3e4553b366e6fb3426842dc7c77232163eab8d2b50b71f995d85ecd29ce8c73fa52baedbd1f469fb23a91aefb37aedce3b01dacd1d2342aa956e909486cb5de8745e27a1647038d10b215d66c736d216dd444274fe4bb9d76a71141bec8fc4629dc8abae31f4dc39b4a78d1283ad8084cf9fb4b428a707c4ee6f0793c8dcebb4cdb0eed6b83b9ccdbb00eef89493e5e1399b2b)))
(br 174
(br 163
(pk 9 44 0x18bf226c8e3e95d3d79a446756e34b7a05ace159de98e7defd71dce6b429ee1af2dd44a415e9cfd23d516f45b817ae425301754a7022326bce523c4da53a37adf66dd8f48aab1c19b43e638f6211e06eb8d23d0116f2c4ba9c232e71e358ac788da762eba441f4b120116efe3b8d90b18f19217a4392dae7f0d91c02d2abe52c70acc553bb8a448c734005f4b6d8f2521557df14b15fe530f96e6dcaeafb1dbc69bdb59d0c2405f62fa9f7cfb01c416af172a73b81f1c11a62522e995e591e9bc06aa8e439bd2df74c8e0d7a3d772102e70beeb51212979a9ceee9432b39ee42d2c1cdf0c1af5302b391d4e8d437f4b73cf34047691c62fb0300438c4110ae9bcdfab1c57b392e42a7df01d221dc38137e1101601cda642cda943e6391c3602c1c8594e9c06a7e27bfec4ba6aee7bb06bfedbecd01afa3)
(pk 8 28 0xa3c196e0e7b80b07ba4ae24e9642cb707d4e772bbec9e96d725c08a5a3d0e868ce57aa98f02cab0c538dc71746da7c7710f5558a9586c0f43a592735f3449be13764b03c5b8805ef57608f69bc163acbee24c74b834fe0e0fc64da848b42c02d48a46274bbc79bcc6072216e8bdb1c5f61af38d31a62ca68719298d7ef4e245bbd394c564229e183878763d8ba631669aff4b32af94dc6567dd8f02258d1dd16859f7911287ca7bbdf4b2bba51831eea2e4554058953a7183db6061b0770da5df0729834b57d1ba5c8728facc509044ae8d016ba06a6a74b9f1ddbf1f))
(br 180
(br 163
(br 126
(pk 8 26 0x5b9ae179d4942a0d05fbf0935c22e71de436980d1c7c91c195d8a08a3a703d835394f47b350221aa2179d40df925e223aa348528db6d7738940b1b3a48f42f2daab7c111a52e12a31306217a0aef2adc4169ba725c2a1b514c84b5c8e34b7cae917f1b7ac5b9b7045b6524ae753096bcb1d60591ead8e95d644d8827eba6db696045bf0d319d602d5bb7d0c25d2db2d857691d38088198e9e985e3494fae4baa86ebe18a73e996312398cb6db291efbed7739fc7497c71be8ceae2630696d640cdb91cfee757dae3a96e3d88b725c693bd5b91c242df6abed7a63a5ae7ebce2de9be4a60c360d3fb7f14850ea0f14e87026750b)
(pk 8 26 0x35cbfd9bfd7a4871505552904d0b0268c088581ef805a5c571f2a2e78f4e53827e6db296f83e42c1c0c75b795a9af15d2c1d6a348d780b3183e435b8b56a6dd4b70c5fa84c49764bd7c6262ef849495fbb010e1791c025b9fc1f0d84c0d54a6846daf94ba41a16ee617b9c8c25aef7b7e9c6fe9c86358ef90e78e9106a892ebb2955210ea7f95f7f131ccb70b7a6076329eb8c61f04964e8d7855ef415f22dc4253af8769b291d32f1d22d735e645051ed35ce9db0c1d134b0bc7a0a1011f417a312dd4394fbe1b5106eafc9d28262dd0b5b0f9189085544ea779cf6aed4ef359c7d3e6b7a626a0396ee6aab56b576fd448f216a7799d4951c361b71cf15e6b2a3e98336ab8ef16ef7b7a20be4e992d85e75e72ec4f1))
(pk 9 29 0x4a75044368d21642470709f8e41439fc36912172b11ed3366d771a51a427502c47a611a511bbf1121316f166318b6c06e0583aceeb16e47163131b6cde040c1e5b1dd1a42c0583928ff093bc776fa34a4a7b38490b25073dc377385b8168c961202e7ce202d16965242dced70736cacf7094f9af06fe29e9eee92dc24e2d64aa21525c2de0aadce205b5d3eb54b46b7b4c77af94f8f0cda1d871ee4158f1dc478105bf106a77dc47073b0eca40cee361b92fa42df1216964a529c6fb9ee1bba61a3519eaaf827aee721bfa7c023b4fa561bb7ad746a5ba5c6e88e44e93f816c7097166dd6404fe7add2e81642c365223714690b856b9c4388d6dce25cc4a776ba5ab896ec2a8de8589827ae7f25d8aba9f1d9b69c7face910dc0ca51a0ee2c76fb99d))
(br 186
(br 126
(br 163
(pk 8 28 0xc5731cc1c8f42a8653e9966a3dd8a06e48f73515fe6dcfd43273961af0894928050b06804a4d623d06360139a5a7cb74601b986e93140c050ce9f27242d2c49be0707ae3143809481bf87b139526fe9be5f647aaa971189877946990eeb91f7337e5b830684d38e435fedc9bc8196e3a1d731bebbcfe1ea74053d17dc4360edb16d4bec73aa1d72471f0f9e2df4ce00d19af3fbae445355462dc8f6b712e2de184bb9476b86bfa4a75147c2ab566ad76a6c672b8c522aa9bc8d23fadbeebe058b60396aaf9154f63f262be40b239d3ae947bf59fcd73a25df29c7)
(pk 8 28 0x3b747302df60d39177ededd2f23d55319d3211d392e0d046be1b74846e685a5629c85b9a58ce3179a65f64f2dc12a7bee3b46721b216478b0b763dfc748170c4c0c1dc4539af1046ffb7ca561b512b90b3fae9de4757d8e4f488e9cef80a97f4ea208bed5494e5f31f4580d01ee3c04a42626d11a702c8f55b8825b8a7baa6af9fe016971bfa61c4f9625c75707b363384c63e9fbcbee4d4bf0695e5b16e5d4a08be42dc39f755df4b2566bd8e8c29e8f39b14974c7a88bee02477d91e9c2c3564260de5b7d8efe145d48c05976ac7d2f23b9cb65de2a722531fe5b7e7c7f0142c48959af43349754e06c783b1d5fd7))
(br 120
(pk 8 33 0x29a291a8a444d9d43ad38b11b9008458a210f796e910ad3450e258f94c182189628160f2792bac2b63d67a6725b045448581a3e49c5124e36216fe0740596f4c0dd2913ab788bf7b6e6154cbe4b647513bc41462cf4fac94367521a643d640674fe1224e4f488e71f01b903a5c85ef84659432303cca29ea1537e2ce522a24a016f0522721545a889a61af7786c4aea03c0b0a9c91f39fc412ac7df30512922122d871d59016b54e8a73bb2c98bde5220e7f0b724e537225a248fda3ef9ba0263ee63acd46fdf044417caca883ace42867f21624eae09048edda9cbf2bdbeb393c1e8f86c85b9cfe24eb33e03a3488ba84d7893aa822fb2baecde072b)
(pk 9 29 0x11a252996ecd505514688da724e910b742aa12796639fe16e4b8a24c547a291b3a76dd610a5264b71d80a3378190543096baabe4fea90647e3cb25bf98b1a421487639d46c42deeb128161ce9a59bceaeb017440c25f7b97b1df8a5f27487832b50163d8d92597b8e8521f58e602df3edcc734b5c8401675fc960caf893d1a714e52c517a42e42177ee4a4de99217f69a301d1810dfa502dd6460ed72dd14a625d29fdf707a147302c9e750146a1802c9515ce31f7ee74eaa09960695dd90cbb399d5f257e3e2dc2df7e5381318950ef682a8a440b0311ecac970697636aa96463b13314125b88c6bdaee909638ce4700b8d7ea2580b0f64d8348ea2e483263ad818072c7276198f6496ae8a0322bf802d1a92326f105a9b36e469774132b0b73e4fe209bc9e2f4ef16e9574779fc4cc6aa2069591e2c1212dfc48e4939adf7378ef1cf94b131d2b819740cb70f629a22902e3ff61ac977dcde02251317625b6b3a1a321fdad81df69ea742c2dd4c267c128b77337a44f5415f6b6d74ac2576a28d2b825c73143ad93e98b622a92321f539d5651a2dcaf1f0256dc8b6071249c8d8b035ddf)))
(pk 9 28 0x12893a56a6123c4a8aeb2b84ea723008ecf753c7c9e1cc4e1905216afa5e0f95d2b296f86dfc49dfa3f5af1a09c640d741bd150d74e6fd96748fd461c04ee6a6fd10b131fe39d7c2de561ba59f68aba53a348892573e435380b23bb4588b016312fcb65786cfe42a72b9fa248a2beec7ec7cd6a57e6158b3d3036fa9c9385bed92b1d8639cfbac9e2acad7624e6f0c6e802e177f88ff54f93c376d8187f111a190dfb8e6b447e328d4cc162dcf74893c748f84e4bb15e6917493cf54c9eea742c739f09f4e6f8652e2129aee96e9c4d948ffa9b2dd78c2251e1e53dd098ff57c8c47540b11cb37d2e9f3fb2242c490c191f016024f530e0bb4d23ad7b70c2caf3f893a84c0dd64f4309e2c0691f5db2247fa44ba8c274f8dc5716e3e6f5d4c94a5b2e9143714bcf7074586ee91ded8ea749ccd78c554df7b857829adf6a6730d796e15813dbb7ebe23130d7c7d0c8f9fa312921613539d05bad94e8d2d542b0989488b60234ee6e3d57c5f0992ec54890b6fbed2c0c1dfd142dc0584d0c8d540e56229d29102c1d74dfae5dc777)))))
(br 174
(br 163
(br 145
(br 123
(pk 7 20 0x38d79ea56a898f07a11a5ef7c802dee8b434623215550c4d90bcc7d02cb70040b1ee2dc3c9142fd78805aec0f0a46c11fa87e68371c10f3040f438ffdd3056daa438242d5b6a889b6683c69555381653ae42d9e6f)
(br 158
(pk 7 26 0x8c8deffb59ce34cfb6faa37f8212e6f4d4d7fabbc9f7ab00bd71bcd27f4645b03c0516cd3b8eed8f4772ff3f5d7a64bad5ab0e6281f577e1b314682dfbee9a33a6c7d81f5c22dfa9368dfc4ee1b6fda9b078d206b525dab7dd935d0a3410f681647ad7341a6c34e6d3bcf9edcf91a7edbf07919bc851923a16039f56ae7212161f)
(br 88
(pk 6 19 0x1b4577cbf87574fd6e51f8e0671aa23cd1b74dbcf5c06b63b77135e00a1651068165b15a0d8ff6e73ed4ef359c3773818d2aae2239af032eef6e3ea34841f)
(pk 9 33 0x17aadc4acd5b36fd955f2eee7037da1a0ad4c64147fdfc655b8facd7cb5d16ef282ab7da5b3583d9a636bad5dc386fdf27fdbc2123eb3c0d178e232fa7e98dfbe69d530aafd9f7a9bc5008efdedd5bbf50f62f247ad71044db536b5dafb73a3954a6f9230eae1886bc3cae022f4b6b5e56bec032ee8b73ef40f94f695cdaeed4da335f02cc2c158eb5e5ba68d5f73b3cfed7a27c9f7b4f97773a929a102b30b7f8a573168bba327f3783ecf42c5342e2b7a7ab9eec1367f2178b1a036781a1367f06e38dfa0a52a38e9fc286c78098f671871f3cb20cf93196dbf1365723d66a531d67474c362543319086c0c1e57af8b68580ff4cbe26c34ae9f51c2d7078530d2bb04fed702cd70659e1af6e777a72458a0d11c0d7877ce298a1a62d501b8b1f4363cc7ff7688c3e98eea4169577ca32a26f4642d28eef79490bb381a08a1a3e42c360fa7210373c42fedcfc4096a9eff61b5106a7c1c254ef6fb56461fb0c7aa910d9fd160eb54ab29f5135e9dc76ace2f74e634363c1d6773b1c6bd54d6c5711a435dc1f2103a15cf7697))))
(br 134
(pk 8 24 0x21a5fda9cb1fa19f68f55b9ac6955235bb6b8974c1f65a3432b40f3f6bad9d2f3232d215c598f4e0d4dd31f43dadaa9f822c2eb0d9bdae06058a78c9bc05a161f43f8c9850b25d09191a5452d0cbbcd7bd1642da6c38c68f8318c98ac713687f642f6a2cc53156c91e2dd3862aa6c43e9da4da734da2529f621d37ab0b3850c0c6bfec3d86c5bc7072ca1612eef0b1c1dfc1affbd72190c9b3f86c1eb71728ab872d7489bd198b0728c381642fb0b8e9725691e9fcae430dab1f7ae858621af5b0fef4cd53834cdfb0701d180b0d3b55b81b1e999b0ca25742cdb2231a8eac11ad381634a4b35ae1b036ad6c5b5307aa431777)
(br 140
(pk 6 20 0x6acfb03fbc25b9c4fc2a67dd81efe1b3578e16e0585b8721631eb8560f98f4e1f8c653c6bdf2c8583ecf4929148748b5acd47dc7e437b8fda33edc48e5b7721)
(br 136
(pk 7 24 0x3147f510167e9675e98fc69379ac4230a5c21bb6fdef3fe297635e3e9f98abb4b4d6cfe424ba5a8bfa52f795b9f4c6cf36a3a32b7edc3f232511d7903552929a11af23891e5a735242e00b0d787dcd46067f2ec5e994d1dafbd1ef0bd36d6b9276ac19a8d669817f25d96df2338d7b347e8585b217bf3d494b70596fc0b230f4d2d25f2d590b77)
(br 180
(pk 7 30 0x7d8ff9b52865b66b14a3d2d5db98fe623aa8b07bb91cf70111d34292ca4b725c33ee34059098e0aa891d3a73a52c38ded30ac8f763b80b0ad85aeb62b9283a173c8581bc402d0cc6aaa70ad9e6f093f)
(br 115
(pk 0 0 0x0)
(br 124
(pk 7 33 0x1d6c23042e4b8a71697d2153f462bb75b0ed0ade60f6f5fc74c5e2b578e31f0b565b0dace0f4339db1fd84e5064c7d4daa846e42ec2aa3f6ac9b2121d395b9f6629b5f76445d906d385c8c72fb874c8c8929eef1dab215502cfb6f5ab3921298ba386fc17fb07ed81612bb494b24e532dc7c91c5d55ab1f91bdcfb0160402d488ca4f74357)
(pk 9 26 0x5d1e9af715d862a9e2e9aedab14fec5cfbf059ee20168e6dab84a68c31e1554b0622d1e95c6935af6c794bfae223aaee00b3fed82f762fb1e52e924e1af1b097768bc246c79acaa05835bc6bf49bd76550224e92db4b0f3683c378622f6805bac1e35e5bfb37aa919aea437b903136ebe187d928dc672b4647c5ace6de13bcd752aa5b0795ba9ed56dfd1f5165226cbd868196bf66d47a5ee19bd540b3a6491656bac6bd19161db94b6fde14317a62daae782e16e996a950c0b19dab0330c8802fedabaa1af4616c0b237cb57a6cb51af6ad67305edd1e88d4a4a5bb8a72b73beda188f7a40b2337aaab835c5f6cc28f4feeb02d9ef78196cdb74ff48755252d4e33927029f169bd5fc058392d6c9403f7b930ab8b7673785f2546ab7674b6928d79b6edfd0749368b82e8e5705e891912f7605aa8675b3ec93b3dab3b89c7))))))))
(br 145
(br 158
(pk 9 40 0x1f5cbcd18e87d6f9587e1d9fde25b3f36ced38d0cbee8fb91a518e93cf507f0c0b00bc563c0f9a0f8058fdb699f323d0461e1b148f57b6a6c1f4ca327abcc343e84d9fdd3cce41a02634283f7e1fc5805bf90c4d307f868ccae9dae10c0ba6430eb503c583c5302c9e240f69c50a8b06bb87e0cf2b6f4741eb56028d2730c36d70324e12b23873badb536c50453dad49efd574de06316b4c635edfbcd3234b6c7723ed6b83e23a10b61226c38d247305117eaba3536b6417bf04476fb8d0714c647a067737be69d51166ff16cfc970d9dd64647b936c327bee3b4624edf84a9d483f83defc05b6778ce24e853dd3212c7bcc0ba66f07b5d77ec45a325d6a24e6f6bc68e73dd05959eacd7114e8c371af5d7745808ead4c7b7d1efb671992380a24ed742c5b048d20e8b773cd09c818ee393b9b775e7f4e351fc698d23dca380a2169592711c6e11ef093dd4583d91b5fed0a08b7ac26fdde992e1270634ad436d5aa9bc128597548db4daec2071b3e6d105fdaaad48e578e9ca1908199b4c8bde80ad730927118784b8a5)
(br 160
(pk 7 31 0xfa04f779c6405a7197ec79b4923eeb5c3d982db1a4fe2328de538e994ce518975c91232f71c47f253aa39c2cd3b93c7bd11d7c85ab05277466f1d0684b5dab57f7a7788f6975b5af8f638fc38db8ec34e03b1e775506bec11210d81a324b88277b56a746124bc477232d880b4159a579f8d2d58dfc5567c6f31e13b57519075aa9c7eaf8d7aed0b)
(br 126
(pk 0 0 0x0)
(br 115
(pk 6 18 0x4e3c6708d3cac91c7aa85b8515e325da25f30f381efb9570eb8f753dde793c059b4382fe1254c7aa76da7dde679f92707d5f12a3)
(br 134
(pk 3 3 0x536ad187)
(br 104
(pk 5 19 0x1c04fc1a60822066f5d1df0df187f9e714a8da6074ba9c8cabb5dab)
(br 109
(pk 6 25 0x49c828941574db0dabdf95a35ee75ab34cf5dadc24f443f47093cc99e0523e0c13ae12702f1c63d3a3c12ae03619f03bcf47cf74c8d7ad5859ad7a677a141fde827893e79e3a3)
(pk 9 36 0x863ecfc3cc50e6397c1a026f244eb1f4c3d4a7767ee5b611aeb90751e9e9de33a65d7b141f3d4bf6d799f90c1c5ea53691fc28ef7f0e4fce80d30ebc3ffb46312b40746b6430324338a7fa6e73d476440f35e17cbf002b397e6f1daa9ef4eea8a1a19044af0d8247d30e8eedaf1f03e11b49192aed656a119f847dd7ddfa9fe983cf71cbeeb5aa3b3786c4a246908d8e527f66d648f41acd63dfa83c76da5f73dc24de3496e9d12ee123e2ded4be79f647d0cc39f8e853bd6a0e255f84b4cc7fb2f8a08381635e11fba0e95ce8563d841e8d21247bb66ac830381e3eae0e5195ecdaa8be0881be5478eb1d8f6bb084b6c128646cd6dd90d8346925c94b61f7a091fb68e73e5607e49eaeac10ca0af7226dd671d11afe3e575af3d41103378d79fd8fa607b2b612511f06d59486cfeb2f9cfe21ea123ee23416136b374fcfff74cb66f2f60590ed43647cc60c1fcff1d6a1ae71281dd874fe3d9b4d2cd33d2e4165606e123eae476adbd8d0f7cf29278221fa3010d8d2576aca72b23ee205b1ed707dbd0309619f))))))))
(br 143
(br 126
(pk 5 12 0x870d5e8c674a43aae75a8d7a4a58bec56d)
(br 180
(pk 2 1 0x49fb)
(br 154
(pk 8 23 0x6f6e9df848f4d6fb97caf7bcb7e61595ecf4f41e1bbadfce9864707bb2f7b5ab1f7b4b6de95e6b7dc0c373bdd20e3f31f3886a53cc2fb3a1f9771ae7a70a7b73c8e7794d524976ec86e4d6de805e94a06fd61fc30ff690ce9761cbb54bb5262ef5ab13d0c0d1bce679193fa739c1e94e11caecb123bc17f3d2b91494fba58f2bdb40a938c1871be7ec9167d101412ad6f61b5a67a71c682fe7b900feca6e9441a4bb6a1bcdad2bf6c7c79f845ceb6ad748f4a51948bec2fa192bd445c121d553e3f6d9bc0b)
(pk 9 32 0x232498d3923f0bf7982c058c6da5291e87ddb17a6fa61c8ceb24a0d3058bd37d329a32d3a6cb55b17ca646be898bb46be104c947c4fda23d46b0b6cde97ec1afc55d79d7c11d36bbaf46835faabe34e1aa1f6948d255fbaa41249461cba8e617782fd3414bf513d41a0e7ed594c8dd775a7d8f233dfe6a2d591db47eafd3c580dcebc94d91fbf238bd266be77e1105a0adf99c39a6471ed1f25ed8b309a4627eb7a0ffb0166fa2e5b035eeb0f62f1f6f5ab5d29016f6e8c91cef1f8560eaaa7116030ba3ee48b3f1ca352d45634c696b226f551c9c6bc3c9c68656c6d2e5db8edddf4c17ff60d727fbb36951e779dba45546bce88b7247aaa0f6ac8eaf94f984bf652911af1f9c9c1c058ed4e06f3da6d12ebe183fda54eda4f5517caf1db56a24699cf14dab864b8cabb9d2b))))
(pk 9 32 0x17117bd8b47b4e02c7d1174e8d8c84b685f083c968cbf293373c1f1fa4a44d74c1788872c7a6301786c83d225346e729e7a490b551a7ecfb005d97c8bb3d575610bc291554685ceefb47265b425242e964102f8788fd4fe7dbbb5d4e42d2cd78c91eaf634e1a205786ecae24ed86ec7a9c04af6bb68056bb6a0a0247172ee99f738df25d98f7f0d36f9c6d0d9d2ecec5b8fdf703538b4aaa656524af23d1d24485b6973b568caab7ade1dda2dc5f53a786d4ced3b60cf770ac78fbba74a37b1745c054c9b7ec85a32a7e25daa5dad22dcdbcf873cbdb91e914ca9c1aaa818e808f702b5cad5128f3b5a33f58af2167f4deadc5c0b24e5d237107645769ea773c7c120938b73ae97b8ec07f9ff62ea29e48a9668cf2de34178b1642deee7893cb174b7eb049f3f880b5391c3))))
(br 180
(br 163
(br 140
(pk 8 30 0x6fc8c9aaf6fd51df6ea7f033bd223483bbb3c1f6ba4909486fddd3db6f2b57c9bd2f1f4b6623b81a0eaab50f7bf07b2dd1c77b21891856a74bde60fb5d24ef414ebd78d236ceada5e66fa3496c46fd7723bde3e83ed7379af16701635e63594f96ed7fb0b77153a1a61d789091cb7ab638ee1183a9c2ab535e6d548f58a158d2f787b1f4de5536ebdf34ce72c61016477c81d38d1fc8efb1790b082dcd2cfc9611e9d2df22085e1b03dd48ddd8e423f217a6c553649fbbb)
(br 134
(br 126
(pk 8 31 0x2da98448e732fa2dfddfa889b43085a7bfc2fd4dfb1d3882178d2fb2b80550b4e7302d22044c7f9210b02c3c489b4db45fc757b11fdac1ef7e9b2e209185e1c60d50c7bf28c91042f23d6fbec0efe1b3ae9fdb8b61afda928b1229c1329c35f7bf478c2f0356c1c42cd205bf5191ec26349553ac72a9fd8e0c6b039b5fc1e29dd41b1fadf6349f66bc1af75d15703898fe85cb264aefb53d7)
(pk 9 30 0x517503d56281bd368580cdfe2ab85706f79bd0d16df91e90b1f659aff3480588e1ef14577518f8a1b21d3663434a25214b4b8859b763b08180d556405e289700b19d658264bb0ac8d3fa8c68e3f11e9fcb20587dcd822df4337835ef613de3ed51be59bf47a611ea89f92db72981305bef7822924b6f616394eab14ae0166f2ba17a9bfb21b5c261b2b9cd8a534a46df07cc55d8227342d858e0e0be594d2e2162bdea9cbc77b6f5ef7ea1af7bdac3599db76bbaf0e4b9bc8f58494a2c6af22518469a60440b00bdb00bebdfab356b87638a6fe0d1af6bbdba64244c02eb72c8aed20c8cdbfea6c02daf54aa2f01c4cfa0440ca66b0980b0e730a9828cadc7f0c369f9b756e7f65c0b04c3411553191d0c3606c24b8fa84069ac5e40439bc2634b7a179d58e1b591fab75521920691307b0ba42a46eb6b822c502c8326351378fa92c703fb2ce51066dcf626f1a50c0f841104f1c3bc7b1fab70965c2b398fa6f59c04eac72889bf87e13d7963fa7e08ace0f30c33990d0966ecb2943f46634b28837bd8f4e0358e5dd5dacb8bed4da1ac9d4fe1286d38fa42fbdf5b))
(br 145
(br 123
(pk 6 20 0x3488469bba68d5b1af7bc21a612b3855a9b46016fbb207df802d0d1aca37e40fae5a87cfba200b5ba735c5e5242d9e6f)
(pk 9 29 0x380ceb0703a63ac369dae5b8e6840eae520716e85802f697c4f8161e150fa0e3491ea7d4565bd0bc85b560fb3c84eade16e0782de987855af432d7e3c8535e097770ec7ad78d7bdc842ba13696e42c0594ddc1ba7733694d6dfab78188640b121d6aeee4262d307c859497d190ae208d38eac92e5b5a8b7a3ca54410e9d8a4d4c7bf77a6349081f0ede8ee2f29d2f5edfcde3b8312e2dfcdae5a8ef0abd96b0d442f291ddfc990e9f3e454de17c182a1f062ee990345544de9fa7b418bfa6597034fe7e106942e163dedc741e06185bfe202eab6b7ab215fe6b5ab1e1a751a4b73f94bcd9e2da5c5bd74ffd8daef8e539d6fb2178acf25eec7f0d361a1148af606866d0f0ea8f1dedc12f05216190da71acec7a33155ea8eb03c2fe6d3aee15d1b99b4b77642030166f3f90b0f81fde8eec221abc40d2153d318edb4eda50a75f54242fa16439e0690b213169a7198bb6061bb1edea1873890b53be59ec70440d4e5e25cdb01dab57ea6f11b986bde7671187b2e29df8e68596e6280f1c5b80b11d6c850a9784eba5048af4e422ddda5e63534ef011af23590b6969b569f8d))
(pk 9 40 0xda3092d5bcb6ff098208ac86cc617b064d6a3dd5ab92fec6af0d525b58feeabd92c8f4fe0ddcfb4b86f29dab3856f307b3e19b6341fe94ae3bbec1fb40b1ae23d865dc1ecf0178a1dd2a392c522f731540b131dc7752742ba97bc3db155bbe4e8d7b71a40c26a34e0d780c0b6bac84d9e94d367425252d5b897b4ee0e92a51a51735b0b6fb294bbd00c24737f53a516d491dd81ec016ee8e1def1f4852f7c8756b3f9bd8482cbb0bc8c0b3d5ad1d5dd28c23a0d7cc16889406a776260ebbba646b575e423e873ad6e12ddef42300b4295f2e66280ddd5cc59237e3a61a20887b0d96c05bbeac0f6f92523a9bb8af8bae1f04cd66b92f6acff6159d405a8948ea9e2c770ee14bdef6f4847d2515c4d056ba16e214585d54c0588fae4b45fc80c496a36236b28fd8d23a5192523ab0a180b1d6dc710f0bcd9e12bdbec7497e273557736b147d23b8dd977bd24a146cf965f6e20e067e116d7c206aab53dfec059cd9e016a4da2f07a3484b7))))
(br 158
(pk 8 31 0x10c5f9583d8f5a928194e465b134282395b6ca50a0f379f92b9c0d5e7b8082611d0b6d25098275495ef4dfa6868dcc733a216d7e90b78f6bb8a15b6db8524872c9596db60f1a50cef73819d54dae9635ee97712eea348ee2023ac2733b1f66bf0babcd5b9de0f0330d3be5ab55016474447edf6b882cb88e858316d58f5d25e9c0d1cde3eacaabed2c5e35e9ef4baa442dcd251a433e0e66711c620fda07cadbd1af65d8f119f1816314140ca6ee03fd42f31b7a2a6c1e8058dc1e06b7ade3ae12986379fef9674f62cf74b0a0a56a6968b07a77a48c46bc373f518111b6f492b63f5dfd0d79d0e0993f4d24f72d69d9732e314b539588fbd0739ced1a424a216b627c5e5b7371cf)
(br 160
(br 176
(pk 7 22 0x6bd2ed869109e383ea595895f677b7a244a5234d13ed0b9590b4f4677b746b08184a388ee67dcf8cbb681fd8d3056ac476d773ecfc2509cac389f6123d4152d4474858fc26afcae9c4aaf8fc3d84a10fd2b6d6da477c95b68eacec29f0939948fdbe82c133ee0b4c473b)
(pk 9 32 0x1445efb239dee90c2c5e9f6943b91c8dfb7125491dd0b216ff46231ffd2859589591c2bbaa2a7069f7ab4cb7aadd49f62918a9f2cc7fb3ef5625deab7234ce8595925de3f5757712d52350b14f120b22b32c1a92aa762338e9bf52addf7016d592e0f73ee277da7ca369cda84c20bf1d1c35e476d3990d3124b0e2792b0a43a7b4c95fc473da2173e2f4f96d0bddd185f3a10aba4742e5784da4a9595e1bb4d831de98eeef2984d38828d21ba3577092a995e07f66d91017a553894face35e25c2eb6a6d22089f60dab29dbd2934a8ac9df8fbe3b8efbe7794f6a446bf6c3b8ef2e568d06f8efb551dca50b31cee2fb8b1908d79de60b31f68a22f53a512e1db70c86e9256e94f6fb63d3235e8c4f3beda99de4ac08e899d2e24c8949098e9f8713f81a494cfa5a8bb9ccecdf075d09016addbd1fa84d745edb39cb2131d49dcdf39a160ff6d89c31f6274c734acfc736f9d8274f5f))
(pk 8 29 0x12ad5320163059d6bb7a86a72c92a118eea590b18d5ebe1b701a57cad805d52110d3947f53af0ad6a6352bd772c4b63925920b42c3380b538850badc42c05ef497744f013b2b0958bcea575acb6fcc1699553584ab61cef01642d4dbd828baae02ca0a6499a604d7c745e5053d9b37d105ef5523aec82d4efb81a98840b4a257a8960a757ced2be3abd855224743005830bba75df8548eaa4b17ed2505fad104a30a4bd592e0a1d53ad955eaee005cad22059e861277bde063e8eb4402d643ed1679d6ec1d435b51daf94158e7e2ea10107282f7a45ae7f6395f86cf1b5de993a90584783ccd5767aadc1a8aeedcafddb5ce82f828ef5d85e57deed863df88f56bb3b00df32d55bd216423f9f))))
(br 126
(pk 8 39 0x5e1d0fe3665c129e6d0f03171fc4c97235566c445ce9e7e3e5b3efee2aa789e9624e7a6cb9554e39974f84b5dce0473c7c254eaae252e4711d06b680e9c1f2daa84d24063e7239cb4ca5edb3b39c8c0424ea4fa16920ea739dcc94b652723b712dc2162f18e16f87423d757d869c8483c0b8be755a2ede891efb15aa32f6e60b2d2da5d662cd9b7df30e5cdb5bbf53edc85f8e1d0e02aa6ae4a584fb04220ef9e25517e18a70bbc17165c05f21163c1e8598eab1f0ebab0f9bf4c42cb72983c0c11638561525cdff10151294b217ce28ad89a28172d8985f2b04cdf17079bf4e4f8909d4cc7520e0fb89bc7697a56ba46e747)
(br 120
(pk 8 28 0x5f694c7c6fc7db68c90aab7a5ea723b99b4870b9df61393e379bc3fedbdc794cfbee722e61c505e1876a82fd655e73083555d6a60f2fc9e5f11cdefd1c891fc85a5c23a174e7f5ce8a49c95a99f92b39b7fef808496c842a4f078be3faa0e65bdfab1f09c2ea77ca32b20c3f0e1bdfd01907a7a874d3d853df95b6733849cad4edce65b8aa55c55951308b94927215384e2dc1cec7caba32328f82e8fb990bec8e0787e755462c67092b1385fe8f4c25f2477413e44b57321629167d4eeb7396d54c553e1317ee53a5e916d4acb61537a3e5f813914a99d95e06460f761165e52737d85506847ef9275d95c8c8e22fc93c876849c8b4e2bda9bede25dfd645baea5)
(br 186
(br 96
(pk 8 33 0x2477c1f1f18ad5849e738e42c7fc50c4e8d23fb7a34360beaaca51fa584a8a1f071bf8e8c85444a266fc31da563903de9c5f6dace47531a423cea4e387192e3b42822a5552c8583af931faf7e29b2a66384b8befcdfdedab39a14761a0693df94acc78d1da1564eaa606d5c14c76fc6c6fd67c70f2f7edc2fd93c30eb5dc1754de59c1eeb6baa90b7d9fef8d5e38707d449381e4b0724e0d1d75e316f81eec0c4bb16350c2f4ad45ab2903d0b07c730a892567e43ce10b1307d1a170791b08eca4b7)
(br 146
(pk 6 29 0x308675dfb1a77d2f437ddd64f3aa3532721b0929035392862a529df23d4c8cec29111c5c7e8e3279bf1cfb3f27ea9270939d885cb3ef9c84260ebb)
(br 140
(pk 5 25 0x244e4f0b8d105a6dab5107809bc9e2dceaf36f9271fa1848548fec9776730721)
(br 158
(pk 5 20 0x23a1692174b5307bec4ad465640c8e7c4ffdc309392283e4a8d)
(pk 9 32 0x490708e1273adf5737b14267c162aa8487b24ed7f903e8a150742c0cea78376228628d91eaed39f2dfd50a9b7a8c4996fd4834ea017ca321559c62752397b5c0376b537954aea729230fef9764a5a514d925914d26b842c27e4f9d70339b5692aa9675229278d0951509242287c4bf297b5d84f903f3e96c526448562ba792742c42cfd76339d41e89b652910a9bd5485441c85aedf19ca7d2e1885a88ce27d3c0c1c05cc4c99c762c7c677dd856742be3104038fb1ea897b51176c2f01c68ff2788a052f594b07fbec72798ee49fc21899cdf1df323fb7937c7b3145e525d63d525fd792d5eec5d8fb0a16638fd1cdf3b1777cbaa46f10b27f7ce4f78ce95c9c2fc2933743de98343c8ed4d8b975bf5417d581c62e3d80fa642cfc75e3897093f1407cfd10aaa67e5e29e3b0ba8aaba94ea9f4bc7e0c63f0af6c7926fa99d9565897e14524e1b79738e182e77df721696911dbe38600ea8f7c763d7b06beeb2d5885a5cc7a653be1ec7e45494b514bd0c9e9f121777cae068d3f53790bd55250a8cb154417a1649d76963b1f9a437bf507a4aca5bee4f37d1979834a9f5146232513fb)))))
(br 210
(pk 6 22 0x398fd6c84050b92d323b9dab0bc629f5d6d297a285c360e130bc1f6f4e5193a9cd74854e3b43292dd322d89c877657)
(pk 9 38 0x4f8d724e46b38e93f1c8f4111289a63483597119771d1a9faa6f32e2f830fe891cae4365c265e9249e731e59748e8598e8a4bd58de963f445976b9148596e1ee4523df23a58fcae9f2162e1273b15ea23b22898433933a5e15379ea7e4f1a4050bd5b91c76576ad9762b9c24e859184c2f2b045e72164f2dc2f84554f16edf4b1db09184c2e2709e3b8ebb0985dbe0f7dd3206027bb152d54360e3a458f82fc7c36aa0e3102a342f65d0abb214a6feb91dab09c05d49c8f9176aceb471cdfa692023e4fc8f5bf012791c94e50c6907822b34e02fefbecf7175f8fd0dad121ff1eec87ae0fce469534e78e0d0da4839bd1f5a5552d0a4565c939550b61055df53ac809493c85afc360e7309c7d184a8587c3f8b91c272d242aa968565d0c8c26761b49270977d0c622e06127a61275a5abc75d90b2eaa3f43a5a14134342c0ba58390b65c93eb4393d5b49417dd6bdae914282e9e49c36aa42960206cb8390b1d3f612395865d1c4df65b8045b87522c55dfd849c49090b432784ec2851d919cd2b10bdfe75b))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4.result
