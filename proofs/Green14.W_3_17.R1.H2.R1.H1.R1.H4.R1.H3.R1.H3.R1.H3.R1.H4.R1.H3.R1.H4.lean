import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4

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

private def cellTable : Nat := 0x4002760002f0000880084c00454f1bc4791e13caf0400438efbbd001078000f9dc76ceebb5000e13b2ec4003d8ebbad000ee8000840001a00004749d13a6e84003fce7b9d000f139ae61d472ceab9500032392e41e671e001490008938ae21c670e00189000a6382e0400184dfb7c709bd800354000ee0006f000e7372dc1ba6dcddb6d000bd36ada40012e00199000dd362d81b26be001846b9ad366d61bc6ae001a90004f352d4400180d3b4d0004d800599a468cd2b4500048800639a067e000da6799d80032c000da0004d0009a8008440006e00012659958008919464ccbb2500101322c819863cccb1d000f031ac619a62e0018262989336c419c61cd0b0c6a9858002bc00266000a260981306c04002fe0019b0004e2fabe17e5ecbfaf5000b18002c9785de0010f0007b8005f1745ccbaae45d9712f2b840008e001eb000f72dab616e5ae001c65a9698007916859e0006b000402cab216658e000ba5896180068400178afabc5815d8005bc0023cadab45715980038c00162001b2559558006f15454cabaa5000af2a2a815853cb7a9c6114d80071400278a5a9500066292a44002ca001085194528ea24002d2000f050941286a04001ae001df000148008113c4ec9ea75000008000240044e002224d93526e9a1384ce002204c931800851304be002004b92d8001012c4ac9ca55000d62529440033893a4c4f9258007340012600045000332429040007a0004b0001823a8e11e46c8fa34489192468c4001160007c4591522e8a12444c9fa250006880023c0031887a1c4410d8005d40024485a14431098003a40031483a0d000b68007c4000c481a05000fa202804000f07f9fd0002e800150fc3ec7e9f4410f920a7c1083dc889ed0008d8001ec00354799e43d0f1800378f03be0007300103800070ec3ae0001900015800098e839e0001f001058003b0e438e0022c388e11ca700e637c749bc3a8dd8007cc000b46d9b50002c1b26c0dc35c769ad000ed800740d434c6a9a50005c1a2684002b86799d0005a8005c40038065994330c919a640ee31e0015b00052800650c430c6298500069800184000bc5f97d001068007d8bc2ee0002d001041725c0ba2de001ca2d8b517a5a4001305996500079162580c02bc6095c318ad1ea5614c2ae0014700050800318a829c5494d000ac800618a428e00156288a114a5040025e001b9000e98000cc003f44d935000211324c4000904b92c2709513a4a40034449924278918002140010e00051000ec11a4608e22c47915000551124409021e000b70006710a4208620c4f9050006280069c001103f8fc2007d8003ec003f2000561e8798006d8781de000821d8758006b8741cc3d8e41f0718002540037e001e70001d0da36400046002190000d0d234400450338cc1a8650d632400070318c5000128000506017e001fc1785d8001385c16c308b41b8590de2c4001f02b8ad000bb0aa2a07014e00197000460a22840017c2789d0009c8006484c12e001721284909a2405211c4088d000aa800514000fc21885000cf082200440fe001a50008507a1e03e0ee0014b00029800720380de001d60d835800750340ce00035000f4062184000e01785c0c82d8005e02c0ac1c8540e82980058400152000690003a04a1202608e001900882104e1040015a001360781d8003981c06c0f8340a01980032400302000a60581502e0a4002860011604811026084001de000eb000d88006d00c02c068140380980054c002d40380c0200501e0201800c228042a801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x11000300000000000000000000000000000000, 0x68404c44000000000000000000000000000000) :=
(br 118
(br 162
(br 165
(br 161
(br 188
(pk 8 27 0x21bac879211433b16b36729d1cc4ec23fcf7c75a9ee5be732aed16e4a2676ee855df552edeb28e9ca776b33b6e99ef1b35fccc97b938f5224b68e60386648bf1cbdc2759d1278ef516b36fb1a0d6e96bd67f1df57649ec7b9535c88ed789b97b2cfb1d15019ee7a17c36e837ac1b26b53df0b1f185bbbeaf6733c5ec72bcabad84490dee6789d84ef76af42bf689c764cc25a033996b96fe309ce6b527c7af6d0802e52add76b5d6a678e8e6a71385088bc2542d71f67f8422d19eedaf0555)
(br 184
(pk 7 18 0x1921d6e13eaa6b950527814522adbb08c4482684224e61c7324447455425bbec69672e6b52badc1c420846bfb05caa5e0b97add4615a649cc145266a086c5e62397dae306115553a85fb)
(br 192
(pk 8 22 0x4f87a731d10c8849cf365f01151898c9f30613d181a9cc75ba2f2af284fbec025f07178eb185ecc0e440bf2874a9e43a2f0a4a90df78402431acda6e4f0976e39ba024f090a54737f627ccf63ae6b713a8c0e398d543cbe0a36b75da3a210bc342fc6fd87d9789c7ece8701178ee4f47998ab185e34fd91044c46e15121cc4e306a8797c032add10828243705ed1ca34aa2a67463ec623831be129d8c27c880b36183127ec1263c25e150d4159b108243fb8df39422cf77cefff7cab75d44e3a433d396d438c4a3c207dd3193e729781cb58e4f053f7e60733621a1)
(br 171
(pk 5 13 0x137150b9264703c377c25ea433f8177d86a550847b)
(br 190
(pk 9 31 0x307266ff6996118b6d0ddc596d49857e5b8a4290722a717e62c731f291e31daa445a3c83b08f4bc1b8b9217e7fa4c48297318b25cf15b8f009d52bf41a42bd062bf3e7e273cbf6ff0a72d8a1b35217a9c1c9bf2a4c261dc494796c546a95ed480ccc350c7b97c5ac522a76157bb72432487aff9ebd24246ac9b88a309e599614a8ebaae47925b9ec55183860f976d010a6ce65b1db6ace1a27c05f395036aa76ae9bfb5e87ff1a1083ebdd04f8ced0266c7189372f0c57c2466868f1e93263af538a8af961cd67c20d2354f20aa1bf9aea7072fdfd828c184f8c239fe86c21cced0e2fd46c6cf31f28d6dd17e043246a5b94f244112ff24c4d0f00b1febf11c4847af5063baeab70d7682a9c264d54eb188ffa165e6c67b94056e013d798c40dc92f1e596c20aa76ba84aafd851afef53772bad210dd1aa135095c7a3b711e773d5fe2be9949b52655cbfb68795b09f7ce5559d9b3f6fb)
(pk 8 35 0x39850bc2ff0b5b86aa6d6abd3efdc625254edba8529e779751a14d9cc2be0d66339b9e169b911b42f05f5b242291cc9f04a5855871836f1dd057182adee57e11d92d7096e8d76e95a31b496b70510f768e6a1bf8be0a4e235473508575d7f38f4bfbe72fd1b1b4f32f23652f53d6c42665fd99ef0b0e33c62229b83b77361cad7f7358c47b1cdcf332cb5cbb69c36b7408d7437596fba06a1e9d1b5fcec733c525f05084d6ad9fb))))))
(br 154
(pk 7 24 0x641e43e54a5aedb7e852447d5f88af9e16ad846ce7da7c2293dd127f47a320ca9e35383ee550838107ffe77dca672e6597e0cd38914c320621949d064376ba9f11cada84ca098ef14fa21)
(br 119
(br 143
(pk 7 22 0x77deeab41defd9c1a3ed5cfc63fa74c0780bf4edcc633f67c5a7716ff5998b961493e31dbb3cfb0c1f8dbab716a9c7933ca6108559c6b3dc392c347b0297afc0ee7ec917b6fdf2fb97e9dfa7c17fb3c34731ec7cc50bd5f2982e86079f61aab574c7f8c1fea9d5b395730bfbfe6076a4772fc623d17e1432b5ed)
(pk 9 30 0x1568eb03cf97e53227ca854e864033d56d5397c7d87c1f652a06c731fbf6e7bc30a8ea045305df67177f2c573f219f6343ffec570f93e1cd4fc753bff16aaf80dd63d1d0da319f8c0e3f972e69712070a41fcc7ebf2f05aa3f30ae37d32f808fc2a3c32465d615adb41308429d48350b1fe1ee172965ff87f2e05c3834eac66da046a5925e3f5fb755f8a79ab615cab46f9b14065f13e193ed5e0a4aa71fb95de1d01e6c15dd6b147815aa190ad7f74fb88428999e293be031a02948438a042ef87fdc7e5f538f6b75eb8afc3f0d36817f866ef87c7729487dedc1b9f8e676d1d436e8b9db95b42f9b3378a66c3ea31a3d61a3c347aeb0985765032f4cdc47732d5a0d5b8c8f73d0c87dea36abdcaeb53e77f15c4e64733299cbe30f7b1b705c0f2987c14950fb368faf385a6f80c3556ae98fd2ead8143bafc4fd768045be7fbe72c79da2f9cb1f4f876a451e7f2c2a0601a7298bccd2e57a5ce8377124d8166e94c1c7404738d855ad7d9ca3a536ea9c5e12cf8a9da472dcf51e5ef7c69970c5cd5680ca8573e56c7a12fec7777df4d1e77fbb1dfc0fc6ffc777d0fc7cefab60d8f3bc03960db182f05c06c7156a0bfbe1ff33be25fb))
(br 175
(br 158
(pk 7 20 0x2f23edc1359c60cf71963e7fdeecedd0d1e03c8ab804cd5d7f085f399e6c1826fecfe2b948facb1f2f97a676e352ce963ec3da9f53b308c36a47a942f1f55c2ff0957b3e4b1ed755e9547d4c2b88d9f1456d2a85ce8138b6a0fe17251f88a18f78c66f7a1)
(br 143
(pk 8 24 0xf532b15c4fb3ae3d04b15bcdfaedc7e07fd1b54e15a5d4a4bf8cc917eb11ad673351edbf7cbaa525888baf58538a5e2fcef978fcada09920792fccc91a02f8d6375f5b22666c9bafedc421ecbf3a3cc1b6ed7b38e8d6a725f28530d3a2f05d8efe47b88cbd7423bf6eb91d33f8f2c1cc6a66acb10f0df18303ca1b71b5aea72f817220d3a6ea9c5681bca967294853d65ff697526eef8617e6e2b5298a521b15f9e6170f55b32a9f02e53f75ed26e0b817ede5394f63be6bcdce640f5be652f8dbf46f84f05ca636a421aa1fa3d9378db5ced3db7037cbe89c78a946dd60b9da9e49b43225d42d2e99fa6fe6b53286921b725112f07b6e909751f95b03d4f8df971f)
(pk 9 27 0xc5052ebfa975f91e45df588452b2c6a426b76608f5f998a0d05ca4c51092f963d96703ca79acef519b945835b884a6aa7adbcc045f53785a9f15a14c4c221a1be0da6c02371e857863f1fee7ae9807cc09cdfe89b81757ffd0215a29a7ca32ff2c5faea54570db71cafb4f94d9657970f6d4b717ecc494d869ec02947c06aff25ba1f53e728af2f8a0ba1abd965bac4b72ba4fe8e5b7af4321e298b2e0f8fe5e72956609f5f6ee23b5ab524d57547a19e85fdba3fac8f0d45562cd8f644ba94f9fdd8a185fe6781eb719c9fd0ff4d8fbca07d5a66a06d967a430fe7e5e05c3e5426b215897e441f0ffe888e7c43f03c454dfad857ac8fb5f3035229718ebb465ab868d0bf58da7bf2b52f565bbe7d93c7e3d64f692ecc12449a86e87fb5620bd3e5be5967fec58f6aea353dce54b660d54a3c2dca54e65b9d32f5d0c5702112ea258df1f2ad1a0fdb9f655b42cb1e8e6d7432dcec78356e5e1107c779424fec77f)))
(br 105
(br 143
(pk 8 25 0x5e64cdd672f0507e9bc87e8cfcb19e286773b15f81774052f4dc954fafe3592ca665ef83f3246ad57fae2fd75079ee328981317e3f1fee67bfc2fca68995b51d26c5d57e66898f4337239944cc6145e742f25a260acb5c9a647c9f0266995fc78fa5e3a53e517e1a57188bcc60ff1a6e5e51c3513fa4f05f30eac47b2b61be9bb754f86ab3b5dcabf81e4b44c33040a0d259d0b55d961f5f)
(pk 9 36 0x3503fca0c87fe847d4624a3b6e8d6678ea7f0ccfef5113a1fca43aa584dc086477e8881e83e605f147a2a3e85c3adea421f242663a55ba0792dae19034fdf99e93c4f92e30fe9bace0787c9eefb75ae2a4ac5ba83ad77ec05131492c323f928ae59f40c2e60377c7ff468feb396fdc9c1929f4f57e2a8ff6a3f62466498cc978aefb8ffd211f40fb98affdd47b8d5f8bf7d9cfcb2e78c7eb5008ef8d5a8355c7d7acb19fca77f1caa313fbac62b31fc48ae94c52a93e0684d9cc5020ba6e898fd04bf633a2ebef1e15f254d9cd479ca99e4d7dcfd8946bd5c44acfaf7be7b816536e0c62fbb284fa4d98a67cf198afdfab4b56362d3bf1e6299e3ddcc2504baa08098ad45f8cc5fab8d2fb3eb55d631479fc3e8f8fe04790c848ff67c213f6ab5a9332fd54108ff3f682df60a57e571fd1e7489ff1ecae4df223f9372d573533cccbf536fffb87f2d1fb18ef98bf0d0ddf5cf0a988fc5a62fbbad8de6cb0313779a3c063ff7410d1fb02b5639c1928e9e9781259aa3513e0267bd6ccab5f72fabc37c7b3ec747917e7f250a1ee5882e7f18912fad4740f638fc143e3d47b2c0bff7f))
(br 189
(pk 9 29 0x138cd8ddffa0bb744f3a4791008ea8c56cfe32bec177f634bf892d4743227ed0eb3e117d1a1f8907fb4ed0d27068452da024f67ddbcf2dffb50a160bd2819da579d0bfbec95d41f0311011b8f52f0bc9d8e0b9fbc51c7275212e35f8023253e09865d63b03ea3590611e447f5a94afcbc67960447dfda6e0b978d7750eb78a2ff751319bf6bf828cc1bf8a4e1d6c454cfa43c7ec0df522bc82f77edd6a418ee7ed8a2423808dad85689d8a293771fd3194d4c805f4a85e7f5a9b6b147f633f64594b54bf010c826fe27a70b7024b53e120b7fed1dfed6333c0f1108afcc654ed0b98f14aaffb1c537ecbf8914e267fcff5fee0d047bd660b97a3e4f28caf1e6ef6862067da1150bfbe0a1103c17c613b182efec44c6745e0301e2635f80d97891699205f52fd8173f615aca7b)
(br 78
(pk 4 8 0x3cc4952a95d7a0fa7b1a84fb)
(br 98
(br 217
(pk 8 35 0xbf864e866a5efa306f3547359d3719026ff085ba56ca6ba99ea744c23a5b36344791fb40f0fe8f3b4effd223c8c1bfedd27a9c7b2581e67a26532b612cf8f8cc2f4a292a0f8fe4b4167c772ced0fc247f1fb507c39f68504996932f555081f0df59ca65e484a95490dccccb3a5a0a9d72b103dda3a21edd5f85e487e88b751303dca12edd73be6b9495b24da3c2b434976e96b6484bccc8f99b821a9bb670bd994c43c471ed4f8ea26bf93815cab12992c749e1a55110c998a9f40f98350c85247152fc5f8557b36b96ea840f01c5)
(pk 8 31 0x1ee1d1946c6d0cf1f994c2a3e11078c4c71e79da82be6cb628765d62314b0647a33f7216cb7998ce97e2d7fd75b73e8516afb816dc622ff149368f33798e8688a6e4e5d4b1223a90d384e5bfd3d814480a3b627d88e1a86a856fda25088f97e5333d6eba814dcbd6a84a09990859b67d725507c3ff7cdb4e6cb01f3f8f206fe6785fff0f34e1ddd192e54d42252a0ae05ff07d2a3c7f3327990857f33d4e5f7523f5d6a0ca581e0c850bca5620fe25f4f9d725308596550f8adb9ae0a2f65938bfdbb74a7d9b2c5e238cffa081e022ab76b88eb9138671429a9f6633b11e8685e4eb71d0fe1fd791911e44623f86406d49e0be629de6223ead819bf8e8f62900a9c7c14aaf3ede52dc4eaf0e85508aa4313))
(pk 7 24 0xbac5989c37cc2f79a160d018d8797fd2d7204979cc3989e0a847f5b81e588a719e614f7bfa9cf37d0c9f63d13926f31ab13a3cc68e8493dc4f612e2a9d7f358347997b31392a5c254e3e5fc3e0123f68f3fa62f59f64f115392a5c25755fc6bd7)))))))))
(br 135
(br 143
(br 117
(pk 4 9 0xeb0d0ca267da2d4e7dc666d7)
(br 156
(pk 7 32 0x7bd46cb1d4ba75e1c75266561e4def90ee63125758f2143aae45c6cb5e528edc0ba9b74b52f038bece5ae7c470c86a0299a9fceb70d46d4dc5eab432451d33c3d1de3b4f3de1bacf7ef92bf39df33432bfedd33dc07c59e4fa65c38c26fbbd4ae8607a9b55a2d478d3725332a3dc38fcb4169995634b3187afa2f31cdfdc55ca4a3a3f188d)
(br 166
(pk 9 24 0x16873e89f1472d868d8fc94342d9a4dc5b50f037d4ee53b312a1b886f88e2f3bd50f07efb08a64dc3dc8cc7e7466578b45f046204dde4166aba992353454778b1df15f04a5b68fdf4f43d0ba363fd72bd06eab3a0f43fb81c7327a3b0c34efbecd48ee8b0d65d5a2a1e1572579d4463699ef502d1beacedd538730e1752959def82f755a7e71b572af1d8b3eeda5fce34179a054a1df3be6e1c7d3c547e0785feb5a6e1d569753d0d4fce66ab71de5a3132cbccb1d47eb3b0f82cf992d71561e2f1d5ad712520c68d71b46a72697a1c7ac1a34f1ded43df261929ea7dc94d3ec68299aa3cb0fecc9b5e3368b9b998ee4a7355b9f69a9e16f8586dd29b25f4c4753add565ccaf7c665c94d6ac9178f5a9b7d6aa6e3bbc1be83c719a7e74dc555e3d5aa4253053163d5be6e08ef14bd5c4fb0a4fa7b345727f7c8de7cef9780f4ddf4d045ef7863eca870a8fb725ccf22f59fdc9acccf5d346c1c7dd787b0f0e3)
(pk 9 33 0x7b99968f5850dca0a93ef929deb58ee06f7d9f3bc166a366bdccd727c519ea0ae77277afe76b99e3f86f8264f05d04fce0f34c25e5b8d6a40f0c94a38bc6311983fb5f19957372ad61bb092d9346778aad4628a2792cc9054dc971d5a7b8b41c7f0b66ea87b9451f7d3d1b67fe8e59ac2750a91bc6fb5e12ead1b07ba9348bc63d0ab1fb8efb90f7fb8f0928abc6862def95f87854bc2a250dd7f6bb95168dcda307b8df53c63af4333fee38d7955192d1b1693c390c9f75cb03d61cb7592e311598c5f55687aef25ace2d5d435f60ac133fdf056bae61a7e3e9d5b0a2da91d48a1b8fe77df68661aa4ef55a07f773c7e15af46d755aab8b9612a1fa5af3b5c668a631a634f1935e77f18dc5ce31fc7f0caf3e9fc7f1b0571a427798f2446efab9d))))
(br 137
(br 157
(pk 7 22 0x9b8cc7f47e4aa35d5136e92c6212018b41539fb3242505bb6e2df195b86fbd4753fb8b3be8bc682431fbef84aa860d4f876b4e87ed0c27bfee77c57fa7ece61d27bac8a557bb1e7cdd4335b8c681c054f7f)
(br 163
(pk 8 25 0xdbee1ba4c5ab7c9aad61b6f4ab57efb24c9db444ca60bac47502ab0e3b90d267d90c65923b8b4aee2cfb1e587448023b375a55cdf0153504772c731dc7e2d63af3df1c1f0c934b4698f522e4fc374df168c4a3adf2b96b0139b6f86a6ff39918bd4462d426e1b5aaf3d5f67102735ea5763cb13fc184fb5239896381d8d7234c6775f9df0711b1c756a4527a8f8c55ecf8ee89ad682531695ea1e2ae1a6f994fb1ddb68daaf27826d4ae5fb013f5a1)
(pk 9 27 0x659359f268d2161bb5edc0aaa5e4cad4826bc1be12d729ac55e4d1cfcd526bf39cc94711873cd48562398481e23baafc0903bf3b3c95371e59f25864e65733365b40767b2d62bf9ac5bad4a10eada0986ad49163711c9a735fa4d8e4ba878c6b50f6f8ce9c639aa30d0c9fbef8340abf020bfab0df1ae2c2432a7c965580b33f6bf9cc950f7e731336aa73fa839f39156ec908452b3afe7ec5fadc4f915fd8a4cd92d6c5866c94fcfae63a8140b96bf9fba356d268062dcad767d8eab4246a03afebcef9167e960aab7c2a8e297297afdad6bfabd16651d4cd930cc939d5c72808df01fad6da5fabf181ff0cae5f919ef6517f37c23ba8423be467e3b8cacf0153edc5fc5b5aaf2dc38477ec1fa789b93a1ce6baac68ec155a6396994aa121d4fc82043d3009ac0fdf6581c29dfeb06ff28dadb43f861f2f)))
(br 158
(pk 8 26 0x660d820e7ab54dc1496738ed78493d72e52bf52638606b8a3a51c2457c7188b45e1bf4633a62b520bd187fac8258fd3998f5c3eab87ef8c5c921b964c3d824a0792c5ebaadc453a127395572efe590cc60e0be5ae516d6b52fb0bd6a8b26ab9f95e3a2dc205c52babc356703c46678c4958eb50528e3b846699386acd78994d754592d6fee45b2c1c8b0e82f978ddf44d4e77c0e6d3e7759f76e319d22eb84baf07f2c7e09b5e6f90cb13bb68775a13fe986dce611fbad7fe7da1)
(br 164
(pk 8 22 0x308398c8334241d87e5d78ce8c660463cbab4cb41ba802d71ebd4153717b1d0cab71e5bec7dbbc9a74c60b94604131cd050c3eab4a3b5c1dee44710ec363b08bcaed49f6cd92728f87a77057b9d47d8fb663405827e2ae2e844f010bb36d6add37156968cae785958b3d4022a1a9946b65c5f288b038e0ad18522df645b958ecb1f396840557af5383eb50d2bcd1176bff02ee94f8bd6a1be4f07f6bff15c37cf8969a85e21f6b2d434e65ad084408707a350df7fc1332b52b39f61ba9f071cd8eaf26d082c1ed)
(br 179
(pk 9 28 0x2bb08a61afd7513e2d18bafdcaa124517e7e77e092c64bec36110d85d7f719ee42f43cc7568ff0085c778a15504098a878c7f842611f2192c83264bfe79df7beb98ac28235b6d05dc5942d01660b4e5b4fd476b56b6da0dbdc776bbbe1fab8afca16e163f52d4324dc0c58cdd63b9ce35bbe9bdb837dad3a126d9a0b77c0d842d772fd7d9df14951b48b854684d8540f573eb315e6e0a313ee39169e9b5d1b5a929ce124b5364151fa8ee594601f74dc7e2d150d259ce1fdaadc3818c13ee2c739f674419e5f4fa3cf283633efaad1f61dae03e3f73d5df20c62b564c3220c4695da9055ac8b4a1b8f435237c77b50771bea27d5b5e6a802359aad6cb77cb5a6df414240f1efb87703c0fee5777d5b5f4cef3877e8f147a62fa87b261bb5282dce3ac79da97a8da9b8ee455d305710d40fb565be84bbe3d5ace62d62ee623717ae257583bf590b051d521132b986e64ea6d4578d835cecf97eb58f5c424f5ef999f9cab9bec8b6baac21c7ed)
(br 139
(pk 7 30 0xa7d5fea70b1fceeb0d1f3932c72539cf5efad51b0c92d56d599482efcd237cf23604a7ee98e5ab01398350b3ac6e2fdf47533c0f258083a4ccbee26bd57efb2ac4f2ba5a29dfd719b25ca0fa90654f92da41a69731b0ddaeef9d)
(br 157
(pk 8 23 0x9a19257166dba0b9f9ce75adb9df4f508ae3556b52fa57c31962b26b3b74327bccd4a6e559c3e4705cca04fa012a66acc8d8f9fdf3e11cf7b24aa320cb36170646eab546d73a0eff69a2b161daf8b04d84ad8cc61af86540f0a813992186ae6020dbbeb3f29162a9bae68c2174fd095ee50d4e64323991736360df13eab496079b06cda6e3b9ccad69bee15729e42aef86ecd44dfdeeb06737f42a3a56edcf566c4b6fbf6d0f5cdb2ace4d0d6b7de024f14962cd504c9ef8da738a86e72b3dd64b0e13ef790cebe9e0f948a07813021ba854cb7ddc5)
(pk 9 29 0x5ac2b42b706dcf13c7b5e5abd6c7259930c32559178eb5b301cf514a357b990a810f4e2229e80c58a4f7b9963856187a9e3366a4bcb116bf1dc3d455bbec1e438798682650caef55a0fa81ead10c09d5a0786572e794d1b0df164ce53b867ea1a8650e69a94d27f5b5c0df2fdeb0cb5a793513fee27bae845fa6f10abdc68d4aaf14bfc7026c750b88644ff5027bb5c32e553efb0f79a4f3bdc44c9e80e7284dc58a3b9eb0f2fcaebd3eebd46866649c10cb1f2fe8cbf70775fbec325dfe0df4d79cae8dbd5a95bfc4b7e190faccceb65c204c5190b0cb2d9f55a7dcd010a1903c6d33d1b2b8fe714973c500dd35ce115d353e993262b289a87315569e0166558d0b7fdcae7e75c8a41be2b4ca086ae98f237daefa6cb73ccdeb0fe83d4983a1fd3e764935710d39dea5725a2815298da453ed72abc2658706e4c963cf15d92f50d863ed35fad75f8fb1955f1d6e4bdf309cb62a7ca615a67808645255ae4a8fe76b9d))))))))
(br 125
(br 143
(br 151
(pk 9 28 0x3f47805a6f586e3a8990c9f8ed26316a584790781f83c5438c432b7f30556feea75d5ca190a2fc5f95af23efe0eb35851e4aa7d2631dd0bd262ad49b40fcbc44323cb95169634a7c730bc6adf0df1e54e078292cdc2f038d450a8bceeb798f397afe07a2d4e0beefa6c21d63c8abe2bca9627ab2537578a88d7e197297fdd7f73f2c03e53ead491414bdd6bf929793ad7f9a72d783f96c2b9cf9ee9e050fc3c101735aeb0f3462650f31f66c3ea40fea4a3f0381f8a0bc6bac6b264783f775aac0e37241aab1887dfddfc66c7c26556c51a1bc581c3fba4791e3f4e0722a78cdd5b243beb0dde70422e2dc825fa874dd722aaf229d74e1bb0b3e4f415f85e07e56e97c9585f4cef458c43b67c9562dd7d33bd1631f549a0850bc02d261945cd412f91454172e8c0e717b9de651fb3ed495a1)
(br 169
(pk 7 22 0x1e8c796e564c79790511dea65715799264c792c5e14838bd50f7ae58ff23ef51b1620b34947a3fe2bf1935767151d992c9e231155fc7f8a4ea3b73cca1ec9b95ea17e1e41a3d9f8673c5fc7f588792eb7124e3c6b5228c687f9f169797126afc3f2af506cdcef189267a1ee5936bc3f850bf3f1fe6510f49b36190c4681f189f7582c3f3)
(br 173
(pk 9 26 0x5e2a1e39b52350d3725052ab5834f4f34329b1a56c8b342aca7b9dc30617cdd74c0f5692dae3cb3f8a06cde3c653bdc2c02b6697ed756d5baad3729cee551feea879158b733dc478ddae56c5feb55a45328ade2bd4c54b6cd23e6e0f126c2ff8814aa8d56a0b1dca3f55523be1b9e70b259acf8f537cb18b920b97ecb6a43da325a783f96b90503d46433df71eff1324521b5c55d7342f1ecdcae2df51cd7790d283af3c65ebab42297e2a07f361543c7bff24685882e1d467069bb5cf4b93c92a9c36d603d962b9f18bd6a879dc5ae680f364c5ff107ffce3357357a92aad0d1dd37759927b874dc772f543e3cc95185fa167505d724aeb5ebd4eb8f4f3f00fcb3dc0f5f83bbd324d81cc187ee645fdb80f17f879ab5c8e6f3572cbed722bcc3feb38365e995ce66d53dcbc1deb9cd73f2dd63b268dda92bad6cd49aca1a7bcdc9407a6e7c773f8f51ef92bf228c19062ab5cddd69a932f9355b27b523b994883f3da1)
(pk 9 32 0x22a2605c1e86e251e5a9d6e0a03c3ef0b0a1ef5b56d13e3692c9462ab45acd9b06f3555edb4353993f3826a8782add7e55a697e35336199750f06b2edca87d5a28ecbe782e79af8368ca8540b8c41715941ffeaf33242fe68f83d6e07c1e171ec7834bf195143e2a4a9aa75bb895b220d27a1bdc353dce79117aea62b9a994bca9e3cc541836df24d91f34178db548f4db70571fc7aa9ab717592d7f0526dbab65524d570d3d116bd6755ad54856fbfb0ad5d31cc8a3060786bca66a2d06bde6b0adc6a4fcf4155e07cffac9a3ff52bc7fc41b0c7bc31feb7d5e5f03c96b70547bbfccb572cf70357d374840f25bcd512d5746168528ebc8a8bf306db92a9ca9ee0afb8dad725e5b24aee7a9b0d2be6e3f8890cbd465187de6ba8bc0f6b8efab63ca300b879364f3dc29aa7ac0d90dde4f2b86837eb16abc1bcf0a8bdf4ef4759e93e8c179e9eff193363c3bd7a9beeaff50f575b59fafc39d6628da1))))
(br 139
(br 137
(pk 8 28 0x1ee5f8d39d5f445fdb945decf8c194e6e6eab647aa937120d4f243479de124f0fa9f2b872503b1dad4e0df28a2eaedc79189957af573dc526f9d4e0d2aa9e3c293580b948f0e75eb86ea7d5e130417cdcbe4b58b94ae550c852bfc781edd23c3abc3ea728a795b255ac276d15b2fd8cef432581e5f7280a3cf72f07087890f95caaa767ca61703af38425f2581e1f0ca26ba9477421f6e238991e54fb3e5353dc871b7a21277)
(br 77
(pk 6 27 0x418384a2dda15b9b74bf03b9cb7769322ffdc93b58ee1ecd6498e2a5341fae892cf51917f464a4f29a9caecf945fb083ed1f)
(br 87
(pk 9 29 0x12cae7aa6b9fb437c6b0d454159bc317f3e13eba8f2232985fe90a4c74d6a808a92dad6b280fb9879cdc063d543ce94292fc7fbfb4d6e80ae62fa6f160b8d0214b67d73120f815580b7f69be1ba8d9b7be3c9a016048ff35ab927980a6e9ab57883e549b8a83afc64cd3d11f34eab591e56d371501683137ab0d1d35aa2b50f1dc945ccaf580b8dd493f180edd4d03c5f6805063baea77f82e1aa1dfcf3d70e70703f2950d46220d94ad97377bd58ad68eeb5854f51e9a07758ab5c325f5aa9b8c3151f685e63e501fcfca1aaf7979ef5fe481715306bfb747af28842a084bf96d0a4b566fae729ca5ebfb74bf58a16150fdffe6151ac5f79c35e6ced64a6e17f2da17885e6d7f5b1a0d05dba89a2ccd41cc95fa7815a5405cadaa72eb435b9c7a4f3ae3d340bab62b77f543d721d439deed2e774f20bfac4d123c6b46d103ab6b541aef62a1b3e07570953955fb)
(pk 7 22 0xabe9d1383b7268d3286fd6bd498c420c6fa992ef0aa6e73955342e3d71a6b1479b95385a9a1cae62a512d5a3b81ac9085e65eab4770be6ae4bf070dfb44a73b5a9b7f1556b53b3e3b86e17f9278ccfbe99921e6e5ed527983a5ae6649d328b3f56863555ae4c943732cd3bc2f1ad9fed33e3b8f7ac079326f46fe10b738f7d63ced3b7ada94f))))
(br 151
(br 161
(pk 8 25 0x12730e634c727a4ca19ac95196f8d28cc411cf356d583757f9aa3d44a4c6f98eeb51b350e77506a858e1be3165950425e759ca358e2bcf0af73897294277178a86f9deb595e6257c6d26c92871c0d93e79ea9e859478416fbbc0b11d7b3526b5bad7539c5efa6c9269e437c73e11dc1be620df9f1e5aad69cee6dc1323c2edb44db55755cfbc143d7d4e35afc0713423c9fdd889abfcd94e4650f2815d623aceab2a2ce35e4b94cd45446b91e41460c095632286aefe08c1755f85ee81097afe0aaf07908b5b4180bc43516d4836df1507a75ea3649938e3c93d7f39cc4039ccaf1521ebf2f4488e9372a42195fc058e4fcbf7)
(br 210
(pk 0 0 0x0)
(br 179
(pk 9 30 0x46e4c686b073ffa9f1acbe0a9c903676e81e2ff988b2f9287af3b52108f834ea3bfc0f9a03d16cf826f30a4e21bea9a07b15babea74846b5f875b9d5d3424eb558d17fb69e62879b681325ebeb69332d28bf908afca57fb26c7c3fb85f97e6e1be0bfd6bf55a9f51c057363b52e50a0f9d4ca3cea6c34833e70c9963ce3a90737687a2c6bf706ea55488ff7ab4f50d8ff25160c3763aa9140df07118653755a420239c2917a926f99941b8fee548d926211a85f7287d936315e8f3b2c941dc587a4cae6502aab5212c70aaac6fb85cc96b4bc93434963ce571897d16255e64c932a7585feb0b95479cee4d1b81c55ce20cd67b86b5e6f41a8f39dc2c0d0b8c4e5932647581feec918994ec2ac99357f9679ea4197dc771d8df317ade7eb4612dea73b525f1b556bfe05cd65715a322b6d710dc205c2fe3d56763ce4561188c9f51a1a91f2610b558eb9226449b0b8ed26cfa8f527baacabbd2160db0f18bd526cfb9c8f18f11d75835e9959f39aa3ceab5a918f991ecf8c5a9611b9d6519357f5831e718b3e456da359dc9a8f39d56141e7f55e86a4573d9f51a4f2c5f805f10d1e72b893f)
(pk 7 26 0x24251853fe6648ab110f11c461963aacbe0a542a1702b7f8affdb7775211fae63bb4c85b446b137fb0b52f505c32fed562389912146830effaaeea03c1502d57369c0f163df893c85a36128fcb0834da15d60946f723c09895612db4cd4356105d961b9f))))
(pk 9 39 0x1ceaa7cc74d4e2f3f6bfb756b05351eb4aa6f926d56be9ad65e51b6a4371e8b4e767c35548371ddfd8be9c2aab0705c968b3f60f73c1b933d6860ad156c15f7437f7ff0a3c443db6ae417010ca9d165339d8c7773dea86bf95c6339aaddf4c63eeb7c5a4551ffcab3f960d67f1464adf7586eb5914630d7aa7153df8afea33f67e3cc62cf82ae57a543746c0f7143035d19ac96dab11f87e042fb71e7216bdf73df2d4ebf003ee28fb875394d7f73f2cfd8c435ca3f779ffaf17e3df8907eaab56fa16779350dc7aa0dc1814871aa2dfddeb9e053161e18361f963ce578f59b13fa9499a1e658ffeaab41b26a41a1536bd20f282e1bb52e78c5540b732bd3cf72fa207b59967e6b8d26b2d6b0dc9e3f57ffcf7c728a856b5e70d08479298fc322f7ffac839f352fd87cae7b87582e1cef30faf4186e05935ae89d6ae50abc7963b3e7ec376a5d7349e3f2ff14cb67c35d6c5c217e5ea8781e899ceaf3f61f7293c7edd4994d9f2b9dc0572b1d79c0741f5864471dc293ce3afdcbc9abdc3443e3f2a4161179a90d0f7f120272cc61a7eaf3f63fffd6b1dd9f50a8c7aab4a018f))))
(br 175
(br 115
(br 137
(pk 7 18 0x132ba6e2f1f42e1eba8979f2f89a8bff3f6b3875ea4a4545a9dcacc8b1a2219b5d7e1b8bd96a7d27045ba692b6d5e997d409c32fc6b0d55096bfa117c8b7f15caff716a6e1a06c3ff9eb967a9ffaf5528668b7ef3f7ca6d79d7e38350a7d1)
(br 163
(pk 5 10 0x296e3e55570d40f05315547b2f6b8cd7e451d)
(pk 9 33 0x29f1f229da34eb04c836a45e53e8a37436b8e6ae7fe69df7ecaf7bbac0f10f436b8e67ee2c7bdbb32dca9da1a5377f9e1a9577af6a2c350dd5ecb3b487b5c028f55c37efe8a2a1a879f0e7aba181e5e4505c55596e7417f6913dd8a3a7ed87b2c572a53e3e3f7aeab35c882a5117da7b14d16863a1bb5c0f22aad3414f755f6aaa09daeb729fba1229791fea71ac52350dc458b156ad25af5ff2af8b94fdbfb75957673aca83547352f273af39d655c5f69ee3ce7f9de652aef4af0841479d79c7ff115d74c7a372ad768f5d7ae75994356843d287d53c7eca18b1feb7caaccaf7ffbe3f674af085d7a6e4b168a7d54dbfe2aaa5569efc4af4d43d1b95f87af4cc9eef8367ef2cab4fd995c56fb52179af7acdddf5ad05345ee5b4f72d5360e710d7ffc9e7bf5c331596d6aea5ad0cca9aae57fa8d649eeaf473950efacb3fb90d993ddfe7849b575be867b969ce342ae2f893cf675e1a22bd6ea6c4fada25b9c39d79ebd05f3c4df539cff55a5e753fd30f53dca5c1ad6d4d7be9a69547e7055399a8bd5c33ca516a725fe9657b0f3fcb54b4e6ba916d49ec7699c5bfb5d41ab42154dc215d6dfa21a508afad27adf5ad358a5feb3acbf84e78f8fc0acb4a3abf)))
(br 120
(br 139
(pk 7 22 0xa2278fb189ec6bf16994ef129539c9aae2f1fc27e3395921f51d5bd4132528eb876fe2fef8af3d5113950fb197dee3f92c7fd1a9b39d878ea77ef4efa56a44bc45e8b42cefa8e363bf45a657f179959f252f8091534bf8fa0c3269dabf77d878b4ae73a1bdefb)
(pk 9 28 0x3aa84bf349abf0fb3e3f0da5fbb5f3217f587c7f9da0d47c09ee963de3d7af50df5e7a22a34ab7795645152785319cf8f7ec7bc2a143af3c39ff602cff6b943e5715dfb23caf8c39ff63cfd842fedaca6af24347dc7ed8c69e8478575bdfda518d2be847e51f72bb3e2a1f7292f5c7beac15cf75a364b729decfb5e08b58fdab9ea36bd360ccfb1978a92daeaf4107921069320aefb3eeb648ab743f7f2dd567463478da451dfa7dc33b4a22f3bf8c1bee2a736b8213a1d861d7ed5ec9ff81af6a18f58c5e94ffc5810aa9069c7afb46a4ab59427f813546a34968c3ee2ab668fafe2f052597c859951b49af58c54ef2b83c07e482bce7467a0da9b1b41f2d55a2a4b2f8731a57ff7df2acabefa79358a4b167699473412992871868da578f13c8a74628d3be9e8fe79626bdfd160bbec5beb91f42a61e8a3ab87c353618a20d53d41ee517aeaafefb3e3a994573294e185aa254954215ed192a36abe8c19dea34d03ca610ff601fda7f83545925743e79ef76a42a64eb2b928be54abc64f50e28b7ef94dda1a6562a8c789b6aa84562fdc9cf72de3d1b43509290e896e5e5d3cfbfe82229d1f8097e7f))
(br 105
(br 139
(pk 8 24 0x3fbdc55ae078da4b3bd5c572700bf9ab8fe7062766c27778da426d2cdfebf5793528e992efde757272f295abf2b6a6cf7ab4cc3ed92ef3a807943582b794a9caca79aadae2a3da6e399ce4f451061cd5c55df3d5970f107d677c3fabcd1ed117c4e77b99144bc7a2a4b5e70d59f0a8bfaf3ed34be4e079ce933df878b1cdbde6549f3c7da575897cb0415a2b103cdfe1ce428f4d77ca28a82027ddfc04e6e51c287a681e732452f8fe4a32bcc9656cef151b55e4b9f0264b73c0f2797c9d7f1f073ece7dc98fb650fabbf622c5e4e566d32bd1d64cd4fa8ef8f2bdfb4d1e80d103c3e23d37def16a6b53eeab46b2f3941bebd3f65f25b4bc7a36fd289d28c11cfaf3d6427ec757d87ecea555)
(br 143
(br 103
(pk 7 22 0x3378c8a4b28ee2f720c60d371153d312f15ae9a84d98a2d5ac8a3daf842f153c4ba2e50fe363a7d88b0d63e9b9566c2a7e0fd6d2f38a38d62945a6e4bf7ba897ca0dfb59ee7a72b8319296745a9a06a96b22e7d8cbe4b3f83ec7840ffb8e8b47ac6ae15728f689cafbf3)
(pk 9 28 0xf61173eba8fbfb479f64d28e8b0fbea6e4b27a670b53657c7b291efa8b25a6917e6742b9632b24fd5679a6be94715f9f3f26e75454ddbe01669de4a54e63bcfb1ee099fbce65c6c0eb6ff982f098fcaee7e7cf7a2657f65a039fbf999faf1d2f952bd159b699c5126f7f346d8a4a67d6fb14bc354dda6417051b7e98b17a60df264e6a714506a8f7f9f85f4d99f82cb1c43fe60a5d4fcfb65af3abd37252a1fb24943abf3bddf4c173d3dc7f5d556bd5be399f64aefb2d1b9a4d7bc793537151fc960bd1314779cd5f187ec65ad92c951b20d1e1567c3d1c1cd7a87f879f7e64d8da3e13626c26f88e0fbe3a3ccfcc916b5d7acf8fca3d787b2a63519a4d7d85f1e3efac51c7a943a9f64b7582154dd5c01e368dfb58b5370bfc1cc1e3bddfe15f355041f51d670be6e8b1eb37e6633bc559f1f5decfa6e3daf5e70fe9b451147fc47329bd10a9142be6a82eb128e0aef95c6d32da426e6ee37538b0c6c059b9db7d7e07d7a107369099e3592d7f923fcfb3a9470f17e560cfd878e92d14ebaa47dc3fbe62d3ee54f))
(br 95
(pk 5 15 0x2ac21b75399505cfd86e3198f9de33639a7fefe63820a8f1eaacbf)
(br 119
(pk 7 19 0x18b8feaf4ff9798c7c66ae7dcb319e42f2a8f19454ffdbf447babf186e3da8a3eacfa1a152f5f87e1a7a0bdca55df6328dbe6356d5e0be673c5eca8bf30fad6ab3f6af3cfbe178d6597e56d1e0b9f3cc0f38580b94f73f5131bf6ef15ccdd13a0f689ff037f)
(pk 9 33 0x7f3f24caba878b4beb944c5f5be53df3feb5e29eab5f98c6bf3687be5315fb1dfa358aa092d16060d4a1e678da4b44d579b3256f8f24b6eb8a42ab1555a36b96b07457f3ebec7eab51eaf77c6d0a1eca3181ff8552b8da07808bc6b05d97143fcb0fcafa65561145e02c52b8a4a689935fa8f7ecfaaf73279a136ff8da3d8fce64b5e7eea38d53d92dae51eb8d56ab66f8d6369351a0d2c5cb8c6a3187d1ff57e579fb0d4795d2c72f998cbe2c7ff1c10ab4bd5677a6e4d5752b97f194747b88db6f9e654037f3bf34749a3dcbdca552b914e57d8db6f96ffa9ee549a1d47fd5a4b1564a6a3edee577ec65fbf10bef39ffb5a3c72b5356d79b6abcfb1b56aa26ab153a4d153dd115b0bceaefa6e4f1f81e2687cbc698c2f1a93672b1d5a4d5f87fbd5cb879ff732af116343effa6e7c1ac692c6d2f93d1b5ad1ecb012fd7f00b3ecb2fc9e9baac371dd4a2fd8fda892d9f45995ff1f9d3fb3758280bd36d6efb2dd64d71bd47ba6b4ca26d05aabbec98f67dc42f572d67b0f637e8aa2d7f41513d)))))
(br 95
(br 143
(pk 8 24 0x65937117be3ab7ab885fdf319e98ece7b9531b5c1454be3b9f0a8fdd6e2d70e8f6be0826d48fe3d9f5182b5c37deab587e9eeb0bfbe2a64b3eefb2e6916ab05c9e748bd4afcb58e5cb1f15c3c16acd5efab9a9653242ff72c5eb2622e51e85aae5f0ff5c235e7ba2ca993a91d0356cf8a02e74ab5f6a43fc52ea5e1d5bebd75b88ff7ab5aaa506365f8a734c549b1fc680a0a46e1dd78b085a97aafcd7c3c39abadf3d7dcca1aa7ddf7d91ee5a102617afc7a9a029cca93d560274faf8bf74ccfd9c3fe840f952f9f9ccd445675d325eb946d76ff0967fbd46b5220c7f9f6d499ff77a91bba63d836cbfdaec3d46a16513edf0965ebfc10bffb02ab8524b3a412ea3a9625a3c68f48ddd34d06e9e0d6539684ae558513edf158bed)
(pk 9 31 0x5d69f66d74c6d0dfed097db85428f1165f62d3f79c7e5ab1b5d3478bee729f7d8aa6ded2f3b51e2d46eb68ccf2a7126cdd3e21eeb27b756f8c1becd43feb7fb4aa8f5093d16b7633be9f538f3ca1fbb5d62be119bb4a63e551996996fb478114fa36a6c7c7fadce747a2dc43ce33d81ec295d45a67d3e025e2cd572bff4fb16ce4f00c79a955509a975bbf8cc91b84c02e66ad1ff72d36333d806d51693d428f18a7ecf99e56c556f8d4e559a0210ad1afb4a8095c9e76f7d1e55459cc53e1ecff24db3e49bbfc2f1be5f126e84ef8f3beda953f6b1835468b57dc7b39d7e3162cbf5629f1be1f1edfb017bfa2ce8fdeb9628b65b142b452898e6ab47a84ccb557eaf152df1b5cfd94e08020d55b476acabb75087d4e4b661de555a1d3dafe42c377bb5cfe0aa9f77d8a8f298f27d83545a4105c5aaa5efed1615478e77f07c0916ae1fb4b3a1dd715c7daa9fc45b375a6bbe39a3c749e02bf31407941ed9954ef38595cbf5ac3db2bd4f5f7155ce20b3936a446d9cd19bec6502eb27bbf8c88b59f78dda3d8f7c7ead71d6165804bcf40e739aacbcef4580f6abccd54ee52a85e37ccb179e836f6db85e4bd84cd404751cd4ee52ac78cb2f3f168bccd27a84fdb18e85))
(br 90
(br 111
(pk 8 23 0x1cf6557fbf14f7e50084c77dbe33dcbc3f9a36fd2be2cb7bf85e353956e8a3f89a2ff7a21fc34e9ea55e7cae735479128be97beebf8bc7ec0b1681abff2bf9e2b9d71ef9ff55953e85e26bf4754df70841a84344f7e992ae2c747faa8220162ffc6732ba8e868bcbe2d1f8ac100b7b8bd4f81e64abefe17de72fbffda397e643beae3fb18fb149a83ec90d51daf3e8273531fd09bf17757dcd8fb222b9f67a0ff3e778ea8217fd117291e7a7fd57de1fcfb633fcefcd394458f850f099f7a0e329929b533dedc77806ce90a09fc8b5581e89add979b0bffe9b6f9f54da2d8aef8f5da732829b5e06a83caada2357186bd592b3b9e0278c34cb16dda215c7ce65160fa2c2607a086af395f3)
(br 103
(pk 9 30 0x58e31d7146d64a8ddf1fe1f5ea6fd3fb1f63dea77ec5bb4f84c2d68fb11fe31a8aace1fb06afdab2598aefbb4c576e49ca1f4b166ac7dacc5c62fbf63fcef807b56a8a9fb9a62bb7fe5e1466de5a26b51ecfb363f5ac6d1ec59ad7d8571f9f6fd92ce83d2abbe2a9ac9169357bd17dd70963cf1e7b07fdb0451879e7b947b447ef71ed9f157ad87df7cc4d537479fca37ba36532df36f79fb12c7c37d8c7f6bdfc3f97d1e1dac2d049979aad69d48ba276947215362d7b8a9de7f8ab3fa879940fee171f34b595d214db7ccff2ff0653ac58a8438a72e6c07e2c7fa163a1f86ab9e5be2b41f3f9f7ea0ad33f6f8eb15cf478ff82cb7ce78f96faf7ddea479fe2d07cfe830f3bd1ed34964d5168fa3fbe73cab8f22dca536cf7b826b7152f59b2b6e2f78f96a85c8b33e267f6a6909cfdb7ccef86a88a6dbae398bd7f58a0f69568a8b52c3fadc7b5f35a6b6ac5fb1c53b51e7f88bf3a22b9aea3569dc927)
(br 187
(pk 6 18 0xafa672fcc8af53ecedbfa6a2d058c37c27ab269d628fb1b5562d3991831cdca8277f18e9e9357fcef8ed1)
(br 99
(pk 8 26 0x4d8acd842217ea3f9ccb4d48f7ec5aed6485e1fcefdab855fab71ccaecd8dcb5eb81a8522b2e89a678a2c3d58c13559a3f76b5d6764a2ced575116fb9477f18c7eb3826e7a5b4059ce5531ab86ef545aff9f3b4f6458bd8df657bb4cb3f59dea779968f76b36d4abd135507c2add16a3e602aac11d08f5577d475e63042bced32aa2d77cfb31bf744554d57f2bf3e1f1fb572dfb4efe4956d71edcf7b9debfb3feae244b707b1f106b7ebdcfef9678b7115d1f92537a641f3a9df7d8aec93f3bc3ef1bbe5316c120fa8af2aedf1fced6aad1835e716a0b1f6997a9064d54da3c3722d37728bd9b64b9eb7d756b8b475e6750fe0bb4efcb27)
(pk 9 32 0x5eabc9cdad8e6fa46abfe5e8bd8cbe89f9b4cafe3fa080d52f55d349d047f7cfdf150f3bf5eb5a8d09b5fc7d7545bd4fb2ba08e613cdcb31e480b147464fbd9cfd8c90cbee3e646d2fe7e68f8f39c2c733efb5447f2298aeffd11b9b6b26fbc1e0eadee751df65570eb8a4e15fb6fe67d567f07546c5efa0d565cd67e8d09b3f19f314a3f76528e6b2d7f5103fcbdaab273b6dd09bfeff33e1b669fe6364b3f0482ed46c792f2c95fc28c7c9f941ab5e4df26b947edf0c9cf8fa696829fb19f90bfb55a8b4cace8b629ee65ed5b8caef899a333e7b289fc3ab9a98c651f7ec3dc11dab705de63e70b3edee3ad79569fe3c8792bf186a80f4f3e3fa9c790129947f5e63e5bf04ed56e688334969b9479f2b63f904355ba1d5f667d5d1489f48bd705caeed64829d8f007e6e3169392dca13ab98efec9ef8ea2dea32c9df67edde07a645eaf9945bfeb7088ea5eab0d54ed71f66deaf7a3682d5e3fd163fcd055e729e89358df5ff1fead168443fd17cc9c1a9d8c15ce72da4597aeaff82adc7f7aab845f63de3d7902f3a8355eaed3ed5e825344def2be2d6e3f8e506a91a22d1fc7dac7bcbd6f8ff5bbebd516ffabf3e513a179cd72cef55)))))
(br 143
(pk 9 26 0x7835bbacef4bb7c61f0df6b97d375f3bc754ad1fbe9df9be6a241bb7dc2aef9df9afac91fa36eb24da8968fe3d82fc375e1ec2b7245f9fe2ffac7f0bdad3a875ed29b26ce676b991dead99fef8bf783ebf71357e8ae51354cf9de84da6eb91fc17b71f2bc531f6ff8f0779e657097ecd9d5f623cef3ed446e2fcfc3b50f37fbd74c8c906aa0b3858aa9b1d5e7758fe3fcfb28fb07e6ea222a6c5a3f153dcf07923f8733f20dad16f7cb79a79d78e9efaeeb57195ea1baf4756b9e67376bac5a418f7878be5ba9fc69b9076f845e49f623736bd96a7cf79aca63702955bee57591e5ab3b0f44deb043bc779d72dd61d5f6a6c41ab8f357ed0fcef84d98edf2bc6997daf3bacea9bc12bcef39a8fcb49a7dc663c920cb7573bf3e3273e7b3d0fd851677b3e82f524787fa9f45bfb6efb9212fcea6379bb43da253e8b6523f3e67b522dc9759ca32f99fc749afb1d833dc11a3bd1ef56a59f121a7da9459cbfd8ae7bda82c15f45a3fa1)
(br 137
(pk 6 24 0x1042264abe0b36d482f6ec3f1aad0fcbccda285edfe732e55fce5411a178f91e418bd9f07e36c3c7eca4787fc1a16661fdf2bbac631bf45f9d05)
(pk 9 28 0x33037d5d568699ff72fc39cd328ea02ab45f9f99f671e360c05929af5331a0123cfc6a5e0dd4917b43fff85efb0886fd037f3f5e1ceef97b3e1a8b333bcf4f30d2a7b97eeb7bddff30139d1efa3f2f1e673570c9f06e673e7db70fdef0122ffc5bbef7ccf953cead37fbe995b768f91e7b0eb6f85ed48d0e6b78b15dde055169f1cebf08cc44560873af7ab3eefadcd4abfd426c3cdbe7d8d9ef4d83e547db9c574d6526a15b3ac79e6341cf2e6e613d89bbbe07fb9cd4ca1fe376a43dbaddf73ad5153ec891f161cd6e03ff1949bf47b4ad16f5ed49155a1aa6d6fa2ccbff96f879351fb3198eaba6baa9b179f63c8ab523d65b0f0d1fbff071820fb4579093575b5c730dbfa2d561ffa8297f420d3a0cdde2f3a8fb1e937f7c64539c77ab85eab1a3dcbf9a3dc22a7bf5984e98cf60f7df421d447a8669feeb1e8e83aefab6495f94572fc28ae0aeb64b36afef95e0f7dddec9b0dddf1d2bb5c73cb0e61fe1e78ba177c50cd8f3decd750d021558ebef2f6123c5e140aa12a2fc3496ff8e645150d45f9ff9255a84a13ff943fca18b153df6d1))))))))
(br 120
(br 205
(br 139
(pk 8 30 0x649464af5ef8955c4a060faf98b1651ea451af4f15f37ce6543dde3b89f1b35c8b277d82a1f2280a36edd7252997f5696f9944639a0adc773bf9e5ba8cf5cb685b48aab7be8b1cc06024b2fa36bd31a53bc752bf52858947a5a279f6e72d677d2978496b769eb458cfb5cc3e7d33b88d8d495fd87dcf5cca7df1a51a4d16c9114e664eb9df1f28d9282c3e4714747188a077f0e9f64187d8aa30c31d58d50d626b8c98efe1e78984239cf23b97ffec3e649de12655bebfaea57952b86b962c0f22c9ad38af8a069e406e5090f97b3e5321fd17e942b8d0bca94719293d4e4e2ffb7dc00ba35e572f9ce8da2c5a778f263bf92868ee42d9f7d4317b171c32fb94c5ec6b5b3e20c49ce82434a3b9938e7f)
(pk 9 40 0x37eb156aace656e88c6b05d132594d6e021f0cf2ae40f5d37f65e41eafccac5866343ffb52c728e5f1ceff8b5fa9ef44687c04062fc7879c63a9f51ec603cf98cf487921ed19ff01ea4fb2f5fc27a60a3fc35093363ffde887d9f03ccf80c7a87b4a23971fd8277cfb0d1ec9315a93d4101817a2fd9f58ecfaad5ea0bfe3fa879462c1ad480c005f3db68dae53ed0d7a73ffc79d9f1afac65fb5203d7216ab1dcc67eb7539de8f0564972a87a19ebb4e8090ea2a35a2195cbfb03d4ee5508eb3fda8b46d0cef0fb19fbaf0d7f5579d1eb7f7bbfb3fcfdae58d1686a87a50bffaff9fcefa3c34170c9eabe4a4f57afec944d4ed4bb4740aa755a062faacfb1e80c8a2ac6099472f2ae2c63ab72aa1e558d8227a84ed2b9e8a9cfc6418f4598c0cc71b55a730b5568239b9474151ba20d635363aa84836a5924a0ce28bc1f5d3ed578a85e06633ece950f57a2942afab4ab47b44e31676c1d70c5b9fd01a3c57867144fb88bf187b4474fa9e7d3f87515042d7dc327))
(br 185
(pk 8 41 0x51a3c3060339f1e3f1f8c1adc96a71e4135887dad7063df53372b58ec3c908bc3e753bc5fcf9285e355f8dd17d12e9a362f0d75d5687cef67d1404a25415f7b99baf51173e2f10f53a377f0c45794ddb9ed15eb98e62328eb953a36e5ed3bca62afa4abf893eab80a73609f68d6e79de4a23299f6c5588aafe094684638d7182fed63078b9fafd814fa97a0b9550f63abcfd95c8ac6a2740bfdcfb63fb0c5fc585ffd411b46b1d5928f0163509fc1fcb90671556d4aa1ebd1d4172bfbe328eab4fb57b9516a731eb92cb72d179f40f3a6289f22b894725abcad99eca1d4a1cc5aab48a4b5b95509434462fba362a453ae8477ebd757d73e193cfb21cd2ae2c2aef21979af440c4f57a8b954e8d9145e7df695e2acfc127)
(br 200
(br 143
(pk 8 32 0x17af99eba64a369146a19f6b118313e3f81e8d9ae5a6bab8641a749e44d46962f950a8575dda67d79db42b9543cd78b02eb5421543d7535cab946b58856261d8ba215768ed381a77d7dd60d93e8c8b7da18fe8f8235c355aaa3ae9856aea2a3f8f5ef93ceffb72addabe0b80ced419af135caa1e0d86a7458f875019620bd126a86099f39dfcd944ff00c7c0f336745b8fa36ba8ea9d621be3999f7273d0d5f50f17cadb5d50f5d4742b4bad582fef2a1e1f1fe944a2b8a2ea551e30656c0f33c170fc5e3)
(br 139
(pk 8 23 0x1304f5349eef94e7f1dc13209cccfa2c0f18bf49b0e8fe51c106dc58eab424bc571fd470ad43c3b86fa9c06a87c6c8ddc84f3ffd3e917ae037d81a957d251e54e89865ae632f1695b328481fee250d794821fcec30ee2835df18e5e27c965486746784f951a8eff59164fb36bf077af4344ce0c74d7f73ac689079e8cfb63abdca2f9e47067364a1c11ee77c6b1e6f95b26fbbfcc78d8cd608f3ad527a6d7c7447b8952c0f77d92031cc774d2f3ddceaf0be08e7c727a9dcab9ed)
(pk 9 33 0x18ecf8f2f7ffd625e8991556b980846aea2a3ba0d167c9e77aace875fb1d4fb1f85e6251a31e88279e84878c57036487cb72fa1ae63060789f3bc75422eb561e9d1b58a1905c0615b90dabf8c19121798935938e63c1fa7d26a1ccae7e9ea7ea7c61d827ecd72d3bfcab867dabe3c1f90fbec67a9e97966c5aa56e427e99bb72e4e89f0561e4835de07abc9682bf02ea21884bdc7a5f3355d45e310dd735e8d1b3bfe89d67efab15f8bfca07967ff8bf51826e50cb1c0ba7a6b15b9dfe3f7d03d9f0fd7d140bd08a126a5cebe881e192fa3d8e1209b3ed773c7ee58218306b423f03dff25ac432e567dee5439834be9cf733f1ec755a36909147cab0d3ab9ed3bef74d093fe8db24733f1e8b51e867db19fb4a056afdc863e3f03d055692dcf2f8c46b588492a26afa87956578fc7933d0556f75092cbf28d3898b26bea088316bf7b85f45ff53b251e3aa8d8d427f)))
(pk 8 23 0xff80d161dc61f89558c4c5f722e8d7f5e9461831344863ee2512423ebf0bfa7af0fe3c6b9d4a026ace9fc47fbe4934754457035e875286917463d278c93a0377a4c43c94d5ff89eeaf06e3c451f27194d7559528e393cc51a66d143e28e4afcb550c8a5faace8bf778adfd13c74fe17f448abd49afe1a1f71124464d7b36bfadc25ef638648a7ba8d7f1a64a42af1f0bc749b4651d1273ed08bfb9ed28df5dafb))))
(br 82
(pk 0 0 0x0)
(br 115
(br 185
(pk 9 34 0xed4dcedaf7d3b47bfa8be1b484e0def1e55681b2d46c965e6a4a21b253d94e0bd79375d7360786d6e88aba3ba51f50bca5f5a64959e5315fda2982543cbe867f19b7be897c2114b081efb6e06ebe757e55a9d37c059576207b17d43d0d8f35e8d86ea7c3de7a2677a1928bdf41976fb94c0d9d3e9f87f3baa8c22590b6b8f63bd6ffa8b56f44a3058e0de1aad3d79e434f2529cfe1fceafc51f593629fe1784d5f9795c3fe5bbebe358f4edc27b93e1aa1eb955a3d8bfaf5b94c7c2ffb504ed679db62c2532e4e81e89a9f6287e2c76ab8ff5be5e45ac733d5e898f2531d18327875de1db74135b16c39f33e7dc535fbe3fbf607c7eaf7f0dd5fa2dae9bd157add7f16f4516b914a9f1e4e8fd04aa39b3e4a54716bafcbaa288ba356510d538bbcf5eb1dfee1929b7451efe7ec7a4d4baab8fc940f7da1)
(br 200
(pk 9 36 0x5e3badf2b9fdc5a692ccd5eefb2d5645638895e10afc7fc60c3744c43e8de70bc3ffff84c2943bd6b3353b0d175868ff2fc94e871575ea688516306a726e13d8131f3fe22d7e3dedcc186f9dfeb91ac30756baaf399a89f2fadf5fac5ff02c5f9782f44f51f2ae9cd73ce4a17e1069d0bc35163d27ae6ef8c1abd4e2beb9efb47fcbc94d71ec60fb609ff0fbf630b15ee67aad05752fdda34948a8b15579e40645745b08f8ff25aac17ed3ff6fb2c1b8a3a5e8999e7b913fe1f44cc58b4851b33d96abc70f704c2549ba297eafcf80e6ae3ba69470d5858fee0fffcffae6679526b08e666312bbd47a5a5e27cd7a70be264541278eabfe821e2fd7a7ac120de74daf3f7446253ffc5483ca1ebae82078c456bd2c1a8843e412fc3231eb62b3efa4b420ee2fee68db2ccd35f32cf9ce822d2df0facfff2f13eaf3f2dcb99efffa362d2292cbc573ad75ac3a306e5ef8bf17eff9daf6387528bf17bfe79021a23063acf01eff8bf2f9a2533a72bca2bfcb032348bf46bd9d4efd82d2f7fc7cfb427f)
(pk 8 22 0xae3b8d1eb6d315fb1ed5e3f069dca27fc98dfe3e2b85e313f64b26ccfa55a2e4c3e5534933538a5725b08ff9f35c75da49d1550aa1b879945488345a195f45364c2da331f1527de9670d0f8aa43c410fa34206d3720c08ea455216ed7d11d5ebde3fc7f7d5f85fa88e8af1498307468432571f92afe2656b628af71a27a4f1b855ba612987fda225e2bdfced452fe3d51b5839afc8aaf15111f3f661e3f768d63fc6a847ecbffa2fc3b874c1d1228d61f50be9fface20ff26faed570feaa5fb085689fbcb)))
(br 117
(pk 5 21 0x67d458c0f7aa2c7e4a3bfd45adca63d92dae9ba9d8e4a5f5fb957f1fd5602828f4d)
(br 124
(pk 6 18 0x222fdf6af0fbdc7a3290617d0f1fe1f5e8327f0173d1ff97f42128c587e050d087e8e8ffa92ad9bef8173ed96bd1ebbefdbd4229505ff)
(br 95
(pk 8 30 0x54fc8d81e13f552650d47b55a09a6a3cbc5a543ebdca0ea2cc5f57b8f666aba8bc9ca8f4295632b3896a76babefe4f17c6998328b579957f22b71ca14080d3f759f6f7659787f8a27c2b75107ca6787cadffc8b1fafe8f77d96899de3a94d8aab6bbf6113f814afc1f6bf3a4f4d86a7c7f7297c9e09ff17e0557c3036e88b0a1be2904cbe2f2a15c2c5317dc432a7b1fc3a0b80d8aaf7bb75eaefa7b9466c50d6790e08273a7eccd5ea8b3372b0a08bc56ac834e5d47f023d5b88e3)
(br 105
(br 169
(pk 6 19 0x319753ec5460c3520c9b5666cf65d52d26032f9f4be4dba8ae3234dc7b3ec60c7da786fa9f484a38f53435135470d437dc7cd45ca932f9d27)
(br 185
(pk 9 33 0x6e80091afce7c2c3d1e9b9459e157064b2f2985ebd6df55b87198d947ba3c3ee797c8a3daa938325979a67183e6566c8a4b699ab462ae47eb804965f3f39cc8e6ba9948a56cf23993af32ac6580f2b87e8f267a8a1362318bbc314af9c593c3a95e6851c5cf0a69f9f1b0ffa3c93c96a2fd875f73e16dfc7f0cfbe9063989f189df5e8b2b8b5443be654d71173e3e4f3be5cee9d734351e4e64f5cb019dff326f9277c7c1ffdd733c037d2a3de754c5e7d2780cb5161785ed7efaa94dce64d7455d51b2df77b4cbcc2f0308c6a531e4032a8b3989e9612c26ef8f68afc77c03dcfef9c194dba3da8782ec36fae5160983efb9cc26533dce7f4aeaf5d33bfdae3e27c8a04c3546d1e47b84d5e7a7be2cfb721e9830d41be0f611d5f89bfb81e0eb6f9de9a7e706575d36be28efcb0fca9939f3d4c5faca03fcccf3dc77a6bdcfd79c9e2fdf61fe990307ec3dde26a0601e7de604e697501bcfddcce327)
(br 143
(pk 8 21 0x7d7b8d1504cbc8a2bd1324f612e8ab664bbd7f6e9e63fa3c46eb279d0e937575beddcd8a23aae45af35c5e153a1ba3ca27f7175b1596af3fcc90746f9b2c5486ee2eb3f3ec571ff8789b937d71f86978c193c4fb3645258e88cef137d7a2bf17e2ff5cf30a75cbc4f9e72117eef35d5b35ca8f91632926aebd1f1fe5ef110674e3fda6a88bf699f795e2a1bd5a3c79fd04c7e8b33d1e4f06adf5f9f409a289f32a4d1e04d1f759b9ee27ca9ee5fab3dd6fad55d48aab0ff08e8189b95a27b80d44ccbf27bfce3d2599ecfa3ebf2449b1ee596f868bdf6325f4dcf66edf4dd4d9f65be7e6547f5e3)
(br 139
(pk 7 23 0x2bae6fa1f3be6e6785efd805944dd5c5e66743ffb979997d1b3be6e023d3f6e2d4b744b6ded11d03b739be3a698fe67d8c4681a5e3985e131b496c729b74f713e36eb9f604e2d7f67c3e5432688aaad13799fb330d5ca1f5fca6355b)
(pk 9 32 0x5ac2a9b9ed753ec63b192f25e7371e4bcc73fcc7b9b89f64d462ab2297eb54ff98c1a64952fb1ffcfb0af989f2f61f4451f7bf87bcd99fe5113f31f3f6cc7ed6abbcc6a35e8f0ff97826c6ab31fb9df92f78547d9b054bc13637f6cb2fe2c487ffd606957d856bca37f315fbc23ced6c930b2556357f2fe54c2793ff5e5f9de79fbbad9f4d3f0082f3f4dc730dce765e30fb3e63c91885fe3cbdc5a4f33c3aaf18906457299e57ff8b54be8bacfe73c7b22cff5c4dce87d5ed7499e83441aacbf0679509b0b95ef62857f999b8627e2fed6cbf7063c84a9ef5fe49ecfb3099994ff30bf65eaf3bc8a485d629137bdfeb9b36eb09aeae797c9beb8cc667bb54cda2a6bfeaf30f3f336740af28dab1ef7333c20f7b59fe48aabdd6067d8131ea7841b36171151fbc9cbc604ccccf1e48ac3d72cdb1ce51aaf3ed84c67e4f3bc643d638f24d373ecfff41fb66450d4fb84456786bfe7bd13ef192dbac56ba263fa2d5b)))))
(pk 9 38 0x62577b9ef5d4bcbe2fc8c2b443ca6b91ac7972fb9f67bab6779ee9a9eecf1517cabc689949f4545a739fe1f9d18fdfd41795a2035fbeef316db857152f1082b8e3f3d9e6967daf06a3aba8d60795c467bdb9f9ca3ad51e5ca6787c96cbcde13ee7c03bf8562c2ffd45aff4e63d705f3f17c7d5680d8ec25e426ebc9bbccab36579e8c27e8a558963f7f1143e04f31faaf9473255afce8170f97cf605ee47bd7e3b8e808ac5f687a47bd4cd54f86faa1ee52fcd799de3abfb1c11fc9a324ffdc5e7d57eb92c4b1ba3677cb4cfdb9eeae5cf593752679f61d03e2c45a6b5cfcae9bf6bcc4be5512f9e6a23aed3ec6c079f8e67d1daf0fd2cbe2fcb463af67e118d375f9fc543d7ef317f5e3fbad45ca5f17e5608cffbb3617dafee2bf4c9153f768552d045a612f513be0df09d32c3f5126ac9f7329979b9a07fdc550635b87ac3f7b98818bea27b27))))))))))))
(br 154
(br 137
(br 135
(br 166
(pk 9 38 0x77c67963078ace4f55965bb9b5aa1855acae7323686c1c5a9ccd4e64fce597ec5ad5dd46b29b755680cdcf55aeb8466ff363591413016b8269ca679958a42b38d51b39c77360c936cf86e1279903d215982b11fb5239bcd53993f3aeab5adcab45bf605ef85409146b0df437b94963b6855afa4508529e7ee0b3e1a1266f74337a42db5ba57690e11dc5eaf7a8477692ebbf148a8525b0a40814536437073de237a8ee23a427ce0f5653fa38fd1186edd2b8b658e91adaeb55b8ff458f964e3a5bf03caea7333f6339146b2f9a5bca6dd2f439a6d63f756b75adc815b50eb990f5d5e6f2d7dcb5ba96bba0258d5a3bb3e310050b6bb8af46855281608820e35576e69a11eb62325ea36b4cd0e236e9bd053c0043d5a1cd10f1dd56a85c5ae314dc86562c6f151ad5ecfb303d38fce238c4ae3f257a8b6d2d7335327)
(br 111
(pk 7 21 0xa6d569342cf81e2ed3b247bd7ca8de4b8eb12996fb24694250865bc374c134b77fe14ffeae20b2fa9d93ff450a46fc72513a26ab48ad2db5725d2dfdd4ddca043362927c1ab13c6bfe06f4ace4504cae89bf6067fe3681ecfa9ca6e52fa855645010e37b3602c914bd5a9716fd562aa7248f8e78c9ea05927eca61550d8d9)
(pk 9 29 0x142491dd261fe2e786ef7090c89c825cabd262dfa20e90d22927f71c131d4d2960d416fc9c95bc69c7b739fd504a855cfb7a4599c9a7e579a46ffc1fb586b9ce27caf9ba2c3405bdff5a954965fd30c57174bea76f7ecd257139a7e8700b7a89a2c1dff08ee5bc038e4ad7ec529e06fd48b0271a4ffa0d83a4fb8f921046c9a98620b643eab963ff06daec76486497a4be6e853fe347dd2043559c1a0abdb710b37af56715050e7d05697ecbd0d32ace0a02d2a63d4ae0dfd27939622c725d57afd3710ddba050dc1026dcfdace7baad64aea3f1d311c6926c9ca6e8561e0ca9925675ac3e7ed92d3cf004f7dbc13e72bbfeab47fa9dae1fe95e6a4b06da474c3e050649a16092c6163e14e972aad7fc54cab96db627bdff7ec53493ed9550648227b70fa26d2ab1557a8313213abaa9249bf7fdf)))
(br 155
(br 161
(pk 8 31 0x692bb365d4ddca4b7abdc5266a7073d3f4351acd35609adc2bd5870a975ae5f191aede4b2f918ffc309dd1bec81dce558660ad42f895ccae656eacb7e57eb9ee662d5cb9eb58c4afa4e7a105f156f66f78b43766da1eb56a5ae73810b43f4c37ba4c67377d43534c119d08caefa086ebd498cef514bde7f91ccb19edd37b361a83c353936846ff73a92666f56497c0f4edf92704e71ad135aa857239e1ca4a7651bd4266338a5bf53d9b3875218eb5e73b52338c5ef14b257a9e5389fa41986f555)
(pk 9 29 0x2f4b7d5c9439e18baae139fbfe4a5f0af0d4cfa9e25a135ed4865f5a87d23eb7a1bf667d42bd5ac3559c960bd5649b349eb90fbeac9bbea0fab9fb410ff03d7357b2904320eab22e6cdd9311b78f39672b8aa6a0c3de97be2ae719da93bfc56a3ab3f6e0f9bc95041b77d6eb2559ef2459c356f508eb8e152e8de90bde238c2cfdbcd77e8dbdc93b3a9856ea2903d4e899bba4898a88e3f5e9fb0d4a7ff1ff535d452df97d14d23e37748734bde33ebe70b4debd1b2280f7ed4e226e895e70f9043d5803ca60e357292a26b90f9fb6f14b4a79c5ea657b95d65ef0fa26a7251c60e92cee9ef0e45a1662785b691ac324516836b59aa10911b527d11a083b7ac8338e189f87deaaa649ce398ea1a92ca68da1bdc6b6e7853e54a704e76f229274e5c826292586a07a9f2e9a48fff114a614a71913d075cab29d9c6f3e91c4c1c157fea6d700b8266738cfef219ff695b9a59a9ab8470cd9cb))
(br 139
(pk 9 30 0x935be6673827b1862bb2a9f0f6de47dfcedd28a596abf61c0f03af977a71775f810bfa29e3bebfd2ae040f56b98c432cf81dfb118aeca898e70c1fa7ccfc98474e2fdbc5fa788edffd01fe93d742fc3a98659a0ee273b74b3d153ad6b7d71879bc7b6eb33bf35bf1dc6739f18ef33549a1e385f95218738eeb3e1f46c9e2fd6feaa7050ee670cefd8ba8553b4b4c8ee39b8a4ccab944d6e193f65d6f17918b493f5cf553122fda4694402bf0f97415ae28b5c775f9cf3767c0df7658ee739df8cab1d3e206d131bbc3e5756c2278daeb5a6f44ae8f1e56e1a8389c14771ad9f6587d94511cf0f241d96cf8ee43272a24f1a98bf0395631df743b8ce26d4f509ddf631d54f875a95b3795dbf32b7454ba121a026bba36fec7f97574c797a8654f94c6b0eb113b759b5c0f0d2823af8094c3202cb5b5d44b0aa98545fbd5df23b36290162ff9e8d865cab5c6d7064091b1f49efc6fd7ecc8d60cebfb12c5df63710d98c062616f74dd17ebdbf09fd70735f241cc0b7e1a5244dbb8ccdb18c9ba5adaf592df809990d58f9689bf2e71e3cb895b53e3594d6714a26190646ab1389bc97be152d71f630a073240b183e147cea65189e5d9)
(br 143
(pk 9 33 0x2d00aac32aacdf1ecfa137f5376e97ef06b7cbe4b0e4a0755a557329f2bd1e2d155ce194cbea77780e03e3c047967c96398ef62532fa9ee4ba837d571e1911a2c55132fa9ca4b7cb9eb9bdeadd1e4cf7115512b8a56e02531dcbea755b8d4d81c49cd8f8201e1a3cae3baac32a7d266f2a88e821cf194fe90ca80528f2a73f1a4dff6842fdf40f622361e6f86533f38097c7955ab753a781d4fb7e023586516cb14a9cbeab2981f754dae6479f93f9410f8865139a5555a02e50e0c90dc399e2a299a33993057eb96972d582abf32a997c83ae47c9b52a123f746b8fd057f9f1ded402b9d7559a689dfe369149364d66ad493c6b44d425f963c50c5496016b1e537867c626d18b24c573e7d532d535cf82152aeeae54a73d7c388c5faf3b3e532fa0ee8d09f051ed77d310e7ac4698e2da4fb961dbf28aa944aa84de57ee94d9f1dc624a711f855d33)
(br 175
(br 115
(pk 8 27 0x7105eac76d690fa6e9ebffa5338ee92c6fff8b55f9fb4a692f219822593591c7e9945516bba9b2f2555ad0dcf49af455d49bc57bce3cf4486710a533f6d4864bcb9fd5348d28a84a2de9329fa81baba4deac3c1a324b729a5bc108f928f2531f57e8214fdf7c8277ebcb3ca5327a9d16baaaca2fd852bad096e94a2a73f6b2bf1fb1f0f6195f0aea14dcdf4514ffa8e9349bfeeecfd49e0dbbed6b9ea7cba451546c7e8245b795d9f28f29163e37a3657665ab0cbe51ff85db737f827f48b89916a65ba9cde3f0d4becf94d56d20a1f7d1959cb)
(pk 9 35 0x3de193be3eb2455ba26532fc02e7bf66527857ab7a99eb70fa261932af56719ea933d83f3db791e0157278ce6fd277da4ef27b5d8d65ea6f298fd56ad83ed3a9508a6d62bf9c6b5d35d5380aada202d2b17a8d656d1afeffff94cbe0ad149b47bfce7786a63e528b1a1d91dfe65c98f6ff3bdcb2ae8d93dea8fb7175ff318d6ebd5ca8f66a15e19bdea15e547b9a8a27e7864f9a2b8fdc37aa3cb72b5649acdd45bb7b95ef58b75a5563f4a25591bd5746ee5147916df049b42515966c1b413f65e8a9ece7fbd96f52f4ae1ed0edf4b879df1bef42b0d7ecc5f8bf1fe17f7b640f17f16299134afd91483a4b3965986cc82f7829fb754ae338ccfab4b2d623d836dd47d5e7c3f77c32a23f61350a6f96ad434a0ae8fd1e692a3d6bf3e37e58c9cfbfe89ac545346a5bf8795f426345a53fe3e7bd563f67c3e8b6ef29cb65986fa2b1694ad39d1e70657ef82f1))
(pk 9 39 0x164b7162320cac408c401bd33216d1bdf578eaf52bf3c3ea117b4e3687c525e815f9dfaa41bb207fd67c63d90a594a53f12c86598588dfb1302a2805bf1187ce6a89975ef46d5e4f1cc0f33d6b22a3c16180bf4cd9213e95c4e70fb95723692c8a5f03d134780b5eac935b94d0c96e2c944cbaab332a01fef8159ccf44d7525b2cf8c5ee35b8914a7ff019fade8f39d9f0f95def25bdc8affa1b8a260555eb97e2380e5845efee814bb1619452e2af0a8b59f37e5816e4efffd425f97c480906dd25b251e67a42fef4338c2eab2b5d3975ba6625168f01635bddc189f55daeaf2f237b31bfd4bf596e891044bbc8329f2c59a750abc5acb339a4bf59f7155df4f0b6c60282fecad8d6235597ef7a2dba2de23c94eb36e3e9bf4bfe4f65af56e02c6ddb939d0d1ec9a209e269cba5ba996fff15436499a260bbc542d49bc3743638b667928967ccb1929dfb25b24ccefb24bf5341d241a2515597ecfad7ae09ab45fee8ef8ab8d387d136ed94780b1cdc6ba782aea2903cef1fa094d5e9302f7c137315e36095f813a56f7214d08f557d0add8eef8fd0f8bfe8f01639ab5))))))
(br 132
(br 155
(br 121
(pk 8 25 0xfa3a2525898977f8df4dfd112dacc3ba56ddf04d6f5bdde6167c9ab7494f4bcc3106e2ae57db8ddc74e5929b748894c4b20a1977c467ec7cc6eac14d0a76e6329337bf04d7a63a73363244fde3598c73ab0f956fdb3e0db52e21f59c629188b4732e8d609a9c461928e0f18eafe8de98c2c7da646b689b66c83168c41b257177f74194d59168ebfee55ba8ad63182cc5eb7817fa5c65753eb8b756530dcbcacbaa9b87d4e192292c14ae678a5059ce3ab5d6b389f8f6842bd5a26192b)
(br 158
(pk 5 11 0x18cae6756199bf6fab39ef4d4d08be670db5aa7255d45b1d4dca4132ad2c571f)
(br 161
(pk 8 24 0x2ac6a899ce33a1e31fe5cb288c6b5b8ea55dcc6387ae6b9bc481e842a07190a26ecccf0854213bf1ff39addc48756ba61337ba845a9a12ba8a8266511835b71accf05c71cc833aebe15d26c3ff2f8b06295d4cf1eaac1d8c213bdbf259d0ed90ce1277a19957a9377d920e25b78ea091577dc4cdbf378d67a0cdbb94a12f851d820932af477a8789150dd52cef757632f2508702b65bdff071acbb84379959b860e3d5bbaa1b9d441c990d5fea04b7dacc7431ebd40f8fbe08ee56f6350b3dd)
(pk 9 27 0x9a16b78884db914ef2fb1a9dff14c5d45463fbbbf1d5a9daff4b384d92ad2893fa53417f6191ffbf2ac47485751ac32fec7f914351497d4edfac8f8dfcf0a58c8aba8b6df94c7fa9c143e5725092b7bc3304ae09b6d16acae47f994a388d6e2f585adc858f5df396e4831bfd446ab7bdc54d670c97297e09564539e304c4607adca46f3597245899754a25a7056acb78215b3ba6b432dd2995c7f92a9cdeb2c7420471848d6e7ee8f913ffb30cdee8f7b38249b782b5eac55132f91aa379acad96e3e0999f53158ea41a125bfe1c39977cc20fc651d65373bfff226de37cd119ffc7258de2b533259e558719b230705b6fab77c4824ffacede092b19fa8ce3a9ffcf81e0e3d6fedccdc4d9b0ad536ba9de0a3cb7b5cbe2912e315cdec9299f8d4e6c52460a62616f36c2778ff18a4dd5c3c2d9d45d5b929156b188eac28677aea0ad7cf91363df8c7134d67825c5bf30b1495af41c96ca55c13be0b7672dc8ede16e69267555ee9d))))
(br 161
(pk 9 29 0x19fd35d48ac65d2f8de66ef17f87874169e8d4cc558dfdb0f6ef7f893c750e0dc477c7afc065bfdf0ebae652cede2ff7e59c640f131bed63131d7a655ac628f9a7d57309343ee97c37873a2bcfdb7b303c13beaf64bfe2a67b751325a3c75c70c1d43b8a08a948e30c1ce183b7b5d8c772b8631e4f2f7956ea704724475ba9d62dd2fd85ca316601c70a839d2c453266fdfbb20a8e67380cdf0d1e4f188de2b64d7fa778a5042a1a9d5ac3db7229274e11c77301c1ab36eaea5f2ba3f8b1e84bd5f8f5ba23ace45509def74f5790b328e8a95d267d2869cde579de2713ed09489e71579b823c54f64593b0c8211feb745d3a2af7964a5984f579ce3597eb2450a291dc71bcfabf431dc44758edd1be4ed6279ce93713f629578f38aa8439eea73df1dca1b899498e0ebd6b73c858e0c38a7be597125bfe73be83ad6a71e8a7089)
(pk 9 38 0xc66badca6756e48aab2fe35388e31479471e4248b8b1c557ea7c46358a562f544c1aab157ef47a4c476fc522dfde44cb7cf53fab11cbe55eb9afdf38d58f5394c6816d538d2fc5494cf4ac1a54fde318a68de245e854d22d88fdaad1329e39d2c83f8d98112e868fd671afc55caa7c5235ac474a689bd438645964bf66f0501bbe31848a9bf0b7aef90b4ad04d5afcb931b2556fda983dabe21efa8b2aecdb5e262dcf21b8ce4f5d48a5f6bbdeab011ebbe930d192ad6e1c14885fbd7a7e713f5653538b6dfa2619378e988e23588b5cad718b1ed7f41ac710fdd0037bd25df9cf1f5fe32215fbd67638c414f7b5dbf05071d5353e23148d6b144dba194b2c8a76256c8a9301b88ac462aef8d6dd0fa26194d0e89ff81c333577e5e8355756d5d51333c6b615c6b9a96765068a1e0d2d844dfea499e83788353d5e75370704caf184a68c4878e2ab76e99c58592ad6432b5c30ae38680dffc63126a2996fd39d9f38a51dc371bc17d53424968f45e131c15c4bf6e8abd4968f0c83a2dff824580a741c3e2bae91584bebf08c4c8b44c8ea7329df931f81caa858e4b12ec8f20727eebfe8377)))
(br 117
(br 100
(pk 9 36 0x485a0e5f8241fea375ec70be0b05ae0edd0521fdf564d1eab81e2c7b86c7fac516dd076a587fad1268d0f92a5cfaf50725b755e8228fbabfdd1b67ca61b89f1d5ad11b5257ab6cf4ce755ae5b40175fd51f95e6a492f8e4d77ac4f73bcfb8e3f5e73ded40f07159e8926f4a418b2d47abf128d073bba0bfe45abca727d79dff7f63cf4453f509233cd11fe80dcd6c357ab3ed6d7af39350db9a5c4e91bd441d6a040be2a1b1f89aa5a92dd8236a9c0f7fd770495e7fd10f94cbf01590a7d79c9aa26530f8265525ff6a40f3bf18350e353a6c43f38713e1f7fdcac78b1fff54acc51575be97257fd8ccd6456b53b8cccaeaa6e3f58a2c961a3d0a7e0eea50339441a2d3f4ae4b5a8ac14963c2fc5429568ef449368db5da97cc85b5e2b9d5d51dad5ea37cba9b0ee346f3f1eb3e014a0d363f4397eb58f28a49f324a7d8f44c5b372bcfb1f93607eb57e94dd50a4916a6edd252fc0caf378ee5f2988a068b28c7dcc5f80a8b327)
(br 98
(pk 8 29 0xc61391c92025bd8a8dad564831481fec4d89e89cf20c676a5ba1bc4b2e939e0cb6d89b6ff0349d7e159dc09c69dcdfa26de73d9423eee1e2160488596d189b3e816fcfabf693d0be922a248903c05774122c239274949073e4d0e2fec92892ffa9f597bd178d99ba6e88f4a0ad5645642d8a020e1f37ebf44cc58b36d9729df7dcf74963e79995dc7939e8a4b69551b22cf3a427be2b520742d654f9481c92b52708dbfc273ab45f47715a5cbff78523eff9a26504835953ec544dae6f0c86f5a2160ae96ea48eebba8ad4fa4907696db2e2b135d53361e16d19cc5d489937d16913568f18a4e138386813568d8f3b0f44c1b13d38eed4d14b9ba927663478397e07692753)
(br 101
(pk 4 12 0xbf6eb1ad43e9a0abba0ac9fb3ed133)
(pk 9 33 0x92ccbf25bf68980b362d9a646abc3e3a83fa40f0497ec5bab44c8ec9b13211dad1dc5a4ba1e0f9d307720cbaee12d719d1d6b1d9b01c59ad35b3554c164b92a2d943317e4e122b5dc9eb29414667a32e4d925f43db9a0b0f5340b03d8e6b663928646b55abc149e639e838a4a24f6220a7a2dce2c529255e66c6b563bfb1d351168b14a3539c05ae78788b3b1dd1b39ccd349aca2a79e0188b42d9b14774d63ad41c4e9746cca1b09aaca02d5c1201994325f156fd1329985b4a48bf6924cb84ac709cd8525c1437e92e07d9524944e191de85b155632e3013752f64b2c6bfdb449515929828953d04a225f52e1cdb4d6a53d1474b75ff6392c63e99702bfce5f0b4c765a22faad4cfd92c3103376ca48e7a9b2fb36e82ad63d279de3b9fb25e31f40692a2024e1395c39ba276328f3c6dc839d3d252e56de2c7ead4241b8ee7f542725072480d34ae1255d16cc4b8c37a4b1864960ad0f0d1d485f3cd48c43624dd6c26485dac5f9d8fdf547ab53f029a203d13b12bce4b20c7e4d3d634b8774b93ad4de51c71cf3b1f6bd05374f251fa495cce0b4775ac1c5617f3449ce9735294196f4f0c4fdd55a95cca37))))
(br 157
(br 77
(br 155
(pk 8 23 0x2cef791a780ddf3be74f545648757ccfc981d98058365f77c552633b79bfc56b589805b083c5737b1c064f117befa2b6e0dc8246db5df498c9ef1519a88c8ea6fe797a53064d6663a6239673b54816ce8e6f70d88cf7ff61da71595565f521552e78d644c3948cf9ea47b38569268a379d467ad084ef9154423dbb8864b7ba2df5df4323e2f5cf7bcaa2b0744d4d8c520787daefd8bdfe537bfccf7aadc8d130ca4d721f228ace7af875b19aa2999ca23a843c8c8e73c4719f3d317c339544d6e07915261bfbc3aa4c678616c521f03c476162fa180f44edf426de0c249bbf6037138d9c608df6ea70ea463be94ace92623ee9eec73de693c3a894bebe9)
(pk 8 39 0x7d7aaba1848ab94397d6e3ba9d1b0ddae03279ce2bdcc0fee33d128b5f89449ed71fa2d84ea3d44cd1462dbcfa86f727955ae19973eb5d0c570f9f049884733821d37a51ce09d287ba0725ca2249e754fa58dd1e777c4b88f7872a032781e19bd740e2a37cb8f94e2b873b3dd04778e5161b5199eed7b55310454c9b73858363b14b88bb1645ddd210efa07a26036919d387c5b175148be511dae531dc6b21170974027d5ae472f81ea737aee450725ad5efa6dc32b25612b0b781e19352f9f728263a8fc66aac62b1d856862467128480b5394c7ec922be8c53c6f0fa5ad4c38e030ae24df45fb))
(br 97
(pk 9 29 0xc614ee6335024a1a636654937852ed76ea08ab48a552c775ac610e610d9727b2ccc85a9f6baf4e8c20e75fb25cde613acd199a65f3e6294ec58b0c8ad741d719d986c88784c4c6c507498ee1bb5cba4bc3b51a5bccb2a976ea4d0565ae5f1ad621f6297477330c81ed4487501f086ed48ee66b7d6b16b143594626389b2164bbf60fd967d7a865f499747619fa1d975840cbe2a82078c54ea7d65ae0ee548452bd0c836f7cb0f928cb35b0190e6999c70f39a83b9e936e8a74996699325264b38b6bd66df565ae66a16fdd4f8a4031f070a70c564a661f37af62638a986e6f0fbe7199af24670c7cfcb2989939f93ea0cabe6f15e90f8263b1ac29036ea4c97be34af88e11f5cbab235856d2a6dd19c77549ef7a8f559ca462738daa7dcc88cdee78bcedebe11e7c23d717dbfc5366dfb08bef0e074b14e0861fef1d5cc9fb4125a9c460f063a57aaa12dbf744a56748980f2db1b492dba3587dee194f49)
(br 72
(pk 9 29 0xe4dcaa74075716c1f8608f85ba3bad63ffd4dde50bedf731d40e2a12341bb098449fb2919f49a42d5eb7f7cd2861a3580c04968b5ea6a612b410afa434960eb95330be8c897c21d2b331bf74aa826245ae83586c8ec29cb8387d7ab76e84bd564ba29e28ee33da8b58745b486ef772adcfb1b53653e54a62e99ab80c7719ce719cd21a6abbb5d4e3b24c569a07add377d69613ab5c625ed53c0d2ad772954de9b94e74f79930deb62d610857519c4f3a867266f7d53843a4698b1219fbcdf7a7bc75b9729ca6b0e2ce3445c23a88ec7ba45a4dfb16234522bc58d6f77d153b06dad12e9dc99e23755df08fd59b30b6b8cadb41e7d77edc2b49d397233a4763d74ee9eb67173a4ea03eed3e2b88453319541b16ce715b0e5adcbd66312bb749e03f78472fa083bdea7cbab2bd1d4a46ef29ac69dd15073bff41ad3aea292597cd232b23e1947c6b13ee51d526bd19faea4d26714cba8525b185a9cad3df673095a6f8ea15108ce414f064d6553787f24b3a192cbadb406292083d6e33a6e14f7d4f87dfb49)
(pk 9 32 0x1165dc69a5356d0c836b953e07add8e7ef1aee8999a8362387f0b946b2f9174e1a3131fd1d8488dae4903e56c3925161a2dee9af62971c43eb703d249e555c99e73b0aeec530d897c550e437ec7bfee381df59846093c7de2337999cae6a77fa4dea554e02194581eb15329dc46727a18c5771e58e8b2f948a6962df154e531a005a987d72a74935c8e0d99aee296286a2f19ef1197dc431dd4986ebbb1452a75881e2c77154565d28dee25526fef836b13f6b7070d2b1ea08cebc4c2ae5515a99061f25b758a4a65815ad6e4bd88693d771dc1ed74889a4ac6c83bff49564b0f1e5346b0ca360d5d33d6e1d4cc66347906b6f93df439a6e63f6d2d76f35c8e0769378103acf8445b3c608caace14e304c96b731ae8d60e925ba2d725f58977748677f80974d7c68b27b1436d6883ba703))))
(br 97
(br 177
(pk 9 27 0xcb127ed0c766fecb14791b56b010aee78d3a0d055e808e95057df9717d8d6b9a4add410ea590464d36a1e4a67b99b77cb5c98ec06fd8148c3cdad5b9e31bbe5349bf61f73e9c23194108d2807ba63658de5a73ad4565f12c177c237ec9fa47d25efa08df0cab2e0cd912b483541972a8ac739e89449d49196092fdabd5b9e2bef07d7e25851acde190eeeb140565621a970e3f69725d8a9acb073f64b3b161a79496b5538d8f010737fd29b3e8b168c402752525abdba32409d25cdecf8f4a6537695fb195692074b850180e7adb462bd66c3e5fbe992e59df008dc50f4cb935cdca9a1f05152486e33b52655eb76d4f749b2d8bea0eb130729ad496025f8d61f459a5170562dde2335155cc973ad29a074d4111dbb6a34cb787d24974dfe864783ab2987d136e86454132fd37458e61b8cf9905b92f9911b3ed4ae6dd19cde750acd6da145f956233794c28a8649b6b8a1e9258a0a1f01a6f975f4e165e534f7f06b125318d5a85a564e19ba2a97e452b869bc1ffa253a4b0ed2c6318f27)
(br 163
(pk 0 0 0x0)
(br 158
(pk 4 7 0xa75960220cbafc068f33)
(br 165
(pk 5 24 0x63eff11d47ab5462af1ccca82de9719c55ea5b27848ee5f868397c051ec5)
(br 188
(pk 6 19 0x1346fc50e4ee5018c4cc54ba979a0304d05843bd56934966b52518882070c3516f519c54be8fdd0969)
(br 194
(pk 6 27 0x3a2c936ff0783a489214636fb49752e398ed6a3b8680805c77b168f148aeacaba726a3c3456c41757eb50d3311d1e65694991774523b538af9e5f118ceee1589)
(br 182
(pk 9 34 0xe52fcc6de73b3e3c9de651ac371e90b077babc625371055dc069a1dcb0ac3a23e384d3ba0e958f40f2f8da4b478b5bb8a2fca93c0772468ca55278dc55e2318c30ecb86f978225f4da815e4c3929c1ae64f2f8b51f7713e3a8636975985462da8108596b29ab0cf260d2fcdea7d9947a26b123f896bdd3252cca55950e35926a606f8a66533c81e9c62e50292a9623aad1b23c08f40ac988e3d0234cc9e06828133578c1b2d9f479dc3be33a2fc39a6f0c0c324de8f66dc43afc5f8111cc726651898a545f9dc6b24d4c795388dca0f074a7e6f0d34732ab190c4aaacb378e6d21ab7d8c452a1c9a455cdde99b063b9986bcd55acf44787250e92aceada23a3dbf1ac0f53a79a9550d5cc0f9f1b0679151192d9a90cc4937167dfd8b6df86f88e4f4dc0edfca29810a968bf388ab27968fb52690f8a6e8f633365029779a4f223a792c5f870cf672bd92d2930125a2937d4ca1de2324e92c794d86012a1a3298b3f2f049c8f3b)
(pk 8 29 0xc62a410e64f25b079ef5d19f180f3697301851185bb3d59672cecc074e1dfdf4b12d4caf19ab9d348e9d56a5ead4de3a8ea7a497e3a231ce18c180cae2d1dd045dc610f1d5a483aab0b2ee50bf11d6dd2006d20983d4fe316a5c8e1d45f8e609a0f7c7715b3847630ec3651d5c6f59310b43712988c6b58ace032e8e8dabd7297e24a5662fed49c25e3199518b94efbd52674095e93617ab945fb186e0db949527df2b92ecc675a8ef143ad224be638f1278d04686996f2b8ea33e86660a5b04d826633aaef0319c241266099bdeb2692b5012fb14bf0d47a298c14132eace2d5e92a092c547777))))))))
(br 155
(pk 7 19 0xef96e3e1684255bc5edb8b68c3f186cc6664f5ae7c77ab86f77a991bcc6472bd6d24ed619c98df0b407e3fa67af7ead4f84defd583cae2a3599446b529813d759ba873223799891d41cca9c438eab53bfaec71fe225a892798d2772a7d21bc482dd582655645a152263662315d743b5ea7d1)
(pk 9 26 0x15d6ab193d5487c7a86d149952199d3737bbebb99804f08759b44a244e65548deca512a18dde3ac99459714c24f3d0bf222abba1da88f77e4cdee233af49fca631f0a8d0e0d32eb91694b7c943e77829d8a2ba07e1979d754d57b97becf99f8f5520d3140b6528b14424f07c34ec398a3b2fcef15027a9e48b530efe2bfef81e4dea71028d806548ce3bebf9a6298ac7df3b2d5231dc036f0c95b1df869e140a2aefa526e9315b1aaa4671dc9e2b6a4e0a6ef8ed856a1c3b5d3be062a338c4d2e51887d7ae218d11e4a6031a1da793926cd8e4b6e5119923c285b4782a18f49e72b3b5456c0c3e44042dc201a519dbb1ec834af5f97c0868da944ea07d767c962bb79a464f577cca9337d9c958e15e1d368947093d7311b1c0f6a310a9dc947901e88df17e2cba55dbb3e143e24c6614a12190d72ade9c01612527431895c27b5728b613a58ce8b6384864771197)))))))
(br 158
(br 137
(br 139
(br 106
(pk 8 25 0x18c4b6377cac665539990f94c573eebc5f5387cbc8692d464c13a41a05d5759ef1e012d2a92fa5b21bc349766096433366c4990484cb10917eec2be8132f8be2381eada09aeaabbb2dd5c962faa9152420e3af82afe1a8dbe9ce5e86da4bf4795c04758c5aa33426f47761f169ee924512e312afce728aac96bfb1b7ed25333931f6f75528dcf3edbc7df2ff2ad44ae0594f851bc487076ed44bf0de742afe078a7f40a6b65e732688993781629c4c044b1f00be7090caf74df7dabaadef094e94c8cab4908fbbe795447a449816c973c7dde8a6143c3)
(br 186
(pk 8 24 0xaebb5aa554dc3a25a5eea739dd63bdd82e9b8280b0163ad60d8e673a9dcaa3076f21b1dd62d95c96ba88e1f22a6ef9c34d4a09de338296bd6b1d262dbaf181cb40d5f89eaf6fb522d26864b8f2d526eb03a4d96d5eff59d0dd506aea26025ae91ef0e89f280f261720926e544dd61ca92f39ce4f0da32dc3d87bb20b4988cb6ad52a9d1efd6739982619cc0db52f93c60f1d10db40944ef33c5b3d8c18e9ad564d8e64debce6b0dd64f47836aa5ad51957e88a820d6ce1f2b9292c5ab539c674ddd6bb49)
(pk 9 32 0x1287433108eed49f61aeb67c025b668c4bbf03b3257ac97e3e1467529995e7690a2d5072ad19991d36fd7f2981b647da6d459338f61f6a51e661cdbcfb45c335aad83e69a224092fce82e7d91841a6f54ded6ad63b93d1ea3fa378a6a7ed4c2d7f11d6766cfb3314f94d1b1c10aede33234d39d7ac73ed05d633a8d24662d132315ab5a9ab58ee73adc04949b1e2d7cf11846cd764a12042ef536b75ac1cf6a76f64d973cf9641711be8d4d4cc8a3fd79c6fa2b56a54d8b4af2c55d0669331a73cc4b1ea96b6b39c94774583668373e1d515dad71e43c9bb92d41ad9055d8ae8f0e661eed657ad48cb5491bc490d2b2944141d16cc9f4bb3b8e5d42bf3c0afe2309458f9ad5147bec669aab415ef1ec1ccc9ce4a7db1f18de1ab1a8c1176de1a1f20c2b4fba393)))
(br 135
(br 166
(pk 8 32 0x1d9ad4abeaf24de74471e40f228995cac5764d36a9d3728d7928f5266ce6f717c46148875db68d4f713eac3baa0d40e2983df06b0c5f3bfbf5d96c6f77ec81d64a381e7b8d5700f5603cecd4dcaeb38ca35908e6937bec6861315c7cab379f6bb37e2dab695cebaa3e7ef9d5d49add20cf621302a8eb22beb6aee9cefeb8f9cab04fdea12f469df7d871f62377c363eceff4820e4fb5)
(br 111
(pk 8 20 0x2c4baa75c95c1716c3eef8374aec5d535fcdfb4aed468b0e34c1078cd4cc92d5687cae7e7c659175a6ec5d82412d8c446bf9778ca7ff0ba4946d6737c1695ad4e4b57a841c3ebb2bd59ff862f92460c2ff1d328e0794d6a9dedfaaccf451467e7feecef11cada4bb3863343a6b559e2329d3d567ff1887ff0fd2cbe0e4f0798c869effb3e0b8de46af5cb525b1bdff25ac836d6916ab1fe47120953976cf0eaa6090b94fb68df567ff1ac8d41aaae09d)
(pk 9 25 0x72a6fb5a7585491b25bf1fe6ffbe11be721c9e9fa03ffe099471257cafa73e8e7f7d7267ad497a4154e30b41a9869efabc9fef519f6b52587127bf0966af4a3f7d4e4b04c1e0e32f21be51c4716d4e6505d62d72988dbf0a735a54704c7ca1f5785ecd1da859f25abe0d59d7736e017e9ffc68334ee63087f7dd5518ee77c3d900b46de0e739f6c709328be468651f547fc5dfa9be3f861fa5a0af4259f39c95467dc9841c33781eec3f2fa9b555951b1992a34f15dce39fac6fc713d2f7c2d9dcd251c6d0710ead7cab1e98be1b3be2105beadcb3eeb3fe247f9d75e435e8ff73b5a14ef5720bac4fb4f3aaef8fb55231f3d19cf932eaff887bfc60d8c40ae76b9bf5f15ece0927abd9e14d7e08d669d0ebd2ea91842b111cccbfb5d8ec5242cbd930ee4a261fd485593c46de0b838e72fab927ff3fe37b7e9f464d378eed2aa742ac4635216eb1d838a5267567821dc61f8b)))
(br 155
(pk 9 32 0x4d00b3caced73bceacb781faa9be5e4ba07679df5eb1c8b6e6b428474ec3cefb7eaa2926c4c9a170df34ae55875ba9c7fe915c549df554a025bcbcd9c3d37557ab539da9229df9a7db1da64c25d29304cff8d49e752ad26b527bacbcabdd50de3abab5eeb1ec7dab87df56e4aa6acb7bd04d6b354e759bcfed54f7d2dd8ae27b4995cf75b78ce935de7c2bb49767567e6836c75b93dd65537e4837b95725fbb22ace02c67ada4b12bed9f7584fef9792bbac6ad4826b5a301326ea914fb4d39cea9c9ed681a9eeedd65751988a66975b9f76b38ce77f24ab86b91a6ee4dd561e4da306aca3ab3e5d88d9202c13259350bbefdbefc8595cca4a0bae56a12338fd0dd5556a7dcea956df42027464b1d9564bbb1f1a56ebebb51aac0f0ef29aadbcefddad52ed0c1e6fd3514ea261d03e96a3df9f651dda4ca7af0eb7e0f1992fa28be7b04a6a9ba1096bea13c81f5fab1bd4eb57fe5de90e49b5a7da263f77d47646b6ac4dab072f21e9b946a651bd57672f436898a5a60b3)
(br 163
(pk 8 23 0x17aa3ef9bc5a56d3f932fc58367dd5479cf665549267b2e5f6a175871464cdeabd49df9a232ac5fc0fe7ab589d6f1c98deca550bb5ca66901b2899e63e55afc3d973e6e7b4956ae11c7cfbbb037e6fac5a567be2e6c402e4cb11087c26799bc8e19645903df2ec7c37ccf17752cfa26b74d05d56f78f6234153b5a5b37e639d42e47d657ab299329566b414f77a77846349a527bc7c4758835ee1f3bb26cebea9ee51eb7bcdec9b860f9fe590bf57af13e6843dbcb234eadd9ff0fdf1a4ea1f3f0ea53975ad5944dae823b5b4ef69219fe29338de69a20e3f5e8e6dfaac0f345ab2af0fc989)
(br 194
(pk 4 7 0x1655cbf3fe24ba02ab5a87)
(br 202
(pk 7 27 0xbd4a3f4333d6b77d26662d6deeabbe936daaf25ae8aaae1dd21da22fec43542256af335a0b6bf561d5d330d51589f3b4ad60a2633bf832b7ea72a9d04c76575aa844a9874bf1da181eb57b82a3de7ae419b8087526650eeb81effafe0a89a2d4245692aa6ef3013ec2ea3)
(pk 9 31 0xb604172fdfd97756d68ffd9a32cbfecf51035bb51bfeb75aaa205d46cf4f3fe210cfbb078bf821f97294bb3ec1d6f3debb7a77aea65ef97b1e59c915cc9bd06e6b522f52e7cba8e8f25d7292ff209483577a3c2a688c65d5dde9cd51e1a36af38bb6b03c8a0db9546b6d58b7c56d3b6b3f12ddebb1736abcd55381eab8b72a3c343fc656d648b1d47d118ead1f044173566877b79fe2ebece7842bb7fcfb5fd34a7df930eccaf59dae0ec537368ad61a6a5061d2629e882e519a0aba81e4cf9cbe86de3a6b111eacb93b9727f8aeb99bfbe03e9415894ddfff876860b8eab967d345f931f886bea777d733bebf696f3bf7637e3916940ea233ec7516f5c8a5ca35156de07ac6ec629e19c3db78f064b69791d54eb121693ab2f8fc1c94ae54ea41dc58e99bc1fac435f75977a9511debc8b638eeaa77d17ff3a0a9108ced69f3a18f60f643d9462c7303c7905e4a9ab538a41d2c5e9d258ce39a9d7f691d95356c9b61e82c058ea29aa474d373be6f66c530479c8375896d77c8e03cfa9bd016aa4aa15a5f8e99075645b78edef19dd7ad1feffacff6242fcf7572aa8434772e4791e706c7b29d39464c48fd8eeb79b25cf3ed47d5)))))))
(br 132
(br 155
(pk 9 34 0x2a41fad54dc8a75f565ae1716ae54e0ef739cca4ab7149562f8773e878ead6e2d28eaf06c1316cab4b7fdbd93651ea4cf9e967b25ec1396d2937e9406aa1aea2925bd01651dff2b6b2b3a56abb303a09ce95bad02e37eb749467f8c987d507a22a1e904c96de25631eb4ad65e40d47264999c1d0858dbc2da9a031e71d41b16dd511c4549a8ccd5df60845eefcde7d87dd1bbd9806ca28f7e0ac9257fc7e3b34dff55ae7383bd586339d5d21cd43aae6070ccacfc998526572f2af5183a69ce3998d99e9f71c0356eec3f0fcabdfa6effa0b7894f43fc0ce719dd5a13521375a0ecd3749927ff0f3ae55c10515c0b2ed2937f1c86ca55e1596f2bcbd3357c332b26cfc1aa4ce716c745e7a5e9fe69ea8907e2fa180d65bc6fa737f340ba51d32b62db3754b3265d9e9bf1263d49745e81e0ecd35d514a4ccfab6bb1d371f0d20a03d6ace0e3fb9035df88d3733d6739dd51f1e90b03ecef46f75619a5bf418b06336163a33867ab53)
(br 115
(pk 8 27 0x498bce71e75e94d4e3a9b92d04459f7fc7e4a232799906d4868cf17d450fe8bc2f77f44897ba9256117594615d97fe8f37251b398e7f9a91a279cef75cc59167d3931fc130957469c5bd1d72ec47ff3eaed4c33746ad1b2f92d677fc35fdb0876f05dd1fb569b8a55e0b92c1ca7738f5ff1f8692d0842cf5422bc3ea9ae3f2e42ed388838ea4ad4a0899611dd68bdaedecdb26c87d55d6c61ab5e963d52542cab2799c30b7869ce4ab107b93fc756f593655beeb52b43d37831bcea2dac485dd877fd2597c2ebf172dea12799d924dff1f)
(pk 9 34 0x1082f267408469740f64d8568c19991fe6788e451debf7f6ea8961999997f67d97ed6b9a81e4377baaaa4df8151a6dd94c3e23f1aac9e669a860a331d3ee2ca38f21c46445a2b8779731d3257e0e7353ec75bb26e0877e2f6f2e614cc9367c32e719bf2322d6aa951d11260e44cd460107188b653bb652e674c03c9974465322ad8fdae0e88e1ae4b90fff0e9988e9c1bfbd084464c5ab5e7dbe9bfed7a2571de6224eec625df71df3473c68ab4f2ef2e87bef8e1f9c5daf778ef3d17871d32e5a47ad756c6f6615e7ab7c527db520986e316b699ab93188429a2d9f8b13d28e1431ed63ac9b283b37052386d6a8fe83afb44bce7e2367dff1dd343e0fbffe6668f0d379562f0b977ad51e1049978a4156ec64f331fb5d43565f8782127f44a4414933147dc8a3225fbcc7c8f5b86b494dae2112a3d8c1e195e932a44a87d56397384ea847cccc05addff3cfe96c1df47721b10f0a9b55233a3cdf9137e1d8e7d868bfd4a0994bc24d287edf92c43d9b6da42d7afa677b1cbe2da9f148ff4794d76d68d2fccc42c265073a24eec378703d195cba025fcfa486cfb96150b1c9eb7538e85e22ce8d9)))
(br 157
(br 106
(pk 9 31 0x2983f48558796a71dac8ac455d5fd62bb0f92ce704de603226cc042b4a1da3126dc3a72e3016eb5e753addeee7a8c68451d67e1be98c698d992e7ea7552b706d46ae36d499cf1dbb1da0b862b51aea5e255d890cd47013dd24aa1be89b187de6b38e1d26db8cd2e949aabcba69aa35fd5ebb0acec4c99413491544bbb0ed932e38bbaf1201179246b64b7bc46bf8f98e2f7cebe29f1f248264997c7629899b6a26867ce6557f98582690bec7de924f2ca7ce8498fb3248483602d9bbf9cf56ccc94c3811c69f6c62d86f954de5dc3fa825d9d29ebcbb44d9976fba4297bc39620ef9cbba30691d1194f72357aed46178f8cb7f2ed9906c71aa2915849930d5fe4738d509d8976022f69076b62603fb1f7bb074857f20d131d37bc46a657ac57653e5fe14aec5f591780b1fb836692351a9cbb3dc057642cad34464509518699d8838565db7eb4d37f05bbb5302c58a8deeca530744c89dda18a5d57de1)
(br 90
(pk 8 29 0x1258e2096ebe92de4bf29674a432511c8a15a34909d893462298edf6a695ad107ed2058b702c68eb52af58a4224cb348901bccac8ba203595d839bca6ba97497bd9b86acb0ea517562cc6533019cebd70b1bc3b2e960dcf9976a65988ca929a018a629a2f18df4dd621d4a6997128115c6806d5e67e0aedeb518824e5e38665819f68f3c955b16b373ed5e32daa2b69232988df34971cc734862deb23aab44c9ef96058059f8ac4dc8f31a032522c57cb0d7b8be49d2f33f0bcc42ba4ab665da85cf9e34765d5ad10e785d62356ecfaea314d57925071c032b18ebb86691a2b12212d6970bc020f8d996e62f321e3ad43f4a7bcdc0349091f)
(br 194
(pk 7 22 0x24a5c1cbad77bb52331b6aa68661c2fb2b515813086d19819f96c5db79fe250d75ac975210a92d88d62d71fab624acad71c9e2b6b9f98de61633f4d25072b6494bc3004898700c5a425c96c8a3f66296da738cc6a1aa87e61f3ea8a6f35957afe5d076a5f66e2e79ec96b42169964d8ff589061f8bcc365f4e737fb5a9bd1b1f2c3ddbd989)
(pk 9 32 0xee9b17bc2ba35097ade37e33ee58ed8ea2b534c316aa8def1dfaa0365b25ee6fb9802a215aa148452536943b965b243986693c4a7d63b55980ba9f5fd136db3720d6a5e5ac119b1e13acfbed1acbfdcbfc2da264834d14aec3ab767728994ccc93d0c5b6941972ce2e99d2e8dabb20ee4475bad53322d8a4a6bfa2682d29209b9db98b1db6d484529a4f20c4d8e2dafed253333ad2dcf3d23ba9f20d8e9a58d13a65d88e3ce192998df2e3382eb33f11d6aaed26e49acc935e78e4add6a095201c9599bfd6a15a0872d2120ee592e5148b68999963a1a88694da554bbeb2b629e5c5e2f7feb4be5669d72526f16b13cfaa45daa45aa809164982696b9868e267297c04cc937f003fa5ca4bec9e668b32e5c7eeb17985a6a9972d6916067619e29518bd6a9549fad754d306d42b0b694da92facebd416664832a9a6e6196b448c5ce965a2d85d6af074358879df5d56117aec1d0e884674d27e1d3389))))
(br 117
(pk 9 28 0x8c663d5711d76f7868f2c6c747b5d4f72bd016fd1337f167d291e496b129c2e09336573cbd3382726c51df4ec758ce2497d55dd114516296922dd7ad37e15fdb52669ba0a9f2f81e3c92c3e243826ade241c3e7f9f61dc5f1fb207a3251aefab27db947b4e02a301a3c1cac0b8be89af40756035826fab1522fde97b136da3b7547fa9c336f75a982e0a77fa48c4d5315dc8cc255eb7a795e4a032d4dce767cae338fcafeb2cfb9a912eaa5934cd72d2f75d8ac264fc244bd64dc5332ca2e77ecf9d66514b9eb95db7efeca78a9a338ff69754384b5d914baab5fd65f406cdd539c7ad74d758fa4863ad4aebf248de4ba58a5e48dd67d6519ca3249f6238edee42c5482ebfea4d6a8e264dea893ca33535d8a32fc1b1208673ec956bb1c634beafb5251c96455b999d70496ece2c821c259dcfade5624bea08a5135394c1cccae6d2b137e77b27d072fc465355badae8b1f97)
(br 194
(pk 6 19 0xc6031892be97929ae2446eaafd6abaa9c1d1edf8b60265a3f09a9578bd37cc9624e680dee9725785826656a4254f8c5cf434933)
(br 87
(pk 8 43 0x3ef483acb1494255602b7538bcbbecb0d4472a98b0c10aaf480fb711a48bb3168ca3adcad96eaa9334226d274cc2cad83caa536162906d9b2ab6d5dad52b6bd628bc149a95cbff4ca9b82e1a4a67a5cbf2eabd654eb7c65d97e7ce0bb5a12035953a5d5e02131f61dd5ea517aedfb08346243094ffbe07a26bfac99e5d5397ec6d2b5178690e5dad3798a0eca07b721c59c2c253fd49dfafd72af09060bdf67721a2c487b1e02118195998212208556faeff98f9c46b99de4b6fccd46c2eaa9d65fdd101a8bda58a022fc334b2ccca8d8bca0172dabf56493127dab45eb8bfe6b753b09988d883f08872b72add56f3512b62309b9)
(br 210
(pk 6 22 0x24d97ef59d7514aed1e1cade6c56929844e9927456e2318c8bcd8afecbf1d367d84654a3b3a2b8e8e989b9169c72e07ab11b7daa95b09)
(br 119
(pk 5 13 0xa3ab65dd8380b2df656654309332531d0af5af3)
(pk 9 32 0x6aecbff466524ae8f11b9a4b052b8ad1e4607506d6797d258295d1e2117d472198993a90ea545eb8930d4597fae2423a7072a4afa264f15ac5372fc17c76b25af3a09476a4ae24da82a3c41494aa71bda98bd7ab24f7e1df2ac3536b94a665c4c0bf3d7f0edd83512925fa2f5c14a34a2f6304a580a3c35a4385ffd9de2fa2d0dd56a526230e893a5f46227d7b52de45b9514d48c4ac2f3b838b625df8250c3bb52bb52188d16b93d577d7e15bbe8b0bfed881f165c4787b277c5ffbe64bb31f57ecb2a92fad6303be914ac63933d010922103268d08a5fade8c05a50cbdbb6f10c8c5289aeda92fc1d9900ec81e3c1be60d1dd10bf0c24b4c39739f351e329272c5f7ce158a6928f66c3851e5c351ef314b324b8ebccbdfa43eab9e4d43cb0747f2889a5af28d351e8693578163ed5ac7a20bf9ea21aa33d0392427df053d7a5e083e596b69a21913a03115994faa8f4d32342da4be97f65f83b6e0aa717a6b4ae8a382de4144caa0b8392ffd97ecc887266f05c7a9ad25f99f9816e593c171ecb838a51e9af3d71aebfbb0741d056786a72a9992fcdefee892676c716fb)))))))))
(br 166
(br 137
(br 153
(pk 9 31 0x8b15bb590fa363d86ef75d45a3b5a828cf48de707b6af5fe7f55bec77122f52b23795259296faad8ebbb59bf2ae2ceae4522f97639fab320ca73b8cb8b2efd41d7901d9bab0844744053bf54070abb1dc76b3df0397911a8e916a0abd2d7d452b58dfa5761b8f61caba25ada7aa2334f7c4f8e65aaf9167adaa59a45897d53544464d0bdfca13beef28a7b1c6feb1be0b3aa755587cab290296213119f9c7fab6ad7ea69238e217bf81ecfd1204f183a9a237554ef53df4476b503c145ab9f10ac5db8c9e2057f6338ee7ad94acb3d63cb2967a96aece2f547c58d6a57ab275247e91deef8166b4cc5ba5efb2dc2c1b91f64995fc0a078b19d9f5e4f5648bb6f1df1fc4bc9f627e8894ae0fd62b8959b8a3c5b75496a21701d2b1b9c37b8ddabddf3bf1c45ddb1bbebfdac3abb1e5fd8ce0ba786fe896945ebeed2c703b4ab9a6d6691f253312c58de710a33e89dc0b7f122532fbe07df93c045a3a6b9956687d8286a4b2366c830f9760fdf6a40597f45b523384a795f449b927ab9c9a93651eb639d91)
(br 161
(br 139
(pk 9 25 0xdfd93884786b5bb2ee8cbbd7154ad6ae0b4857f28c2e3b5df7c96b737fb0f7f6b56e80a2c171d4ef84b88f68b37b523ad5962d4a2c2726c0d47d5b75764b1e4cc46efd19dfb26495f6e58f121370c96149dbeaea3c84e8a1491b74ab02b3ea5182dd7f7c6f9b2f9569b8aa0b758dae433c8c9f5b264f7c648db7c756bc2b46172c93be93e0c199e3be6c130df1cd8d6a33ecb74460b8d65f15b93d42a7bda9461c75279ee341bd5ab2df3c95f7241358ff2d5eb625bfdf3be4f7a869bd6f892df47b5c24627ab30d2e43ad5da972ab2a41702e04fbe3b9bf278fbc0d06aee184f7c6277d350516f76b4dfc4ef92c248c127187fd81c6e1dcce71437bc4ce49c42e0db5d208bdfadcfed79ab37e4637c1b515189078bbe3ec5e7ceb5b27b9562fbcef56b9bc0ea50f1bcaadda91eff11892d4ab12ef8dcdffd1bfab11993374784c3eb)
(pk 9 27 0xff57518aac6b5c968b118a97a9f6ec6b2fc35799a8c7c4ea85c1b76f5259cea11adae5f2a1c7deefbd469f6dcbeaf7bfad9c4825f7adb305cbc834e1b49f5a8b520fa999a9434d4f5092c388c0a7d6bd6f9ef23fa5a88cbc29d221bdd4fd50b8faae7d9a1aa7378e7df2f95e53b9a95e7350e39a978a95f136b355577602f4e05f5c52f51835aaea53daa4b2fa099e4f80efbef1ad76f52d7481e84cb6977ca92cbf79c494da9c79010497b2456c8753b0fa775585edfeb4ab6f35a1cdd6b44629f5154fdfecfa6a722839ee7f9efcf0d11cbe3b85a5f0dcbfbe5789feeea89f155a97e689798f2c9eb2ec6646b1b496297f610a2d564ddf6df12eecfbea39c3509eaefaac6998ab2ad69355cd7a5569014131009775617077f1754d282e6a8dddaacd694af5df7bc8d56a9c03649c27a3))
(br 163
(br 175
(pk 8 33 0x15e194c2107dba532ba8f229009c5d5c92b80c35ad9f168f8cefeec41b2e4f63689f4e130277f055863eef95d7f732d6813a321fa8f522f33b0268764a33cd647c163c5be16fa6f0cadb96133992719cfb09d3cef9ed09b299b111017582b5aa37ae323edc1fa126e5badf0a3a0feb8f6b22453798f60ab777cbc4ad4bb52dfee2bd47a8deac9758ed4250a6e26ac3fc859dfbd1b4a60b875442fbf0d7b56bfb5a53c915593ae13c7a9c1fb723cb127e251f596448d0a4796edd8b97327d8daf799edf8688a520a07972173abfd962b937db94fad0847327909eec9097e9)
(br 105
(pk 8 24 0x2acc6179496f85ef8fb908a925efeea9d50bb49ef1f37f8bfde8bc8c5e88eac05b4a3c3e1d3fd6453b685e129a763cc351eb24e021398e68afdf5e779868ae051f6f8ae123b33c0fb58ab0a05eade92e558d1a8158fd473274183ab1d4b82e1ab595d5b4f9ca6477204a5fbe3a88e295be3cab682e1a575ade67549c5e77e3c667249bb7f57760bec9923e0122b111aac0f050c57397004bc14b401979a4bc6cb7ebc9a3169453be9a74974dcab23bbf7f3be76f33bf1ea381f05b107c156421d72990d5ac67b1016368f2b2ba916e40a0479f54c6b5f7c8a53dd2b6aea5e8f049d81b8517b24a4efdfc589cd09b0111188bdee530d64fa80d13d8f7c8e754270a3c8ff380e35d4de3aaff2e12014782e5fef2e5df3d962ef842296fca6f356488e579ec177f77613)
(pk 8 35 0x77cdd1d538c447e28f3ac1adcbaca9d753bc137a41bccef9dc6f28669063baeaf311fe647ffaad6576905c144ad51fac8e80bcc831d43518bac775be9bb521f2ba9ddf07e149f887e277d8ef9fe30464ddd0b6742b4a6e02a72f718c4174f13f1d1f723d78912ac3e2e4a6d753b74247fd4680db205222163a24a772b5db92f7f1d60904d0fa8eac711da979dcb251ebf9d8099af551b6b69b824a42969bb3ec12475d58c9a53873f55daacbd02b79187e3e0fe94f35a7731bd7be6b4c43f5701483f534f7c4956ef8ee5719deb962adbf1e5c4f22632aca562a705d76f35b8d1ea3463f597188295d962211eb028905cf53b0cf8f645187ec82c7efc2355835bf64fa85a24473be12764b87f1cf555c16e213b8c78761334172f)))
(br 165
(pk 9 27 0xe2bc880ef9c059c2c216657c78fd8fdf18821970d5d424960925d23cc425e1784c51978cd4452e13cf7101c4e5826e6072a15310943b8828d47c6f0497ccc758cc61d6e3f4b9bf072b5e1a0ee66456e1aba93807cee42b979921f2b9de3166189692aad1985ca90132dad7075d8a4356a9540588e3dc1cbfbe2a69b109f74fb22111d5224ebb0d47e7c74152dd589f6cb22b54aaab51e3a0e64edf8ab7593df1f85039996f85a0e5fdf758ce26198c1d8f911f38921884273a67d8e9b6978a44797d188ffd90c86a7070c49c74dcf1f17e8cd32eaefc635485a187f364bb5a5279de83e77a90348a850c2914c97327be47f5b1f38f979f6af08dc975cd9751fa508929d1df238908ac475e66f6b852ec0deb7f6476b572af2512bed62a39762dac4f9ccc3e029badca3ee85b8fdcbfb57842f0b3ed925366dd612bb6b8e871878fb25ad3ec058363bc2b74a605088fd8816ec220274178db70a576e2cd94d626bdbc127f5)
(pk 9 27 0x25cb111956231aa9ddf8b2f9cc8878ee11edbea0dc5d42893b3a1d0787e12091a80951bd46ab238be5e1da2c5e4477a6929cc20cbaf8162d1e2fd7089c65ed4df94e24a397d9f9b95e160fd47482243ba911646691697cd94ebedb4f23888413df479df6f7f65eeda3b0ef73be55cbe33d41cefe6d56012331c1f6d0be6ef7112089660468c040f710926d5839d0b89aab3ccab6b191fea0799827be0e7618975190b25ac60a6e12152303bd4e6534bea32f2f7bef7436da0b8d0f97a8b0697a2ff51d2f53cd702eacbbc2da5d62f4c2e5dd68f4351c58cbf136d4dc136eace0788c6b6b947026c7547bada9a325d0c2e6da3e1547af4234e3ad6baa2f0103dfd9f7f8b06b3b49f68b10f07c858bc0f10f45884a60bb8ac4381a82950fbe2f609bdd6b1716a40f0fbbec69b81d68dc417664efd39bfd6286eab0f4dd750f9b27)))))
(br 132
(br 161
(br 115
(br 50
(pk 6 26 0xc76f3bc9eaf1dc833e766c21485a5fd9980b61e23ac46b07430badfdf2e4ba62578dcbd339df2a4efd9)
(pk 9 32 0x1984beff3c77eab5aab56b178aa9c5a57f7deef06738c6e619e8489bdf9dfaa587833b5ab5a1f55df55266ae3df1d0dbcd69bf08c7ef9b068b189df67aacb9e6ceff3d75b38b1d4ec231bb179338fa657d0f10b72b7aa7117f1e26c6f33e19df37a79142db1c1b1693c6773d9b82cea9e9ad5c93c4f312e6ccb0f44da8467ba810eeac5bf32878aa9d62236b8f4d83bb3bf9b0b775db428990de7bf85abcf0bed36b661602c2b474d2158d5887b9ed327ce2dbaa663b906cda19d4ea8dcc2f733c2355af8a92cb9dd54283a931cf76f53bb46b973dad4f15d58e418b593631eadbc37eb53cea8ad2edbab1132c9b432d852eaaf16cce37b74ea05cd99de877f88a6656a8575fa619cea5ce4d9145fef0471d4ef78568b6cd86ed2af73c73eefbe55ea43bef3a84554efa0abab1f88e357fd9f5dab973c831dccc43c3766d2b5a93a8865b842d8a96117f8abd042115c7bd50dc2db36af0853c87a92317ae853214ccb926d7fbce3df25feb5aec3bee74b0aea1ce218b52d22f61efed5ec70dfaa436f1d6c80dfbed6a86bc5ed49c62ceae13bfef3be02eb4eae6c97fbdfc49e3dab5ad87af4d69d50b))
(br 105
(pk 9 26 0x32da3d2f9d5179efdd97243c5f5d33da95acf9c55a16d21e7b93eda93787f9d57ac3c38b9aafaa113772456b1bc9c83ef9f39375cd4af87f8f7fb08c1e354664efa3d8e3aa26d7ad4dc90bb20ff217df665daac7f978859935785161ce6f3fcefb0ac8f5e0dae2f20d0587aafaac9216d49726744da2c4277f4c809f6034d5ee3bc9f18ad559cef873beba9a678bcefc16990efea939bd87b52668be2613beef33cc9611d438dff6b61eb1aa11bada26d64217df5d8eab2fec9ce7cad3eceaaec1dcf1d584d3a9378ce8bb908aecff15d981639f721ef7ce73790b6a4eade9578504cd179361dfef0ad6ea42df8ff2ac42eaae462413beabbb0a13b7e132acbac6f780a2c9f2af5c9baf8752f978ab08724f9c7f8c572af6677d1667baaf7e3877d5e12b6956f9c77f7cbebb5d4472e7fbb10ceefb26c9d5243c44719da945bfb64e92a471d2c70f7be3aa2cde17df4ee6310ab830b7080ceac168f3aa7537853323)
(pk 8 29 0x1da8f0a2ac933029116c41f7cd4d889f6917b1c1bd73ef9e87b8ea106b1e61e115df64d9ab737798eb95d0f4ce11b2667559b2edd55e8ee2139d428f17a42f789c673fcc73123ccc5ef9f88042d3d53e716c7fb1df6f72ea7a2d7bc751dcdf7266f0b47e10a12588ad5e271c77bee7fb4586fc28f31c8bbe3d7b8f38c454ae516690309e091ecc8bbd2e73677c9a9bdccbe77c88ff39c068f188bb0542148cf78ff4793c1542a31d5cf6145b2438e6a77f85abc797bb6d13e338c45e15afa0ab9dd8ef5d077bb02cfefaa3d26e66afed4856264873e71de63c7fbc3d07cd8215cfbf56173ef8ffe20345943da73b08b98ff69925b52b5755be5e4059ce311c1f6acb0f1508f63da92addf66c3d463a93d0b)))
(br 182
(pk 7 34 0xd2179ab4d10896ceadbe165324503c2312df887a9d5e0a2dbfb5dc135cdd97685847075a08cbcb7fad385a0b2160db26dcf19c376480b132c2d4bde4e2d073482709871f66c6642ef307cacc247d5e343)
(br 143
(pk 8 21 0x1df2e5f78a3fbea127868993bf0c217df0f9beac670e0fefc0b462517aac4f0a2a4211ef87f4477a1d4ef2d03b88b41316d6ed2231fe1f0b93776e115e5d1f20b08845e02e4f1f860a91fef992178fa530f5c9f66648fef8e682532f6dc170e1f66fdd573fbf722fd277cefae7882edf96c37e210d6ed182eb169016efe6ec97ab903f64fb0e2db5a592f1d5867d8507c420fe9389ac86e2a30b90eaf523b7883f1edf8a82ea317aac9e2d431dffaaf0a02c334a30368f08eabfc0535ae51aea8f3351d55fed3da4d4aab41178f3fa2f47a092e199b5587bb)
(br 173
(pk 7 25 0x3bf92dffd2581e3caec72e6f4cc865738588f1218d35a0eb23f9c5709c40e563e11559de2f05c34cc3ea307d490f0888fd9b6947b2456339f6e261ea847be05feb1ec9df2b8ab5cf4649995fdedfd582f98a319f7fe8ad6b690d55afa091e47a091fbf27d78b67d95d8ec261d48a8cf7719aeeab0fbbe35372ab2647e6a4a9c2d85751e86a9c5e86945f19b0d59d)
(pk 9 24 0xb2234307c9a5fed1222860266f347b1c0bf6e40fddc3457ed4379e141e2df8ed4b0e0fc4d84446df84959adb59da4ac738857e334ed418df0ee4f70e4d76dace2398ee1a822abb88d9b63a58460f04acf3dbfef89638bbecfb9e2a2223798fbbb9bc734b19ee44c9730c25ed798c50dd5b5be9fe15ea92585c0d563d511b7e6f73c67648be0afd5f0bb93b48ceaefcb6754a931c95af6b47986dcef86cc7177e2ae8f616fcde47f7c05920d52825772d3b48bccdfeba1a0cd2dc3984446706c54c21c8d54364a5dd88319cc7ef9f39ad2ec8d2177f8bde5d8ce1702f7a43023a80f61ed069d23c44755ada5d50e5d177ad076b974174a23cbf774682043df16d7b6456d5ba9b53b1c9436c97c3991ad6ebe07876b8ea3e3dd8455aed2c70d77c957c67028bf3786617380f4b2e83e1c9a756504312224b2152ae4a8f1d2b02e3cef44739c97bf4165d3e71ad672516d4615d9072b686b1d462b5e8f9c748eba92f)))))
(br 117
(br 143
(pk 8 22 0x1ae2ec421fdfd1816acafb523d1695a42c992bd1651d99710b05bd74651deabc3d4f16b8b5675e7c519ec788337fd23c0b1f46badeec50168f0ad79fe1c19ca3eb0fd5014d74abfd19797d8a7af35e5c8c1795887478f88f8946d2eb1528c3a2c47fd0105cae3d0d7591bdeaba235d74075d693eec93cd72d47b142ec5a52c8f556232292eea27852d4087a3f25c6b9fb92a2d731dcedcf9bcfb1f998b54e02c60a76dbe54bacb8fa76aed4781e5efe0f83b4aadef118a8547e1f91b5c67972f4541c46ab51c37d9b738f5afe7b851efd374960f9bfb297d75364f459aeaa62028395592ad1f5)
(br 161
(br 82
(pk 5 17 0x1365d5a8791abce7ba6ab5be99d7d53b6c95cef4795f7a310516854629abd2bfd)
(br 151
(pk 8 24 0x16aebd69f383642cfb1adb515ff17c42b5b682e6bbe73dfd547d59d55d93e098eb125b2ec479b0ef1745df7d6dab4797cfb6bb362116adeeb3fcea97613d6f0b638248c2dde96aab1e41758c59adf78248e38e3bbce31f720b5daa3f5ad49182ee3a4bb08e09c479412fb5d1b0dd7a79913f1645975878e623add62e797647722bc8dcfd48e376b5d26b85c09ea9feb5948527147d7b52b13edcf1febab4873dc30626c852109d8cd1e41ad40b5beea9ce8d9989937b7ee7af66be9f64f73da9295e9a939e0b7137ae6f75b83af38e7f7905a6aba9ef73da9fa6183571226893b2dd627db4d916fc49e3b8edef3ed1b39c556ff59d5095aaf4771a1575ef79f734836a4772b86bdd7a3ce8fb59ae05489af42c9a8f38ce6f5d4837bac95dd68f3df5)
(pk 8 19 0x2c8ec145cd6faeae7a2c6254477aaca3cf56a8053d0bfce0d6f83fd77a09556a2e6abe26b7ad6271eabde754cfb95be6b5de6b9e9d5d20afd60b16eb2b907c48c625d99dae5ea78155e3d2bbaeacd6816f5936b5016316fa708ed619dc47fbac966f458705bfa3fd8784233a08397bd51a2baad9855d7d3935625227cb75aaa70726d7fd1c1aaedf0d3ea9cbecc53238dcaed0575ee6ff6be91f4c3dac3dea640e52d737fad6f7d297f9f466e0d16b16e8a869576fa09f4beb745dcad75b40a7d35b976e41dfd843750836b5bfac0aaf53e1e336923fa89)))
(br 164
(pk 8 22 0x62f9c258e034d1e8adbb48b6a763828f2b81e31f5123981eb74dd8eeb1e853fbc663e2058f02958210e5b96fe8ba6b981e3d58c14db5054265cba660f163692c22ca65d51209d38ed5ec76311d1eb728e2bbb8715f7bce64fcefa6231e668be0f82f160e7aa991225ab40f9f26bbc9b91c5d3d0cc86b10aded4470bb1756db573119520b3e4db70915972e9bfb03cfb6a4ec6fe68ef1c66af58f7ded)
(pk 9 32 0x15e5c141c5b591e8b42fbedc5640407623f5b8efeb5dd65ce3a9f19db1eb597251cbe6218fd63d8e347af6a52c89a0e3bfa3f53e363ad67915ff47b4618f8a5d56c7168c7eaed982f92f37199868b57671b71dfd538392bb4625455d8c11071b747627c145b55963db772dca74156d4b97737b5d6217d43eb5890b9fa140ac797230be25ae51dbf5d998de1dfd88c3462c763172b2fec041d8f4cbaf4f9c13559b447fa97c1d64ac76b743467052297c2a07539b4464f4c7e7693e6ff03c4729aec8a0bea0276c163d2c53d6c8937ae2a5d551aac576a29ed4771ccbe21ebb6b80a08285dedc399e3c8e65ad3914bed701411bc2fa8c4d68d55a41c7336355b14bb9525de8c3695c580b9a75d58bdc12bebaa0b0f1291cb7d73de5567d43fc7c124bd52ad7d82e2ee381e3fb74b14bb959721454a8d56314b))))
(br 97
(br 177
(pk 9 27 0x16897aa5c2f55fab4a8c233b5f27bc1a3639f68bdf51a0939dc49efa575d9d32c27aa0ec8c9ea32e77f2b8e68d80cd3d596ed51d9179d7c049e738ec33d7be16c10fb0ec2ad68bf55fd462b8f1f476ff5e353da17faa08eafe77f150d1e9427cbda92e3aef87352177d424063a76dac13163989608f22d2f22e3c135ea7595aafe860e965d8ba761aabd7a2d159470745acf980985cde354670b1323a95c35fa3e8dc52e99906ea4f55ef98a92a3c09cd0506d97157a2d6aa7c63ed93be1f597d55872beec0e0588c7d8998b11f6a084fb29d977c1c77d4f33d50b3ef523dfac3ebd76baad4bbe76bec75f47b34f53ec528b00f7e5c53204ca5ea078e94711cba9700d6b2d258290981e7cec9630855639e28961f1d55872fe971a5ec10478b6a26d59bcfb8b2bc2fc52ae2d7b767d0db30c3eca4f50ec308fe9eba951d760751fb14363258bd7f75842f788cfb099eb161d7ac7f127)
(br 172
(br 176
(pk 6 24 0xbbcd590f8ea755bfc3711cbe3b838bd1e2f86f89c41e716f0d5a827d44ca2dcf1c5e6b98070de0c3703faafa643e79bcc6dfeb529911d1f2b467)
(br 153
(pk 4 8 0xaef81e3d7545a6655b08f4765d53e309)
(br 143
(pk 8 26 0x1fedb55cced2f5fc96023398aed8b09feaeb37989d79f1736b8cebc21b98cf4a37abad136bb1a3a660ddf6ef8b1ef8ce1097556eb378d69abf8c43744d9d50baf462d5da9df233be3f0c0aaf2acce1f9710ccd5df2ebb44fb080c770af306e306adf79abc38868584c86a603efebb06d532f47fd05cc2bce1bd7e89f258ee8f5185f6a4a0203efea72d0c23eeb06e02cfb44df7c2a6e8f3e703f621c962381feb3ec2ea702ea6013583e86b388442c0b8161b3e975a8694c06e4fb378ce5b3093d0eeec81f0e07b929f1aec0bda5e56474ebf506e621d4b99a03333786e1d4fb1e4265fca9df2f3aa058eaec217ac32eab579aed4eef92c048c1f8b06f1e23f1)
(pk 8 28 0x3e97c25727aad8c6d15e0fc5e6a2656b2eaefbee78ce15c3afe761cc481ee403f0d92c88e5d5db9e338c44651c5e5b308af04ef5d69b8d763bf84477bcbb5362978ce1ceae183751c796f85b855e9ae24d1267ebf496711d849899a89f16c5ef711c3473588262a4b1ad4f7f15e62c2bb5d4b8ae1d72b20933f69da2f4a23c5fea0e1f61594b8ceb90103d0d8ed41d83ecd5ff5da2e989d76be623d87b4ab2eac58abe11dda6e9726e36fd43075cac9d2fe2d57a7df685f2e2d1dd18cebb2ffea3338a9b81e02c6b98b))))
(br 185
(pk 7 34 0xb15586eeb478f25f3ed568e65d2587d7a3aa711afe3167c06e9a9e5f55acf80ce71d153ee2c7df1478f7b4bbf7c1bf545a32fd61852c7f41ef6dd8ecbf946ed8b77e5c3362742dc7b4ba868f755762977d8ac704554792efa1ba182e53415fcdb6c5f67bdaa26f492e56710dc131cc46cb15aeec55dae42bf5122f3ed9)
(pk 9 29 0x972f7692abddf5caee21cbbd5df5dc1087bf8bbfa520730cbafebbe90382e825ff8bcd72c6295dc5fef12c110d19eb77623cbc9f2ee26c4a173522436849d5396a1fb42f07092b05d4b7f7d86e558ecbfc1664bf9ea948c8f0eefe75021bb44d8a44a9701ab1d8e61be2856b505ebc27ad7b50c24bbe225bd6c5686027adcbac5841eacf543c52a4b503f36b90088582383d7ae793fb4bb3a3984a1e6e027da0fa9da7505c1d2a6fe768df05a91d2ff2e5539226f9b05c1d765af692c3742c51d9bb90bb5f9f038bcb4af5be0f1932e8d8eee7b5276de81cb47a02dfd9f6b93ad1938be07a37a9f6863b2aefeb9eb071270de9cba2f1ea5ebfda3b01158f8f7fabad1e7a896b7c8a4eafed1b404563be62eee52e5f5d6c3744d82e23014115e9024b9c34eab331482e3b011e8a8e83ddc398ccded48cec975b378a822e9597cab2f53b88e82e3b0fe38b))))
(br 102
(br 177
(pk 9 31 0xabf93ca63ab7f32c9fea6ffcc96258255043da1dafe13233d62cf58f23c3a891ea364fa11bfa3dda970be6de850ea7b4475d545b2deaeb2f21e95b522d3b6bca21d2e8f37eb2b74d47bb529db044210f11a2d0452a3efa32cafe030d017b4468f11c5e9a7ced488bbdbfbaa294aa23a9392f8e0472f764b5fc3feca5697611d676d4aa289b05f48143b37f7b7f0bec8dffadb96e1cf58b05e8b10ac5a905d2fda5ff1cf5a2c2c0e0511d784716c779a3dda01efe94471782be8ead493aeb6b295a13f44274d59c7339c9e09ac8da3ab1c560efaa376cc86f9b83da2578976e271f71d816fe3a71ed5ead6f784f0a1c3d2b4b868bfe5a5d76b22913ed215b4854a5ba5d7f5f2ca680b252f06e3f7cd4bd42334356b02853dffa821ddfc270e073a7ce8f1d427eb09c1d1e941d4bdf4ac7adfe5c08d6a8522bd075ac74232741710ac685f2e510bfbcf528be9472705c56972fe925cea938dfea8277cad6494ef9d82e54a2e1857acb33bf06da56ee2d4a897c1745e3)
(br 187
(br 105
(pk 8 25 0x3aa510a4b3bfee2e5a9c24fa092e74629a7548896ccfa2d273bec7bf9cf79fa9127efb52532fae61be4555afa3a7dc213f2ef31bf1ccc76b35e630e27a6ef8092c43d35760b8a572c60e94ea84f37ac29075fc9b97f1768842140fe6ef20cb882bfbbd2cfaa603dfcdad9d11c3be0928699bcc4edd12c734d250e3a537dfa6053a9442e06afe39a0cbbcc1c1b447417c67f9cbfde04e67aadea9f38c53562c6ada0e61f5a22f298cbeabd4012308534733062f5fd8cf9ca6f3fa8251666da94f526dc86e4ac273808bc752f83cbe9256ae6efbd477b79a96354270b85b966598817bfaeb689b2e7c4f39a5da51eba59839fd7aaec7504c1d065c765485d5dd18b)
(br 106
(pk 7 21 0x1e86e5f713d24da097c75791794a0181d2f6b9e517381dbcf737cd0d34a6beb9e2f2b979663b4141ebec965471c0aed63acf981bd1536078e97dbf1dcef639bcccd699ac876586a8c0b15e1c9cc64ac79709e9e31ea68692d4d974e344e3da05632731dfc25857b8ef5e10f2ebcc39458f763efb9bf492e1)
(pk 9 30 0x7566b2d77258380d44cc9749b38952babb5b9f38d4d9bd11cb25a1371cb9395ede8b01576311be8d189dc442715125fee90f7aced510efef8e2f44e1a22a6ce75ba2c5abf8bcaeed9775fa9dab2017bfae5c56e21691d5bc058c39b18389d16edf72e5859da1ff65992c8eb0a6f546f821137bb6ee940840dcf5e8b60d9f38f7a33fc623d526cee511a7a97ae67a952c73b3b43d79e3afd075b95e95162372bf84bea611b7abba898e664a2fb225fe276640a0edde25fd64b49aed0d3b02818f79a5e584bdaf17df39bc8d51ad668f5a147845a0f65349aa08eb4bb4cc03272fa2c5efa3b7af986e1d055fc57148da09b7e65e1179dae71698ebe66052717c1f2e822eb5acb335fe89a546ee25fdc8e35ae376639adc2b75e8be5ca2447505771b6f1bfbada905dbc0edfc5f2f464d5780deec70bfb57276f323)))
(br 105
(pk 7 22 0x55977a6e098ac1c34bf85cdd03f58cf9d215c8264b110716d7cb554cfb764bb1dcc6b14811eedfd64bc5ff744facbd6d8efecf9c52f7d885be10bd77575b44d8c4964e95a2f05c56295de917d62b2b91bddf178ea035d31dc1a2cf549b18a68efaf2581516b2bb755372245b3a214efcbd8255)
(pk 9 26 0x3ccbfcb9ad28e5d770bfc7526a05aedda28b8a6f55a43ab454d856b6b67f85b4b1df897d4e9a0ebb5520db5a69b9935759bdcf1d4b88fb401f55c5ad4dda71dc84676638deed138f52ed25e4cca6b0f1525ceb7886ea31d8bfcf3489ec962bb0e0f4d7ae7bcddaa339c5dc70d7b9f65c9aa7bddf57be754755fea35d9465e1184d7725dd5bf813f5546148abb92ee45a2f9d86f7859adf7798675904df11880bded185bcf3be0b9dd13b5ef691799b5a8f2bfbeb3aedd61c4216718696c132f49c5ebf83bded223f51de2e8be762e870dfb42fefb49a65c040527b2bbb1a517276c26f2e528b4214b82385674f3221e07817b45d0e46e08854eb1bf86e0df768c74f4dc04aa4b5d2ee730bcf21dafa9c43c52b92323eec11cb86fac428399a894da0797d043711fb452c62b5fc5a89b05f483576234b5e71e5bf4ba51782e238b504371cc9e4503c058c524ee202d1adcde5d53869de27611520ef56fcaaeda2f38b))))
(br 175
(pk 8 23 0x6322b59772ac269f30d5b84433fd44837aa5df59efa330aeca9463384c6f51987aeea7ac7d108bcc547c3bc54b81344c6b11df57ea09a8cba6b705758fad7f4e2b2b5516a25e55ec23d55a5c33bd618291e9e51eb252704978b5a219c5f0d2e26d1124a51e29ad8f330dca3bdaa40fc7857add533458548a884dfc51eb28827eaab4b8ec243b5979b3525136d434252eb71ac17d25f167bb690dcba3597821bf9163fda2c9396fc30361bde836fe4b3b42612433999fb551e79e12e99a5d6eedb7c349762633b2bd574466c7c213ccb6d17b0ec47fb9fe0cb91d82a98a6c55fd44764b359849eed0d09513d5727ff59d65d7d5e9c47c13512f38acac4834b81e1be9337764bdf)
(br 71
(pk 7 22 0x5c3dc2a2259f168bd46617d39731e29445fea515bdd8b7bb3afd04b34584fefbac9cfa3bf321c794f772504244136a5fc5ffa66b4ea732a70fb3e5ccbd1e09944bf6a5ae91756a95abb5ebcc790fb3ea71ddc972949a4e97ed)
(br 58
(pk 8 27 0x144865bfc7bf847f8bc861f5185fe90c0d9f1583e26fbd0b71c0278c5eaf51faf36661a6c0b96ff516ef0aac810158516f5e334bf8bdae4b3bd16c74e17dd8627626f5da81def7ea6abc62c55fd6e02b545cb92e9e4a590a9df593bd8a141f11d5963a466ba59b721966e7d4b753fa7dbb3881a9cc5025d9792ad4c77f314063ab8baf5cb71af0c0428ccd89757f05d66889f164e02fd59bb80675d5a8c7733379c2c463bc5fea4f4d22513ad75b518ecb93fc4f338c5d5b5216459eac96b7a57019169433bbfc40d6f5bd675f3c05be99debd61fea45b4b3ed)
(br 227
(br 19
(pk 8 22 0x77d68b090c6d57a4ad275bde1247de9992944bcbed3ea1e888bc54259f17cce66fa70b18f163a5c2a69ed093884ad4ff399c3747d1028169763cd28bd4a6c83d694449dec64593825ead2be2f3548ce9716b447301aea22f32fb5c058d2f347397224ab1cff1571630bd6ae5647c51c71d9a6e7be12b51e862ba39977771553f6bcdaec65a9396ad90cdc1acfd02b1ae5e6d71feb2fa3e51ef9f57d8e0bd784efa97079f544ef895918e1)
(pk 9 30 0x22c34ef1d483012fb5ed45db6d757b556127d347fa8f344a3e66627fd6301537b5728b633d4883f8e1b9d9ae4e51d922c6384bb0796ab21f4e3c7c7f84a8aec4d1217d554b08eac7bd2889ebf9ce243ec6b2d20989fbe1d58e5cea9d7ea6711ec25e4cdd5a3558ec1d979a320c370ff13d617067fa7abaa3b47bbec344ccc364bb07875697582ebb15274b9689e418ce5de2d8d28be45ddfd16c454e5cdddae33fb44b189d7f2d4bc046df6bad6647504a0c0f3d4ce3790b1fef51086e090b826c972b23e4798bd61a57216f52d6ecf52f617d33a323dd65afabaa4d58e1a66c2fa19afa89cd9ea08c4f74ee7be07d3d85df970f50843716a56f3c8597cf533a8ddf0497d10f9eba43fefe15c65a939da2f514ad1890b337d77cbea3867aa4b2b55dcaf841ff6afabb1797c2126a1f177bec277cb564173d4b52aefd18cede63b0cbeda11510e0e8f684b1c22125f53d7afe07a5d167645817b56585df4a6b611fad0dda1e2ddd34584b0ad4941b9ad8af4f5a02c8588e5757b3fea77c36051d57a2380a9d7723c6eaf3795d9f6106cbf83eac6233f1))
(pk 9 31 0x378c4efb55916b0be91e764d9733432bdea672d5652e4a878c0a271fe5402cae0ce17d577612559122891bb577635fd845b855a8d834b043ae8607bcc62bb92a9d8d2ec356cdf13de5c977d4b5b0dcf9c6b6b842bbaca5d7f6105cbe87a58e2899e5d5cace3c85151dac8e7d1611aedc96a70a8ff2702cb90d2e41e91cf02f1cd74a517bd67d0fef97f13ce0e8b1cb52f04234bfa5314b4c5f3336318b6a4e51fa19d56f55dcf54abe38363256382f64b984ad497098df4bebfa2cec4f970ed1e3a86e3fe198c1344cc41e136dc730c31398e57b24a1dcbf7c092feb52b6d44485be86adff56108e32d4b4232704a555213d18ea51a0cd38e1aecbaa5cb1ce7fa95c4fdf0ba5f4d63d162aa9591ad936bb6345aadd51d618ef93cb86e6973cce3785c8b73ceca6085b7d5dfc878b94b85b42d89d652e37ef9bdea3af135b))))))))))
(br 174
(br 157
(br 106
(br 155
(pk 8 26 0x2bcde561b8b47e64dd42dde8dfcfc216895aceb0bcafc7dd2e3eda55eccbfbdc9f3421e417c79482c45bdcb1ce437b82d950f8f667c749a6bcc285af7fce6583e03872629f0ee86781add44711aecae901bde35974034b53a2601847a64dbb725c8210b7761933d264dcca4f5d95b06a73b92e627a4b91f11af867dd843d7646664e78f9757383ef3210f3a62c1805b3389ada2614dcd383d2afb95fd7addf51937657579e654e65711ec32afe92e9c4c4664c84b917f8fbcaf226ae21005a5c98216386fb97745f53abcac5d72995214dd4ec2c2ce8c70d7645157b9d8bd2b85eddc32da9def7f9c058f6061317675130f87)
(br 179
(pk 8 25 0x86c7fad210fe8c92d47118d6eb7bdc5ea7a82db4dda8ee29ac54846b1186fbde0ecc7d077ad9e534bcd8a02dd485ef1ac1c563a235f12894562111a9f48265f1cde61fede3aeb634d63aad6ef10b66682c1313e38e9ba9a47e566f6ebacbef33df1c3afb06716edca2f84202233792baa2d5e9fdd8fbcdd3cfdec50f847d2b03d3734f3d34badd0dfa5751dc3d302b6ea069ad6bd4131ac1c09eeddb2c5d1581185b9e7b1f39efa5f3b34b15260b98df28e4d5afefa434e71dc74accc132f9777a253b0943f2c1cbb3d89)
(pk 9 27 0x5d9d3e954ddee972a87c75d91a7f0ea28127f250fbdcaacfa6f5e098257c1396322b5d40613eb384058a1681e28e5903c7708d63530952f8be6d0658668be15c2942be1e5218664c661a7f0edac1fcb1737646a88c3e96754f7614189904afb3e8daed347e6167c379e11fac37096afc5af2e30dd8ff4e064bf952f994fce3692b2407ab80ad6a71ac9784c2359f1dc4b590967c0f012fb5c34e71dd6b3ed4f2e931d2b07062abfb94afee6f1d59588992565b8a6b245a41e11ed5feba4078b967f0b9e54bbd64a576b86ebd22b3e5d39d8a4f73e5c7725c94ba03bb1f6c202c7730dd8d25dca4b5fc06bb017260acdcad8e6d74144c37c96079f9c8a678eee52ed798409cbbde6780b1dd9802d5e90c304787726f1dc56742e6e6d70f8697576c32e66ba8eb8cd25e9ce7b487dd6f7e1536b59873e4d54e5d4d7286fb9ce5c9dc133306f9fd5ebd25f506a692e94ecbb04cf78c1d0d3abf424fe5dcb8ad7562b08087)))
(br 98
(br 141
(pk 7 30 0x5e56dd58b9e6f458878ee7393c3e195e9987f386a679adeb2786be9847c2fa70bfc676a98438da32fd3bb49b9415c364c274c73555b0bdf655412e8fcfae517a2cfe38b39a34e13a7f75e3b)
(br 120
(pk 5 18 0x1cf1abb3e715bdc55423b9f6b54b82d928d5d4fb21f5e3229fd8157acafe49)
(br 156
(pk 6 20 0xea992b16b93e71d330aed94195cfd59cc3ef309767e43d5e17c982b2a4608ce9745e96e52cf6a5a9ee1a554df44da4c77b922d2abc9332a0e32ed0b0b6ba51e5c4b420edd)
(pk 9 44 0x12e7d194ab2e053730d915864b9754cdc4134912448bb6f02b734e07aed4db3e02dae02dfee31578fca19a4f1323cec933d62876a418b5baa9e5c09b5e265a1c987b6bae5266d25d37d2c6f1a2eee7182119aa5a8ab9663d71ed3721b78aee98ce11cee53a5d9ac832e1596f4b90d9b89872d5ff473cf62388cca1bec69b8b06e50e65993cba6fb1945f3a6ba651dbc2b6a5d6c90c8c2d914cc9fb96b89bca5fe2326df71308e9c3d8a88c7c3eeea02c1ff0b5d37125931f6e233543d99d27483e021c22877af16d73637dcb5924af576eb3f849048a3da92b88a39ed0c79dd776536fb39f64aa1bee5d22b5e9741cbc862be167d7a338c4770d31e4b884864b2f48c48e15b3f0cfcbb9a612ecfd0b3197bfc6772a68fe5c26bc57b1ddacef7af41c56dedd1731310f25aceeb7117c8dba25dd85b5d6497637c11595464b9d3a489e7d3122bdbd5b598fc97332a2d6df0caa32a092c9255cb22f2497c67f193cf6319c59bc569a49090df2fb95ef2a8fe5e17994469a6f24937147d26110a6ddbde191541070a9fc495de33d9d))))
(br 90
(br 105
(pk 8 23 0x39e11a58955576573a26af72adcc7ceca312f579a474fe0742fa55e452e8df77f4fb7f2ee68e50c85c757654561fca3b143f9d4d9732c325fc436a17fcb9725d2c9a750feaabb7980d8a6f639765e17959358b069280ad4feefe1ce7b1cbe0e2e9cff339a81e69f39a5c1836ad7280cbcddbf92e2b1669b51f25cc71d4b8759a68c56ba46357b066657a65bcd8aba998c8fb4a45876edc8de0ff16d39622cd39e9a6f41a4232d14cdf3227c3f9d5739f7506e385697f76e85dc7458c7144866aef719ccc9c2c1140bcb0ab32bd19c4255a553a19fa6ec561fec96f2cb4bdcbc4a063858f8dfba9200634bb667419f4fb87cbbb16297256b506bdc3e957f005b2856d52137f9f61a41b242a05f41bf3465b12e5673a832e4597e3)
(pk 8 22 0x1ba0f9795e0d314bd4e249ac58ecaf17d906f104dfc3fcb9e666fb29ed4b90d5d8cffb385aea2fc607d9b89f6c9491c4d292751f632b5b1cde1d1a11d38490d28e23bb2f0d2365ed484db5cba73a5d8a3f9146fc71238cbaed4e490d33c06dd01798fcd0c90fb7a2c5ebe2b1dad556ac52e738cee50fe2f595a8d2645ae69f62b1fcbab2c63b5fc3f971f6b92fb7527e9f44aba2a3a829091494fe6f28ef766f5b729ce97314744802cefe7bd24dde20162da87f7d87))
(br 74
(pk 8 30 0x25b2d34c70d371bddaf2f963b08eecd3a649ac22da7d37b81807ad15897574afb006934232d6bc4563730e382b3579fad0463cbbd05efb611f67e345d95d96a19a242bbed9f638b43494eb9a1b90b1da084af6d601a859619637ba0c2f5fd8c7b0106fd7ba5dd62b019dd922ec17d29b8683feb5e9143404e6a43651564db1f0849c72d723e7165b1ad54dc831ec7ebb3382f5d88cfb2ef88fbb95ee11fcba0cfd15ebd35047e3bf307c7f57929956a97410922b2c921c9a23c5)
(br 94
(pk 0 0 0x0)
(br 156
(pk 4 9 0x3b846b03c9ecb4b86e9ab5)
(pk 9 26 0x451c40c56b92ba6e173c9287a406099156ab547e5cf12ea2dbcaa434a3baecbd0dee7ddaf55482edd6579a85f0bb4e4b189224e9b92b061331a2a2d98934234a4a786fb95d97d6b05caa5cf5c8ac7f41abd628b7831bc6e3b8934b24750dcb3f3d6a8e9bdedd04c8a2d8ca25c517d6693497c50f7981ebb9770b93e9c2f5d439eeeb970925e07ee47d81f49bae12c8d1dcbbeb6b86e532178355d4a65761fc3c74972bb1247cbaaf590302a93ca7d82651ccc06ae52aa71accf3e75c8687c8f08bc7566b681febd18bec0f5fc8af7bac3e4641848b4ac21e268bc8d7a7dbddcf495d9a6e57c251d57bdc7f1792fa4aa1f15ed48d8e4fcb3492e7bd2ee50f81eadba45d3a5d97834ac2e97819194f04b518534f323b8fbcbe27b8aee5d6c7d22f5d9eecc85856743aba562c1a3ec5e5619729747f59f31357f7d83d9ca921d72d1315e90f677882634b0b2a8265d73d7a3e42c233ec56eb0319b2ce70c9747f3edf5ca8b5ef98995c8848b79e49761f5a5d8878417d95d83afeb5516cc9e05fac7c66d6cd19cb9ef11e5833aa5aefabd1d32a5cf5dac4d6cbe49ad45a1aa85e4d977d8569702c5f1a0ebaa516973f0feec7b1fe3ffd8e81)))))))
(br 155
(br 132
(pk 9 29 0x2addfe265648397d6e11b8b35938e91df233fc752197d56563092d677297d378b2564f9dfd8650b00dca532aff5e8641359dfde33eb9fbf1f6dcb2ccb3bf2dc8c1479c7559c357d732230ad5f6ea7558a96708f38d60a3a98ebfa4b20615558ea0342cef8708ddfdd3eac80dbf0d58ef4fa5d4ace7076fcef6e80faa228eadd329f6eab7ed33467b938847132dd9eeab1843cad3432f56fc1ce8f52312e26b38260355b18383bc42bb750b180dcad3ef6fd6b0cc138aacdd04cfb4dc8c875e3a5eefcb384663277dd559c15ba33dc8743b0b2f5a4cf0722add569ac62b11b24b2063e7d0568ace9940ab379aad612c7437560bdd8c7748d639d9f20adcbe8980b57fb7474422f1ac9608f492d6ffdf7ce51d7f635b0b0b6cc8cf09b38473d4743b648aa396e7939ec2c6b147b38a8c8e5ef84c0f5c5cf17f7cdebd86b7032dc398f09df1a6c8afd5ba864b6119cfb358d670711dc95fe7aee8f83b656e5ee37292d42358ce6917cb6b7630ea5ae58e33b85816d9ae423d3ea7d8ce2da332bd1fe6557f9f60980faa592f33ef51f44c79f7f766fcd3fd83bdeb3aac3fd6e2b4d077157fe49ef02c373283e461d339f6fa17)
(br 137
(br 116
(pk 6 15 0x826ff9e0e657a90585afefa0cd9931adaa909df8752a2256d3704d130703fbc1246ab59ee432df8ab5a739f635f3cc9aa47567c86deeaaaef42a856cc9baa17)
(pk 9 27 0x24cebfa4d49bed645a9cea10ceb608b639dcb341d4e65758c4a39f65da50499496d7586eab44ca4d2d0da44f7aaad18ae5264e41b243738fdbc4a0e3f49e7c37fea1d5ce9a45afbdba82de230b60fa1e3b5ebd6aceb5927afe932f8f90c756abd19cae16fd50bd5bbd53dd6e2f116f579f1c232dcbe868a3a4315ebc1eec7f883d26ff9e2f53ce711075fc571aa0cd0eaeccf410fd9c2b8d50da5d63fd8e4ae7953eb5d724b4dc8a55356b25f07f893a17ef527047de992a93eebfc32ff75b4c98f26058beb93747d9482133defab3826eb760d76bf89fba2650ccad321c932def77e7d2f60a355bc3bc471ad93532b7a4da650c7e5725691180b39e3fdf6498faa895761237c304fb95c547edf97b565dc162b9d957d7be1ee939abbef8efe924f9f0cef873be6b65dfa873552d3579237e5eaefbf0496a71783aacefc3649765deeb27d40edd0e7064cef4c355cc6254b39f38267befc4664d5b3ebb2ffea55a79957c3eefeb732906450764c8d1b27af554aedcf6e85c931f1f6bb05c3e5dfad085f51d4ecf4c37dee5d55ad51cd421f114dc56e42508b7efd9f509eb05a47504ee9bf1f1bc2e6ea08d833ef7e90c990456decb3))
(br 117
(pk 8 30 0x2b4d0879bca9a574675ad131b56f7609864764db91f657ea41f782b347cbbd39ea158c1fb2379bff54b104f51b6dc8c3ec66fec9a4a86ebe7aeb8f5b95eb5d06ac697d8aca3bacd6ae987f8dfce539566df74fadd0e26b43dbc5b32814456f412e6ddbf0c9057c82ddeb1addd21e414bf5374387fd5210ff79ef8d563744b1cec3bd72ecce20c2f8a62ae43e3386ef738d59a71d7a4b6e96beb07ea9ad2093dbf9aeb3aafb03)
(br 172
(pk 8 22 0x59b5bbf770ccceac98ea16d00f5c3700df677e0b1df864b252e86ecfe131454150586e39b5c0734c533265ad20c835659c83562f4b7765ccb9ef994e74d5a88d1410e28c25b1335e326dbd35aa6ad6b326229fe5ea3543bad687907d4af7cede5d83f316bfbf84730eae9f3b5ad7199f7eaab314ce314d43572acbdf515d0646a90faa3327c673146732907ad18a833ab43cc57ce30d5aec672d896bbb5814e52a16eac9e27e6818d5b7a61730a25df330b7cff519cf9daede0422f05ccf2b776f79feb3ee3de0a5cdf67bcd4111cefc6dae451888c42338eaad8a03329f3db8ab616098ec46b5755ea18ab9940e70fbfee0b8617dfb70feec751f)
(pk 8 23 0x17f0bfa2afe58b6e507578a91bf23b72bfd4237d3d414176f08e0e920b2dce658be4615c1ea977b92e4cf18f572efec996370835e4637cd08e1a6e41936359030ff3090f7ebf83deb4e1693bcbe0ec3c54a4dade2018dc65feaa5d537eb3a64bb551d8665b1e9cebb1cf8e43eaa4c760fcf20906cafe5f4983e59c4bf8268206b965ac83884ea81c436fdf0fb1feeac35b96b0300ebdad20c5af54aafa4f0ff7d80e6956b70e49e282b49ad5cc92eaa609972465b1d679308fef3ce23b1f20b710ae7f261f959a57c1c838a629d8336e49954e4d58063fdf3e83eca09a9c94fb5ae30b9c980e1d91f623711db143ebdf5d71d)))))
(br 156
(pk 8 31 0x1c0e215daad1656ccf1ac930b9756e59c09f388e4e6603c0b97fd16f7455bbe4f8c27fec0102eebbe47f28ff7d13eeb2709c65d55bdc8b75d83938b535373eeb828ab27ea82efec2137ad6847bdca7ceb564baa2d86a972e9af560b82b45b630a4efa63666ebbf8450e3197f625ace452a974435e052324ddf75537119982e2f4b88b4dc67b9084469aab05dae5fa179e93dcbe5d8b6a13f1215459100a2d2e498733e540127ea817be192f8171b4848ece87661c622d6aa908556fa7ab1ebbbeb52588d6e0e5605b754ef9f9f39177584bdf443c175cadd8c46a157ddc2b31cbc1)
(br 165
(br 98
(pk 9 28 0x2165bcd772a16fac791d2e428ff49a3c1511c6131dac41b7f2dc42fb710177dfd87d762ed6e1bed5b396eae758d1f3ab6824e1f9520c33ba6b97863bd1a2f3ac0b014e9cbf4621f2a977045e4e430177c8a5c39e0ade74486f06776bd7f0d630f8bc3a7e73f242f02cc79832b72aaefcac7f4ccf32f00cb832ddb93748fb9cf5ba262d8643eb9cb00b07d6a9ba08a8641b2ebd2e5f3ac47526139d8de243b1d223bd9f3c135fc977e32c656e86129107661a57f99bfbf8bcb70a023b75becfe7d042b9dd5892c541c32120a976bd09420fd8e90b67f76e56c14e3ba59cfe89864572513dc8bf7fae44761f7bbf08958f3bd1fc7c0a1f02199b3978565c88f8c745cc6cf3256c5b58be769961e0d10a568bcfb0fe937efad20f42113223cb5f18280adc21e7f61070285a77e92d5efb5c136eace1f4127064e8bdbc2bd9a18fc356f84f923f94761fa1f18838a8dfb30f8acbcdff7c669472efd6e109d12c1a7f61190509c0895bfd8797dbf9cbadc8bc3eb1d3767b)
(br 117
(pk 5 21 0xabad385b3eb13320b8fdd51f277595f7f09050858da406339f697)
(br 119
(pk 6 21 0x71fa2bb9052d82e7ce419bca87dfda5c193ec9c1f1ca3fdfdd09ddf4842b5963a7f82a7b2f177ba030bfcd21108b38af7efe13baa2bd613ae7484ebbc9)
(br 105
(pk 9 31 0x1f6178d2cde61574b3c4bc60e58e48463c5427b9253cf1c224f82455bf0c83994673a5d929981053f8de03d7931f65b0993d819f3dbc34fec712c7bc90dc6f1107bd251e993eee25501d75273f1a4f6246500c9d883d93f546fda79ff47993f59a75cfa2b06df81723c99fc5b5eb8e580a7d3c939aa3fc6f313d9286862240beb8f5ee3a6fa1bbac3abad7ad71fe1a3d7bb279e79d8b2c77548557e713c784a440c7c191bc3f1f2b6824e8f0180ee8630d6ec98ad88dd3a2115aa901805bfd73eefe178b78eaf2161bb2d26d3210af5923bfa51dd5258ac1091088f85e142a432d2941c41c7b5c4a7e3d0bc3e2bdcb5d7a4e638905b7d82b1d92d202fec3f7f3ccaefa7d8aaed8e03ba0fce89c1c5efa1aea8772419fa62d6381f2c962bc78083e1402aa7dc6658b6c92b8fc023554ae51e093a378fc5ac96b9ecfb252e49cc921e89e90e876ed8e9b87c7333caa1afa210397a358e27c047417ccffdf)
(pk 9 27 0x3a221f4b9df3dbe9df0f951f613087eb57f349bc156e12971fbe8e86e02c135fdd593198f6333f9bf6fca8f78c3de9279f3ad488260cb4e8787bea8f469ef894b9261efbe4e1ec2afe111bcea5df57f151086f3dd5202ebd5c99e317d1da4dd7bf1e9756e33127e7154b8f9df7d0f64e0a3d0fa5cfebc77d761bf935aff7a45434fe5b8849619051c6bcf67f689aed990fd89673280c77c9d720b86414063d8fe3fba07fe7c98ecfb5ff5c1f05cbcb117fddefb7ef373dd63e7b937edd1f5d56a47eb85a7b07d6edf82636b94091e4b1f977ba1fc3fe6babfb1d03fbb7f6fcdd664b11d1900dc96ebf896b11e9bfd7485751f7ce5dbaa7b2707c171671d95c5496358f29b82edfbcc7dcabd754cc842339bc93337ce7f759783f89edc10b30df2dce97fba8087b2f2edbc19f32fecaeb7d87)))))
(br 163
(br 137
(pk 9 33 0x3d49c024793815ddae078e82656d7f3bcb1efaec8f7d8e51a8f5fce7e328bfccd75caffba13b2c74db260696a95669deab8f26a60c2ac7d795639f1e3aaf3be4c6d5fd96aa47bcf81b1e3279b948abb1ec6d32adc5836586eaf26abfcdc77de7264537aad96bf837755e3d9683e9eeb5087692ac0d0e320d2a15732f0665118f30e5ed709d56f3cb09d3c2f399961f150dbf8b6139d1d61f7ba3c9d3746eec3d81c6813ccb92b9e64ecb128781e1728e237bbcd4457f16a3c9e5cd5b5c0bb2caf370651e57efe9394743eb95586405371ba7f8df50a847f5bbe4f7b938fafebb2eceb5d37013b8613fbed23abaa3b994ae399dfcb065470d32c8b3775817bf96e1324c017963aef91d77bf2edd69365fa9df3b057bbd3c6439bf074d2f50891260b9bf5589cfb04c5b75f99bc75f9fa97274bb69ef926f07372af2e188e30650faed7215e55538c5add3be9f0dd67d8ce77ceb19cfb2d9a44f92ea88c0df271f394757a19109279f0edfc1ae786eaf3ed5e6804bc57e9013b83e131ef8c5a7d93fd4869a3aa38bcfdf169ea9e1c07d213bfcfb2b6238b6c2c43dd505dfd842ab11c328e3ecb477fab3e3385a241cc69f96a197)
(pk 9 27 0xf3478ba83473ab1f330bf762f87b705c07979390d77842b3717c8f3b074b80efe7283eb80f2daee13a181a85ccb0ef31f1cc4fb7ef56327118777f31cdf5ccc07dd8ca5615e90074cb8489727559897f7a83aef097693635589befcbe174ba3c27ef8ace51a92ed3eac25e7e5599bcf1c699772ae6f3394bbae2bd78ccee856e45f9b8570d971dccaf35c92faf8e34c30ae58ec2e4b89d540bc782b2f84de6134a8edf9859997f6b92f865ea8d93d1e3bbb0bcbb3b11db87acd26fdf411e437970a1e70b17a3d622eae4f9c754dd6b4782e765f7f6bbc618d6f5fdf46c5a4f2fbd5d62f1d46215f31d479584e2f0efb3d46b63d8f88f451dc59b1c5ab73887009d83e063881f54f52b3489a1068065e3d5c9c4d227d7b76e51372bedc0f2f958adce30bcc486fecf5b913e236b462b71d5990e68d30d5ed6b1e1309685e69c224f790b084752fb246251ccc2fb74d72b0d58c6b5abd73e602191d3be6f71d2b7093ed7a2d20c9eabc72f487921085cb92ec5f0d4202b72e84fe330b3e77f61c6ef480bbeb7230c9f5e37a3a887eab9ea9d57999bbe5a197bd564e559724e190e7b))
(pk 9 29 0x3ac622c1d5bee86a37ff66e88410950de7f961c9c332fec9d561fa707e1c54bd3703e0f0a6482a035783bbe3d18a3d6385f65615b7449983a572fc9bd4fb1588c3ecb0597045a52b7aa1b1def22c2887b944e6fdc5eb7732e5c3beae545ebbac44761eb9bd4753b08f74ef8d7dbfb5587c881f95bb996fb6fd921f070b95e1f0ef743ec0db80d0da45613b74bccb9708cdd560a13ae037efc159922c2277d9980ad41755a5c3f8c7549c8f0e974d15d085585c2147809bc9c7731cb88c24972bc31d64c76cfb1c27eb47876449e26956589015236fe18eea73ec2ede32eb45d089dfd4c63f9fbe58822afdf0842516f06f50e74efb18f8cb272783f1e2309b5038ab18d68f1787c042a6e5582888eabc9b6b77349df028f558284a5f5c0f4277d6a8f28e2ad207635d3353a5d37091a7fbfae47b))))))
(br 186
(br 137
(br 164
(br 155
(pk 7 25 0x73a0955f0c6d60d4361920ae92c4bea0b87bd982ebea3a10e6aefa7de56e873451161829bfa7348470c355193d43ae0aafbad0d1b1692c7506d920ad2399785d0ab3820b9ce41a11cdfd914ae11c30aee905bfc665e37fb8dff4e509bf5e89047f607bdf8a193f48bdbb6a28f133279df860ae5037eb960e7df2f9af4623a9da47caf119d)
(pk 9 36 0x648ba72fd878cbe632a3c85da939dc446a350d17a8ee3f378a3420797c490c6a2a9695aabaa8c7e1717c4979734d1f8ee121a7d2f69ef8272c27a70ec340854c634aa4bd751385789796e8354753b52f50f97cb7c4abc498dd36a048d6e89e2c026593847dfd70bed7274a1ea3489422aa7c0f12d28b09f2cbf0428915d5ae4afae52fb882f374d579df871e1de12ba81e02c7648b60d9285d4ecc05e9df45e1aa3ccc730163bb8170cd7c4e86554663e32c44703dbfce8de7d8651fa8bd37cbcbdd167d1f29d6b8cbea10a3798ca3f527a848a9bb5c4a35f4158e3b7582e1fdf8362bd27bfcb29f7bc415525546a13a6fedbf1db6d05c15ae1f22a6ec6be1ddd06a097854c67542c70d2f998d636f28012adedd0f4d37caeaf3940587ae6b5a6baaf06c91d58ce97d6a1a670ce2fa231b59b6dba40e86950cbac96f5b1b4834e2c18ec259b29c2ac4791ab75a4bad7728bccdcdc8a1f8b13757b74bfcaa73bfd165d05c7e7d3ac619992de27df59f0dc4faf1ab1c126abd16d743152153ab105c3fbf1d82a743be3db42ad3a9ea382a17eb1f795aeb56da4f4859b4145e92797))
(br 95
(pk 6 21 0xdd3a3fba9d0ad70df44c454e5d875dd3c87a45a67e853737e0a3a67ceb716def0df11b4c10a7e8e0afa4ac4051e8b63)
(br 155
(br 116
(pk 4 8 0x2905cb52b4526cf88e3a49c1)
(br 172
(pk 8 20 0x16e860fdf639ce4d26ab83b3278cc9f735a9730e6fa0fef99b8bac7eba870b667349881c5493c41dac319fa845ef919d686f527e996f1a44ad61ba8dd64f216860abd259d45acd27e7c2a665c850fb5d5fea7c1c63763aa6f9a0f428227805f139c7d3a99c6feb66cfbd52bef3a8c6f75fa99b085772617927cd26fee60c75dabdcf73dfe71a11bfd477bdef39eb9b39d464f4197326db90c9fbe1550b3a25c89eefddb3354c2c37c74d6a97746a2090e63a5dce572ee09d)
(pk 8 33 0xe2ea865df0df5ad6e572193a5d3739dee093f639279f279eab74997957873e5173824b5b8e51aadf5cae0bfdce937115a25aed482f53f395a939c3cd149e90de42fbe7b1a95f37bddbf1d71c5f0f6547e1270b5ad754b92c0f33ca3bf11e19f49e052d1b40a0f5a9ce1e57c977228b4a79ce5f25ddc56d073f767d77c9f4e5db8bebd5df51828fd8e9b97cbc2a825f7a9453cf7c30e518f8461153689bc172f9c4470537d2df8bdd6870395269b59d5ba8de4726b8fa8df8ea3a1175233d4a526a353e35b363d8651b31d26ba0f76f786fb7eb782369bf697aa8c1e847ebb9a45b0795c0e8a1d52c39c34dd4e2f0fb31ca327520ccd5fce1aa78b613f959e2785c67d7f97900b5530caa44f3252e8f7e03dbf5dd2627c24522dd78160814f62ed13943dd9d)))
(br 161
(br 176
(pk 8 24 0x630a8e92cbe9bf133c0f0c4d5cd51eaa49ecdadbb0d5cd04af2a1903a4f1926ae0d7396b963df89527b83f58be9e49999ba34e70c8e98d70cb56791509261a2a5d26a0d57c3188b46b6aa5424f5d8a95501a1c7b21e35dabe4c77952aa474c54baeb4165a849ff41ac6111886e9aeb1d1ddee170ef76cb50f5420e191fc5d6cbefa9c4f2f856bc7777dd6572f27283b35cc6674231dcaebb552d45a317d1a7df717c5a5e57badd52275b49e665fa1114bb4e4ad1dea7229986837aaeff11764c4549e6c23555d8ad083508eaaff6b4d6c5f124c678615cb2a93cf395e0df71d2389056c2e22d5b2f82eebbb039499f0d1ed68e9bbe11c4caa0d82a127)
(br 172
(pk 8 18 0x621d508ea220b891dfe60ccf04a2c778d5523a2aefaec38b9fd2d025df2580a089fbb3ab439b0a81cde2542738ee078fb519f981b162dbd4730388460ce5bb0424f87787b5039d336cf03baaf5335188ef9c32b911830141155ca6e317d076351a199e8f3b21abdca0b92776a347a08ea2a2eace23aec7747bd4699a849ccd8670e2d9f4ec320b90e3c75162397c862a441be6b5eb)
(pk 9 28 0x24d1ee25d66d34825e7bcc195d990636f30139deb655508b49e65abcf7a7890e15091186648af0fef3350ddeee2c6679740e9e2a3ba84de86a7b503adc351ea717bd6f5c148d5c95c625e712a76ffac2e890a94a18ee4355633a150a891d27c5750a6eb539c9e868f6351a4cec2a5b1dd7a2d47b6d06d2610abc7b1dfd5ac32b7330703c584f12740e28783a2412867b05c57fd231ac67041a073611c7455d6fa0df5bc915ece8c1e75c473bcbab73ae0a3c1c79a872b9cf263b904e577f177c66f8b333649e4b6d1add6eabbeaa618ef1de793834df2b974bcb19ceb71dd6b2e7ee1d66a3279ec93519d8620c1b7f589220ef7b891a8f26693648fa45127b5aa1a2d464fdd81a55bf1499e66a8f1d8ee2318b5c447445871bfe95476af2f8a85468091f54836a311dd8bb868f0d51bd53c3b825be582b0c9f08fac8fa10549ee26ef998461727)))
(pk 9 30 0x508b7a1572787f96274988b1c311ab59720a322f4798c5e27c85e68f5d30c9264db1798e962dfe678f68f15b0b722e4a91c305e249e270d1be1ea44ad126f02f15d5269b82752f347a9c444ea383e31c9aa91a49db81b268f114b8481649addd6efc4d8b48f0d091ff10264fcd4b10d3c82436798b4249e7b23e84390454ada6ed48744bbebd179a97115508dfdf1dc4e3a312328e02ec1bcd479d7ab589fdf1d58f2e1b0eb0d875b6fb917969df930fdc56b13a8434f60d4be4bccef9df121cf36916c4dfcd9b095e8a48c19b58048e0e37fa81f24f32f0ff197511c54af442f27bf0c08ce8577de7bf3ada90779abcc21649bcf3bd1732e1b1d4535489a86471e1fbb0429324fbe8f156a68c3364735df47839d937075bb95a55ea1378564c931ac71880f3727bd54239a5690b15122d82bdf09bd0c70c9c2718bd64c28ba230d2bef424142e692dc4f11264ec71894705bb04abc4e7709cef977263151afe71f16da54ebba0915c4163c065de1476b99107c2dd2a124c86bd06fbf8c752ec2b1c77d5ed63bf37aa46d472f57909f341faca7ceeaf188cf2e79b94eeefd)))))
(br 132
(br 161
(br 82
(pk 5 9 0x933d5ee4b319c79c75479df24ee633eebde4f)
(br 180
(br 117
(pk 7 23 0x66923d66d6b1c428b1dcbcad6ed3bd9b1e721602ce714baa26f69de27c14b7c1493619d745bf4ed3c8d35feec73b4f482f3666698be215e9bfdbc405bf5acde311e82fa8fa54bb59b696391caf7d4f1f479156fca479c9e6f5ac750e55b1e27)
(pk 9 32 0xb7b0deec245b306dbc864d6ff524cf391602c9aaaf755ea290f386f55e836f737bbd5cb73331e27ba1b9cc3c8b6f3380d953bc79dd53d3ccc25e6682ad62d46d878a937af4047730f324f39840c5eab454a6bdc9ac37a7d030c75479ddef7189ce3b80dad5ac89c6dee60ac941602c1ce761755671eb5ac724e2c771aefdfe5ad86b15a5fbfc5b4670f4c6609b14efc6f71ed0c7574366c0ddcc05a4f8bd593df09aa67c4059ad1ebaa79c1c67f067b904de3133610f205265ccf383f12f618f4932bb5af060d93c79ea9e3c2e1b4b36294df1dce71ea3c058f3b5aefd526395e7547aef0545bdd8462275ebd4231e639ad804248a9e56e7a73b5a43f545934882857dcf52709e3f2477b9b95da0e4f3342c1678b11d1e29c920956dcdf32a6d6b017d24c9c31df8eed1262746c042db0d6e0eaf769a663c3ad81734ea93747c981854baa2b585ad331dc8b3320d85697a9310b360859b8f2e65b5dc6b6f3dd3cea24d0b2bc936f755a8b33539c5e2a768f5569ce0d9dbd5571d5362f263c43db5867c3c9e5793cea5b973da23b36e56fd6b498eb7a867126d7b947a931d57a4f77999da6bfd13c0b7b9de2be926b366c670c3bf2b797a1c5e716838eeeaeb7089))
(br 117
(pk 7 23 0x4595fa5ee14beaf8915ca9f5de45b37a8fb5e1f88ea092d2df4f13cc405ae60afa6f7813616d168ebd56a56b3799a2631459eb1c4e052258eed5e833ae737d78852cc7520afa48241ca90a9238b7ed8f)
(pk 9 29 0x8ca854beba3b8280ccddba4932f5eb7e028f1d24231adac70e9c7a4c8a15bc56e3b8d624856e2c96b71ac6a4524e3fde06c1c49a57c13bf03de9a465bc9315c3cf790455daaff3aa3cd85c84211df4bfb3e70ad933a99249c5bd48e11f26c2c820fc56e3bad56ff185be9239a09bfdea95bc4771d46b11e26104ef86df83d3efa136035b8ef26ed6133278779efc7a52124dbc1f8871d2de9ae52bc78e3545b26fec49a5eadf9f391cc60fd5cd82a3d59b6a5bc8c73228ce8f2f96fae9c4c8f679ad343deb26d493ce72f8ce8f89b114eec7a444ce61c150953bb51f263b8ce5be1ceab75eb7e03726b4be2a37c9ae58c4695b676da31872b88c23389d5235be35824e6ae6ff76a0a26c86930f28b8cf7ff676a8e6b516cf1998ceae22f1684871df482a26ce11855e94926c68588b22f1b78c412752bace27d8e63096549f2088c215b8c496431cc4682b76f24d5d1463b78c913cd8de57db4192bcb76712ff63e549021b3967ada8b7545b7692ff77c9ecd850213a8935e858450abe397b4ed0f1e0857243f54590b6daefb3647dd))))
(br 163
(br 179
(pk 6 16 0x7982af3ae637e1248c53437c1f1d1b0af297913e2b2a977d5c2b4931e68de43660379b4dcc5f05c21e4338cefb18520a0bafefcef8907bb01)
(br 176
(pk 8 19 0x334928e126193c571a452b64841aba841ac3248510d42450ab7124d249bcb9936a5921a0d1266b5e381b0baedef6b3895e9334f3664371f52eb6565e4c71a0aed38db835adaf5b7229241273330d6b96fe644f182492cd55c292bc9e35678bcbd425a9193b4c79486b90df37b5c1449ef89f2787e9be32ec690e6a844d865a51d049c778c2cfdd83107df57f9921733c4956cc7ba63bb3aaa38487352ea8ea3b8290f2534e2de03cb4c652ed1526a4d120842e1abbe1)
(pk 8 35 0x92072f998eaed4942de0c7718b959f5525724d9f6f28e3ce7ae3bb01b1c55bf0490cad62dbd4a3ddbcc06df9680b3f346784c7a16a407ebecc32cfa843fc6bba9d05bf148380dd56ba4d24776a59b05bd19c9e1a2ed9b3e89b5c5f2780868c81f8a911f255e9341bb4dd626e8715c6630a7571c7558eeccd130d06e489cae41f7c2d8429b865f38158c2f0c1fbb4bbe51196d92d4a18bf845f5767c37d9b0d54ebbb5c1d37410790d6bcae3ddd52db6d0d2f83ab6eeb52c2b11541c60a9bb14b09f9cc61da9b72dc0f8df38521700bbea728e0ea176b521aae42f12841e57d42d7af3be4f8aa265d96a6e24ef816cf23aaf6d78ccf055b857dc3a8d092b8c4adef)))
(pk 9 34 0x16e017c641149d5cdefcc7c454292d1d43ed3769bbdce7032d2451793f5b8d63b04aef79cef72517b6d05d7c5adef0c495f420bb82bebd16dcb5e2ad77b92e393719af8df394990561f50f1018bc8a0bb37a917c2463df81e10cc75509bd46195e88dae3587c5b17b6d5f2bfc32862a7ce4ac944def0f8b62c1985b37e6a5767c8237c060b8777ee59a923bd8e2de6176923a8645b1b56eb3b6d5aaa30d22af592574782e2f5f66cbbc24ae5150fa2fb42212a380f3a5211af4adf1d335e70a71848ea89b5c6a19053afeb67114fbc3997a4af4d31e8b22650a4864257b6f046d3be3ad7509386b09282ee50f870c7df9bfc8a25c6921be3597c0356c3e2dac4a3a2c170ab917220c7a8715665c83dca0319f188cf59b83e5abbb5cbc846f54b2180c285b34f533a126b5a2392ce3df12332e61e381ccd4eed1d056b909b9bd7934034dc755f7a7aa362da376836eab1c2708c7bd0719cea17b72edb7da64e751b3ebb11b94aee29b92deb260321c1e71a10df3944b1c976e829251d165fdd)))
(br 117
(br 161
(br 155
(pk 9 33 0xd2eb63adcae16d39c5a9bc554bac79cf7126bd5a134369aa8313826d60989a8d8a11b3024a969144d5b735d3c4d575818adae8524d52280c73a708c4d5d751dfcd753daa11b3c4d50e4b00f18bb6f0aab6f127bac76919795e9bccc47f53ae8d6b3d7364b82356e8de35fe8abdfd47a15213edfd5d5824116e382507ac73907ac0c66eba3312f42b8e41b89d512695f3aa5205577c41741d2c50d937d4c71d5d6cd906d2471da9f4667336f7baa237aaf51320dff7e0d224be42d8a46bb82316d5dca8eb2382754420593cf5629ea33bad1b63bde5271ea835bf82e3b5e84614be0919ce6b738c10d846c77aad5062606dd65ffaabd37d52036248e35cec1719d72bd7153a26549c411f6eb8b44e315add5053ac3d7117cf2f0b2f246ea8c46d5aa272a0341bb0ed76035aa0a67a26a70b609ce9a42cf5bda31bc42c4f8a093d0dc4f3a98a548fae163af59f4e8cedc70f4ed13d52f4e71684f138b16efbb73)
(br 115
(pk 9 30 0x821e71891fd33caad4e95e94af39adc56fc7611a9dee06e2dbf0a7d29fd6ee7d18bbc9a3bbd6dc59b337f6bbdd8451aa099ed75a8ecf9def5c952155d884f785cf788d16ba45aeedc8b1d6f555a2a62d9b59aa0d53d7fb728cf8ae22bbbcbb22f4b15caccc5aa4830e154b3140d6d06b5e28a942c763b86ebd19d4ed289d8846bb5f15dead75882e6786883295e91c55151c69dd633976effa1a0e18aee0adca7b58cf4b5897faa2c69cbeb988edb423a9c6ad705efe3dc6788a37deeebd69983fd0bfeab9bacab43c77ddc5dfd46d118d62a20cb6b58ead2ebc566ceb7ac5ac4170ae315b93d307fa7d18bbd6bea8efb39a48fba2d56a40174fa4d3775b842522eee847f5bf05c45f5b488eeeecba70635b3f38e9bdeb58d60efa61a577cc8c1b7ebb83651d4e4b69e522cf7d2b50d1dc376a48b6ef11dbd6c171165fafbb379177a6eb4f282da14eba0f5d6d29dca5d91821b5375748235754bbdf82f6f916d76ead4762faf4962906dbfbb1bc29eb233adca39873a81daef79526a6c475c172bdedd6b92b7486e0b91cd37fed)
(pk 9 34 0x3745bf12d51a88ff4d33461533555b6a0d49eec16ee8edebbf9de29479bd6a170a8bfbb725aaed7402e6f17bbd41b05c0432a37bc9e1ac63eae8a9ba058dbfeb3ede9db0456d05ff6bba1de33e71d32f88e0de391e967db109d6bae11c6a1e9684f131499d4e15d1fbaeb14ac4396bfd9bf1509c3aa921655415ad35a9379df8a00588cbe82f558cd2e7bab5836ec712bef6a6e871e8f381addfd0e98af540e5a0b89f49d66b4c70b54a41f5a5f02e68f3f1279d6349b6b11d4635bc63c718f1d59b0d2d4e747e393dde0dc02527a2d579d77c4675193d1f7a26f126abba9c9e7788e5489c5b1615fda1cef7adadf66c4f9bb8eada5f7291f05f417662b68ef820241296bb14f4e34e3b80c273b51bd51e4f075aabd459f77e550a7a8149cfbbf7297f5d2163abd6545e6097fa70f4b48fbd3ab8e16cd2a9de6f693331)))
(br 164
(pk 8 25 0x4ba0cd03fb6b6b5c1497fbc59b6da0ba8c9e0d718d2554607b1a08fc170127ddcd49d9da248b273b524417ad1d9060afa6db417eb1f492a705f95461ac682bbbb4e577baa259a066ea2c462a3681e3172b1db689c15ae5a88d0524176304e36f6813ea0a2dda06be31c944ec67788e1f6b82ea4ada927582e3ba6d7a2cbd24b79365c277e12789062ce162644703c04495e4c649db587947a966c970b92fbf31bbc2599a40656718f104ed17f5ac3da9d21a2fa5e2b59bc25ddbd1dc8b69662493861705bf1392477970cd7f18bedd249d8bfae2f89c96c6d720b78c54e3d19fd5dc9a760403f4852d43b1aa33318a6aef1e012bf5)
(br 182
(pk 6 22 0x6a6ecf4545ab7728ed2e5e55e63d20ac718a6bac2412715d875b99e020b7753975ae2b)
(br 163
(pk 8 33 0x6225621513641c7a4324f0dc85cd0242bb4ce2d2c43935759c5753bc324d4c72ed48390b6f0d5e808aecc06632166b449475bb538a4dc73757cc73b15877bf12e15548f282d75b83103c8dae25e6a2b19cdd7a86496dc65f6fc1eec7a9342fb914c55e52e2b036be2df947e9b865baa7dfd97462cc5df7446d21b97975d52711bc0faf8d6cbacd6e1add8cfa934fbcc762f5414855de9c2a9a060e657185233bb2ea4267c120b97b45dcbb157a825df6eb8213ada933378cec6f78427bcd6f143e89efcdd1f87490ac3d4d76faaf46207671e13cf55bb18362b8a8987dba92bd1240c118c92feab11f82eccbb1e86a14490e19f6aba3c561b4620c0fb53da766f1f93d131240c2d6366b1319986b765cf54be93154737476bd0e078f27)
(pk 9 39 0x1980fc5d6b725a9f1890b5ac76bd0d81e8d9b34fbd24b53d0710de949c704346382b50db10f98a322f852eebb0c82ac52e24b12718c92128213dbe28ce1f16c9619177e3a43449975cc63ba14862a7eec1453f07d4c5fedd505d1303c8d4e3b84ea384e04dd8f0181bc49740f4b86fb7493ea118477642d7a5d5aa0786b8a3dba9abf04aea713b1c3e022bda6eb4b36484a462bd1255c960bef582452cf4fa4b5224cd038d44627c6d1252cc5b5190b71c0f0d538080d1e51c0e492705630feb81c1aa4827cd0749639744ebd11c750c50a66b7d25bc629fe30d31476670c65c0f09c09de5f71dd2e71309ec477019bb1ea776dc8240a832144b1af40fc49e53ec6cc63ba5d13edc669692249bc7a1ba8c7e310d4468999e0793d7ae3ae71a71dce2061a3303e5cbbbbc52028f0cfda5df52179768b60b8d78abfca13a9f66c19e769a6f5acf9d2e3c85699b19e6a211eb7633bde52925d2ecaa9e098c38937a8982e1f58efcd22ffab883baaa31e8680ac54e51c772b)))))
(br 97
(br 177
(pk 9 33 0x27dfb94befa317aa8efe2b2b93dd6138d10e5d9b11b8ad528a4b569123b05c6fbb0bc4fdf37e1f8987d6f1b5d57a8c41725c3252fee9f40c279af307c764a9a0b97de6826f715ac787613da049bf2715d7c06ed1893fea3c956a3582e141af75dbfce70b2e6066f1324acb4d79b5207bca3565836cf81edd7adaba3d5e2a29138282e1bee2b553e30bb270bc578e1bcc764a129df68fa5e2427b5c51774f9f3bde33b2d359202292aa9c6d59c35228a8e836eb5192a5c735abb50414389e06472e323fdbb41658c192cf9d3739c4f41bf98a5a278b5468237c519478b77ea28dea7386b76827ce1be744172a6fd08e2ff0d5ea41908361f3a651c4c5ffc189cf9dea191ad21d22798a4dcef93ff4decb1525efc865e0d974e68bb72a6fbf3a25c4c8237c6f27e9233d53727a6ee8c5dfda904fa0c87cf3760fdfd13484bfe920a5047d36a36879c6633abe149ef822f8a432b5bb1b414743a497f0ace83e972709f49041ea7055db183bcdda298b)
(br 172
(br 155
(pk 8 31 0x320f8501e191f86b541719d3e3686d457286e5df8319f19df635d2df3a12a7ddd4e12ed2ec56d6ff2b683dd627697119f1870edf4d2616d6289fd4359b06033065d968a8b9f50c876f5daf062ae7042c77df711d5d61be43695d3150df6f15f1406a70ea94675df18499b991a46772f598d3c245a5e55e27d4e69f576da81d6a3bedfe5bfea37fb783c0e74675cc0737049ca54b9c6ed5a828b46637d4e9601e8a8613ad4034b22dda6e4617a2d42dc7bed24b2bbb4634def4376925b790ebce7250912dfe7eb13763baa8e9f1bc54fd3172debb712ba8c24eab53be5df5714b7dc5d576b495dd7ea5d40f4dcee141)
(pk 9 37 0x506dd6ea842d251c1731e1169bc5b2f8c18c5ca2381caa5c8a67d73478c41f018527073bdc20f83c668a67fd4ef8d04e1dc4a3a6fe6615eb8b14670ad1d55f9b07d7c0a630cd32aea309cb4860d26c353e5f09c287084a7cbe197fc3334d7a8fc9842d26bd2f86ee522c31934951dc462395e1cc9c34bf2ff43abbe2d8ceeb05dca94439353ec23588dca5f22a5e2cd3da4b1d6a7c9c5408a3c128d263d3b3e895398c15ea8b11d6776af496821fbb8174582b94e9da129323cec34946d0281331da165cc27402470170c3413adf40f0fa09389bda09f5758f5a435851e86078ba54174ded4273085c677dea93bbdfc07271e63ec5055180c87df1895d1e108b4270547c9947fa7aaf8ada5319b4762b76a82bb80848e83a83f65c5496edbb))
(pk 8 34 0x1928f3984e356f875db7e24c066e6c273d13e22e957b94398beee24c9cb5da80a692d775d018f79383c1a5585d78c4613ed42a9d7ae24796a07b45a094ada1c6b1fceeb39cbeeeaf279f9d3713ad57513cf434620af382152b042c54a44c8ce076fca94ad75e366c14370f564dbe66bb2b633e36967a67392d56b7e2b9331815e88d05c6194e62b95730fbad34bdda410a66b914aec1c48ec661bcbe77fdfcbcaed24b2e8ab090447ed51a18ecaab3ae452bb07637989ce869208d66e9a3b938e627dd636b94beb50e812bfb4ae4a348d5dae501178eca8ed17ac52d75722908b4fb7e5f148e63bbd562d24a14aa051f59cbf95b0aec0f0797)))
(br 155
(pk 9 28 0xbb9a2307f7cbcbd47527e32b864ad9cc88d5feef0647ae7c56c361be2309dca17bff4f577f14babd5ce4d63bb80fb502aeeb55196877c2ddacecf0730b6e4b0deef2203c1913e156a4b1203e9c62d793c32f5d703edec66666e03cef0f9eb72738b49e1267a6e0be90e5f556d13af381e732538da849cb3739d765e4c70c965a9698db065d915b975ae547285b4f335bb0df5d4325d2b8c496b753a6e7ab96ceb511c57b47283cefe3318f9df190501ba7d5b1ccaee6f5d8494f9ceea03d8b371cb8bae56d4dc730559c336e62ad4323b5d99c2abbed0e5c9735d82e193f3aee1f0f41ff41d4e679f66ea7c5e83cb7dbc95eaa766629bc49ce2dfc7a41cf195316d49784093aae619dbc73f69ea571e9897627c6267fd1376f3c854c18172bb15d57d5df587309ef96b4633f09986716b43d7a2a5df4f2ec10a688d9b27af5c4ef3ac32ee306c20b817399742ddd92c471d1)
(br 161
(pk 9 29 0x5c95f953715edc7a6651333517d74cf7545d1a578295c38edb55ce8c118b2d024899c5d2f3b78429baeb6f30ddd676d191c8b661de461822ed11d2642c5486e8f06ce0d46afb39daf40d9b83af4ef27610efe82e1e412e2ebed196d8f4d02dbb2879da6b02489e8ed8f1a710308e042dc06731696de6d73957fe8fbad010d755d6012d8d6035b975e63d1e66e66052714716096faa4f50d754cc4e7d12ef3e8cf949f3e8c40afa2db7a264b754be02769832b99e3926eaa2cfbeb0ca3c22eabc3856c4237fa9f7faeeeb19d54baa0d8efa30ce6f16dcddd979c3caece2ef0c9741dd51a1f37aa7e999763b8b17fcc9bb1edd856a5cc8e30250eed671bd30e1b9a1f265cc8e6f2edad20cba021bace67838d605add4606fd27aed3404ba6783849dbb7be5be8b1e7372772abcfb6e093139cba627b9bb58405c6bac1c62440b89c6b2e52ddab72bc4e578ad1e4d83e50704246ec3060445dd83ddc5bef5223a89bfaf69ceaf1dc5dcc1cd3afccebc2613aa36196fe3da95)
(br 208
(pk 4 8 0x72b5c045b2b6757184bb577)
(br 163
(pk 8 26 0x1df2a9de605d7cc2552febc4bbb5474c43c2de6c3749b0f2976bef78efdb454754b6172b69d90d4f9b06cdbd574ddf7ce5aacdb0cdc5f19c672927a44825765f2ebcedc5ff0a3d762edba8ef59bddadf5ac57cdc79ef88865dfe97360cae3ba9f1cee78c5f0bbb454cf13d749743338d83078c40797f08d83f32f2a75dc26e461e5be0fc68f1d4de0d57835b8df4f868ce34c37103d2e5e47ac251d776bab84872b698deb84be7ade8c5464f67c7791168ae1fbf97a7643aa461c6d32e120ff698c64283b93758c406fdf20c7cb9f58568ce2dc315d46313bc675e48fed2ec86ba55843b6b52616df53d48e6b423a8cbbdf05c83070dc624321ddc9b0a160fa4c54ea77dbc2b9066f3990c8ee4302cdb7da457be37e11d55eeb057af14ba3388d76319727)
(pk 8 26 0x1169749b1d0d3705c0f0ad11d8c8b8f0078f14bf9e9dbca5fcc5c6c779b89791a0af687ced13856ba18118d9f11c9cc696d1e4217284e14e72f2678c182f72036cd9ef8b272576ad47917c2b941708460c381721bd5d56da10c9bb460c470f96bae498571038287c0f716bcb88c33a4011f2f89c0f436bb19101e1b32d4549b7f0192b8e11ea5f2703885e6eb33611109d37d731b08896c0455dfbb35e9c63a3dcabb53f6a3d538b4cf0180b181e3388998b5c61eee3b47c325e50d8434476b838a89)))))))))
(br 161
(br 98
(br 210
(pk 8 33 0x2f8f3ae827fe31278b749db26c5048a76fd2b393d7628eaa1c791a448ef96779771e37a4c3789ff88eb38eecc662face898aaec73124f8dec51e4476e8eeb381eedfda3cd3965081374c5c736092ed1e42d6f8c4049e2da11dcf40e08e9d62023999e5d0ce1f4b1469fff3013eebd012fb75da0d977c4cf0dffe10ce072a8c7ff0cc21bd9fbe30a8bec5188ad0f58a17f75f6e539985669fc3dd757322ee8395489425d9fc9ca17fcebfed8b4606b1a3f15423fa9cdd2d9d81dff2bcba243cf6f8ecaaa31bfade6742aa15d89c45a49ecb538e85389761d1e070259d43da4f110ae37f67b1a6ec15347a0e5be446511d6977fd85b557690f2cfeda4b5d6fb)
(br 234
(pk 8 25 0xbb1bcebb7aceba15d5d51e77f17988ec9433089c7a2f5d9de3b3fe27dcc9930486825bc89fbb0a86df2a9da3a12af1e89cc5f75fee61d95e8667954eafef73ff8c9f19b14ba5ee113839d6b5bdd11048decf6fd3737eba2d6d0563da271108ceb88ecc56fd044f7673cbb925ae5e6c6fc38f29b9757afa68f49b8b2d4e2f1d6489f5c5735abb1216d5cc82c9c4cb4c8b9d7b784e314dc91781c88442554e267a776b50c49c68f7223a6627cb3f9428f0ef747f2d725974639ebd3b11d46a12a9bc5dc31d90591af6121f5bb596fb04e3d6f798e88846bca149bec7747b259609c25df69ee7dd18500b0ee6f790c3a84ccae43227b)
(br 104
(pk 6 18 0x2850d852b47f02c54b52d77bf6a68f4f7c23b2edbcfef14e79d0de25f38de7f0491056e9da7f6bad7e3ad518defb)
(pk 9 29 0x97fd962daee3c97ca4d2bab3a18e9e64d3ba3f94265ad5c4cdba9b8889d0c74879bcab5e6b428de7b51845f635c2a5bd20add138fe153da19f604eff36a317dd96ba748935b84757a7d3c9518feb71689c5f7613e767fd5f0dba095a9a48e5551b5dbf9b942143ab5b0696b0cd224760b2611cf60d2a814edf60905160de1621e5ad90b2c576df8ff263b5187089f6a13797a3584cdda05121da160521ed69ad6937a8d4242cdfde87f78245dde876e9bbe165dffc4c8f6a1518dd0e5a099b9766724dbac9b52165d9d8fb5885cd99b095abfe0aa3cb106ec962a5d1fd0c77333b685926b469efef33d13076585bb387feef4c4d9a56b6b1e2210bcaf179f395423e933ffa84a10ac951e2975178e87644ba57aa8cf120b64c34bbb98c91b04a74dc756a87a58caa093fffc3884eb52b4e79fe75b1323ce1dd0b18add7a2d1db3627a1088e9cf0e5cc4afe1fd6ac23dc67ffdc0e2909eece7e6d7f57179c38ee9176e2690e3153b7e3fc673adadd9b13d08244fa188869d8167bc3b02e8cbb348d16bb5a950b2d46557d88773769effb))))
(br 90
(br 226
(pk 8 21 0x722ffc3216f30dcbb3f95fe76ab5ee1ddccba1f61fb4ef1a61b4ca0b21673af5ad6fc48ccef39a9cec75ba9c12fff1045de3a8dbfe2f7d89dda031da3d5c47bcceac67a09048ebff34b5ab7768fe7ff8dd9ff1cc57121c3a3fae83fc3f32ee3c217cfc73b6360c7489f63b5a9a2f1100bed7d87dc13b1a34935863ab24e7b9aaa8216d6b2e0fbd9b5c82e5d2bddeed6295577466371048e68d9758ec5798d06d18f6d41d40fa446120c60bb47adf84a0b4adcd87789bf5713ec7bb132c67b)
(br 120
(pk 5 14 0x1d33d7f1e4544ca8ee6ff826e51ea713973c971)
(br 218
(pk 8 24 0x1c3abb208a86ddfa0b47b309f2f8909f227f2bf5c867b048477f6a03b6b673a3c0682d71e886750d13e3d5fdee4482b5b5a84eaaedc91c5bc6f861ddfafeb5072aa0b0a1bcfeaf051ed187b00ecdb5b18a6e7f111bc48f75a3780bee3bbb8e20b0e1e857d87a4c81ffe37890d3fb5d131d019ce5dc7bb47ac7050d40ab98e6f34789cbb577d88e09237da273ecf611152b99e3f80634de663ec384449077422f9e19da2b8da1ccf11ffc22b99efdb6a071fc79cdeaba42b95439de035dcbe0a22073ecfe33b1c0f1e2a82eb9e0cfb018997bbfe42d342e17dcc821286de20872b9e817b47dd18aa4e11b5cb048dacb04d78c534156ac75b9765e6f39c06d68f51e27113bdbfc5)
(pk 8 27 0x6fc1d4f6af8209d21ef5c69bbf70c1b4ffc378913bfe78594e227b7ff4837b43dbe721ebf9ff0de7b7fd5e25e64f7b485caf73d05ee43d769478f4172c1165adcde2f3f8dfdb6a59d7637f69a6d5e6222f4dc79dd02e32cab0c284fa40bad76bec385fff14c5a31bc1444aab5628cdfbc3519ee7f013de6779ffe9af31bdde5bf46379e56a738de34864e65c7bb4447a1e4dd59f37ee479ec79c1439da7fc4a8d0c7f116293e0f43b8bb5f600f68efcbc703888f38286a2abec7dd38f6bb2c54e23012f99e9bff08eaf3a0d0d577da5dbb6ee10f2a13b142a3deb474dded38bec357fd76f3203a297d762a3ab5538f623e7a40e5db7bfe3b9ce3a1743b15760357199ea3c4faf43b966e910ff6a7ff1c0e7bc772c9))))
(pk 8 28 0x4e3a22c23d6b844298ed495c57a1332ec68f5da37f59da3a3fae8bded0d63b8a9ccf11d7174d342bb5b9a7b567f70f65e257f08782873510fbb75a844827489f758abb5e77bc215b8a8bc735e8f39aeba7f7c513625e67be1175765a7be2ffd47ad0cbd3fff1cb2305c1c820d6f1be946d773afdcba5f27f6b1404d396e22f479a4fe69223b68efe46110e2ec8f08f4eb3f3a3c5e2e4babb79b6b64616f883b158455a774ffe31a4feffbcd4ec5659bc35478f44763072aebda972c91ebacec0777fef638b66f6910ae4e2d22a58eaf1689c45bf66c1eed96eb05c38953bcc2dea1173e376a7d68df049e712d6fc1c2955dafb43)))
(br 157
(br 98
(br 173
(pk 7 21 0x6d2f75e299fcd89f314acc5e53fb5dddd5e1f30e919b2dc4fb53e5b3769cb93314952e575ae612eabcfcec572ad5146647695397437d4f9f65ddcb5d9689809f82ff1faea89b2c05671d3651bdf3a695454e8fb1f8ee764dcb91ca1be23e2b2cfba7dd6e27cea72ad27bd67b921ef5b6487b5b360dca32ff9cc5cdb0aedc5a4e9ad6945198aab62e8ab2d763efecb7c7d9d554197)
(pk 9 33 0xd21be9721666a2307155bb2c2db7b5a3999953ea70a9fc3ff997c8a5b7d358bde89b3633291bffb798cc02ffb3b9e6c9931572cb3be72bf4adc4b906ec04550c2db291c132649eb46f9aa7c97cb79862bbae8d4664baeadc5d5f06dcf51a9f799184bfdcdc37b379a8df62ecfe0ff2eaeb9993469bbcc421ff689469cf1f88f08feeedc5465adb2cfb2f1156e4b085c562c2292ea19069f65870492a5cec3f15092b3a2df4eb815ed7881b2697b5840f6e612b0a97c56d7d2588124cfe2ed09dac20e1b3ed467f693159f77a653b54fbfb2f9e648c777f19bdd42c2b3a185b239f6f31d97d260e1d096fdd2ecebdd697f61d3b26f2e45070435e01329592ec246a10fd545714199adac2c697f6cb2a8fde61a5feb06ed6172682cbe612b1788ebb148f83f097cc89967ce875bd731fe02fecaaf3052472dd5b5bc2158aede6bb80bdc4639e90ebcc762b2e84d38bb3a8986562029a2a5f14a9c563b4b97468dedded12ed274ada6eed5cd46012395f67509a5547d95bcc762bca1fc7c22e9b5b9))
(br 90
(pk 9 33 0x192c7118c42102e5ecfa8d6e51b2462cf8eed6a69f66f4ae21543dce298a55ef189fd85c0f9262ee81d1406025ad81f2cb9b7716388c0e37a9f6e83dd9798a0dfec420fe758e08744dce8423fc34d53e90fe2ff36617937d5ec713e0b80dc592d6b48aa9f18c56e23f72dcacfeced6a0fecb0fe86d23b9753766394622fe36e331a74d21083ee8dd2f33c534da82f3a2b2b8996eb49bc376baf3a5068bf1cb3fb891f3b48c4355b58ec61aad5962aa76b8f85d53a0b30850cd234058e2f1180c762bbf9c40e355e8257dd98fcf31c21073a72d183abf8d46d96f74a2ef4bec4a0e17ddb32cfba3786b1c215d8bde6b103ff6c9658a5ae3e37dcf689a6331c1fec96ab4cc8ae49a73e126e9888a3bd832d54e02e555a9a7386dfccfa50eaf3d19f67f666c93ce1e74dd9663cfdc874d7bf884b53337a69f8ba2aba849995c8421cd7c254b3a7f6cb694dc8c570e65da876086f3a1de36e28efe82d6bec66b71a1fb3fba7f074266e3f18ac59f648420db7c597)
(pk 9 25 0x79abae32f8c56a97404cb5db24ccb94fc63655ad9a5adb9872e9976bb366646bbf9540b839535b4e631a27b5a2abbb729c0de62ff772e97c9633396b166daeb95df685dee8a75acb2f17c525d5888e2f2ab36bbfec6f3b43f9d2ec77497c5a33f763cee210b5c737bcb92ebbdd06f8bfbb7271183291765ebaf30aecf2c976b97efe34b8dde126ed73cc8d621eb95da9c8a022a56de6d256614be297f3bd6918b70e35a2f90f5d918a47e265925ad997ae0e0fe11d41fdd970be465e0fe45971322f10bbb16b744207d756297538991517b5d057610a6b24525ff2ed42536b6fed9633cfb78b5e7727f600dff2cac32ccee49e1a82cf9be5d755dbac061d2b0af256b8c07c6ed12b523a02c6b5b82e1a3164b36b8b4462bc50bcbfcb9dd18538e87575aeb70eff61baf48c2bb33cecb0bb3fa9da4b5cb919289915b79a439cfc21dc5d69a6fe3389)))
(br 156
(br 177
(pk 6 28 0x108ac1c9eeb05152c67452098e66516ad476e354fc2b631b4354d03ccf05070766e430e314d7280ca399e078ea4e2d5ab3203ad5ca2b3faf3b4486ec77b8ff5bbcc45ad)
(br 145
(pk 6 32 0x498ec68da7437091880ae51eaf05691526a4f05d7703c461a99e0eb525bdc3be11feb71ac45ad)
(br 202
(pk 5 28 0x2bd3727a84fd1e1bb4938b639b43cbaaa4cf011687f6a35b5a123b5b81e5f1179aeef7)
(br 226
(pk 7 26 0x25d8da4cf03d0c57e37b826861a91584345ab5094b870dcaf4799a18640f1ddea63b7ca34a0b955db26a13f03f28b493972e5262f01bb44705ccf22bcc0f2fdd9384e7f84235b5a223b)
(pk 9 31 0x12d724e139533c172eadcbe26c30a0d024f6384ecdd60165e1517ddc5d938297c421fe24c72e2ec14772788e74dd4997954ed5d92621ad4cf8572b36cc9740b08eca2be19a99389b1997ce2ef6938b439974150deeac197d2847bbfa8ec6eddc48bb14fc4dfab32865f2e827664e8b5f523b0821bb8ec25f7f82d49eed270e8739fbaccbac23aefccbbea2ec9e8c5a199934a5f1d84821bb9d6c0691b6649ce97e5c0534ba31271ebcc4fabd0c31d1a3d0ec5bc6915ea8f2d6e4c9cad87728864501272a03d8c96ecbe13e15dc24caa8c52ba89f18b6025d13e5f76b305c5a9725d0c7a4f2a9ca34a7c2e7ab1dd97d773a3b7584dc9f87a2a01d76559f18ad49c4fb94751299d6f722d3d4ec2163bac14241adde842abb19cd60d03bb4211d43abb55e4a33a5c4f93fdd8eebdd3dc298d7425771758cbc0eebf3611dd69261a443a0f25a81b261cfc1727612faeebb2b61f895b96abbed3765c6d33c0ec60a2d1e72aa5da95dd0dc888d7a437)))))
(br 210
(pk 0 0 0x0)
(br 164
(br 98
(pk 8 28 0x1fdda6487e542ee5c9952a78a0b0efa9758afc6a85b4f7a1646dbd136658ae7e4c85404ff0ef5737eb479910fbd0febb8f893825d21926dd63b85b4fccc8d04a08fc3a375cd2664d696f749323c0b4b9582a159d76ac4421b3fba337e2b5ea8c5b4d37bad96fb0fbdfb2c85adc05c41b6916c6f6eb287836d279923652b06e2665627db7ed28f09389748e07d7055dc57421f8be543ea13b)
(br 206
(pk 4 12 0x419b771fda5da02dd5a8f2f750ace5f)
(br 90
(pk 8 31 0x2ee1bd1e14045e0fdaa729f1cc1bbf19b784f4e071f1197c9b6a0f837b574760f8502ddc4a57132bb890ac19d0193ac6185eb52513838bed23e53e47ba7e1d43bd323df7fad59cccaeefb0fc1f648fb023b5b938280c275c00b32b7a3d467d9f92b24ac18fb1c4b861fab8a327648c4775b8bd8e664ae74230a12661fddd2f96690994b9fb2c7a1f7b8944ad4ac15d6f8472b6166f4dee45f068f6393572da1ebd1fe3b35ba64ca6993a8f3a6b52fb0d67d46265921f7f6d24466478be8f013ccb5a4af7ace46435789dbc471bc6a656496b6753753835d70738b367da3d62d71dad537075380c1008d1ae21042ba0ea7588692f483a1d770e890d69fecd706aea192cccbea7155dc763e7f)
(pk 9 35 0xea6aee35abd36990ec2b97faa91e7016599bb5845a97df95836f7f695aeb160c43c4783bb4ccbec3b15d79db2e0b9bf00c05da271287aa5ad6f37e5830ac878b73287ded5203016ff3608f5a1d3b5e43f2643b768f97a23ff6287b5ad1dda879c1b0952e237d954af2d0f4d06ef49e1e73f87a62510fd687f6afec4c8de3e02f2e8c8f3784bad9637432f57715848767f1f9f7a907e14f9bed5b8e83f96de3791843ffb6a45608f2e02bbadc6fa10bd18eccb1ba16056c2cde46dd0031aef585954a3d845ecfb5a563ceb389dda2a6695a1f23cb2163a96b6d4bad6a0f322bcd82ad48dad1ac4753e42dbc239320dd77158bc444e3acb32df6172d4c2c341c230222bb9fc5830fb273ba310f650652ef85351e1a6635b0b0d72edd6a48deea11bc9d6a16b7bbda2c18edfd83887f11041dfdb52c775995c4065c7e02d770e9586e863bc91ba0dc8c03bf71ed0964888fe2f6ba08ac973a03436599233246c2cfb0e985827a31781fb562bbad592fec4617109dacb278997f6c96bb5a5832a453203715a26c2e548fe9))))
(pk 6 16 0x7a8f6cd8c3b5a2d2ec8adc1d47bbb7db1ced33230381f188ade8ceddd1a7d45b5e8b54f42251223f1a9dd6a3258fb2f279a4f5426f2b1d86bb5))))))))))))
(br 154
(br 106
(br 132
(br 137
(pk 8 28 0x7536b5afdf25713e4ac753b94961f0d298a6320fc4b64221d99cea7536ffa086e31685a0cd975556c971fa2fc29136e9ac652db32b65758864a664c31dc6ff7051f9ce2d3fe9489ae40f25bea8887b248ab1055386556db452d7df87d2408f1f91487c329a07c60afa738b50d3cc93d11b0e4a1a572e8a505ac94f6c670dd260cb8eaf0506ec72ab3db8de2130f3fc537cb795dcd67ce878ef82c5729fc773c7a930dc555e1b14db7b3028f82365752b83beadd057e29ae52619df9f22fec8d15c3492673472c78b9e35b6cde699ba5b7fc5fbe452f7a28ae546999e88912827feaeeffa89ff0d43977024a821f6f28cab6d1ec9208ca12b7538a81e67947c2deb60d97c96908b5b64ab3872987dbf5f9ff1b17)
(br 155
(br 121
(pk 8 33 0x6481767755a64797fdad06dba1b913c3d215596d62187c5d4d5e3f02f4f8895a56ad9ba2b42995b0b1de712b21e336858ef570dcc2cad828acc9db51444ccc81ee7b5adf9e6719488a66de6e94cd63794cff14cde86e790b25b9374572659def5c9058ef2bae6ba96dc62635a0b5c7daf8b82a4cc652259595b58b280f0c97452898e86e1593e57e30328a2b5325f906566ef2b6f956d46c527c9ad058cf9e334d5c477c31de5a121695856293d45c57931dede15a4f6caf15b6d267f8d489add442b4f328209b6d484e7efdbad0f59df22915bb103c33c5251dff22add44965abf2b189974b3d955b9e63dd2d8c757ca5bb94965d2281eff86e56513591c34e088bd7fcbfedd0dc95f564758e8c9096626dd3742865bf5cb36f788eab1f)
(br 123
(pk 7 21 0x5b89b9d376ddf25616fdedf8a7ff024ebfef904f29af9f5beeadadf31b16bfed72eb7ecf88eab2fbde95f419825795ecaccb3bed13fe7cfb92e392657a99f5ff7cb1d94211dd6725699898af32b74377c9ac94744adf461c195ed8d7dd1f)
(br 115
(pk 8 26 0x5adb6b2a4c52191ad565b9506c7f8de671e56f374134dee2a57b9c3ff6c4daff99194752927ae2df74d6298d7f25622635dbffc6f156666c2dabd10f4876b39c96ab21ab999bc14541d142d2b92acbfe57b2a8dbe7bace59cee3904b595e56741caf2bfc8f7b76f1a8b706c5b0d4ad6749a8ab606452455d5625646a9f3b43d6719c6f228743bba565b2bd67db0e8d473951be8885fbc2bb7c6e3833bccdeeb7c9b833ba56f93fe0a4f857b61599a9c1df2541ae398e63b2a4d6b6db788aaf19cffb982db7a4d7237a4f9e29133bf15c57f91f)
(pk 9 40 0x8e779ba5baf6f152dff7853411ad0ca81e67947dc15835629d9cf90ad1dd22653559136dd7c726be88850cda08d5ef55887acea7bf4980e2bf12ad7c91565545ae2282e7113653f0b6649c54d982690aceff992520e3f194a7bf3276d05b65b939df2dd0549e305f53660e5755b7526f959d28aec67a0df1366db452dd04dcfe753b5ab71e42106dff89b30780fab58be4cf1ea4c1ce95e8d95c7435ffd8df346299f5658dbf1d4dc759dcf2549ed87c560ee64e31133ab153779bc52b7558eeb16dab38c18741e9b9357cd6d6e9cd4e1657b269b11c5339879ba823b294e68c7f4a3e3853ab820e2b94cd6298ee35aeaff83af81b077af6558a9c32b58cbea28ec6dd5d41b3bc9aab877d7b43d87ac788398dc7df731bc5f572a29913f95398fba6e94ffe0ef79686b03df2728d68c9b8a6aedd56c3eccc6445693450dc67))))
(br 94
(pk 5 16 0x7075e5766de0d54ad6db0e8ff6f1215c4c9b258e89068f25)
(br 161
(pk 8 32 0xd70ae440c7ade513228a58d05ba06a2ac76b910c8f4576b9acbff90aa8c65af8b82b9326198d7f20b4e22e42da3e4beae4b9d7994718be7c4cb9eb5fbc6d59d7e2a89b74a3e517e9e1917ff257968dd53e56f36fa2ab3baa1934c376f5933f26c60a1c0305649f26ffe2de5ba8baac1d26740a0e238e99b1aced80bae1115f96e81439136e98e7465295398f643bbcb7e195596cde463b79ae0b054d663ee865f5bf55ab6226dd7d0773d62cb670aed8072b6f8dc359ba01b296ebc2d8755cadfbc07f79d5358ee6f0ddcf3297c131c43d89c42da6f2f8a8d627d6b2bcdc7cecddc9d5b2108b62fa9f7e057be081f740b8ef95f89)
(br 157
(pk 1 0 0x53)
(br 113
(pk 7 30 0x8ac81e0a74fa0f24b653a7e76daf78d672d89bfca283e71a6e5b259cef76516b7e043b1705a3aca1b57fb790fac5ba1909f0a950cfd1e4698d6d987a53e890662e390ed908a5875e67e4ccaf6099f7de59b3b7562dfa9b5d562fb7e9a4a024b45d561f0511096eac57e17ff55b035656359def55b7eb12b6dd0c8a9f366ee5b9ac7df98293)
(pk 9 27 0x7ce30fb9ed1ce73185db64bd4ca190d4317e631bc6e739a61a53db31fa85bc98d8e3b612f534d921aa70726ab5958ccdb22ab0eebac5bcbe97e359c41b837125f87d8ca7f2934333029aed504fcc91bc95dd5cd72b63587ccc12bf08e34a6d8f7570dcbe1f332dddfc4dbb5b5a1a591d0e95a5396d8605606bf03cbede4031f410dcca19db4541f0e2949fbc0306785b4ac8befbc5244c8e44e360e9de82daebd81e4f5797e0b64570c541d26cc80d7ae4403bb93fe4cd567ca99f254b70e15e48112b5dc9e0f8d7eb13e775bca085457b3c7f41590cea09986e0693149741fde0e95b7ef553eb96da26bdb7432296f282bb93d262a5d07665c196e0b6cdae0b8d1415afdb63abdae6a367cae23a266781e82531504fd0d228088cd04a9baebb94c4716edc2d9d417d2297f172c9ae5b911f8291b2d8e4137708a78bfc625632ff3ee52cae82df5ca62d95dab17151dd04252b0e075dd1b298281f92ce48bf633a49b8fbc532fc5b44d9922a5b180a36535ed75729a629591dd2def318555a1ac5bade5ae452ca366995c568ba4ce917194d0d41078f)))))))
(br 137
(br 124
(br 123
(pk 7 18 0x17e822ab96b820d259635af55705741f91c824e3dfed7f926afa2c7e9257b8643a264c984c81fa436b3b2db624e4aac2d41a1806f5bf25126c54c1ba8b489f63a0b06f0c3ea306e95878c863b9eafb77d03cbea30cfcbff772af79)
(pk 9 34 0x1e9049a0e5f59d7b0dcd372b1535d482531926a92451faad8a075fb7909e88bfc629ffcf926ea7f41baf611e0a9ef54dbc96f210b66d729561c0fee4b0f8a7ae2986e7ed245d73f6d7fd8a0fc1fa4fa5fb795eee4d269fc8fd97abade0dc520db7e323fe5c537a929a6e72dc531f852321b57eb90fb95ff62973a65d8d44dfa88fc32b9491065dcad295a8f5c87d8a5d63512725dcf61ec5051563590f97ea3f2691067ec7e1b97eb3048deba6fb1853e78714dbf493fe1e43fd4e096f65bf6f2c63ffec534d506f4fa50badf866cb5d447ec555fddb0a7f44716c6b46ce74d139921dd05a9be5272c976580a1c29d2b947acbe40b8dae0dc67e99e2a4aeac30fba49473413491c2993db8d6bd4f0fb2ef7afc79411ad7b299f9c292c0e324d2d729f43e862d1ad740fb2e9e1f33c775f8d6196dabd8b4a617796b9a7fec6a21481bd21953e1f1dd0d47f264d90f4a9fb0219b49076955a1be432699cede54e4c86ca6d9b6fec94551e451fe1693d1ec64b355624d882ae6de40f5339c050d6bc70d31a6a62fcfdef783db14fe8f4320242d26b1329630c97de5922d1a02be6f52777))
(br 123
(pk 9 36 0x20bf61944e8b747e2ad2e22d0fd28540f41011fb49a57e4e1688ea66baf4a62da8d945142b8e498f806c5459b21d9c79168426651b0a563ef29f489642ab2fb6d7e53ee80598bff91a4becb55a892d7f046d2e8657a28f14321a36bf255e8bf7c9f99a0864d666c5a2fc0a4236974326717efd8d1c965f016f7bd62de593262ae4d4e5f1532af689b75624d5d55be1f2516b4974323597e0234f90ca98706287d7e048a5357acff289aadef58b7417f1e1e89ba324dcaddca30b6a7d67538a5130c87c6fe7fc86a180b5524351dae2a068a602476dfcb5ca38aae837de8db7958962f906d6b6d94d7763afc3387c5b1e28bde4555b1db6d71fafd9b61e3a623b7916c54baa3e3f45ed14159c543e5f973d25df1c951b1f20eb9d168f5e241a06bdf44a6dd0e6e8f81f79710668c2a47ff8a606d4629eed58a6ba11c1e27c731f5bf5c93128d95ecc535f5ec666f0e9a9fc96f05ff15fba27d6b41755676dbdec946e883fbf6586399d14fda0baa12e2db25d2b149)
(br 115
(pk 9 27 0x114e63e88aa773084ba0d59b81d7c1aa5819b9ffc7eecaee077c9146ba20d545f2b3548a5453956ebe45b2dc7dff2bd1577a7c976b88e287eee7a47bd4c6569b79cb3e8fd8746d2e7cb313e7d1f35f14fa7ec1f4c329c3be59a6f73397a42c3553e94d73df96b387d7b3f7bf1ff41595dda6b39a77e7dc53e7512ef563fe0afaa7416bb5aeaa9b6969bf63f72616da4f9c6e73cce242a6b388aee7fd998e66f9c53fe176f8a914abe53ee281cbbc4e894fa8f3c33847451154f486c16c530da9b0744daeb38a9355ea867ced30dc640d6d3f96fd56933f63e332282ac8a60b671274b15ff510382ddc1b8feeb7bf6535edf32b387c8a2ae7aadba16ca7a58ade40f05ae1fb0e1f6392b15bfb22f98b67e49359192c5f2a235e1e73c1cae670cfe0c534162b9eab69519be11c0ef9519369fa511dcb4b9acaf6f922345dc29f394e1f3c844a490956fd440bef2ee3c83e37d233de5623e41c8c31669ce658b48a40d877ecf92383587323774311dbf58a9829a3560fd87b2ba9c191455358e1bb48288db9b60f2e1de15f27ed5eb7628a537fe80e45f4bebaeb81ca6a782bf)
(br 78
(pk 0 0 0x0)
(br 116
(pk 7 31 0x5914cde49c03c5e0cccad6eab7ec5552e7af43bdcdb64d5ea457e51aeaceff8cfee38fb94fe4228a2fca877c71eebf7ccd0e2f502bea3cbf348906c68dad6de57e3193a9864ba69c33e59206ccee2270703c30fb368f930dbf7a3da7dd4ea3155b9deb5b5a19e4c5ade534f93bab8a609d7e1dce0fda56b6dab89cdb2a9a0a4f63a4823920a493d)
(br 111
(pk 9 30 0x355d7f6408c18aace53d79f23ec70addd8a0791403bf72977b74987bc0b6d217ed4cf94a3dc732ebe51b0fd934c307c42b26e517f4e079156e038ca72e92b9455130f94ec4b1de453195598ef6d26f22b974f886a1a8607ac57e2f4349e6f4deae09574fb94ba358f06cdafcada5194d584208775133274d1128bb465df74d3f931b4acaf69b26696f2dd593780b6dc7fe19128654c5bc4d6773def3dfa4a64124e88d6bab6eac03f259d4641ab694a5d5b6d2021f228d6a7510d7640f5fbf61c32d7b187ca6d25f938dd55cdce29e2ac381f4af96e430fff2dc5ddd55bfe54ff83e497a1e594a6f26891b3ff8ed2f568f0422e4b74af0d80f56fdd1863bfede5753a261fb7b2697f67aaddbd6753865567ac103c3ebda8f7e925916efdafc8655136f2e520eeaf6591f175b2e51a7c87d7472bf61c83a4b26d299640f573e5140e32ee9077e2ea98dfaeae61aa6bd469bb0d4fb17fe7fc6f82b2a7d0e6e692ce38daf7915920effb943e0406c555d64de32255cc8392de4ca532797)
(pk 7 24 0x2ad97536de4f3bc8a1f25c775597e34fdb48da4ba9b8a6853f9c6860c86990606cb792fc29d28dbe4970ca4dbd8d6e14cefb3b637b18521f13e4b13b9108cdfa63738ca552fda5c6749b10f865672fceff279474ddaede4e0d8aab6903c14050219729fb6927ade5c9534534913f1fb803f7fe6302b7bfef7ac4e7728ab75eeb377)))))))
(br 157
(br 155
(br 174
(pk 9 30 0x7bc325f73caa3365ff7aa95ec087defbcca73ef6f506d5f7ecf7c166553131cfcd9ad8cbcdbd57a8a7bd9bd7319defc359a74e610d8ab622b10d2619c60cb32528e56d7b074cb74ee51ef2d9bc475ed746b592261ae9df5ca73cb633190fec894fdedefd6212fbdbf589996247822f7dee54844758acdd465a5d703021fef12f2474c2b4131dbd562eaefc1b2a15b2c357b9996d5b5e6acb037ea333f0a1eaa416ce9bcd5ead32a0a886bfc21ec2dfd9ef51c2a3f2280ccca3bfb45ec48beb95b32c57c919c77539fb930ce2e5bcae058ee22b0b6593dea086a9899135c8548f8c56c97d7db389bc43e08b916fdc43d04b9a7783087f12e5a641b3cc767d968b86a6ba9c2145caa56d1456238e6baa0e6c6539f265539b06b4e0ff93db35ec49ef5df8c620bbf362b45dae2a73cccc986e33fbd622c4ab0b7a85b648ceca1e53dc98586eb1f35199d3215a4110f55378ce90fdafb7e34cc789d6d5aa34ef62af3c1c5f5d084132f6962b8b6d3622aed8dbd267b7e5658af6899bf940a1f13115ccbd4452d9bfdcf3f633da60992f1869df83b24791bd9ec674c4f8264b79a86e89b969ce8742d864729d330ad15d3bd5ae8ac7dd)
(br 111
(pk 8 23 0x9092792369057c558b9a48e6f20dec45c4731c4d2158887955b632b4cb67432a42b72a87cb6ba0df7b2dd91b6d8ac9745b53af602c654601bb06a71d37b8a86545626b0190fe4ad5255ed9b5cd8d4ead87079063ada4dee7ced6839276e53b1a18e6f707bd97b6994f4634d5b21fbc555f31c4c44dbc5364148277b7d417f6db4ed6c212f95b53915ef16dad5d1747c6b34d8af5fb04fb196e3ea365dd)
(pk 9 22 0x3bd3dd3746e4afab2550700f5d9639775659b5ca88b682adaf61599ccd9490b17467c61f6b8ca083867dd226ca1ae42239173b2def6019b463bd86547bf2bc9546744f972bc670fed9bb8419711b875fb0cb7b37fb25878bb1351e5a0c2171b1bee7499b3f6b12b8acaa1f033624569659957b56d8e22e2b0f95d6e325d40cf7c73f601d5a898e9e496e095bdac9572b23a31f3db66fbde9159bcba678a8a4d38d64b1d70faf64736d34761257ab4f7871a5fb5ed726dc4c8be49ef190da5cda1fb69c94160db366544c059147ecda123ab96db4ccb01d182b8b86546c6030fb1f764c588ef216134d38371935c3211f7e3b3bf1ae43f7626566d6a8264b34dbf1b4b60dc07047ec5b5d077d2be1fbdf98cb62aa72fac6f62e9921b1d21cbd87c55af64826b34b5c1c2d8cad566c6bdd117cb0c88e6f3397b1b434cb7131592cc916cfda09a6f781e455d12af985135eec46f9700f7bdbf2eaf66ff5aa6996c1b91d729355154381b96e9c252b2eee9d3f)))
(br 113
(pk 5 23 0x7b948eb6c6b25a099af65f1ab5c3e9b913b7697ed72e2bba2e19156351)
(br 161
(pk 7 25 0x1130e1ab7dae3f63df132268a474108fbaa32ab18aae835baad81f49625b2266b0899d8d152a8134e1218899acfd8901519558d98cc5b01de47edbc86dd392648a97789ef635d4d356db693deb65565b0b6c551b848878a493e57f6a70ede5722d914126b19)
(br 188
(pk 7 35 0x538a7d9856c9b0f37f8dafec9792c2db728421f4845835397d465e8dd6263db40439621f19f7443c8bdca5dbc9858cd34efa7be2e21e6bf2b2c06bd5317285b362eb4f8cb616ca45bb313e1f0dc8adf80c5b53b7575646b)
(pk 9 30 0x298df95c2633dc399503c42d72d358a9b94ac34a7dd1dc20af8ed8c2a6dfb952114e5cc274774125b18dc82e4c0ad1753db0d8538da5b46db639e167a45321a9f20c0f6b9d5ec4751b796ea4c04ec66158dd2e12523de53c2dfb5cbeb153e89a4c2452db6f2affa01b71846e126b92ab1d2a65534c327b2c061b7e85b3b096c657770db6e15c5c5366ad80237e55ca239a607809d53954cd4d7415af42bef72af6a65f53eb149b2c3406d745df5468289b792e9173a679217b1a699d14db6b72dc963f3acb7d4363d2c94b99c2c7e96cbb8dd8c7d644856220ab777d24b5aa2b66d2dce98bbc997132f6ba2b6dfe02530e3592e2b83e075757895546b66036581fe85d89d9b725d4c7e0e878b87423a59d96ea72b0971abe93c36dd64aa53154a69629e58ac3b1703658a98ac497b29d7bb10ad03d136595cef6c175987451130e58b313e9ae56baf633d2ab50c9a8767408bad7298a67719621143dec6b0358764fa3ecf9136fdb6fa1f6f29c1c47d2122b03e31949707877131ac1d62a785fb)))))
(br 162
(br 143
(pk 8 25 0x5fb08fc5f8d64f16db61d5d46b728aaf607dd6b9efb111626a6a30a67d9721511845f873f1f0fc1d2694ea8137bd26b15187d568614ec07368d62db89948a1b64e6e58b6c557e90aad26e53f538b6af44c475ec6b5ba8a08eca4bd83b18e94d7a93252786e5fb248add92e2864b6580d7562ae54e290a57e3e15a289927babd8ea08b6538b9843f0e9ba09293df5af2e14b9455f472cc29856dac55ba8985a6e2d59c43c546b5c88a4c52a30d06d173319)
(pk 9 32 0x29c61a2aaf72adc7ebdf70fc394f85f8a8759d1311c29c62f8faf67da7192bf58a2602a7b7b22d17e35d5b3088dcfaaa1e99b6c3e36b951b7d0d1f8bf0397eaf25a263f5ed1bc922b943e07fbc40f9f17f21c232d7f170521f48485951b5c4736bb6d1bc73eace2aa619a8ac5170d32af6dd6d94d5b2a97b51016dd9932f435b7688c8cc66c53f47d56cb019f709ccafd4f99e23b75aebd8b62a19c6152d50e444f8463ccdc5c2ffee38bf53258e6194e2fc3a53ded744c33cef67c5f996df15ee703228f251b47935e9cb9872be689ba6af5f57b416e57bc8a07913d0bf29a2878c595125c60e34af8bb08b7ce791616581e27c790d472af5394d7e67c36f7b75cabd9372d9f9f40a4cec6989a32adf34d13221cbe27dca1b8a866bc5b53a4d858e1a24b759daefa1adb72ae50d445f8fc2da429bb6c940f72af6a6a7d1b25b36a758adc05ba89d904cdd120e7471a263cda4c06cb45c3716d1ec70925258ed211f94df4330402190640556b932a8c765588a057e6780438f2cfe15b85b2b7440e6b41499294c254e157f719d0a97))
(br 107
(br 177
(br 174
(pk 8 31 0x6f2e704ad24346d7282acace2a44c146d59f1c72a724cba6265c0f631113bd4c7f4c78a09f157a359673a7f203726f79a7a431fbedc0f2c74f12dd8af5dd3de5bbf6378c89d8df2c3d67e78329363df856e2d2bf3de06b6efd96acbb0f2b82607a9c94b71add44dca259388ace36acb196fbf01edffd39e1463273185c53eafcb3fc9d87ec36f50858ac6f96958aa98dbf55baa5fb4b367ec3b6297f672cb7eaa69f9cb)
(pk 9 28 0x1bd24ce394b89c768bbe80c3ea334c56d625f95579d7b69127e5879173386e45cfd97bcb7c876364c2b972c41b26bd90524aad24f4e3619e6926720ebf6d2a269891545693035d1277a0787deab10b6aa91ad856c667124d64191bf90ce6f69a8c55b180d7b930fee8c92635af6c746d1334c35d155f11fb15a0d5b2d7b3786c847ef4837c3dbabd628920e1a8f53ee55ea09d590ed7e1d0a24fc8e45f9211b9389456aa1d8ecb81d1e1afaaf250b69557b1709c27f96918ce6b7fe9247434d3368f0796369a6b2972533833e59543e0ac6dd24feac9f38a970d5be327e37b7eab0cecd81cde6ba263d896fa42a35b8a6b2c9c1fa316e078dc6b51b2c1c929af7ac5756fd563b39cac3b02fcb4a8f194f8ce1966d8ea3fa26f9daca9ccf072dc4a5cc6943e73d74cad213e9d896e6f33997a58e2762afc1251e78ec68676991))
(br 172
(pk 8 24 0x2fcfd9f1d45d741bcd2f5c53c9a928ff037249fb36277c9d8bfa20383dcf2f4767e2fce87e9e33693171c6d5a273e68ff690d8772e07e93841d174ba0a8c6c7c93837491d1fe3b41511581a0b12544ce122fc55171db3e2b0fb19c4d37c87cbf1ac38d33b77638ad8ba66d773395a3619d1734dbd4619d5cd23456dbfcbbe3b18f9cec0620c7e4c13f117e27d6766dca1f7f66b251d17f2e1582ce7f8349b3014a84a57b7558eb88034b278e61db9d85172b492df1dca15c500d7e1abba98b3d137fa4cb9cdb1a8cc71a2b0f83595d587ec65b056c6f95953aac6e0607cb60f0ffd266157f62772b1c35675319)
(br 192
(pk 9 27 0xb71afdb6d538b6290ce7ec48d65ea8afc5fb1cccad8d7727ec2d3fd5aa35aee2a2394d87a262276517d15821de2114a59bd81be128aee24fda0928ea4d87b1ccf494577158ba88ece74d03c8b3e7190aceb547e590842413bb8bf33a4c5fa50d435ca530e53acad5728d68995c0db2a6368a8ba1445ee0f2e3de1c2144d674d412549a5cab23af62b460efeb48f85361e7479628d6f72fc7e0ea7c3a0ebae525cab087d6444ac35a4d8e2da2ed2975187d7b298c85b2fd54af30f27a2e1aa989e1c0f258e6a28dbe8af654e8983a899daac3295a69b6d5cd9c4b7b0aa89ac7066704a2e66932b6fa8da5f497b59f1caa44f5788276e72b337ec0792cd22397608eaca0b61ebdae5540d9fba30fa484b212981789c4e62aa4dae43f9725dce0dcec07538ba9f7b85b2997e0eba0b692324107e2e6b06688764435b30ff9327)
(br 82
(pk 7 30 0xfcec2fd6a9af156e3afa767796b604da0b15fc87fbf37a9f044ec56e5ab289b463c503cf9b277a0b13ea2e56606f2c5fb321ce1dbf7d11d645fcb8ec57ef25c3ff99a3debfbb956928b9f2aa899f37b3de3293)
(br 206
(pk 8 24 0x92372fced45e0da5f2f534cf07d51eaa643cd32b482ce7afd2b726d21125446482d9837220dd0606eb2bd9a7cf3e70c88948a7720df883b532fc5f94ae5a51365de569cfb9877ef5580b71595785b495b8f878370ce879a5774b889063f65b1cce1ac9092145f1dcaf7b9e7be5a26d673debaa66341ab0ca569171aca4c67c9ae898e8bbde02dcf37a8aeea714e69552b453a4b5534aaf7b473df7aa7c4a1ee78a4831faee8b8646e06ec7c6e2f9cc637a5f498ef42394b1cf9d175f84e41a2649115dd45ca1b96aafcaf2fdf38932e761b)
(br 92
(pk 6 15 0x220ebdbb07f27ce3364943e2cfc8513aea19d13073e58f668873a4037eff2a2e712ac9d0e49373d58b57e449a9a483928acaae21f14e3)
(pk 9 30 0x29690c867b2a7c757b18d6e7321a33a2e664a5774994dbf06753036bf6ff48a26b2fc263ab9f90ad084aa7ce90aea56c92a2c75ba4c52665a1ee565b7f671a4a62159c376878163e4d77b06e3ea7c3af92dccee5658a54fa89ccc4ce98c6bfab01b5ed4d7a6989879b54525eb32c3c49970ad5453b3824a9dbb152ebd1d416fc528ba8aef8ea7c78333a4dc4765ddf3d588bc98fd772ebdf43c19d92ea2e3ff9359a55ec7088274a5d7b2f6cb2c2b3a1b6fd4f81bab2094b43d46df0ba29687b2d27f2bdaea7cef55ca9f6fda556ad913315135efc8a4bd8b9545d358dc1f8b9e78d787b43d21f95583745cce65915dd263fc33fa99b1d28c7175292fe44429a2bb9f3a4a663ab5f897c55baeee293016df955563e4717e0486ca421332b38edbf2ac526610b0f73c7f8eea9036eab9565bf33246a842c7091fe9710f075314c29563e190ee9f44cc73383f1738e90291de7f60ccca26aa476d0f0ff338643ea7d577234b1aca5c4e3b2386587b895b14c244ca69bd303c75878ce370fc981b696fd5669530499c3219cad645dc3e331c987c7605964b2bbafca66b0ff30f19d4c44cc3e2b9578c0f258296e6b12d743655872c8cf44125693ef)))))))
(br 172
(br 97
(pk 9 26 0x1cf878283b941c85159d531acad8643b046f51b95c50c54725f0766021a413095fc91761c51729258c1d21f065f9358a693ae1a474ac1c963bd5ce74967c56f5d263581714c56105f90ad84082b4b048346370742dd9d040f28c6e739287d25a404721a060f8accd2ed2020a4a454f0a65396cad7a4b2df15a4ad32c3c475181b3580c1b6ac7d1e1ac5013b1f2045b27aac0627c96822a7cb31dbb835809557a3c9ecf8ac32a72980c742bbe43e4aa3494b8ac322b67070db210d7556bd1de8ab551f8407b32ac362e8153e124b704a7396b9263d032f84f8a16ec837bb9a438693f184e22e37f83cbb878af5ae2ec31d3e40c031a4f1c84eccf9b200938e914731dc34bee7b5c9f2e25ac44f8da0a5f6bb3e7e72ba3c9e3aa72b0dac62b3b5f81d697ca494d062ef7755ea8f5ac8ba50d054b95cbf593df186415a50502bb9a667)
(br 173
(pk 7 23 0x5dd7e0dc3915a9d34957f4ec5337f6e7a9f72a18a8107fa9f04c3ddc4738d1c22fc68bacfbdee54d0d511e9d8275faee0620c652617e4e9e0dd24af33867c719867e6a48e4f9273486c3e56c1574678e2b5586577498393c06d3)
(br 92
(pk 8 27 0x16f86b41a36b282a271af250242a920eca19105254d982120cff0b71ad0592c6d05ba6f0b431d2a8d8ada8b2e386b0224c9876ee24a7885836060962aa69747e10154f1c724f090ef5d524320e534baf64f2f8e5c59a4c0465bba2975b11b0d80f774b925150dae6b0537f9294f9b0ae6b56c16d9506598998e2a329301fc82457bb8ff33807a364671064e1931e5c2406f0693298d1773fc0fa30e59b0d21891f0e786c5b67dee9ae503c832e8ce92328a61535ef13eba9795362ae503f086ac83b14751e1f4b80aee5619b6d33e924aa70551092d9f7faeaee739bc43d8ebdac41e64b6830d138384dc984ad65fe016662b0d973ad1063e56c75b49b2e9)
(pk 8 21 0xcc5f8ad78422d85709671e8a9c940aae9c8ced7070a30d1091906ba2098bfcd864944716c776392c5fd3ddc29f08511c0f45aeb7d2051ac7c8bac8d0051bf93e54fb14672792eee615d0d152b0878656762a697e0ed25d0919d272e530ce190dcef258ed1746c65a219dbc9974b383c0ecd8292eacf94f22e39adf0dc09531299d7a57dcd5b45a27b9d3473a4c29ef3981f6e070cabf0959cb460b633a420c6e3e9215025a5341e14d479ce86d7107174df3e40c41a53e468ade9279cacc0e2a927c92437191170e3b6911d8a49018b6977bd34323e59c54a61f339327))))
(br 92
(pk 9 30 0xb72287cfd81e67a0836c9acdd30d42b86a6a70899cd233a296f042aafcf9296e5e71c482d1335468db1853120e2986c670fa8d8d1b594dfa0378f251e513f6fa2b1a1bc8ef93a1d021fb12634495759055314da7e44522113a0d038e5d970456762a9b22a890b19c75c55e258d1b01783430fa8d929e273dc4a93c673838e89d7a454d4798e18a71b03ab964488b9b33e3e3dc89acab5ba88e8b394d5c4915fb0d605463f6561546ccf961acab0cac58da5f54c97023aa21a275505673a4a5cde93124b79715bf64b9bd3c535500bd1cca1e4e2f79623cf32fe50624df2b267d65b6e326bf673e5808fd9d478d6972b8ce1a6f3f3e95c956b017bb15647127a205728d623f27cb14ac358d12526fd8f75325431acd244e778367d04354448fd9d03)
(br 123
(pk 7 19 0x74b276294f8d7f213be749f23e2eafdee00d252835fc87ca84b0e041d4913e5624947f20e321fb0e1f0c8bd03f2d25d368966807f44af75397e76071a298d67cafd136fd56b164bde1922b95a4961a44168ce02d26a3278f)
(pk 9 29 0x25037aac8bf2afc844f43509f945fd39f28a13f109eac5d026289d2cfa34278f3f63e40cea08aa68ac1c0b2e2acf442ed6df994446b24ec84f04034a0ef94bbdd3474672fa482bfb97d37c571acaf6f5158da824b7c82bbf6db4149756bdaca0be5ea922fe9c2be7b14043d15c39d156921f3991ccca0eb2822a02f92fdcf970ea095692f962a4d287edf6ac8a5f8bb2e22f5011db1017e8e808e49a561a92d5ef55be82c71e39ff475f2f54783a0965f32e1d2b1a17ff2ab15bdee524a4d6289af623d19d84e49111515bc65f8acb182971d15dfb19c3748111f64be50c79c62b9569071d0f479072b415be4846d25158ceeab0f597ca08649359d4d7b1fb3a601746099676508fbf12839d08fcf026ad8562380d648a6b39e02d4e4a15c15525ad7c2b35833b6ac8e8cebda8f25243291af14dcf0fb363597efa6c511c9c29aae1995879541bf7b893a9d4656cc6723a338d664ab8ecbe2fa4af6f95917e665b6a9f6fc74c5ab0c8bf56d132faf6b2577c8d6d269492224bf608af25614278fcb)))))))))
(br 98
(br 166
(br 137
(pk 9 32 0x198e6cd56f7011dd6b5d433e23e7393f1a08b24688ce5933b5192cc676b34a262649e802cc532a9a1f1e8c468fcf4230f3787db2c93e19912288fe41f38852343d4f41b501c55af6b0c6214b313e62fc94ce3b6a24e589f21baac7a8b1fa70cd83bdf16cdee8f7ca1b5d42b2db972189cbbd086af4a6a2dbfa318062d9f11938a96b42db5dd45f50d65f2aa14f1639beddcbeb224551ea08c4bef91fa9c7e79732fe9971e5ad092ea611bbb187f64221f7adb360781df9d6a732829713be4b74f188f5995686311cc46975a88e22f95cdae29e8d903cd0ddad0893e11fd2f9f7143e53135e5d42707db015084f1e49e681c7c1bfc8a6de415a8d7b8278bd70ce273129d8cf43fbb9164f224122cb1bb8712860a91094bd94a25c095e8255579394c6e5f18b3e73dab4713554627e3399e2d1dd7771110e7abcb07e4fee6fe9c16dde3c536f08eb846196a54de4aadb19dc52ff4cbb236df66bdd4e36896ee2d1eacae653a10de1df4a6236f2b122eac22731756f6fe9ca7820e7365d0cc5d75b8df64485)
(br 117
(pk 9 35 0x6e1be6f6db0f2537f87d216fe9c8ab9bdec56b4499e39ddc23d70d298465d03da38cea31e477091b65ca7b112af85dc204a70514a42c52f8266ff29ac4463b86a3ccf27ccc16ec43e51cdfe7e71da8ca63c89ee2c21a124d551ad523fa5dc098b1180aeac4be536bda88eb2129b412fa970a392a1a574a6b980851e86ad68f5399acaef0412f9074b6f2ab068c25d16c477caad6f94feb492daedd7f604e2c9437894dda9574e338f49e6dc12a8e718deb5521228e62adf9dfe5d25ac5c5bcaae9cb57ddef1b4589cc381ed625963ba367141a3c1b84bde738b41aabce45b50115b2687389553be4e25a3b9bc6384d20e1234fa135e413e45225856a5f1cb30b41ec9eeb537f838e6823bad63119c35b61277440a82bfb06aae6cb7bd62de4a67eb55d78829b51a0d5520b14ad4b40ddae7e7d157133c6d02bab6da38b5fd82a2e5c0df91f3ae8b6db8cb94dcdd9f03c960d2d053fcfa1a6725c7b5e0a9f8f4551a942d4b9c916de4a6ab4ba7975a700a3c3db52e9bdb6530e3e46d127)
(br 107
(pk 9 32 0x8b37115055aa431df521b89f4138d128da9bcfb34e256538565388bc734a6143b8f899347b58fc9633ec916ba0905870ae3c0f8a03fbc8f38d3563f4ec4355b793b25b5ccce9347e5338ddc7a73b3ec543132b58eed1c2222d57c5f4a6af0e9acc57ef0447c694ec2d729aac370d4d458ace41b9343a785acd07e223b47411c868774f15b5d0da937e9199bc454ed7973899b5c14830d538664476e21d34de971c8ad28419cf8472735599e3d132316968e2a3ba1bdc6d2e94c370f9ce0ed7054d97479bc44349e4e0ef5831adb7906c5d06dbc9febb8a2b985b5a3928f50deec5594787c3da94d541ba3cce5e8b9f15dcaa33b9e3a9768e5eb78ae6b1476245113ae8e8ac97821133c6b57d1286e1cc3c3b47848dcde41eb847077d25aefa43b33078536477d38a735bc217a5a9e79ae7b8975b8f51b52096f05bdd41847a46e146baee467141af5463e2e847296da1f5dd5471d20983f216fff9)
(br 162
(pk 8 32 0x1e83fc6a71459947087c93ed792c71c3d0cbe8f2227cbd6b445c23e2bf8ea422fa9e28914d1e87e2c5a1108bdc38fed4f70a7e850476694332aa7659ca08486caad170cea5cb51dc9478c54505f54d95c1b42c959f20c774d519c4f7ad50b2d4ee2303fb8ff29e59f4cf5a38e444b51a1d43630fa8bddf599ef61fae02a7eb5a92709a7eaf2f86a02d7592be88adabdc6e46c0e7e22a71532bdcf7663a5e9c9961529f0cc65359d62b7fa435acb99bd1c32594476642c667fa5c964a379e550cdbb9b7bc376bad4af224b1513ec214e58910d963dfaa2232988996955e97093b)
(pk 8 27 0xa2cc940f1e562c52f98c88463c7267e6e1df44292c676e2ae8a684e13e69dae1d6ec896c25608e1f0c22765161094dc563b238623716aa755b32730f01df891c79665cd03c7955a90d1c6a84b178797c538c8b0e071f64b4b308e8b3b0ed35bfc5d43278695847310eec2128899ae366551dddc55071b856c559558906e465a838ae09045527619709eacdfe452fa6a3da9330eb7f26197336472ac3627aa90cec24551b9c429f9bb8238caccb820965adf4791c59d0cd04c21cb555157493b6d0f8a9c6eeb23b09b17d3e52e2a575ac723692d6447117d088adf72d8ce24e27d5a3c1de1e375cfc3f63696b562dfaeb695a3fd7a12551d8b6b73353)))))
(br 174
(br 170
(br 132
(pk 5 15 0x33713c656c4609915041df492cc6fc20aa10ad)
(br 182
(pk 6 16 0x9c66eec62b0d5095f1e21ec50e8771b8a9dae0e56d04266b918b789f285325b799024ff2b4aa394cf3a2367038e81)
(br 188
(pk 5 7 0xae2a26548a57b3c3c692bd83ec199826b39bf3676b6e5)
(br 92
(pk 7 26 0x4f156d4cf4adf6157b1808537b6d6b1bcee973373d87b43ccc8cec526eb92e840adb11d5e86664f19c96c511078f054bb8925e3f4bd6c350ccd142de6c7da144d8c2b4172ca144d847e66c3c8a1a33b18b06dbe50b62858ad832a56d943d5fec65511bcc8fe1509f142bae8f0739598169d13b39a59609d7b72cec53a2bd6f824895f8d7707c536cff03c7a9c0474832b613)
(pk 9 33 0x107b66f2ce194fc349e65eb849ae2a97c5348dc974ba108c41e2ed9ae4d2a67e7867b72104c5d31dd25775aa3c4efa971325da12599e934ed8cec3cca1fcf243ca799054dec5a16d8de4f6d8da5ad83c6733cba360de6412964730f5084c7d2303c6725b962644f3661e210884f42fa3f335dc2a2d93d24be4b56c1deb8b655b7025bce86654764b216264c56f6b51e4fb386c509c51e714f25bcd4cd9b08467d26920f6c74c3608cdf422b0d7f6863a6c2056e06ce879c4cb884202f32cb250d21b9ab761e3a3ccc796f6b314ee3496cdfec50d21686571d366628b6b5a69fecc5108b39fe58cade1065f4791c2da665fd8a965cade796aa85ae1306b4de1b11258684ba72495adc8d058d6cf326d9d35dd87e956c2d9ad37b6c8cd2961c48f4d39af6e3acd92b2e42199bc36e52565c4ccbfccb6db1409237f607bcd5c51e66e7b2c13a119c2b8786d93f3c1b1585644a166b2497d07538ed9ebd339e63c50147ace0a4f0d5095444c9f66c6757a67990159d8b967f)))))
(br 120
(pk 6 23 0x68bae78d59d1e9b82b0aeeb2fa3d48556de4e8aa9c4e238c0eaeb6f1a85ba0f34921206c14676fd5ef787bf1a143c68b09f795b8f4ff89cb)
(br 230
(pk 9 37 0x198d3123ba5c1d563d437bbde8f458286add6449b5139968b12b35a92c1d5602b71febd4787782b20a7f1256755b471d35dd6404471d3ffa51ebd2eacc4e41abc4472de1e99af5645e9674920c360b139a7476f19dc46b63f4f23cba6250d8a3a24cff486bdd771a7f419b2328fe92bd55092f7adc7925ad4bba41b5905125bd6713e10de740556b70c8349f740eb2a08ce3d71d23ba3c9e563143616d687934f3b0f59d6a3ba3c9e338fe41b89676655db3ea5c664eb20a433bbc822b337a4adc96db4793c560a8b5a9ec6fcf2f71fd94359c0f5ec3222a71fc1b1d30f6fce456949b30ce2644f7e197299e3fc67ff8bbc41c9edffdb25a3c3bbcad55602c53790a09ed62c49114582b78ac3fb6dbcaa893af8ce27547fd256aca828bd20e27319fd564b31e298a14dfd922f74c7bc8927b1952f1e19a1)
(br 240
(pk 9 31 0x3fedb16b3fb6d3455ba7fd99bc45bc92aee3a498512b50cd749c1ff2c38353c4989051d13b6c9eaa0885c6637fd2f84d255233788e4ac65d13ebdffd92df8d6c7b064b6799084df84d211fc1419dd3e9119c669eb3a4984aa1bf4b746b68b1256a1048bed2920eaf1a78d6e159d255ec142398d9c5b2412436cb43115a6543424c74ed70ccac59342494347734cf329b99e5664af8cc083974135effe3d984d3431e63de43bbbc4c61bf0b6216e7a56fbcf7fd3941e7ce2d6df9cdf8ce3248b5be27b0eb4dbcbff7a6f3216eb304ab82b2d7b15a84aab380d93481c9c721fd42ba25f8a3cde1add5b8e4bb8469973a1fdae6f5aa5dbc855dc664401d22a937fc7b4319c1337acecb1fd8fe83554df8574be8916a5483710d1dd920da5caa5d47a858c1c456e3db74ac023bf6623fbd3706ca64d33ed9cada423381ebd8fe0ad750e337ad5ba550965d965)
(pk 8 32 0x47150d1c52444c925832df1216657fcbaab3de136fd928bc65706a492f80beacbff2e248c83b30516492cd3c241de25633a10cc366d8698d249e125701b97139ad49a1256a0c418b3b85fff958470ab32795c34e82942b58f3fe95b943c6792343c16ac56f13fe460ee1ddcbad21666526b16d88d9a6b4c23f3f485719379c68f1582d9c6912de24b198c4ed75aa2c7e0a861bac469c9b247127de493db2c1984ac2412dee7b7f7a0924ace456fd5633b5436db1829fcaa0ad2e86f2778bfe71b2053f9540ade69126904dbf59d24691249e7913485bc872c188f2c7bc495596e7af66f39fbfc5)))))
(br 182
(br 143
(pk 9 33 0xe6e868fd9fb57ce292d6eb51eb2c5a977c8369ef72b8ed854286cfb8851f2cc0496b70fa5c52c97e73e7940254f9d70ab8bb601f8df2be31115889a63c565a795c34b5c21fd08b65aa4f883d4fb70b676db31488c41acf7919bf9678cccaac352bb943edf9f3856e5f0ddad648ee62aa8a9ba15b697711d90f5d42ba0731aaace1f64b7ed2cb431ca5dbcab6599d388cc68d86b95377106d3e398fc14abd24de3ccb550dc66de13eac387f0dba33f91bf5c66f9db1dc1054fce7479a677b471cbded24ba2b8b249366f2597c14371be0838ce4f3241bcd5b8859dc9a868f59f47a569bc7fbe4d332a4d543f861165c149fbc8933f63011e8ce6f2a99e59967c9feb8bab59ce3d4d250df24d88eab0dd7a8f5ccae1a0ed72261dd36cece8761cd0a18ce6f31a3c89a468153c93556499d1)
(br 161
(pk 9 30 0x284464f2ee7249dd50546de69c7b010a3c82dc2ba3e5a70f1309d84fa7b72dc76c7ef5ac77478a7d234697bd0432b7121a33b6cf537175c47b6f36a0ca4ebcde6198cc3a5f2cc336a6d435ecd8deb69be3b5d4c7853467c55070f1cf34d32cba4e3b65d40de34f1c7df4627999e9a4c3f14689a52bab147a77a36c3dbcb5d6727b6d0c7b010a27c78136abd518a946cc3476cb6182c53e655aa5d0c890d34ab6b399abdbc7cb4c7f6dabd1b55154ff9ce4b27a843fda8946d85ad24f8808f6718f1b9c4bbb48933873487b1fc662a3f9deba8d697ad871dc149e3d188ce396b957247fd5e25bc8af6f22437a1b8d78efff668d829d2b55bc9895e4611b6c2adf06a785d12de51e9ba360f842db6eeec649aa8db0ac267f26d877af3b32cce8cafc9039ece8d36957ace3e4aecc48eec947ae6d70fec904a1abe5826d4f9a32d53c59da614de4ec3371c7b66eb245dd234f5b3d91)
(br 137
(pk 7 26 0x1921d4e31728a97cde2929e376e2384a842b5eb159e5d8d3766e506f664cfab57bc2caaa1097adb95621e0867bca2b740eba63db209bc52cb150fa1975babd8bb8c0807e415ae332ac7825baabbb96f8a637c91)
(br 173
(pk 8 33 0x18a563306b792a5d7ad92ccfc522b3ed2e524f6ffe333ca9d562b3fede62aacdf428f23c8aff95b59dad0f809d99fcb5d45d4d1e4567fe9f6d9990dcd34e331add47aaf8870374980aced68b69b9db7937b4b247b34d96c274c52ac1d7533d9242d1b37808f6f753958500b88ad059375acd829bfc1be29bc3567f90099c7a0ba058a1dbf65b5c47558ac37051ecdba16f23d4f1879fa3d926f7ba85963d0ca4dbcad5543d391bf0fd9669a8d9b6674960e73866753c7a1bb6dae39bdcabde434de6d43a76dd2255b4c1)
(pk 8 29 0x24c95846eddd9f6118ffc0e939a3f06c49865d955e3b825bacc1304416ccaee3b86af6b10fb0fdb187ed92b087f893436b36b4aec23b8ae8a1f2919b49b78085282c3c671f8efb614831e7166c3e9e6da090b34c04caaf5509e1304563bb5dffb50e9ae24880ed733cde3d7fd1e7fedce99ad4ffe153e59ff07f7134521c0d99cb9bcb1ff9ffcdb5cbaa7a132d42db629ca62a2832211d6595b0e1d27c235e1d2386814aaceb76b87f2e5500c108a1b6c5a914cf1d3d72a9e641cdb0de9f11c1929c508a7f4e6dff608cfd965b1bd96a35adddeedd1ecb5a141284097753e12bf91ff667ff09ff4f089589fae1f7be4b79)))))
(br 206
(br 70
(br 162
(pk 5 14 0x15dd4d5097b1dc68251a731938ccfe1f7d2de5c8f288fec915a14aa6e8289)
(br 78
(pk 6 19 0x3e9d625d122541846c3466adc44dd3a2701f8c3a763f89ab1d38a20e198a223ac2ff80906de46b551578c476b282778b4671fd77628e474463caf3d8d355)
(br 222
(pk 9 30 0x3859fab06bd1887a6cd96b7cfa61bcf168cebd1e73ac78aca8974047409b6fdf52e3797567fe4bdbe1cf3c5673f080434fcd2f95f3741bc467845669cf84f949ba3e540d9ab119c5a3f89b0cf763c716694e7e354613f1bcdd6639e7a8a3c67ee34b9fc6ae59ba6f6292c556a41b43cbec2d30899f73cef2bb319cdf5eb1867caa9a46fd99ff3a54898f87fbb9bad38a1499d8842e26be695a9ceb2f97b9a7444896b51cf37fce1513e8925cfe06f180636dd1752e4e1ccba9226f1b125c27f9226923fbfe2eadfc6bbac807758a26b1469eecd44cf3179449c6f7951f3cf63658cee2978d5a110f7404ec1d495787cffaf86ac8df8a0250a592f6a22b7478927f208e939cf3b32c24eead6cd0d1e6f7fce71dc77b0e849a40412743b13dd1bd2cffa29f6ee7ff2c5d016fd44fe111d955ef65b7ebbbea8b1bff8a0d35d6caaeeb2e34220b227c938ed45a40f229bc5682bb85448cd27745f8987f69cb1a66f4b53269b10ee438784455426ee35ddeb64b2e97c0463153aa137fc9f37b089fcc222df87524f9bdac4df9fc964f985ff1af790e88ac1b6a7b)
(pk 8 29 0x1ef8fca3c7f73c56b52abde5be3424a215042bffb175a3b3eff31a89424a7166111589185e1315151e1ec9275990eb5a0f1269c3ddbee80f67599478fe79910f48504aa1ae7eb58a5244c7ce79eed32eacb14fbfc95ef1d7fc7f963350a0bfea27dfe297bcaa3b1d65b1828106e487bdf92e122919c451ee2552ee33221e2b0fbe5c50450b4d148cbe3a1184643d74f3210ff7945f58dc54c9c58af90fa59f3bbad39f0c7e90e92843b8d043dffd1ecb1d8492d8addbd83604a3d858ec34ab621074a26c66f0efd227647702d11bfe52118def66a2bdb09edbfcba4b2f654ffbcc883421ab23a3d82954256b1dd899b1fcba90e28a67770f))))
(pk 9 29 0x7c614194f1e713bc62d027c69e979ac3c154be29598c095c7153dcd8d04047a1f4dc4edf8c5cf04fc4e456970f9fb84fe8461c67cc793ce935429427c164a8622de2ad8a1ed9e37fc21a4e337af416260d1fbfe3229f79f72c8107fbcc79bcdef192b7e39bdcba864537b14790f80add56bd9137958a789c027f2ae084e1fd265c5600adc4e3fe32b8cc6a3c27c51587f3f11b5c912e4920ef50c85a846b60da3c359b5edf2aa2a94215c52a8e8291fd7a6253219560e0b2bcfd1b3752ad66b26c3f18f10eb741b73dbc6fb27c8f8909cab38def1b7e1937bfe222b2ad24de4ea279628e1152e62083e3d772e928c5cf1e807f1db4164d4fa11d3ff0d8783fc23cf8a3e8ea4295a5d054df256f3d9f08d4c823f10dad433349624134ea9f6dee3a66986c2485aa9772f8e975d56115116f2d7245a92684750c44db552843e9e972689330db1079f0fcde9388fcf7b515a5ce2342a24ddc531469eb4a10d96b1e11ec4a40a137a50837c55baadc52834138b87826183f1202868f7fcec3b7c9d0edad0fff23af795e247e69ffa26c972c493d9639267))
(br 214
(br 120
(pk 2 1 0xdd8fab)
(br 162
(pk 7 38 0xcc7a3dfde3ca4236bd6c3e73239b94d3431fe3250d415d41bf56715ab08dec13063cb1f68ebd7292f24ae2a22b386a89387118cec42df18aaf64193a8856d9966615a24b84a34207f257b2909cce5ca2ca55ee954f78959)
(pk 9 36 0xbbf12a87e388644c8f3aae686c5dff8de7f0ff6b0fac5640d6c8f4a6fb26d75b49a9f06dfdad6bddd02b4de73955f74ac5fd8de32a6d75b5d35aa5d560c1b711fb4c48230cac5444a6f9541b2c41b71ab6e8fd3c55eb8fe4469712eed8b47e22972549a0c5537efc085eda297c91a4d779afac3c456b284cb479e712a9b74526bb889dc4f28425bf2a95cab2b7bc3e508567cdbbbcd093ca27cfe51ff89f644f3b928772267e5c4f6a1563f895e89c955e2d08a7b7c3014ff8fd1b484def76da0bd2dfaac92245a3d7134b9e698ab7ed6ad62d1f86684d38cb1b514685f4963d153bdcf34c62ff924945ab51fb3e5737a0cab865d591df09ff1282a5c7f1395cfdc434196911588e5c4d27e0e9ac4ba0d8febd6b7fe8aab6637aa98f0ac83258aeea76b9245a7788bdcaa1c33ffd799b3a6e22ad582acd1c931e12f9f43b6dae4b1fdbabda0f10cb7ebd595b9de311eb4727a4c5a57378f9d25609baeba99e5f25e9075a9bd6e2d3bc7f278de5c72221fc6a1954cd971e185cbf21955a19988d1479bdbf5ec9e7b)))
(pk 8 29 0x6e82710b770f6d97b3fbfbdb223456495ea191e14a0d8a9eb5a696b123a7bd462b1d20f2eacafff9963add5e84b4ccb62a530fe79cf61ff20904e58af127686db0106893974214636e342830999a7cabc7ecb431158bdedd026e3cc509e78f9bdbde44d9497d1324aad62b74a1eb52748e01d1f4344f65d6ca651e419a651a158a26df826aca36a3d8dc4f32f5c66427239352597426bb7fac50c1bb529a27499666725ad3387cde556133))))))
(br 94
(br 116
(br 137
(pk 9 33 0x8b5aabd67518db165d1ad722d82eb3b7eab2744d775ec272859f0e5df0f5e8b54e6f5f8645f852999fc6c5177e85f89ed4f49bff22dc7e41746de2f7c98d6f6c13dab954535ff6d91cf9637bd523de7aa307b215287eb7e7797dff538f45d82bdacbe5549ef1929a497307054d09395d6761ea309f6c9b1ed312467d2685770118b1977e2452fc493d38938fc5fdaa791724e394ef763ace455522390537cbc80b5acbd5f87ee0cf40b6444f4fd3ee7cb50cb0f712efbc6f0e073bc320d7dd6acfaa9b980db7a48d22b16ab6ba89243691df423d90df775fbdef07b646c0feecf847491896ff53c4df7bad5f31671f7ad63f28f2abd5c5769890fcfb26e257895a8a8ee11ec9a7157b167a328ca82fc8deb2a77c9e9f2d762b6c9e3f72b247ab569055eca71628fc8fc140bf453b24987c609cf4ef69827be566d718ee6531f159fdcd212b38bd33e24ef3d2d78bde2c8f3fdf41cbd3a60f6d5ae0ef72ac4b15f7de14ae5c59b1ad979539c4382e0a3ab0f20e26cb5092d18dae65092f8eec3cef46c7e0ef7b56dd52511ed91e0e2fe4bd71a322e213605aeeb39f29c4e2a9af732f162be5676d93c5b4a3036476f5f91)
(br 157
(pk 8 22 0x16a75d251552a750aba36b38649ea363694af77132af455294ed733dece50abb4ad7ae77adcaeb2536fc77b514dce45499c4489f8e3f491258cac2486547ee18d095d92c63aaf1fb78a6b5189957a934d14dbcae2b0122bf62d547c432b3914947e2b3f6498b8fd8fd94da62df5463f78d649201e36d745d6b93f788e1c94d7acf348e9580e3f624564c2bbd5939c2104a48f3be9efe23ea49b43ba42bbbdb8d3ae94bb95ca21d7b25592cefd81f1fb895a620dc4a677bea8ae62ba1db)
(br 117
(pk 8 23 0xc441f7a9896f7b7e45190a9b5258a5f81c9cd7a21eb3e316fcfd97e7792a8dad17cb1c958adfb48b64b633f65fa9db624a79d301bab57b2527b151e31020a8afe57b3bc0f012fd8a473e41c4e7e0293dca8f6db3e3b188654d938fd8a533f6f94115c584aa23f49b23920aa925bb80ac4d4f882e2951051ee5575bf413bcfd9af65f2193881188921c7e12547c40414ef0c8c51e3b2793fd)
(br 177
(pk 9 34 0x1e8ed64636b2fc4f8e474d0456f9111b4541c494b13c48cb4e0a1e9ee0ed23a682654915de74596baf1f36b2acad165f8561c544fda87746279d0115f6af78b8f72294ae8f1bccfbe99ce3ca8dcac3def6a06d24549cbd3df9b44dbdc7ec42ea8238aca8d6533c1d90aa48fa1d5248e8986587e324ece66d878b697abf127ef7ecb59fb15be8289c1dc5bc3619f15af43654532dd6b1391d9b936990368346cd2bf03717175fb379fe07f95fbcbd2aa7718208e0badcc63df44576e6f1d30393a0d7ad6d323c1c9bf61b38d367bfaa5720ebd30422494cb729e3f7ace7bd5614a26b04fef695f9ef2fdfb0ac7fd5266d05bc0b0895e67d6fc56b0da08acfd9c40db4a262b02cc47e89b20cd6c3d0f6f528957a3fd67f90658c31248d54ef76fcbf06b175106b646d2cc163906a4e3f6f3255864bffa37e992dd26468c0d64c565ed6c6494b72253632f4fcf95bf8305633045ed75fb8bdb3de5778366c56a2f93f60983b8e2d8abd9ef19388f57a8227358d39b1acfdaf7b687a2bb383d697c906471ac7e2a5b6570b9c424ff38b6de0e3633fb6b5adc22721fe258a03879f2ca638f51b4c34fe5670d58a7ed6ab22d1d91424bf3782527ee0282b58e9b7f517c7)
(pk 9 34 0x18ed67a79916dbf5eda4cf9397ca602c50ace82e017f28d99424e9c89dc7ce32a49b9c2b8b917573c196b0f16a3a027a8f3b089891733572be4be532fc54760819276f31fb827f196b3ae525a08f3773e47a2449e34a13c89fb3909a05fbaac532e7f41904e8f832ad7e06c1dbdf21137828fd777d25a314574de7453054cdf63b79264e738f923e92538be56494f4bb8da19553f409faf92486473ef6e1e8270db78172e85357e0df239e8c974c8bac6a2270a7487abf7c85b6f825ccb7af8b8a724c243d15d45b1faf6536fc22bf0e78a4a59ce96e5409630e664471acf324ac528829512afc355eca61328ace531d7ed170fd9756e5f95ff21c2b771d3145d3a35adc26125de2e5615630e4e97ee5270abbb873f63a271c43a982c1104e893f787538ba1713889fb29e98b1ee8bc6b204dbe49671ab87b1cfd87a94cf9fe67c487ecaef431abef6746d46d3db)))))
(br 117
(br 101
(pk 7 27 0x25e5d73bc5b22b7e07a5d56af2fc19fa7de2690cdd4036a0a1dbf607e04fce53f90fff41cfdd93489f6c7ecc52558b754e31016bcbb495803f2195acd1ce7a7d1ee3156536fd658aa7db63188fc96089bafcf636ce5823db7564392c8ad1cca3b6fd8a02679a4aeee1076d6a7ec6d015968e1c76df9bffa191ed1)
(br 96
(pk 8 28 0xf9a20da36bb83a5c169cbf075cd1b4586814fe6e93e1cc8233a47d3da0af689b4bf620e9532e41711d17560d3bf141997db12c66b93abc0e7ecac5315a9b13bdc77578c5463da492e047e6d9e8494f2d0058dc707ba2491ddee0917fb614493d28fd0ef39a0a2f48694ca24e973740b1f887b7cca9b03dff57b1c1cffb1d05f44e0edb521d22fec98e72bbb7e9701168ad8a3f0d65)
(br 97
(pk 4 7 0x31468ee4e0d8144ad49257)
(br 91
(br 113
(pk 2 2 0x490d25)
(br 181
(pk 4 8 0x7ca89fd8d6a0a7ec7a57)
(br 135
(pk 5 13 0x299fc4fb95ba0c95a9dc4fd835746d2bbfe49)
(br 156
(pk 6 28 0xbb5c15ad73c7707fa5fb75ff1b5d516cae8b36e8b3e418c45a20dddae2acf95ca7f23b328e4561ac63d)
(br 103
(pk 5 12 0x3202f497b3ceb1b57d34958f6311c94dbfdb)
(pk 9 37 0x2ad68871e54e8b579fb2d7e5babdb5c62b98e45d822bf9ebf7fc481c726d00effdddae2528f64190412d2cdd3a2dbaf96bad42fed43f97e5f816f06b16a6d43f9ef6c3501bdb6a4e7d3251dd45877ddfe40d994353832f21b9a7f4cb5d69b6752b9774a5f7d0e02e55f48a2387b6eb5cbebf72da65419b77b0f672515dc8bff0792fdf22add45914be1d7b72da651ce3e27b95f3e2d049d81ee8f12bbe58cfdb3ea7057fca2b55ba3dae8e0d140ff4e2b167e094e94e2bc8c5247c97794fabaa092a48ed6a0a0aa4e33f62a48abda2d6a8fe0ea622c4b9e3cb48b6295ec8351928c8a729e897e24a3136ffb194e921a92907bf29df4495dd737d0ea26d8634434d2a8ddce0c315fabcfa5de8a6f8c4fe53a4890ff04b4d5fee2492e7ca2769e05fed9fb484e2ba5f1b5f3a5ae6546c7b299143a9c6214d2449f22a32562e8bc8db82121c545d2d9a69cf35fa8b11cb55ff118b7e0ea5ff122b7eb51d82a2c1d4c2fc7967c4b4c8a9b6291ac21458e9a2682c549429a65317e53fabdb7e317fc171d4f65ec647234eeecf0efe238d107fe28b7544b4c9fb1d4f63debd4c563b5dd37c7555e2577b53d))))))
(pk 8 33 0xfa2d03477249d8b4fa1a3a6393e76c92821edcc41b6cf636aefc5656b441a2d5a77fdbbee0d678da4b3495754e5493bd6a532b893ebf614c31121a77049b47b5dd8a2d15856d4fbb6713d5f858b0f77f106cbcbfee7baab24968e73eda0b27bdc05ddf5ec5a2572bcf48a02653749df41a76bd9752b0e3feb52d524044e651ec4718d12d4693d31c8acea36c4f93b8a9c257735c0925287cfda38e06b6c4f3fbe8da0e1e4964f8aff86ed72ea2cae7ed6ae24997)))))
(br 115
(br 91
(pk 9 31 0x1243f95d6a3d8ae145e95867fd6a27c735399e1539dba24a37609ceb953838ea425d511cf772ee720bed994933f9546c5a2b9256b515b875b50766c17ff9c56a5e55eb5b7537dee02d1773c776a4e746c8bc9dcc3249e7cf787a4074b8fefa8dedabc948b8a7ec3fefbb7a5775ed051745873edad674fd977a22bee9147fc72787f3747fc73e9245d7edf249d12eee70369edddb13deeab2e828e47f8d98e7ec92f75baadae3fb74c7c51d562ed8ee2d7c8ff2665b38b3ed9a4feae05458c85de8b49fc14ae8a124baa3ff1b432dd25dcebb8b477311ae9e073f924171ad836b772baa23b895c32b38abdc39db3db780d45a4f1cae67ba23fabc3fc994c1c95d21d71d8a379a7ee7a691d3fe8b1756fa4fdb75ae0ddb6d3431ea9875a64c498d9a54e5dbb893ee433dad4ac3f65ffa13eee0f76ae24f2bc9fb645cff44c56efc805b3e651e46d22bebaba4fa35bdeab6ba2cbb1b0f6fd95cbe1cef13d29f49e621ec7f2f8da5e43ffd18a3639f6c4f92b1da6dc398ab1d77821880f44e71d5773295cf61ef892be45a82dd1ed397720e953209c8acd729cb87b3abf)
(br 96
(pk 9 26 0x177459771129baa49dd1178edd116fd568df2aa96293c7a691ae7fb9fb5e97a313f0ac2b593a592211dd0bf3a8d2eee708a5be83411c2fff3ff16391588e90694fff11595dc326b67ca9c32dd45c108a2eacf95dc471cdd6fc174593ce718bfe306426d7e2389f638058d2ee31cf8344749fffa834433d4cd27b94cadb8fc533a927fc5d53e35a26b3c58adfbdb08aee05dcf755722dbfe7fd4fb6314139e3749b67be3851cfd3bf08ba5ca1a0bbe88f566d8c8ae0e5349bff165bbe846c92e140a177fc327fe2ccb8a052ce2a2d05ca89865ff0724de890afdfb3eb942d7ff481b3fc32698b24f74ff8ff02ca7bce0d3101e2dfba27f0f7459ada9c9e3d1e4e7875eccf082ef69f59d137bbaa750a779176b37e7f814fe1a17ed729c283bfeb20b8ae923f1aef4345eefd721a490994cf3215ab3a42bdbf61db6a09deb58eaee27d6728dc86a363f7f41712c888e0528e934592c6a2b1b40e0aa7dbf49975168994d56b7410b7f4fee21d4a73a93b605c7ec92a21fb5f88e2b53e2a825344d457a3ab757bb25173ed8a36e89f11fb3b988bda2dd1dcae0ba3613cebfe3bbdd7265411adfb298fcdd3d0d5ed17ca1fe327b)
(pk 8 25 0x750562f7bdd6432657d34dff67dcaa2d21fdb62211b201662017f32118d9a61fcfc690cbfaf22c9e7f8ff9d6b865172e9b644ac57ab463a5fff71a0a6ed79163215bbaa906dcf1ec1af729976eeaf4bad6a73f6aa41b73cba176eafcb2590ba507fb15bbe45f8d9087b3a5133e7f3d2caef6a61e2fc6e387fc7fd23587af41a95548363fc155ecfe28d3ee3d6987a3d9a65612c69f882dd2ddf42a5da456bf63a79dcf749)))
(br 132
(pk 6 27 0x45dfb05436e8716cbadf92beed9fcae2a397fc56b22257a48658c77011370bfb50ee52a95d1721f471d1cb7efab38b54eb29e0ac744cac9)
(br 113
(pk 9 31 0x5e6d64e6b528dedf12559c3202c51c86d1e8d34dfa34bb90ceb5e1d453e5462c712980aee3b39e693f74db5a92499068ef3a928eda90bcd186511df8e698e2cd70d153f68b5ee9f0ea9b5e433a6a636440d4306c75dbc3c6d9124d34bc8d5700d7c4f75d1b69eb402e5e4775c5ad3389d4958a8daad5e9ce57c90b237ea6ad57745b75adf738c5c0dc5972eeff8898ed4f9fa571e8ec8a8ba5d92f7b58d34bbfe4f3b8717d59c351ad54cdf2faee8bacb1476dc39b59945a0cffd0c3487161d97016f06c79f565ae1a559bdba44a30cca2d1da2e07a8341595df6ed4f997015f8de413dec8d44759c8a378506f0a7e76bad6f725815f91efd90f4836dcd77d46d6b22b4fc8de5a7ccd3eed89be358b8c531897e7db74d634f06a52ad0c961962ad61a63f9221108b7846adef771bda7fe5dc37ddc0a0c5c927f)
(br 120
(pk 7 30 0xe85d4dff906746b75671838e54e82975aaad6ebba545c8bd157be9244e2ef5e24914b86883115dd29eeffda8349262fa274f1462eab18adc924a1747e53ff9d7ec59d715b755e7d978f128fcf48f35c8b189c5544929aea95c28bf4347f1)
(br 103
(pk 7 36 0x104ba2b7bd8a9a1ca2fda36b58a30457f20234974bf6f629f91eae6501cd24f0abfe0b917475cd4da3683ca27def3fce7dadd57ca2cfd994bf44af1715946680b5a3fb52d72449b793d1e7ed34cac9a728b4c7fe2e945fe31c8f73e9efdb6735257ca8c72a7711d4f221fda927375b764832e15fa34c95056b1d7fd8a6f637d13c3)
(pk 9 31 0x5d26e0787134d77fca69ba9b68e3d3ca48fe64a692c88db4d7fd6ed1d065f5ec14a392291eb8fb934099f4a415baff181ccbfdb0e9bb4724bfe56510ace5d759d647f635dc3b4a1e6d86a8c59f256ec78a21d14416d80889753768ebf970bf3f8d6a7c7925a2dcab39bf64a2c96d1da934c8ab38f2310294b96acba49272dc4e973b91e27188f4ba4795b759f1dd65ff1e492f73f1054e92f75bb3e378a975e0cf9838a14ffcf95f95be8fe273fe8292f79ff29bf67fe4c2ea099fff7c89c55e0c6d7d5baee2d76e561fafceedb5a3fe9392159dc0449a24322007db41a09de2b457e452b8ac7ec97fed4ffcd0de87b628a7aee5f012f2b5475f57e275399e1bf6c6a9abd22c784e5a15a53285fc1138fe37decdbdd013bc543bdefb7ff16a5aaff6dd539c41c35e95def36e3dff0d688eed6a6b248a6525e317))))))))
(br 86
(br 116
(br 137
(br 139
(pk 7 26 0x11722e1dcd6bee87c477631ea9b20c5b45936bbbe93c4f2fc5aafe1994770d65a0d8ad5238afd160ee781e19f99f698770ffde8c715705933492d772badd16c6935310fe8aa496e49c71471a193c5fafaeea71e94d99f49e3f5dc5547157b37e5324aeab99a6a35167c0486f70a78afec80eb2cc771695c15171d47a5969a187a62c76f)
(pk 9 30 0xaa42e931dec57d536cade3e9e9f3839d48716432d10c54b79898cca87ee61fbcae6639a24a1c5c49597d573e8a8c4fab2d28b1dccd4e7a8ba0afc3c97e2ac57fd66d449a319f459c1a8c3ebd8a317ff6f237b1c166333116873571cd20e3ae63a95c5b7d31b3e8b5ecccef31d93d03a2d05a49286bd87dbcc5c07c66635a9cba022abdb49af054466de4951938ef0a345d133c97566662e3116c3e45938284ff4022745998a9bcca172f83db5d7695953aff88545fb790ebba8d4ef724b9c82c566d4da887c170ebf45487f731fe6988796bb69c18a427016af5ed73e273b94fade2fcdecc86622fcb4b555a9b466337a8e9cfb9f2ce53494f07abd4951a2d2653e930178deea6cbc8c5ca0bb5c6993d9a6ba4a36cf93a88eebbbfeb22b6a0d692de1ed395ce717ecf8732a2e59c755))
(br 157
(pk 9 36 0x16a14c9a1f88ee73a181f0f5d5bf26a3ba9f4d2b9bc2ff5af8c4f871c61cda38e1a73ed188b0fca5adbe634b1bcc466fd810657934366e2530edfb94969aba1c58f0b792bc3518dad72e9ce9a3bb9526740f6e3321f94c3293729741b6f51c5c51872d0834870ae68b9740c0bb8f8fb9bfc8ae78cda615b98b59b1dd265719b4a42dedfbeace7395b0c9fba21fd92d71c86720933fc6c716a88c51766b55505aa3fab7dee4b5b956da9558ee5188eeb2738ea9a9e45ac958aa5998ce74f5ed733de564520cef153e715b0ae5e86554d3eecc02e190cea06fe3b981cafde66db693c520b96d7b3f269ef73d5a0aa9f10b6de14c5be21973cc3d26d6a6b339c367bf1c9313ddeab54d805c319f2ff39c4b8e5d40c4a77157dd84c373168acb9cd02e7ba9f169866cc9bcae4a7dfe5d7b9ce3ad9a613c2ee387bcd5ada349)
(br 162
(pk 9 31 0x19950e398eebce311d638ea930a9e9ce192b80c2a15e4c7729f6643698c53fb987a86936ab43fa6d349aa8d9f0d31e9f906665cebc6d29f1fa3df86d4678e0bfb27a1fb4cb36ec7055aa6a78abfa86757b3ec139f1944c65f92ce70f828fc3d38b384e537c641a9f44cbea21f6da4b3183d55afce64967e0bb9587da8ee3fcab49ee731819351c96a0ea7a8d8eea725b9474fd13e204cc4c3d214d7172d796a323881e7c3f2d389c47546d4d9ce8277b0f5ec3f868b0c8e9f54d9f1cb9f8c5a82c072605d6a0ff1071dce716836ab4cf0e6bdcf0c97e542ac617f0cea935a99ab95373687bc2ebd9ef2d81716d87eda7bc267078c5ac544da626dad196a5fa26a7c7ab75ed4e5f514d16a0b3ea3664e17f0d9f151c808656a18fba9d6ec771611e95d28cc7a014599e1f03cbea75f8ee2d73d5e7387f0c1fdaeba4d8ecf94d7b250fe086474aefb17)
(br 111
(pk 5 17 0x1776295d4ec25d16ccc9fb5ec7718d6532f8b47227)
(br 82
(pk 5 14 0xc62ff8c5be8b456b235a7ac9297932a080c8a3a925eb9cfdad67d17)
(br 177
(pk 9 27 0x2e98920ea6eabe70163905154aeb21e938843ec3c3987d6a2a5d02871952c31d4115afc320ae1a4954aeb22fc7556ac8f727fa2b326c8e30bf226f9e3cf7a2fc0b2a9cd8bfd26373c3e1759159efbc0ffbd04d6633dd8a023abd95b360d1b0f8ab8d6b6925e7c990cca29b0163ac32a92a59b46deec9bf79b682e359e9bcd6c55a9f112bdc7253074100e735fb1885a4ed5c46b2996b049e2c0724d2788644e8b46dcf5ace717e1dc6551698d2432b25595954e909cd6099e86c05c89de94d7b3df263a311ac6d169cf86920765458492fd167397cba9b87538ebe8da038b92c14494ab2397ec02f7342c4f4a116549fabd1b7bb7a8a0b1888582e4493a6c7f83f86706b527935254184e5a16e7d0422ca5582f344fc7219504e74e456c56f182ebd8d68be23ee33f63e31a55baf6190fad62d4d55b8a9cad839fb628960958f79e8d63a61f458ac5a3fda49eaad3)
(pk 8 23 0x1dc57a7a44d3c6c3ce29e6ff1ad7b299952638e33a2d113e29472118614c854a4f14b5ab477151134f198d95caa766c11392593c958c655d3832aaf63b809d1691349af7c49c3323b8c0ec553e2d2546cb9fb91329ce6386931acaa5209cec5c075308a4f6a194dc0e6b1cd55f0a64f4e295de0804ce9387a56b531f10b82ea9c3ace563597c6d14e569e053a53012a8e505fb)))))))
(br 124
(pk 8 33 0x6aac371f8feba6657635dd45f59f1698c7f1fbeffc4afb46b23119b4bcd524b714d25459432a2d9b4c01971febb784a7d3f8fc75771dd3d444f2767c6634cabd2b85c28b3ff8fe520dc7f259a12ede0bb5cea8b9c065bc87950c52483b5def4ad5929cba8999062d5dc6229588d34a9e7a1a61ccd65ae0659a49350c594521a9bee1d15f8ffe06c3b9fa48ff9fae8934453b2ab05e4c7d6f5167d77188759c7926036f72baf554a4b78629475178e2e805b4c9e0bb5c6b63aeeab4791f2e273f67397e3fb5074d1618a56f03fcb92ac56a8b332169e17198d0ff8eb2bdd1c3f34a49efff5962958a615832cda5bd162ac75b89c7f8b8e160fcd30a692d2de359fb5e94d8c53c52a2cdee2bff8b534e747868f44e8b03)
(br 96
(br 113
(pk 7 25 0x1c8882d9c78462ab4c74daf43eb5a4cfd8fe0b6176b5b687c55c57a34945a2fd0c883465170a6ab35e8f1493d8349306b2d9152220a3f8364969873548353c1d0b16690cb47711897e908e924455e672e0e5a6bba4c7bf7)
(br 135
(pk 6 25 0x2f4fcbdbfeb5d39ec5975a5a382ebce7f2d61cff9895c0f843e2234ec864d3f5cacc1466bd9fb4987c549aacace191ac3a7562292338f0fd2deed7)
(br 111
(pk 9 27 0x53618f8b49fb5ac3b4773cd349b095c2d2e9f98fe95f17074365be8e3fdd83511521905c3f7ce69699cf4a153262982ff2d81ef3505c3fc4ae9224a8cc47d3579de4b6a09a63f491950b1fe34ca918893262f3a4f145818e7abe2c06ba99e2fa48b454940f7d12b4d643fc2d1dc4625786391cf86b207b58dff8b20f8c54b2e3442b6e3121ab9454720c79ff4acc975f4be63ab51ac94ccd8ad1697a3255e8e592a156322630e299ac65820186442591f1560e1753e1f7ed2422192ae89fb00ef56b3fcbd5118b472e8ff32a264a2d717fccc8d6ab30a9a09c81d0c68ccc59ec4e31a8914585d2f62651bcf9b484a624e8bf6b598ec8a94fb884c3ceda715f945164fb38447c0d53d28703e90f68b22fc4b61fb53595589f043e51d292536bd4992ab904829e4e7f)
(pk 8 28 0xc602ff8c4fd64ad9f5b8f6fae28baf38d2c9fb3aa257111387fae0fd1ba725a88889d6b67cef22fcf4917b849222274a592a0a93074c1dff8741c9e2cbf3fe5ab38526a2a6df469eb8d322071513a4df492a2b222d77ce7fe0b35d2889e105c541d7a3a8067a575e75362b156927ed2a4d167b0a27b0307513415eda45a93ff0f6562a2213ebc5c27391171ad94329318975f4544403a2d7138d00e5680e7fa3865c23f3bd79c443a4e82d70de27fc7a1a4a9be9f0cd715927dc7f))))
(br 113
(pk 7 22 0x6f224b3f445e75c69de75dc949615220e88d1611a331f19de8455c535f90c3da21d0ee14912910ad18c74be2d49015bb331ef20521b0b8bfaa2bb92cad8c5624916a4dae028364631e97d623bfd2531915f857b234231e331f3d9aed23dbff6a158b83ba65c6937982bf0fb1868f645b3258d49ef77afda4cdbc9145c927f)
(br 111
(br 103
(pk 8 29 0x29436a4ba9b6a7f7b87ce0ca63aab54e3bca35d1fdfe7fa7ff0ff0445c5d7579abee6528da6bd956099507fc6a30570fff997c2ca205cff45f285694c22e7f41a22aff38b4bea35f8c3dcb452b5135d4ca15a1ae92d47c74413fb48354d35e70fb18ec7870d36a7f2d8e43a44627ffe81fc62f5b5b8b48affa9f2edac19728bebdcbf51a3d7b1d31da939ef289fc6b72ac40bb94a9754e1f5ba0af6537d1d18bff645f8bfb22d0ac5c0645015387f1f29bfce39188ebea1bfe7b)
(br 75
(pk 7 23 0x5faac6d72a26bd94df4a33d947bcb08eac9653545b94ba352f2ff39575e031d1ca185bfa5ba5612cd5bbbfe05b3bff49c63797fc2e04d6e7bc13a31ad62652c556732bf02654743805e8c3f29f457d6cf7a48e45d1ef8b5f8e8abd6c72fa312fb960d10fe517fc930f48c6bdc345838263e155790da64e150797)
(pk 9 31 0x5a8ba3f7f9dee22d77fe0fef25384c389489bcfd379271d03669a482da1ef3642f9745221e0b96c3e7996da9087fde4ab6c18939b0ed12dfb704c49b54145905443813179b524daad110184fc6d04721b3d98cd688aac7b0849562e55d47a3f0f8aaf61df447e8f2faf61f45dff5d77903c38c40f049208a7f20cbe24ffc1aa3f5ec0f0f8722f0424c1ba80cde54409ac49270043f172e6f3f4a2c674c614d1b34645c66a0bb470f5690bd6d8d34cf1e830bf7d595a22ac3ddc4abe2f96c518f62bef3581c7c28ddfef0f82665225353945bcfd0f63bcff0c1878278c3b0a9ef4fc056ac1d5fe56ccc82e86fec0ff78b6baa9ca6225f085164a1f3dae8e9ee1df8f0f0efc3d44f66f27e5d29a3d06c80e543fdbcd1a9d777d298e87ec4c3c9c3f8830fe7e35a080ac4ba2b65c181de5f822a9a867f8b1d2e87d65f65c3f84e3f7d7bf0fd2bf)))
(pk 9 34 0x6f2828f1aca6bf5b808f2bd97d5e69b944d51014dc52fa63d20fd5ec30a7731caf7dd1eb72531d957aee7da3033de5d5894d04d3015ecbed4adc3a9c27146182b4b4ca56aad5e9141b5181b4717e1ca2d33bc8905bc9bc8fef729adcbe024b6a5ae1c60c3534d56e559970971a481b0ffe0349d7a8dc355a5f83663de54622935df3e001602ff3ef21da4a622fa3a5bebb52bba7afc4fff9262e088187f172b2b8a96a013fe0afbdee3d075955a2cfc536f3f719ffb10f80716939fafc27af67cb51a2b0ae90e906af0d56a8c13e35d219a71ebb837842fe895d162fed461a28b5ab9407e985681fe17fc04ae5b1d6cabde43993282669e10b9ef530a59ebce15b5074103c590c06371a4d4e5f114792a5b79014d7d1699e220797d777fcc2c6d53e2d8a5131d7292a3c2b54ed7412982f17318f89256b7518fe7b))))))
(br 158
(br 120
(pk 7 27 0x3d248acba678ba1c3d909ce558d18abda391e0473ae1297255d40fc6eb834f5621b9d1076e25f5d2c59c4195b1b2c3e5dab2c7fee79bfd6a65c84069d41e8fb6486881c75ff4bc589a5581b9e5ddb633478b318af2ce714cf445edd101228e60b034e87f1dad)
(br 192
(pk 0 0 0x0)
(br 96
(br 137
(pk 7 18 0x53d15914ffe250cf90747cb9243dfa2cb37d052233c722f49ff29b5df28f7d052492d374522c8a411abe9f9ff4799ed956b23e0fd64459e308ca624cc8fdae537d11436d86ec720d174d7541bf0bb388634dfe9051f81)
(br 111
(pk 7 28 0x1cf416af1cd457030fb18136c76533e8316a6803091a975674168b0b5b76ea2e165ba8d1b4abdeecf87d252b5059069ab202df87ea3616bab6c9462c7515bdbe6de8e26fd139f7a34b2722487d656e416aedb630d1cbbffe5ed1353acb4aad8e1f0709117d0d1b5cb2ef9)
(br 66
(pk 5 17 0x69b2fc8b06535c92e1565ff1124e393408d3ab55e8f01905e5a8dcf)
(br 132
(pk 7 26 0x12d5e5f1c8282436188af6b28f0a9c3c831260b4d7ba42632259bd92a2e152243bae7cc135feed844635525f618ef55b321fc78dbfa340c053a5f7d11c3e82b2f724e3979c1b8e0da2e1fff88645172ea0a9cf9fa3f07025584b12868ba9db63911c1e9f6fd1f44120f1624b1d14436db0f51b1b4df43e82b2dfa2eeaa883767)
(pk 9 30 0xa90257c5fb392b4af381b8d88d898b22e56eb9aefb8c12ef1058f556b7e3badc49687493cf0147871aa03059957b53e908b4a7ae95b8e1fc5c31b6d9fd7093f45d8f34c761e02d06221d4843e0ba26651b404a6c6e79a6a2b2227211af03f634920b69a895b414599e390dd745c45f5647d53ed891a682e1883af1a6a76536dde95a0631f6f47054ed8e4451747869354833280b2c7fee04b4c833aa461b825940402ccaafcb00d289bb2997f807ee385cd169964d55edd557adc62a6d4494aef73bd2e2d32d979e20f3e08d971cdb6373c83484db973918d50944d8d36d175e99cf328b437579072b401625a55e89a42ea808243723d1c3bc4a5c785e944da3b1c56c6b21f5ec1c235357a6a290ed8db49af1cfdb169a6a7cb82c1d12c60e9715ace6d94c6dd24551010dffc07cb44c1bdbbd5d48ab734c62f71692a88f45cd245606264ca0d9ab3af6d1d1e1776c466506d35a390b20c7b211b404729711a3)))))
(pk 9 32 0x635188b63690e2e9a60daf524147415b4e5391a6f82306d16e7eb82979113a98ddef759164e935ae3bae682898283acaaf187c44ab8b046d6779a6e79ae1b1189f35e0be5171dd64acd72f717a76caf2ac949670b0107c6071c2d2474754181e2e233bcdb8b117bc335dee34d2b29f9ff5581b9092dbf45c74be1f37f656e0b828ae4602a22495894da228b030ae7a5a15f463a1a525168a024a079dedb6fd0c74dba3ff906229187ce16b2f93f5166c7113f189a6f7255a88dad5d4cf3332adc06bdb494c74be86022d415136c062bd7594ad8f0cc80f6dff61e662d82c1181aaf769d9cef1fa9c94699e89269f92b35dc2c1b1455d4e1f8b33120b5c6792bac99eb74789373510edec95075c0f4fc1d5e678b75cacab228b8568f2ea2e2d229cd4efa336e3651fb99469e399e7c12b2d739))))
(br 174
(br 116
(br 76
(pk 7 20 0x37937961e32687e973c5a3900e0b34911cf3f01fcb8a6809b4d94b3b79551d569b9fff1f2b3aeff8afa5b6bdaf44f9b2d6ef1f89da6de4e7074799f66af1fe8b957b645cb482e68d3221b79bd0f1fec6d6e1eea9fc750f9c7cbfeabe16db417a5216fc4909b7923)
(pk 9 26 0x8f3f7bcae1fb364dbfe2ce75057a1fd9b5deeffc587ec3ddec71eb6cab41fc7f83c166daf475f906dbdef2283facbe8eb49a6af5ed94b215b70cdbcf8aee70fe7a4a394feb2b716ad59845ab9fcfc487547a9d7b45889a67783f9fb3639f76c7b8c270deefdb4d59df322d4790d948694058f3f033fedb08fcacbde0dbdc24e4017c6b72b91497d832260bae7ce7fe2fdecd9b7f230bd244c66a84edb096b9d0f59ec188d6ecdabe42696f2437b0d37cebbfe3a79904cde98898294ca082656ceaab7c88f1653e6c8b89b22dbdad1fe90b33c411cf7f1c7bc9a43fa2c32c544d5e328ee9127392b3e3d1bfe43fd9c4e59c880c4b8c726309de51f2b43fadf34ecefae79723279901f92d64d5879958e3107829a687c5c43699fe7b9241d6a1b258471e59e2c69a506516b3aadee4ac3c16a488e230503c5e8792c7f8a938e41efca2f7709c1d8e4b255dd178a6fc3fa492d67485750107b27bce80f16fa091939c624a43d2b512e35dc1bff8e79bfd2928b05d6e0e277cb302be9f4677955))
(br 124
(pk 7 23 0x8b925bd1645a585f97fd7b5eb7b9e799485677bc32240d9fac422f1c4ec6311fe1ba669ff7c89f43c833fe2586b106d160634fd021f9ff12c7139d0bb9282ac9fd163b8e1b1e065a446f7ac5257705c1d656e277cb31213ab7628284a2f79)
(br 105
(pk 7 19 0x1ff04c699fe69343da6db5ec2709f14856737464d2c61947999fcec18ded769fc9a1ed3ef00ccc03ead8893bf064cf9e63964feffabc1ccd170cb760b31db62a3f84839986437c56f23a4e3ab895c344fac5ef5ab49172b091c98a7f6fd2e22c78b)
(br 120
(pk 7 17 0x7fc7743d56b0f5bb7465270dc1b4160aaf09249af6eab62a0e31d5161cba3ee2e32c81805fcb1c68271a548f7cb1454fcfa419521d01f131449cf0ee37cca495ec6ff837f14ac11fe5ff3aade5f28b59d21c7376c7c8d1d1381)
(pk 9 31 0xbdab963a556b70d87a6713fda1e1ffe5ef660233c53888aca2f19a52ce214e3d501b677a738cd28558a69220992c32c65701597bc7a0a97589ce4add1dc71c8e24ae57c8f5ae22b76e82b7819c4d3ff2b0f93fac8b59893ba12a48fec7ffb152e37a2c6fff80d6739c94371e890cadfae2b69869f9fa2b53a5c1d3474cc32591ff18d33f58b7406d0f2b8d093ba253f939ee013f80c74127476f20dd51d4fcaf4a7395e7a378d1bcae2e7cac8eb48d3fab16b95c947a2b4b8298e4472274d01b1c79a4068b99a3c348b69c605486c1367ff4866aa2e699ffbd8e58c698199964d86af4d202b481a361b9fe0d8e44e9aaf5be0e8b9164c81d995e9e8f058560b83a6a905a0c68e7f9a43317879210cb4f54c6d20df16f349a44e28cc1b6945889a6c545d2f8e44da5cf06c74d2460c9321183ae42715a1e90fc9166603755216eaeadfb16cfb64799af6f76eb5a2775405f2337fda63f592bda98f79)))))
(br 182
(br 116
(br 46
(pk 7 25 0x3bf18ed7b3e37cdcaf4b0ad8ffe159c8df1b61eb3973138567282ffb183b7f465cd45062fb659dce2d2a945b669ff8e456c61127863fe2466de553f9458c4edbde5ad0d33311691fcccd12d49c69d9c76bb87f2d1580db67a6da8c72bce3f829947a66b7c463c3e4795444dedbc7)
(pk 9 27 0x417fc7f169c47f66b391ec6448f550e6b8a89f417b85482aeeb39fc6fd688af624138e1c76d6734ca96b40b4655115ec7e74296b4775bbdedb119bd05ff5ef48b7d7b5e8736e888dad039fc7703c1117479b447de4cc9cbb88a89b7c48a1b77947ace7615714244733e456faced6aeeff9ce8b9ff6633a33e663d8f6a1a76d6739c773a4b7fd6e8f5aa9cc61c62f99416b4aab7c25172b0e8ad6a0ec55389c397534cd47227c05bf62ad5673323b5dc270ec79988eb50f91093f38d11a598eab72563ff87ea32ba3d6ee50f99876f7173fe2747b8a2e3ff705513378762e05712b22e04727eb3bdd6ea3f20707f8a3f5a45dae238e39aa8b99f120abdad62fc12a8b58a629f852a2c566fe58e7f65088eafed170c998558fde7fc7c3f4a112b31aa87e2ac396ff1db12b338da80ce2250cc6751590d5743cc639018ec145673a569298f6ebc066ad1b8915447f1d743cabf241077dbc63a8c5ee8ba5687488482688567214fc81c7cf9635518e1946c50e3aa568e4765527bd0d0fe3b65536ef47f06c3e0cef2664a69bdf1da4ca08be5131d08b6fef2ff9bf880c321f29b3a9c4e5676fd5e4a6b84e3eb70f))
(br 120
(pk 8 22 0x6f23a2435a3a0d1071d43e2b4bed80bdc947e036d1f6c44b7cad44dbc74b882ebc4857ee6d9dc016b546c463badf6c55ee97ff946941dc6a33fc5713175a3176c3e1b1e01f1a9c3e13b68ba5cc5274129f4ad51fc8dc2bd192feeca26f440d5d28b1c04475c1b9f99556231dce8963cc74ef73144b5a828b8f52fbf006416238d62aee1f68edfed914831ee23f7b8affb)
(pk 9 30 0x1a6cc0e036252b75a1d4ee67e5c1237051a74651b104ab87c575663030cf5b1e273284e0d86070efb6cd5e0d9706891a6c627b506c5cdb1ff1c6d8eb1f186c6519fba2fad06a0c79441a06ae019ff12f75ec96c656c1c7eb56b5050cace5feb513a2ec6316d82386d99adc75886cd0fe90a7e49ba2e7c98a3a838c5a5d7fd6ecd44dbd23ffca3469038636c0cea631f0ebfe0e94778549fa68b43bc0e1ace2a021a0ed1da43e4e3306e696643fb6d6f106e38af82c71d13a1928ea63b4daef707ecf6c379709ce44dc9d34ba65479152ec6023687c545a3f1eda384e1f154bf11fd77070a179e0b57a26d1e4a1b8d217bdb7e3ab881aad674d1568e3f06c72b5839ddb4153a5cac7fc2383a5aef929c0cdb2ee0e45ffa5c565f1c9d1bf2d67c15b6053934b3fff3e71e88755be3dbfe3f1fd8e1f692b87eca0df13e41d06f625bc51d23ab15ca7392a2e5eb14fe0d80e26bd46693f7c82bdc0b975bf4172be71a696a0a7fcff2e51390133689e9ff433303219582953f8ab3987cb93905c79ffc755)))
(br 120
(pk 8 26 0xdb62906659bcfd1d5ddcf68e229bb78ca2e2de55df20e92b9f8da3809fb7e05418b1db36f79118f60b0b82a37478f5672715fbcbfef7be514db631f36cea2ac2e5613201be64db3f0d8e534947b461a3793475edc47cd70d81bff83e95bf1f85d0310635bfc60d125ec1b8a1bb7fd50e3b7bc9280af61fc735c1bf95885f0f2ad24c620c9955856ee84e6287edf7bc15460d8eaaf28e3b2c92dd65)
(br 190
(br 124
(pk 8 31 0x32b4b5cfaf9d77016986e3bbde32cd538ba747c8eeba42bb8640556a7230486ef22486c127f696363a9b35da7e808e8f38cde5c16d1c133436f96fd56861f20c34f43fcb8fa0e2475f38a0d1ec791eb5270cb3d34e380839ce73e1aadef6fc957b61e51de4fe1a3b170249234cf41b47a2e27d70335c9263de5643fe287c0d9a7a446255bee514b36740dfc9a469f9443dc0d8fa41d7bd704d65bc834eec5289481b8f0373f9fe27b12ddca7ce6ff0f865ef6292af6129745d96cc3f994b2cc1437a3)
(br 116
(br 54
(pk 7 21 0x3abc5f2df9ce391e49651eb883129a1f478d17db028ffd1abe6c238f804748a07c3b3591ff7928c947f9aff2540ed0f24a2e56343da62469bfede6f206c3f1f1c88be5a599ce7c81a0b1584826c04db43d8d509c3fdb5a8ac064a4935c57e4f792b76c36eade9c4d7229bea6ce75accc94de41abdef8e713e43b8d56d2cdbdef73f6fd05994dea6cef3fbfd5c657c8ff1587c4c3)
(pk 9 27 0x3f9a1e68786f8a363fdbc96f89222d10a8502c786c67f22cfc8f80a8af78656bbc814e28a7f92d18cc1fa8c3249026c36de47f2168655a5f21f2a4490b5ab3ebad80c3e43018f4d1773d1e3928d1e7e2658ef06664aae6d81f3f1c8ff64dbdedb6f2d0f8f1ebc1946e7b4bc1b79257c87ca908e3e70f955169e28713623db60a4b46ea875bca26f7bea8f1690f95d67332c9b6161fce23fb796fdf4a865a5cf59ca39a030fbe4af2b431f3ed34184df43d5c0d8e4a87ffe1f9f2ca3ee93e4d21b59cf846bc94e27fb7e47047656161f87f698f83ff17c87d6720d58395a11cd73f4b35ffe152ac2a6bfe19250fbe68c0d80bd332857fc950cef1e92c0c3f5a80c1432c7de4ffac889c8d333254357c65784c81363fdb60bcf72ff34dd5119de0cf9ed3c9b2369aa1fe568ca06226cfc074609633912b5130df16f0dbd232e33a1f25acbe51e36f1bfeb7c959b0fbe68cac59db636fc159f2ba8df21f431399a3c5a36f5cd712d3197a624fe00c43dbf23a6e9a90d672a7c81ba27215de4ffa0c1e0b))
(pk 9 28 0x67f6d65ffe5fe55d51fe0ad70dd6a8f43019ae2a00d0d6a47258a86fa48d535df3be5d52b9a63f18ae03120bd950dedbfe4b5922be5ae33652ba3f1c0dda63e61e698d00cf667c6ff692f78e2a6609b4c6ff3da4201d8abc34f6cdbc7574180a6ffdb26a8f57d1861ecfe594f9cf9d2f0b5eaad8a6f4d7b6dbb0620c651335cb43e76603ff8e5a65e76b9a6395ea26d1d8ec50cb4a19fe6d9b78e1f249990747af4327b3e48c1f9fc07cf07fb88f93fc0c7f87af54432d2af4c8d53e71c2f9e02c471363369202ab6288cff8ccfc47a47a2b04c3f2233f95118e4724a5c1d46235e9a67f18f7bd735e3c970a639ec15e6c32721b023c76568fd53e43f9f3b65ed258e1b3472b73c340d9ed0cf91f08faa06d962e0f61332b5cf05db5ad5e8f5be4a6551b4720cec18e994723f016ccaf5d52eb6d3026c6e119a5ae66c5760cc749289fda6238e7b2905eb87f3d0d9f294573f1fe69816a209b95ff0ca0b18b4b1c09b11c239324a5942c9aa3fca920bdb36d0592af626c62a26d22504db4c6e06c193f8fd05839287d6437d1c63b4ccb8784de9f484372516fcace196fd56b7c7f3d87fbaadb1fd8786ef9e225bc00787ad4374786e35eeaf79)))
(pk 7 33 0x69105d10137b6b595c54b4d7b5b06dc5a38eade4aaf7b9651b628ea2d5795c3e7f20b3b8cbff2489687ac58c1fe9556fc4c9068f03615a9f14906ac1f17fc698f9b62656b479e929c6bda1e04eded38615d890cd30caa8aadd59d56052b6fc4c95fdc0c1feaa1ffa5ef14944cbf201a0c3ff74550d8de7e01c7b43d6226475e780a07bc83efcb7819f2e224f63489b5))))))))))
(br 158
(br 106
(br 137
(br 161
(br 115
(pk 7 18 0x2afeefdae0d829a4b7fd7564930ede4cc37fd5cd34cf596b8cc3c4c071dab2f99effaca09bfada40eb3bfe8996e0e1b7fff6ecbba70766f910d3663b16a9b7d68ef061b906eb4f02167a9b37a18b4229e9afabf)
(pk 9 29 0x66a479d6357a8d935332e86a430317ab06868dadb5ad22dea36738363c67936975424dbe2f5e0157f900839acab0d77e0d1759c4d6255afc6686679ce8f2fcae3a7a7d4df6bac4376c7d023d7299e931d2ea0a9b1176dff3b03b6dff39d371e8c188b48b6f344cbf6fc079b0d621efdc634d26466adcaeb9a9b7fcd1e8d4e3abaa6e02ce747be94664c35594da3622d35ac43e7aad1b4d51d786bf91dbaa2fc76a3022181607a304d75042cc771d8d77b175521151eba81e688e45fea6effc98215d0d9f4fa457528ea6d6ea701b10461bfe70b1d5d53728eb72fd735367390c6a3d4ea37d7d806d4717931d8e9e84df8f39c77264b7fcbf16dfd8d666447eb0364c476eec02291ad928dabc74895da4e5bb2ee262bafd569c2cbb44e8d9a3db6baa9b5b834456eb38086ed72e8061be9bad7549b796947871df4e9bae7646f072e6769e0d3fa0d3ab0255ef2a7c8a1d8dae5f2e844695cfb59863d08ed8459e232ace836b753aa9f4aeb99bc46b5a36eb49ac9de0ef70d2d))
(br 175
(br 123
(pk 8 34 0xb77bc17ebe4a690acebb0a436bfb95b6baaeb0533c0abce72f8d6b71a91e3e00fd56d48592f739d37d460da3d755ba6aa957bf2dc497a1acc76014a1ad46bdaec15aede41b09803bf4b2df6ca31fa9b7fca3df8ef334b28e6f9563ef7937fadb2aa48f9cb3aaa9db68097a34c37566ba294f84c2ad3f7b7fcf97f6ab295fc6f51efc55db37e1b6f6db1f3e6c52017e6afecbaab0129dd8de6f3aac6f2ad56f54f8ec53ef3a19e554b6de90baaa536fd4da69b756eb499671ad6b499c1128091e82d757fc87436412d33179cec36d84bdebf)
(br 124
(pk 6 18 0x2adaef75ebfe36be97564ba97c5237378f73f3bd1e739351fe537c9324b9746b4df693ecd325c313c9aa69224d78a6345a6501)
(pk 9 31 0xffb7857931bd4dee8994d8d7565e43b0c0dae93c6ff9915fc19f4bd6f41936ead31be3659dc189e3714c754ebda26a7c355d5a3a1aaf793fe3ac972ed31a24eafde29efc6f22e5f71a98fdf7a5d76c525d8857b03cdb5dd59471bd2cabb3853212ac7cab45147f9114deffb6d34414b6d594793099558d36d7a8d94733d0b1765355cd72be65c57d5bde24bd37b28929a24d36ab68eb9a5df2129328ec883b39a60db7928eae2690f59c3ecf4c37d7b2e92c250565ef05313de5f2532ecbe922f80d8178eaedcffb186ac92df290b7934ca38de9f0ca71a67fcffd3e2129dd875b5f14dd3e3cfc94f94b791ff42c252e5d5cef62796aaf9a70c59d7eaceb30e8de244f7da8d37478b456d4f091e45a9ba3d6acb86879c61109b27398fdc370b7adb6d77d5f8be6ddb956533a86f7242f775afc5fa53dede435379b54496a85fabf7a9f25b9e3e242266ad64fcea7dff25bde864a5fe30fc74fb5d0bafb29dd9d9ff25956248a63db2cafc9a44ec1c163ed3c3bf255fdd210c87effec3cd5b7915c7d4d81eb7259bce31aca7ff896bacc4b111fa9b27bdc15a5130f8d7f24d1a2d47be81)))
(br 105
(pk 9 28 0x15d349e744f678cf1993c1e335f87c133a3c8daba635dda6fa3ce7b98b5ee0fcea5bb1487d5ed2f71ccb5e38fc835fc9ede5cbff4dcff8d36f2fd37c4b576f27fc7d371233c9e147a0fd24ec4f7c8cf385a3ce8b4539a05de43a7aab2fd374df015500a6fbd0da69dacbe491daf38497e01f93a9bc5c0cf665fcd011fbe4ba6f19cebdd37051e8ec5355c6248744a6e5f8b58c9b2e53d7798e5023f168ec7a4df129bbdc3ec655b24d1a17fe6ad17bd0df2f2055eada7381eb54c79a2fb3593a5d0f95e4ab2debce4df57008d26ffb8af37b345c03cecdf7b8682b3c662fb3d245da9826339cd55fc9e9b4af6b157a3cbe234dc8a89aac0f2a82f2937c34483acd37cbcb253c881a04e2f7649d92a8296415061a63448133e70559c61de50c76b4bc9a26d25520cfb6f1bc8347a36465f9268b9551e09bdc835aa3bc29a65951c37dca04b7d8e1be5d24ac94772a6fbdc3489767e1487f7a33b47119a65f8abca0222c94f17e1276093cc6937c08fcfb5ac9e3b45fe46bd597e45011d69631b5eb65e47a1a973ed1b112aabfd)
(br 91
(pk 8 30 0xb71cd4effcbf55a097a5a73a3de65ed141d41678cd68bcd1b9ec67dbdd1eaf649cf4a334939c5a8dbebad8e9e09b58c9254f63b18b4ca295524c24db550a3fbc60457249559a8cd337baa23758287c4f5549a3cfa63b26abd06d752aab91e7e29a4cb875d649d713ce6af250d156089e6682de526245fce940bcc5be30127925466f0d0ffff947982b5c1b16dda4c25f62e63b1bea09175522f9208bf0959c66de74052622c5d1e0a7380dcfd7eff9d917221f198eb4abdd63f1139d753995ac14af8c97251a31910fb5cbf25279ceff8de12c9229dc722ef9bb799bf03cbbab5ec6f5ac7645678dfff1756bd2d734dd4f91f2f4ab45bf97b462af1c89678232b9d244939d8d7627a9808924517555f)
(pk 8 23 0x1ff12a6d2f963812decf15cec3abb9bef36b8cfa72fd8c6704a37b9114d891129bffb1d298ee7478079d41690dcbf37bcd377fcfcff975aec682590922341abe494730dd1e333a3b0217ff2a36f2f7af49b9d9f391445ff87c8234ffddc5c018b9172297550136f372e9cc9f2cc89a8ed2b546f67915e633ffe279d2ee9c1d12bf0fdff45e8cc72fe0b191722e955433594dce747b3d04ef2fd464a0a5cc4a2e552201610762232fc485723d697afb51b18927e11e796b6955aedfe72bbfe4d5bc5a73a3cbb094df73c674a58851f5d6232acfdbd37c3fa3112fc5f898b824bd4a7d5fa797a8baacbf63591688aa86f495cd26825f9997312c78fbfaf)))))
(br 157
(br 111
(br 135
(pk 8 22 0x1cc96e1d358c5daced92fcd52997c6dbb13e2d91435252decac4a34b55ade4a7751b61c1a92ca671ae8770df6f731b4353fbb5869de5f258b4aede59a8bb0c24c236fd12a790d84831aca65528e087c41a289ebe66a4b492680df49c6b2a7c2aff2f8e4db0e6db3c350b69e4bd26d8e44bc6368b70f345d5f17d292451b9a9a5060f84bb11cbe21e5dfa4d4f17cbb61609838e619d)
(br 155
(pk 9 26 0xd2bd88d1358ae65325974f7df8be0f3bc0f9f8ba6b3686d22dbde9081e28f4e5d119ef11a98a7fb59039ccaa98e8bc1018bb03cd6f3fb5d432a99a9d0bec346b139901adc5b22b4bdc7355343238df872eecafe3e0bede2b9d9aa642ed0547695f4d5796f7f22e398701807afe10cd92eed4737e1ce8a3a1aa9de28eec83038f90b14ac80d7f337a4bb335073a5eaaff66128e5f5334d984cf82661a315e69761ffb32a4f189603c6f347bcecfa9baf1523baebbf17b37efd465ddbaea1c295daf96b08f7a7bd2c3fb13dcdf46343cffcd8a7d65f2646dabbaf0d8ef152cf8ee0dabe6a78f0b3fbbd455bae991386b166c4703cf7ae8a660d46b208e7dff65f03dd4caf0b34dd303cdfe104c09ae9c3bb14edecf8dabaa8c0c0e6fc7cbc20d15349ef708b846f90cf2079741f190d5e3f04ca381ebab1839a608f776e07d243664657daafd)
(pk 9 28 0x2787cc63ec5e1fce6994b2b80a278c735c7690eb4deeba66fc13fa8b8d70db60133df709f57c2f1215e6db895849f4e0278d845a39bdd172e987e97c6d53addb6cd45d632fae990f36db56ea7332279d15bd6a9b1ac9651c56f48da0346ec8b8bc97466fedcfb75b195b2f77e216decf8a451bef9e51b4d17bb336cf5fccc917532ed171d021aca7ef14fefd171aca302571f0fba35517496332d6dd5353c025563de4c6bb2a9a61781d228fadf48bd366dcd2ecbceb0d5013ebdc959f75b6d5cbb5180a9dbc9be8869d1664b737c11eeae34cd806ef183ec625f9a99e3a3cd6ee880aec985d1e9977445dd135b7926b1ab9bfc25ada3977e94496c75e259d2ecbfa6189eb77d1d29bde3a6de44b1f121c9315e944a3b763987f265d3781c7c3ac91af3a363894655f03d76a755a042fc21c8d6024b1dd4eab505b1ce6aaf2d01a04ae5ebf92abd7673567c1c970cdb2ecbc39a5abcba2380872740f3df1c56d0e3e638d18e5f0e9b091bc81f6cbe1f3b6eee4cdbcf80cbb122e8d174b62d2bf1eddeb67b93e5bbf394703985906db2f0e70c39aa86306c93bc6d32dd95f0fd048ea7d9)))
(br 104
(pk 9 24 0x258e45def8413bc8372d0ac1d7c235ef7e393e8380e563b170762e921583c3e07b7124b4ba7d17c3afede4ba1f2f039bf185e1bbe8e9249764c38e571bc15b4e686e159dd56b6d12cac2debdb5cbadb43ede4777b8fce70d256ed94cf7c6492593c965ce78af2b89236f33c06cf825cbee57db0acbcbc86b189a9294fa49a337e6f0dc708da62487ca4afb2519c853bc9365c8bb487ca6df8087931f4121c040fae074545c0161f4b4cb7a330b1c8ef31f39d57f9463a133dc7ce1c565724a5db63e7fa4f1f5f39b44902c242dbbf348db8c11cd345ebca3c2064d1d63849c8477d3dc4ae9cf7f66ff0985b24ed6c2d85bcf8ce36baad6f9a8266645f012e81ef31f17c426956caa4e4021b1ac021d4eec0db37071adca4b14868e9a9f6fc4625bcd139ed322f809754e6656efec569e641335f6d08e56a9f3e75ecbd91dbc8a6bd8701e11edc06ec5bf3c1b6f38c1abb29513b)
(br 97
(pk 9 34 0x2bdf83b4d518a49e637386e1c8dbbd14decf954946b5d8aba5e7b636808993280468a6d2c37b95e5d8048afeff06d761087299579bd9f2ecad2d34250e551b45ddb5763b3781d76340379c03ee65b4a654e5e0ac754e5ef7b7c9efb17018bfb794dcba82941d7329914a1b4915fd8e80dca9ab2179d8060403fab593d7c4a7236cec3a732e1462bcb2e88c5e5d2b22af6a71dc67df81d7c8bb4c97262dac9557a3596235eda633acf9bc3ba7917290f917694dbb0bcbe87d7b17298574670b27b5cdf79cae2421c757bb61d253bc3b26869ab5d79a4bfcd14f181d5c9b4615afaf5655e35b6d1d14b3e6f0faed941d57268ee35d93cecfa062d6aa576da8e5d24cd86a1b18fa3a879b3ee34d6da7d0eca4a4ba9914ffb268f85e01764b30c0803ee41b19bf5eefe452f87c1c45db4ac8659029a7db9e5383958af4644eb68028584c490d88cd25a7b87e5cc6d36d9481b7b85a040d92c5cfb14e180c5edbbb0cb5715a28bc6b0d08e7f68b9583b18118c0dd9de1)
(br 90
(br 123
(pk 7 18 0x34e7cbb12199f79b6d36f2e61fb102167f3dbc94534db5d1a043468c07bb4a369d06d17d7b856ae994cbb23a69778e1b51521a6c5ed25a4962f0d2fa8919762edb6354ed6abe89d8bdb789246511a9b0c4b6381092dff3dee22ad63b87dcad34d2bfccba178106d463487db2b)
(pk 9 23 0xbb490fa9ccf8972977450c11dcd925e7d849c728ed8eb78938e69b764db032ba897c68d3ee24f7032cb78526d1bf2fa889735afb9fbaad73cfb648688e69655ea29aafe3790c0c23b72ea48be0dad68480c5ef78854ec93e7a2766db24d372abc928a1d94cbb8fe9b64d12536fda4396544067b80c1cbc467d4d5ec1d8cef39d21299c2c4639329dabe9b10d25bcabc1c6f0d9a4d3b4a11b7b89926a34cac92497ced4d95c3f2e492b97c1dad5edbf0fa9a9b01abcdb3b5911a897449c70925cb2ddefca3cb7e24237799e7db542edfe42a75dac8be00c8f7ea6249b4f7c62197c775d34854e3384a49a694016250c69b72e2f88cecdb6fd146fd7434a6bb0e6df9958929a0e3a6f016cfbcc8aaf7d03a5d05136f23a1d4e732b779b79411d33ca3a285d4579b3ebfabc5e726f631484692d1d676d762f8d51a30c7faab4a389f25b9618ed4e9aa22b658381))
(br 161
(pk 5 21 0x3d3665fdabdad7bcfb5d1ad736da554ddbf37b090eec6b810e43de5a446a3)
(br 174
(pk 9 33 0x11359cd92d7b2f74e1f5d45e5e9d2f82f1d5f21e5d30cd29e5cc686b21f4dcb17acdb6c9657e62bb6c8afa864a4f17c0c34b13a9a7617ce848bce4a714ec2c577bbf07dbf3287318385f86ec2c6c92513634dd058d64b15a6a9f364bddb95bf27bfbd230a0c1197b1b361a1f6fc957a5d2b259871cbd0ebb020460789f1b5ca572b6fb855eca4533c7483070f9749edb2a8aa5d6dc5c45ef52449cb195972e610d2f3b7b6d2e0755308181d3c498b8352495e6c45db75e2a8736c690b4b87d2c9a329593c3e2401f8562455d54e2b6f261aff25826e52eb7ebd80e6f1834069a57893dc05bf37a189a92f3c3ccb8af4e3832fc211f6c1b30a1bdc9efb18e1aa817a6a74e4550f76028b8daf351694733c8aaff59077d57e139c9e863930f2a26bd256597496db63094b8ae921ce7c06771b)
(pk 8 33 0x73bc7ca41d7b5d54e106353a3ed0eef0852bbf069acb2293cba13f172a81e6c8db1b5be86e522a6b5cba4da75d8a4ac2bbd0aa2b0f875d9352780d2c1b453843ebab2cb3b6b3651dca15cd5d92caa4f2eaf6dc15c6c47728bdbcaf4ba7f67719bfc702af34757a49632e07120bc86922b696f283230e97b1cb879ed77bc6b6f24192d132261c75e0c1bee14e30215d7aecec0fb67b9b7467211c525eec57f6f2d2452a9bd8ebe2c8db6c45235aed4e0e56de474aa0339c9ec75e816d92e72d21b)))))))
(br 162
(br 124
(pk 8 23 0x18a013365344cbd8f6d88787fab75ec5aa701d907f14795d4cf4d7d44d9b538b64563adc4a42c0609145c17c33a430a07085d582adc0f360b2c29c13a017ca4151c9aa4d03c7fd20dd6c531c8ed918f6c9e665e9f9f72b43a13146cc94991a70cb765972c8888d8abd5f0897ae78f27d8f4469ace8820d1b6cfb7b99e1df940e72073ac6948be8450453f8a23b3038e5ee4c9048ca6659700d542e0b3ee7acbed78a7d7c5b59c6b6b4fb46dee45057d6ba9c261fdd3edb60ace235795d8e3681ed716c0e72098291404b44df01223d10bfa2b8d0545d2e32b4c657d883114d2786a5d8e8b999a7138644d0c67d5b95cf59636d90c3828eb5d1753d1f9)
(br 103
(br 135
(pk 5 14 0x1120bc767a263b393ec7ea718eac39621f44d9436db8c6aecc3b9aa3)
(pk 9 33 0x903b31680a197c66fb4dd6232b18b40f58fdd5c3a1b5fe9ee5f636ba6e12c934c674474fbcf258e5465e0100f3cfee6ed78f26886c6b7fa0505ae4b1b46b3dc48e71c758e562bd9d1794c354dce794c3ed843fbf2a36d85e72c9298183ba2121f2fa6e7df9a713476bed71b47f6044607a7d62a7a2259ce5f330133d346a47b6ce8776b0ec1e08b50c262e1cf35a9f55a9c5e44fdc748b808be8ca672fd0f88d8be2e2ffb8e947728e63ca38c9bfb66d89f92221c6c2708019be1d7cafa9d1358b97e8767a1df0b6d0bd0cb4015f611d64af5621ac5c7ca27f55652358760607d723e0b6c96393f17c9bf0c963aa22d1adb6d7411c80d87cc2de092ccf1787ca39f6c7f24dc76101b6c72a709074a0061af7eb94cd9f3351e95b5d406019b843dcb675e86a616db57f7c81628397b812180e4db6d1f5d474bc2fa7c331f0e29410b77b3e8e8383f56b3c2f3586ba20d647514dcbea7ca21c53130f20ea36e1d4b03a43b67dd705ecd45b62401fa5f29afe4b1ad7beb00f98be21f4e011acbe15a3069b88ea7c52825344d7b5387df58df4c7e8f253176c8d9))
(br 173
(br 61
(pk 8 35 0x1f243ab53e5f04dfd95b160febe438b321078bea646d126b77bcccafeb387cd9f2b2cf3ea98bf62bd87975816da1aa0964eff32a1be97fccb2759a6e0a0da073f3bca67a395eadc0eb2a34ad1cb3ebdf72fb6dcb0bcccd368e8d8e8f3843dc388342d84ebdb24e360105e79f601b1309b4024739567531350ff0c300b29eebff4ab3a6debaf682af3b0043d153807ab53ac57b2990cfe57d664d1e17d1014dc9e44b76d8cd7d871c0cd59edd58b6b772994e75d3478e957ee5bd93ee136d3c39c73ee59f61872e539cfb34c732161b914759f64be9949ef722d797)
(pk 8 24 0xe61ca640e0f015ec758e86a74b8e4a6f08729534079736c7e3b2644f9030fcbeb70ab39931f8eb4757995983af767d61ee4967cc04fa3911799cccd01e4c28cc2ff34bb2d4eaf17cea52c8765f08f94a9f461fd816ceadee1ccf58be47e571d5929a180857663301590e864f19cbfd36c297551f980fc73cc445b1d4129b5d0d8e737a2cfb9d7b69a8d8ea1b5d74d7b25a9d5e4a973b1561c5ea72997f656d752fa6e86706023a4f33d62c765b08ee899682a6c9e07fa7d5b8bd8756030d4f93a21d5d15fc2966ec4fa3aa643bd9656e67a8b6c73e60782cc43f34a1f850ce1e13e9476cca4a393b014e5f4fa1c0ecb823b970cf413dc0ce71f81d67ea361bc98069493334dc13513a24c3cd279572ec7239f))
(pk 9 31 0x1e968ee292fbcd37fa6677b3ff24f72af59607db23e5c4496d75fc6b58af63933ef36da185f436bfc92c782823facbf171122e6d29fd331ca189be5a29653ccb024a4b0e3e879701edc444842d1b334baacd3f965b6d9f79e1088083eda1f52f47848b81438a537039124c0afe5303eb93cc206396da4a871ee0cb2f32f8e71c7c5f113a19cbbcdf5ca9b994be33038229f1ad843d136cbe1aa19d87e5b872f914b7198bc6d658ed7cc586148196a9995b0d4ef65f2a3c07f71d8480cccf4660e441203ae018eead03cb8bf461d9f851fe48dbdcbe3baa97c8a56e236b4eda3a19a6af33c259017c852973ecec837588b3e93184ecf45f6632b08914df2290353e6107784ca9b86e0302350e6ab47a8cfb53e29ff75f1f277845b6e59c7039cacc527da3d84770c27c7703afd78670fccc74bebd9cf9309db4734ca387b2e1ec314ebd6e57e3bad9f3bc0666f31f326be28e4514930524ebde62bd4c4edfd03e5ebd839c87ca99f59a3d47309fae9b6dae55cb8271c94f3863ef2c447334225f6db09295f0c760a4b1c9f41d4e1a82cb9cbaebdbcce802221c5e3acb1d87689ac5376daea7091182d157))))
(br 177
(br 97
(pk 9 37 0x862d7f413977b8bd8a4b07bdacecf71be494865f1b4a3a6efa4f09b567662aaf2c3a1d592dd651d372511b3ea30737b6d15c7d764d552efb98a555e43b35876ab2681e3a2d1ad9f5f9be3141e1d0eca43074503d38ab5f9726a4f6d2407fa864aa31a432a97ca3a3cde2d5da08e8692a5f485d5248ac5411a696864af92eb95343b6e2e631783be49686db5f80f176920a1d3293edef53e35a261f11749ab22e956b2e87124740e7645f144627cba3692dca4abb439b81e9da4dbcb47876a725c607825fd78098a5717bab28e2acecabcb5fd76530e5d2a8af0e8673a28be5d58c1492427d8bd0d28958d7e8f076a3152bd3786ef7b9ebb2be2e5501655a99743ac4462fdb1283b6c690d1e1d879717c1bcba4ba812b0384a1f16c865fadb46b57a081edb012593d962d28e3d5953f987627ca39791682a3c05e69bacb6d4ef92481824d7aeb29872bdb5d868ecbf17b481e898da02c6035939)
(br 181
(pk 5 17 0xd3878e09a8d3496a72ae4c475388c6b2ad18badde64a8272958f4763959)
(br 107
(pk 8 30 0x29aec560acecab73cad7b3b66c670efe4de1aa62f534ae4cf7893948bf5fd39e74fb34d4657a36bb73d371d51834a7f4fb39d1e575e4c5550ad215f9ef3ef2c5315c13e9d6965f906ba1c462ddcb34bf69639265c57a9af689aed1b57faea5fbac252f64d1fcc0e1199e7bc3869ce254e55178bb1703c6ca717d93eb9e238fb73d75ef589dd125cfb7b97e0a517c97e0a5ed1b5d7b9ef0e254649e587d76c6093781326bb6459975325d28de3dc4ae974d4d8aab47914558939d1eaf93314260e56175a51e9a7d9a6739792582af6dabb515914c3aa8463a06f339)
(br 77
(pk 7 30 0x938bdb96b2dc4a4b486f8b7120793e455397e34ce955963b018450ff4b7c7479ef8c69c132cf407490d89e032fc766fa36091da2f3463b1c9917092a915ee928d8ab0537d9f1ec3124941d1e3d2fd6f643a1304d8bfd27ae6d311a8d4e45632a8369be5fa36678f6896fe639)
(pk 9 30 0x15fe4b8e6572bdc72b7597985dfa67be44665a215e89e92734572b26a497ea33eb78a646cac7273856942b5d798eb1d442b7d517baa94d51aceae5fe58569e7d15c68190d1ef7252facebb0d1d8e49ec779a897e6f098caaa2b92b1c75b0059291d475ecbd664ca8bb5a17bed13e492f315beaf8398e0586ab41d1185124bbdd85a8c869422c31a1946d5f8b9ca5745ce7478899ad235ed95a51747afbcd66e98fb8f1b07a65f2b8190de6e165ddd45bcbac849c855ddfd53a2e395b965f4159ef9a21cea3a1be82a8d1edb4fa34cf4128d9289c8af2e2b0f266304201c9b4927e8aacb820770b0509517865635abd87da64d7c01a2e56491b5a46bf915c232cff2ca1b06786d2b745df53c824b1b3e8aecbcd4ccb090495b365768ef9941639286bcd1713e1cd2681efaa23a33897bb9a8dee165361e7ed7f825790160d59e1abce8da3c1209fa8d9cf8ec60982a331d3de60d4a07b245c2fa4cd2b0ea88bff40c076f159c9f4b7132fd6d3)))))
(br 133
(pk 8 24 0x24ccf26fa8c889311519eebb8c67b7e616fa635a265e51c33a317dd97abf2f55c341a2466579e9a663338695e0b1672f5fedc3a53a6c67e3d94d128744a785e593b04cf6d1487d7b39933e3411c99772cae6311b251afda4592b9f63d68e472ea9964a61451b35e94d1b2e82cd096cd8ea393c931259bb2ca8d9f0d5364f5b87c46295d84fb867051b2b97ebb3a28ec9fcb8a3b3842eb2cbd76f76125ecafe5f92f8c13b693c523f2b)
(pk 9 29 0x2fcfabb0dccfae93ce70fa36256aa42531f946cde64a479578d7b179293c346b79aecaccd83d3539708976706ba3c99e392449106561522ea361bf3c9aa15a0c23de92a9c742365a388a2b0dd5c364c9395a15a78052b13e69145e95a490d7548b4753a8c776d2cdd84407b186a927dcf906b3b9e5fbcc7da56639e2b0d9368f2e2ac15a5357b17906561ab39ef7635b123c186e24b326231e4ce8efc2e88d1290b2c6059101bd5a494cdfdd947183536e537e16bc22858922b29a9f3ef982bafdb504df85288917f642285af20f4e4257848e9294d1e42de62f2318d04c6923b5e66f3216531784c665224be9f8186feed7faf29b6d124eaf6a75cc3e5fb94522f410d8b8fb8d1b4d0fbcca6bdacabcbf5388c932b45d2e493b14dae9488d665c5e0fe26fe857ee4f4c2b9be8ba364d46b0dd9f0933ea6f36879bd3510aeb200b3f1ff8c6b4df68e67a0cab1f8ba0f0e655abff1958d6af06f8ed915fcd4c26fac9ffd4ba899ed1de6bf23f3e29ac890fc8f3bd0634edbf09a836b3bcd4d47761d159cf3bdb42b7986ecdb7e9bb482ac8eb2c92034b869a6fb25d9e1))))))
(br 102
(br 162
(pk 9 27 0xd3c3c2e21e9b82a5d64f7a421bafea7dcfc6f356da3a8cc75610dea919948cd284acc5b673ad16f3534d75b256a47559ca90aece4c1d3f3ce04caeb74b9d8ca0cb0c945b45332494a90d34f1b35e8b5b6288d27e38fcc62fe22ce1817970527b086ec96dba38f383592765b0332f26d179aa6f0d6e2d228a415f44476aa4af920629867f2a75bac9f29e0ac71d8fc346b1e72da880d1315a2545a5e8ca34245926498d51abd34a315a0324d5c49b59cb42d8d87294742f632faf68bf33ccc1b3144b4511d1a3d15365f55e8bc73ebad14669e7da11ae34ec5ec357565536b93bd3452a122b47517d0ece83e10e4281b9d1ccbeb44305c6b7fd7b66a16da6e7fd286e8d8fca6d745a9c1d131fe0a51b214c44cc7f9941d163f3ad77bcbaa8b755511ea6a9c74376b9ff512320a980be8723d3f318ffccdb033cc7e53e8b849a39e9bffd7aaf16c7282b23a933f019d87e4d7d597ca26f75536c0c3fc22abecb87f922ba9b931278da6bd1996c3cb)
(br 170
(br 137
(pk 7 22 0x9be31a3a30ed68764d056e6799a8042a61946944b356e93221d03d665c623d179c6d126a48c70dad3792f7a8f34d3d98b5f4671446722496badd4e3a4d54da8c550e97410d5ea4c9fb62fc51cbf6326a4aa705c77229de8f5f4dc661c0546846649912496bfa2dc73e9252e8f3b)
(br 132
(pk 8 30 0x1e60ebe82e25d488d7e4512b79ad2d85b42a534af0c521fe9664d19e9490e4f3872bcebf647e3a943f864504c756833434aca33b5b4a3d04bcb5a6a5ed38c70fe98ca90fcef3ce63454d3dde6b7516353894ee10468bddf57a29231e9d6af2bbea0a3c79c72a74d1e93522968c6078bfc96926126a4ac6bd5ed046f863910dbc884689a7ee6c0c1e7095d568f4629a33391199ef74110d859479c07f44bad2ca58cc38ca445a3418af45acc34671e9e02e745e4b2c91118f4c38df50535441c6f256b534623d7b8ea4d57622b716a493d7b5482fdde11bb5122a0924d330b7be8693c0f6c11e924c984ad4979612294c6b335caedf4d48d6a7def0cd316c52bd3ee921c9927ad24e569e6721e5f6c8d13e89271c1af3d7)
(pk 8 34 0x492b053960b1972a6158cb4b4903d37057d455dac9a433550d690ddca77b1dbaca681e9bbeaf8a39a664b5cc4f904ee1191c7375b19147e8d8ace4238f056b3b6e0a9c7abb75a36c6b26dfd5f9f4bfc224819f584085a4f1e86eeb72b6c760305c1c674d1cd105d5f485b69332edc562f4791862a69be3d06ce5a904c31e520875ac6d1f87edf2e6589b96be09af60e9237f5b18ec909d0ea7b1c03c7e0992c17495397c0c2b1a0d03c9d114db7646ff317c9739278fc6d6301a9d1b510708cadd6bf01d70bf536ba11a48cc23339705b717ff44903630108c5f49a717496398dae4fb8441fb454f8ce5b)))
(br 178
(br 135
(br 116
(pk 7 26 0x8a5f962cdd1ae9bfc4720d3e9099aa195c666b66f5c88a170ac17d272a6a18afc0a905ccf3be4d746b649c1c6f71ff66a10e0763369ffb2722c8f399e9a0ac62b24dcbddaeaa28ec52153e778bf49b5fcb10b9b7ee5b96b6d2a9bc89ee5533dae7fe56afe22b135e4d4ca7cc734ef1d0136bf0e52daf73b)
(br 177
(pk 4 7 0x6dafd8e8f25875552653)
(pk 9 31 0x7fd763c99e2b0567a6b22aa48bc4463ff8da67b944456493fb458fc6253550517ae849a17fce645e67918a6df8bd65473fe5d728ac3fb22f36d244526331ff594d2cd6805e93f82f06e967624131b78acd3ff5894c67d917b6d0e5a4bc99e2b112a47fec94d5526474124b941733c0f5ba9d762e87663f17afe6dd91fd623388a4ce64588e384df319fecd057444523b8fcbbeb34b6e6b1d3c01d628b28eba97c7253ff8364525b4ae88afe826fec9056e522f49b3c909e390d26acd4e6fc8cca73842223f17b1c3fdb631759946fd95b694cffb7f7245949355889e7f662edd8164a699307e7f7fd26ce816d2438c7f1ea68f3a79791f8ffdde48937b687eca4a3105179376c67111486690ae98a4a382a788c7f258bc5b06c45546db35958b245e0a1e995ce4a1194e479f1d274f81d6463518fcbbb58adbffe530aec7081d3fd3edb5bb48df431e014dc9164a9cdeba3a09c59475d88c6258c15916c5e3fafc45b368ea6c7f5ac2daa97e2f1e71994d8e3388ed8cf93478ac0b6d66788b9535a3b34f03599249e3f055e71797e8222deea96bc30c3f00b63610d2fc96d17a857409b11c7347b6d26760ad7eb21fe1f7)))
(br 155
(pk 8 30 0xa665cd32c066500cacbfcd3520e7e6fcce5ac063b6da782b01efec44127ae54e462bd211e1a17bb24078175f6d81786d4b6deeaac702f422bdf8560b96c6da7fc102f74c693f310ff19c353ee51b5754d4f2fe836e33eb1d887640c15efd7f413adbc76baaded52cd8984d27f8c3c96257262f380cef1553c67429fbfcd83378cf369318b1d85efbf6d836532ba6b7bb118c21be16a1e8e01b2ac5372e72dca2f32e4f7e3b530bce2aff627a8fbf1f82ebaa4ccacd8e3b15ae8cad267ff8a7c0b9de17a51fb7806670c87b63ce2312d18c403930fd8f2cbb5d1477f6aac730b19d8ce2ed8c37ffb53b52a35bb5a9fff3a0cfbb4f19a583acd5d6eeb347c719c7751b6d427f32cb70300cacaaa75094c62d4b1db6f7d7)
(br 139
(pk 7 28 0x12995348f15d28fe5dcd5182ecc01a5c983fc7160fe4a936da2966aa546f3c9054b36f0035fd963458fe2f05d4e93db07f868a632fd656e026fcb1362d63048634b23fb2d04b4253d82e93228fe0ec6160c13f39a99a8bf0353aeca6b23ce2e870ad177fb34d21177245faf8b64add6b4737b52eb0d2b0568316460a62c1737b2d2144d4e5311db6aed655441878e434f)
(br 85
(pk 4 11 0x2aa4d8db23f4795d263d0197e452f)
(br 119
(pk 8 36 0x4a1be67b18afeaf7b8b1298fcf756aea378172d63fc70cc9378fccd56b798d0fd143a622bdd41a73ff1e8f3b21c9e576ba28d77ff1b5974e7fc77470ecd5b8e5635bffd469a5d2fc39e614461d78c07fed6aec354ef75b8eef318a3cbf3b1ffcb2374e5d28e23b4711ac68437a9b36b944c2f0b8ed356e45458a4cd40f052cb977ed23a673277fbdd6a8cb69d6c87bfb1b47f8edb68634eb74dc140f22843d4c525fc8c08071aec5314f1d898cf4cf37ebf5085f97afef329acae98ce4a70845253ffc1b68e51c351e5fadca61cac7fca6e1978e4156e0ea7db)
(pk 8 33 0x21d945b521efcc6b6b5914673ff7655075b8688f6c7e6503b0c96c95d1e3f2a88c0549fa6a8c2f8c2b5b6312997c741ccd66faea314d415fd46db2f94c6a0311c1b643fc05545229fc6db072f894aabb76588bd7f1fce66a4568e034d0d02e2f1d01c66dff8570e2f0db7663fe036417648c48a4366af7ba2c0b99ebb18e8e0ddb5be380fb7ae0aa76d69e6d9e96466aa678088c6d5bac4bf228ce5b8d47b5c7a4fa70861c345b2596b029a6785b4f1a94ae6a4d49b2c86d996ffb81f945f98addd63d6db1cfe659582affc7f6665a98fe841418f98f4568f0194d26cb64bac7f3b))))))
(br 120
(pk 7 25 0x35d57d588fe3d298ce2d8a950b2d0d1ea26207a579726eb209de865d29a48353c4b8ad1b1ac172991a85f49289aec1d963fff63e8bc8d1ea2eb49b2cc2c54a1838b6042a5ae7e0ec5a3c1b16c54bfea216d6594d623fc201792db)
(br 90
(pk 9 34 0x3ccbba517722f0857ab39f8e546045db8d99c459108514560e5764d99919d132982e4aba722f4e48c3995a650394673cf0898f6dde19fc196210973bd538bdf49223f7074cfe615c31cf11392d2368f1191b3bccd243a238cc7ee430a2bd93ccf4fc23134ce04705160bacae9cb9e56a236994368f525ee4a02530fd5d8f5cd3cb044f797397d2487256295fda51b0ac8c7f1ef5a1cf58927ff1893a3ace39eea2b14588c17434b82319618382e69b3d23db5db61d0840d6cae6668b2541d266546a7116b447e69a2b1a0729a49665923ad4372ff12cfc6730b34b32118f016d328d8f6d76ddd8579fa6e5b5282c9b75abfc35761d06a5ce57f18bdc94cc938f921cabc77c317ad665cd5399446f7253fe53194f632e99118cb9b1b32f5c8dd195c7a9234ca3b6345721e591089ae93ad04917b6cd387a446573efba42a7d46d6b30e456a23d1157f868f7920cc44422b8682c66553b2c2b238b03)
(br 202
(pk 9 34 0xca550ac1325a36eb5fd08bc2b25fff840dfbbf1bd7f491a65db61a744addb32c31683408ab44442e3f1eacef75adbf1acbe4b256d94c7ff6c79dbfb9514134855fd62aa420b29ed7e2d1975c1fe57b69ff290ac68a62b5708aa8eb49a1032850c6f49bd0e82e2b6bf98de49c701b857f2f58b6d0550ae47f8a49689b5c047a0f24a7eaf6a5131e8770a84523fdee4d47b493af6c2f662fd3caa2fe9229268193c35165fc12bc577a3920924881a91608ad135fc833585d6ffa9c923fbe86f2fd9ac4fc5f8fe8425d08d7b841cb7d1d47988ff5c1d416b8e5bd3c8f1fd05bf44d565cdf9372c7f0517fcb221fa491e9e55089240c3ff3012d51a3079989aea9c151ef334dfc9406c217d2f84f717dff5ea799ec765b0a494fe647c144c154c043295954bc553a1d0ea4eb8a147b1c9ec2b9d259dff72b7ebd33c9e6f4780c05e63aa672a2051d3e9592d7e0ad4d04bf197ac05e6c7018bf59daec7412f1499a8c58a60d668997e32c587428371c492d46dd602fa4aa27f22d96444d444f7ad)
(br 210
(pk 9 29 0x163840d5d195bf492e6717f7a58e3987dc974b309d53e4d3f9376c3a722e8fd54ff9547e0bbde5fac6186f4beb0fe552229b08ac5a9a391f88f987e493d8bb29ac4134ddd63f735491582e5fe11e86888ff5acff935db045deb5c310c72452cdb1f9d12446f422fa5f328930c141b2f4fc0457530ea96bf82e3a1ad68acf38b48d9be84aa064307b030d05c7496c655223fadd4e0ec2a1a2013de1c754f9143be6a201bf8742fa4b08ad352f96312360544660596701fb997e633dbdf81c054c8881c47363f8493f80812f9a9777f21ff9213a59532a295abd1159d4fb78cb05d4599640a56af59366b148b20ea2c2cca640e0462cf4df54f88ac6ec3280b1fe6fd24060a2a5d55e727b78de9452b13d8de4d0361514b8ef584be5b09d1fa36070215bfe8a7b9bf18dffdbac0675dd8974c99b3fbcd462c06af77e576664ddfc56f31f493763a8b030f7842344aa0cf17961190eb40efa0ae7b6619af8d629012783b9e338c456459764fa3945d08c657848b3350cb916741eef6884a4474febfa3)
(pk 8 23 0x324f75f807ae2e959d6663259bae5d422eeda8888225a0611d33136759ec61649996b6bf9e6391fd7e2fc39e7b62b410ad508bfd789b4acd8ba8da9f798bcc256d717e06bfa26cdc840cdb6d4bad2d52b58b626c674404dcb8cebfb7992aa24d896bf176cc92def719e16b8ccebccff81a366a5a3be8293d05ae256f3d8315f80d6256a27f8447b1be5d163ac22bd682f665f9ff1e737bcdae8d92e622258c581dff3ad94c85c75cb6bafc562fc887a617e729aabb0e75a1f8936634233f061a334f7b99b579240c4591f337f44b23f88b96a21ca36cdd099656bb2c819240b32c396603d3208d157e49767d016cd6219f2cc9bc93c19889e6d66daebc92e1587116f12e66dad8b51cb01b858111fddabc15ae6fb27bbd))))))))
(br 90
(br 120
(pk 9 31 0x32c78c7e8740e1c1ea43ac56b87de446a73bc8f8bb27e828352d6a5be940ed7971e62b1b167d4ba423d0192b26c4fc3793f5aa5f2c67188ebcc96686b959fd79170d81a033f18b529a4a2463faab3e9f718706c968b35c8b1197bb50ad02cd7e7916ba908eecb1e8360dc834ba3d8ebdee458945cac55c5dc823fba92ce4dc6bb45abcba743f15b2ec856064165d176762d8a1dcb48573e7b64d5ec52bb58b47d7092e9e9793287f5ef71192ccf28e1f1dd6e4a032fae524fadbc71ae350596f3093908b2d4b5d1cc556d9f25871ab120c5c5d908a92bed96aca07738f45acb579671209fa391b467a22430598a9af715a0b55836bb458ce27ac4d0188c54ed9955e6879372d21328080cfc03126f2be391211b4401f2a897cca1204e5816390691c16485457ab52641d6f2c6c3c1c6a42f70dd290586c02cce6f207334eb7fa423b9251706d96afc702e82faca2cb06f5a15f6e2c03c95dffc41ab097e529e2cae5db187db1e854d78993297cfc41badbcd13171ca3ad19c05927f)
(br 116
(br 157
(pk 9 33 0x1c1231b4839f8e825bd05dad649a95c62921e40c2b4a099be679de971c84d2b2bbe919744b1daf519cfb2678576a88b3a72091f80c394b0c3f0fd299eb753e30372eb1b791162cdf461f2ad5715dbc89691b0656b32e2282f5ed74bd37dac1baf1787d735390b73d75116bb368cafd736d69935793f28cba1ba6fa0c9bbc8173ab71bc483f0581bd21c04aea2d8ecf449a1f5ed8d4f6c3f3bc490961cadca67a0bdb1954c4b0241314d1b56aa212f78b870b18d1ae62f0f4d8d79df4c774326bcc5f4512da6d0f4db6974049469b79c6638b1c9672cf5b451a4a268b5ed145dc6698aff45e0263de438940be3af3e967dbb27e0fc3a2c8ade46286532b8da9a8b808e17f4dfe353947623e51b1be994b29202f330f8670b5b8c544c96f5cdde2528cdfb72eb526f81f6537836d3f56aaf256f29a2407db0fac9b65ea2b5248261b5a36b6d21e382d986606c4b795e7d6f095bef73bc727e9a2b1dd6a7396834fbb7817db5cc9236894d635ab9f8e0491620c2ed733ccca0a2653af3195857e0f6cb38422bb21fe96b474d6a023696744d8e0b808da2b7ce15845875d298ea5c26bc9565ad695a8da26406f667)
(br 162
(pk 7 30 0x3a00be3f31d3966798141228f56ea707f3808fe72f95b0f82e1c5ad061fce1d2b61e31182a9cfcc3c4f9c186acfbbc1fa0d8a1b88e23f75be2d26ab718b1d1e0cc2ef944d06c50dd041446628295b152530fb682fe84fc5cfa5f435d54e246d9ccb8762cc60298d1e3aadf0e7e0dac4ef2168607c911a5c37417f5ee039a022d5b37b9c84edd1)
(br 107
(pk 9 35 0x4796ac1d2e158bbbf9af75194cace67b3e1f9e57522e312c4714c65d0a2edb80e56bc95f0c1122d79c8c734bc22b19117d11bf6955e3a70ae2e2edfc24464b94c9de862f59ccf45d9f09378fd46092e5726aaf1a1b30fc8f0395e67c6bf959988cf4c6a6510e5147a3394d8ce81fe35ed0d8a57e66331958183e0a933d671dd64832b88aab0b91175566c1a9c5e3c8fdbf6291517478c86ef25f3e416a30318ece67842740b763a35ef6d44ca6723d69458ea9ba1b3e0b2eb3043911a28b8141751416fc2111b3ea319fe822ca9416338e47eaf67121d83a337e447b8c9651d64253767d241188aadb5ae6ba9ce1a82adc5e0f8e68f5c8bce79a05ebf8421f04ed6cd94705d7b3cac89f5d48ac55c92c15a4440dbbcfcb233f18bc0c1b99c5d028df19cf9c5d55d7b19de3f39174e7110919d6e928b8b9222091ab416cda1afe8f5b9ce8b8e62caec415a2e4928f0d6e67a9dee970970d1b24ac9ce24970d89a41cb8ea5d05de6c6b23f1d390678af23832e1f178286f82ec603391f9c19797ba9d1779ac925f68c4d5d0e4acce4857b7bdf2828994fe2aac921c2b024ae087d171e8280d4e0b8ce2587638b3195c399aa611d1d7)
(pk 8 35 0x15c3afe2f3d2b1062b2197cde028b8e854959eb26cd325828e87db687257d126c9f9a5f517012287d6a312565009a6312d00b95a0f4fe2de61ed115e5f5c3f1730e829a67906b17d18aca569bd2e4b5b95d78ab53da95c5e440e57abd32495a6fbe9de41b7eb13387a6f53b7e5f4ad4df2f2b74d513bc0c01f0e532b3c5906fabf9e94f6295a9be77994fccf5b92d2e4b8c15c5e4939d6439f8b4ef095158e7c2ae1b1af61f21d3667808b5352b75cdecffb824970763860967aea2d82c6da33f8c3ad78bcbc80bddae3b16034df3f7caca8a5c7b1e4b9064a1f43c70823688d7f6fde6b38578dae3a027eb533d6e317bc5b5a9beb2fa97a331c7e5719d4534c73a7202ef3539472991d2259c480b3))))
(br 104
(br 121
(pk 9 29 0x548ab19fadf9de68974dbcfd2be68294613b6d1d7b1144416080bb6f98605c69fd11eecdbe790528be43415bef3e6df834c2e740f0173d1eb5a0929c8bb0d6fe894c226dc3c6bd81e028316516bbe8375f415fdcabd8e5bfb22597c8bdbafe698b68e265bf4d5388959bf2f76425f40b919345e561a624092ffa593abede4bb6905cce2c6da51954656de505f62e39e5e252b861d0beef18d2dfa8d4ebb0bd1ff814eed7f0877e6998d99ff84d5395ffd5e99a667dec5fcdb37d786fff36e19a6b22d51c3cd5be41b04d72922c9129f1b5dff089d0f7eb476d8cafa6ab4a3b667f47378919ee0cc61d7cb9ec901397d6fd568bb6d1e34facf835e6cf88fc87cfb6716b7e1cd58f68c5f0e6cbe9aad0f346ab11b5dbf7fc7a1ade54e3a8bb6d2adda592d1d0585d6a99946dcaa6dff16ad66ffeb7939c0a9137744f98f410f817c651637ddb22d781c8546c482ebdb5d8c3405e71635a45f90904ffc6f22fd2ae9c6f5da6a090b9993fe34abbd87e698db69a3ad1c8bb6d9e70622116f866fcafd6be50596b867cb2936e4b5f85acb48465ce1adc1bd0f2bc09b68792caec74e927b)
(br 115
(br 145
(pk 5 11 0x62bfe8dad44cabc729adf9163925bffb6b38466505c96bd97c3565737f)
(br 94
(pk 6 22 0x13402c4d5d372108e972d0fdf80b268b472a717aee2c34d217416bd86e7b20bbad87fc51a4446a74dbc4c8de7768e0353adefbff783)
(br 171
(pk 8 19 0x268fae0c35b63fa6834ca727b4161b8febda9b05c4cfd32cf5e9b783f8f65ec36cb7d5ad1c675e59c172ce4751072ce21ff8cf796286f2f248fec76a55edb22f159f3eaceab4588b5aae06bebfede0ac5a2d3135169b92eec5f4d289cafe4df4b01c2e9bff20bdb57a6de0e5a4153725dd8ff5e512b995a6459bf149b92f476f263b6ccc687b4dfa351bc4726dec8b1cd5a1ed673a60dff967232cfbc9a677)
(pk 8 27 0x1ad3a851fe926e623af6392880f7c9ec7f19e4729afe0ddfaf634cc2d5fe0b8e988d7b0dab039c823aec1711b7e31a28d8e40fb72cf5e990cf253eb91fd7f6fc79118e5eebd816de14e287bd1ca2bb06c720eab4103c9296511ed46ac3d8711aad46d8781ed472de45c96bc9be7f5fc3db4fb832ebb4c74f146bd11a37b151b2f7a55f043de8e2ad9e96350a96919f56b3e69510dd9f2bdccbb0b872d37d2586ed83dd16288d673b9ee5adeed31f1bd049be345222c55dafe53041767332b914d5b3e4b0d53975af44215ec38473b87d2f167d11a89a6572ec2e1f59ffe7c99544698d5ed7fde4b206e7c3fc1637fbb485d04f79be15257a6c3fcd2ceab7bfd19fde405d783fb4c0bb7856b7eabbb3fe23be4ae652980b099536394ad16b7967fa4d50ffa3b790db3))))
(pk 9 32 0x164178dd4a2eb5b6dbca6a2c1b152f7c75782b95441df22e61d5ebb396df759005b1405bf4b179ff6f070e6bff117d5cd5c0f761fd79558fa3f87597ff793ffe651fb8d3379996388d56824579bff4469ff1111836ab55eab45def4d8352ea267dbc1b2d038227fc65f5da2e06f7925b5ee2d11bebcc5effcd1ad328df9660ee8e3fbfe1b9a6654a0f5445494705c44757bb372ff4d252baeccb69f3b14a6f30d005d7868d3c71dd1b39d4dbdc94c7f31697f9a379195d47fe020af9391bc96921d2bc726f66332d4b95c92a6df4d36f28bc301aa20a3faed0cea9b597d45f1c1c93ae1946bcd345e4506fd3ceacfb72b25767d47e5670f87376db1521dd1c7af745f1c9286a72507519ec3cd379fb68f67c7c8e5ff2483f3dbda38eaa31ecce07a651cbb49ef65a38979a90ad6a3011d4bcb5245516f28da2ee5ffbcc446836d73cc77073368fb645d2e0e67578f68649b53cc772b)))
(br 162
(pk 0 0 0x0)
(br 96
(br 115
(br 132
(pk 8 26 0x165ff3bc96d753667d131f488df20b8fcdf9a446ab3ca082a6f80da3be546192a9cbb3d348d1f205ecdd80d054e4a119d5ab2af61d3de8c584b864a8b05da47a1af95ec396567329995ec0f072ed9e2d7fcf32b911a097735167228bff76d23d0d4333c74d24638d5ec1b0f57fd58cf55e8e01f7672760cadb4efc2a62c3b7b11377abdcd239650c34b24322fa8b6b4c4dbb7c9be14db491e81a394591f1d6a5db5a3add128d3c160ef86316db1cea090db76736d2469ff95fe91b033fe7be386f347a057d072d03da8c3c960a74e40f1635f1cc7b58ef86bb28e4df4b2e7fe0eb553d11a80baced77c86e4953d91f)
(br 137
(pk 8 17 0x10da5ef29b65678ce1da376861aa0b68e170eb4ffd041f2899e351d7fda48c69f7efcf95fc34e18cea7d052f64a643ab2af7f6729b0d49bac817b3bfe05c7da60d872ec1cbb698d310be4652d5587d8a0da37f4d1fde3559ccc87ccd04cf7cb5ad2bb26a994991ffb3b6d1b037a3b487d77340edc85c4618b1c5b349aaab26eb47ac517a0d85ccf1eb5b76328e91c0b80ba6c3d7fd06ce1f8b)
(pk 9 34 0x5c72059a665298dad6a9b3df65164b35a5a0a571523f28ddb4d56a6fa9c95052e4902e751b5a81b44e418d14b8ced1d37c1c93ee430e573a2bb5aedeb8b3eda1889240c1ced92c06d1dee651321b1f58e034155a97d72b92924971fc368e9bebce8d836f75a893b63535c7c68f4669b6b2395a86958fa460d302c2e0e3929aec688e11b8596a4c8358605c0b91ac88fb63b0635ab4137c2e46b5a20eb22650dbfb390cfc1ca8ed81909b2edec53eb38da0edfad42ebb82c86db5a9583df6c6a0353be99740b1b54576cfcd046b7db1f135eeaff25b5676c56699a65c53032f839b6b9a2264ca1bff87d698e88c6d24944e576b545eba6f899126683685da39b6cf7b93551b4df4d5a8d4db3c8fcb50d2bc52c928adf4c786264929ad1c675e716ad4f45aca70ca0581ff50585b0d5cef1c945c2c82edf3ede8c4a356b470caaf37ffeb5254d33d4db3)))
(br 94
(pk 6 27 0xe2b132651ff1d8bc34d590ea49173d4846d126d58aa20297111fc3ffbd65047289af6ab5d8bd45178ef720c74c5645ed5ae97071d5568fc68731e1f9ecafa3)
(br 111
(pk 9 32 0x1e61fd36ca41aad7bad49462db426c2ffa4d5137cbd5cfa1b06e7cdb70b2df9a778ae5ad68653fa30b91d57b0ec93f0fd9534992d60b08c7576778be8934356fe8fff111e84b9dfff147ffdb29bb251d8af3117d3feaef947b95567e51a0ccf7ba0baf109b0d31d355943197324a901ecb5b0587f4d835b6313bd4de8e1f9de3186491b67f34bab4a9b4d3bda383cd6817b259c6493e447a4b5e8e5ec36d913941a6ca5493d35e74ad06d1641b6d561dff24bcce6aab905b6dee2087a318a9b08bbd3474af44426cfc44f4d0f2d7a39a38c4d1f43e8c69f2ff1d5925ad46d1d942382ebc075e71a07869745ad57aaf636da2e77bcc1a7a113bd054e316da2e8987ffcb59d3186d9e7f0385a8d35259f59db649a6655e745ffdfe7124367fef4ffe32cab85751ffc86d311017297d653479085577645d1146574d5ea8ffc5a22ef1ebe40c68e1c70b5d8e9bf5ba89477b37e3e51cf8dac6a6c1aa1a2d36cbc70b4a1c0eccffc7fd65f4c9aedbbca381c756b16a0ac9ff3f536ab860fffe698422d68e1f5fcbe77acb15562f9725cf4db9a0e97e5de6535123110139)
(pk 9 31 0x4950534cf633db47054d5a5ebce9bed77d04d79fff0adefc37af1ff3a49867cacd129f5c3a1de76c9c877cdf4d15a5092ef017ef1059ec57a3ed944454d80bea9da6258bcdbbb410c7ea8ac95b158d097e54435f44a9baeca03544f625222b590f6930cf4a2c3cef4d15fbbfe7486a6d77cae60218b0f2f2b8f53505e62522fab70f534068a9def173ea1c783a343ad302e7b329b75e820a5747a8add4ef78b347514586c0ca25a3cd6432f3c72bdffcd245230c52c4bb72c9c2d2a09f57bf92df4d3ff0dc19771625d11a075456aaf6f31c85c96d1a79fca0ac8b56e39eb9ff5145a1ed82836af3e98799a5f2ddc19f9c654b05129c8a968e0d95db632e316abd456b22258b9f3ee49c734a6f8daf724ac836af1168ec5971a396b864d650eafadc15177be3a08b41b4b9a6b2e545abd4e493bd44fe145340c8d16975d8e5647f2ed182a4eacd0f70c560ded97d16d1dae8f1fd6b7ba5cfc861c86c7b5))))
(pk 8 30 0xbb6359412cf2e49107f4741dae43ffed883706ab5ee2647567dad4797620c1141b5f328d9db12932d6be9771eab4a21d2e51f917be7c31a3b886f35eda5f2225e4ca8f57a2e49c7071d2ba8ad4fe22d2f8e1b23cfc3b85ddef1556532ceae6dc58bff436ffc2b43fd20d7de3d1d302c3ced725bc1b475e8feff8996b47a1b12479ecb53283d96a1bbcdff7bda4f3edb19671b79e8b937f149be7f9cfd4899b9b5aab55ef701b4d53a98e494a1d4f4431a7f47b3f3417db635aebb1c9e716492edf28bcd2be38375aab55e5dd11dc7e0354f6d2f1e26b18d3bc7725a3d4ed707039fd4d8eacf95c055e9724dabfe3da283ff3a33148babda9588e79a220fb6a373d6ad6808ee8f2b))))))
(br 170
(br 137
(pk 8 26 0x5c85a11a23b9b61aa31ef36294d82eae1544bf381763bb5b1768cfa8a2ae36988f62a897fe6a1b9bc1e8443fa3a6f25b1a9c133f3a883811a67e0383cbe5f99e024b24da882c56922adc058e49f3579be8ea184a78a1ab012ab482e291aced6cada6ec75ec24a7ae31e3b4a9f50a88fcc78b9dadb5d6bcf1b76a5c8d63144cfb578e098449e03466da5f5cbfa4175ed137d55a9c921a0eb56b8c4ae7e704c1b51c5c2ac3da917a70d496b25f44d6e3afa36808b689a448f330b69ad4aa12c504cdea614d1f349e5fa880d0be713cecd24f110d58d6735d7e24c30466e29b6348f97798449e745f249884d8f55698dbb52a8eaf68c89add4e3a87441d27b19151022a83622b58b8fce7a19d89a4f6386cae5f9793c1daa6f8ee4d3d32a1868fc49d3)
(pk 8 26 0x38bf1ecb1b78a9207a2390122e28e922d58bd9db6a9f04c62d497d469215979d78f144f1fb957b13eb7638c4d2a39b54e75a8d42bf22e7e75aa3cb954e678bc76c76a50c26d469d91c96aa13297d7a2d431db1c6d2518bada54e2f8f0821d7f2e5a9246d1c94cbf9609e1db76a87ebe740e1a3b26e2967d76c63c86daa360487a1188259e02e2476a33a51aa94273442fc5c5ea3e614de76753eba15a881d7))
(br 178
(br 120
(pk 6 10 0x8bbbb13fe7e7402f148b8f319fc459fe5848251773ee556093f8e5e6b2c67e2f5f96a49a1)
(pk 9 33 0xc3c058ad31637d0aadb688b45d9934c1b37fb5a53012effe6daa9762521115abe71e78c2542b27f3cd48ba124a2e3fad50d1f72cb1d335dff0fdd6c734dee021b428b8886fc52fd6a37e92ee185bc9b06da644834c4c31f97ea179808de44a923c7effe5b287f2981aca3d67cbf21ed81632912eb67e36d664dfebb126e5ff29893dc5d79a9f084040b29eb8bf32da89edb0120d1eb563c9b00bcb31d598b43622a90c441a259556db5d9490cffb78fe29d88bd6a3aaa97831bcffaa1d0e87ebf5917e454db289e043ba0c65863d0e94854eda3de67b5192e83b6cb168ee86c7250d636dad2a717bdcd35d1b4dbb26b9065c5e24d72fd7236c5c83e6107b6973a04fc62b2a84b1cde69a0c341b3b5b45894c5748bf985fa7fe6d81eadf391720c657fed75a27b1c74f9d965aaa8384a4976b936fcd4c50924d3ff1ca5c6372b734d8a5f96274652fecb5db68a4e983408c52b20d88c7d4a3cab8cc7f3107eeb263cb1638a24a66f22633158c8a443592f31dd1e6381508db2249415964b0f328bf55c7bced4db34d4cfe04917fd8c7f251dd6aa1799ecff))
(br 186
(br 50
(br 120
(pk 5 10 0x1a1a22f616368ac24d0ae8257e634195f6a86bb)
(br 137
(pk 8 28 0x2d47b8886ab15397f446202d7052997a8f82f31d435ba79de297d2d65c86411a42e67a1b24397ed4b50a33f5c22a62691c669906299d14fe8c4db9725f5a02af1b554a12d25c96f756d2579b190f6d6b06d04638e07412fd6ed71d4d0116947ec5c37a7b4a48175e75ca42fa741b44c4ca08d620cbf4462ded2c53eae856b5ac72e6346f16aa89f4237a98378d54d4334a20ba6b3ea15d4be05c8a2edb6d437e29a6b15ab4856a48341abf3b89)
(pk 9 38 0x24968b5d2483a5c4586f62b5955768b8bc6786b2885728e6ab9749f9c3526fbc8d53c1f547295d0ad61c9a5e53d8b1a5ed4a74b1d62934e4b549288e497cc2d4379ac762c592d45f5ee49093791288af2f6c37daa68a62de0c751e70886cc696118da425e76d6227c5c0f056e5a97844c4db48d888a438d6d718a2e5fbd798e55e97658ebeb1c5a4b1e5136916d30c6a10d45c2474df16f3cdbc2d13227aeb126a8a15e46d0848783be1ed35c8e5a52153056b56b9281e4b634b822ab05e63a39db7d08d8924db8b9b62434dbf71b49f0c05d04af1120e2b496be68f51a2e0917f6b44228a66f2cd1ef6c4d32c54cb555db1b506077d1792d16223a0427a18e9a9f458568916adb8b8dfbdebf1237afd13ea48a29f42a36308ddb5a5e4a15a8c46817390253df4eedb4525aa0b7ed1d6e778bc74722d50c792b25e67b)))
(br 120
(pk 6 20 0xde487fb11c92a5c74c25e69a3b8972d8eeb2a4093bb2d2eb575b1d1f4257268d3de3f97e77b47091c9065d7592da9d692f16bb)
(br 180
(pk 8 30 0x2b048249f6bb6972f82824e81e6de31e0d549a62961e35b52d1da4bf1ddb5536d2f4251d6c5be809246f13c4fb551a34d6a412d32e70c06e2f471c856aad68b5a2497da13e8e7362781d735cd301ea83076a51e0b37be989a1cea0a3b85e3bfd1449edfa8f17117a2beba81e59edc6b2fd128e575aaea07b48bf5caf5b9d0a97782e18b3c345f225bb5c5e67a582f9a7912a36317e94148efa524a31ec9799eceb10da602f3255eb37ae36ad5422249c7)
(pk 9 33 0x1476d63e0c4f1888b795f1b17bcc75f4920ff6b17096d4da1fe58aa3f8dacb7387e4bdad08413f86da8de3d4ddb1ff543f17f16b51fc5e3ba584f0e6d89bd12564d1bcc5ec767d961265cbb1926d75cdb5e436f1c240b866d8a31778379a5df5622d2b9ce235e31250d508992f3878aa1150848eef302c6e6d8fda6154fea10221b5dbd62aa54cf4456b6b94c5efa2d0f3c3011d578ea5f2b8262e29648ee4af3249158d1e1a3f03a7a2cf77ad496a123da84dfe5a8934b1cbdb0f5b64d122a85637cb3c1aad4d31013c198af3659e64f3cf3f54d79f8b1f07a90fe64d9ee387f639dcc3c258edb4d866f1fdefc21043cfefa497858e98ade66645b0851302d62a657975b2a81772188fd6b4212456f9c43c5b0843d0f6855e5e58edb0ff4cfbc3f3a645d3e35372750d83f9ed182c66bdebf1d474aa5ef6f53e244f4d6a5620bb6d1dcae3b171f886de4522c6094964bccf63ccfc315529b4ef4a1eb2a5ad))))
(br 20
(pk 0 0 0x0)
(br 78
(pk 0 0 0x0)
(br 132
(pk 7 37 0xc57ab592c52419947faceb7589646f53d1255f89bb7ee8d9ce7d4dcf887348357349e7194ee5e9e8973faa4545b1dc897ad162db2297daec682296b4773294c5e4943eada82e1a0228daa785128ff5622d1fc9236a6e45259281effacb194dcfb92fb5aeb45abda9328e417278680d0b251ef31d)
(br 74
(pk 9 31 0x1b60a74ec6b51103e28ffd102075f8fd65fede3baa950b1cc6ab9ecdb144a0426a8ff5aabdbd943c75531d9fc5229805ff6f1f8ec4cb1402ca6020e16d1d9292684756529d95354c445fc7071f8f50c02c082da5263559369082ee7e9f79b776eb36cc7ffb4a68a576eb1e8fc7f0d886344456b51d8ffcc83b90d7d8301bfffa5176514b1546f31db95e97e025bd7a1b727f284bfe78767a69862f50c7fb93f14f6c04863a544bf46c45caa7d216f1d483b91fc767f9bfce98d290bac774e0baecf7a982b321ac11db22acec62b79bfe29d8c06e7dd923b8127f1115b3e8dad59367bed8d02c9411c76354bb3b0eac6451880868ad5e7a799f8dfdc8fe84a7622af830909fe3472225e41c8325578f5cf75eb43f94c05e6e7b1c7a0dbad6258bcd947e82d8a01a1156f592f06d3072a26bd7)
(pk 8 19 0x4f65996a17987e8b358f4923abaa245e3c0e2b90806872fdaeb99acdff44af2b156cb2c0a57edb45ed4a26b1832ef324da81fb2ceb66ff8b2c9fc88c58f45dff798e917b647e9906d21036c50636e2e1de857e61e46e872cffdaa2ec50f524cb973cd469974f92e8befccb5f93540ba0c46f5216f6a437e1c936a77945f684a1026de58e6adb55284e46f2ab2c89ff720febd364a6b7e3937bfe3af589beb837ffad)))))))))))
(br 162
(br 106
(br 166
(br 143
(br 132
(pk 6 17 0x1c43e1d46dd5be4f5c947ac399c63d452b44fa8c9f362eb58bdc5ebcae27ed83e0a3a235ec5b55b193d2ac80f39)
(br 139
(pk 5 14 0x1d7175edf5357a6dae25e154a3ac6b76d93d5603)
(pk 9 30 0x57c7c709ce820314d47177d6da3d4c70f2cc7855e712d758eaf16ebae2e7e10b10b033f3ed04cf68e13cb1b4ef6316b5ad7769cc826fa67972064d4ae6512c7e2dc2e7949843f5316bcde0ccf0fc377a2f72c8a7065751a0cc20df1ed9ea0fc0c52bd6386941d0190587e5c351836ed4f2e744cb3912a693642aa44c90b1d433aebcb9d1d456e22eb7d0f8aaf08961fc3128ca0add3f06c5e2d38fb83f6fa0c5c1ba380a94fe45edd4ce2fb11fc53dcf3887c5e71f7ae72c2f2ccabc90c304c34ca17a514ca927915065b985750a1f25bd07f964f20c356eab7598473866d23cb1cb253ed7a1a36b0ed8700645f895ff494aeeb3f5e806ca0db6ccf00feb4850c358d6e1c867205a3373329cbde16597aa630998f978a7ae0f7fbe10d81e6f89f0f8a5af6e3e8f592bd8bd753ecdad1d5e4a82f733c534f13ce43f1dccf9095d461458e5af62d83adc5490cbd067b9c5f4291b99437092b9e39b5c9fd633a36408ebdc25b96f623581b0e649ffbace2df0b72a67b9186b659b407949647ccb416386ab2190dc71acb0b31ee2db88161998bc66caa62926f8f99647559ad8cd06331ca51ccbdd797)))
(br 161
(pk 9 29 0x33613c8c32990386c87ba3580361f088e9b816485f702b59352dc02358753dbecfb9f1722f5e1aed6d88bc36601333325328636dc86bdd10d994fbc45c8b5c6b1b4beb3b7454260af8be6e18d68303622b399fad9849f003b5406e6664cdeac9eb2e645c096c358391716eba7ae5b875d4a32a6bf12222e1e0b08bdd7ed179485207187dcbd1b04c6b13e82d7eb0166c6aa70d623eb673c280e9b92236202f5bd4beb15589f615cf740b96766de38660243012a8e6a76b90b1d8d0197aea61db153c2dae27c06f5b21fbdb64f2a910a42a46c4290a48e6ced75ee87b9764e78773fbaa657ab4716a9b6ea682ad6ba6bd58a1adf0a8394f21f103b3c5b220add1cf3370d174d0ecebc6b91c739fb67be1658906d891fcbd1765b9e7da8d1b06b5e523cac4026b00c15c917dd2e69c0bda664616d727ce4f63b36a7116486a16e2e6da45c0bf79988f8b9efaf04deb627c8304f58dada354cce7e4b758e7ceec1aa94dcd6b27b)
(br 173
(br 135
(pk 7 20 0x10cd1cfee23b1b564b2aaa64a41af6c721d88e6391b6e4552211c239132d1964532283b6dd19b3bab0ec45ba86bdb2c3946f76d9481ccf1503d6e393d50eacab1f661eff46f99ab757b14ac4cd5645538f23adb5b83a1e1)
(pk 9 33 0x337590b2199837fac47c27b99b29bfc73066eb430e655be39f1418ee099878e6e255333f05f84c2ca7063693d8e6ff1dc132ba8cab347166c7cf9ee340d8f71ee141e4237c35cf1ccfc6b68d98439a569351f8efa987f166cc335cf20ccbd60fb0bfce3a7db9e4d59f46ceff0d59b1864252610b920fee91b3688e1f8dacf86c36b9d90dd66633f70a46b1d7c1ab953fa4a4d53686e2d1d9850f3991cc34151b578aa42419cfeb3883c39547a368e94c06c76dbef98f36da186e39b2c38ee09f50c3e7b0a40f0ce4834e3dcba7623d6dd7526a9baf62f157ada363c2c7c381ee4b9cd85fd64a5267d37d73b0a78bde3cd2b32a9ea758e442fb307c3490fbb6c444fbdecd86bf41f08762cd7bcdb88287913995b8da1b8e6eb1ece29e1c66bd9d0503a1b89e8a322f31d4a5794d92c3c70f686067dcb09e44ebdb57f94c6d11c5b1d0566dae3d1ccec328be16cafb85429cca3611edc23d18c2c5237fa7d1abd8cf74fab7eb539e61f081c0e9e2f0bdcc8f6d70507e9c5423ee9cd9))
(br 179
(br 175
(pk 8 24 0x3b029ffe92c7aab4ab1ec21df6848e6cb01f0c5f07c09571ec2cb03db692d7b1afdc013ff3cc261016520d595c66131cd6fa3d7b1173cabe65ec73a2e32f3d4daf7e6537dacb434a017d8724b3e91db208ae057b0d5ac7651d2e8f616d8148bf99fc45c7def2206888ffd309e8a9f895566d11e35fbcca0791e3e7b0791f769140f07cf636a08e6bdb323cc7d1703c14cc8e47f5b86bac736da5c247636beee83c8fa4259f89282abfd8a2c18d621e1afdecb5ed4c12222b6b88f95b4fecd8a01b70047d7c30b1faff19b320f807e999eb75315e3c29db07de7841f550d7967bce659cf6bdd9)
(pk 9 30 0x613b5959f4d1dce73ee58f43f8b81afba2ed739c751ec3f414cfa51e91f351723ce9ce7e47ab9d9f5eb370edf661020da768329b1db63d99803fadba09ae9b2db686ab7ca6664a73afb6c74483be16456bbad35eb68d80b6df44fa3d8ef7ae6442d6497ccdef6b9fc2ff6d7f85217f08fe3c848f62d0a4b39c440af7a6feb6058f13ec725860ab51fd47f3eced17336db1d5fe1304c2a77bc834dc7a1ac70908a51ed05b65301333903f4a3df5478fe01667d86ef76d95451f2d0c3b052ab2fe848830c7f7d0fbb5ef8e2bfc0f59c5b03841f03c4f807080f8f39cc3ea613b25051ca9cb8c3c7ccdb1c896eabd710e4cf29478c23e0d5aa369f63dbde2bb361866db4e14a9c6a7d4785384b66daaaa382a392923837c1f47a5d74caac24d5051c88e67a8ebd5ba984716def59d7f3ad6028f6db1c15f4aa12a75b8d7cf053e16c212e3c314c88449f3ad86e60a0fe29110dc6f8f836e996abee2843cf6be3e71eb6b7b3e499346db5b6d71cd211c2f1c7227d84cf0a49bfd2aa70bfc4cf0a59c0985845bfc013935847c52ceccf7a628e9b9b6d9cc2040acf11c86962a61c51b68fafd7f85202395b9d2dc04964197cf79ad8b96610e65239bdd9))
(pk 7 22 0x3c5c71258bc15e80917fa7afb8e0cf40d9d62668371da79371cc3f2c5f1de1ee629ae6679c1c31f4eaa9ebae4df330f7db26582604ad99e1f7bdba294df1b43b8d88da3fd39c0304433aa67dc709596bcb882e2f72dfe872ab1c3b89039ec952ef359db)))))
(br 174
(br 173
(br 135
(pk 8 20 0x4135ed65377c8e996c1f30db87c0b9e1a82f29ef553ee3998df3e9d6cc222322e708337b2b6f782be5071425e10b6197be36a7150fe69a4fac1476c73b8e1a238a99e4b31f145b00aa91b639d333e8ca0a9ece46c4e613b590d31fe3642c351e7d8ecb2277fc44945b5bfb8df0fe1b9f63b3a1dc72ab29b61b817dc5ea70f809c9ef4dd4e0a4dc7c328a3bc16c48d98ecc66d1ffe1de258bff267d3f8c9fb37c153bf20a3d16fb32731df60bdc09ae535ef7a87d1b4dfcb0e815a69e0107f2c6d55860f86567d7)
(br 165
(pk 8 21 0xb3867c6c5e4715b067de8df2c78b94e16cfe1b703e1b84e6114a3efb8e61acd8647622061d0e9c9ec1bc99f43dd9c8d52cf6215a1f3e8f61a828183f7a930cbe43a0f5fd7dae15c75783c3abef70fcebfef252e4f49634f944f8275fba87c15ae2f658e63fc319b6695a56d2633b121939ca765565b0856aeabf8e6d7bd800fe70951f89cef15db6778fc353a71bdadc2a34e5224a2581e1c88add7a8fb1152dc7c77a3c659e05ece1fdf3)
(pk 9 29 0xcacb615bbde1eff7e265628f6191cee49c132fb9416ec48a5f72826b77bc7b3a7101c10e4547341278e95cec67d385408540307c07814d8677f86a4f65fd3080c33d60faf8665ffa4f9e60799eeb2f97874e43a14c276a73eb3860677fa9b1f2d527c9a9eac25f2f0aab67d8ce699f1dbf9c2a351cc97d859e19e3f7a33c28153c6dc980fac9a629c8bc75f5d61f433b273e8e609670f8cc1361f327b5d6ebd33d4e3a3b2f984e4677f6282f2fc85e712adb0130f66e553adcb39d4a077720f017d04d05ca7f1ca648feb7e1bac5b5bb6c743b5e43cb49fd5380c14733736ffe0afe667fcbe6433f9b758865ef1f63b5ed7558995280724b9452dd3cf9030e4e97c8800d9c8f1f0cfd24ceabcf79b99e0a3b9cff2b73eaf888cce49e7ced87294fa7f0e608db111ccd339c77437bf9b2d7b011c2c6a09f274aec24ac99affe381ca184423e619b953d9cfa735b8b6f52fb5c17e57a79b5c7a1b95b7a87d6ea717b2d2b6d8a90ac5ef55)))
(br 124
(pk 8 36 0x3ec1c6621fb92734fb7afd53b5c722787f91f601c78207ba9ea5b24d0d75070bdf674b272fc9f98e8bd7831fe4cece7cd97af98746403052cb3b63ed7b1cfb73c959615b72a737f8fb3a5322f30bf92e7fb3eab6d7416d913b235af67991847d45b0fdb85e82db2fa6e1fc53e91e3e08ff27da4c375d4ca0f658a832e22e031c887b2c84b2031e54dbfb118da079155fe9a3963b948d51d79d8821e1d350c943ef5f7889a0acfc8503887867fe0f323e2359def9316c1ac3a1e6c0fea2dffa61683f32075f0e9f56e33722166b64bb6c16c81d94235e43c70253afa056e5f04daa9050e8c86dbd3ed783e7a35b5c198243b2f50b56527ad2196d8bf27f)
(br 103
(br 170
(pk 8 25 0xf0b5924272044682c51397319816399e90a8e12e46ca3ef0839d308389c72454172bc2e26fec323aae7874e594836d8cad306b8eebb3885fa872d784d917612f8bf8ef990cfd0f7610192a16bd1ecfb6510bf564dc312b9ec7073361091edad78317df6930b67dde9e0fe643df5872335830fe971113a08e8f63b39473b67d8079e63b3ce7adc42c76752ee5638f6db35c48385b174a1d997ac3ba9b01c239e7667ea611ada611709f6f31d5b838fe4379e39f32cf5397cf31936e27f70f3bbd58a0eb71789d1e95afa6f063a128bbaa93c72d6b84d2ef061522125f33cfbeab2a6c4e89b4c4c9cbb61df9e5e9c8d30336cecf53db0c161cf216bd7d36be3c349add7f7b83a5c4cbd48da531d5cfb13a3db6c23b75cd)
(pk 8 30 0x11712a2f8400d959f08edfd261f2cb322b14c5db3fe24b39b5c8c2fb6df9a3c7bd7fb2eabe645b44c7a42c95aedb22865e617c5cfea708e1adb87a8770c088c722a4562add176b97a6910ccc2d925ef7970678b63abe67abfc6b3bfc85ac43e04bd2e616db09b2b766d72224562b0bcd35af8e820043b597fdae454dd947c1fc5160c0243d058a6426973ec9b8e0991fc91370246611921818cab74d53826192d97ae477e8c23b758c9f607f710ecf981efe5b9792654663ed71d76fb61dfcc937d29268a1de298a672e0327))
(br 89
(pk 9 27 0x3de38e1116db744e0e16d9a264b03ec80e03b242d4e3a1b8e617839de3a56d4e098ef847dc30e71dae23bfb147d023f89c7446b93b0ebe80486cc4cb5c1e1dc504c7203c3804d6a70e5f40fe42225e99d9d910261779872d5e3ffd1836d966eadd5fc721903938f63e7e81828b36e0af9d70eff90fc88657f4d1949dc5aedb1c8285f8e0361f33ee28f9f4039fc7b34cebac3e22fac71f27465130e97aeb673ee2b5d9659b7051205fe61ffe23d84e71c83c447c9db24b53bfed705060edc1472739293cb9c43210f1feadd967d431dc2b7db61d3917fad8bf2592259123e708180fc84322f25d90aa70e8e5284bd32f05256eaeadb091d0e7dd70890c14edfc2f3dcc9faeb25abc76cb5db60a76599726fbcc1b9d113cfea9c83179ce3f75a4c0a064a3d96e9bae62cb8becc9c2990fa5e9afee3ff2a01cefeb745af503cd258bc1925ade5cbe057cc5e970e1f43c2578fc4ebfb6d4e4b1fc3553607a6a5d983e898109ce45bfd1c92d7f4bbcc8856c4e1c29f40c11fe8be7f64888ed3707053a1161c707ff93e61b6c5e9755ad739c9639055fc44487f79be8e8080ffe227f5b6e2f51c88ae44e7b45)
(pk 9 30 0x6387b128b92c44c73a9a0a26fd9c2051d179cb5caf82c91170941f90e59bf84528ec6b83addb7e6bd1e48a3a3901d17f311f09e6ccf903045036d99ee530676228ea587528757c5ffa4e6d84faec72cfbcb84eb73e40e5e07fe61c0ebe8f27438b96e064b4dc9e49eda3d8597c475c99ef78e988d370cb749e22bf81fe5145b874a36fcc322f93b32dc86cc9e5fb2114657f05c70274db75363697d96e792cd322b6c380f080b217c8cc3b1c551e5f3917d627df35ebde0acd81e1909efe8bb7446cb2296c2f1cb082914480623cbe4ecd826f572b0ae51b178888c4727a6f6ef916cecb75909cbc9e778fccc45f65c43057af9b2d6b61278aae4726781e03111c4bc73647612970cdd47cc200fe4b9039c96fe65f25951d35cf90f4dbe81775ef270a896743527a5094103bde5c8337c501d7f27b9e67a1abdf58ef7f985b21ebd0c84bfb66d72c5228ea5c77ff)))))
(br 102
(br 124
(pk 7 18 0x2d15f960751b7c69b393432525cb6aa5d525cf343b7c5a35b6dabc972d9cf7fdeef376a9b5183a4cd34b72018c75f79d462a4329598c1be8ce5ce78512ed81497c186569d52479f8972c34d9c994fb5c136da2d88c147ef065f552cb56c69b5b13f9)
(br 173
(br 82
(pk 5 13 0x7e669bfc8f9cd818ce4c9e253b1282e87b471f2664b9b1d9356bcc3a640b963dea9c9)
(br 61
(pk 8 23 0x2acfcc56edc5b987cf94e5db30fadc845ed4fb327c3a9ea2590365874ec79c98d6df324f1d9102b6bc64047d2d86985aa9064279216f849e3b2da9de63fa4c1c7429c5850daebfb4758b2432bde384584cd0d26d79730803859486cd8e2b6b2cb8cbf232c98763221b0fd1fa3603798874fa68ece9ff799c9ef4f724d79912bd4f44a2bdb9724f934761972a93b5e84dcf11f304d1b5d48aea8fc371cc6d53b2414e2052e86a2db2787cd9625eebd7a15ad766c2afa5f4133c282659bf86a1a784cdf3222322f21cdc01b1611551050e30dbe672e0561c7aff)
(pk 9 25 0xffbe9debab745e3a369a6aff2f8a5670f12b6936b832fa9a0fb62718ff244fb0c93971793e9a63addaf615520234e1a6a5c2de8e4acc07aa97d659aeadb74f7cdb471d433b144ef1f9e6be05e7a6f6224d98c8cc33f23e4672c2c5cf2db361927d90506cc25f1212dc366c1432368df0fce67d66e4c82c2616f2d9252589f30c0893f324d8e44d5f70c8093d923a446eb33cd44044575cdabfc9e64e5871270c39fcb765c7d118d9d8cd8c95bd7c3c7db29a221f9d83808cf5c928765c0537129f89743c645ecbe49a1ec9930079432fa2fe121b36392561c701fc9ef5d41c86952e932fee8d09cf31d73d964f11b297056d3e1c8d15ebccdeb826011ccec0d61b21d1d95b273fb2f1995b9786719a0c88af8cdb31db2c38cf0043d334e18e6d7c3c2b4021444032e330f5ff7b)))
(br 185
(pk 7 22 0x7695cd1fe97c1c05e603638f35763a9c463b1d0ffe864e272db51c2711d9383965ebcb87e3743933bd5ecb1d88c95b697434d6b92e7e1ffd2b63abf838069adb2b7443f271d50dd93dadb415b8ebebcd468ca82297fe5aff52e39255fc971526dfc764fed36cfeb20ac9ac93cbef3271f28d93ccf6b83fd591fee6866d)
(br 103
(pk 8 21 0x3b5f466f9e44cc5f0097e3afe797d0ec9c593cd11a8c19ef21fd2f8c1a298fe60cbee10ccbea24ad7c779b6c7627612a3aa39ed1e1b74b64a307652e63fde507076947f0714ad6f992b89ccd2e7e930350a4bf1ca3b7ca33edbe273b1a767d0f288ca21817ba36d34adc729b4a1db3737c9a3932f83218b537cc3bdb0670894fc251d3ba322726330ca7d8622d3c73949ab85b6c7ec2ad886930d5f71c7e4a17e12dfa31071dc2db628d3554404eef7e4aa4436613254d61e9361755cf6bb47c93241d9fa503)
(pk 8 25 0x1d55788a2239c7acdd7a3fe4cd84c57871db7a665af64c3b1565e878ead7d7f99b2d047e4cc4e9453fd5f78099de48cd875797d1e2929911864069b99bcc5a64b94a9cf4a25aa52767198fd26cdcb844f97d3ec35e7661af6cfb5fe438da8c5ee38d4c76de6def1fb1d7f514df768e4377bd4635b7cc935b23fc22cf9a9deeb7dae9a3d43138fc4789c4c2a35e0624fe57af06db5901710e59d1c3f2a9f79ae86a35e35b68e02765185b6f4f24935ba8e59f4fb8e0e7ce580cfb85d501309ac7eaa5a387e2f13a1b0b1f89b676004ec2792169351da6e8679b32d8fac93b223aa1ebfd14661dc71db5d96f726f6cb8ed3f0fd926764f93a01f32f476440e4e713fa557)))))
(br 198
(br 62
(br 124
(pk 5 8 0x4b8c85db17d91fd1731d7c66b2656d9075e63994885fff)
(pk 9 22 0xc900c475c3b8da687a39e138e59844f2e46cee6b49368db3039d78404459609b17bc264b3f338be46e2f61cf61cb6c0406ffb5c6acfa9c1aadd1180815168817b40ebe9a59cc98d86f843fbd3ff2e169936766ae6175d3e28e7c26a899225f4d3319eea26231eecee52e615ff611259510bc6aa7dbae55edaeff82a5ca2e7c773cc27984d7df0f582987e5987b9c2646e3830a4bdf10a067febceb650f076fa8e1bd02792649ec610117d930f1538cc89c76ca24e970f75cc3ff1987571d7c57ad6c5c15f17ddda5ab44224e1c8c896dba675c5ceb64b9c8be1e050239f2ca36155926cee7628de74d59dbac259ab8e590781c28973c1903a6daa0c97d141eb28918967b289cfb2098bb6f1f1d341d441aae78f6230cffc63b339067b40b7e65f2292cc2529bf5af49cff838e65c6494449ce1c7259c2ed38939ff3b3ad7f23af18fe641b279abce451123233ffe33ed3cc8cc79725cf98b939d6ff9d8a224f7ca3cfacffe383c3dcb0e439db3f032cf611da5ceb9a82c7b288b63fe251bf87e3d95fb428967caf8f47ef70cbb57f2b89d464559074b9733b1c91cf95))
(br 70
(br 124
(pk 7 24 0x18a07e5341c038e392ffc82651871a76b05e1d5c03ff485ef4116c4b5ecda9d6ecca3135214a1d72b5bb58e41c5c34c1c0f16def539157af5aec7598f22e14b2edb144c0eff8bd64fe97)
(br 103
(pk 7 23 0x1e4dd6999ea36663969ee7731f3e1ccb8ae24f78f18e028f5efccd07cfce71ff69a3d7b1707c0cb38461b7c738ffacec7b857cd171ed9b0e48025e1f8d4f973afe3976acb1ced232fe7f11019d6252e3d89d28d37c992cc3be57f7cc95dae22bde6ca6433a28300a50447f7fc0e38d39091bc2030ce88911904f663cb96f9dc3)
(br 89
(pk 7 22 0x12bc1cd0180b55a22e22681c213559b0e7c678e59613b84e14672e11738675e6efb8908eb844ddeb1b83ebf89d44ec9ab388b886e3b0962b08288d2e27863d98e12b76ea6bcca7fb414954e973b4449c4a22908725c03273b38a1e130afe67ff2a511eca245da079477f1f8ccfe1effe971387e518d9d84e5f0345)
(pk 9 38 0x612ce38ece5117568947ac34fae692a5dda5fffe333f134ebaff9111da5d924e484a35e148b9985ed3579c75c6eb376a6e67a26d73ce2e3953669a504a5ecd1ed78617b5c2fed033de5d8e6389089d8b70eb2f7431ca5d8a8999e12ed0a3357a5d34c7ddff8f876ee829155f6a9da6d7fc44af9be268f998da452700e12d31ddaa0a6e9b446f38463ceb34e88779257c160fd37cf007fcb6b67e772a192c26fce38ad3aa135c849f3a1e9b82b4c8ec8cc3c258b82bb45f033b70fc9af7f0bf43c29c95922fff23602a6d56ae68d8b4d367deeb58eb61be738714a3cbd4e2704ff36ef79e7342f033cefe13bcc283f2759d7629672fa9dae899a6aa44ca6b7405cf45fb471cd967ac29909c6fe339a0f0c5b2eb03d3776ad6292fff8f91704e2f3bc1ce3847c46cd1ed682abd1bbd3088f1f62bb4be5c271fabcec7bb8b3a2759e6af66613b13b5c452e8b4622fe6ffabd7f05411389668ed2ec5513f8cc0a75939f2c7a2c944ca8fe7b))))
(br 210
(pk 0 0 0x0)
(br 28
(pk 0 0 0x0)
(br 124
(pk 3 2 0x7e0a074f)
(br 86
(pk 9 26 0x26ac37a28de8703e7dda225364eb985f3486149e25697d9c2bdeb4775ae62282ff9a72e17e1e16599077a7797c9ecf88a6abd7b051dd1e030ff0a2f4617b441c3eeb1ec446ae68b93d960a7f2cdfc0895b2ab57a6108dbab84e7b7fd049ac2f06bd2bd9808fc9ecb0e2f70838d6d87906bce4f2881984155d9746330167e5c7fe26dacf89a4e57a6b7a31b406ed208c8830a8d9da04573f0affcec3b861d95eeb616254ee88cc1c68fabd30ad5cd878294746c4e41afe5ed1bad135edfd9858894607642ab10b63f67038eca364052eb3e6ce787d6761eb9a0a2ec70d5d6cfe0548a3fa699fa24415d68d808fc39ab917bce76017652e6651e8ec705e82d35983a2e343795a00dea8afe3fc4d932054b83808b70e010d433da3efec6b9da28cf939a70c0bcec64cc7b53e2386b442907bd8ae7f044eefe039dd9c3f83252c71a13)
(pk 7 19 0x4a7267c388312134b83fb9f14d1e0f3f840f39f7c23b93d4452618b8522534ae0580595e18394303591ada5c0584d52ea9a655ffa3b9e067ed6c1f1adb43d06bad80bcb1c7e4527128c0b5d6d847c320fe8e82231fbaa09b9fb683e02694fef420d97f265aba6a5dff071283af448aef71fe104c5ca29adb1ed1765d1a0905440682dff4d45c0403a34ba9f73db69d784a3965499)))))))
(br 206
(br 70
(br 170
(pk 9 29 0x5cfcd5ea7d6ea72fb33dd5e825f53f11c8fea207ed527199b44b8e34ce857b3f7250153e036993dbacc24a370e8bff406383275147aad3b87e3fa0bdef4e71a63f8fc4f343ab79718f87a6a5c88cc6391138bc7efae50f9516877b42f0a9c81a5c392cfba1a6f8ef842b7f0a89ccf259ceb5a3c95cab2971e544e5c2ed1f88f741f0a1d61051221e3852eb230fb94157c5b83ccf056856e8f74fe7c73dd6c3c4fb2f4d7a42ca5dae55fc3e33e5f4fa9c1497032b42731c7b5be977684fd5131c364b21f983db747766fa7d6091eead26a51d76721e110130667c86cc1b46c858f75e33a707c7b1197dba151e7b9bacd7a42f08ccfe334d67c4b1b115be3dbcdd67e2511050948aad0939d878bacafa234cb4c21ec4fd03572e43efa33d7e2e375174df3f1c9061d3bbc1bace71ed2e1ec496fb9eeb5369be3ba6af5e0dad21bacf6cc5728dbe8ff700bc2cfe00956eadd058496975129fed17cfe33f330c6c66418f87b1dd0b008f63f910f7d78e34a7199280fdd1719d78fe970555)
(pk 8 27 0x512f667d17d2576954ad01bde1a82b69f28d885e3e139da0851fd7f2f645671f41f86395ede63b99ecfe101e45baeb1ed8e4b8cf71f8d331727d03c7f18da1d5f1ec0fdcb8810070e6cc2143a4e633f8568836096224b38f6a7c2b44730a6fb69781a15a2046d05538fec663fa0d27dd0354feda0bf8e36e8fe2766ef611ceb15c45c424bca89c878bf8f8fd8dd612273bb21d33e76bf99b5710f1fd4567230f77fc7d755ec43c08ecbd9fd4e63b22341036c4e9722f7d1ddd21b0853df3e1a6cc764e649fbb4ed7b8997061fc4fcbe063d98ec8bd8511baf089be36633d6234b27f45c0aeb3b01b7b33252f1512a223ace524355))
(br 210
(pk 0 0 0x0)
(br 86
(pk 9 30 0x2f63a3ad7ebe894809d8a2773753e7bf3dca86f37fdf4e51d97c72296daf30cb9e13c37fd4709b6bcd1b7ff2d8e678c0efdcd37159d56db404cc7b1f952f156767f08808ebb6fe07e144f8ec43b0778f3f7a11319c82a8af405ff11ba38427053b82fabfa61ed3ea18eebf8ff9661c7335709d7b1fd44cf63a2e4311cec262085148fefab38ae5e5a1508e33cd4e3fa08093c5eed0abfa5318db4bcc39b2423d97c324ea71fd170aff8f868743a344e0799e3d0adb88be92cbfc167c522cd5191846a9f1ddb4f5b6394b2cdb40c2a0362013b0689d04cc3b2ab9a9f58addf4992f218ed4db8decf77d138503e4434fe034e57f1eac4eb94f3c20160671220cfd3888beff19e4c8c2858e73614db83233f6d58de874ef18b7c02458d735bb3e0aa71d19c16a6d1e3d1910b037689c69e121a79ef7f309db8d1b23fe5402138a8ee77826a6c6d65af5b68e5ff811487675670804e537c3d41869e1f0c867f02604f3ea7cef72af6bd1fd9e33accd5c4f22432dcfe271a17b893c3e02ed3f97)
(pk 8 34 0xfa3caedb73c6ead557f91f2568b3689b7ffad7f39ca3c41f8d94e722b911fdb6b4773cdd42c484e59c4a515e683e2b0c6e8eb156eabfaafe245142f6d2c8a6185304642539433f218ff2e11bd03fba57f15e90b347db2b964fcffcba19d61f0c967e44caf4858e63bdcdcfc230d976888115cf703964ba6f80d0c947ab27d61e7e573dc7f7acf9849c0afd4ba097c52f57fc7fe2e79352b9ce7ca5d2f59450602f104d05caffa6906391fa5f6c9a0261fc5f3961d3d9c48e307b114b8e4b347184a79d61f2fbebfe29618b80d874fc5f2e5f57a2eed511155))))
(br 214
(br 86
(pk 9 31 0x4434220f4688d124e2e15a0a4f6587410382bac44cf2a0d4265899acee78ec6d11bf9c44704c525fcaacdec5aa4e8b8272cf170e458aa6c5fe2fe6486c91e6d01e06c7659efcf0d2bd981ffe334f03b8b3c019d99fd1ee446d05899aec27e13d39a63d8a47c7d0e4a3c82667a0bfeb2b162add7b03cbea70fb1c073b7d53eb999e9a824e3ae887d6f1727b2c14fe03abaf60a5be7e5cb984e7e1ab4753e07b9e69abc6d0eb2b72ffd3bd1e653dc0c2700e77f406bd9f9a6397fde6a25cece10edd642c9a9ce93c3c4d2e67682b3d67b81b2dffcf9841d56fedc6f4659e987e17ba36b23b67e1926e7a518465bdf5cb81c681332cf4953cfb8e2f92632f3c521a7da7c6d0e14dec710f8486fa29c3cf32561f530f0990e889c3fcba9c59df64c7f6da69d5b30be4ca8994131481edc936bd86ef307d56ccaba7cb74a79d94bb1c8e3)
(pk 9 32 0x1648b80ca93a36fec8aa77695ff41f8f2553ff2ff99f3f1fc092b917e562a7bf8bd22d10fbe852bc1e5cc9609172bed845da8f051fa09ba57385adf273922ea2ff88a087e5669ba3f21632f1c23e70a3dff48554aad20c1b6d8fc148a67dff2a2ff732582b0bb41aa24ed5fcda1f92653fc7ac8307c8ac929149ced53e7b2f39fc22bfe57537d653e7b7bd9b615888d11a67affb0bfc84456a8adb8fc1f3d91562398fe0f0e0fa3cae518ba4c148a579fd8618aea2397b9f38565357a13a52e647194461e2edf7538aff51b138fe1fe31ff1ff5ed8da41a1af48599f223dfa827eb028fc4eaf2e110db879e04a2e4576a5f3e9e15d8dcf06cdaa7ccfd581e26290bfdef9aa0b118f7cff832167d4d264947f73d8c77f925c2683962272609bd5f43eb16db181c14fd2e2355))
(br 135
(pk 7 20 0x2ca539fd51eed1d7fcc6cb394132c9cd328cfcca7d0fbac017d190d8e8fc3f57558549f083be51f9fcc622b77a98c653c393ff84a3e7985a601734a32715cfd7b0e64cb73fb31ee238c3a0385cf5eaf63f95c4c9956f8e6313804fec2821fcd366223f8613a18738e433f9ff1fd4609bd54fded6e1fe68d)
(br 224
(pk 4 11 0xbecf851776af69087c047f13bc2def)
(br 178
(pk 4 11 0xd76a9bdb59887b08eccae23fa9fb2ab)
(pk 9 32 0x2aca3ed510c2f1ffc8dab906898c6059e9458f5cffa50fa4252932e7173e9fceb270bc5217febb7d4961939f442fb73e8d4292a1480f1ceaf180f1e9dc8852b73361794c4d94c65145c951eed1f8fe5263278251637d485a1eb744c55da0435c9df47d67f3531ace4c9b68390e40e115d8c5a616e5a26300e88e9100b6633151cccd43a064c3bb70859d01f350f8c83a8586add267af1908ba8f8768af8bf3724c19660f07c75751562a42e3ff18cef5c3156e76cd87c65c7e8cd485815d53730f12f3152cbeb70ad7bc0f7f64f79aaced733df474b3e6d469f002227fd9eda5f33cbc0f6bb36f7beadd9453ffdb367a3c945a3f28ecb1db142fc2572798580cc7f4f31f3288605876897c7b13e90bd4a8ec1d9c74cc2d211eccb6e5bcdcfecc2ffe03df75ca4c201ff82f33d8c653703d6faea4196b6b7bd7d0c204bcef20cec17a8be8c8e617dbabc7a6163b9316b66174f80595ae4c801391a51c76b78263aa9ed0754daddda5730b7d51729470a9b3868c98d44ec3b7997aea9ba0938670d8acb5bbd43a64e7f0bc03221471c97aead725addda34c3f4932727b8b2c19aa7617808edeaed79aadc7c3a512f3f8357c17949589d9))))))))))
(br 102
(br 166
(br 161
(pk 8 27 0x1cc796b8ea5f5d46d0851635c365843d9607330b9783cd8edaeb0d7af06330d846dc2f031e90c9d4eed008f5e6a367a61beed0186b6f082f865bef2df230889ccf27cf71131086623d53e1138b5da5501851a385cae2d552f57ba083f581d0d3d420cc686235911d56b65a3c22ef75b6d061bb71c290be17664dca5ea432d6b8d13e0acb2f185c51ecb052f0330f59845e720d369549e7166a613d5d45553baf6c664eed13c35bd6c9eb107864302433995b6f58c87ae5e8a5d52f8af113e19dbe398693f6c627bd5488ccf3c70510d93b5375ac9b80b5d9e3d3b6c85b90a0b74c9c608a7e3879db1ae45d76e5ad6eed46cda768070ca8450db69a391e97a9cb38a4e750a3dbab16d870503b8e1088d3b)
(br 143
(pk 9 31 0x61532599ab524d44d31fbe58ef3f706c9485d68f5ecb93ab885f1b032bc318c65eb8682396d9352904bc266a4d42a3dd6623261de82f18be95e19682cf842ecb8617fa8cda611a2263258d63c91474c9b38b51e17fabd98153c17b1b7567758759b6d0445f6193e6e1985d2133dda231175995a96d8ef0a5b666a36b742be9b2ccc46228f0316a6a8c51c72a33353a86a506dc9b04c54141b59e2ccbf50cbf7f11970daeed1ebdc3779a3d04ca909f8b43f1adb117593c38368775d082dbdea6a13318db97b0c91ac5b1cc32ba8dc505a3cbc3ce1070b98e9cf70fcbf2c3927c2d83c3d4ff2c287e61e2370fce61ceb84acf6c4a5a19fbc16dc0b4225eb3cd0c153ec801e72cc5439829b88c5ab58c41ce74789f058645937e1e5adc0ec62d47934e5169b86fba8418e5eb8cd3c7397)
(br 137
(pk 7 31 0x220e70aaf149d32d93c40a9f0deeb716a9c0b90f4122cc923ae0501398ab64eb4bbdc14fde61a070a4260e8f863ad4a8d4da9d6e115f1ddeaf3b21b8e6d71ea5d0467962d03ed8e38e766dfd36c29ef298fc5aaa3e9ff59782fd903cbc1572555093d4e8221cb9d0a7e929967a7d3b14f6c3a9753abc7a3b058b759d60ed73262def6a434ca66e2c70dc8e3)
(br 179
(pk 9 29 0x72f751a362d1e9ef3097d377a8564fd1ccaa479c587e928268b46f2c0fb632e5f5cc23471fa39a2f1cc3d7d607914969bacebd8d63684a7e170165a360994d34736b86b6c762d458190ce8cb0239a3d34060eeb1fc10393f25cc592c73b03e595587b4c9388ffe80ff7b7516151ae5c1cb2af4a6237bd37ccf45b75462d4d7146c1d8e9438e38fdeec98651c1333525839674a0da5d35161702e75daeb660fe18ee1af72f2b5bb5357a2f2035ba420ba9db6b58ee1cc6c9b8deefa4dfb409eda1cfcd404f243473649acadd3b218459ce3ebb6e5c2d50d4b0bfdeedb16a3d8e8259e5d35f61937ac97e2cc90bacccca8f4baf5ef6db77d405e18dc594b08446bdbcd4754d2fa2c2ff7aa5d549a4375b471c842bd8aa2df59adc39c17686e1c883a063302e2ad1eca3db6572a8c58e252ab47230d7a59e2c0e6c97c2e5747b75163d1d3f3ae8dae7ac10e8519cd006ca0b6c758fc429faed3de29437594633c266ff084bd8b2f6089668953514954cae2bdb37ad872187e1d1eb7dda27caaf5052df3)
(pk 8 26 0x5c3784a8a4cc7e0d61d92f54c07fbd6e0a2f8dcf74302398c90bf9b5c9a671b19eefd0ff2ccde6908da3992d425527fbc662b455babd8702e5bf13314b1c1f6c866613007a9ad514f08db65ae7233596d8fc55290e2cd7a71ee1b1c838dad743331cdbabda2c532e79b24aed1ccd7b63bd5423d7ba8d6ea72783f58ebc2970129b5cec97150e54e091675b6fdd6e6dc6da91c9343935652806ca1a8f79bde25094261d0535165f75add98cc5b5536df4aab75c8392da66f7a3e5c031b91b2fe391)))))
(br 116
(br 124
(pk 8 27 0x73c79a8871ea68e8ae9af734d1ec70d4eff90feb30526f68c429cd7b8c4176c2a0a05b25a76bfecc6d118d61929b5d8d054d8eac97b6c5b5b8c47aaf4d057aa536c1cfe21add4dcad3de4c79c530ec301009d7198cfb375cb29493cd9f6ad22c7fa3127af1362d0a7aedb41c5a3ce0a358b649b2f0fee7a8d64936f75badf3e978b4724aed4585c0d8c46f2e410b51e53e4591bb915394a5ceda4d5517af685f8ce57ad82a5c3934e99bb217a98727e33fa0de9f9aae4463be657fb828e6578e41745bef68d39735abc9d839a2b623d73cd76d7ac992e8fdb25c35979e6bf4e7edaeab6c5b5136d058a916cec3f9)
(br 133
(pk 8 30 0x28c2f100947261dca0a9b8ee3c99fe65199ad91386e39bd47cd97ffdcf728d9871eef30aaa43249b1e7536c9739675cd7c72a798c456ad2cbfed77b9f8f3a227778140a8a061efc404e0deab99982e572b34c2418d9d8cd2809abfc4a4e54aec7613335d1f342d85b3b3a81497cca38d8562cf9b98af443728d90ec0c93778040dca9799ac854ae0bfca2f8f6823250147d1a6f9de7cb32981b1b95dee19970025ef31145b271f9280ca864ef861384e3a7e4992a2df3463b13555feb945f14314e089362f6cd1b89e7f2cca329cb87408943f2993a186ef701519a4b81e082ef063f1dc0687568cd0c9404930369e30a8624aab4ef3f3329968ed8d8ab6c27310a8c4fcd75309c0c9aa38ca2271b9468db5c736381a1)
(br 121
(pk 7 20 0x4e3f3688c7a2ffd17b3ae1168d7f9a338ab9212ff69b62725197fc3f0d935eee78fcecc3642a43277fc742f571ea690fea981bc5d08a32715f0c6c2776b8a1a6f836a161a23bc0a55f2829bac8b5263b5081)
(br 100
(pk 9 24 0x18482b7ed7fc7f0c68b1cfa0fb60ff09ccf33d4b9f5ff018679939ef2263f0aa266533b65cf9c1706c5baff3cd46e7bf5ca309ee46d6c8cb9bd87556cbdc9afe7cf9a8bfb30ff08da11c31386f5fe11af6a7d623a810ea927f27cedada6aae41b6485c5edf2665e7cb3c4e0bafe4a5b02be4372f97b2d92a5cf32275fd13532a7fc540e57a22ba8c176c5bd3ed70dfb415ff9f92e7f0da39e8c5a4e2ba9c587e39b6d447a1d5ae0bbe5ee69b24f79345817a4dd3ea23b7ca4cda7ca9808b57f2a2b9ce8d8b4052f0c8b1bcd1ff5d53733d4e2a8b13e995ec3f29a2c3687f0645a1ae54e535edee84d935638fe047983e16984f0422c086c9b262924da097bd7973e9dc0316f7e116d8e4a9bbcc520af91dd2682b23fc6cf31efc28b53db1bd36bb950d72018b35da6748dd105bbd82eb2f92f8a41edc56c528b5eca641973de1cc90ba8d5fe7b9dd9e303ce9361fe1057d48445affa7c8b2fa9809dadb578fe278d9da3f0105c152e3fcd036534589c53f3551bb46e23785f2c6c7126d46cd0446276dd1a1)
(pk 7 19 0x54870cae602ed2aff82e22d1c161578a82be8f5ae2d8ea8f18b422bfe21e4a435ed72070857b5055e76eb9d92676b0d18778c7a276b8edfc0e7f057b51b2faf47f7a99a185a9587e4c615a33dcbdae3f89d1bb21d4d73b13ac98dae0684632f68deacc87ee3a312b84e947a2df3)))))
(br 66
(br 141
(pk 8 26 0x1922eaa3251a8f1974757d9385914c75139c2a44940453f8d7c69a298c38968d93c41beac7f21917a2db6aa91e773da3bd462655cd92a39a289100f69ca744efa255f4583a6bd49aab896d1d9211be2a7673ff7abd8c189aa297b0d81f197a320d233e68c3e78875966717ca68641ca8a34a638469928e21be0dea0db24e37b45b32c8c9c48ca4651fd9671a45f45eed227178e33af0e68dea288ad9a51a511747288382b718fe2745d7f81a706571d52b59b8e4c9854bf9c57f535937fa8d92231486708c5261405e39f913b477dc64dc2ccf78d30e4915370750da36140cb9934be06d1d858fd65eb1d3caf5903ab92ae65a0a6b326faf7966881c45462d04d72fa2b46b666501bd45b0555)
(br 177
(pk 7 21 0xc8b2414944502c72b766bfcca355e572d6d3406eb2ff6bd5162f7da1d4250c7807e8d65e3f89d7f5ba2c155e9aeb2783b942b4aea1639700c3b9086e8d8a455920ac73a13a989e5355)
(br 87
(pk 8 29 0x651b656b5cc7f13b09668cffababd98b3d9ed032dd57af65316ec9c9ce3d06cd308180dfe2cd463a89f4d39c7a03f90680ddac93b16857ed138cec8ed2859fb46857474df7dc74780615d6711da79163b578fe0733397e54e539e68844644f3d7fc03277d00abdcaf9c2015308979d84be0eaa4323bf94a5efacfb8e2cea7deaf78f5924a8f56c5b6e8657b2c818ec05d76e710b8c3927cb8af1ca6b355)
(pk 9 35 0x4b8456dca542b51e3fbd5755b95c5e154ac62b81d920be57b7a8d4f9292c8bc9cf917cb7f4f5c928913f9b9661c4b59b257b1886c898bc8c033e4d6bada42c9148b63fda3a68c9cae2c901a6bd489429e118b0cd858c72021a4d4ca15a018fe51dbc436a24f458b49095b1ac8bbfb1b75fdfbc74398c0618e393c29f3d600743c56b3bc326525138d1c078403a15ea9a8ceb2229188dce2a114865d64f97498ec5380c52f90525c2070bcf39670837287e41fcd5538f261fac905ed0edf414e3445e4e28cd0d63853e384627ca4c32eb50937c751a7c021c033ca2a3c2d1cbe93dc48a517c8b68406cc66c93e70af6a729865d6c727acbe86828ecf939a3f19da3b2bac837d4e74d25072298dea9ea70dd1e33032206a5039a7fe5babd94f87118293f88140dd657fc994cec6c314b998ea9355))))
(br 86
(br 173
(pk 9 27 0x531d8c797020ea31e7c4e2a60e291d833a3a1a3f083d1c81a27b8e60ecbe386e0e4af3224bb08d105a18d46c1c4e4aab51e9b260ed3fac3ced1fd41d876bf85d3705426dae9a3d46c95c5e0d263ba8d4f9d7993c44fc4f44d8a949a56bea681fc366cae69f993dd6fa1d440e9a96fb830fc88c3e0f11dccd80b978549c3f3a66c26c77f9df619bd37a8e53a0ef5bd8d02ef502e1316c2b477a7c0d93b70046985e1c6c8ba3022a6cf33f9be69b88daff8a875ba9c4e3a94d482624c2ea7ca7ef59b3fc6a41e5b026a60a951f9fa9ea4d5477b2a91ff3c573a1d0eb67ef31c99e078130e150d2f7d06b4ce5b55e187e96c83aa8c1d3cd31522c7f07138d783410e9c8ee61b711976630a5685c6a42e05f376fa68ea82fb0cb243c09b36778f53516fa96d2cd3e5751b31a966fa5f4592dab995c7319783184ce189c049eab537dc1b3dc0429c5654c4d3afaab47b261d79836ab47a4bae49a2da3f587a933b26b8912e63703)
(br 109
(pk 6 19 0x1468dc42b5e6aff3af4723faca1b5221d907a24d56b25856add2e3f81d67a7cc9bf71acc87ea2f70c7f1d9897aa21422d1b9a3c39c7)
(pk 9 33 0x134eda306c5a06f88f394619f3529813ea8b7e25497f93389ddd6b7c86cc4353e393ae2b708d108a8e38c2762d49a2c77fe3f6872e29326a4d86cc3731fcd14595728ceccd26f70dc950c0c5161309d42616f8813c719c598e33391cd3475865cf35271d857f3eb0af84548b46e01eb84ee2932b601d153e898d6bd1495c978b013bda2db5b05c4ab5b86544991bc2197599ab8ae7e1fdeb26d5487f1363fcefd4921199059d8263b8a968eae93435eb53ea151ac725f6380864a6bd89bd522d9351cb471f97a0b35d5340fe6334b0eb63ff671c1d7b02e54e87bf4caf63cecdff4d7540b91570bc757b29808c444328a360c17bfbec31e69375452136a41d057b228f5354eb77d3f965e64e24cb7f52cc13f7089cc2f2fe744e0e9a3f8e6b776cb87f510de9e6c6b73c7fb305da3d3e0f383305bbfcf30cb3deef7fa83a137aa5e8c6a61eb905944744e56de70c9be26978e85488f45f272c62f4c2f4b6b34bbb42e51071d7990fd526c73d7b63ad6d7a3ad3e51398358703cdf4d111e89d2b475f725e8cd1f5e2c22974df4a12bcd671c8a839d21967cc9df43fed0330ca43f39a68ffc3a3841ee5e36dbe9afa27252594e19149b2613f9818d)))
(br 206
(br 36
(br 120
(pk 5 12 0x342a7dc3be31fa3c54c5d63b8e6534160d8fd5cf5ed61ea1)
(pk 9 34 0x1280bfe838cd1e895df4443a1a545225f9374722f14a28533722934cfcb36750febdd6cc5adb2dfe29a1dfe15b243a29a7d450548a07e4b237c5a5bfc5998e3ce35e4d3a33290685c67d671db49b094fc4b85345214d116b8abdd6dbb38cd2eeb05c5b6e759dc0ae2a59d138dbd9149f4fe47eeb00a54d289d56b478b5d54bfb8f928967f97fdf55f0d6ef766d9aa824dc7add44570a1b0f0a14e5c550099d7dc62786b7662d25c520b8d4f01ce15fc9e75c45b344565d61fc78dcc271a2732ea2aa71cc66e24e8f1663c4ee3f684f9066843e59a5d7f0c8f9bf9fd0972af4f888976634a14f61e50d9cc9bf706cdca10b84bf2aa1ff591e970bda28a2d99c43618cce90f36ed21fc805da5321d9390a93b8066e632938f54d1ed643759cc97f70a94f13c2e39b659314dc4e9a3f05c94b3a18d05443c2fbd7c81e19015b8360acf643acd0d6aa34cb1bded0f86170af0c4e9a80985d64e644682b74a592af685492abf8b319f58285702cdf26ab27320b9299f10c804697a750c61baf099367ca563af63ab9b36310c82e0a1ac2eb290aa54968aabd714ff3))
(pk 9 35 0xea333e68dabcc3c9f478c2d4f9a8888c23b81113095231e3951f71f6ca6cd89f31ebfe41afcc75188a8f585b68b1520daf4d3d32d4abca7f1fca6f8ef188eeaf45b524f8a643cb2171df3766d98a4f318e4df11e6a7f8a68a59369e15ebc0c8d9c58fe6513b8548d1e192780c298cb37a3700d9365a1751a35b36cc72db19e8eb59670eb195c9bff5cf3197a9b13518af726c54b3615af1ce35e0a8f19819a6429855364235a9f667d13b77197d6b478a9f912ca42a06018523f0b36750ea02eb2cc320b8d3e19f2311fc5a9a2720ed98eaecdabc029eb5828efc21149bcacced396d82b09a656f8d6b479c4756b16abece76a7a4d8ed4d18b1beb0a4d8294d671be479cc531bcb839a23a4f1101bb4e57680d37c68a9153b0670d7bcac227c520a634f13e5c5edbeaf2293c67374be8ea7c5a1bfa8014851bf96dacdb26c52f5578b417a7c14370bd674fa36628f01b0f236a7424d1993d1f4f83afc82e4b858632d794da5ca915e0b0f3611f555))
(br 113
(pk 8 26 0x593fc750ff1ada966c4229328360ea341ac6ea544a3da6a49be77222bd785e238c3a926c23e6699357792613069de3be115204db36231aca629578cb27c46569836d0f1d5549c92669d37f20a7c526dbf30a1cbb75c86f96325b417b30c82815fd6e59c239cb8c3d7f2b8d6cd87a635b687ea537c522a41b26ac2aa4754bdac46fb4ec1a3fcb4e22d0b68d09e66a4a6771520dabc5a9e7d118f)
(pk 9 31 0xa82acec8cc0cc60a31cb327f895c32294d61e66c0ca32df33e4629a22c3e375e6d8dc57d3f2e71d730abcec31d1af188b53dea3ef111768e94d26576d93c736b86e1c0d81d65e6826a6d6b479351ddea5725f47662d1d94c02736b8c684c2614d536b5a3d5e6993927c322d18c9f1105c0cfa9ef5268540cee18698c43661df5ea310d1fd42db01808ebb45e9755318a875531d8eef550a3d448d8c8068c272d2370c53e740f5ec6d0c94408fe79d953a0b5df51e620197026a26555039a346c0e4cf32af68518ca335ac432235ec526ff25d5b57f9f35e35d3e1a92c136a56b17b6dea698761e4b8d2b8322953f2618fe78a99455599f33715fe0d14a4c0f5ad1ea6ce2b7c7e6f52de5caf4f2b945551b67647c8621be677abc9e2bff18bfe83489f2745ec6c4cb5938045f2e498c9a6535a39941bea10ab926195155670c432aa75b80947673e6260ef1292191864863997c23898888dca2f33997f29b1ac4461914be545261466fa89ab6aeabdac452a23988cdb2b8a57b8d94d6b0547d0b5c0ded6d93c398c873226bc781e3a5326c33be5)))))))
(br 166
(br 143
(br 139
(pk 5 20 0xb53d1b8b5da310d57223bad0c3475f45ef76d9eeb153b1b3d310f1cc47b22a82d751)
(br 125
(pk 8 33 0x5becb0c4c5345b5edae86235b8ff53b24a64db14dc0ad70f95cb236941bf5906d68ee007e3b94dd92b3eecc21ed763591dd37432575ae4fe1fa8e08822f071cc2dcd6baf687967bbf3aced68ee17b3158be2434d8f21f3c63f718aca090b6b8fc1c9468d7e2668f53ac9d67eeda10560b1a1a6ae565ae7e703cef1682b2d873e28c3a9d7b76896d188ef7525d26da50f426c356f916e0ccd371477324d7e75c9731b432590ecbe9a78f74d2982690b74772a6677a1856093c3fa75967ebc2ad3e8cbd73d0b10baf5ca1bad96b98bd85eea13d)
(pk 9 25 0x3ba8b15041c2943da9a77ad67107c920ca17bc371e773c43d8a0990628428e63b9b72c62a9de9ef50c78f482e29e28d0a6ed94337083eb55a68bc7e3a8b73c7a4f1bae0ac6a27dc2820ea703978c93f5bf0d7b30d8942fce47dd4d7418a61f46ccd45f96388517adc35d6747a6147ed9ef0fe853ec97a8643533907f96eb32d3c830db6650d4a1c6bd4db6af505b4732a56b9e575180fa9f147d0aacc66d0fc9fb6290c469af1641cb8b18b17b74531f20b3d44967db75383e55da7d2425e2a341b343fab087161f21e32846beac8bd2197329497b3897a9fac1d26fd7accb928f2ed5d52133c93651cd7587c96317d2f69d2b4b753514f3ef9b32bc3e0fa16c2b9073a1a16b9768f72d5831fed1d7a141fe7994e7a56b44f1532b9ebd46c131c8632e9b8fc6e20b3db3ed0943d643a2228d23)))
(br 137
(br 161
(pk 7 29 0x9cdbcdae1109eb3bd1eb90e1ce1d9e3d1dc62ba8f2db3e9824a5e6d1c5a5e7596c0f0c45f59d8d7b74b0cf12be7597deff5b3470208b3485ae02398f23699e2d8eeba92cbe2d1d8e2cc7a2d2f5cda38ce1b2f245f236cec8665e4659a70cebcab1266af339c730d1b462235397d75016dd88eb7bc3ee8250c9f)
(pk 9 32 0x1109e1444f7b333cbe03564b84ceb14eb88c5b0ee4725ce6074b25c040ecc027703cbe279117ccc48144a1ce652c5f01233a0d4d5b38b5cce6477328e64b7b8ce1b473acec372406a2426316dfd1674deac43c824708fd65aa3c775c6d25c0837d6215ba292cebefa39bdedc6589b25a904b5a1ab29bdc7e23bac4f3375b54e07b471ea6ef766331d2239894ce18cd2c35654701cb205d63103c73251e56ea755b5ca6b539c968b0a5f1f0ef99a3c847db68dad5335538ec735b83f861aa716fe94e136a0fe583f8651c2abfccb095332c6e592396b0dd71211f551472329ef6dd5587bd98eeac7a1b967ac12140f6bc1048a3cb9d1936a3a0dc3a19065d7a1f8b13764af76437089db2d355639b472ab5dba0abe2d4fd64622d1d7d1e8297fccbc23fe8474e8b284094d6af30a7d090e09cb0d3311c4486426c49992e475b8363b3b7207dd6759f99bde4404aa972782b2c0f7989766db476f35bc150942db27fd0fc2275f99215a85f05ee4a8be27bd906ac619053d9829572efa1f9db2c3e3))
(br 161
(pk 9 29 0x3096bd634cfe1ed4b36b9a68a129d688cf72da6fd6479103fad8c4a1b3c47255ad5429e5516a5396287093e5e8688c33ddd7cf0570aca6b4738c3db0b5438bd3354a6f8c586a9b8c56446cdae4349e2645aeaad60db6c136fa6d1dcf32a689199924dd87ddaf6ab916393644638d1f58a7b5a13896b42b2225a2799f3cbac3077a6af496a70eb511b31c8681d554243c2678c76c22eeaab5d3eb4d73db6cb3bd62c227de6128cb9e215acd8b690a9c053556862a7acecb25975fbf747d312a179b24771d89befd677a3d0c0bc486fdabcd0c763bed8a309e396286d4f43bf6d54a7769daa767a3c7a3cadd37286094736d3c550d464609459ef35567bd3a3647a85a38776e11c96a810a5a9997c4779b5c7a3b4302a096a8cfada73852730e7bbe9a992df865a91cb5d72d69c61e1d0c0f6aef2e99db6aaf8916a1252541dfb5540e663b594318ad60941bcc774793f6cab01eac4ae4be2a2dee876b74297a5224ed669bb6d0c8c0e7211c3b906d575a69496b671f78b729b50a56e5ad8ee3ca78ada2ee46b93ebe0776a948496b6b128e54bd7bccb8c297bec973ba6e9c1b1a369a5f5a826cbbc398f04acaa91af)
(br 179
(br 107
(pk 6 23 0x38472e27d1683a390b1527066e9fae682c4787e227c881c6906b50dc6da3eaa33c29a3af639c211eb1d71677039566845f44964e87e39f3)
(br 141
(pk 6 21 0x3fc27f675ed561c731dc46d74796608e9c7b5162ce7e7215c38afd19cd1681ff73dfac947e2d768c46d45b5d05653773c46d4147a55)
(pk 9 26 0x3ac95c59a5c5a574d479ce3d4ad5e8bd94b6d7bc0bab329d7cf05356cb3b053b475f6d582e116a4a1b5685853640d3b237d673a3c727303ce366a6ed4a5c1565a3b8b2c72419ce8fd71f72d051eb9a569947a391b83f69dbad7daedb404fa44676bc4ca3cefa2bdcca5a386a39e96c8beb2f79ce8b5a98834b2ccee3b4ee3c2fb31685364a602111f7d39c7b6f84a12ce19649f0cd16f7b5d730129a1a43c5f724b996abe1403ed4147734221145b3c60ff51ddb2e14c499a3d7b1dd6b840737bd4c8ff1d6d3753af61fb5ed7d38918eca63d6280e5fb8a6228b32ecaa997ac142341877927d0e17d2a69cce2e70ef961dc78235f8623cec68ef4c4cdc7bc3b3028108d4c023b09970392e2cdb55451d568b3347c13255609cb1dc371944c8f3af4763165e14787635376ba1da81f18e25212cb1e537332513ef7af602a72585bb3d90ed161ba689f2ab2d1e0a86599739388498476e1639a6e9704eda393317cfae160a231cce0e1a3cc3561da6b251fae610e38584a1da883106e179604f683a58732c83b85b5dba9b8caa75c58f96b250d219e712b37bc51c3863f466ae975ecbd8f5a98a0e25341fdd2a913f)))
(pk 9 31 0xb916a8eeac54376b87f0c86047a334f13c2805545b2e9a1bdc772e2d72ea632468fc658675b30987e759db88d46797f4e304941bb649e023d0ecce4c957814e57b3a298387e0fc6fd13ecb4175c35f0ac5905b64acf86a0d2b6a0db644f9140f3f0547836732b7197ad963d508ee3ac8a7e55815e8dad1cec3f1b967533886fed9c4cca7348634150d7bc05579247facf9f5350e5c956b84f718668739f1fbdecc4b33d6a1ae7a528cf43faf0ffe9c4280b8473b6433a55f30fdba530fa2e9c5afbcf7a5c381c8789f733df7a2a8aa3f74c97650d2e9bbd36b8a97cab64ab590374f0e6dcb9568b16c8a4b0fad5541cc3aad166774c55331a14a5c472286ed739cd85aa087ab4d597995dad67c858e6d739c377b8697f889753aad9fad8cf27cb559eb2ace852ab13e9bbbd35be971de9564725f070efd6d69ef9264eb87a9adb1a8e9d91)))))
(br 174
(br 141
(pk 8 27 0xab183e17b8fbf8703b19781c5e44b70756cb545edd26a3a682316d95b07c9fe916bfa28133897a2c4e559835643f87b5198443455f438bc4e9aeb5a8b4858e5c55c4620b2ceaff1f28e029a8235b1fe7127c3104db667e6d782fc3d28b38f8bc5438134d5707c8d98b49a19b575fc81ce8b55ec9564b9ffc72576598f2789f2d368eb703e39663db4775a2c38b4648b65ef19ed6aff8d21806c88d97cfc3c4aedd03c549de67adcad88b476587f1a0dbdb5cf9822323d97f47ab519950ffd60fed8ecdc4a1c9c49c748abf9731cac92995a380a1e32be169932d6a823ce6575e1e3d0a0d199fc4e9e105e5ae47ef74d32fd0d55)
(br 156
(pk 8 27 0xb7820d821b8a9a1eabf250de9197a43dbaf7854643e8b25f1b08bc0a93849544f2a91f9156f5ba432c18ed167482975d4245ec76a9bb363e49c35508144219014ac14dcaa13e306736f798d96c2ba9dfe3f1fc24aad1c354dd2e3b016e8f84e5e018b7bd7f8c61f151cdaef72fb0d7fbb062fff819aff0f8ff75b25ef16c0f615b97c4e23fa054e828cf184ff4a10fa7a695211e8e5b8d0e61b2cf5fe55b93e98e6eb711a2c7fb255e274325cfe4a138530fc8e56a47c118e5c0a7f35fe6840a3afaaa138e910ebfefac6273dd2b472f8a9a3c32bdf32616d25c4f6acd941d13d9c0f64b74beb708457fc5fbdd60a1c06e31f80cb954731784a6e226382dd09c2b5c460f7b)
(br 58
(pk 7 21 0x3b8f9ec1a5da394cb244fbda0c32b78d4250fb97b7c8648a867b31da848f71ef18fe933747ce254f9236e17877e4381df98695a706c3d42f76b47be33f87e4ca2c86d6939f27bb90fc24f916d49b5ac91ed5d98ca7655)
(br 171
(pk 7 21 0xe23ebfe541baa8959c1bed8ee2ac793dd604d9d05b30cd5feb149b8b2955960b8d92065871decf78cf9425849468ec73c489c2722f9c6cb2cdec9462977fc4437093f0fcfa24fe37fed8731e4f0fd543adc12bfd5e4f53622b9b476d994f93ff8c322f0966c2f7b4c6520af63f1507327fecc6c305be36704d9b0103d6edb68e4f5ed96ea2610865162305227f27b)
(pk 9 32 0x179f38cf7a27afc43e9310f1c687365eee432718b09cbcef4ddf2715887f181c145a3b7ca1b0b43cfccfa78a15ec549eea157d2d8274f1cb245ec38789e7f31ffc3f89073555b7baea3badf58bde1f17fd55cb0f612fc8fec79663aff2a9977b82633e7eb298c7b22143c7e8ff640756c4bbe9989178eed1cbaaab19431e3da28fccac2c9759282ac8e43d9113ab8b15ca26cab7c5ebdb25372c870fe462297458d28425d98d66c9e6ff16cd8303ccf5bd97fc7f2df1fbff8cae8b1067d651377c8d6d356e8b1fd8d95f47b663e7d3b03bfac31eff918aff2ff6fc16bde58cc7282419ff2f31911fcef168c5341c7a4f0dc35282c8d6315a599088e971ea0bead50d983e76cb03a08ee693d428bf798c29652e4feb05b16adfd16c64a1ed1d847faf5130fb0f0f7c598ed979220cbbeaa81)))))
(br 182
(br 156
(pk 9 26 0x1e2a4bb361eca1eca2d5884729498557b19699064ec1c0fa392e548289accda3314ccbb470507a367836d451be5caaf7683b3cd1caa3d2e12b519fb6572251994fc270d32f1972cd9276948952f423e466f4ff894f36c25da221167813f92d7de4995251a107ca999a1ba30e889faa814763e3190b79be435a387d3c37066f4aa072966c7603d95262ac2c2bfc3be688fd2e3f89c0cfc8fda3f688e07ff854aa740f6990bda16be1e5553e9a57616155859787e660ac96b86a3b47a1a68b4a11218594abfc8e1b4255594eb7fc546d1f09def30b1944ef91eb31511729d6b1aff0a8f8cba3954324f1a76a840e2f973acedff0bcb50ecc193b460ff2e9b8c2e9f0516d723bbda8e071fa8d72238fe1ce15ed2e3b01c6ac2b915ff8e81b4488cd058fe9e1ce59ff1f0eaa9ff15a112f961457ffc87d62f7f681)
(br 116
(pk 8 25 0x338682d8588e310f8da3b92eb1c3c736b90b0509dce2b7eed683e2ac95aa3f05931a70ccf8df899b5fc66d9b0e1ff264be52e9be410a1b573da2b8f80fdb4227eb4616f9c972a29f0ab166d0ef63d0239e93971f32cc3985578f3b5a11e0b198fe4c67921bbe788cd56947a1b61857932d04bc59a3d6fa88f4620a509387d3ca4a31f9d905897a14f1f87746324787f9357928650c970a9f969885bde95a79c7eaa24ccc62f78fc943cf87ab99e7caa87c15c448129affab836a3648ab1a840551b958cc792152f3289ac4364a577bc5186d7b2b9787c9a66c3e4c23e6c27517bb25f2af05250365526627689e2090ff262a97631792ff21f04dc8374aaa4b882a334cd9f1ef1bf68668c7a67c4b2494cf87a17199b1f4fb5)
(br 186
(pk 9 30 0x28da955a3967033b3ab666504bf5e44b1c90fc1633eccaacf0896bc43f4f8cc1f82efe1564fde3260b3b388764562971320e3ce66d1d859058508b89f94f8417c59868fda393c0f42553b4552e2463e2a207bde55b556cc93b2c66e41614a7ce98edaa13a9f76a88ec15f2d734d0443c6794fc799b0c16c925feba92b9438cfcc76630a3f10f157de4ba0b65b4f7f69583d77cab623e6c51c4161fe25715ba106e7ca4e0b9a2d35a34227e1d6d5456c6a7cb0bb382ac4f7e6cf92f0a9d3374fafe6d167b7d421f027ca842bfece1f050e2399982cf6eb29f09332a8da048adf5a87e4f3e51de94663e56d36b2471eb19c98ee3ce9b83643c3adaa9c50bb38c3f8a4fde3b06ccf9f3511d055fc1cb067c813e4d6d9c3ec6933d82c1c9d88258c58cdc69a0ad718d397665a853255ce384e2972b621ea7c1405354684c9239adf92ab0b2a44bd9c97508127bac6b585fc99ecd95f5fe1a3b1916b9b76b6c44cde481b4161335fecc4be6f0816fe07b38b3c163f332bd0e9dfc44cc37e4b3be4b526464616c959c7adb053bdc49ec2944179b5513facc94d3b2d74cd183a613a88ee07c6676ab39927633f0a8455d6d33463f0929)
(pk 9 27 0x5484f710f9f1f87eae63bd98ed4c77329f19b88ce188b5c7b9b8e97b32bac4e329ec7a3a1c85a56807472f70580b0fee0c7e34e26559c7b279484e663a73bde8ced799ee1c95b3d9da7e0da8ce7f5870ecbe128888ed66357b33d8c04322710d989d37639731acfe65471c23a27434b8514224c24f9af306c65194e295e6a641b075b652902da3986ef327fe4b7f9479dd6f4c8a65420239c16769ec321c75aad82597aece79b5b7b07bf784be5ca4adeb0caf634822f0a65caf927cbcd0c9ed3372410130d17fca161ed648359f6a89c7ad050c4be6db16abc147e3b599dce3922276a7da984cd7fbd9eeffcb9f2651ed7b79829d19be54455a3828e6270f1cac99714887be48e5b1ef3423d0bcd1ed1c1cc2d26cda18eb1ed95ef5ec65bd0697acacfe4b47416cc7cb3db51932758657b1f84b5ceb0233e44ef1e86472024ac2db132b5848fc36187c27a1519d942f7af432c62f1d0955))))
(br 206
(br 70
(br 115
(pk 8 24 0x1f47d456b5c8899a5c19e3e5f64d1ce92bac07dfdff5795e69bfe759787ca9652e0a7f0bdb68ed7c1b04ed515fc43e9c0a154a521fd6b5c836af7d41553768429768dd1fc50aa2b906ebe29314aa68df3b69cf776d0944bcfda730d08d541b9ca5e470ac10be9f0bc17e8373aca9d1994e1f62adc155ced55410d19d0c6cb5b9e2f61e557d87f20d1fc1476a115e1926dee1d2b7b)
(br 139
(pk 6 21 0x37e43f8f9c528f3b470f7343ddb9f24bba7c97c0a9c61ff21abf88d0c3f7a15bd96452761ef243d937e7ac1b6a718f3dcd3439721a286e55)
(pk 9 33 0x6bdbf2710d2775a3603e69db04c53fbff421ff3c5e7fd7229595b808afd6af2c938fe0aa13ff8d92760ab0a6f68dc7c9d7dabd6e82d0b3ee78a56250cbabc623e6849c7f17fd3fe6117f6abd920a722d7b5f554ed1386837ad4eaf1494fd8834bcaac9a21db36857b649ec3b713a25f318c03ff13b3e2375b756b16b896b69afe79fca896bf712b24f7851e971c906558631dec05dafaa20d98798c7fe7889916d1e7579a661e431f82cc78ac9758bde7d062df69bfefa6778ee759ed1ea23fbdd9234fa1ec3df2fc9061fddef797b5ebdbac1b93cf0fcbdee80b887bbd0bce747242a7dd641b9ebd10f799f27b68e15bda569149090621f67d6827fa01c67c951fd451b18af74230b1a847f21ef959d4e30f391f13839a7ce83f751a91b66dba451ed4e15bd97b3a2faf74337068f61f4306f3c8c1ae7b7456c7df4ef1ddad570fc1fe23d869df3415532e241b3762768bcf95ec543173c7bed509a634ed287fe69e1043e847bf68da721bdd45da6992abd1b1ec833be6e3bda9f276add0cbeffa512d9ccf97914ef2b9adeb3cc687f9275d104fd971b12930f0070f862bd3e9a61f6243e23bb5aa135a2ab592db9f53cbb3)))
(pk 9 28 0x7c8d320d7c163a4abd75892dfc27588f11f87f58320b4f173ab23c1ea7ccdd89c5da0aab091fee9f3967d02a3f0810cd0882fe405d60a413f89cb7cbe5cdd0cad4f380a194bac60b1f98d50f92a9c0554f92bbb56a1ce58ffe97d2b5621f558657f1c88ad40545ed1072e3dfb47f0ed7bad8b9f26fff32e08f957a21de262de891f3c52efa823f769f2268465d0a8a099f974f25cdb2f7fd5e0cc179a1a8596cd90676d887d548cc25130daab62f1d13cadcb8644f3d8adaa89e443d9c91e7f8c612a3f8f7cb571ecbd915e8fc5ef60d7b663367cdb4c215ff411ec078984cc06f601b51e99734391f9d9a3872e78268f5ab0e7e5c9a2b77a4718cb71cf8678d7a86315a828feed13a8d7844ccfd3f245eec8ea5c323f73c85b08d1f250a88ad2d424bc4f996148c2b62b20ad3a15c3cf9451879522addeb6f0b66d5e9b4c828bc75561941758330f7fd5e55fbdec30dec137d58aaf24be13d1c61978c5a3fad5f4454725b64f0909f2328bb68402e0b7c8ec365a84be48e36ca1a279fcb89b67f18d556d924f1b84705b362ae8be45eb23b4161b61e2722b1d9ce7ac8fe5eed4beb1511a52b9))
(br 62
(pk 8 31 0xc25367127cf5ac513132311eced39a15ac7738e5b0f106eb57112bcfd923703cf6a371ec6297499de2d111c8ed971e2bf999ab65795c7f90b0c888f38a6f671758260a195cd7f1e8ff1da6b2cdfe54b471995d6a739bfda3b367068f5cc76c23fc1611b67c5d6294d51169ce191e8ec7b47d18a225961915282d7b335aa7872a0b3cfe5ff31ab6aeb56da399a8dba1901ed6f620b6daebc93377b58946521950be65c6654ae47165d60ebfc19f156c79ce71fac95c15f2b557f8f5a3b6e4ceb3bc658a4c76ca0ad55)
(br 214
(pk 9 30 0x1424f4176ab24ae5fe16d478fc251fb9e25063d1b47b3e4897c72272d53c5f55f59423dbac7f87b47f0460b49e31c6d4a8b112227c9fb9e2ac6db432640ab29744cebab4d11096e844529a53277a3c0fc86d4b5b1ec79d2b7e44fc6508add682a31a14d1e88b19064f6d9dcaa1bb8479c83138399bb63d18d0bad2677a195c4da118a6fad6932bbb4f955f5b0890e719b62761e55f6a1b9e9e09223de418934c77436355a21edd6b1416bbeb1a4c447e5720d6be60920b1f1ee255eae3f83b18d35519f69be8da6379a8aad1376aab0f132f79316b355e6bbe562ab076b587b1e7f8847cf15eb0633fda30f1a2053f89364eff99e3d7d1c93e872cbf96a4557aea2acfafe391b4442ae78f43f0c7e53267af661eb0efa0733271ffb77d7bbb65dae5a95cec571c8fee78ff2cc2cb0a510ff7f4f0cd6e1ff98a8e44e36870519f58f421fd333f33c7acfe583ffb373ec11996a34154efa7f0fc353cf79717b0ee7adc89961fff89ae242ce782f35e9c2d4dbe8f39068f329de86d1cae0ab997a7f5e0fc67dec6d6b828abac456be764cb5a9d8ab0e3b38e17fd9627a38c3471f148fe1d6a7bc9)
(pk 9 28 0x17bcb697b35cc0f216cb3e9f1116b93c0e8e59a53fc5295aeddb5f48597b1485f13e2333d034e2e7b3a3c261b398786997f4cbd8f5cda95a86e7e51bfe021f5bace297d44d447ebd4f067acc266af6465baec9ce3d86e5a798f57b1077a2d1eda38991fe3ce6142cc267f4ce76a43782ced30b932f6278bd7b16a4c1fe23a3fa88f5dbb6afeb395d137595276985ace89af6a2c51ea3ceca375b2c9f5618ecf10f8e5cf0cca93f5131a7873ecb31b0c2741152264555b18a3a8b94460b313e1afe13ee509fa7ef609e19d83e0be8c9e036bdafa5ececdc5bb1d58ab677f2fe320cf3c02fddef59cf71f2d44fbd8ab1ad87db6f166bda33b474ca4659a3c84a3d587e32571995066ce066f6bd5b8078d3e632961666d7b5586708c6bd66d487cab0fdfc376ba4d85ff2bca93465cf2b86841d1c78afbd93a1bdc7e725ec3f1ca3fb4ee5c0c408ea8afec7657b5a94fb15ef59c523ce908e9debd44dc5983fc5513b22683518cc9ec29eb65)))))))))
(br 166
(br 106
(br 137
(br 161
(br 104
(pk 8 21 0x770bdef5abee3d4d26c4d9731bb4726a6fc5c9e9bfcedd26a9bbd6e62f236f526ee74ddb1e9375722f879bf61edd12760bfc2c4b1a9189a24de668da8d1e0ec939d942bbdc48f277a74eb968ec913857121a4d5928f330ea346c0435b214e26e6f31e5928d9cea3194c99b1717313647a0f346ccdb0a44a79ae4fc403c5d4e4d537b995cd727be89693786897ef13b6c6fc4d91edba670fb762496021501b90ecce35aee3c83b290e5376537d4e7393dc51e7d5cd928f0d22272d)
(pk 9 31 0x11e29cb16c6b45dcf2203c366a7299198472ec8a67c2c43b27b039738f755463b8ef66b7cbbb9c7875ae2eba97c025403f5eec667c30e6ae2bde956e710e2f965d9cebba9c1cec869e009da1ad6fa4f98c5e01bb3bd4e3834f5dccf333d0cc8b0f435cd1ea71dd900e44ecb4bb3321d913ea31a23c0566c5564e55c93743d87b911be45194657e245aef745cf7b9dbaa6c8bcd11be41ac108c79c53cbe5be4f8b416db99ed7157bd64f48bd391e6f1cdf22315fa111cdf2dd7d03fdc195edcf6822dfe8a4450537bb376c8e0c8c57114d13ebb11b5c8a8bdccbe072a2bae65fa712112722eaa0ed77cdb244f8e67d8ee4539cab862a3d6341138cfb25f45c6d119f4541d6ff2a7cbaf11e2ecde796e8ce1b9cc8e70c838b9945a57a9def148e64b17b6c4976a74f2e7770e6576e7906af378ee339ce234d38fcc5dbaa6db66793c2224bb14be7e9b74e092d5ddc18b9cb178dabb168f78784425b764125f4d1394f760786ae111a1c19feb5868355bf138099e2a5715c5e67b247311aedc4cca689c9f0d4ecc8613e5aae9))
(br 175
(br 153
(pk 7 23 0xcbe206e2e125b9d895476e96722e67ba7326ebf3aa951b4ca4251cfb04a2edd20d7a3b04c87fc84455b78c1e62edd69196ea51f3d333d7c04ccaca8cf98f46c9e551da421ad4ce73ec8befce64cd8fc1816c445fe4f64d7cb197d67ab147bb)
(br 163
(pk 7 25 0x17a47dbe5be223fb153273ecb25e07b1874285e04026d5ae1806ea13d5957f27caae5f2cde0bcfd7f7caea8f08856eaacec27b73250cf9c5e4d56e5fe3dad0f3f2d1cb1d27cd7c5ce203f6f911f9db4ed946ff3a2e8f23e68fdeaaf22eca114f26a45f89bdefeb1172f6d93eec8b8d22e4f55be4149094ac4ef121793d562704d0cabf9055d58d927b)
(pk 9 34 0x59222cded676ea9b04c04cd46b410cec8281ea6ccf6e9ceef1be453796fdd425c12c4099adf8b8b562ebe1de37c43ce657520c5c6722b2c6d2a635986713d83bdbb70bc9fa9b4baad758b51e479d98f6c7b03ce713b748a8b9791ec65f1da1b6e68655cefe050f04c9db64a3b1f2b9bd6e0a66a60030d1766452997a8d623d8a9ce8f7cbac5a9a4a276db74681697d36b7069b4bc81e455aa22a743043ba537c82a6a2e24829e1949717178ca4e53591d917178082dd32681b8b92df22722e5a291a8ce33862e6cd647b1ddbe01f0612c5c68a93fcc163c5ba2aa35e95c9efef9536824b39cebdb57bde19d288b80c3537834b868493c147b5b8a75d564b889a44dd843cd805f10975c5cdedf8dadb57a573eccd46759db32b7c9e025f0a61494bd02db278ec2475b79dc904be21bf99e04a9a2e4bdd7835ed56bb14addf27413cdf55)))
(br 105
(pk 9 32 0x137c3b8e3b1cf340db25e078fc7b693e4f90fc025f55ab58fc697879778ed94d03d9844f42f1d4dc7b6903d5e2d1209179cbdeab167c4571dd7047f207dfdba4f19ec5c617f985ca6d9d7f5ec8be5a454345a12916793d5606d9c6dd04dae4e7c84d56bdabd92532fac5bf39900a8e7c9daeab540f1e579ccd6b19ddb745b148bccf09713a9b86c5c5532e6f99ab746f4dd755cd8ecc2a3e2d0d1f848f45f2e0d47b855aa3a45ae2a7cc5c6d5aca601d21e7183551c1eb4efc055697946d8e9a8b978f723d5489bd6b631b4533d11b3c2f125cb4bdec95be2f3e6c82b19ec3dbcc0446bfb18a4447ef51155d171a6fcdfe37a80be4f70a570694d4714d5473279bf123f9731d92016ef1698e14b14f4d578fc1fcb8bdaeaa639133c346385bb06a76058b816fe1205f96e821777f27b098df9128e9a534b93fd)
(br 98
(pk 9 26 0xb237c7322295ecbbdb8aaed2e15238e9f29e7caed8a1a29154bd587932c97ef7f03e4534545a4f2739c533e59b783fd66eff49b8b4e727aeeb2022aa313f58a7223c8eadc9e25c53781e5fead2e0229ddcb9850d75bee3163773adee1f5cd1b2f4ff02c7814b7e977af02892bc8e5dc15280590b3a767df32c8bdb25eeb117d05168db6308f2e3aa31b5e7cf2aec4ed767b9647ceb0a2429b2fe91825763bbb824de82669e2f6c9293c9c1d8fc294db6a3ccd924f16dff7e1b8de5efb9776eac454ae24225e5dd3cc7346f17ac5ba5d429d3ad8c7e235db2c8a974d2791cc602a709179cc23ab6bbccb21202059764b199c1048ccedfcc6eb1abe5881b02c372fb2c5e5b91df2235dcca2d552c92e11b31ef3151d0edb95cb2531fa9bdb23c9d5e6f39c597d3b3d044f47f044bd9088fb30edb66df1bf8b27623b74461ddd46716a68a43f275ba51f2cb237725c6815732ad28176c5a1b764b92a79924f5eaed5edb0faee05b24aaa1d9e646cff6ce7029e8774d9f6ec3b9a651689cde1a4f5dfad47)
(pk 9 30 0x63221163fc8bcf73487d9cb8291f961163759dafe7cb48670a0f364bc2ff7087cb83bd92208dbe08445e471cdae24aa5fc1466756f1732cb2bba09d0a3b2ccf951ae676255739d1e7c8942a79558e26fd9124556824f5a40a137f1296823778b894aa4f5e597595d8ea32ab2d77479f622c6271f9bd7ffa2e45e9d85697c90b71fa173f6ace9bc3406d5ed2c7b96d8688aa874de94f9662b8b4a624d2c76fc1214740435753d8cb1d0a021abdb4b1dc49547029c6f9ab690539c85848f6541dd96e0c8d9d95c94aa739bccc33b91ece94cf9c62ae23dc24736333b925d3770dce796fd0d0f46a6f1ac54cc7ff233dc87312eb648674a5ccec39e4bf23067c9cc24ded1dd6ada29b9c501f7f028a476e3960551caf3a26ae78b98e7dbff98abc61dbfc114dd6b595cc5f91ec5b150fb489ec6b58a504748869a40b88f93a82ebbfbcd7c3a2adbe5de0dee3394765be86e0d8b4457f1ed1775a0b893853129d850d13b8a5c11c5f9d717d8d04a3af4f73f11168f6f9010d1399b897cd)))))
(br 132
(br 115
(br 161
(br 113
(pk 7 29 0xe0e6b3ee0d87c5f9e1be1a8d6df92c72babdeb1710e0e2f7eff2c72f4c1aa1fee7bbc56f4a099365ed71af1717dcc5d5d45f0acf2be19761dc3539e6f877679112c60c707bad717fe8e4a89e679c48af27d43a6c67d9)
(br 104
(pk 7 19 0x775f1cff9f744db47331eafaf8532fdf95adbf1cd49abe5b19743cfb4db78bef768e5cfe534f7f8b5b79fe5ccf95f95a0dcd75f33da3abc5f571a9f4d733fce55a381775ef1ede71170f12f3e6eaecba9a470a93b79e0dab063b8ce653062b354d9ba0da6fb854bcf9c3c371eadf68f17056e48a2f32a6e0eb55ef0bec98597306e9e9a39666ea5d30d5ae3bb0f7699adf2b8ff1e93595a3f1)
(pk 9 29 0x2ed6f90b68e3745eddf70c1daaab4d5bb5dda6b6145337638306abf6f9a619a48e66a6c20f4bbd5c29ddaae9a3b8f429a3ff7fb3eb997945cef43334d41beef4dac59c677d20d4daad5db6842bb132b5adf68ee216c35d10b34be99dc4cfdbe5d68e864d7e64573757335b7cca9b7d16ac966199eb7faa715be265a3baa42c38de5c99cff22e0857d9b5caec7fa09350756d27bedd31a54d8ee66587dd4bafbc33bbc3711f9e0734fd5abf21ce2ded7bb43d4e33571dce79e8be373b6cd568ec3cf702327c775afeaf999229ee37cbcac8b59f6b8f43bfbdfe7b9835220e0e0eeda54eb122af90667347713fc0e13e352f9ce45860768ed23d13eb17bbaa9b8364d1b8ff3aaca3b92c7bcc1b4733937ce0dce756acbb07a70e0d6fcf268d47f99a9c7719d0d56d1d7c33e1e45e9ae6a6c96a7691dd6fb4761e838b9c46768e7bca9047f5f2dd115739fa4e739f34d0f1fe02c4c8b5350dcf61e339cee0dde68eb73499def1f35683590dcbe47af)))
(pk 8 28 0x1629f723c879f92dcb53759fa77aeabd87d5fe22693deb11e4f9c6d110d567159169ce4fa130b7b2ab5895d675361f3834d2e8ce7209a53e950ba9c85154b0a7e7abd4d9c1a5376e690b481e45155f05dfb8ee3fedd7c7d5f238bf659f2bdde5e5755ec3e4b39c738e4d00a3076e1a9ce4a5e71c443715a9c97f317059b71b4778df49157539d7b25ed870e5f3ae63c12ee7425873f3b5c058f2cfadd37d4d88df4cf15207a6f68beb20a27d04564b110f83c30cc23057ba1affd25889c2c723a3d2f20b6f7785958e99ef787ce3674a82db3e8705361099e9696f3f681dce76cd2f))
(br 123
(pk 9 32 0x64ae6eb1a9d7f2ed3dd35db1e2f3d52ea5d48bb59fb7c4f2eee74e1bcff5d2e9edd106a8b418f77454e5d23d8e513fcde178ad6dbb90f8279ce9a0d4ebb9c791f6f973db7cd15ef883543e1c6381b9aea87a3f27b6fac0393c41aab5fd29b6bf3c2f226a39e3c9ab45f5d55b835c703edf135f9e267483502ddebc7c872f83ca251758d5730161f2e9c2c4c9956b11e9a1f240f73d5e4e3a338f911e7ac5ef638262a1a8eb6c96941df24b9f5adf6d9740b879be88b64b328e75cda477536eab6c8aed41bb6392f11325cd8f340713adf2dd372792b6c8a27298d4cf1511e24b769773e1f1a43a08f22333c54964563a68b61f2eddcbb969a41ee78ce5f1d57a8e6d8f26dbee925959f41f0fbf01ce712f3e3d378ce41879755deff3ae4b3835fa2799b098755d79349c57872e8a80b1c9e14275cdcf5d97c071f44cf0d5acfa9a27f91d1587c96198e648bcc78f54da1b3eba6df97405d55b9ee5d150ee7b1db633d1326d671f91587c963a27252f)
(br 121
(pk 8 23 0x128e55e4b6659c610b16b9e350c9c6575e0a592ce5eaf53be9add1e25f93931dcce7af21cdd32f6ae578b59ffa3a12b24bce71b61910adf51e34393d0ab73ccad3763a6793d2f683ee347ac9f2fb38322af9176af39da5eab59f2b8f7887de90506c37216b2f917ed9a4c92d26a022a1186f93ec7bf4dd52f87a4f87a23f5dd90ed6f790cbc863257d9d915e4564b57e54e2f0a2fab90d65de219121d97c8af1b28ee67da9e3cb9edd1)
(br 145
(pk 0 0 0x0)
(br 101
(pk 3 3 0x64ddc32559)
(br 95
(pk 7 27 0x7cbdebaaeec8dd39e7a9b55873657c041d7b36df787dc58df2099781fe9817fb594bd8cb2729ba4c3c35db17f1cdbb72d529b86dd7bc9e0d40865dfa66aaadc455f4d349d9b5cc6f36d8389d56f9118261a9ab7279d053bc1d39c8ddc67)
(br 178
(pk 5 23 0x4e2d13e358dba5561f3351501538f5ae3a332f2fb1add760a0e9adb)
(br 165
(pk 7 23 0x635f28e63efc344ecf89931ce47bab8becd6bfa7d2a6e9d6be381aafe627cb5d787c96225d49c1dd586ed1dfb60a17cbacdbf58adc024e63e7d4e0e7be8c432227573352d65edb5cc675d688eb5f0f839de43277682b6d754f03bbf2fa88e49e355bfd3)
(pk 9 42 0xdd706cedc54aebe86d27e713e5c8d5e6b103f1c9edb6fc2ebe912185ac3cef670d46454dbaae7ad63bbac67f243b98fa5a4d54608e3b9aae666abce33ab54d8abaa3bb7877e3dbe179216eb5191571cdd9a5c556a367811e25e71d6b6498f0e69f2e71c50fea79c43bd9fd7f9d6e18e877627da43559def6fd6ffd5186eea93564f3d7339c8622b74df4ff706b7515eb9976ec372ba699fb633d1289cf227a0e0f1def2f2265e6fa6dfb24b46837b25a3e3a69353f3ddaea73ad6a31eb6def5bc10b767f42e90c962a33a8dee4536881e678f7fb6e7ddf8a3ee4bd251ba9ce3f1de9f76530b4f43472017b79f1f6ef5c669bb6dbaa6ca39ceb58f466339af97b8e63357015ac7e2f8d13ed263a986a3d6dfd25b5cb5c17bc725e51a726a8b4a0a9dc49c06bc50d79ca392b7d6b22a093c735b40d6bd0c559f0125fe51e4aeaef2597c3857946dcd33b682b7c3a18bf8ad6575394c5b29911c238eba8689f187ccfb9e5e556b6d5b5bf1cbcc0f6317a18508d76dd59d6227d92f7b7edb055b9d3895ce0d7337956dadbf6d8eddc4dd2f78aaea5f558dadd538b6078bc743eebed)))))))))
(br 107
(br 177
(pk 9 36 0xfacb1d2df29d1ff454ba3a9be1dfb8532edc1324b2b4dce16ab1196f5fd64d1a7d0333705ef17dfd8a2916f9d6227667ae9b2cac1434bca9f1aec8229478da3bf2d25795a08fc772d2111a6fa36a6c34e71b5d6531fe2aa71780d763386ad294bf95e9097f4f1d5d86a0974969ba3c3c5caac71a56e2fdfd92dcbfac966dc39cec6590a2643446d2eb7c9280c9cb2eb73c8fbf81e4b12cace757946e7e30aedc3fbb410efe42b71579d11b47dfd7b29836b38a576ab4158bdeb21c944e33b493fd4fa4f1114ec8bffd35dd7906f673839671475ba0d87673b1506f91275a68bc948357a9c3563b89790189d17f30778c15f2419289da49ec765cb94e222f59d467cee8fd7b25d2b18398a4e9a8f00fcc744b7f0bcba3f071d6295825ce019e806977d9c8cd94be98224d59f7ad93c290e0a76b374c671388c2902fd30699e39279108a66a8373e61ff54e2e98cff4dbafa6793d06026dce24221113dd32b8189eaa0d13d74471708c7d35773c4e7d8daa75376f98f6e3d19d359f39c2517cb47d1)
(br 187
(pk 9 24 0xcf07244f56783a886adc66e66c8e8a399e4e0e41d2a8ee95ff4665317a8e12bf1cbb87149bd9a881ef388e51f31f59dcd7505ebd071d20c94decd46cbfce0a7b8fd7359cb0b7b25be3fa4b32d668aeaf3c25cf1cf959bdf108d771d17beb0a8bcdd673cd045441b17b3e9094c73657739da44e9a0eaa5dbebe62e31d7f69fa4b07179d653a594dd91c9df442f9a7d532c9d4128b4ddca23ae7144aea71cd939c77072224c5eba3c2d1d7a369d7e64522ef32f1183ea661bf9d6b2833efe92c8bd79ce06edfa6ffa913ce09ea947ae3bb964cb6873ad4d9e673a6f3cae73c46bc0e759b54e8bacdcc0b9605bbd13b034a65ea3ae56ec76579c0f65ae6179c8a6f9732059a17f10919e108b9dba3303d7332da306f95d3229ce27c530a231cd750f8fc9c0add633ac76997)
(br 192
(br 143
(pk 7 24 0x9f4446af5cce76fc72368bb84bfa9946ea66fa68f5ec4762954f71dc5791554849ab471bf4acc294189920e7cbd533491ce793d7bea692dc3f101574ab4453071c8fc370d902f9aac5d330e623d91d3ed96822329cb80ca317)
(br 161
(pk 7 20 0x2eedd8c290e1afa0519da57412f9c3c93e11f7954b9e108bde0ad364123b559b473918ef7d071b5762379883af47d3977cf8d1eef1704e38c63376f874dcb6132d06a77987fd7b1d7345f8873c3bcd577afafa623a9d1706ab3)
(pk 9 26 0x2b14f08c3ea0e418fc77e20945d281c0eba444ac3d84a388e9a2b390393709ce7d88955173fc22c3f7e1ea2e41889ce1599eb2c2b2ff7a92b89dd210d0577733c8cc29a73869f9ee671ce7aa5c3c2b2ebeee40ab22b0ce7e4d1ba2e7d949f47305251ca9c1cba7aa9c1caa2b1f78587ddeecbb88c10765d0a03096392869bf4f39c09a5a09f417ccf509799eb0488240a76f5619a0d8b977390288873e8761c075db916e1c883ed21aa2f770edbf8f2bee9b08745b0f81ee242deedd6906a078e8da0bf4739b877ccb74b02c10f4e4aefe11e5c06dea6ef3eca5c59fa9723a8d0517687af556f31d66c50562dcaef4aa09a0d787742d8e2971046cfa94ccdbe8a40f1e43f3a41826f0b13e821a1f33d64a6bd9d822e3642276033341a702b8832bbd2df8b7eba55813e2a65587e14ec1dc29b4fbfa66cfbcd7b53e10a474e4332991c735597467065c6922faba836ebb9965290b3609828fcb929c2a4233d2cd9cccc80acbb7ab03eba9a1be46abd57366c5290afe1d914f2ac771e08fdb7d7b16f77c52aa5c33bd5ddbae21b8ace64b7c887e9e0fe58fbbd8bacca3c1f3bb22dd74d745dbb828fc1348708837b9ce343e3)))
(pk 9 34 0x39e3b8b8f2b927a6b880ca3cf258d61f693e5a5c57f5d6392823d113d628ae918fca25d0fa68ac968f2f0af144515e1067fae2c762e31f4e89c8121d843e7d8e58f643907f9e4b05638355847f8ceab5cb8aca99f584956557e6558979eb9661181c2ddcb2bb17cb87319d5607e793819fe4462f29b4fd6313975772501fc2f9e0308c48e57297a70125d3b2b55abdf23f33d4ebb330bd6e0f9b4cdef68eaf2e45f7f23d47fa3d4bf14fb8cf5f331adec81f489c06c7137692eabe9c358b61fb227c5d1fcf8c7933d17075b9a58d6599f54c0e5ed9273e97815d6b25d07bb02aafcf08b7bd53b4aeebfa3c5e13a3d9f631783fc97f2b39173665c1e03c24068b84784cf2ef4e6109817e97f2d89be1b76396e726697029397b64bf875d9d))))
(br 172
(br 97
(br 119
(pk 8 27 0xf72beee2d1d87bc417354af838b7f25d3c6ef4d1ed205a758fd11c5dfe6ac070a10f2f58b1a9efe7d2702a9c7a5fb214feac839517c4f170149c0f64048a59a71e49b9514ff4bc60c2f5f3bd35789d9364f92c590df0b770472dd24796439c85ee38c1e0dcde49b46c797b99a8edde9aeabf8145ff9631e409952e6bf93aee0f2e99592c5f7aed2fe5c99966dd5298b6ab0a368385e4ebb593a1dde7055ccef33c68dbe6477b16bc0d32fdb2bb08f495f8785ff90280c9c79155fcb44f92c3d7c958facbea02078b9a4bc632b75465b227d7a4b5db4fb8bd273a3798ef5f70c2f4789d762d29ac9f4381574041197958bf0cab1f47fe6714cd9d5ecb85e5df6a9c552e5dc2acb1b4a5)
(pk 9 31 0x3d3fa09bde2a03d9af5be0eb2cdef151ddd57b86f980aee33a9c5b1e16785f6b3ecd8cfcf2ff773b53def715d306aa181e9633572e734fa393d0f49f18fe40ce7dd8767425f932b88f20e738b5649e6f7bae981e3d19d8d0c283e358ce27c5b119475d828e868e47addbe436be47a6098a83b882baab5ae98f5efed15c740cbc431a0a563e64bcf9d9b04d72f78b6e7a6a1baa4f1d5ac17a5ed15cb894652505573e46755afeb95db3e6f39d645ae2f71e997b40f4d08f5e254feb066cf88d5b5ae961ba6a54303d2efa573bc9e0743c60a2b19f485e687a51ddee178d12cbbd57719d6433fc8674f5cc0f69638f18a3e2f1180a9c87ead2ed1adae62d91d1f6e4290d3cb388d72b11d5190602a776be994aef52784d2e639ae2631b57f04c5e4bba9deeb19d1e0e4e134577f126ef3836cd8f4397faf3cce85efce5785538a91e07c67e7a51dc460ed7c3270e96caffa13e9097e4977709c97db17))
(br 102
(pk 8 26 0x349c42b9f5e2d5bebb0d2f83a1fd5b956a5976fa2357d102809d97f4a7d29e38d374c1bf3c7a57ed0154df5e639075db4a8b1cbc4d7d0a0e6103638e56e2b0ac6bb5657674bbe331c7a9e31d4e5c0a2ce15fd4d1ed24a4f270f737af44776976ee53b4acebbf0b2ef64f7c7c21ef3c0a4e1a9725174ce86054ff909a8e602d1f1cfb7f1c9f7cc967cddd8d4e27768e96e5fb21c6ff8e0ee3d9378f535de63dd476e3cb8210e31fe50cafe2972be92cb0838eb8add2e275dd2b3)
(br 153
(pk 7 22 0x9134b4ed4f45deb6eda27d27ca296271ca2ae45e3cc75915b8d797af787cae16945f44e3ae607808aed645cf4a2edf55380f390a3d5837fe44716da576b2b12ee9c09b9d134a5857171e4bacfe1048e41328eaf1e4cf014793d8ec219fb5280ac2652ead7f2f793c945fd2bb0e510bbf7081917515d56b7d07712bb081eccb9e3)
(br 111
(pk 7 22 0x7ad97caacf95f2988c0fe62f5be634d4c7a407ab9652c536ca94b27212e35d18ce4ae4b45d35849c32a563a6f68f0b66fe56b7a8267e75bef5b16c057a57072525bcddb76785ae9a6bae89ea577581e390f928904e1cf42c7d5ed2caabf5187f3d29cff069aaa42f39f7f383bd2eb8e06af424b7ebd950613e8e63ddc3)
(br 104
(pk 8 36 0xa23fed62fa89c18ad8c5556808e5e6cf82f0d9d946ad768d9578799ec53788ecfdaa391e46b0107798be3596ae1e5e0de9ee67cadc54be0e3b5aa2e97aec470bc083cb54c3c37f7d9c27c824edc4cf877980ab9a1e7bc7a376b59f8f288e0fe99ce706703d4ed1dd515890701f8668fa279e19d29fe73140ff26725b41aa3fd9b0491ae99441366f4d39ce7c7a8c7a5771ed04ad511877da344d09711581ebaaf3e91a784c82ef1a6c2f2b2e9a6a07cf9bc0f56e138c7811e1e2bc91f345daf23c8dd1e795e6708dcf19c130fbded3da2d557af81e8d8ac9624e7a58b897a671bf9354137858e5cf3edc92b146759530265344b7abd75b7832b8e58412a39f630d2ec5ba1f8e0d66da55fc88ea25a39c24f4d73c6727)
(pk 8 28 0x6300f0b64fadfe92c7a39c2e792a2e2f0e58ecfa8d7a096f7106aa2e57ed0c712e374e88becd8778927b3e3da26728adf1cb3e0e2b1da2e34559f41e2a39c24a4f272fe8b897e657692f99e611ad6fb497b5dcf314834aa71c8a9f36461f93e739def691792cb9671cc68b8bc763cb1c8bb1ee9d10bcce638d28a789a5e8fe117afed2f7a6f86b9e339293c9c09645606ee98196b1cc81174bc7337f8ba463b5be3d00a517468e649c9f0c1f04d7e12f8392de61a4f17c0c54048f8b8b7c570848504603090a5f7f06f3dae0566c4fc31c841dfc9d760fcb83e3b0841b6bb36b957aedef0ec3e297f4a06f1c42ec85e6753))))))
(br 177
(br 115
(pk 0 0 0x0)
(br 77
(pk 8 26 0x18c7315714b7f12d90ac38b57614796722b2f99e0ff21db198df6bb2fab9bc7db9c3ef1839e87fa54403861f99644758d3c76bec3ef2c2fd1f71e02694468bd36fcba2a0d8e6bb53b4bb56fa1bec5c227d90e2e9090c8cba21be9f818968dea3922e0ee2418e7e4cba23eec81e0bac9c3f09fea2eaa00e89c72d8c22a2d1cbf7f2ec386a65a5a690d2a360ec8a7a3da4f9272afb83da20325633e4accb272aa3da5eeb23b6e11c7)
(pk 9 37 0x3e7631919a9728e2baf9f8e43d1dc3218d1e4f364ae07b6d2e8b5375fca39fb88ad762a1a99ea71d0303e771e5ac2b91c94b0ec07da4788fc8ed3f4b92cbfa4158d14f8c89791cbb51e1796acb4b8f5807c27f4f475766797df2232e88bd5d60376a787e22aa2fc5c5366c397b4d4fa7dbd487c5d68b87bd0e2f7f33df57ac514ac8ff75be43439552e4e09c88bf7fb7067070d4fd8a5f67ce74780c720d63690667b89d80c7a5d11ed433b5a62e18abd59867e0d9066f7a99ea32c8dffea7394f88e4e0df2eb32dd6e20657270fd543f4f08f3b3f9726a145fc738198e691798f5da769ca5da4224e115f478bdb172c5f1471c9792d9b06e3e28e1c35a7963c467d8a5e4b66c3e6d6fcecc5822f646cafe862fe908e30fbcb71074d43270961c462e17d0cbc159f58a8d4e45d0f2cac2f591d973f26bb55529960e237caece7278ecb2391380c297c7561de75b8ae7ab5955eb61b44b3afe4f76b89f505da5ab592bdd671c22c75baec52b23d18e441e8bd59b64baca3a51eab0f9a44a0e9afb2709e5c86f98b81)))
(pk 9 30 0x18fee1f65c4feec3c0b18d6b95d974b959a26f5ecbbf92cf98e55f84367396618052c1cc20753bf9fe75ecef2f817e40c07b2bf8d15f85460339d0d3434665cf5eadcf9c520aa210e49d97f3de27696386ce77992c763930ae63da21a7d86af4123769c42f0502dfc1be938b78265e9c83e103b717c8a1f854e0f8c572d411ef85bf19dcf5fcf7cb27004bf85f32af1d92c728213dfc1e19a59235e63240446271c97be5cf5e7074176b4cb9f81ded3b72d34345ec67b939fa0a199e6f63a53e836aa79897442f2bc9a85287eff56f82ff3a4b3e9f6a08e4ed17f9e39da51f73b52f48c9a2cd44da21cfa0233384c61c86746d29944215d7d376b488fde30a6a6357595be82b7970bcedf94a29fe5924e11be8eb1a0a9ca635ac5a5bf139dbefbfb30a36fa42235bbe68d8d2e2703a5129f22fa35f28dfd0c0e8651f73313e778ae73539ce273ddf4c7a0651678ef4a25635fe221a555077d1e24aed1c86e39458e17a8fc8a38ef32c902dec8a537997f3a052728afa9d8c098e3bdf9128aea0ab211f2c33a244aa51c72fa68e8c7a3f57f0f41dda7777))))))
(br 98
(br 137
(br 95
(pk 9 28 0x1fb7ee22acc7cd364b12ab198e99eb75dbe608b4e719e238c2a9bd386633e305345f4d53b7bdc37298c4ef168ced79707e339d861a13ccf39e0a9c776a2783eb1c66792d056a5ee9cc6ef16a6bacba8512eec4bb3e21b8ce1a51dae4e110d378b5aefb104065c24790ddee016f19faeb59059aeab7a12d7cc290f9cf97188f4cf6b4759fc94d626fc273fc611b5053182f59b6ef16884d857112336316fbc0a670cc8bec136ea10049c6d903acacc52c93ed165fe09bdf2d70dc14547659379de8644e7138cea12fe3445b7a6895baed561cd1c1cc1d0b3f7bbac4f6f4d169de8d86ea719ca722c381ce8a89e39b3714d121948b7e3d39c5a330e4f7b8cf462694dc589b53ec56d2c4a44d0ddc09b16b8c4048364bcd34d76f08e4604c59470f9946e45d094c1d0cfb55)
(br 104
(pk 8 31 0xa6d9264d15ed7368eccd1fdcae7bb32f8d22a0946acae9a7ba69cc18aad9c6c8b16d6bf139c6a59ed86e1af443a789a4f8a559bd9fbb81d6b4e59fa7d717ba696956b53384ef70a03b30dd04ca4474fb2ed6618445597c8b15765346d77151d7d3ee686786f33b33ef779a6a6f89c34fc3b3d03852e7836dd18d1458ecfad4dd8df77051d02e28de4f5a88e398f668830dc76bc80a2329abdf66fb96a5dc381c7f99f0d8a937e9c8abb32a1b9e316ed1299ad3ac546d985e0fb2a56aedc4bd86c16c89)
(br 77
(pk 9 28 0x7b503938ce3f79b1942a2aa2afd09e1886aafb711d1f534c47e7c85a9e279df6a7d9a3f1dc8b187e74b53381dae07aac8a5f5383641a68c422142f91b51b57b5ccefe213a9d8df65f2c21851df2dc4876a82bb0b4f474cb14fc97d6ec65ad15e9432f64227796a4efa53219faed7a65888c5a95ebeda3996676e9507e5519789ce7791bb9c4743a861c7b911cd6e0e8364e282f964d914bea7a20750e8e45b367d914a6ab7bc749c432a0e4f973893eeca14b844e6f737bcc9e633b349abbda83e97595dcc44ba79eb32190cea8bcd8abbbdd356e1378915eb15e65e57767ed4339eb47479d8cb970bf16ab5fc79224141b5a1d9ab57b9efa75b8beb2cc3a1ccb228b4844636e6df2dd6b56b41607665ac12281ec8efa703dd9ee622a33d4e4f81fe996b5f4da25fc82bea626a99063f5ac1fe8463f074599888f89)
(br 185
(br 41
(pk 8 21 0x1b6865ccbe7e758e32f2869f6b8a41bf9959f1571eb51e80b1b5af3649d9f476670fc77645fced0c87f5e6d69062701e22a93c0dcef8acddc3b7d8bf98bdc3f7e70df6b81eff3b19ce9a432c78939727d8ce7a2d49d3cff387218fc31e3f47de21be0e8d9ce8f4d4b9d846ef9641011e937e8a69f423ed5aed2e5de9c5ed71f89e750cbba9831bb8bdaea656e14c94fdeddb2299d689e6f10765962f5ba6e9ab5c50a58a975b8fc45aea765c58deb2ab82bd89)
(pk 9 33 0x1f405727d97c52f95ed56590ff25ee1244132e8b11e59c1b5a08d96f04b75926f2e6cf1d993f56ebd3265c07146fdb0fbc59f1d0dd2e7d9f9dc1ada5d56762762b5cdf46f30cbfa6b61fed839bdaef341628b4fb6b63c47e5b5a276d8499ce768e25c44d6c256af313996fb5e9cf34fb4210fdc8b24468b12e6b6741ce736c9d426589049b76a8f19cfb132c9458b4379abd551bcfaaa7a25f3e0de68f4e7188553a4efa2d3eebb6cfa24c9a7710750bcd3c2fb7b2535f22a09ae4e7035df9d458eeb7479f60df38fb8ee398aadcde7d9cefa8fcb5e81bed87312765d8e68ba13ded49a091d322f74bf6acf9ce8f5b8fc0435b4f2eb96b11d197e8de44e64fb1d8261cdf9eddc973ec3bf8b522b22091bc62f59c5976e9f6f72c99dc42791bf84eb25a5ad0844399686e2bb4852ea1fa11378ee678e67d91f96317d2f8ebdd66ee07a69e67a6fb159f4316b88894fee5e44f9a2ab74b964bcbb8bbb7ae65f2995eed46d111d5b87315341d0d6e1bfd122781bdacd0b618fa69eaa7da842262bb8108a0b14675c96b359f79a3d96d69ce12a12d65c22049aa664bececff))
(br 86
(pk 8 25 0x7add10f94c02c8bab13efec271f19af97aa78cc53116304bf7f1172f4ed74dab53bd6c3e2d2fb5d0ca65ffcc5e1b89c38ce5aa1868b9d15fdbf4f2209f2f04bd0e7e459efbf99452742d59f14d0deee43fa0d2dffb3de084a6616c9b6dad1c75b5ed99787cc3c757b1e8348efb62d686e33d90e31613d12097994f5b3f22f5acd7b13efb7614af4a6bb5ba2cb37b27a8aeefa27d345afb00a2c74a6bd116fd648b3f3163c8bbb2faeea20e650d5502f860eab5ac87eee2a306c8aed1e973b)
(pk 8 21 0x1358ed50d2b5cf1111a8dbad1c9c07b2cc271a4bb153c5c93af6fa5fbf9cf59a12c890c79b118f2b7155ce2a5cbea74ad8b03ddcb23390ad4445e1fa0c13b3db03a794602e5c2f5f32f3607bb8488c66c3c585fe7c4dfa85cf4325efe3d1184aeeb704c5bccec8f23feb1565aebd8a40ebba5d7c5f23f90689e222d71508aa9dae4e316d84eaa2f1c52f42dd6fdb623fa09f6a60dbf5fc6202a71e4e3f2facf8b4ab773ead57f435bb5c5e243125def66008d7d0720cef1528da1938bc5acb2a84a0bb2111bed4f32cf4cc1b3e732021d0c0e4ed71791bb297143c4245a87f495aaaf31b844a1db5fdf45acb091788caab153089a39f66895580846d4bbb9c65ac18cdf109c3c2386687c7bccecff))))))
(br 117
(br 143
(br 135
(pk 7 22 0x1caadf6bbfb4788c9e3f19c0f5d41a0f53e7c78bafb23f141b5be419bdae16e59629e33abfe82a4f1e71b088c7e51c0f1cadf660ce55ae944fa71fdb3db38851ae1bfd2519d4e6218b5c29ebbe4de03f6c8cc9e5d8b)
(br 125
(pk 6 14 0xaa8eba0e8f1bc627a0dcf8cc1e7ccb3c3fa75d4e27bd3f6834ce768f5543d0a17bed6bae8fccd4962a4aa7e71e83d9)
(pk 9 31 0xbad6a3dbaa7e2bdaacfb76b7c3b96abc4603ded058eedd5380beb1be988fd607c535c7701e3688c1f880b9e6bdea2cfb633b52a9d1ec5f9b9010f915ad20dbad755955f28b6fdf4c2dc27da9d8c1d7b1c93cde145d0136377ae0be2b59c6f4f90271f747d10ee1dc082b2ce21cde2541aad8ac6b5dd44192bacf45ca8dd8fd7b0aa8f69469d8a6f5598a8bc63d1cb332d76ab25adf2e9bc7a7db158c15cf533eae620e88e41b072e6cd1e7daf4e2a655db0a2fade4f1f8ee668f0e717e4c45d02ee89414bd2f68c9e35bb10286a59858a65a175b623dc8136536b78962e7b75f38a6b9148f84bf71083ea31bfbc32ff9d8bd6418b90ab72599a8f4b1fabb5eed50b56c7886c012e8a6f4f721e7bc8e4d4831c776d506c0b1ef06c43cf9c214796df2bb5eb7e47fb87cdf8df00e2af6b5b1fe7b10d3e75bbfb6fd7b3311df2bb299c49605b4baefe72c45aa7253e46ecb47bec20c4acf7462eb375f60d81fdd01a30c6df2d5fa656f0a641d892aa86fc8fd642c9a985b3e7ce6562be41f02db06b8dea3c1f5336ef620d54b7c1a62b583b8b6d969405facb5d9febd9)))
(br 161
(br 151
(pk 9 32 0x19841873365b94890a5735bf771f4fdf64533f238ddc9f5ac66475e332bcbae28db2c5479d4666f70d29b52eeb54bfd848b1dd6fa36d69bc377d7cb5dba2a3d09f532230e0d6f957bb9b118ada9f705845aec4aebe96b6e2a27d65ae471644fad836ea7d5f1ab7d76822add33c96cf8e252e0c7bd7434731b576a715b54f6b6bdfebf9c7133e6c167beea087d6c66e69cefa3cb7e6792ccc7384b55f173c5062b6a7232ed6a1bef71cc7933c960e11fdeb5b6b85427e4a72edac126793df59f15076ba3651c7ab9be596aa7bec9f7a4d69efbaa316bad339bc0ded72d6b1c8ee3dfc47ab59be65d90f726c7be98d8d396c2dd0d09416833ecb49ab53b06ad50ee5a153b157f4471831e5755adee8d86ecf8397773ba0f68c549a8f2df9c825f7471956b609f78aefeff1c99c7386beadf4f3df640903d59751b61176eb16fa5d97f74831675d7bdf2bad191773c4fbeb2ee69b7c76c23d338f)
(pk 9 33 0x486dd6bfb1b975bf28e03f4d879f63b3e75922cbb723c92deef905898b8cdf16892ba696ba4fb3ad3dee758d1b4d1c0afb5d5630a0ceb09311e8176c41de954fb36c631ce119c1b67a7a4bcadcfb9af76baaca872baa66a81b855bc399b85a51b7bd6d0de3476471565da7f789ec2f7137d75136a0c70aac68ba41558aa8ca38e5c69fe9872040abad23589f38ceab51ac9f665a71d86c398d8125d1686f9f3aac04aa3919dfdd3ddc3973fac9a4704d935ef0e749489abf5e7593cd3058f3a8cb99ab7ccaaf01168eed602b49567c623dcb17feb6967d34bd1a7704826693c472f873a5998438ed99f770d2ef8405f2eb593eca4e257895ad85b6d1dcf1c8253d98ec1ae8b0ab19a7bd7baccdcf518831ac252ddb534b79627dbac96368428b2354b9b72c42bde02d7ba89b872c381577118f40504cd5e315bf1e0086eeb1cdae5d0d15b708683abee9f11ebfb73c6265b303a79c4ce23b7e13d354e908c18f4542aee1ad25aa527cb757acc45b10c44f66bdaf0a7de2ee521c33ba617d9f3c9be3834f418ce2d18ae8eb29d719b4aee6f5be1af791c49c4735eb3b083e2719a3a6b55bfba804d2363c2ed8aafd))
(br 164
(pk 9 39 0x13424bd697baee539a5e49aabd74d371f8ed9f7b95d4620f2ccb97e23d378be5bd3a5c4825980f3c8d1d74be667182ec43f1c42b6d6ef9ab3890f1e55e6f8f3491c2f3b69ff4099b494e36a17eddcf3eda52e12db1a58808713c7e39baf5c96150d5ad5e4d4facc7adb5ea9d2ec9b73dfd92e9eb525c6bd82edab472d5369b7ccbae62d2d46896d67125e6be47627a55cebdd60a8527bde239c186ab6af39156b333f1e8be66626ff194eaf61e1a49b20ccc8a23ad6d2eb2507128f25c105585695d315b70153ac4760e4871bac970584e4d74badf3355597c62230913e3baee071faee02e15b8487da4a65bed918a679fa02b7f59f4d72f8e63cb08636e141d7716dc40f5d0f409ef1faee02eb823ec1f2c09d74a02ae848f4775dd1f163486edda81dba6d0357596965638895acc54daae65bf4d823b541ad64f122597cfb11ca81d6b9f3483ad4b38a92787ff11181e245704d9772b6e5abada4fb4b87766238ed9f5dd6b82c2a2384bfb28e3c88ef60bf6b4e908f24f7bd621a66ab118e5f4c5ad3ddc4714e9609f7344f3d0979f3f389f56d5be1be23aac7b8413f6a2357b092e3c5bfcfded)
(br 173
(pk 8 33 0x134159a3b83c35376fc5355278fc9ab9efec67012b9f3968ffac5056f4e401ff4471e70b88a72e8f3b0e52a5d968db7e9b8a565cf39f7ab7c0f19d5e6feac14db4f2a8cc3e7e5eaacabfd91b7d8046e0ff1f3b38a9fd250a9cd8836d4478aac4ca1cab298b6bd6fc8a9b8ed64157519cba7e55bb935ba3d279f4ce4bf4e2ae5cfb97ae33c55d792bd6da4720abd8687824b156c525fe8f758287ae977db19c7a1d755ecaa1a398b)
(br 176
(pk 9 29 0x174cf4b8cd4cf29af69712b71ce9c5dee453e36e2e851d33ec0b2e2d2781bf84fc8cf7d91c4293db62db12a841856dbfb19d621f29ac99890042d7f94e5d58846a6cf87d646733c5bbf2c57279fa0aeeedd397d61e233b9ef9659f6eb379d6047a66df8c467890d1ca9c94a91ebe1584a3e2c093ec947f622e9bcf9ca66ee5f5ed1e3c8bb1659dd4b8b78b2b7ca421c0e038ac4b0b7e3091b281edc7914ab6ac59666b3774799e971511c7301369f4a3a2cbe2a10eb8459aa708cad62cb11cbbd6d2e9352b081e3c773301eee2b6e0927c5a5f33c04347ed7b50bb915bd1e3b838a99808e6d7a74b166de09f20e073081d5dae5fb70306944a5ae96e5bcd25dd984fed2d91ef154b3f308e6bb7b96b6bd97c475beada7e70160d9c1a6b3033ddf891623a76e81ec45d4b03dd99e4d56c4b7063f0dabe4d23826c935bcb23f1a5925af61f2b62399ebb2f9c1e7cb18226c5ae496df868979f615bf1bb50672d6689258a84634b5fec9efaaa25331f8a3a5bec21e3997ccd1b61593ecded7259f6ea3d8f0bb6f82b6a5f58cd596baea7d87f1eb5b3e7e77d0997ed)
(pk 8 25 0xaa5c36b355836d4dd67a63988ec55ecbeb555b3edb0d2b5784708ede0964ddbb8930a585605bb8709a2b56c7adb278fc369c9b60eab5d88e29127d327cdd4b2d60abc04c36f7759c562c1bae04c7a6849f9d463a61ceeee4042857b67d812bb6e5b88cab0f048dc12dfe6e8f8150df3367a639a3db61b0f9748d87bfb19cfb9081439ddcfce9080d5954c2526d848a9e4db23fd2ec1225a5a712ca9bab73cc9bfd213ed3762aac39140f179c4b3f0479054388f08836f3403d350449470429627c3e5391868fc3fb7c1f2ac241cfac8365c0daada9564bae129c93c24cc9a89f2b954f49ad78f0afded))))))
(br 107
(br 177
(pk 9 34 0x18cec8bea18ddc545769b92da38683b75cd0d40f67c6286d1dc60b3797528aa8dc7a864495ee317559f73dba078ad46539fb470d06e87da81ec9343616557e856530aa3416918c7962a25367c5e4afa83219c96e29a88762985e9d392a0846cb1b8b3ed4ad673bea780593823687be58e3d045ad96f5ac4f2e0c6fec53a1349f6acfd17d2e8fca62f7b86a0b4af63a274b8adc5f24aeb5acb1d499c2f211d3a6ef95d9759f7d2d4385e475ac45d61831c826c7686f70da2823abd8837bbacac23d90ff013232383857f21f5ec0e238aeac97bb26ff5bc1b9f964b5bfa98cf1cbe9cfdf83e283e55f5b893c2f5d26d7b4975a73ac385f051b1fa5c462c4916692ac88578abdafea6df5bf2ac85a98247cb50f98975beb6f148f39d667049db88fd638780b7f4ad1cb5286bb5927af4defa317d8df9f8f3a09476acdb47250ee2c8274235e338e42344b5e217ddbde5a8ad44bc8ce390a63511503c35538e45ff2d227f3)
(br 187
(br 111
(pk 8 22 0xe3ef11af6597d13afe706a65cb1cbbd6dd601623a5c5e52f93476f97a3b2c6bfa881fe9845de209f9e77d33c03dc890e31ff792cfa8b5cfade6d48f3f13dfeb6bd845ebf9c3cc3eec2741299659e3a29a8ebf87fc5770ffe9a53884865e8d62231f5d88f058a3ef03f592abc8329af6f35cd2e82ed4bdad4af16d7ad9472e41b9ed49bc39223b8fc367d416399a6e829b286724d4cf7d11bac9535f63de1cb1bb110f9f7e40f34de39253ece32ebde9)
(pk 8 27 0x6913bd4d914e7579f624d888a93efac75041c4e28ceed1d733bd844e4187c1bf7ccde37fbc5bfc5e6537d51906e79bcfb39d5eeb9a3cd657a9ad1cef14f30eef3179475391537fa53d97bd5e7de2418389cfc22fb7708d727d94c771f9bdf7487f0c029d9fb8afe9be732f7b483a689cde1b2e0d07d8c8a8aed6fb48fcef5dc4e3a0e58aeda47547e88b223bfe851e72ee0de887dee7d8e8464efb3554550fe8c79da3b883a69bd28945da9cd18a19668dbaeb5dde6b99c90d6a3d39deec3d764a8b0dcce3741dbccf374d2b92650c3726d58a4464160acf1a6e6ef3e9aea295cd0c67f7956965dd929ccfafa229933e08de752e4d0becfd0ea512ecfc52d5734303c94752ef7aeefa4b591cf889))
(br 124
(pk 8 28 0xa6862db3ebb06cc6b32e12b55ddeb65c973f51eb55dd0576531185435ae6c3472237f64b28e27d04129e2db1aed1e1061ecd113df576136b0256a83a6cb50911536270363bcb96b770bb0d770dd8794fee906e5789634b89ce79a14d2e775aae60e6f4c7a9a2161b0939c673fb5a8dd0c68e0daee3f695a81633c79a1e6b7ef17b3467b19754e0e447728978fc72971d0fc9e2c0706e886ea6c74722f13b781dec889649c74c0b20b35b7bc5eb97c88c7c35b0d6c9d289a696f14be479c5eb5b523bd1251d1384e7f58310ec4de4afb)
(br 172
(br 115
(pk 7 21 0x3bd07f6b68767d0bd1eacf722d2338de418dc33dd8514bfdbfe41a55b7dd43386ea713feaed4c96ea247158372f308e572bb838cebb3a19c4769b2075bacbe88e42da38ee286ff951347bf9ce3f19d5f878fa9abd17add75b4177f62a9934ec9ab52593d6587f1)
(pk 9 34 0x45733b8fc13d3b488e5355afe8b1787f76257169f9079f0f6953261e1b6608e8f44115966a2a3e790583d6d0bc6679a51d1382a19fe28992bc79c23a3daca368e4d5762177a073b05698fc3d45a56e6781e8d8c5f41b5e726a1fd78ba914b5d8e8ec4c87e149451e1e3ad2b751b59cf8f779658c5ea2f37d071b97ae231433bda3a0c3b147515795b1bb9e239352512b0b518e9905e8eb99a5107594799a6e07975bb94ed4b2de146eedec54d11c7ecf94c5e4ee9e31fd1bc3bbf8703e281f4be57611cbc0e779d03a5592b0bcc7f44e3a0ea21dc7a6b490682cde34fa2b0d13e275dd441c68e7764374dcdef792b4a1bec05687af4fc3f41b3e4174605679c5e6ef30f3fc17c78fc831e8ee56757498791c216771a20bd2de7d51baac55ad1e3b9c4ac34de5dce23eb5cf8d1d99be1836f4e27f94efef4fbc5cf88ee418fc77d6697137cd268ac311ffd075e8576f8e987f372e7d61d9dc6e7de1308c6b2cc8b8a0a23298e9f61ceeed26386bf8bc0b448f1a9a1b93ce467))
(br 192
(br 119
(pk 7 26 0x4e140b46053b72b984e372988ebb3890bd214b3cf9c706f7ff67bc39c437036633f39959c6d1e8537a667af4fa252e27ab23d8a3be7c124faf60df1d848f8b2141344e407cfc31c5de55c78cf3e0797216bd2c9caf63b5db141f3b9648fa1e592ee7ed1c0f4daecd36a67bfce5eaefebe996a775ec4f946142439c5c3c07f98773e9d8d3defb)
(pk 9 34 0x16ad0f04f4e51d3427e29ba1af6c514aeeab458fafe1bfc9b935b7f0f46c35478e7defab99c6dc96b566c54d2989c389f077a70abb08f6fc72b7a75eeca18a545568b4d5dc3f1e9cef70f8e2cc894618e4a6270e3a1fa9d37e823663fbb2e56b7f05af06645f57b07d1c4c82ad68f5dbaa41a6e908cf79de9ab573d9aec5ad5d789f17428e57b0d8a3b90859cc9f64660e863157bdd17c413a0b33f4d1987c392745aec8311c505970c77b30fc55fd6abb6659d23170f46c72a73bcbabb69bb828274582afe778ee1fe69a941de8af5878dc1cb4adc463a23af613c16f355956e32e69bb31ddc67c59c41efeb5661a3fbd9d1050df3e3e855907bf43f8cc6a6bb5ece2530e3366788e8f53d18b17ffa74a73479afa83772e5457b4781e4f8bf9dd352857dfe0cb9d8d1cec777d5da5c1c3b8f7ba689f20c4ea2f7a0b691a14f737d9a07cfaf6970d61e3ac5120725349c5739a24752ef333834146366bb05694bd9435d6d7b6a5449efb))
(pk 8 29 0x4653236be4bb7f66cd89f2587cf9c62b05104fd8cecc5b53097b4bac692b631cbe4952e82342fbb20d3904cd766782f98c52b12c17bd670ad7452b96963223158cad054e9e26815bc3438f55e4d2f118760ef75adc434ef06b883ae5a3f5a3c881ba3dbf67c443e918a19765a9757f53aeda534de1c476fd98449c734411bf8ac9efb19ca2073476f1bd0b1481fe4ab8237dd929ce07b3e512f19ed4b5c5258e73a4d0eb79c8732e159fa362224e233a3199c5a3e346c372e8990e95a57cd38329938e138c7b3e3a6157b15565615b9c667203cd1209517cb781dcdb7b153c9a6713d34dfec52f4de375aa23ae51ee24d3389f3728e3b03b3158ef6b77))))))
(br 97
(br 177
(pk 8 27 0x61e14edd273a68e9878712ced5602c5cb5d96beb7991f9d9ca386a9af729a2cfb539a42d232987d57965732f889cdf94779a9d37c5473657a5e5953958957b53a6a1856144ef7bf84422725f45e33dc5cec93a3602430e41bcc23355e2fe30db4e1df6aefe9962773d9f016419ee4a2764a6fb76186e2bb503a796a0e27552d65c6296ff6a68c4fa5a7397a5c0ddee569745ae62aa725fe956f9ed298505fdacfa5ce74d824b837ed45a0aedf3a410d90e753cdb5430a5bf5d9f3af6dd0faad62f794d65f43891a49c8a8daadef64abc15f2b54aabaaed7a3a2b4b86e3b8f1cf0f3ab96ba30f8b5ee19f5225d1d0cb5c59a3dfc57ac196b653cee617beced310f3da9d906f7b4a3c4ec92a8d)
(br 124
(pk 5 23 0x4ba790b1e446b5aec74ac1a525a0b3e2d437bbcd4ed22f590d7d219109)
(br 182
(br 151
(pk 8 32 0x23c5ddfceb557753a52b9148d9780b5595f1ecd6b13ec929df617ff766d295f563a27da56b3bc447727a4d9723e314b39ce2394d5cc3557ac51eb95f1f68f03cbe1dbbe11297ce727b2446af5da3d04775e850dc518dd8799aae5f4c961dfc5f22ac52fe58bc27c8e821df3e73b0da8f9695be45c2341ca56482da4fb56a5eeb5b9ecff58ab660a2381ed4a361ab58c454e77b9f72e036e3965a0162ea16265a1e0db9e8dae58792c2bb28bc96dd7588feebd55b26c9e2a5a3853a5a68c183be4bcaee8295a51b5cc9e02d6f836cda9168ce0ded6240bc8aeda919e7d2def22a0abd732f2b581e67c9c7739c370dafb19cd188a8ea3c35d62df3)
(pk 8 30 0x208957b538136573bc89f2c93bc5a0e417cbcdbb0c9c3b8f3c2ed43a2f27c650f1b72c28547c22659d7bc3e5f2b0eb24687665eb3acb5311553adf1d05c2194acc2b59a24ab66bd842b104d76df9140f1b4561a4b0e0697e1478472c56dc26211390add6c6c28d9d053aed49e619715023b35db0b2b521f055580b2798c9f8795e37118362597168ce4e179ce75a86adf2b4d2f03c541ccc4e28c64475920a66a8d86e312ebac63eb3b2befe2d5d985a39581cb5b39be55c78942dfcafe253b08a9d567395b361f6497f0a2d478cf964d1d1207d9828ec24a812b5913ec374fbb87d83ddccdd60515998938c788e33399774f0d32c9d0cbbc11ef976a33f34be9))
(br 116
(pk 4 8 0xc293694ccfb0d04f922432717668761b)
(br 153
(pk 6 19 0x95d6759d8edd53414e768e245fc4f11346e3ba0c5f239f49bd656778241f144d0a44bfd78fbc671315288c0f095db319c789a953f7435)
(br 197
(pk 8 30 0xcddaeb6113bcd8c0bd8a39aad64ed8dc50fac76e1bf90d984456875e67f0f11ed589065319dc4d1de634661aa2fd90dc05561787f18441e1877312ed373a0c7b7083546bb1194d56d322a5c4376120dde6295a51060ec5fd7da1441bdd9f1794c3ef7829879dd5f6a7ccabe3ceb5aa193972861f11bac6703d6a2f0dc5db118e9009aec0fb966a73cceeab2999a8ace70dcfb1d4f34be48d979dacc540f174e94f5653431589dd)
(pk 9 32 0x2f7d5cf085ecd5e0e7d2741110bd87b402c7734af4d398cc7749b0ee1cf857a86463709fcc0563bebfa0e3b85c4c224732b928148a182b7cace2af786aec150c1c94471ccbc77142b73857a4fac5af048ee0f06c785ecc225db3f302b09c8231d8b61f2f5d8e607a9c54090cccd21ff9273eaed3cc21da9cac26d45cbdc7328e09aeac22f9dc28bee23986ad443c0a765e17f9838cebb2d414c225c7e45d2396b79aadee9a17917095d5ecfaf5f4ce41217afe90297cc295f661778363c690aaf11c731ca36f37d1d075ac374792a783ef958aad5ebb66538e790b0b6a4fda69007bb74808266d2193e0a3a2b84ff3a794ec23b1e61bb126c36d42d87ceceb690f93c6e20d6a8ad6a24a767743e70dfa07843fa2766c532906b589c1fb7c32c3f3667de273d06a7b904e948e1d6cbc0f9f2cbfe69ce7f677478360a2b0efd67d8fa8784ec58b14260f1de9dfc88391162aea2a3ec1e7bafb30d3481e1f67dc4830e55e07f313b282c31d876fa7d764c2ebb50e61dc8adf2514e3bd9c3c1b0ef9f433ec5673827b59a9e01fd637dd3e8d4fa671e7f534ee3)))))))
(br 102
(pk 9 32 0x2566dd128699f68949d161d86d10bd2b46c62745fbda51e174556b2dfdd1194c69a4c4c9223aeb57928a98610ee6c8ec4ebb5eda44633ed168f7470f50c28bc1405b25bf1e5ee5706d17bfb505168f63690dc4e6f29b479a319991479efa23d16877da25eb1382dfc5139bb815b2ed785a6aed98fec72cdba9a23a2d22705b134b251eaffa330bca9ce2d57a3cbf93b1ac86ef7059728ccd7f1d79be994d1b5dcef11ba337537c6de8630c0ded53aeef71482b189d462c86f7a6cf7056b51eb5947924a76055dc2eb5ac61b9c8f3be9a36766f7b8394d62bfcd21af51bfa97c225458edf55e0aeb3741d0592baabc6d631e4745e864b392b3e58ccf015fcef3e405720ec9258bccc1359d622961637bda57b138722dafeb1ed8b054e68be972dfac6c8afbf8bda5857b3795a1e5944bd2758a2d46bd8a56e8f2ff2e9e02252f916d35a4ab7ebde594df43562316a5775db475505f39319f3da023b96fa68694bd88c9c221de59e8aa02b7072939c3ba2fa12d91d7699662294df7d9728eec06cb4771e29a78259b96d2295da1be93cada95e89fa3876535ec5e272b8c5922b6a50dcf378dd7)
(br 115
(pk 8 21 0x5cb08392d16fad687d5eb712b375a68deeb5d88eab6292c947b77591533f95bda8c522dbc7a4b75958883999785eb90465eb5bfce0710ff97d11c79650297d4dbde2f016abc9b35af925334d5ac63f4fb42b5acb92e42b78ab5dad7d4316abccc335f2587039c888683d3eb59d1c7781ed537cb7ed43578bcd1cce31115acfa6cdd74416b64a3c92d6b6143b937baa10f0f4c473791b289aca176fe39acad40f66ccf2b7ef6bac4be859b697bac67165ffcf6b56e1f64d88c05bafe442c6fa45aabdd68bc57f699efa862f75d111c6218a9df57303c4728db8bd98cc89772b129ad9f4cbbcd3380b7f258d6cae4a22b2d6a98edaf1bf1)
(pk 9 33 0xbff138f6beadce24e7cdd8ebe2535b89eca89f748634d9298c9423ed0f97865faa2ac1adf46d16312e6ebedaf0efe28f5ccca44e2cdcd6617b469acce4bfad6c2ada4d544725109ecd78f40ff18f314eb25b2444f9dab9b14ef59631993b3e21e22a256c548f51e27d5f6a1d6f481b6b37470e42987968725611bac53687978f4728b7ca8ad673b0abc94ec7100f07e22a4ca23aeeb1d23e9eb7ac2f315d91f64b98c51f6aa8cdee78e599ce3d158ec3622c31e28b73f471e7336475d6d5f878c3c6b8d92d594ed4ad69a39c8a930b084b5c9b1954c80fc7ac71b9a3069199f28b1438e6ad98bb342892df32af1794f8addd6c566231dcca3fc721b16828afde2d60d6ed75bd64a671de3fcf87adf16fb2aec9afd3628a93179e4aeb578896fbbca25be35f58a4b7acc3b8f194ac4c8b425668f18ab689f6975829cad633c30f3bb51e253385b47a9a37)))))))
(br 170
(br 185
(br 164
(pk 8 24 0x7d76b75447330b1ae8bb4eeb6d876718b2271f3075bd36185dc72d14fc4fe1d9ac5dbd8a20f375cfa022a7d3f6b8b5057ba13eaf87ea128477016db1e0cb8767be18f1babe5663ae4233fb524dcef5ed045aed4bc592ede2b508a15d1dfa7bc32fa78d726d135ce91610aaeae45da102e045fbb83d7990eb77266443c7dfe7e1be2a57a6172b71796613b444f33a86738a81ee26b9f8ac73418b21a29db21175afba22e9c2e150201fa75af904d6a103)
(br 151
(pk 8 28 0x5111458a99688e4313b39c94462d088c46b228f47455210df77977f735ee645ea433f9e387bd6115189faf1e25a2cb297f88dbcb38951e46dd3be6935ae7e039a32b62da522cfd211ad1b3ab522716af4908e71e77a8819ae1cdd26ae88c6d484762a0df3f1bcee11f997a06eb47e102ee69cf593c1cecde0333c3bc22f45dec25156be3a6838fcddc3a4aa0799a71e48a46b98b1cdd832eab6847e16665c4a65a584ef7836da2abdaf72c1169485a904ccf072aeb8769e3f97)
(pk 9 31 0x5d09d2ff2f92c6b69484033d8622702639c839229e55658efa1060dde392435b4bf84c75bc79ba172ed143dd38715fc23a67e71d4560c1afa3c06338b401e14d774c3b6169563955961f80d08ddc22a6186a23a6761ecbe778ec3ba16da3c5622c719e4211bac7b16d8e9098580b6a5425d3f395405371fa785ff73f3b6dd6d4b48f62a171144602c1dab765dddb92d59b80a420b8e9d9c3d9473ffd0dbf7223c81e256d9d8440665eb19e9e5eb6da4ae0ba3dd60793cf66dd38cf3d5b85b33cfa9a809dea2391ac773cd29e67959c768fc279e395439a12f6f35093b2c2f912ab1d42078ee1be4bfd4e53d14b0fe5ccb147fa7fb225ac9754e2f0df2fa2c7b1be5e098472455397d215ca2c39bde31442eeb0e11837c72548a5f1e4fa176593cb9b383a2c9674fa61a13eaf80b1c77071762c791fc963a0ecba0e8f15b5d91ebff45d03ce8f709f8ef1f91168772533822769e1368789ceb24f1d251d8ea4b6389e77478ef23b645af49639b5a3da420ea119c5a4f1e889c8ad9f56733c233f8738b3063ce5956ee00c9d3725fe3d2e99a93c763115a2cb3dce4de33e6fab6947cc1caa272250d3844bcc73d8fc1acea94cbbdb1a3c563a97d7)))
(br 113
(br 109
(pk 6 28 0x110475c8b6b78f697da937a3ced9728f99350bbaf656b33d211b57f04cd830d75c5251d72078eeb23155a977baee025f3bd1e825a3f8f6352ef76fd)
(br 103
(pk 9 27 0xd75adc504d6af2d49ada23b85b79c7f0e45da3e62febb720af9e36d877f5eea2faa11fd724b1b4ee35826678f2457b8bdae3902097b4cf26afbad3a01b22ebcc3b22be135fa7b0e5eed79708c33b4762f7d12baaed416771ead687842e955acf7310133d6ec6bce5f1fc2d46c796b48846190e5c861febbf46a7e9353d87f9d3b5a96345b75a5675e7d327b87f98f992eae3d662a922b22a93fd05736e98a9b6959c9a9d59be977b8b4bcfcf332a946c6b26a7356ba0aeddb7a12e1af5847782c863add6cd4a1af4ce26a7b19bdd0c5f3da2d85136aa45ff522d7baf6367d26a3ac16ca7ba88477ae23d8ebaa338c75ade2f83cc5be866468f11c9c709db73176d6459353d7b83a7bfd66706ea8ceb5aedaf0c2302fffa7b59d0482457b38f6bddbc22450ebda237bb8809d964cdf65c0b)
(pk 8 27 0x17a4a5966233bd44be3a86c63d808f5b6c27d146eda474b2557b5d03cbb91b18de7b1de047328eb9dbe62f2f8bc9686f28a85a5740f5aa368bb163ded5bb18e8fe61e14b529a8ea3d3bd7f5eb5a6ed08b7e9a46117f92ca8f56717ce8ba2a3fa88d77f0e978166eddd99df7ffab392c758d9b74e719cae3aa3600b6602316f5ecfbd565a2c7f6ba6f9798631b3237476f89db0457189bdd51fc543b6ecbf4577e23337bb405b287b0991e6633bbee8e3ad1ecded74adb4655ad87b5c9476426ba88d6dd1d5c97554ae7670bb8df1151edde3b6bc624a3ae27797cec3bd7dae36af6023c8bc77cc5d137bbaffd22c8b5dbf8de578ef2d66d72547c322c5a6677a880a0b197d0ce488225d3997)))
(br 221
(br 121
(pk 8 36 0x512a8b1e75ed21319dd7504bdd3872ef12b28bbc42279209aca2462d22b481ebb2881116453d1e04377b70ecad99e555ec94046b4179cd144afd3acfc76875f73be8a3c8a82b24d576d276a54b1289575763d7d34848a3cb1bebdc6b6a5b62ab25e28897745e2a45215fd7cb399744057b635fd65356e5f47b6f5c4f255e9676d162f03dc4f62fade843f1a28b8eeae994685b61ab5c9c2f7d590150af6db4dc34ac5be3bdb75e368bc944e32aea3c8f51b25fef391692cf597f579f87f6b1c897e6516dcd0cfb2566dddb186c3)
(pk 8 33 0x1d4a1fdfd058d65e6d76e8fed4a897c050c3a92bbc6b1fc3f9ee58aaf6292e94bdc6b53afe6f05cefbb9ce45853476cdb7684db697da917db672dd0e545e6ab925826b5b745ef36daf66f6a6c8beb31e6d97e4225515cc2df7485baeb79a3cdf0c35f2ca4f067f32e2c13485baf34317b6ccbb737a3d7b7699c895e6d95fa45ae472778dabb99e45b6d7b3bc7274ac12dfc7245f5216e8fe0d8fdb72e12e5a8bb5f5542ef697dd6866dfdd2270751cadc5e3c9794111acea71d0a244ad92ff2efa7d02dba1d4b99cf69d8bc9f8461baa6f691a6bbb47ef311adc7f2ee74edeb37a3ca3bae22b00cbb6cddfad2274f0632e3f138bbe913d1479a56e2bda76f592ca31676eb8357e847b))
(br 176
(br 42
(pk 7 31 0xfaf72bcb266cd788cd4f466b8406f351381e39adc5e551b57a3e682902a23697cfbe63f1a79ed984552c5d19f44387b0c4532779ef8a3c01fd3f06c462ff173c6f603b3827d2b37504ceee53e58e467388da022a33a2825f2581bb231a10bd420e5f3fb5c3f19d950cb9f43f3faa84b53adf75960dbc4aa3c46d7ed)
(br 70
(pk 8 25 0x19bab84fd341c62cb1c8d6570f6a2ed1dc6b2d478552986ee611cf432a4e77465f6eb9375a43331a253f9d5128da10fcce0f6d6baa6b4566fa9dda153ba4b2cdec3d9ac538495ae3f9773ab1b1f92d0895963babc290e153c6a977c21d74c8f3a85a93bd9f13e80c94622f0d496cb6b9583503d047f592fb2d0dae399719bb495651b5ddad6ba8554a2c2a119ddd6b1d4940e72ed034355d03ccf1ed2cfa278633bac0eed1e4beb233e5a3ced0309d545e0119a80b303c670b46bccebed255b92c72820e2f2f950bcc3f4acf718eb9665c33e21a4abb9fcff)
(pk 9 28 0xdd47d12f9f47f86019da13c33ae88b41c7e547f1992ec85afaaa3390faa11e58e798937ab4219e5431a1592f23975eb4be2f7d5591d6dd650eb709647f010713a538a9ccd496ed5086d5dbbdc80cca9b9f15085708753fdd655284cf72cb430dc7ff6b65c973ba563eb0dc8e504be6ed99700c6115eabea3ce2cc57d68f4bded8de341a753aa721d5f56ea706d2b5c53ce377b930bcd282e1b8acf6d707fb36141119722e9de1a2f1ca0a9cb64b072f95c2a21adb5b8bc96a71ac7747a08e566a92ef6d2c9fc3dbeb6d5b92db60e9e511fd5461fb2e09cf77b6b8cc5e8f5fce1be51c1c5dc3da1eeee338b70701868fd1ff5da15a2239c575058e482cb4be37d925d541a96119880fd773d5830399e8438e1a7411e7156bb6c6735cbd2e3f89c2a1d0d2846fa57a9)))
(br 42
(pk 0 0 0x0)
(br 124
(pk 5 11 0x79dae3f8fd4c8d6a1012e82e0a61a87aa3add9)
(br 104
(br 94
(pk 5 13 0x2691ed7d0bcfc7455164d41b9da54d511d4793ce4e7c33289c56db)
(br 239
(pk 8 20 0xee05d6f3544887e6ba7f69349cbfb29ae522783be8a92cde1bb52b287b61fd090f087ebe28d2bb48b2f8a47be6b984b779a11798ecb4ed5712bcf18bce4726e1a22551a85ae291fb093a1b6c3b4f390957c54cf4126abfa88f5dafa3a88b6d462d14f549a1a92cae2d6d8f6d7178ebcc7a4f2b075776ea9d7b418b1c846c97c05cf63d45917e65e2f6945784b2614a54ae1531c361fa43270882d1e91c76adb79db62ec5bfcea7377e97d868967396e8a82e2d4b33c0f22adc797d13a88a72d82ca3657b61ed03)
(pk 9 26 0x1478505650cf3a20e50fce6984e87e8b39c2eeebdc752872551e76e13b6361530c2a373b2ca18893977071ffd26ed934bff9eb9ba6ddddf4ac8b4305c6b16db685fe3fc7496bbb6d7b26a2b1fac9ec5d25a10b4760e62e88e9dbae3f7d26a79ed8ad429e1fea137b5c44550faa7995d7723c6e3d88ccf14af62a6f79ac8bd28cf47c32b97f9a2bdd6c890c9c5ab773cec8fc72bd89f08bb8b5fcac86594bb66d90efe76176561fd35c272a2e99b5d64a50f4d5d6c88edb69b8cb85ad1cd129b6eb5d214b1527914cf5d9d4f32d026c4ebadb0add05af68f1e5642da2fbda0603bf3ed05fe65a86c6db393cefe4379a7aee3353a1d1054969469f79c46d448a5f1edef47842f93d9fd3b7aa2fbe9bc21a1309597201411d896745e1df3638b30aee574150b5d7c541ef0d92c9ce3a9ac2722a9bf86e2a8f592d08b3af9aad1ea0b5d6cbcb0a3d6fda61e4e169949abb5b69a6fa2578566b6c76c3f4332d4d7d8606007dac6b2bba18ea5010bff540c9d4dbe8c47af71bf09da768f2a9ed4a0bb75b68a4beaf47b1b0aee3d9847a6611ccdf3b4b47ae785bf54227a31174e564f3ff0b)))
(br 248
(pk 8 34 0xaae5e6a76b84843cecc8b0a84341bcbb89bdda54667f0cfb6d719913eed94d2ee2c25e10d58c74de76d0ddc45a854c8a55e862ed4cd91d6db6dd0d6f0d9cb9cb167011db2d8460c8ba12f8bc137541753227630d47f151cdba9bdfc658b395c9de0b88e90b6d5dd42c3dae2bd94e056eaf5fcc2552c2eeee96222f3a019a76c12fb2c230ced9712f7f2b2efb61a8ba4e1d6d89d76b733c354ea13f8728b28edb2fa85e7ae4624274135ed6e3fb18bc56311e86ae472d71511138be396630f56195b4d30c5977332b7ba7b)
(pk 8 23 0xdd0222594b22fcc2705d7f17aed16ba2377f3a25ca4be7994d6eaef5c6636f689accbecf22ef39352f8397b18f4bfcb89d4217efecc038422d71c86a5984cd4fe613b0ad6034d458bc1dae33ee9e6dd6bf6844f7b286d7bbf063ce2ece056ca08092c88549c569736ce41ddac2617f74211b93b7cd64276838e8752cc24b2e838ef836d8f0796444b2b78cc27922d9a426fbb85aa74bbed8b4d1cc02be176ee2f3901bddf08ea2f7b9d84608963be625c30d2f392de7ae37bb684c2232e76b0950e517b676a093918550c441cef6d8cebba845a1a7f046064b1517b5d8dba310067fc58070c7f0d798ac1c4e7b)))))))))
(br 178
(br 151
(pk 7 31 0xb906ca65b6a9f48b610f8b04d6aa43c43dd887e5a65b319dbf1c88c4434e2672e6ffac9e22c28bf1c3d8191e2775a6bc2d8e27d6f4216c0beeb59d8e943ae0cd856b0b696b15dd2d763b24134b8ec56c87bbb)
(pk 9 33 0x5e665f2c65db679e12aaf10c52043536ec4e42a1c5f6119d8e3f07eb03a6292f04d625325447db43b9389e6d25d4717748cf10984445e961e7850c730d6d89cccb6af638b49e0e0c494b66f4cb91087fd5168ce1fe9e0e0da3cc227db3081b1f495b3d87e2425e728651d4e16f492c9e272f876c6cb27910a11c2f108aceab0ae54d93d8e5b58a5c131db2453bf0885e0fc44fa8c151e33928f4024e9738ed89554023d2d08f58013fe18aa5d72223d6d83bcc5aa3754946886315acbc5495b682c63b1eac55eb90519c5a3b8e7f31db7761386dd2108f52e3fac68408eeae3639f3efc54a38384e73ae070ae39c2bdd6b13e3fd4e4a8fd716cec6d35cfe45af90684823428f2c39381fcc5d7153a08196e238e4583b6c0f1b496f32988a9d9917842db7e22bb166f17e199a8f2398ba8a61f3785b2c942b4134bb6ca6a71ad21690563b6d3322e09782eeb91138397ccc05c4adb0e31b6963f998c444be02234bdc8358763112b7f))
(br 202
(br 161
(pk 7 23 0xea6f39c5a9a0575a09deb15ad7add46c9c340d8f763d37bcccb2f4d6dbdcbbdccd24ea72ee0602914f0966384c3420ba146b11692a4dc733c99e1aedd4e4dcbc36afe4f270209eec5fe30e38689d7356cbb59ccd45ebf93d42d6c10e7012fbdec7432e92cef79e16da0862449e7be205550d35fad66ed)
(br 145
(pk 7 29 0x428b7bda41b03dbf4ba3603298b4e747baacb6ba1a85b64f286ee6787a7576c7e432f2f8687ea323cbc3f5f06c370fd17cf632a9d2c4dbb812d6cb756082eb6daf16eaa3ca6756c4cb4a1b7f2fa1910145e4f01844352bde3ecd2559c0f1ef58a3031f836ea96fae03d3c5b2997ebcdbd49bfb1bf85f0c723d9d)
(pk 9 35 0xfa1793b5b8bfda341b4780c3b47a44edeec7eb12d78fe25bb8769a5fe2d3d4217b32eeed5de130aeeed17b7e4f6be92edbf7d272a97f614d5bb493d5e5089f5c1b9fc031663f69da94335f57b089cc42f5597037a532828a86ed1cd1f5caadd168459a36c72f7bda43b33059706fb49b7232de857cc4d2f3a4f013903d9c8845a6f1539c35aefa615a3fb6d42292fe1c9ce2d4dc96bd658e62bda572eadcbcbdde65edb37708de9d78840410ddc2d292ef167d3f85dbb97f0a4dfad7257987397f69967244ec658845f2f04c447f5c9778b2fefa4f53b6dae3daf2ffe667c435b5d73ef0777f1fc6bf6e5916047edb3ed085f865c0508788e4af66ed1bfed0d14a852bac9e8d0cc27d01b2d8618a496a75baee1fd7ccb30b1d35fce77b8f5b6098a454baf32f21969e6bf8b4135e938cd57fdf81781c305c9609bcf5c1ceaf6da36d4aeadf97cedfd280792d7f6bb2f897e847d436159f88fe509f86cb8e4aa0b6a10bf08e8c534c2358e94c37a09add7f2ab2fb7aa28c34659dcbbcdb666ed37ec2c0a3be2b1bfb52d26fc8780abfd55dc37e5fda3ddd8149cf3863914c1)))
(br 210
(br 74
(pk 9 27 0x1b6512ee3f10d089698e7271bb31fdcc72fcb9779a374cbdb5db12c9f8dec7517d6daec34fe38e38fe3671f30aad62d52991cb19d2e391387f3f86027c5450c2eb1857d5d83ac8ee54279763adcf31a1fe946d771776c2195fa9ab3b2c1d775328b19ce10a7858d7f13a51bcba9f5deed59d23ce889c29457c5fb3936ee6da58bf5fc4076fc67dc71df08e4273a8edc294445a339ec28edaec3808ea3a4d5a5da3f32be8689d2eaa36f08e4671d5fc443494a64ac2b13add7f511ebb5345a223f92f58a657b6e19f4f6f736d2d6e2880c32225d398ce88744b43dbbcfa7e63ee1ed30ddced4a328efb7dee1a3f0a4a6e8c331dacae1ef49965aeb3fb151d4b644b693bd961ac211dd1d2b01786e37f030ba4e4b09efedfaec522b0e6dc5d5ff48cd49759c62718bac95e6a4b075d4a9c6c47d3bfc6cd21f93f698ced8daed7f15ddce23100eeec9b758b51ba259236aa7fa1)
(pk 8 24 0x1642248439ef29785d16fcbe758ff76759d8e8777f09e5c56115ba50fe17ac398fe7fbdeb5452909446f8c47e039feee1390f09f23843efe0fede74253a1afa97713359c55640bd15dee839d1508f290afe2b1d25e992894428eae2b38a8ffe615515d09cc3c5ef333d8842a66a15fc5236d21f788ebb1ed7fa3622f495cf19c8a5f0e6fc034a27c2b6c8ce5d963b5dc7ada43ee538ce2313309aac9b0e7bb26c9e8f6d8fd865cc9b6fbf88e2993f9c6eeeb3dcecbb9cc3bf31beecc9b00facbe4f0d03d09c70959d64a66e23be30c4292e6aa407d6bbabc35623a9d99873bb02b7d18b))
(pk 9 28 0x72af1e56e36a513a36cdf5ae4f509ae1fc94756e914741285d745d5323b162f6bfbd761cbb716a55ec9b382f3f5dc7f6d93e6b9d6cf7c840fca8a662c72dd79e130ed8893c312d64d85035e12e99217e21ad49de8f1d5343f3957a08b49e276b8fe7b0447e0af315484bdef5ac672ba85777d31adb6b6d7feb1c62ce7854f10be584b156b868da2719d7733ed485b6db596bfefc0a19eba0ba6fef1d11dae3f3097929488fb702acce43a9c9eccf7b92c4efab3e11ac5fe22d2f14b6d964f508535e50ee84eed1ec96e2afd73527f0725e1cbd6587f3fbe233fbc9ec205f75423132c9f052e9423b40da3a42311e86abc8eb8067ba364658a86914aebfa84bc8d6bb27abfb44e33fac26bd919ee99367f9735c6b9f8e64b2f2f7070be72bb14aca52f46cedaf09f055783aee889bb7e974f759fcf7c2279f44fbac8b0eda84224d55159f74bfddcdf9bf2f59d771157f8f24b3257abbbe85ca2525deecbf9d28d79eb61d84ed6de6a05a15d3cc725dd130f834bacf167603ebbde610d0ef5c95efdfa85f4fa3a759787426d74842e3ac2f7675db8a5647b2b)))))))
(br 170
(br 102
(br 153
(br 132
(pk 8 29 0xcb5e5d8055e6e8be05e90534ab639eb6b7f1638ef8504d36b17fbe30dda50c2bf76a6deaa22283642bf1932d651fa0ba2da9229685bd64592ae6bd390b53c3081416f77f18963c75158c63d11baadb0b6c849451aad4acaaf08fc44b7a738966e11d51e17fb936897c23fd168948b6d04adb78ea928355940f1c9157256dfdb6c5a82cb6931a5de65248cabe567b856adb758cef1d47283ad22612dde114b74750cbad2219498b47b16197ad1e93711691645ad7b9df730ad05f53c7bd7b6c9473df03)
(br 137
(pk 7 26 0xafef838e954058ae55fa0478d974881f6f2c8f0227e91541d4e9b80a3e84aa4372a9de7a0dd425f5da53308beb6c047db3b6d6e495d93ed224aa8aa145a334ff72378e2f68b48eb5b5e2f1880b307e44a29e22cd6a4bad24f977ea339ce65c78794d4491117f7df4e34255285a4b51633111d6595516f559db05143c528b591c76f)
(br 124
(pk 5 16 0x29d3a081e678c475478091be9de27c1465660e3d)
(br 172
(pk 9 34 0xd267b18c6847701924d2ed615751a4c2f651bfa56a8f2398289f3bfc92c632a2c4fad63c8e694d22db3d318828e604c3d6690e561fabb5aa25d11319dbb49e478f414ef18ad671c2c676a3d28f5d2fa0999e0ec2a29201edd088bed04c775ac4732a3ca2924f1252892aeb3b188b6cea1acaf23967eda304a564533d7aa359f09a7b47a15afec92db19c449ea25181b190f1b85b51bb38e38a732a4e68ec058e0ad4e5d1e496b21d3494df4869e95db1cba785f1ef80335df3bad6bd28c0cef9da8e13be1781b5424f7d9e1ac49611693f4873be5d591db1d6763538ea575dad6db4a03cd27b1f5a23f94ae4b178fcd3858ea314787be03ed0c78fad2501918d998bbc22f16c92ed3becc0f188bba2ed012eeb4021477d9a8ab825ef812b3bfb624be9df2f07188ea4fd251f58ce19f1fdc0e0207017b88d101e065099f680617f6c59db5b449eb00e3ce214faf733478cc89245f8e5d83be82af8cc0b165f34de74a01924ac0e11d5b788afed0d99b2b4797d8c5b34d138d90d6b2d25f228299e0d81ebf82e8ba70366551fa5d8adc5242b22847a546022f5138f6a6f80529ca9aa061fbb7ac4a33842df56f)
(br 106
(pk 0 0 0x0)
(br 182
(br 116
(pk 8 27 0x8d94f847a1596d456f95c6f99e2d1e55e2394ce545509ad2b08e743f338059dbad08d52769296e3611987959b6f0da3585097360a7315b76a08c47e570e99cf4a70cfef27671cb8d42ba0730e4a729a221ce0ed8a75b95b413357299e2394c793b4e916ce5d2ce06a1378adb64f844e367c73b4d6b7b309b8df14a294c731ca73b659c8e117b49f1e81bf85b6238c68403612b1bf1c3a0dcac89ad16b316753c659fdcbf132ce2e91c5d3f009cc3ff700c0be6ade2880fb6858f7f236a31da9c1d670dc5a616f3329c88dfee1dc6c719)
(pk 8 28 0x942dd77dac63a25c714867fb5521d655d37f8e68f1959eb443ca1019688e6b41be2da8f093c446e16a86f4af2576ddb8d6d11f6a9c0f2b68738b3647047c6bd3c208f8dfc51ed3a97cb78f1691311c6b632faef1c7694d2b1cbc76e3b1839dea72fa3ca70466419ad3308e8c89acaa6c0f0c95b4176f58ab709db344bfd98b40341ada71238651e31a104d572e1e22d89f47bacfc0a633a9e6399dbc2681abcef3945f5695dee3d44c623fc20a39838e93cac63f763c99ad3ac5b9a4a33c0c3511d8d047ea1479d83bcadbcba9a0a368f4967393ca3a36c702e76338cc3bdc0f038ac77842b2215b9a8bc67047293db))
(pk 7 28 0xcb37976685fefec4fbe640ff2c17c2610237c9aaf51c7d9a73dcc133edcf1638efa23ee9db4176ad66580106ae1ab40f34c73e28267a9b5b8ad6b18a5997ea2d0ed3cc251cb3ecd259289f6eb2c665b3c4f82921dc78ce1451b1cc966f4923414dd8d1e77bb5b6067d1848d3753f11f897da8f1693c62f5662ad008e5a7d2a23bc28ac8f09db731cc0631333907)))))))
(br 155
(br 176
(pk 9 36 0x2857d35256f4dc4619129cdca079539c4a564d8d867d48cbc526eb2681937367166a15a2659e92e5f15a4c734dc7ab28d9de05997df0ba4d40d2f0c154dddf46d4721d1db056032a7a9f99a8dca21695b8a5d3ccb1f9cd7dc712aed6a4059bdd68de39568be2b342ade14914ac3d9b88c735078577f38944b43ca7a93f6c878e63f7dda25639159b1adb6ef82ea115a1c6ce50300c0ba7bbe0195a3ae3bef73bcf59ae239a849a955eff33c078194337c3235b6d451b59c2179dee0351555cd42549beba7df00ca6735fa3f46d7bfdc436e6c5f079efb666a43f55927b30173686438a20305ca3423063f5d03c5de52f2514365174d666caca1d713f1c1fcdd43844fb250acb5d05a89bfd42a1f74661ee5598cc6a778cfeb7a26ce71e86f4d1eb94ae2de273ae6ecd4a69f929eecf2c8debb078aad67399e17d359a4b846f5ded8ea08cad99e4ab3769a0d709466e6b9354526f722a73539c0ce52b1bd84c27e2b0ef53d8f7af19a86b0ef75f33c7a2bb2d728dc37d592e5ce2d0fcce39f6d425ca1a794207a6ed711a1914556b1dd45b62d49ea42d3ea6d0831869e2ff7c5f933527e430eaa2f9986fae405bdc8afa778eb8e7f)
(br 151
(pk 9 28 0x1b7bfb6b5df1db2c46c70ae380ec88d7300ccf6596a363bdceeb19d9b3355acc7f71da69658e73abddf3d2ed3e8bd4578b639b5ca8f4624aa7d7333566d1b7a93d544a3b0e2c818ff095ed70183b08fdca73bad1455822bcab2c756396794e746c5a0e0f145eaf72a80d763061b9577c763cb080667d6cd93c2a1d2c824d614a0e15a2af12d2ff1bd6e471345a0b8daa76a598f5969b9156b257a93e0af292d9236b227cb234f880d4e2d66a7d341ef61d7d6c11abd987e750dd6e0e1926b0a5017e553d9cd87fae59c70dfea03516107eb0f42d02fc57b3eea4c7899469c3592d6417539169f13e6b326e10726aa8cf05d0866e2595da36b744f9432613f2519c7f8c5bc2ab7612e91b2e8937cf19c37a12da4c1b8e7dd36f14cff65719fbe38bbe315d1d80d8514a13888adccf01a8e8ae467251f8c5267530a8f594477fa7ae65728d950e38bc114ba7285add71987dd)
(br 161
(pk 9 29 0xc6bb19869d797f1961bbcaf9a3d39c9f6b9b7730ca4c2deb40c03cb2282126b2c1fc559c15be738d73a8193e16d17cef4dd5b4e765b795f73e2485975499b14d9decdbd731ef7c3bf79cef1e766317b8f4b46729cfaef25ad5bb14ac8e99e9b8397c355386573af188b5b6d74f00ddf49ab82aaf22f719c9e452e847be15aa4cb312b864ec18896ca32f15e710f183086bc1c670cd082d1be841ebdfdbbe3f93d261764f2c2b0db657eb8de32aa00d98626f498f535eaf713add66eccf074dcfa37818078c774d1e99e315186e546fb990cec4d030cd094267284dd31bbc46cd3c039566aa24c380c79f5c499500f5cd72f917d2599e58ef5e95f87baa77c06d333cafa349bd46f311955d568065f9a3063d3df2801711819531d3838e97daf058ee451ae42bb26b79f53c336f02c3b33f5811dd9e489a8e35864c3ca388b8915646b2a46cb41708dfc67ba5d9d4f733844ec2bae1dfba9ea1c70f69ae277e1)
(br 171
(pk 7 33 0x2dc9bb781e9b8a446a3e512e423a97dad77dea26ede5f0e2b94cf5aad02f6b19938c4ef9e95fb603e687e4f984c2077612c0d9e6b99e94f64f1d87383c27d14fe13ec79603c06aa3949e5fd70194dd656c7)
(pk 9 27 0x2093e3dbdccf39d372b8adae551ddb8a7cb508ad8c2a062859d785775df00cf6d79a37bebdc9ec6571550e38a16be5867c5fd8ad7a933294c3503d2129ca9ad279bf5c5e72c0c2dd9115357c034b0656f6b4cd49ab30b6bfb7bb1d34f66e97d8fdf17cb72ac64b6eb5ddf9bf281ed9baedcb727a6ec7ca5f6a4394f85f4d66933bc561effeb7f6db17c3db9ca76c70a988ce0728d547633a422b6363f7c183822a070a1e2f018aeb91b3cee55963cb32cfd2850ded78359a1e71146d26aabb228ec7eeb6dfa87796d96bb2b90593532bbd9b6b818f6de2d19c22aa5f1d8c45f9a970f6943796d96c6d75ccae551d86526974d2ff7c6feb7b8393c14705d65bcd34985b40df5345a4f00f182d4555027cb657d6c4507b1bf8cab9b1472f0df05f59297c1caecc9a7f0b71e184dd2dad0bfcaf07be647f9357d26e11d775e73ee8bd646f4adb15e3d8354351fe143d2c2ff03d7339ca8cdd78bce7a314d64e766df45edbbf896c7d6060e097d60656c750e1)))))
(br 161
(br 120
(pk 9 24 0xeb1d672e7af45af55087a3bbce8c8b13a7c1627fb838978482f8be9f46bdcaef56d8f219fad043414b60d3a847a308f549371c80f5c82fb4417ba2b7616d2c885fc8faef35930672a3250989ba8b22c56e63ce2d63b898f087342111383b1c105be51e6471d42311a1371ab645508eb7f9d619908391a960e456a3c775c04e0b358ae1edccc71a67044458deeae66ff1d5d6191ac14cf4854e0d2a0875fb4c20cc84359149bacebfee8c2b82c85d561639bfde0dd689aedbb54eb4273cf954e3a0abb1acdb5e91712ec6784c0987768eeb9e6fa2f3b657a1955e761368472f4d723aec1a6b4d50642608edf1b5479c988b8dc84435aec2966d9b66e8dbd71258261ac14a91aac2ba2d94e715c9ba32b392c7413931122e6c43f9923cff024d35c2b36dd6147d53df3be6b8a9af8c8b5e40b6e3ca1b36442a045e71c0e8a49fd28fb48dd087203872c77c4fb9d780a9c7455f51ea16d839df01e27f)
(br 105
(br 139
(pk 8 20 0xe7299b72b5ebc9acf7be58b675af5549a3dea69bdcae9acc16d9dd8aa77f9de5a333955626c2bb337a3fbe4d2edde14676f1386e0a5e4e76f1d5675e8f39ceef498cda60cade0a54d345aabbe6de59679a2eee7ee1d6f39df7bc781889b4db7d1b33dee4b4589c7f1a334f0a91d5548efb78d415cc2b767395c2a1abb16dde25c6c89bbf91366f33b6d1e0d8b19ee88d8dd7c7066cadb03eb)
(pk 9 31 0x63e5ff4db2bdf95fe76100ee673875315ac3a80773db30d522bc751e47fa4fe9f71dde11b7462f705cd34f1bd5c6f2d0aec75fd84653db36379774bdd73fab7c17be18a58ce394a89f24c37dca3318aebfbff1c9e2ec6c963437f993c058c2879deef95d73059a15bdd0647bc6b38abac386dfd0116a6b0ae80f2c0d2ef97eaa95ec7188b5732fa08ce4f2abfb4d8b3e9fcfb1e0d32a065dc98bf858e8d95c621a738069601d520df35ad1e1bfadb63cee2fec4fa4c62c78b22c7b0e7d13ecdb482f7c8f9a1533cb19ce513edb553e999fc1abb7d1fc674d2a82bad7377d3ce9d6c72f8ce9ad2e5358543799bd6d731acad9540406546a36e519c9e2d1fd1f640d551543b1f5c0ea65036a4de155dde9efea3fa2d99a47501cdf389edfe7069682baceb9a18d51a6263c2019371b5491b779261583b63e8d715719cfa34b3dd383188feaa53c6f8f27))
(br 100
(br 113
(pk 8 26 0xdeed18c59b06d2efae9cc846ad063dbae086c8626786bca3366a3349ab68b41739cbc92d7317469535ca40522ef19aef6c1abe0d3be55ae74768eaeae6931cd4f9e847cc2a453d91bc215169da9ef301fa0d121d6b4afebb2a0457537c6f981a5ba7cf38d8758b08bb5bc2b6437953a33db3ccdf96c256def8f3faedb98171b5bdd0ac58a564be3ac2398756f572e677de66f573dbbfc121615d2d8f2bf9566d3736c45375fc7956c3b1601bb36c34cddf5cc05163db0ee84597ae15b38c2a036ab55b537c672bf68b4775e75d6311a9f056d82acc675cc1b66fe8e6d7a1)
(br 121
(pk 8 23 0xef99535da8d855f45d3fc2dc58ebbe8db3634cf6ccfb730eba456d8f2cf71ec3d8ebb677c9cbeb7d355c2f904ead4bb5730debce7754aecb6db78459d5cacc68d745c989dda4f3797c29ca0add45b2c7a07dc556f8e8f2ef9bdf54d99e2d39d6ebce2727a09df155972da659d5076c7a37a8c05856cefed163cebce3a69b32cb5cb7cb27bbebce5dc6440aada2951a36cdafeb386b199e12bcd314b94be652bdbd79c5fd21a1bbaa7395c7a9a41db0565ae6d7a1)
(br 109
(pk 6 20 0x21c7ca72d3acaecbe633a3ce2e93e2202133c9f34e2fb48b1748c96c63a3da8ce4c6bcfdf0ea6277c623fc7b34dda66cefd799426fd2cc15aedb)
(pk 9 29 0x5cc8b15e549aa36b39154ed71d27c1ca7c53cad3b60215ed0e50dcd4df26a3bb2c525fa11de4e3d90424f37163f88d783f93f4e508129fe88a6d6ddfdd3751602be229427f6ee93b4de226ebdd46d3f4623a3fdd83fb4e6c7564be070176b481e8452452f9e4396967937cc6a228af316f06c5b6b57adb61e2934cf63799e509463ca2cadaeb3d30d7e60e7517f1aca36f0d67579a9e76732e845b1749ced1a8e874462cf3cf4d764f84ffb8170f5e3d950a88a2b4607a10f3da519eff116cd5188bea1fa229d3e8add9f5647bfd9e7d18a6efed6707dde50aaf5ee7bb3cf3a0ee80b95f587a9c3534db64d5658522e9d54e54cd875194617177f684cdcdc0b9d28cf6728ea58754d3ce0b6292f9e6df079c9f8bc6cce70547917c79e51e75e753bcc3afd0ae937439a4eb30ac98cda56ea77d3f87542a349a6fc59ad22eab5caedb1a50a2dae5b9d538b5ee0eefab680bb450fd1dc1d6445e63aefa8cf4bebb1ece713850f6ed26bcc6fadaefbb5eb6541df46d34af81eddfeef77dba6c199ea366c7a04bb290a8d5089a9bd9b1e1))))
(br 119
(pk 3 5 0x62551b331b47b)
(br 85
(pk 9 29 0x6e9dccf1d4f97c6d077c739abad539eb37c7f1efeaad1e81ebc57865678e1a8fe4ffab9f7c638db7cefd186537b522acc0c20d0fd45bcdee57638aae7d6339d6725093c29545d01e5acb5c311bcaa77cd7555cd9e792b869dfedd0936ccf39ef261e7a30a8183ce3a2e363be7a18e380c298e335566a2b99f58021ef5b1cf34246cc7efa8c7a69a149a9c670dcaf4f17454355ac7ab7c0dd68f0565fded0726fd2bfb36a7d66abdd1b278685566311cd08568c57d09fc6fd7458ef0a2ac99df3d8dd4feb0b6d6b48afa7dbcbcad67d8dadf0dc142b3526f70b716d703270fb4627ddf6633ae6d70a92cbed7555be3bfc2a36126c9f07b9615ae5195fac77b79eff40dfad1eeaa4c7fee819ce4599a78691b1ae49c6c69e71ec62bce5db60c2da2f8547b2c1a3d82b796b59fee391)
(pk 9 32 0x12fb4beb76deedd86a32f941b08d78b60adb3becb333bd4daf39351e86818cce85b77c638e0c71cce542abcecd8ce0ce5b5d8e3ce319d395e7f3beed2735c5eb1c4fee738fb8e341c747a53ecd37be3b71cf3b524d3a84733d21cf59df0d4d51aceb2a7333bf8e4b1d07db0c7ef8446b482b5f77ccc706aaf61e799d01ae665051e78fcf07ef9eba4d2674d0cf49e76a42a5a4ea0f38d56b523ce034d1d4376c3b46eb2a006ca35737585c61e5acd6f6eb9de66fb8ea30afba3d34d7d2693ac82effae07210ceec8d80c6aa722b18e9351383c587dc76e8d75a6816189cfefa3cdfefeccf66c7353e77c0d543307d24daf3f8aa223ae57e7638641443c4a1e33bb0646a82e545d398a6d769f27a62eab672e3055c62abbfc3ad1911eafef526a823bec867f7f33b5ee2a81c6c2aaf3aebcd141be8fa70287044cedb51a6a9cf5550f438ab1e11073bae1dabaabf4e7935691d0a94ff55b37f9959b3ef6f7c3327c3d553fe5c9803bb44ccf05d4ec63a1aa787237abc0c549a98588c5482baccafac76902b6fbe311e8ce8d344e0e453d84f9bcad82e036d8ccb6cba1))))))
(br 163
(br 137
(pk 7 18 0x65c35cc5aa387928e7062732a9b1ee9711720468fd96d23d89e19646a8d1b1f8f5b6af5bf7c869e11b6f02a7595ba3c375eb2e84316928e0782eb71d538b44f8f55edb7ab2fccc733772761547476227931e58287)
(br 132
(pk 9 29 0xbe0d6990598890ea5bd56e3f117dc7dcaf271c6be8cb72d388ef6f95ebc8ea7be90357ddf9305349e921cd9a4fc2716cd758ac69bdc7bb3e25749baa6337d78de627b95c4462d218979a49dd519d7f99df7157bbc1a3cdac66d98ac8a5f7b86a5a177ce6bacbd3f05863cd656f82abcbcbbeb9aef88ad7a1a1bfcdeed2eaa4c755ac570f6c9a2195410d20cddb0116bbe155f198f29302fb6ef8290f36223dc6064326ab601936bd5ce305905d1ad63b866ab3c43259d2b751a689be47027b8abbc2f85c5bc3c6511d54bfb5194cada6ddb786f66a5766d8edb1dd462b818d06b88062ffc615e07c58efecb3a7740163e51dc7e2f856e876bc3f3fbf72b606cddee12bc633c9ba3f01d7adfe575b488d345a310538ed8d4dee38ad3cd24f4ad2bb5ab7d5e3ba8c1534569316fa833c7ba2f1497c757582a4c9edb28e1a88a3cc31587)
(br 172
(pk 8 27 0x614d0515a4c57af51b115d91c2d9ac737f828ac9a2f5cf34ebd6fa6a8cc3b4d5c3df00b0bbaedcef9dfc30cc2679b02705862b0318aefbe2f15119354b8ac146384a7c9f21f5882063f7113e314b8b514bfd3baa19f7ee4bfe396c862b617ef6dd98b6984b7b25f338f1bcc62f93b3478bd6e37edb3616ec8578ab30d5f4def9369c869e3bf3037cc63af9dfb705c5fa76130d95d96794e5932be8dd6cd1ea16502e2a1922855761ac77f69b89f5b8ce451893d747575a5c5a82937ba9de7da3787e9367ea047dd7d723119d1e1a4d3a93c26bcd7c555b033be7fbb45e0af51ebfd9d8cc06af51a5fac22afc7d68be33f30e711141b4385eef519968db5d8601c985db905ca893232b0ac39ca8de3e9)
(br 175
(pk 0 0 0x0)
(br 187
(br 203
(pk 8 26 0x146de050c15ee3c8eee6db44cad9b607d78eff0091f487921819365adc07f689327226cfcc218ad7c8e6279e31c6ec7e3cd08f33be05ea52d696b6ba639bb4de2dd9186c9664d0c46d2a11f808c8062f988767ed23732cca39b485febf8b6b385c238b54b7e6a5d30ba280336d5b59869715bdd8e3beb0670c90bbfdee1a631a83527fcd422cf8c08bfad10d986ea11d8f5961acdc0364dbf531ce2ef8fe18c4aa2350bacb66599e12cdb8030c730d50b88e6a2ff0d749733dd7c27861561b31351b90facdbcb1d8181a81b4b3cb38b917f82e230c8fdf3ab696723acaf5d60177f7ab78c63f0250e99753)
(pk 8 25 0x69768ba6f66ada63cb81b3a9a3bc29a4d833f0c68cc71a6b5df3b14cadd6197adee0614c0c7b8b49f0bfdeb65d66368570c310a14c8ac0fac1a36b1b6c1acdd60b8e198195c625515b4eb427e8475b48da3f4d3f39541619a49c5da166a592994c8eff716cba678a78c061895857d663948de44de97ad95fda9adb018ac8ea3c275a19ddc87e1fe950bcdb63b65a0b3799e435551fa9a45d3ad4c9d764dcd20708a68a7a9a70db804bc9b8bd6e3068256c1ad0bcf1c9bb3c3985028170d91424e13ed86e7adb80f5717b1d649f3d68d47348566d3d7ce9c1dc08bc69142fb54f31be3c8365cf377bdccfc70c49c7e5e4769a55508ae06f51e78deec77a9542703af0ba4e57638ffac636f1bfaf081193e36b3cb5f))
(pk 7 22 0xde0166456919938774d4e5bf95b6d8ea3baed4e65e37a16da4cf2b60b85478cb2e2d27877ea3d49c684fa729a3cac56d340c6df1298ed351ea753e1be2d4b91608b73bf895c62977a8edd63f13aed1e4f09f4501a08ac157c2d06e1ed))))))
(br 165
(br 133
(br 172
(pk 7 16 0xed27b0b94eb768085d2753e93f3b330818148ddb1bcd42416f3c27e70eec67e1f8ef664482c440c23e91596cd6b085b613b9859a8c172a0193da76c712dbfb3bd763f9dee4f636b8ce85b78e53ef7615186f2e1f802551bc2a719f980c7f82b850db6943f1dcb8cf1c0df3394fc4e0a57ed39fa457df)
(pk 9 24 0x1da05d74cb225bed92176818af5c29cb9789f1d0eab9b603a13b5df277f67b96c7735acca3c20c79088a1b6e0bf30b6f57bbac170175363bbdc5a5b49d9d98e21bc1784667e6dbd43de1a316fdb4220bc214aa15e0b36cf5eec20620be2a31fe41675758c782d4267052a817031fe990fc7b4af3c37aea81806ae3aa4c312f1ac4a45d6799d8469b158b5429724c9462052d3bfc2db3fb466aa4ba4c44ae2f2ab1a84ce01d1eb4c2662b5e935639b6936971d8f61ba180df97089aa76079546719d7adc0b2eed2f71d0fdcf3610d1ed46661ba19d02b1cbc93768a30ac644ccaa338bc2f862b610dd29dab731e5cb3e15e8cddbee3b7dd9a984ccd3ab4c25e34d540a4597be5ca5c5e25227bf68053502ea38d6c21ac53372142f5f2ddae11c0bcd722f9af9413e52783efa42612382e11e264d4909526678302c4c0b2d8220ac2dad80582e35d9d135b9d9ca0a1e66447415c927cb673e75b8ed4c32adece29a9961051675333c5b61412fa9f94535c8ad089cc5e16e18e985f2f53a5dda079daf3e505760ef616f6df350bd2e223a0a05ed12968c7d72ca827169ec67b63d3f3955daa14bb2c90e115e9))
(br 119
(pk 8 31 0x388c702e5315ecbc8ee2d8e6a35086f311e8ee5716d99c574062ec4d77da77de632715315cecefa532cac2beb3b4ed1b9cd495eec67e55a466eb579756e3acd82b4d3831f318e62e55d3b4f279f835cd3733d6b53e036977c7e2b46c680be6af6975ed89c729386fe52b6fec1716c96f58e19528dfc4155e5e9f8f4e376b5a3ce2cc0237a8c54ae957a67df38d0f681b1fd387e4a660650e92bc625609abdfed1397cec65ebdd0fc0503f3759782b0d63bac7e5619c43b8340ce2ef2b8ef0116d06a31632bb755698cbd2894068c53ede37e3ae60aaf2b77a3bc1fe633633f0adf98c4192aa3d68dd6fbb479ec77cde7e778de546ff747addb6cb97)
(br 117
(pk 6 15 0x9c9e29cbfa8ac671fa3dc556804be2a4b55a8fd4b6c974165f3d4b45633a3ddae3a42eb33bccf1dd1e1bc0abda65ddaab5959603)
(pk 9 31 0x65912b6544a1f9ec62cc15d64f4783327a3c9a8185bbd5cdcf19c35262b188eb1d2fca55d4bbe31b36592d4f9749e0306a6589f4b3a54cb2b1b433f58f2156315f299abd576312bcec4a0434aa4f225dc78942af874032b6e0dd209ab33a1aaf5ba6e2f69062371c370759adde7ea17b4a6eb599aa3cba1f9d110579ea42a22f369478bc7f04c7338b4f53b23d54fe3d599adcb19c7e1b80dd6ef93c767a2f472a6a228217f93d7cbc8dfeacc60c5fc6b39549c08e5f2828268f6927bad8e0377c4fae0352d99e5e5263a16d5ad73e547adda52e38a8d737f9cbc91662700f5c553f846bd8eef8ed97b618d76cc9d568f51ea71f87fe6d297156d9ea9e2b01ee83acc154a1ac2804fe71310d75802ae3a9d817e64cb77c6d579bfc7f0516a0aed7c3a93633b9894de1332fcc882557913ccecaa3667f28463cf3c61bc68ff8e2b32c5655db2782b128946e7796c77c78fc5af71bc0856e625552202e97cc2bc63bd350d5ac0c0123cb6061a3393f740799e901acd743c9d256317a09de8f6d88844fe6793b5e184af56f498ceb997916abd462251dd63f2eb5a550aa47cb0ddba155b9d80c4ed2ef93d1ed7ed))))
(br 116
(pk 8 31 0xabbe0353e908b63594d4e0e95b716b95730e8729c254d15cfc3f3137fc58511c791cd04030fd2a0adc04e7228ec38c5ae968adf7d2fb4030c3a177b408f4e75cd0c1d04bc231e2bce9fcbe2188863da7e0a2d77c7ae3e6259c7cd7bd735c1f1802c6ff8be2b9a9ca65f77d8d0f09840415ae3163129fd08e5d753e177a95b6da7381e1be66a4b0ab94848b35a68e63b874ab1a09ae35e2c734858c171579aa6e4b1ddea9be9405736e15369165e632d80a75045b179e915425f2b1ae8b2212911d5c8b6561171f361db1da22f3e2c641878e0b4172b97)
(br 96
(pk 9 27 0xf508f16af1d4cc744e2a017980856ace1d777b5df5d09f188c2d8a81e0e665726d6ddf3a90f17581d8618b72b6554d1e3949c96eb1f83b1d7ced4597d0c7e1a5a433893a79840a1bdb2e15db0569c2a8b1fafbad1e79c37a91e9e51c1c96db82199d4598e05b64a51d3700c153bd44a1c5e638d16829fc024a010e3abac5b57add2e4f00e32be68298f047f00b1afb6c62015347d08ccc70d3bc7e2d518d6a7138bd8d6eed2a0eeb27b94f30d59d6e4f152a35520bbadb2279894e8fea3538b4be2747bdc1c7ef54d104740cbeb9e6375d6cda84cd52e1b85ca0e051b47a08893c75ae565c90445d73be4f02dd06a9bdb939ae966b805af82e4b72e3042bce53eb1738c284e8b2d19f68544bdb843335c8edd29889de95c482be1a13b0a28761f983414ef334d4163a13097dca49b22ae54f8d6a146dae6d9d0d2b03)
(pk 9 29 0x7aa2ca33a4d22c3e0b7684e1b424a2f9f856195e970e55d43c6f346c27a109fb41fcbab96c3fc68b43dff461ac39674a9337fb3105d0bcdbad745851f982f34ec15721d8719b7fa18ff4c87e4f8f268ea6fc163d259def726a1a653372ff909af42ed5eb74e2831645b5cb495728606038cd7d42ed82d0c6695722b432a84b65616d42c63f15bcc5d0b680f74f31b8402ccc5f909bfd85ee417e6d7278b51e15a878e4b98c9c3af98894cae4b9529e2d84a1152b00eb8cc38a60562cb6c2c7f37f86e0ed73a118bf8dae330e2b6115a0369c3531c76af615d759d62a060ea054f425b0ea79ea4f01b1d841c1542ad94edffda0d682060eed011da3d680172e36635aad19929d538f42a44142a1db673e68044e4ba303db8775c869e18d4c9cd7228666c5b021516ce9e7725e89cfe0afd52ad68fe82f35cdba57a2b6c3751f13b3cc86dd12f16d93819c4a727b361fb40e070b7da2a862717b6d7474be53c20179b6d1b01b5c9e0d489590c76a28a8eb19d93d6739f8e612b2fd53df))))))))
(br 174
(br 137
(br 175
(pk 6 23 0xde0f8f866eecb1ac043a144ed309fcd4ae66edf01f6f3ca48de90dbbccb3a280ad3899b6344fd7258aa0889a49ed7f)
(pk 9 33 0x13cc72d11051bc09ce25c6277982524c6cc8d95eeeaa51e63cb0de5a0a73a3c3e275dcbbc9c5c763eb9f8e2a3d1ada5db62739aaa96334c94454939d542266346628e66de1b8ce34d5d96c61dc6987995541262aa86c33e7a50ea08bdae0ac61a024abb84c61fcf0dc94efd405b8eaf7993cef24cd2b86ec7f4f612737cc3d27a7e8ec8a89b04c7a8b92998939be7db93a1eeac9ade0a1cd17338de665509c517904c7a221be66c519ab954ef82de6157d270035fe77f89933d54fd0d3c7ab07e2e3592ccc944ec51a1470a3a2b4c6fe78da07aefe9ce4b0347ec9a4f6f3138de14bcb209a692c155e3f1e89ccc9bb9f8aaa4778c69b904d7a3392a784fae62b4ae4749e7db2d749095ee0993d175e918de181b84d87aad8c1b046bafa0a35abd56193183caf737f4ab2ab1ad215aaa71d8bb915bb3de6b7d4d9742334748a5709154a854bc1bcb89cb38c3b4f0e9854ea5de627c505715765d2ee2e2f13bcc8dae591182536027b04f64c5c62317b5d1719e2619a46f33d1741bb219bf1c678d69e0dd289423349eaa6926aa8354f04d213a6536ae431f49208025f6444aa8b8d3271a2281b012a35b2c15577f5f))
(br 153
(pk 0 0 0x0)
(br 132
(pk 9 26 0x1c5987c6b3c88c549601916ba9c66ae393e888915cf32f8f23ab7b25e4317d6e195c95b44d2e909a899a090a037c4253407b6118ea192c154e0922034f4788a11ec86a2ac61904c9ce52f93c722b5d8264b051ac32c603828b8f317689b34df865c9962edb2193c482a137615e517af8ca575eff44d90d06db04c9e463343c617c2d826d3869a778eedb1a04af8cfd251ce385e1c0bf778ecf396087cae31f486f11e90cb3ee59a546f2b9296ecfe392dfd8addd82119aa23c4d8c33d7cac778a397c24ee271f8f514c7332e9832de661f12fa8ad7eacc2c2f826e18566b04c6788ce973b657818cd8e6386fc7bb1d34ab8d61f5f2e73e237283e96250300d8f8c5f1a60656348df8ebefa8998eae11f2956f546d5e1f7291446730dd9f9a19ebe2b42af322f84cb60ac691beae694e8a3a2344d7caf419791286094adb56daa463afaec7505a4bb09b959f6b87e2e2e6acad8749)
(br 177
(pk 8 21 0x4148a69a4bc1c4a5bc1638bc47e6c6a70be860f5498a6749b9e073b4171279a025565b1cc5f355b18489a33041c9ee2678d63a77a2df6c6987258e4b75f0883ab9173f47b19581fc50557c8b8844ac820e9a249aaf51af5a0e5a4048e82b39a72e0cecb2a8b8ec131d31ad6b07ce622cdc3a61f0e1ac8c4e1581873b721a2e574d7b954097169870ff2c0da7813030ab9aa119d854d3e78bfc698e635adc32c75788c8bc85a447db2ce0e43aa474d5611aff60d248bb2db6c721f284b1ac97c920f7f)
(pk 9 26 0x5b3ef5b9e573bca65a4152e7ba489714b95eaa3b61799a6066dde767d41fbd49839bcc36a717b2c742be7828c70dbcce6434d3054178e69f4c6a83e35b4d9663e78e983aab1d8ac6b9af50fde9eaf3b21bd7f832398ed3701bd474cc62db4cc7f309a2e2f719ce630efab087393e3069087fc2c835e9852c4451fcc8e3a78a12f088a6bcc5e06f04dd780d7a2f6386fe9192121625ec857f41f07f1e28eb4e125fe7d8b92d5208fcf318e645b3bccc261b2f32b06f9785e3aa39ce0f92cd715388ce4630db1d64f712c48f5679e390dcb9f334d968b99cc64b22a42108e6277116d2678592c761a9743719c257a4a0a395949b2d8ea38d61765c8d17821556a89b8cb7b206cadb4f123fd0bce4954e973cc8823f99381dfd092392a9e09f56ab1c8a27779c64d8a35a2fca4b889241ad578a561c2d94c872463a6677b2d17132aff04c060a7d4563aac1dcb7f)))))
(br 94
(br 137
(pk 8 26 0x9147591d864b84af8fcd3771bc298e922651e5cd783a89476c5af1d1e650b6bc922d835af9b0a8705258bbd79e4d36c936dcd1775f55adb1ac96d71528e4926fbe3a0b7b0f591362f45ea1b12abcec5dcec94c76f4f2bc76feff630dce747a18680a9b6d92bccdeaecb126440ebeaf0507155ed5727176b9cf8649be9fed20735b414b807cd11157d1d1e8fc1cae4b4910c1f9e94bbed8f76da4a0aade63f07052551cfb65ea2be4e8b2d54869734c5c148b952531d0ec841c3251fa2e341b8a69a20b62e4b773dd3cae115dc4b4c41926b2495be383bd4955e20d5c1b16cb925bb883a28d81c376cfb8c2ee217d573b177cc04578566c34925f479a602c52516d778b8086ee1945153588b877a92b19f8de023b4fdd)
(br 177
(pk 9 33 0x638695c8a8f5ad4eb7279063aab65867d1123917b18ad9b254b89dad76bac6e849563bd7ac353aece2649a8695ccf3743439771b538f68944e4aa9704a563178cf95f752e2f379549c8b9115fb845fac445ee525f7f31a620d0ca469dedb6a423b37b36b38eb69335b4f86dbd6a7c53eeaa567178da22affab0dc69bd79e45c64a7c2e298e5579c118e20d55cf1b42b128bb4c8b84c98562a2118cdef5086eb63b2bf5a482a0e4933d79c5e3976976e77989d2e22b2026ea7b1ceb096f6315cac02aa3df70d98e24c16892aed059e4115c517a9b13a5c1ce29580b44d6c9226ae58725bd9515528ee9271713c9282418b894ac2b1a5565870370512092657a3a6a289b55907ea24b0f45c560e7839af55595d7a89b69ed8c50e2aa522fe6023598ba4f3821be51c14bef512838e88a3c6b4b80829d8973bb21d9c8351717b495d4dacf68d3cb3f)
(br 116
(pk 3 2 0x69a0c2391)
(br 172
(pk 9 28 0xeb0ef41bc1fb86c9928938ab22f2696a5f1c1a4c8c6765d8ee889961e4515a796a92f8ebc92ec7358a3ef771d6347a4a1cbb8bce29f827d13b4b92af5b65b106ca249b4249fbb423939d75ea20dbd5dfd409feb17dcc59769578dabbaf92ed32f3a88bc36abfe9f4deba6de29460a5c7aed591a66f1e44733dda4a5e6ee37979cf9446994dbf5164e720f6d5ea732a4cacbe064bb51ebfabb92c15b696a974a897f96c5dd2358af64358a4a5dcbd2e7d15f1d242f5dc320ad2567a9e96ebdae513538bccf258569746b20c33da0cbb4bebb974343fb891a62531da61bf834df1593d766f1dbcd26249fc309a4ebce4ff74ba18f41c56bb81cfc09b66df29761dcd32f58bd7a8f3cd764b1acca07a08bc5abdc707746365dc1cda24e88cb492656d768a4a26f45e6bd41138bc8d576a9d8a3584e193b16928da546f02076281eee560f2540f33c32d24b0553bcc4e2f071ac5605fabe3ad9f3deef451e4abd228acb62f5d7b64a34179adb63ba9df5e68f5da089c92ed11c5b3f00c315b29d2577768d64dbb0d6be7830da257a1865da63fd2a08e56041ac3e6da717)
(pk 6 17 0x156f7120eb3e8bcc4e2f111f9443a9b0998b8af8bfd04a4892fa6f4846d11c71cf0d7d558995e89f51bc6f121b95669441d35eaf35ea26c7ed3)))))
(br 198
(br 62
(br 137
(pk 7 26 0xf176eddccc7612972b80fa722e040e5e33239349f5be71c717b31c6abe690e9205b397bd706a558262aacabcc0e155fbf835b21557e9f5d8cd8edcf413787927d1715af0b7cd6fd1)
(br 132
(pk 8 24 0x1171bb170e6cd76572589f4927b1c04cf0745c6a5abbbde9ae99de6669955365ddfce3d04999a43a9c4e0d59e8a5d814799f22ede5cca843c4653fcedf1b0cdbd1e8bb6c9e13342a7bfc664f39c7a02678aabd345b46011557a201c481ca95e8a8c5e275ec28b54ab7405354e2f27af68f13a8d8e079c94ff9824b7c3b495944a23553e060b4247bfd371101a22f1beee9ae57101a8c5622e03112d178ac258e5728dc944a8842a5e7652f22b1c89334b74f31c8a8c060e8f13983055f)
(br 185
(pk 6 23 0xb20e0995446678e9d1075e955b6aed214797d7bd71f8ac4b82071783ca23205625d134c72d7798d3b2544ced8dbd830d3e7f6906fea7c0577)
(br 204
(pk 6 20 0x2ad4ec7dd51ed5ec0f33db622a74b8bd04dd0268b1fb52ebdf2865a24776511be6d84c8b8ec397c32ddd2eb71971504a3b275896b82627c9e032b08c6a55)
(br 172
(br 176
(pk 4 10 0x23eee922495a0b1d2e2776ac8d3a24b983)
(br 237
(pk 8 27 0xc2545cf29febb80504fc020f3dcf73927c3f5f39438bb3fe89340e5450f0fd739b1bd7238307b5536ce0937306abcfac4fa28a2c2df8e7592f0d116d7b3bc7e556b47a2e67998da27d772e60745490093dc98eae22a3caec7079d64731ece75f83698457bf2855a67b97fc262aacfcb9ab89f79944e9f58cfb4f1d9b06d33c2ff335dee4baed1793543fafbb0ecb993e0f67fb5b11724f5b949e03092b3ad871d176289f1eafeb76ba0bcdda0e2f13951325d6ebc7e67cec51bb1c83e6c6f7b8f4ef1bebccf9f8e9f286f63b4dc1841f5b3f878de7f8251b2be79d6592fbb52ebd20c4f84bddcade75b3478d33ddbee667ebc6fbb860d735730ae67e39cc76f6bbcd2e8b849145b445fae8ce79587ff8365)
(pk 8 20 0x15415cd6e8d8ec83336bb2284fcd2f83c0720c372644ffdad80f3fc07848b5d567d3546fc3ebcd30cff29ca13b7dcacee2977dadb37de9dbe2df36e52b00d6e27d5cab62914bf46135b91fa3c4eb71d8925c8707b5c5e822483808b6822b138776e4cbcc078ec5b5dcba5f71151f8540d563fefe62cb80f4bbccbf6547acaf4d01e03e6b7a88bce7478e7168ffacf7e29730b830d3e7af38918a7e562a9eba32bbc1b285149ef4c722fcbbcd045e24ddc07dcddadbc7)))
(pk 8 23 0x2c95a69154e823dface496b9138721c3fc8bf9d10ad679e1c932490edce0d5d628dd99e82f31115976e995566bc9715a88ed172495eb2790e7cd349f0c3d692b20f125c52eb22f1ce38477f0f2bced282394b95ee52e9d16975ed92576031533fad8e822b4b88b48d3394dcf872c707f30101e2e7e28ed80c74d8f648b8fda4258e97591a672ca695583c3f03aaa880abd7c035c7a20ed3edd7))))))
(br 70
(br 137
(pk 7 23 0x1bc6a5a491fae6d7414b8a8bf8a2f8917f49a619738e34c3bb0496f66ae17d249de622dfc342fea6f9e79c8546cdbb64a6d1709a273d2e128b9cf3fcb2ee5dc397d2e27147b2f355)
(br 124
(pk 2 1 0x1191)
(br 164
(pk 5 15 0x19d9c3fda61b7118ac8a433694f77117af74158e1181b2cbbd1)
(br 116
(pk 5 12 0x7e1079f8697395157b1d4fb491b46a977dc2da2b6b437)
(br 151
(pk 7 22 0x12ecef4ce719fa2c2d2dfcfdd26b9e4420f75143e39f9f09a7cdd04d9152561111a0692baab5a3c49c3bae2033f184fd7a532941c3e61ba68b8355c4d366c7feea8846bd210501d183fdd570d40f)
(pk 9 37 0x8abd1f928bda4352eb28d8b7e26fc74df22e8f9a114b89d1e8bb3c0d69a5c4e5703c0bcc56a353e12460c1e8f0d5b8085ebb538aa097c5b5bc5c8b938e52e39e88924a2d1c9de570d4be3a182d251761a5dbc344e73a0c87e65139619245a394b8937310587a7cfbbb43de6cc306695ba4a36a703d4d89d2f64496172ac9cb2e0120cc19ce09248bc1e2e411c9de0eb2595169c24e139c1f984e39e8d365d9ad2f5139eef74d8a2f2b39d733798bd6614513e2daf617e95acc36faad67c0f5da9cbb6662d789574ef4c6804a856c9178637ab91759270ae5cc24b158cc39ce8ba6a485ed29a03040e27f33f145248624729721d92dc9c0f15bcc05461ba9fd71ca72aee1072488c343f8b9ca138cf2a8bd126a48ae0f0397b30fc6e2488b97812b072cc48c20e5f17cacbcd34ebb63a8ddfdf7446dc18bc69a49140c823785489a59e1e69dba46c3904cf07af3dce7a3a22f37529172b0468ab88a1e5ee5da29baee90b481ea76b8bcd21c67838734bb7158cfb795c57344abe920197cbb4d22f8f448a045aacd0c5e0a73929387202667e63aedbbe61a7b))))))
(pk 9 24 0xa31edb64a975e848ec149607615dc018fd2586e63af74a65b68a83c22f3011efdc3fed16f73a215758292dfc2a6dd524b671be187ba7c75a49afb60289a2ed5fd650d7af736f09549dbc1f3c992e6cf9d3146e602ed5dc8c8634a89e4450add798fc99711d9fc3da1b6d7cf692d203010f3771ca5c1c9ec8bcc61dbb2ed0765f6116bc1d1839247b45d9f3f1bd6e493f87f1fc326474c77628f9466bf836bbb4bd25b249516957bcf743536c7f54894fe8679dbe05124c90ce984c9ecf33b87646ae0f27b1240577c28beeabd46aa4b2c26ba499e472be13659b7cb3048b8c18081c2bccf6612483953748aab0675d348bc146d215dc46fe59030bc7f0c991d32fe46c52b12544eb0f95c5456144f61d0414afbb8d56728a2fb77316cbb811bc2dadc47774baf69f0383ca33b0efcd84bb9f8be110717a6af517012a4f560c06c2eb53f8a2dc8d4e5f075dc8353ec37f15e184cdb1463f934aca3cfbe71b441ae80932bb8287f23691d3cb)))
(br 82
(pk 0 0 0x0)
(br 206
(br 78
(pk 9 30 0x8efa16d5e8bd2e9a778ac92159f9462e558aefe06d6f648b772d5fa2f2acda49417f630ddd04cf538da27a7cbbf3cdbb704de6ed14fbeaacde45bb81977a25ddda36a880ec8252e038d9eab551eaf1b4729e2529f2b17bb52e4f02758af65773b00d4ef367c048c11c04ef1f79aad440f15ca82386aa293c06c6716f5d0992586379b77701438b84a593b2384cfd304de6d261030d6e1abc5cccbfe3cc3cf05b44cb783e9e614d8b82281bb973ab41435fd652e597588fe93de656173c277f53f39459bb82be7bb4fd17151a69dc1a1964da59fa61faeadf116bf08d6c5d12ab43fcf9bc2b79b4f5b2ee9cf08e2edd06d734312b74ec6f098bf8df4c744fe1deaea733c562f24b880ff7011ea36f304f28fc9e2d478bbafa501592a792dbce717924495f6ca245178ae926c1b9494a8548a8f252eaee2f0313ce7259144e4903de62f478ac973e22f3492a71f3ea8d96303e092fb2c670615ddc8a9a11e24f139cbd4f62bb9505dab22b46d77cb)
(br 137
(pk 7 29 0x2ecf65f5792a3c459aba60788c6f1c2d7ce93436695721c6cc72206af92db837c3fa0d224a04c70a013eb78ec5de63eb79f84493ea34df72c0222f51f97f1823c745d5449092ec115c6eb492a9b3f1e513764de1e75ac65cf9a087f3413662b80b498ed2decb59cf55563bb803721f28e12f5658e88efe15fe8274a69ce3ca2e8f0d2ad1)
(br 116
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 132
(pk 9 27 0x31feb312544483d8e5365abd8cd7c9621e306739d6b598f6e3a8db94962449a706fbe916f2dc9237d15786b64e508e3f99a4fc5128f9ae8fc74a29673bacf39a3917255d7673e17957914498feea70a378f746f1fe856c9796466de9417914a938927d32f92c7917a263a77b75348a027d3b9ae71c02940f1fddc4302093a738fd9f2cf996425998e72a75b826d64b7a84528d164bb862a2dfa4b012bfcc8643caf69813eb060f4adcf78da9c2fe510f127385ab21230634d27e4d79a512eee2522af614cfbdd6b3e8754724b30912529f469d69aa2571d5c7b8ae3917ebe189f11662715cee33eb0519a539ce27e057ebcf1c6877b37b89c952577c62f215e8b33bc2ff75c8bb2bd1438d8928a0155cbd7c7d571a0e4bc05e61ab972dabba50334be828064d415f6bca7eb04c4d93529f4882f1d5b8918379b3f647e7d7a9150d3468cf97e32b15ec7fa4b34c7ed6925771382b94029449199cf4405d6e22b72a689cbba517934930dbc25d128b9f3e1b17)
(pk 9 28 0xc1e1049e7ae94cded9b5aa451788d760df281bcbd65ecce19654704c8ed68cdbfc7239ec36f4e15857643e89dc83bd0b67e663867ebeeb6d22176446cdad2c891c18506dd659b9a3e89440f5368d8e51e82ef4d8c561a862f0acb812f6b3da1bcba2f01158e48e3adae58ccf4792aec254ea2edbb9ce10febe980fbbe1e66a5dda56e2a4725c27e50517812ee0ad9661a7916b665aa54a3c9456390d4bbb46604b56377615c1a43c3879a4545e4aedcf9bcc3fc1b315e2d2a4947235b687bb5e0c3506bb5dd74a233af7682a364a24bbd3e2b0775b20c7e7e781e9a391de057315a3f5a138babbd691877ddd4e8f1582ab604776ae9517aeebb755a1ef06b59cfd6a3d4f86e3837ee511581e53927dc054f92a1afe5133e2bf7bbc5c138adbd677a92d345e7dbb91b1abf95eeb264ae37e30ae183f761dd289bb7a48158137f3fdca7fb469b234c4d9da8ab38e574fbf4d4e15bb12810d09f18475dd671d6c558df4d77732cb7fa9f66769bfc93170a3fd2e6fe57178e51eebf33f))))))
(br 137
(pk 7 20 0x4c78388c3118a3e5aeef52f89f1f9b6de55a08488d645429b7e66e88f495e7b268e16be77a0b15b7171f62ecb0270fe64bb96e1de64928e3db4a78b70eb3557f594b957ea49434a6934fd08f2c9ec6f31dd1)
(br 132
(pk 7 22 0x5dc694904fd5f67c6f5b8ac39175d22faeb76f7d2f8f2fec4e0928e4b7f609a274e091ab8924572d148651e8dd105a570cd128afb94a85546c977159c95e2b814ad17287c0f5dc728d9240cfbe6f5)
(br 107
(pk 8 25 0x7a883a08e4510307c46e2bd3dfaf09ebcf072fe74c3f06acd2a01a7abc72a741075ea5d356474dea7a9ad88957f6a7dcf121de24c35eaa4c335264f6f0e79dfa80d84ae96498e585567aa9f7d07eb55222565128fd44ccf03d04928d92c1e2e11d261c95e582a320ad123a260cd5932bb9340b841ca7dcfbb9548c9c7ac49e87a0c9a94195dcf30d51f092b2a2c6cd8affb03564da5e1641b3e73d04720f77175cf415bd3e2cd5badaffd67f67f7ca0a898323e7f67e82678abc2d4e4553f7316544355d6bbb4afe15e7946acb773c39fdbe73693273c56eb67c832ae9f106249e6ff52e613dd)
(pk 9 25 0x4994d2fec499330f59d7e64f55b3e56971d80c0132a7adcb685b5a4f07352f842b4f32986f526695de2e5e819e16477318c4744cbea22776dab4f88386758573eba0be47aa4f50d8be03783db4995fc7739a0d5a9f09fd5cf01be571b29f7ccc32fba6e93e1d8ac844a2beacae2e3af1456fac2460faac4629258a8079fd21db1a794ff69f87602e13d44cd596bcf9865f744945c0c2b2aed22e4e8a1d97334caac450376b48d6c6f4cecfc2669f236ca560ccb265e8934936bc3609126e655d3e09a895ff445edbb82a4995ed6d1b2297951579b681997ac3f08d6aadc77c29aaff5dd0ec6a0183c191dc35703e5f62aac07ba4d4b9e4035ad374179aeeba613d67c44c24e5ad2c032a3081b3eb588a5c1ddaf3bd077af690d8afc27392d7773d058a5f8bbac9edecb))))))))))
(br 157
(br 155
(br 171
(br 145
(pk 7 27 0x45dfab69351b49e3f3bd4edd5d57b0f21c4f837171795caf53890b73767c122da6e2fdb03764baf7e678f63bf501267ad75e4f3bd7f3c5d3f7f8cfba6f5072a81cdabe1bf2fc5dad7a954aeef5d06467c32196caeada36b75755ed372e91b4356d69778bc0c6dfa95b61e30ecbad251cbe0e1dbbc3dd3cd)
(pk 9 29 0x86c2e5042bab541c7b38d38ca6794ed304da65040e8bb0bd4af6f8a7df99e9327cd29c49c4dfcd24f949b9f38c33fcd2b5b9c2e887af40633a6dde258662e44c32bd82c0dc98e5b925af8be89f129c2ff234508d593eb25135c76f3472b8f6b541b4b84c211b58e51cb6b118fbf2f31f097ba70bf48de8a27bd59e69aff0c710ab918472b6c30856fa688c8ac7696fee4739176f0e33d7b2ba9d62ada3cae41c64c2b98998e17fa9147e195ad2eaf01b098ec30cc7b5486bc847b9198f61ce71de7c3d85b12ecf04c67362e73713117d4619b4e3d59fc445dd065bf2385fe33cadb62192f1d83dceec9a67afe765b1ccd5fe3b1a5efc27166cd976ef1dcd363ff664c99769e25f28327f776ba3bc77dd88e1337f752ecbb3bda48e27ce656a9757572a6ea7b9135989bfdaeb84869a32cb27963133fbdf9c64cc2764dd36e4fedc53562e66f637ecc067bc609abbc65bd34ccf426d0580b12e4c67863b95c1b6489e1c253b9bfd425f5db55))
(br 176
(br 119
(pk 8 23 0x11333dbf160d79cf557573fb9be6579ce2730f2069a3bd98afe0dd6551729b45cca2bbd78bad7ce26b1175f32dac15b32fedbf5ce6c57b22f8565cab9ac3e718b8e62ac6f5a701b6c7e8f29b8d6fed17538d31f2b97c73195bf897839ae4d342cc2c6b4167d8c8cf37ac914732f97566a71995759f4548e7ba6a17918bae3538a97cf766239bdf666c5e6b19bfb33c3edf88d4eebf5bb1943338f8b368be587b950df8a5d9f15ffc48cc6faea9147344ddd8738baca9cbb3ee0bdb)
(pk 9 35 0x879345f3319d392b79de9bbfb630fdc8670dc5e538ef0fcd33fa3beb68b19363a8e0f8beea49afefc4d1aa9d2ec64a3f537ca3dd261f9ac6cda160e7f70f0debfc45ad4f352e5cb308cbe58efc9a5e19e136c3d926fcbf4d8fcae97250f38fdc2bc6ec5cc48af6b82c571e7e8da829b9471adaeba8eeb9e3a9b1997af3b8b94e715d2ad61ed796d86e82c674be7c17836b99adb2f241ae6af678de37af9999fc61bb5dc587a79f4254d818d72f91b3de6d3891369d3c9b7506bb6f0b0b6672bf4a1e4d2fbbccf1b574c7e56639ee675e72a78bd2edb550aef79b9631be8add54da9c532ef2f9b65633ecc3739c7f7bfc0dfcf98d952e2a573b99e333fb5f15f10bc543baf99e2bf0b2ea3bb1a7ae99ee970dc955409b9338dfca4d0fe36e7ae60de5fa877821679984af88c42cb633f3e0d88bcad76dc5c1cf7e4d0f21a8bdebbf15dd93456d306e4645cd63edd9f72c56230d5ea732ca10f6487c2133c85afecf926ae2c1baa2dbd7945d4cfbb4f15c3f7be580ccf88bbf72a98e94cf2ed7c67c13df2c66ae2b9589abea2907944baea38dfaf9ca548a61ecc3e972d6cf14de1f9633cd62317ecdcc3))
(br 94
(pk 3 3 0x22d36ca9a49e3)
(br 121
(br 116
(pk 3 5 0x699ce571f836c9)
(br 107
(pk 5 16 0x6f857785bc7771499a66190984d6c1ba52bd1b7d98457ef3361b2ed87adae3eee988b75)
(pk 9 34 0xab186a678b549e7353bd568131f3ee19cfa72bc6a27fd17b7f75e931ed98ccfc434acf06aafbf0fc086bdbf677312c6617c5e193cae69a8e128ad17278f7bf3bd5683fdff54213aa1fb937e1337efb22e9a9a7752bcc69efa77d795b11a264534c94877b4dc961aa0ac8bc55996b5eee894ecae45d94106943cdcb361ba370c1b2b9dfe452e86afa565bfc42f1df8c54e7b998d13150d41b17b3c4b3bfdeb6e7b369b8ee4f2bae48a1a896ca8e25a72d8951708fe92ff3e9fcef5b0d5925edde67abfc37cadbde935cafe5cc4d2119e57c2c6b9af8d9f150d61bfce0d95d4e45e512b9e1af58bd8673962d32e6ccb9ab83fd64ae506dc4497a1b92cd30adc5f32f0612bb0dcaa9c3bebcd35706dd6717d3f0832b28e95645d8f9784849f06dbd762b536cf95d66abe64cc8de1aa578dca6d9fe785696123bc7e7d9cf6f4a21667921cc357d15dfcc61fa585fe7141af57f2df6f29b4a25b24c75ebb7d3ecae199f4357a6a5bc207ef99c21ba363d83635b2296c4a25177593d04bad7ba65e864767d97ba39994eb2a38cfeb74c94f1f72121f8313e3625e519f1759f5c5ba4b72c99f4ee5ac32e72be2e39d849449763b1ecbc86d306cff)))
(pk 8 32 0x6d150ca26d688d723d5872ccb19b3265c9fd3d5bcfb767bd9f0decffd32da779287322dd4dbc3de98494d88d09b41630b7d86aa35f3cf566d92cb72cd36ccb66caacce3047e78f6f78f863b30f92d7f72a2e5551c6a0d44bbb2b95562e56b8bef7bf0dac757b2da13fea4ae517d7b45def1fe6d2f66bac8332ccde1f26ea8d617641b316d858eebfa2ef7e495f646f6395dd67dbde1920cf7bf02fbb198d5924bdfafee551c3ed93bf9085d36a16631b90c578b7bf72fd55326ea09647bb45c059858fff62a819fecda2a51d72237320c2ae6d4524c77fe32a4ab20d9473b0c7ef6dc4f88aea64bd0277637bed62c63ed1758b9446c2cbb58985977a3bc1bac1320f36db1dc2eb76cc7f2a84b6fd4769a1ba7b74b93d5541b08446bab959e2b)))))
(br 179
(br 180
(br 73
(pk 8 25 0x69fa12e1c5d8e5f097cdbf1ecfb435ac3438c9154552c3758cff531ed6c6e20dadf2b8fe417b6259a33eee759bf1f0e11f159851d17863b0334bac5a93631e49a92694ae3b0f9c1839c83f9cfd9f55aeb087fbb14cfd4963a57715899e7bb2dabd1f9f471b48edb06cf76998bba15ce8aecdf63dd2c0ceb4d425ffa46d01af5c466fb1dbb98a1fc31d8b83e1c7d9d80e07143c3fee39b5a2d33ecd8e86032bf9e1)
(pk 9 30 0x7923f3ccf328e47ca38263386526e2b13fbea8e3371083821d6832541b1ac5b0966826b345fe2b330ad2e195feaa45cec1bea45c2bfb9cfcf91ccd35d63b1d0afcd5687705e10cff30e02763c430bc20e1bc93dc7f62dbed8b158c6b19e7f6fc1f2497f83679963e4d8210648eb115491c13dfaea35b1c5b76b612c2bdfbebdc32bba6af46b1dac4ab920edb7d95fe45d7caa036d84987e130ddcb13a652c43b15ea76b6d30cf238f22a7b9ec5b58f60c00f33547b1ac5b707ba6fc1c897bf1db8306cbe1977efefcd2ff07d47043dc1ac50dbf3abab1cfb16c8c691d2d99e2c413e2692bc209f6d8e8268b958c8068617f89ffa0bfc0f2f8acd0b1c3a4565f092a827ea69aff0b6238e6f5b4dcbab554eea99ef506c0f2fee8dad84b0bfcc2c79d29b80d5481eaff26a4dc9f666ab28797547299085fd81b1ff0597c8c6182c1306c9b8e722f834fc2ffb1d6ccc8f6616785b0a6d7f85667d8e9716e8e44faea098f8656633fa6aff1513e9311b6c1b4160fb3c32c93250d8f344a563a5507c962e2ffdf3047018f92d371b5ad30866a9152f847099ea09ee8cf6506f14fed8a1d0b))
(br 120
(pk 7 27 0x8e1bb62b937eb3de136ffdc4603d67be1f8303562f4de166dc26ceb653ecada38e6430d7943709e61b6f974f7b7e2596031b6567406f0af45a239ce9368e3397d34ca867be49762e4dc7bbadb62368f84063a56071a0d3835d3fc0dc23a8bb74460d9b8543b8a51fcf7b7e158db7b68e0f4d7403ca0d3901e3)
(br 145
(pk 9 34 0xdfaf6698e9ac5fd9f784bef5071fe237ad8e84827c6a5ec1f93ebbb76f433841deb65ee2bde20d7aeab756219084fb7f6df8ff0305fe7403ea45cf60eb15944a509ffa45d6f9ee213ec1b7d0993016d85af7f836ba63b8d643c2dbe8d467654d1fe108e9ea9319c32b11ac7b1fe0dbaa10892fbfb1a717d229dea947e8b974c2c1c6f0db5d92574ad1edfdbaa10bdc7ff5869e10d6d753c5c5b1e5ba51c132f40c7b2e8f869c9be8fc4cbd554f561db3086f9995edeb6eb7bcbaf51d2ae336cbe46ceffd2aff0b7d69b850f2f856afebd6e89be4fbc0b00b3599361b754d29aa649fe426db5b2521fa8d246358b65f655ec4d11f48fe1077fb4c4784c2e656f8ee699ba19a56267a6a1887adf3991dd8d79fa30c5d4e5e51b378ee2d4d0f857d46d39cae867d8f63f7d098bbe9b25d192ea9355e746cfed5c9e99286edb37b746b6bb836eb36df784ba8b81935eeb549af78bac9797a93533cbab7c09ef45cf745cba3d8f887bd6df4aebd8736cef1)
(pk 8 30 0x30b192570fef596ebeb5c7b4850cc2cdec717c495c0fe258e58afa58adf99e3e4d628d374d2b12c77e191c807758581df66dfbc1b93005364cc3c4bd0e583071b3211d37dfe33b76f62fa6b7e4607ffa3af78e4ca2345e4ccf55074c7b174b635085ef2cf11bd996e88c879260ce82c69f606fd2ba9b01935ed84332d21aefcbeb14980b287ddeaa9485a5ef30b5edbec88dc43e472f4bd95f88ce3baea7997502cd260ddf9bf71f530ed9c4e4df8907087cd119563))))
(br 164
(pk 8 26 0x1dbd4beb98da868b83e1d9f1586856396597d0c1fcc710ecc0e042bc6a268646a02561680b6cae8a0d5990d5ed1f89b635e99008d0e230061e66f3817d1ab3e453f3a6e1ae52a0ad5e03e615e8e3c81edb0df1511be9d8f703ce6a7d8ede6a86fa6efa8bb36b925914ac9f0ca1f2c1a89f72a9c1c4e102b0313e6f67dbf009d9bf121a9353655ae5d1dd7530f9d9117193171a358261d96f5251971786432ebf3807940fb69b8a93c7627893f82c180951de3003f36caf52aaff4ddea465707aeac635f1042becfe11dccd8d4993c6d12c5c654b658fe66b91e5caa7d200d9c7)
(br 173
(br 135
(pk 8 25 0x1cff52161bbeaf43b0df08cecb71499c585376c679f199de6d9dab9b756935f6699965cc62dccd2aff4a6f3e537b60086e687dd785765d25f71ef849bb64db58e914772b8ba3724f88377d8db8db339034c2878dfd2bd9f6cf92c0479c262ae5263bb7e1f2a7e7538e94dae9580276e70ec3b9af70fb4808fe34d6b48dbf5678adf40554396d67eacfb95c4fb6dbdc76554f0ef7adaf0e968ee24b150d320c6b6e385eb4d9ce4a5d0d2a935106932a80b57009fc57f73dc54ab56a6811e4d85841f153772bd41cb129c93c678634b0b34f11d8ac359bd7)
(br 133
(pk 6 25 0xc2dbe2bd5cb151313ec96926aa749a42df865ef5ac3457867495ca711db6d8e90b0c161f15)
(pk 9 32 0xe3fd99e58e1bb485721bb6c39aa16c3384a6dc6e49a8aeec770c2cb6ddb1c8a191b426471857bfc6763c3cf4c37cdf9760986fff646ab1432eb5d15f0c577a4393309776734026dfb34d75ddbd53c8667f0bd6c0def1a40df9b96c04d2ba61a80a6b8994fbb903f0972cf2e77e3ba4ca8cd55964d75836898b6b13ed961b98572664cf3a7619e934c7e02192e8cf3d90fd57b6dbdeeb0df15158d0f78662e6ceff2c433878ee706db7599e1add93727d6b5d958432a7d9581926c67dd5130c8cc83c042e74af4addfe5d345219a67407a6ecc151be89b7e6602861f228ebac2ff6fc219bdc55af5ef786aba1f9caeeb679f26a5d994d37bd542b3081b5d13150103f76e7ae42ff3ed7ac2dd63b5b15efc8326a3f8ee33b6caa1be347e767ce0d6f93533c352aae456eb1fd3c66fec3e1a4f4d9f279750e69b66669837260c8190dbef4d67c74c7903f15132eae435993ec0406761d3dcae9366c29aeb06c2ff27b6f1d97f400dca6959370ce3619fa4a6c0e19bf5d3aa7b26d78d1d5b48e33abc132aa27ea33e6edb1a6869f762efbcdb2b3a610acab6dea3d977890c7d28699d00cac2b1f6b9747b0da70ba745404477de5)))
(br 176
(br 135
(pk 7 26 0x7a8915994be867d00ae7f41fee5f3f3b6c20fdc07f12a3c8e999f61d7d864b237ca1581e1be7c5d91c7d4f84349ecb10f36aa2fc984fdf97d64fe5d8ace71dcf7db4980455ca93650d279f613cfeaa121fc363683286021a2b4b53dc9bfd7)
(pk 9 25 0x66c71c869fd7b9992dea036593dc61804325d3678e496078d61f2fb6c959f3dfc709f6ea6113b7ea54fceada8b8b6bf9c0f2ea2a56d269b8c984467927a080fb2023587c084a8644635acdc84bb64f57f8e63581e8202b227f7e7a8c2249e55db30b31e5ee03f1c5a3d9c62ecf8277e5eff19d5f0c9a8727f4db6399b880fc21dbdfe4f1dcb90ca0b16c46bb8e68228f64b11cc0f11c7f38eb61ab6c47bf4993eea1d4161adf8ce24fede16b10c81eaf3c8d61f014b3ad175f18e7565eec52fab68dab5868f68667929cdd81f233ecc3ea27de6a718b9179a093063d8277e3949b269cdfa2e12f76b95e6fd1713e7355659f0d5756da5a1b5c052854f75d4cf3dd7733c1efef88ccefd9f06fc5d9b0f8cf28f760df7128e4bfc8a6797924da2ecf9b4db3afdebfc07b8d90a99e3206a6fd06f788ca8617f596e4cf86fa594d92c082110772be2680b6508c6e64bd43fc4fafb0d06f9cc96bba704a2e6bc2560d2ece99e0d97cbce54faae1d4b53b2db67f))
(pk 7 21 0xe50e3d9272e455d8cc480eaa452fa1a68ab1719eccaf1237e3a299eba64b1b4de2dbd4776da5d73765df59760e4d2a1294fa6df97caa2a870857b4ba79d25c2397eec94f5c3c37658df1726a5cd30de28979a75dd9d8fb2ee0b72a9db6fa5563848d24c1b7a86e4170caeb207553ec9b8e4f65b6c573bf312e8a1f18587dd))))))
(br 155
(br 137
(pk 9 28 0xdde51241a6d35170704bdd17075f20a7be87edf9ce9a5a5ebdcef275ac65feff38732f86c7fd78ca3a3fce6a9280bf50e6445ddeaada43e3fd3c5ec9b158581ef3a36236ca96329ac0df942a51dcf417ea4ddf8552c1c829abe5e9a72618bea5b3724efe24dd49994b93d9325e72bd2dad7178b56b1cc4f0c9a6625c549ed9ce0152c3a4bb76b877294713e3994daf876fe0eaf8e69bb36919f8a32c18b972f55aa867aee86a2a2655e3759994c2e08b446c89eb7597abacf5f74dd4e5ed789c9b87fade2fac98b0ced9655b74b7738e81d2cbfa8ed2398e7cb1108d943628b486b3f406f5f56c52bf751b2ddae60d74cb3af8b9dbd91af5f6f8bfa59659862fcd2ca507b5f3a1d6eb95f439ea23af397d0c4b652c4ab9ae0abb5b91454f7dd333edccbc832cd6db247725669be0a37e933c5a7393d2e57af277adc6782cb2ce74af55b643b0f1c4d26f5e2a1f6b82b1c5a4a4b1374f25a8f6e414df49bfb24d5f17c7e63d9931276e1c5cfec301fe928b5a50e2e3253cef2532438cf8ba19958e74af4524c1bcd13d7cbc9949686f5c555)
(br 132
(pk 9 32 0x776654cf4dc32eab472f8378d6e3d19ee4b767dfd999118fc210c973a41c7b7616c878dfb33796b5cb3846864b04c355aa0f76738f44e0f567a6ed6b0539e6adccf825cd585ba09993369669ddb33299e2ad22355c16394be04dbfb05258266798f6f045b5d339c666382bb55a9a22ea99e04dc37b8f41f89287c31976b97597433bf16fd4125833671957c350f8cabb2a3debfc5999e5cc5a4b6b87c9506dec8216b2cdcacfb4b18be55eebaaad4d6b8f7e885d58fb6488fd74c1fd91aa9b7119d5c3bd98fd720fba5799fb2a70538af89ce0d372bcfc95568f4aec6679d07c5bd957dd8a9ce33c631b34a07b92ba6ed8ac825aa741dbb1ffbf37e3e412a33fa4139df4ac4dbb39cded76fc3e2a65b734aedbf0d48aba8292d670ae9b4d0fdc819ee446b169fac75aaa76b82a6e1f39c96ba8eb7f5643dd1ef65375b87fefc2abfca02ae5c5b6de1c48660ec9bb2f25db7eca5782b259f7d1fecc98599f1090b19475ba6166650c212b21a0e903d5856df885af99b95a4977222aec7e2e3243f76417796b2f3f1066bc3e679934d9ceea8f424cfc5caf6f1bdde4b0c25b37236ebcac4b572f3ad6ea865722fdd03)
(br 172
(br 145
(pk 8 24 0x53fb87304d4e2af7bfb1b436dbae58a5bb5c3e1935839baf6d145e1c155d9e54e240a5d9d93e753edc9aa36ba8bc5b092b8ee652f227c7b89278ecdc944f9a4551c22e1f6c94ca1f2295c77039fa9c5b5584a584b0e19c975ee7a6b4cb72d03e5d58c5c0f56073b0efdc0ec513e5773def270cc9b028fd0b07cbd0c86e0c3f358f439dec0a4b4deac3fd0dcf2a5cca6f9e570ca1bed7810f4b2ffec1bf4e46c16ea0edc4ba4baf2d839a28708c97b784433afb30f2512a195c8367c55c54daf70974c36257d8f4afdb1d132b703)
(br 96
(pk 8 25 0x96b3ebee5bb30384ff6073fc12c5452ecb6093a0582ab47a3bdf413765dc10f95f8a1bed96e1f2640acdae986ee2823feac69873af9a268955b89dec50f9eb87a78757627c5ab2824f3f13c1f69acaad6b829cf0cf7339ae4b2f4210f8719b875627db96e4b62fb96ebb5c93576d062e074d12fa83666ab5b6e52debd647e339512abc699381886af664f06c7fbddb69afb0e93d0cfbc71b71b67c950c54cf96b69d7bdc25347352589926aa19f825058fc956fb1df6f383fda6d1d7a050dbddc4b4e237074385a541f16a2a68b612fabfb28b56bcbfcdccd34544732be83bec3a0eff9c8e264cd7b7f627cfef6dea6557bdece1)
(pk 8 27 0xcc7e1f053be18bd03c2a74b8f534152d2788c6b33f145dcb4bc2ca1673db02fb85b04fadb83a2e4b0d1763bd415867eba9176790e087e66f56bc6c83cab988de19b87feefa4dd8a0998acc386987b7106e603db3d55e869e4307fec660de1d90fcce3a0cd2cef5dda63f7a85a544705b0ecbebdc034f0ea2e45755eb62d5beeb1787c761cfb6f7627aee6e7c828d8e73afb0384be874f70e121f7d1524d7b7bdcc47af236af5dbd4362bc7449df74c66b9969733f0381c4b9c7f606b7b20dc75ee5cc3b1c965d6503eb98a4539db61ffa99c019d5bbecaf3ecf7123ab7ce73bd64958efb0c0a7d8ed756d83a1cd57)))
(br 177
(pk 8 23 0x6317f1c4ea7fabf8f4fa0600da69e55b157f6f17c485f27b4d7b5fdbf2b45cbf8422b3b337ea15e6e39b951b1b49e2b5d58a3d1db7ebf872dc35c5da4552e277ab947a69cfa686a37e3ae6df9eb96031dc13e9263d7dbd485af43e4f6280d548665fb87deab7b265bed59eb96cf8d6edf04c04e18dc0999c5be761b2dfe78ccafe1f6515df67a919f5a615b96080e57171a682de65beb1e909f0423c555336d364af5ed4e3d033f2dc41b70f877d0ad59cf1d87f7e19f1cc5575938e931f198d5482064163cbdb)
(pk 9 32 0xbfb7ebb7d0bfa6ee20c361536060e01a58cd549ae71d934e715d7f2cbbdc8cb5700d85bcbe4355b26fcfa779f7f826825b56d49836eab242bb329357826e2760186535058597d75c601b08078c1caa5f412b3e8e79a4d10db82df1632fa68ad8f7b39e098d21b330f80dccbac14d304d7b5d4cc7fb4e107eac3b9b98a1f61606e4c1fe38cd28abb18a57770fc7bee4ad2c67aeea3977b700d78e15e8c1a4d356e39d7dfc5bfdb21eb8feac8f4ce333046646d228cca58778d26b25fc7ce797749a6beee423d595e6734a0afe1f0e646ab2afaefc55986e78f2c824b0e19fdfbdcecae65872166f5db1c25ce19cd5b83977176580cfedc5763fde16f5b31cd05216195ec211199bab02c5c9aaa74dffd30f5588da6416fe45d342beab4c93e2ecff75748836ed21a6a3b337e54550eab12a784fa99b071f0eb18a987b37f43afb13ecb2261564ab13fbf085d7f906cdbcd51363ba5c259f3363711b9e3fd7f1d0af7e5951d175d74e129bc7b1db)))))
(br 163
(br 137
(pk 9 32 0xdb1efea2f63b9b246734d7a27479f63d49a5cc73463b7d7f066bc5e314ef178946c77114b824b47b34fd4973f1776d26d2ae17448ff2168f1da5c9734d8fd5b796091da784f9a49d7aec93d24ba8e7bdc8bccadb551a4f5bb5e80b5912af32a9d7f49b189911138fdbc75891a1eee55cdbccb371c04dca3c045e1b362eb59f669b477be3baac9178abd47e2d2babc7379a6a3c9706b8cd22ab1842c9939b9eeeff067369a3fcb1a65cc4dd976af4f2eda6c8aac64f595c9e9760cbbcaade3bc047abb23cbc6704d34de5d279117301c734b1a2bd473008e65e00e933d7328ec7645ce38bfc19e52caaa6833e6340c84cdc8f2f8b9732b9d96444ef0d27a5c9c3bced1e933786b4b1d171e6ff0cb7d5eb721b7837d6e6fdf917454d23c082f8b9946d3aedcfb728d0ec4586af6d84dfcada6f22a2eb7479d06f9967117c1887bac7fb36b95be936dabcd31f869393c8657a1c5c2f3264e49db9ca276b55ef39a72b24fb973246ae4e50fa7995b6aa0ed94dde6b96e8f2c91747c8adf80dd87)
(br 132
(pk 8 30 0x2fac9a4678aef516cf2e52fb3c6b7dd511086ec43c34d919f9ddbde025e06b1b956b17dd9858d433c7e2195d5c72355863650d2d82610bd5136ab0c97c67756e4bb3edc4ded1dd51781c32cdb96b0d2b958f43941febb67a82633b5db63d10dead775b6f1dac5ac74f1770c2f66ec8ac325e56edb06c48dfb4b3e6659b27bfb578b5eb765ddb8ad7334df8bc3433c7871732556b6dd6af5b8b4bae32707)
(br 172
(pk 8 34 0x8f0e617bcca57fa838ba8766c2b57e12e93c7c6660c32238f45576b36e33fb8af0c8ab90f4af0caeef55be5f04d751323fc23cbacca56b3fb868bccd76f34bac93c9f1d1b457b36560e09873f788afcebbb5cf7979174f5c851fd7cc51c9f19d76b3b617c49d784c2cdae8697698be2ed5adccc3447154bacaecd3e5069e11f3282677f8389bfbfbcf3dbc505b958e77f66d77228fd0dd7846d7293c3734cbfc78ed640c031d88ab723559b16d2eb24fe5337d8760bed73b6d9bc38c2d0ec8f81c3eab4d7ccb5d050c68c23f2e698fcb39ee3ecc86c26654f306aedfc079793c064e0f85e252ecdabdb6b95961c7)
(br 177
(pk 7 28 0xae68d5ca72e6caa4f1b564068bb2c674998abaa72f2124dd3b6114d571658f6caa2b33ebcf56509e25a64dc72bcdbf5270756cd7b1dc5991d86a10bec272a837d4258f2e17b1a6b7e34b2f1b1ec965377d89c1f2b9d80b151731c483efde5c7a8bb3e3b8f0089efe63098dfabf195c311e5ec74d5784b1af83f55278b23fb639994d345c24cc87)
(br 143
(pk 6 21 0x1ef5b2d2eb57a0ae4f5f3db631d947db26a6997c04cab915e5c5b84578679ace7c0ec3964f018b20e1f4d2fd8a4d72aa2260eab6fd9297b11699572867e25ca87c7e466f)
(pk 9 26 0x12e65b243fbd4d32c732ae7663f549bfa55b42be495a4f19848cc27f937d7c66433b385e60263afb4a697964f7b99547f86e5e4debb15b24362bb4ae48784420af08436e05785ca5579e301aeeb765d78ba34e12b5bb1c36fe478ac8fc27cc83f1e66cb62915562367d6f81e9b8b7b119d8aebf53d7ccbd8e2f6debcdfc99c41f5972916c41f099f9c71c24f875e64504d8a9ab755fbcc3d64d59f2add79b5b95b73d878568267d8bd6795132c47cec1fe9a0fa6dbeb73b578cfbf638dfe6ce35e037b8ad8e39adeec2160cf7bbf72e6d35ef65b1c13fec66ced643e69836e3278c9b85456af62e112590541ff2766bd560986baa159da36cf9bc858ab3b0fabccfd719666e7af126e2401b1d17b1bb0ac8cf2798c39b3eff10f13e2349cdc7fb949bbcc4fbaced8ebb32eca8e713de7d8486e12c4f7837b1229f62f4d478ef14df308945caa4f2b07fd8efc58893c813eb9f0a66ecaa1a6f10f67cb5b55bfb44dbf2b6560c8f94dfacb8c9e9308760f8561f1d16fde9b8471f5b2cf99e30efcd8edf80de17d856cc80dace31901bc72616d56df87d8ef557de98cce230926f7773b61580f2f2dec87))))))
(br 165
(br 137
(pk 9 28 0x166cb5363f5b848444df0916a0d78ed96cf5b80efd8e332b9128f5e6f7289965937cfd1ec75b9fdc10b77611090dd7929b3d0893809d07a4555b6111a15cecbc095cfdc565c5bab9ef763f25c251f96826f0d0b41fdb5eaa837cc58aa9a63f5d92810099e82b7178a8879debd5361f8d0edd805c160dbccd337b6d2eccc3c4404f7ea095ba08089c3be60ac7008fa5c37744df0356672aa8bc09179ad64a3ab549be7e1d4df122b9dab68ae4ec64df2f65ae4c325ebd37f058cfe534dc89c95e6551a0d09c704eec31fd927e74da0b5e86a22976da3d763b05425b6338ee9b4df3946a37ddd9222b552e746790e4d762d114bb6ca3a3c765e7bc2f67db87454a36db0ad5ea5c25761f3aedf74a6cb713960f8bd2ebb65810e9286a4e2f49d26970d6492aa87)
(br 132
(pk 8 27 0x257b9cc4c7423a49b8c8725e33ef61f6459f1fefcef0de44b41c9db995c1f09f483d042d17810d0bc4b7598cd9d2b478af2bb7ee5012708797db85c9949c3bc5568483e44276f665c8ca36712f5d85d394a153ba2b19b1b8ab80a3e18e569273bc5a71cfb7e6313a537e3ef30119db8acafdb47a789be7232978e833c87af6025ee2130cb9c783f6e066d844bd6e8f15d5e2428222b4306a2103010bc7c32b931f9adc1474a839c679b8b5db64b2f18ce7360a77bdc5ab9c70cf887)
(br 172
(pk 7 23 0x46ad56f0d1d2bb3432703edb2712dbd9f0e0e5041c9ca93cc5d0d3bedf6c7e79dfce3a0fb324e59ed5c25ec74a9e71b15c95675fd7301157daee07f6c2b84a38b6864b79ae4ac0f9ca764e306b70e4aa08504ede9e0d5b87c48771c1c89f2eae57b2d80bcd75055ba3c0c07b797068382adda6bb)
(br 181
(pk 5 20 0xbc563ad91aaca391e4476fcaa89ace0ebb66cc2d6eb17f6d2fb)
(br 210
(pk 6 18 0xc3c5bf4985692806440d709599963bdecf431ccf7e10d63a9b0572af67189aeeb77d9ef1f308c96e2b9726f67)
(pk 9 25 0x19f5e4d7192aec21379c44a66bd97ab821c70df97b3c681b110a71bf85e63c256057e669aec34bc38576e0bd995476cb63b1d367bade5c5fce6e5416386efd6e71036392b9575c661127990f055dc3b38fa915367bcb92ea383f260bc87b89f66167216eec90abfd7f2563954d33edef05e73ca1c8579aa5d5e213cc7689aff7b1263437378428269aec14e86176eb39995ecba3a1c1be72bcc5eaf0509f5019470bf4a4c27875ec7c72fa953484e7634b3ab8761387bf845ea82c1ca398593ce5b72dc9c55bdb1d7f6949efc0dd8da5efbf7128ebb2164b11c45e6970c80c5e399582f2b07053ed77692372e1f938745e1b33e3708cf2262b17db86a4ce786842746640ccdefc0ff1d215c10ce56d4144c556e4722621bb30f0dde77f348cf2f5fc1dbf159cc3a0e59c9da57503958b644da494cf5e87d0788c2cbc692fbb0ce679bf2f2eb94830dc4e9323ff66379bd584cc06f70f8e6369289c93dfdece6c76c3f07c8ad64f33d1e783db1589f6fa09bc3f1a0d126d89da615b7e54db49af61f0d4355638827271d23f34e5c6de90bf7e060aa4fe61cc6dfaeacf84a3cae0a3586454caaf34dea084bd7f19e4e1dab672a99b7d7))))))
(br 132
(pk 0 0 0x0)
(br 156
(pk 9 30 0x8b80f747603fdc6ff31adbf077747696b722954354dc3e2ce5d31f5fced245270d4aa2b5d0908f2e190292e4b8cb4972563b3a1f07fdc05e6557708eed92220570b6d76e507f8786e338569a69403ece13005aec55376d837fcc1332e103dca678fa4ce7bd598f3c2e57b82c3002c7c15ef2b06c0d8e5d9774a358730e7b969dfe72e3974eb9ba36ab5b6247bcec9c93029deb8270e1f11d0dcac733972ee7bcaceaf7badf978565f43329ae4608612a9c29a89b41656823a5c938ff5dcec6707ef4c2d30aac23b2b0d8d311d8587ae1e0d9d8bc74cdca82cf0ad5b09d2e66976c419715b945e5f64c9809532b36869baef18749a46ce9a72e6f63abc0fae734decc2afaa78b43517111bc4854b3890d5d9344414de5527015f798ab97092efd476c7045f34f28264b5b97772616af2b86bcc761f25c9c8c6fdd08a5c245a1a2af32f268ec24bf77028be6ed70964ab5805997ce9747e9be2d27b2ccdaa8d3576e87cbb2f09cec0a245cce84808bc5a3f2acb86bcd376bc3319bc34aac733064f7552332af3cca199f7beff3de13c61d2f5db1e5c8224971f6baee639b88f7e7f)
(br 135
(pk 0 0 0x0)
(br 180
(pk 2 1 0x2c435)
(br 92
(pk 0 0 0x0)
(br 164
(br 137
(pk 7 27 0x17d2d99d5e8d61d1906cfb5ed621d12c3571517c487004e9ce3c9f6f74d0a3bc7424547e0b4e2d2f53c0fb6094d222e83978772ccbd76381cec01218214ade1d09b1cc7711876543b22db27b2c349c225c852f86b1ccf1937dba4f051b556d2af6bb1c547a13372acbf77)
(pk 9 34 0x10f4dc76616359eeb7435d228680ceff49834eb5dbf2f112b65b1d4e662703d313f98ac2712cbf6e07acee55c8093ad6f51b06cc3233e78f8da332f06e9e0a19b5cfb92d37728f4ba3c8fb4c8ec37083e7212f085dc36e45c296eae613d6990d1b49e560adca3d2799dbd784e748bba1c956fccfe58148873cc5f071f86b7534f3864e8f5cc141503056e97d1e563dcadbc1a0e02cd86a798553854ee10aee42a0af33887b3877964f08e39e6cdf602adc540605e2a6c3559c5e1bae12eb95b1c2bc2b933c61d86fc2758e5f55a9d722a661f630d56edfddc5d37454ab22f345ca3855edbf3789c17669deb84468e276e4af03675a6434cd17139764c25a3c9e9bb08e5736ecb2dce60a661cdf83438741f279f61dd88703a59eb77b7184287677cc2f1d031d7ef78581efec96bd87c149e1a93c61cb7ecd86bd748bd81ee7dbeb8b7d73df8c9303160cc2dc49e9a5bf9b17956144fb169221db92b0a8a3aeb5d72390706e56976c4d2f72ace1f0d53b5c8d823c2cd876dd6fb5c3ef739278169ccd8ddb430e6ad36d74d7222dceb7eea8ff7a8ee864b113bd7b2f87d1753adfaf036f7b9328389))
(pk 3 3 0x1b612dd07)))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4.result
