import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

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

private def cellTable : Nat := 0x4002be00061000263e2f84003a6001e7000298000b9ec7acf6bd47b9e980078c000c4f3bcc7a1e53def2400154f1bc47c9e18005dc00300efbbc781dd8005bc002b60008e769d93b6ec400172001c30002480087c0003ce9ba50000d800009d073ce8b9d0011239ae64004420000c729c9396e4400060e3b8d0003a38ae21d470ceab85000c9382e01d66fcebb7c771bd8005b40017e000c46e9b9376dc400116000806d9b5800521b46ccdbb650006780065400106000766b9ad800464000d60000900103800859a869cd4b4d0011434ad240004200040689a1346d01aa67cd5b3c6b19d35ece1b066e001710004a8006919865cccb2c66995362ca1bc64e000b10003f8001cc00402000546398d31ec619062cc8b150006d312c4400272001b90009f30ac218660cc3b0500079800284002c2001aa5f97d2febe1805ee000e9000702f2bc17a5dcc0aed000498004c9745ce0007b0002b80085400408b7adc5c16d2e2b6400234b5ad5000348007716859cb4acc5c96580024400320b1ac5000d08006096057cb0abc5915d800364000e2001e8569592b6ac4002b0abaad000bd8003315454caaaa4571512eaa819253e0019b000c229aa640030ca5a950007d8003e14851e00097000f580080c0004ca1a850001b282a01444fe0005a4f93d8000e4003b49da744f13928a9c4001a09ba6c519352929a400186000ac4c9318002cc000f897a5d000c725a961304ac99a55000ce8006b4003920005c4992524e9212848e0017d0009a2429012247e000ef000ae8006f11c46c8ea350006a2328c11e45c94a2d0005480045c0007a001ef001062228811243e001e04390d8007410c42c89a14451098005e4001b883a0c421058005d40029a001c5000ea202801023fc819fd0009e800320fc3ec7e9f4410f9800664003187b9ed0007b800260f43cc7a9e5000bf8002d0f03be00011001138003c0ec3ae000250000b1d2740ea39c769cd001051ca72400030719c5000231c2704004206f9bd000f21ba6e4003b06d9b5000d41b26c4001486b9ac3b8d51e26a0f834c8a9a4538d180027c000b2001a2338cd19e664001746599500069192644003ea0002300009800018c430e0021a308c1800054000145f97c300bd18a5e4003ec5d975000161725c0c62de001c62d8b58006ec000cc599642d0b1800448b02be001722b8ad8006c40036455955000328001440039600042298a514e520a828e0006e288a1800678a027c5493c2b09d18e4e40025e0010e268998003989825e00079000e012a4a40031449925000a28002709023c4891c2588d13646400276000a2228898003188821e00089000df8004d88420c42905000751024040023e001cd000e780017c0043a001fa1e8798000ac0009c3b8ec1e0758007fc0007c398e41d0710f63840003a0003b001160da364003e4358d41b8690de3407c19c3e8cc1f8650fe3208618e0016b0005e0c23040028e001b5000430ba2e05e16c2f8b50005780065c003102b8ac160550b22a06214c458a5000d38007b400096000281384d8007784c12e000441284909e2440035c2388c140458005a04410e000c100065082200420fe00085000db8000d400432002120e83980083c000641b86c0e0350761a4003f0198640f03107a184002201785d000a105a164000da001d7000f88008240000a000000982504e1202808c14845000fe0421002a07e0008c0781d8005581c06c158340f81980053c002cc0b82d000b202a0a40016e0014b0004d0220801203c0981d000b18003940014c058140300980054c001c40380c0200501a0201800c2880434001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x120040500000000000000000000000000000000, 0x59400a00000000000000000000000000000000) ∧
    ClosedState 279 (0x40020040501000000000000000000000000000000, 0x159400a00000000000000000000000000000000) ∧
    ClosedState 279 (0x48020040500000000000000000000000000000000, 0x159400a01000000000000000000000000000000) ∧
    ClosedState 279 (0x10040020040500000000000000000000000000000000, 0x8159400a01000000000000000000000000000000) ∧
    ClosedState 279 (0x140020040500000000000000000000000000000000, 0x10008159400a01000000000000000000000000000000) ∧
    ClosedState 279 (0x100040020040500000000000000000000000000000000, 0x10108159400a01000000000000000000000000000000) :=
⟨(br 120
(br 158
(br 153
(pk 8 34 0xff69c050f50a39dfb610ffdc8072d37297989439afd68d1f8c2b4368d32f6da7168a77cb54386c048ea15ff16eb9968311c26ff94db13811fcb111fdcb194bcf853ffad03d6f01477c8c730632114dd9d7584e7af311dcb8c833aa350e3f6e865963f551ddca1f0e51d0e0f94bfdc4729fa3447ef6b906e309cf57e718239569c6ac87297fa5c01db728920b51fbd2555f975571ff7c0982ff38b5d7f862dffee51330cff476d)
(br 181
(pk 9 36 0x238f4d4c1a5353d7494f08875275a8eeb2db3a2df556b3db9a029755ff88c978d318fc71329f0b4f51dd54fb5e234ba6e41b3aeb55ad625a347e853183fae03a8e633b80896eaad60fb5c463f6751a7b61ef04aac1f319c4654f0dd1aef49fcc1f624c194eb5a9eeab5de6d7ad11bac4b6748307cf6ab1f9e95948ebd733c4c3b7c7b375842cc685594b8ca4e9ba7cea0f86edf29468fd0fda02de965726312cf621068026ae44b3dad693a9e636ddfa1baacf4eb7d05884062b5e199f51f734dbea937092346837de438cefa67d4a213f042231632d7b9aeaad2c743f232395e862ee929990941a7ac252e4652349d1aeff327ceee4b6cd784c50b5fa5780d12d084e757e72e29cfb095ad9d7592e7eef55957e62391d9cb295deff0dca45632436d9afcf13)
(br 97
(pk 8 22 0x11d048265a392e7e24b655f5f791d84ba12b7dd672ab79fa8e59d6e861b28e6d559ead46abe1680a3983374aaab36bacb60b3d5ad9ee4739d098e78ffc0c713fe55ef84ebf04cdc56f67f91c133bb7d7e24ba72392a9ebd824f60433ea2ac133b0a77c6a91b5de7daadf2213967a09eafc12b413ff23dbc39ff25cac8e09166d09b50ac2744be4ca8e099fbad568da7859cf13ae658f6a436658110a157e6589375ae092aa156825b47b5d0599d884d4ca7eff956165da78bb9d38d371920d5f295f88424921b30bfdb77c9f5971a9c2dc2131a099e731d3709d7e4dc6d1aafb9ed)
(br 216
(pk 7 19 0x20e0983488fd2e83e5a3f0ddaee31ed07bc24f34fc68a5dad7ff1f73583eb363252a12196c853e7af551f7b6ba4edc8af2bdcaad695483257f7a3fa7d0f15bcce377592375c174293b29ea804df825a1baca34ff7a1189679dcaad73997)
(pk 9 29 0x149da252e917fb8ce5048ea50ca4796239baef0da94aab4ed6582264a4fad384c58dd1b87f2962bfdaf3ffb48a26f36a05888ca7de669c084e8c16455a87d93d229090e6ff0beb4f93f65a7cf125461fc5816246434f5cd754210b134dcc341b8d567ff6afde609971b4122f7cf325df6b64b85a6c8738e5ebe4b88c7faf1837fb2de67ad71b9be3ce5d0fac158904c16598637318cbcd7e3fbaddb298d75b21f796b8da79c8b099eac968fe5d19611ccdc837aa5c2714bb69522afa08ac460472e86ff43aae6539107e60b211942d49db461932cf822022676b7476899aaa887234bbd25c476423044b55f61b5eb1d15bfa64f442b224eda94a5cda2c16cb29569ba553d31f8eac16e115974c9e9db1aeb57cfb630c6eddf18f8cc196a357e5b4d61b975ff4f05246ff52baeaccaf50d9764e02c263fb7c1f214ce8d2eafc36e4653753d2709c56f55931abec2a70ac0f96cb9f821132931a9e93ac8c88c569746892941686212d6de40f2734d6fdd29ffd657e0fa9e2966e247e2bef7b)))))
(br 182
(br 121
(pk 9 30 0x1052a10b5f4a52d18e7d4b3471e8dc1b915691b862f885d50d9d49295438d5ef2891f79b57edeafe9d4a4ff4941392af19e0c7b79b34225fdfa49dad80b6b085f66fe67814ae7c2d89db2f70dd0ea37f5d56bd3386b2915925b6cf33fcc0c33ab437b1deaab69a8f86b55c7a17c89a86e3287d7bbf9cb3eb78421acea2f28c43af35e274aaeab35f7be7810c7b97873394fa6e05de4ab8d78dd0fcbc909b052ac373de547457bce93b51f3957c8eb786b551a610c89a624375ab7a8d6c5555aaed7ed9bcff48bd4193ca374108d068c23b5f59142522a32676a0448c8ef4cdf55a70851b6f2911c42828af523aefeab55c8769ebd22af9bc07b908d2a4717bfc26cdb62ce50176d9b3bafd4d6b308d662de501b3c91051bf8c8e6a79ad8842ec85b0210bb948de3dcce9f08947148af42f2bdc9597a5af01a7e543d2fb3255bf946231acaa2ae79ca56db130b4de5b67614e377f8129bc5acda9d4f412d911c44ffdb4f9b6264f84c08b4c85bfeaa3ce37597709d17ad16d2a349a2108a45b653af06ea5491c417fe127709b95867b041bf5ecedd6c355a7d6f593d3938abe12ff1c86fd7b0d3e137f9dc117f465e84c13946f2ae7)
(br 161
(pk 9 26 0x1223edb3a24f982f3856251dd1873f3b33a41b37714367748122fdbff0cebc8b4a6d8cb9c87e50de218b450186fe7300ed916ad64872ce210c07045617864fdcf33e9446b5d19426be08fe03336ee7155ccb021bd55caffe48ee82b61e90cfa9fcb509ca643f9583e6faa9c4cb12030c810996dec72e5a28dca35ddb2195e2f2dbcc22cd8267c0617898deab159756459cdcbb66493c47cec270cb8847122ef29f3fe3cd3699c276ceb09eeaac56e39e0cbdb1f7faaa8db4163f8fd5fa080d42470910c0b0c36db2d6aaff52b97d4771243eeed844db7ab63f83d01754d942b73e085ea2899ea8645378f73d5704d9e2ffa412a676d8de3191b686f099f4254f90de904c8cf60740d193e231bc879667826419b87302bd4bc722f1265fa42fe534f4217b6d56938459b11a86ae7a9f4dbaba29cfc636a8d9eba2cd31b6eeb64316e7cdb6d41659979e4928cde0773)
(br 171
(br 106
(pk 7 23 0x1f4d4662997b653df4ee4ce35bfe0cbdc906b1782ade179a9dd4a57ad875d5e6e1cc0a7d6dd985e6e9b42fcb51a0bd54a8a869382fdb47053d69dad2f1951afd33a0a4e0523bec467f8988e5b24ec492be6735abb92712af35a4e6982933b95984ccd2676d7a9bca152acebe50d917566fd81e75acc6d6394ea51184d278d)
(br 101
(pk 8 24 0x127ccdd435bc8eab96d9e0be0890ad57ddfd6f59a10df14cb9f10d278b24225350082b9f394bd04dd59927a6c35a9565dc7713124f35b09ff46d21fa82ee157d6f674cd32decfb50a9e6e96acc1424f0523a6b286cc87644d8f32b9fd30aacbc3d61311cb56c25db5923ad72815fd48837b6714101219ab0dbe111ed4396599f14305cb2a1339aa5668f6aa65e17386da480aeea56995a8d2a6a69a6cb49f028adf622b356c7bb323)
(pk 9 35 0x22b6917d582af312b0d685fc924f10ed892374a8f3f5a35291d09eea9bab53dddfd4a1b9279d59da5442a3b2b65780567fa013cd14fad314f730dd2a0968cb22fe3e90bb955a75297c28d6d730d657acde6922f0307b816d680f6d7352a1d4742f386b7245f3a95efe9def758e0b2b6b1d5f773d95e216d39c1d0dc067d4a83e8aa32a888f3dbab964923bbecaabf67c77cb1eb66ac91f9bfaaecb3a9245e57ea6e474fb92597da1c8de92187c88b6cbce48e10ff4a32fa2a67659bc771dd2542562cad8dedb1f5645bbdd63973023b918bebf56a945b6d0df4646aab2cea117a4576f002f9ad006fd3702a1cbd2ab23bd1973fe91d00ba8b5ba825cce7a14f8b1fe53dca77f46f5181adbce2d9dcea2f3b63cd6c6491c8d963daa8b74a2b6a1b5662139a77b9a54f4d1a7d64218a3b9cec247573e485fb6b659017d8cd550da05468a866d9bc5626285e6cbdb099dce221cf)))
(br 157
(pk 6 32 0x87c657ad6668af36c7c7f5a0ddcaf388d8f8fe2b17d577d1fbcd3e378e4c80dfd50af7099d4e577169ddbdbe23abe75676bf5cd66df5bce45eda39db0586edd31a1d460255)
(br 162
(pk 5 19 0x21ae6cb9b9ba9ad4a713685e9ad070c735653a4e2c462b01a7de61b796cc9bd9)
(br 169
(pk 7 20 0x38d684d0aa57ecf745eba4dd0167ae61b2c87dce7a05abc23fadeafa856491c2c373a94471bf2cc236613fade252874ed798fd1867896177cc330c6d9d9f426f3abeb7815af3ddb37458ebdf5d10ae76306ce27e5539)
(pk 9 36 0x1ae9b08735bcbaf6bf5a7afeb6cee02556bd4202f9ad65b3ead453523954c39e2dbbbfa1324f6761ec265de5bf6d03c2df2fec6db3f954b0e32d1f7cbcca8c46368dca50d7fe08e940a47710bdc8b591c36b33af290db6668678ebeb98da87519370d7951cba65b3653baa2334e421b0ae71aeac9cbd7fe8709a8d862ea6eda23b746e197ca578731b9b51446753746426a33354a86b308eb3d336afcf7be1790cda7543dcc03a3732d0c1ba39d4dde551acd736f9c92361828052f43ae6957ecdac32e88ce25387c1778c2637658574a8dd329b845d6b307c65a5436c35091c267543f287d7b55c6f197f50edf5293a6e81e92fd9e97b9ca785f7336acdbebba0f90ee723bac869b815c82f4dc27cad33ba8cea87369c9c41fc20b44493caa5af9cab99bbb62ce53d8f6e4aa951fa6e87ab1be8e71aaceaf9028ca949adf632447a1157c605099baf661ae9661f09d472f162d7fed8f4bae7911b7a6b1d49caf69c335737f4dd5f23a9e3da1a7c46b99c42f4de94061306f55ce29f5911abe473292ff2b)))))))
(br 190
(br 62
(br 162
(pk 7 21 0x114b52a3f18eeb7280c563350c03dd6539067d879dccd1f53e563d3b9185b9230ad6faff6cdb43255ccb87f3bbfadb1196afe6ece8737542c7f2e11a0d86eb3932ab93f663791594b5fac464185355d27693a67f3)
(br 188
(pk 5 12 0x5a4e60a62d2aa305e1192079cedf0b76a44eb8557c75822bffc64c720dc82f8d9d)
(br 181
(pk 7 26 0x263b9633a0b91cc2a1c33d65d7abfcb997f7e73dcdf28532e09b443d6259399979d2ea9134fdaee6a7c26ceaf18fc6294dcc9972948d1529c53270e5d6648fcbaf5410ce9b8c7419374d9d0e3f67529a4e2590653a2a92b5ce287bfc1478b91cd5fc72da259eaf673b5ebe028fcbaeb2b)
(pk 9 29 0x1966e9f4ee052e6a557109690e1edb0579bc979f61a53b9a1e2155f8c3f594e337c53164383fae3d36b7d84c9592c3a78b1d6680a6f01a6723878cbcdd33abd3e6513766c9471cb91cc8ca5cd5fd616a1bc61e36d69c4aa6d4a80b7319cd254578a9587cc47418f37f5e90cc918e328b9bae582e2886659d05b69eaaaf10645a2d186bfdcd95e243518fe87bcee305c54fe799e064519975279d3c328b1979864e48b99c99ec728ec74ebaf82e8fa7c11550654fa90279e2af972e67b050def595085736d91dff147e37e58e9f78a5c08f6f12c7325a8d52ebf28fc52b4a30f881a0ae342c8f6b91582341b3a710b48c363ff108c8fa749477349d276a3ee6baa78cba7c7b051da0bfe11c5a650620e5dff4a75ab25fe4702b95fa3afb456af1fbb9bac0a3f4db3252ebf18020565015fa1dd5335c6eb754bdcdbe21488bbfe7111955aecea954675bd9967b32f15214a83cb0f646a4e27a4055251fddaff08f8c71e1eb3c4f7225cd4a7b7899b276335c963cce718288e6f51f173e39717a626eca6d27349ca76741f3353e0557d22f1353c70c83718a4c8fcba829536d68ebe6e7))))
(br 54
(pk 8 27 0xbbe3ee44df0b48f182265570cc3885ae3d29738fbdb169ef88d77d9e0c3676fbc4c64ce6f650e5ea99482648e2d7b887639da2632835e8b1df7e606822cbae0b76ad605f510e8f9253241679a191dae0d1ac208a60b9b91df6137a8fcdfe5c43755e60d79d6b520315e32dda7df28fe0561ad37466676ba8c51cce8e66b8c59a715fe2cd8ccb8276396ba3e71818ed6bb8d6a8cea52cb09a5fcc79ad77f58e834ea112951a8fa19bc1304c4af358e90ca413ed4ce7569c070f721957336a8d4a4adf40aa5c5cdbfb9aabb5ce7e33ee2a00865e89b9a230b30c5416fb55dc76614efb9585cd10e1eab8daa34ab090c2c644e3487b3a027af31f94aae3204e1e97232b)
(br 162
(pk 0 0 0x0)
(br 154
(pk 5 17 0x1b99ed4f5294e3f674e26749094bca48bb491afeb8cbfe24eca3f4ff8acb8c23e97)
(br 94
(pk 9 30 0xa45bda57d4b226176dcd061ecaa4e539bfa2a668fc3653e214f6ff99d33e0dea55f3d82853da774119173eb32deb5e6d7673b9ec0d323c7b426aa195a33b132d77f49db4e0884f5ebf75c6b3b5f6453b5733d75057739db86298772bc4f63d9e291528983411457a3db5e44f7952d050bcd8ebfa2dbf5277ae012a9afd73bafd029ceb9f672673b427e6e549d84a64715f85263f6e1b1c768c9bcaf1e6afd704c6c0a48f5925bf74c1bc32fb059f72293b88557374647e5d389ab5d5f2d48bb5fe2da5b216f88c757dbe7148a95da07bff949b4866108a45daf152a0572da6e6fd674a70e693aae48a0d3671928a8de15ef5a68732e45ea3936b365d57df20fa55733b9e9cef520f2a75fe5acafc33ac831cb0678cdc2225939873192a4dd4555729e6706f5291674a0b3a323e669f625b7921acd15051605a283eb2d72113a118deb485876f809b4d3cb125d3fff130ecc37c3cd30521ae673805d78222a2fd4b9bc54adb0feb3252e6ee9f1de1e3b91bd4f412991e9bcaa8252afd0a7d1678eba947)
(pk 8 26 0x336384e94861102baca4dadb2454bda2c323590f3f2465c4197b992aa53d368ff944d51acfd5c88d65572e855a55cd05da6d713aa1bf4d2a97729ce3f256094bea2334cf4e75faf929d0f0da9590deba2beaffe290ae45b99750f219cef541598fc82639f695c230c97b9b90fda51cf6b6dae73afd64ff91119dae58aaaf5f0c7334299f63f5987349d6446abf88ee7ab2110e315742c17573c42cc9e36f14bc4638c9494afa3186f5e32a1ce1f2920829c746916deb8166fd347))))))
(br 94
(br 164
(br 206
(pk 8 27 0x14df86b13049a31d5f0d8b31af941ac675af5fd863aa6e860ba79f60b7a2c7b3798a44d3399735bd43757cf522de54ff9394274c6dcdc96fe865edbd51eed37984c04dbca530e3d90cd59edf4a86e6e9684daf7995405fb48bfaf54389cb9958b9e7bf691051f92765255ca14db5e53ca7a72fa9dfddc566bc9cac74860280fa41a552446b0fe61cda607c11678253fb365a0d79f28f31f8d6160ddb55cb1df66d8116ebc3dad211f6e5d30acdaaa01797d66704a95131f212c7dfb48b4dbedadd32393b9ebfa3f7284daf1ea96d824c74ce05ff2cc1b8149cc4b3a9ef29cba66bdc8c9caff2136ebe7fe6cff59c100fd4d3b78373d02ca92aab8fc27294386ee72543713d7)
(pk 9 27 0x1b664370742187e52ea45be3eca789904f74153c186ce1d2de5e62585358f69cd7332c5fa0cddd3b0e97ed63f286718e1cd4f5aade54a419398b06fea7887bb1cca6b2e9587dafd7a9062d1c6bfa548b4242df3957884c5ada3c4c9e8f75e2d55c275c428e3b96b5cac7b13a7b2a9915b3daefb163a7df2873cb37f07309813ccb36a90db338c91f6c5bb99cae9d90e056d8c886670ce1223d5ccd35d4973cb21c7303f7e8b1542daeab949a74892382ee74ba635ea55fa9e21e532ddc04dd2a9b41ba5573619ca69829cb3c7d8172df33380fb5fcaf458f44c99cf41b82b6ca7b375ce585267fe9a77e8f40af9f50d7a7bd954da0e8732da45736135e27fe19536b36c1e2b4c814eefda3e986ea78fc39d4f3aa1c42d3327a77017ec6be28a5d3743769ad16b75a7453e94396f39b273caf0ccdccf2dfd9b77e80ddb0269bba14256de534cbae5b987291c445be3a6876f86cab5f1ab4c377a50fb58da26291f66e96a6fcb4a29f5185bfca3f69db66e80bc5fb2aae65d48c11a702948dde2872a85bca8e2139ce5db33b35b30e735479121fd41bae8e783ae4b))
(br 172
(br 230
(pk 9 27 0x7881ee5631985f678e9f29ca260dd4ad39ba558721c376fa5311a49a66fe7c29cbe90ad3669d3c1b5df4d35975ea659fd9e11ad21e670a66e8b0ac308ddf62be57a82a4a672df69b9756653a4e4e9a665cce8a556318fd2777a82263050100ac665bed25230c73ee9e131bf9577d95811d30b15a6c55df68715b1f0d9c3a5bc93605491217c23e56766ea94e5cf9f244bfe5041e9adf1029672aa52a8532be05eab9bd0ba2732ce9958939cf57a72b4c242b8dd22394486ed54bae0656837788490ee76f8b2af2a2df56dcce35eb5ea5d439baa55fb7db6f455c5e58a7bd45b3cdd755cc53f4d55662b318c8f84cde3d52ae65a161ee9ae6b2829d0913e227a823ee44d763051bd6c5932c8d8cd3052e8b39e02c273dcc94e6e93906cccff494e69dfa7a05331dcc64815cb6b9b5275988da72501499db4966b9bc851631ad80a92899e34a1ba9)
(br 198
(pk 9 29 0x1dfcf5130f38a1dbec2e536996a48ca7a1f02a3d013d571e8116dafb602e78f4a46484a6eb2c5664928aca446737e9ae2d3d23783122b7a6133a29d566727e0d83698140725a108c4ce9229368dbca5ab7923ae5395c95a65b0c9cf50864d990f3a4051180da766d156f355cc027ac74a84424298c92c7d36bc8ee5b1901509af2d36fe592ca6769d8ed72c735dca12b3e2464cf02a0943c7f58e920266777f6f2d3b3965b7d86494ec90432f06723e14db2433b1f3578966448c523a46fed793ecefe164823ae02b929d7e996957ae0c87255aef4a7391f7338fbcb158b6a4013d7e85a4672553d3339ba64b1f4ccdebadf2557e4ecefe0fbd5be714a67d5aae509584e7374093dd358e7d6139c5f5a6acb32d4ae66f07723456d2872cf405b7a9e36fa4d59e6e99b09d729fa62d80a46e514cdd4f29c6716cf6e6007420a324fb6bd99ae6f9f)
(pk 8 25 0x169b5f62cfdb062be53124666ce58e560370e4173f2837c2916fb4c7dcd9c69ed95cce3552cf925029a66480a86eb329d4bc74ce25253e1c639cb2534e7dfb0e949d6626c56f4a482d01534f7940a9833247db8334c33367af85a1aad6ff8885b614d0e0ddcf338ad66553757334d49bcd31309b1ba086d86216dacc1a394ac42b319270683e90d65d55c73ca678e981bf19129f4a089d50e213548a29eb6d662ca75c59eb8fb05616fc3ce5295b695d7295ccb4fc1858deb63ec013da62b5fa70687f7f598fb08eb863a912628f44c7ab6028d9c866ed9)))
(br 186
(pk 9 28 0x1b88d275ad85b629bf7f46412db356bbccf69507d5738b5e1e7080b73016c96959ca2b4195f13846abb5e13389b5864441ae625341c7b8fd7e84eb1d2bc5fcfc9c36df89883107ca466dc8f8824580315a0c13b952a46fd9743620d4e19c4b49d8fc2491009b641c8c55bcae60fb5e710ce48e112c14028957c6e38bc4baa57e95e1b5733747e8712c21b974a4e29113048fdb6f909c36df0dd4f488a7c3d657ed7da6a53a533eca427e2e53b44e7adb368598d8f974f6fdb08df23915092b6b3b41491eb49ecc42814f4eed759b1b942d8424263b573536b7200b0828da2601121ae42dbeb09de0a90ee216d9f9b790ce02be46e00b0afd4322ed33415ed6714cede54f72b6c33ebf82602d3d8306fed3073e1839eea409a953887b5bfa53b90a56383dfaeae29e04ade3fe57ce2394ac1311d7d6f65a0c71211c6532be3381184e2a15d255acfb4196b3f0f8e3731c55e4d7276fa4471ff27e0542aae64281537f3ec87e57220d5f2dae6912bdff5709a5)
(pk 9 35 0x2d74f77f3ba7e67191f40aac7537193836f2813c59b1ad9af22db7f2bc6bc11326cd7318164a2cd6d48b6334173a4051ac29dadacc783ce9219af2a147b95ea786b58ea57f84e530de4105218c949587cc768cb1dfa0e759d8e194f9b596b989199fb67b907fac3b598fc3afd29c86f10979bece53cd853750a441bda5b3bd4535e0d01d714ad89bdb394f6db50a9e0626d9e361e6eaa5ae0d5ad4f4dddc3b837cd6380aa5af7f4867ab5a1dafea2eec158e31cf50e79a948834253216ddd9687297f4a7e790cd44391037db375af4e14fa4f7bf8524331ceda793676e16da85a7b1d3d5fe12b9b2d0e0ce1929c42df09055accb94c03029ee872a93aff6ba9173413fc4f29aa1d5f2bfb4823de58d87e9cf23338ff3e84a2bd548a74a61b7ed0a7a09050c7ff7f6e6af9552ad73fa558257cc8db2241a7864050c4fac3ac3333c145cb6bdfe713d61bd4ed16c1d71ce7d02b95159d906d7bd548cbe5388496e787a21c17a8156b6df5a2b7969c363da796ee6f11774e71999e94e57a9f65b1bde2da2dc86e8a896b223))))
(br 154
(pk 8 32 0x135bac24ebb994a9e81558eab86b3a5c740a0379a84e0d2543ce537bc486970d67a9ea54865a1dfd69eb372ea79bc37818279443b1c91f7a542ab9e291519b50e521bd338916fa99e526d51d5d4248fbd364feb1f3972cee7d51886b4c8e5247dc74a71bd577a4867dd9029796334c6f19c7e1489aae3790c3591de6972f254b5d1adee5679a96bd504247ef10d62f31eb8efec6437a59d118671ff24a179a6c952d369f4d54a7da1cabb0b1cba1de94a621fc4c8c74f2e81e4cefb33527799648c7def2e4abe130a69ac4812c6c291725e613119f60ace809873bb19b5caa52a8c6e5c202936c322825d6fa96b83eed3dad6d38a89b8d)
(br 86
(br 222
(br 196
(pk 8 29 0x1a6c21b58ea359b7d86eb3da1cbdae711aae910ae6cd9f445ae5edb439eb4edf38f2877f53f94bd42fe90c42370b4f5fd0d587950a7d0dc6f518886b2f21b6c2687ae747c833eea82f470bdae9b89dc27b0bc6e87e53fbc677f07a1eeaa7cc6922551cda719134ec8db471669ae6eb522d139caa79556f4aa8fac77546f67671599496a8c3741590b0bf5d6b31fa84171ad6df2f75f2be50a1b5181e13947ea6338aca7cfc6b96a08cf2a9e07a8d733ad48535909cc67148f99e9ed)
(pk 9 41 0x127b0d6bf64d43867674367b799e34a39c15e74c364336b1f475988ee73db3a9bad3e61cd3b9873a7837495aa5e6bc69a6a47b11d6ae7b65989d271fb274bc2703d7338983674f6dfe31486e93b8c1babfac21e95b61b3da35be715cd0b4f758a62d6694f334b333047f44ec8582dd307d3738b0a55869f4149dc68746f2dac472cf5e1e13a5a43acd2a914575c9ac6eb55841cc1b8a8b6cf4c33b62eb0a4a3b7cf63d82eb7ec42b9a2b0c366e9c4badb369ed1ee82a56743366a3e9bb7d0e6f6984c05d6879dc17ad7bca23a5c4e11d23f644922abd9d1bcf6b9baab3411653d0e9120ef9c5c6c231fcccd7d859e9b95fb0dd5f52a0a9e64a142cfb24f6b18eeaa5ccd4ddc687f68c25edb5ccb5da66ad61bfa87a2272a48dbd352823d1617f9bb684a7829ad190d9494be6eb396cc53da298d11c4ef55384397b4f63a17b5d2edb4d6b309dea93899256542ed71a6e9f3f16614cbaeb6753743bd1250549cbea72b4d2a32f537ad6e311e7ccd755e68d49c7eed63))
(br 214
(pk 9 28 0x5785226a5b1cceb3502bca8213abe75427fe1b43a554a5bfbf8ca7dc9047fc8e9829735983c48e9ed92ae729ceafa904f5e57183e714dc654a2bd57d31c828e61dda6694e41b3a79374934d7320f29ce53a1d2759a459d631c8dfc4cde1cbd217947366394e9ce07afce24175a54277c9b436bf7699cceb414b935caf929cba05ff43ab255711bec57b952e53f8ca1051b821ffd08c15194e29f2eaf23237b904dce877352711b8ca11b9f8f4973794bd5ffc915405a6db06f3de5325cd9ac303d0a0290ba666acc0f0148fc9ca372e7fd06ffe7290baaa3146738881e72a5109737281ea3529f6d307debfc12f547add0b5fec3f2724acf7971cfb62c1375f2a7c8dc214a957fc73660de44c30df4c21b78f6bea33abb7ae728ea89b4d4637be40b7348b5d043703c654aa4bced30ca6086c9ba4842af03c834f2e6a7186e55f42bb52f4a178c372f4dbca1cc6691a4e20bd638d)
(br 162
(pk 7 26 0x173772e7ca230dcaa2972f9b5d4f4b9ca14dbea30ddea4e5ccf4c71c992291b09c04d4b6c2ecfb4bf538245f0e72a1cfced0798fac927edbeed61abe1263674a703d0ef90da9e8aa7c461cd2766a95c9)
(br 98
(pk 6 20 0x1e91c366e8155736848af77f477185372b4ee6cbac8c9c766a3e0882ad768b5c6f39b5549bb34a4a3564ae6f13ed276339aae1cd2759f982999bea3f)
(br 230
(pk 7 23 0xa5840a70415fb57c371f64dc17940539e53014a1e53f1aa8e4453a65e4dc0b0e2349c417a52a17aa7c520a11f99d766668fd8c57a4805f309f6acda63d7383e939398fd466d4dca72ebd7ac8edf0bc6e0bcf7ade6539755f6fc3bb5e249a787a53d6bdce749dc93ec3778a7d4f24bcc1ea5)
(br 192
(pk 6 24 0x163947cee4aaab5daff89b01e664ec09ebbd6d92bcd00e8288e9cbc051dc4cf5a7878fbed55d64a7af750b3a4db9a7dcbb8fada69b9252778a953e23)
(br 198
(pk 8 24 0x8c0a2e643b0f182985eb4c0f022ee7aa473d8e5096a854a0bfadf4380923f734aa8d249ba08a753ca11a1e8608deabc69c8bed1cf677f3bfb53bfed8c9f6a1721cbecc1a85a66680cf519236db086c2521f88f19b87324ac74a671919ec94f95d6ed067d31d05464b7ce4c1a383c7a522339323e396689511bd7d8650ec8f9cab99dc647d647d29abe6dc17a8fba6da49f68749d873f30f6849772b5c1436c31c894390fa666d3d9d064ee1ac53374a969eac7a106bb1d14abc46eb285a66480f7dbb5e672e3b3)
(br 164
(pk 9 24 0x5195f7a04b5dcdb1d4293b3d37d486ffe598594e106eff37d49ef94b986c26ce8ca6eaf83cefe3399a728da17ff0e4dcafe32055b607986e643735a749dcb80a6bf61a1ffcf4ce8dec74ba6e66d3c3aa62b7c36a542853eb6a9e3d16a3eb79abfa433fd6947cdb86950454fa314c39ca648ae5352dd73faea84cda0949d8883e3944d48639947bb0d2a6deba1dc763a43a537f4872ee4578251306e353fc4d46354303c494a1c77db95fc12aa2db78ef0f50857cafef4135f29e1ccc88f77dcb9ae11f0e91358326b4d93999ae343c398cfe62097f737aa5daedb045544cb9a9e32d718e52af9ce7a13bd58f80fdf28e45bc8d0570bb94f1b54f2db339cc3b9a8dea1386f299852e12875fa74d9236e509bb1d350959b3e8c8f86ce1b2186b36d4af7191363bf294bce323e87bd3e6033cdae1b809d57a87519aade323f27617c60a5cce585d3)
(pk 8 27 0xa780a3f56b5cd54676a908a5609db5f43887227990e5d377209918db9389c7fa916c14a9b55f0a77e48879d18ca4ed2ee36dc1739d027b66fb6a6e874aa8fd46bfff94813a7a6e52e43a4822357f8ced8703ce3bf38db7ea05b31e6094129089e74fdb3548b929cfb675661cd3749dcd4bd08b7899de1e36c64042e092ed483845b5f1feb41a32526d9143b9c6a3cddd0f0b350169e5a1cd274dc0113b37344687127aa1e032bc461cd2709e120d7d64f508cb805f77307316e65aa348bd0c225c97382ff3ec3d9b529849ce9bb95ad7027e6d3b3438e5ea4fca09a9e37)))))))))
(br 162
(pk 1 0 0x16b)
(br 78
(pk 9 36 0x39ca7814dac2afb90bc0b0566cfa9f770113f96f7950e65a5ffc09f1df496f294875c2fdb0fa0355d42ff73bfa216d84e69adfb7f9cabee32f1687495e96be18cb6bf2816ccf485955b7da3976b5c1e1cdcd661bfa9da7b91295911802dcdb63be15bdfd194a97997fed72aa8ce27f8c9c7b472155b7fe440e86f728ab4e42f2837ff43973a32aa46949152b945e39b9d7f4c2a97c3cb9b95b67db4c4207946af65a2b93ec25b659899073a5381e669ce6746e911693b9a3348c93f990618fc62e62d7ed339c25225241bcd2719cf3053d30f0f4820ab5b4d63a65f29ca4da972813ca7abc37f05e359b9a93d0805db7988dae060b0f6e7eab58c9f61304fb463a6749c46728de5c10f69dcda13b2d2abf20c05c69750806e67acdb6c64730cd5ca7849f6b1d0ea350b6ce765b4c467e43d7e9495e86088160599cf43fbbade7d2bf2cb343010e645ff374aa6d0c898ee55f532c6e108442753d86771fe8ca1d30182be6736cefd53eb5fc63a8dca7550d143fade3a9090c4c5aae0301b9805e56df98cb73a29b5eacd86e1cc7ab7dccb99ea1c4dfe09ff413030ca1cb978e513b3d647)
(pk 8 36 0x729b5eac33786d04e0c64a5347b887e9239bf9055ee3a037216bb547cde433e9dd3e2f30f58eab92e5364739c9324623904a7977cc24b90dc87355d86fb09551c158e6fd714a5e1c71a0b9daf2215e07cdc43dcbe52a73a3a4e8a88d576ba1fc4594701f013ba1e6e9f4544693cb8900b2eb1c9757b341672c24ee026e9692eac905efecd9d4427d3d47179a1125334150f591f1927da5fcc7d9fb3ac621c87cdc39b6cf58dc953c4b76b5d151bd3e23bec29bcc63a4ece88c0ab5d984c2c5ed3)))))))))
(br 181
(br 119
(br 221
(br 102
(br 156
(pk 8 25 0x2f72f91f6c12b5e2993c6ca763ddd9b6041b3ba5ff89affe69f9cbdc6e36ffdb5d9c79dfc12fc5fcf76893ddc2fcbe473dd67a0a4f79df4bf3d6fa09b4c8a17d18f6d63bb3bf649e6dd9799af32327edb9cee3cefbbb1de28bcda8d7f892aef31e43ceb9ecfbbb5d9d3f0e0d4535fce06be8c9aea76af98fc135dce17b6925ff6a0f44a5946ef9f50f7e7381df10dc26f27892177667b51ed7c1dddb356d752fcda02129ba1d57614122afd738658c7dd7b760cc522be9276f7ee193dbc517ce6ef3cd3013118db4b35636c2b7c53c39e71a3d369e5d5ff73)
(br 106
(pk 8 21 0x627255cee738936da8e6856b3cff71d78cea993dd5de471d7c4b9beeda5cde992091d427bd7f749ceb9bbc5d524bce096d3aa373ed57650e54a348ea5354191e04badfa47f885d1b663a849b491f0dc8f441b9051e54a3e6fb64fdc2fe9c6adb93b0ea65ce025fbefd579cfb9f775d79dce31b9af49189eccf3519095e79bb6d1e8637ceedb7c9be0edfb8d0e1bba893e77a3777e3344bc53b8a3ec244736a9da4eb5a6e95558a76c5bb2e6b21b94bd3bc1be38d9f)
(pk 9 24 0x3e9e88352ae6a2ea290d37cfd4d63aa8d9b8c63563ac104ca9dad4ed0dcf4ee2f020bf279a993e94dadf18e342f7b235e9924e18ef98eeb5e17dd44eca67a646f71d1955e197d678e3416fa94c86e06758c9e72f80c6fa239afa1bf688dab0d8494e258de7dac751e1a358c5831e95e5ff586e8a6bae3d96b364ca6c284f35deb7dc84b1c97c786f97f5bc64e392fcbceade43398891277b358ed72c6390cc398b76633d8c7ae4ea0c1bb063d3eef68f617fbb5e225983ab02fa95c85f46d1eb06a6b3ce4e8a944c6cc835771d2e6046f769835235d737a42b14d78d091927312c93d09ecbf1776a6b319079db1cdf474f9273909b7e8edf0cd58a52a3f41acc53b60ffeefda94a566f06196df19f60367fbf1dac62df3d8f69a725e291902789f723a6d662f3edc649ed64fb9cc04f45f57f5e51b9abc20e5fdfb0dc9a02b5ac8f8fd319b7ae6bf191e3c2fbc50e9f558e4cb5ea50e4c4054a4e6a9f739bc55f47ba82776511b81b8929477ff67d31ec377191cddc122dcc5ad8dce21e94370950a880d66f347b6fbca40df10357e26a9d323d3f5671c69d519fbd9)))
(br 158
(br 114
(pk 7 24 0xe86d1dbca6b6750e8aad6258efe8ec6097d97edf3f0cbd04bd8246e63e3f429e84a3fe129528c7c6ffc6fa955f22ff994e77211f05d13190639e69f6b2de5e7d60580e4a878feb4539f6ff63eeb3dfc93726e8e05677bc052d1fc1)
(br 116
(pk 7 25 0x16b35428fd75a1c1d39c8731c377cb7cf38239bf5359ff270da9e6326efb0c70516b827e2d393fdec7ba557c4b418f1ee9bec69ba386afb7c85a0abeeb1928d28d3d2712094789cf9a12f4e1d2cea6b2b)
(pk 9 30 0x36349ec7bbcf6a2ab20ad16b9c0555f58b46e5ad1fe911d3f1418ed2f3b703a2b6143a2bb4373ecfc2d67bef0f7793e56eb675e6246756c687559191ce8b6e231fabe5beda1c87d77aa530b7c3ca3bb573047bf046b4a833fc617b42add9d35395943c7e5a096bed730997a8752daa75688c3565cc47bf4142a977c25dc06b9cd7e4b23fc0ab7ab19529b68e99c365f1fa1c2437cf034efe0abcd4b6abfcf6c7df217f6e87397fbdab6786c267c3f09169dd3d3a9c904b47f79895a72be533e8a85420e094e8a7393c12fb0f34e67ae7fc82ff8f3fc6e396f93e9cd84c6fda3816536c7d8951eebff2bcfb616bd1483294161a356e8723a7debe4df3223d11e94615d43dff41b5bb4074e4369ad948e7ddf9d74a1b886196de2b3df70ffd519515a6dafc1d469c8662acb4e1b88ed2876a07315f7371f68e93a3448b17e7b7f94f5a28c31eef5acd5a4ab2316b69b73fc6c8f1602cf929a3864d21737193d163d0c8a22edef8d2ff6aed2d67c3c69011b873e624722393772240237798fea53b81a6409024775a8be9fe13be19ab3098e0bec472b17)))
(br 94
(br 190
(pk 7 20 0x23c78bd728a1fb6acc3a4e98cb7bf76bfcfb694ab7c73d669d7caf8676239052dcc5f40ea15ce39e9416f6698fd65da8f61429f44b3d814e74abacc4fb018703a31318e5a59dbf78a0bfd4aa23ba7598da6693adcef9d6877b3fdb472e75259029666e43012d3518e41896eaae93da947e8f2b)
(br 222
(pk 8 21 0xdf57dec04ab99529168bb564eb521269f8864fc2cf1b31347e02a2a851fa123254e706879f6b58af63b7015895f2cc64ad69286e7d81535a9ca54b3e0d9a42d1d0417baa94046f3bb6cb4f63bb9c370644a00dcdd4daf38b76de8f437cf2856486ead114bc45e476ba562fec7a6fb10bc6e63f5f2398fe14398f93bf23ec8f3e45075863dc17a0f6cc20ec12ae75611226d0eeb1f848c46eb347a09a7430376c56350da39c1856fb6b81063d9802fb53dbe8ee710af42fdb79c05730b0dce709c13a9479f2954737ebeda79)
(br 230
(pk 9 24 0x1fdfe7b6a356fe4d86f57514f8792882e7c65d4f63573bfdb742f303a563d5c3751431d5e7cf33ef73e8f1a3143ad177288afabad36dae4d9ede816c7c12b52bc12b9c3cc11ceb717bb47f5f8c96bcd876eae0ba20964abdcfa7a0345c9e0beae028bc7ddbef8c56e9a29e4a7ab5455edc26cc31ab8c98dbe8e0c77cbc0ab3eb33c73aae2c9b49545e67a86074f66bb775726cebf228b526ad50ad0cfa7bfe5b9ce755ccee6a1217adf6cb79f4949fa25aa9b13a49ad9d63ea7814f41d825f07e063ba64f7ecb7ff50e9cebf379c252481a6919ab9a62c13a67cd7119dc65b6fda7ef736cfe0ff4e3273bbf88c095a7a1fda7dd45bff91c7f8a17c8632822b9287bb9a0bfc833e3fa1c3708d0de83ca2db8c5491d377ec0526ff96fbe06fa7252dc7ee7158798259b4fad3604167af14537812697d8c9488c05475929e5659ef8fb1623a9c7ddac2f438375385f8f8c85fbe2b11d48d3e3a62cc95be7e3c74c7da4adf476f2afb1f3d8fd8c2f19028ac2fde7ac636988efb798152a1b5acb723d9933959253f7f8f549edd69a295b824ade66f6d)
(pk 9 29 0xb334fc478c959e70637aaef91f9aa9e5e539427d5952991a5aeed47acc7e738c94e04d37cd7c029bcf94a2f525294abe3f7cb4c9ac43d7d8c71fb73c4a61e0120d57826fb085172b570be549f66a39a57ecf66128d2b9c83662fd4ae4cec102ad53db11eb4d4adb3ecfa4d7ca1ffcdfaf8d3b97dd275969a2890c9f8075731f02c79feda15fde7cc6e07962837f84a4a3f5995e4650b08b2bda6fd86ebdddfde67d3db1058f6af454328609be7b29f9058687901b4ce4f6f9870592774447e90da5f7dd0eefef42bdeaae6ff98085a94b5423ba7d097a547aa0dcf75c7e06a3dafece88d36759bcda65fc3be47e0dc24f47e16872534cf41d1e4f682c279fa5be64820a5fd62cc8d371f75a74d67b57c0d29fa65e579a7bc814d42f3f29d1e21d286449586fcdd1cd2678dd2a5aeb02b1f1f860fc58acda61eb7d0a621bf1726fe11c97cb7613ec2d471bbacc5349519739bea35f37dbb351250a7eae29dd685599884ab9b6cdfd8f9c1bf614e377d810644a1502b76f65923848274d5f029ec04ac29d897ee4b9b48de1b3da9169eb76f96c95ccd5d3b1bc46b739c094eeddb95cc25844697f1bce7df63eabacc163))))
(br 182
(pk 9 28 0x1bc37512186c3f81abe8d1931093ce94f480d9eff3e9781d610982290b09058dcc30425179e812afa702c484ac2621b2bf1a3f675cd3488de6315f86d48dea50de5e8adb3d22f1b4ec26d29d1e2df7019867d5f38c5ca56938ecbccafb0b4eb2174f98c144516695294e1759527985e2c4bd8245e6247b31c6365a127a4bdf2a5ff0ac3d2f16a531be47e3ffecabc1490bc1b859bc2fdb3cffcdb171f6be17891a6ac134a09828d00c8723508251c87d394efb86ff36a0bdd8fb38c5e2c2465bb15b27aae0b47450bcde3f7347be6757d20343e48cfc273b5d14647e6a62af9d662578dc6959890480c79443752a6e29053d3cccb8c527ad34226e35e3a6f6ec7baba3dd157ddfb097f90cbc1bf0d58e7828d1b4eafdaaeff478a5bf5572906d66178f7245efba2a185f9d36f4e1bc65a915dc8b7e3aa37538135718848ccfa94b54bc9fdb41a111bc652a5ab169b)
(br 78
(pk 9 29 0x822b57daebf1927da543f8f517f95f8d5283a5c614f1e236dafc5aff8e5cfba6fe419ca6b0555c1f7537e63903014037342195fb6c3a49cc23ce893e51e059382c67319c0bc150f269f66949e5db65384b8f3f2557e52cbd585e47f99cbaaee1a5cb6d48860f745b338c5f1a3f704fb3bafd4aff29090188da7b250a3cb366563ce3542e349d1e64f2b1ca9df264f7723c5bfc12da5f82816e548bf5817df60b052934aaeb2ab3bf5adc2e558ea0a759fac85c7ebf6642f508144bb34f8d26f29e2a05a2bccfbd0baa6fa2b0afcca1ca5127d1a74e53c0cff52c9c17b650a9592bf563ee5e57d69f1bc0ab7d305c2c639afe67be21c9a4670ae697f269f68f15acddab761b3a7387eb57f8e60904fcd31b1ed7f5f20ca809d99755b71473bd7f96efa772f21469877cac94eff7ec37e278a1cee738093456a2f9719ecf197f617fa348d1b06f325e956d34d1e46d7cb72f788ded647)
(pk 9 28 0xfb319f2bc739bd73028fd6678e17983ff18f11d68a713bfb12107e3426fa7cb3125f2dc24371eabebe1856815451db6ba5660dc29ce2b4ff18f4c3e2e4b30ce8556e7d17c0ae339c3743e3e55d7e1cee6d582219ce55cac096ef614f0f39494f65aecc028e378adc682a4af8b28f9bbaaf33836d8d63350b255735f8ad749b50ef969bfc1712da618f6fe225383c669d1453d82e8b4a3ef68d25f9922b52616241295fbc45e412a7efd7c98b4e2c16297d3dea9e641c2727d71afce3df529ece3af96e72da2b1e6c42cdad315a9971f2332e751f80c8f8ab325e7d573cd89c61ee1f77ab1a08ecc857236f1bfc2b52a51a59d7f80c460555dec38df70bfedc72f16f9ce19d0aff46a949bad8a674e4cebd2737ba2dda74c7287a290cf06ab88c567e71ca816d588e33178e1368d2f469ff39d2552abe951a60f98567271a75f7c959ab))))))
(br 177
(br 115
(pk 8 27 0x2341acbdda1fdf44b39ce4c612475b8f765c7be2a11569778bb50a1d212a1e4c10594ef3eb0fe0e93694fde4739c251ad39f54282b73fe5cab775fa6c4dbbcf5a7020dcea97a357e774badc6df13191e2829c5c50fe2fbd50aae6d6d8128b320b5b9ced3fc8aff3044db4473a9d8f4e76d9b4053457dee5bd582ce719822de09ddf4db19ed651e273b763d8239eacfa036551f71d71a36c824727a8aacc8e2fa89cec6f9618fa79450c97b5e6d0c1811ca6b8ef8bbc02a711c042e378bc6e238cb045e722c2f8c8f7042ca71e5dbc622bc45ff8cf16f9b71069bc6a49d6f90155ace7896fb80df2a2776dbccca32b2ab8f7257b9f47f318fbbf2ae0bbc7e2d77f1a1f9cbbca70b7ff686579810b77a3456243f39a193)
(br 139
(pk 9 29 0x3f8843d96d63f904bf79d661d02a1da7d69f7aa23d770bc0efa67bc5bb69a881d8c27e145936288702b0e4a636edc69f195a4c5489bacde6ed4956b2d76e1386c1c1a8f8d03a93be4d05422d7f450c13c1dbf05fc9b8d18eba4276f8ac1383adf18fe234b181d928fb2a76a0b7d7e7f560b7dddef9559f544f1b3799dc65b2070a6f77a29dd9e2774b32ee30a589ccf869d355db97e7a7bb148577d4e2494e03b16f8345e2b698968e0b13ea715a371f41121f8caa43695092388af4bdce468fac4a57eed4fa09ce0358edf7a40a69118585e728731aca0a34fe025922b9dbe7d79d31d2fc0a7c088b072143e0fe5e8b1af462759784cb852fa128a2ef617ad6521602d79a6e755a1d6e4778bb7fc751e2045b4e438d0dbe4f6df219e27f6259f31e22c8c75f38a67c49973c53ed246888fc3f958cac3039780c8a9f173c40ed33793e8d0bdd5be1b97f1ca2988bc2f7b09d0a115961828ea176f8acc6653aa0e378fdaf088bc0b44297af11ef9ffc050b3177058bdf37e294700896d)
(br 171
(pk 9 25 0x65cf010dce73dbfc1be797de739d3e538fbfed3089ec1c2e3e9bc2c1715647fc7b8a75b9ec1c64f2fa2863acf1598c64f6043cf6ed9f201f3df7766ec8eba82fdb0a0a994bac8f834d46844eada006858fed93422cf4ba346f008b213e2ac9d41f34ec03b6934461f06bdc081df50a419736e7d1a368b67b7647565dc00ef7afdb63e1b9cedda54a760d36df43278ce0e53b8264f769271a179e06716e4758a0bff0467bd7bfd7e1b9f514088bfeddbb8eeda93c00be927f29f2de348ea63a6bced1b170367973ed836eb3a8c94e91f5ec8ec10dbb76ce76f4ec4d7cff82c01076d7700f048e85fc2d2a73d91f4c9e00c1e0a35e6f923a53a4cee32813f837a53e790dca7663cf194cf077c9f22f760b46856ff4d8a774eb310cbade22f1623dd4da929f5947b14fd60a4afe2fef014ac0563193c06ca9f0698c8bfedb027cc9806fc6d8103b3c2d3ed7a57b4074280e7949c6d1)
(br 91
(pk 8 28 0xfe5d38fb7cdf62fdd02ad6c376e3ebf439c9f5e7195237d891c675e3ba951c9f38f9783cb1f6bddec47e2f03a55d3b64f5d23712e5e26c0eef621ffce09c04cc68df3f85f93d4ecdf1ee8b09d2647439c9428794ed0f748ee909fe2b54172acf3beec854fa6329daf29d8eeb7d270a2686ffe7fa4ca45ed7b9c1e54adc6f196fc7e2f1fd869f6f85bfdecd3028ab8ddf158de0bb5ac8a58cdf69ac8391a5f838143a5bbb705fbe16f384ec7f0cb23760ef4bddf137d6b31bc615de0ff7e7b7a42b2f5b8deca24a8dbf0dc98f698eb9cdf471ce2f63e7de4de9238affd2a468de287901cbc738be34f929dc67dacd1ed307f7c3ca382e563a8dcdf772d5bf0c9fa54468acf22725d64e71591e15fe4dc46976d835fe722ff16d)
(br 151
(pk 6 23 0xb36182e071bdeca73da4f59284fe971bc2c9a1bf1f35fc4e93e0c0ec9ef3a9174bda9d88c37ebd9eff5b386e3baf1)
(br 67
(pk 8 28 0x8f0eed9f6b546da18bc6a4d6b3ec58443f8123aa103802798221e783a4df9322c68ac2b9acb353ad6d33ecdb625ee7ef483bb33cf6e93763c91886623f7cb8d2e05468e6d63d42b7c641cfb45404befc8d6d6bd8f8d37eb5b922c6926564e97ea7479f63f311942d1a72b76bc6f1edad2e0779cbcda7653de25db444ef236ec2f5eedb074fe037e62459329cfb2748e8eebbc46d7bce6441e19bec7e0a15ec31b4efce504567d988bc46ddb5e6d4725d6b4112c0e8af886db6a2a63af6df6ec7a1d67ff8394db76856f9f62b3149ac88cc6392f1ec68d2b2da3f19bf2fe0b1f7fbb85bbd9be5e42a7e3453f23db1a5c7e7519089be8fb66fbba086ddb005574bf23e1b3a9df0dce1cf0a63f04db6d318d2c7dcaadbb6bc2e53bfe546fb3d4e37)
(pk 8 31 0x4fb6cee27cfe7a69d5acae9469256b194b5d5ed91a0e2acfe853ec7e17f42a0767ef9055646931567f55c5eb540e13b77f3dd11c5157afe62b769d26db597705d14fa073d3bb6f279e48d2938e1d560ea5fc7b07766ed8c43499c9377cb2a3937194bc46da390f32555be4bde0ae931b7cda00ab76a748a5bb3761d18aace4f203a8fbe6d5385f7e833114daa17c697e2fe030d847d5714b7d1a2e178384e53bbd0a36d0a5f0217ffc46ef863a857f88a7f75e408b3fcdb7baf0fbb68e8223cb9d865f94e9951f4f7ce0084e6bfdee7f29ddef391d6bcfac332228bc46379fd640edaf6149fc0e3778a4f)))))))
(br 188
(br 171
(pk 8 26 0x78ac8740eb22f43a6ce8f21a1e379645fd605d9167760eeb438bdf675ad01d0f194bdd71407eddb4f275c687959e680a00d3dd67d989e5e2838f915311fa92a3dd6a711d1e8d632347975ebc02badfba75d3cf2dd802a1a4bcdbb736a4eed0392c65470f27da0e3ef146868eba13ad163dceb9b8c72c13c9d768df0a7d98b902cf297f49c0a8726a7cc48753bb4c6b2ebd323c6fef014a1b7ff)
(br 135
(pk 8 24 0xf45e6b427d21bccc67bb67704a9f3787f64655a17d116b9c2e6fd7cb31a6246d584e97ad52184a2179cd50e47789be19f1a262176da141ceb053c48e65285a41a950d9ceeb718b0bffcd4bc65b6e3494c3b580bfd3e17590fcfbf10b36c6c2bcbd69c6c622a02db5acbd89e2a74685ee44e7576e7ec56d3ef3cef14388e4d17d169b7c1d288d9e8f7fc8d7d36c090e7f228c7582a3971b4df29b858d3e2473c5898c170e318db9a9)
(pk 9 27 0x3ade23103a8d9bbd77814565f83e5e07cfc83da07d4e7c8bf4c82bf3c9058f83ad342fec3ce1892f8c386c05bd07c9ab2f94544bf1469f49056082f418a86c4b5ac1d39b70bfbc0ed594e5f91be21708934274163730870fb5dfb2f953c4352f87268addeab3eff8b41d2f1fb8c4b4dd569f029a56eeb7781dea0b0cfa1b76b6d735fd7c7cc3a380eb97faad04c436ed5121fc548fded8cef5df89600a83e15bac3a6dbed4f1fa1d483ce8969b9c1802aa7c131fab2694e42a7d83aab15f88d61c2f42b1a4dd4956a17217a9e8e2fe0a850ec7c9a0eb4ca76edaf352387eb3e28d6336ca7fc0cb29781c8ea798d1a3649e4255ce094e523f67fe22bdc9d7fe329a4eb335607f33e2bf2394a3419eb2f9b8f32f348847f248fdcd4fe7bddf25464857213b1fae916c692a9a5cc6d141d22ae65b838de9b80a34076a0f21d26a3537df2d6e5de5e1796f7346d105e794716eb9fb52539d61b1f83bfee7)))
(br 199
(br 135
(pk 7 27 0x699749fb634714b109d9f60f88f0ebf63e36d1dfe3f5d67d9cfbe69958db622b07c0437f7bac4804fc031e726df5d09dd4f2fc33b6213ac95f2625ae318b6c1c07b580e75ef0fff73e88f07430fa1a9a19378d3c7452334437a8abc5cc0fa46d813bb8c7f7dc9a4601f7edcdf29972f2fce30ed7c9ba53779cbd2258e5c7d65ac5a9e8f18b1a5c72eb0d8d)
(br 153
(pk 8 26 0x23b6d1dde47412eef38075c7bb99eeb0c17fe7fae6259324c3a3f04fcad663ea47d9fea74c01ff8f0966dd3cc6eb015ad67309d8f27d77d7c7fa9e32542534034960a7dd42da76e37c867d323a6e699e47e50bf6fb0f38626f0a758cee33db905ac13d2ff4f01d24db268cb16d60b7ed74a1cee23028fc9ae3428dec322dcda7de5e5ba4c1686a126af779bce7d3bb6d68f66dd098df2855ac8e2171ac8c9dcf7402b4251ef7d2609ef3f61d61c101dbe25bbcc68f8d)
(pk 9 35 0x7b450f78f9cb7dc7d68d53d35b5ed33dc387f97f10ffbc9e6f8747979c27229f54806e65ced6c34ab5cbc0e8ce75a9cdd9f7fc43efb8ce5a68e12c0aed494272734d6f971a9eb58fda6b7439bee4792383a128671fa1f1cb19fe3187ef0a77cea47469597e04ef7d8d35b3a010ebceba4276bb1f07cfb0062bd9694bbc7ef946c99be8d075ae3f41f7fd7c7d1f634e5dec34abaf2fdbe50a4d2144b05e21edf4bfa11d4752f3f70447b253bfda67b071f4acf389a06ed85ba9ee88565983ae268e4c68f31071f7bf5e71d1d4a19fa3264136daf6ef7ef71c94eafb7dae7b0e82d7e82f93d9f7a76509ec3e01bb67b69be8bdaef38fa066ddee15a6b4e0e9dd9e1651ebc993cf6db07193f6c2f5e9f1f7fcb40904750b034bd29afc752b3ea0ed84b4d0b75ea3647b0e97e1f43009262b5085cc5af21a5c5f5128c27e4f1375fca76b2852bc803ebfba94ec1fdf079c9f73285a61749ff893d70e85e3cbb9be0fb5caf23cbce7d26db926759f35e01c7dec9301cbf7624c5add6c5137653b5f66272b2af80e3f615f2452b31f88c6ef315bc689)))
(br 192
(pk 0 0 0x0)
(br 78
(br 265
(br 136
(pk 8 28 0x49414057e9b38c93da3ce0d8653b7d5f43ce44637a7c6f8284e3f41f3f63217a6538db5f295befdd36b8c0a4d7202bf1ceb8e5dce3b2478bbb7ac2fb710abf53c372f395085d642d3e8f675af356ec4253a1ed64542f0dca7b5f8850f5978de9f29dfeb585f4a562ffad4a771bde2c30ce139350e050dd6e2b49d491e7582bf6f126adcf7046fe9a3c6d07e1565af3e90af4c7d48f06f6051cf18661d9d05ff97f5f15d5905be8747abebf450de4c6a4d24bf669df8cbfe8253a1ea1719ca38dfd42034989)
(br 190
(pk 6 20 0x1ca0916fdda95479eea4da74a69b9d2729c0f996744b594fb28149d158f6a4ed5fc38737e2b47896abb4d3ee34ba35177cda3dd275653e9709daae49c526b8ffd6ef1)
(br 162
(pk 5 27 0x12e63a95beedeb72efe4e6d3b3a53f8dcd05f552feab8489687adde69390d261715a2a9f59)
(br 158
(pk 5 15 0xff0972a519b5a3d646463e3e25a7c8f5ac4b20c278a2b49d4f4bf91cbff941)
(pk 9 31 0x549427011b84b0581e4a5e93b0cd30ca5e7909d8649c6efbbf77e41ba90be955f2fe0847d349d5f52a1ca5077dc61d5c6161fdab7682ba59d6197dac6df103795094ba1cb28eaf8d695bcb8de31e47adc252ba67d593d6b85f1e32ed1faaf844426ad92ba41586096094a95e237cbda7272d7c78f85d21b983b72f4954a12c0bfb619f6094709cf06196ddce4e610ff66a9f02ca83c97ad79d02d94e73d8704efa4e094ac78e7e3a78fb1adac7f0372f161242cbdfbafdef22e65e1bb7c65eeb5dda53e955f5f973820de542f8f7b10e124d8a9ec0e8f0be55dad3ff1a619c491d6b538138f6b70cf880fd50bffc7eb0e4a0baf925529f03f0520a94ee34385ed6df26815592e465239d9f4dc6563fd7489ac7df639dfa79b4f642afed6b22586e7f9f6130e7f8291e92a15f27d86726ad603a6412778c8a01ffd94374384ea555d488c7fe9c9c052b0a40a2d7ece9b50ed3a4251ee5f89603273699b51ee9ad9d7c84a1e5c7d771a70a0fa08482e1c0b4f3e5be0c8292c9ccc7048cbb3a0859f66d34ff699e84fdad6338f6f9290726b1c1fee4e69958df3c9342c33dfd056b6f31e5f97e7b4ad3d8653e147b431ce131e8771b7dc8a34f5ad1e05ff2feb)))))
(pk 9 26 0x69904479adbe4e653b3ab5a95f641aadc76b454f80aac7eab24f75be8f04ff83adb23a15721a7d6e6be34d1d4ff1115474d1e665338e7fd5749d480e25a6b57d25b704958b7929ca4e2b11a2aa7983674f6afa5e4c2b098d0798557e6d7eed68f43bec7df58a7dad2526b925ffca7a916f6b33a6af15f87ca50e120e8b3acfb19dbe5af8c6a789f37f6b12db606cf6b7ec4b11fdc7247f7f0b47ba85e6cebae4adfd30582bc1c971e4e69ac6f71a6cb5bae3469b28cafb2b26bf919d36f2434127339c9aedcc1abe0e9e2837184b7d0e25a349b8a86d5fbf6b5b76753b925f64d8de1b39398672df8c4b299380cfa715118968e5e15feba510ae6ed0bd0ee46df12fd4e39ab4f83717ff89a2fdf2aedc75bfc2c6f2f6f97f0e3f56e8a97f5f78803e3569f29d0f653acdfab528961ba92bf263adc9aa4e0915499fba794f53a391e69b52b22a934785d2e7225a4071374c19dcad60e8ac83be87368793b85995be67684a798e6983a128719c19b5b9239d6160e09ff1d542565e093923a9ceb179957e1fff69f1ce8e5ae2a45379175cb5d085c36a3838eae9e3e7b1b90e2bab95))
(br 153
(pk 7 29 0x3d457dd05566bbdf7b4d2e7ba9bac83e6a6555bcd3e29734a4bb68e6348f4bacadceed7698742f8da5eb45b2633ad3012f7183a8d49aaca7e4c653abe147c583bbcb52e37aca4cca5398d3e6a370b46e828e2d4ba7ffc2f0bfbc8e0729cc60ddaa09caadff2a2949aacc695df)
(br 159
(pk 7 16 0x1de952ce75f11f4c13ad41c7bde5e2381c9a7ba95630da634ec94f963a66aa50bfb27bce2758cf64dc8326e9a8f3189d473a87d948f318d254f9628d9f6f82c6d473bd8b7d482c33debceb5cdcf745ed36bad1958b7c0fe23552bf67b63edf46bbe4c7a97238bdbed78d4445247ef22b3e3d77ff)
(pk 9 22 0x2c8630fb1f32cffbaacc61669896c465b2d92452100f897e1d7ca90be8403af17e57b60b7b36c07fc53044d9e25941ab651cf59bf81d2a07ebe3d92f4af1628f13a8eff0790f979e256158c8593607df067936a15ac896e34983e07d3a19e345aaf13dcdc65022167825f88060a4d9eba5d3b5a418d4780ef8e98e40e47679f68f46bc4bc29fc6be5599574a4d1efb859eeb1f248e537534a3af4c5e56179cff97eff3eca77c8ad26b752b4819e94f617f891d04a51ac4538ff73d6d317a2a259a68f2b318cb5f238fbb1a08bc4b10b10a58c8e922acafc4978d2be2b93188bcfb43d5f23f24520fbef482625297f78f649d56ff3de9b8ca4c657cc73718d1c4ec780fbfda45ea29f72134bd6b0e93974eca70b31abe52f1627f8c6e55f4917ed36531f588edbdf05edbdf292b3931a17f78e5ded34dca747aac1f57de26323a7c2c1cdf956d)))))))))
(br 115
(br 177
(br 113
(pk 9 27 0x1a5d6ebf465f318f4eab5f92edaf39267f34aae136af5fbe5051aa3e3fad926431ce229fbfe4998d5656bf3d504142f2e2db29148757047af35e97ff34b4ebf3697c3f50a91d5fdbed8250bde4526c35be689fe373ce65490ba3557157ebf49d19414a27746deceef75465512f88c218b9fc49e4886650b93aea84ad3cf7163b50ee61fe37238bc46b74b9ce86bdc167f6da4f3b445f4ffa14563bab9a8e6c028b65714a22ddecdbb815adbbc2d63bb42ea23485863b9b27bb27b36f4f9c53305cf312d3719cadc8ef541178328931acd0d56470b8bc14ee5b498cc2d45de6449e47c993556e314e367f978669276c1194666341854685e13de25ffdde3700cc8d23186fe676fa4ed32970c9180c5c1d249118cbaa5b23a57b361ba189dbf06c2e65090190c477308c8517f79a745a2cd9278b04a5dda9b8febf192b7d1a4454349bfd9f2e7f9c672a28a05ab16b5927d60bef0f2b63e96e4762b285e936e82e167d512196c0a4749bbccbd)
(br 106
(pk 9 30 0x1de39223f732aac51f1273ff847ce67a822256c91f2adea47c991c5ee426c444673fa565f5e22fac725d6eff7a91cfb3d44acbc45f67bee6f126ae591bde27f06f02a0bff1f653955baa1ac1237bfd82a9b3ff7608a485fde7de5ce71cea3e0f9cb0557eb6faf117d63aae3fe9c093b4dd89ff3b8febf590ddf50a2fbc59b4a92a1bb9e882ec37886f1a3bb6825ba30fee37bbc46d396d56cf1f6fcda17ec88e77c69c8de1be6c599eeee5b8bd94c7c5e0de3556c4ff4b8156ee336aaddea7217c62860aa54ffc30948e927ae6ef3fe150445e77d58e3f9638bd6c5f678cae755caf45047de5b49926e44b55823051b9b044c9feeb468feab61afc22e376b3dba2379209930dc5f779ba2e51375b50c453ebbfb3df77c9f3af4178b76ca66fbccd97c51fa2e37cac73ef8fbbdd55b591bbd3a0b8d9bab892a21b8f26e906e71c9cd8b9eada0bbbccd081d0446f1baac5f0f5c157d5bbe5a6738fb56118dcc152ae5fcea3fe5ab9e67c108e34ab07d4582a2f9cf7e6d25dc9f116f159eefe474e7516bdd536afdf75b2345edd1eccbd)
(pk 8 33 0x13dce7cc462b25deb4db47ed3a2b3ead0a3d5b4942b69978f5ceeb0cf7856693334d9478b8d6c65468424cabe8b7ea1789d378dc79ccf853fd92152dbd4566502989ca387fed0fe5bb749848790288f120eb0d7e0531ae70a592198c7e85c663f028865e6f05cb626e5c7d1112e2e8659990fac66f720bc9805618fd39c46ba47967bebcd7e3ecaa4dd3bab07923892b15786f4b755f8967bcef04215b4bfab9749c8f2f0ac490a2f230bfbc3c9eaaecc85b73bc860db3dafeda93a4271e47b739def4c873995ba5ddc7a3372598c1c7832dab9d59db261eb3d35f5f78b8b6ef1bc69d6f5ff)))
(br 221
(br 135
(pk 8 26 0xdde7428b65e650ded3db198d4e44e59bff1f57c436e8642f1bbfdce1fce4dd598be7b39c5c333ec85470dc7eb0d8f814e27b29de6d3e3637fad665b70cab5a8a15424919979fe373ac5c13b6fc47b33f21fcf45e69ef0bd6e4742bbccaf1f5047738dcf5d6274eb73ff9c8f4b6c9fea393f41bb88c9a7e25bb745993de2241b8c94f69a147e053919db837ed349d72e3d630af25e85ef11dde2e179199956b75a3cfa12acda6722c09e24dc7eafbacd2f4fa6eb6c726565c6055d27b1980bbce7ab06f691955ac9ba437a958b3129b8f2af9d685ab15957e2159f9e3865adc91eef2f8d)
(br 159
(pk 9 25 0x7ecca6379be4a75ac1732ad6977aeb1ea2934666a1fd2e7d8f22f1e274cad3b7074f57b994c7e6e8e53a89f6f35d2cebe64c051e9e4bc630f2d30542a2f3dd38813ad5f494fc4363eb59f6ba59d7ed0a8bd881da578982a24d39f47f3d34e280c439280aceae963e3fb589acdad692b8c7f854c60fffb173796b04b1fbac15bcbe4eb198ff8cbcc68f498499b4d5285deccd85dc62f8d08cf4539e8ccfaaf2a135735e65f741be4aa1698f534ceb1318fd1ae6bcdf2030ba95ee893da739d42630afe8e23825e302d938fb40224c7f0c57f8dc7bc15c6d78674556b3ed65dfc464e64d68e4324edc93ba42f5b9f8791fbd23f4a70973a59769c7bc7581719a543a6238fca700e9bbd6543a70f75a84ec9a3f49d0055eaa104af7e4357ddd94f3491f2629d1cf913b075ce1369eef699f6eb4b857f6ed2579d4293a5646f67bd4bee8fd3b8919b0fd435bc569c93d93c3f7b5bb25c1d7185c9cd6e53f3a7d94f34e986b474edde0a9c655c3b9e69a3c5e3f448bff)
(br 153
(pk 7 20 0x2f4a7ba5790bc3a938a15e42fbc2e36af837737caac8b1a05deeb4c7eb320c338de4703b5f52b8817b5e7d5ccef15b70a32790bc055f052291635e9427aa54e90a86cf6699ca4b6ef95996ed23ec480bde0ba51d6727db4e978d565acfffc329e8eea85ded7ae66a5f2afb70416cdf05a66517cc642b929c85ab389ecab16a2ff95)
(pk 9 32 0x932f509947e694db5d64651512dde177c88c8361afc8ae26324e9799351e452f234fca79bc0a38926197ae4a6eead14fb348fc36e353dcbbffd7ef63895807d417cf4a88b57f1967f885e63ffba65a53fc3f397b52ae6f10dbb52b5f2345e7da94e5af76acd8f8fce3ef0d90a722b7d02bf6cf0e629267b6da89c55f61bd7c8acfb59bbd4bff74893a15ee8fcd2b2eb192d9ba025293556ef6dae6a2ff1adb9c4ff024abe86decafb1b8f4c7210dcffa382b57fc4832d80c105c3cb52173df277cf72bc5f3bf1f3e7fc8d23958ddf39daff4e9b2594dbd324d6ef525c25c2978ef177d90a23c9add94972b0af4c088d7fed857df64abb5f42075da6f0a3e95fa94fac9eb78afb807ce4e8c8fa2e19a1593bda9af379afcf16369dac83a25b4da857f7a85bce53b5f9af6e9f4fd05c55df49a13b2bcba762f9576a4b4dc1d5911cac7e630055de7304fd84edea1e53a7b77b882bdb364c6f889))))
(br 188
(pk 9 33 0x1e65e5d4abace51aa15905e82729d0fa85ae17479af6b592dd250a96ec6dbf13c635d6bdce2f4378721f7aaddea081feb03b1ab2698956b01ad9daf517be82295a203e1c87fc4c6d7c291afa3d477abb58fc51e9f8f123a343e43559242e564103e1d0511af7bc1791d9eaf875da821b61dd2ff08a6f077594149623734051bcca1692d902762f25e994f32441734de3b75fe67d83eb541d699071f7cae96ea724a53be4bad359eb0bac68a2e0ba15c8048a9425eca4d69ffa34452f5d20fa3cc625b4d1a9bf789209420ab2328de05b723a34828d1755bbc85779965544820e904f2b74e91a2f7a090fd97fdce2d8fb2dfe48662db318b7e2d5ea162b028257a88539c56f579a84c6aff9653d5c8562f9285c722f4d0e4c7e3564942fac6a13b7cf78d32581492430b98dea4d4722bfc2eef120d6592cfeceea2922f8444b2ea1eeb1e4e4ef160bab38d3615adc69fe4e83d12b2db96edd19415b61771aac178d124cac62b0485f7816d)
(br 199
(br 135
(pk 7 18 0x3cc051c6e79cbabe6e8cb6c770bb2653900c2847176e0d3de8f0dda68a73c64d38849bc4777a146f0964f3937465b6f31704bb4b6e33da8ac9581771313cc5fdec31f9cc68ca0846ed3396d3b1bd44864d3b8b3742f2bff093c58145edb39a1)
(br 154
(pk 6 29 0x978d3fcf3cf4b8126b76855f729dbf67d0ca25db05d5e29ffde769c53d9b686f91f6083e245f508faa1699910cde0fdde2fbaa437c9ec6f64f328cb4ca77fbce26cb8c7f)
(pk 9 27 0x391749dd3b4aa28de8f495deaf8bc22ebc3d817d933907c53bbdde0a471f8dea2ff211f457fc7c7b6204312e281932732af429a8f09bde3754213b3bb6ffc6f3f704bc4105710f704e49aa107c5e7f8b1fa9e4e67936c1d5f8fca753cc665457fdb92526b6c24c63a057e0f98e288a2d7ba9d97c7b7f9fe2ff22479c14fe2844e9b8c013fe4b14253b8867f5f83a6316a84f15aeb58cceed331f180286d3974a760751c25004f224c62fd1cfefa71dee02b8c790f8ca7fa550a9dc6f511654154d29d98c1f09cbac9ed7c7c6b9ecca048324a5e1ff8cc7e60907d253182c5e840e81f12c7c7fb22680fc8454e6b7698b31a1532b107fbdebe377881693be90cc4835ba5d647e3c9cc681827a68b2345e051e59f9028fd4954204b7d4d830a389c6730a22c28910b7ba4c08e331c28cacdcc9301674e47e097b31ad63eefda65ef423d9fc63e302cbee60bcc6fb2a0a2560a9ef9af8023ecde0a57c9a2df23736cfb1a41010ba89f4b3261fe54597b47a6b163df18246e17ae906be10cbe3433711646ea7ef26b008dc7e8ae3799cadd1eea2014795ea1799ca15d653a4af95951331bdb7fee7)))
(br 89
(br 153
(pk 7 28 0x3fc4d7de7d91e4a75f18f7f3fe779fcef02a68fc32ff8174ceaa5c0a88dc1ba3aab3bc0effd296ab90fe095de13b75e4af2e316d39aa8aadb66ed7c7fd297c64931c74d566323a418fe7ddb8e2ef8d1a87b054b8dcbc5bff8bee67191cf37197a8b6df272ab7fca8afffa951a29d32ab561442a0538a14774fa6b2adb3952c1)
(br 159
(pk 8 24 0x446f433922e21b8c2318e865e8f38a4ed329cafa3f78b72e9ac7bb73bcdeb2a145511623818fc62fef47a196ff76b82ccc7e84fff03eeb0bb3dfee31bc7e0eb4c14059eeb74bb3ffca71de221199a5ebe11a3ab2a13ff767fbcd6ed74d811c7c01507e946927bff9f6a79de86a55babec320c1f3780ac469f79c51520c056e629b8960fa38a729fff4437a5d65af510130e9542f4ef03188460523f78b9d6af8d28e3f936a1aaca3b0c42ce89d59fd80caf9bc0a5d015ed14fdb8b1841b126c060e935141771778ba972f8d1dd9e7d15e199790cc5de4743d644dd086f7dbacc6d4ff8a4b9ecb58bdaa94c69b94efdc951ba7)
(pk 9 26 0x209af68b8adea7ad32adda734a2f23883cf33fe4736a94a478a1cbd159756e2fff3cccf2fef3b4f43dabee342a3d97b91e9fae92e91cf513bff1ed89da0dfb4ecaf27a2f57c9adb0bbdc13fcab7b6a85fa67fe780eb27bd4f776b768b4a0b85ffe827f9adba35de2b7c91d9eba71fabf8fa8d1cffa9456ef2d57a7fdccf755f1ec7dffbbd5fba5f23de98bc8ecf413c3f0ad2e15b542bbe354253b4d5f2dffc7fbd83a5f7a91d9ee22940a4e8adde52ff91a5e1793b05bb1f51b73237beeb6d0af7860bc56477fa94c6d65471627daac82e47e0529d448a95bbd0a10635f6afe5797aabe5bbd7fc725e2163485824d55fce4af22b7a8bd5f17d82b737b0bde8d654abfe990afdd3da523b3f5e1c472c30160aa34e28582a257915bbc5ef53aceb2fff17decf47b7fd7c63ec1509ccaef76bdd28f7a604edaca824f7a1524f7c8fd8adc0af5498efbaf704f9ff3b694bad37eee923b3d4e9)))
(br 196
(pk 0 0 0x0)
(br 67
(br 254
(br 154
(pk 6 21 0x16a80c7ad641934f3ab675359f667bea08d655de4bb4dea82ab32b18b6da18e5e4a4524a9759416ae68fe096d4711d259308ed465db4278bd0485d4283d5)
(pk 9 32 0x43172a8a6d7cbb4e2ff57fbd64f4c6126cb5e433bb3cd56473d5c6fef328cc59a5da4535d70ce4a3720c5b97073b49fe24bc86ed4b8cd42635784d3d2f7f97c2f7f8115f49fbd2519896633fc5eb31e6520fccf962097219ad76e29dde5adc80effc79df5f1fcc72611846f34d7de333931addd62e077c4b7391b7c5d3b4dc8331593183ee3ab1fb0e844d4ba9adda7a2f8220cdccf452f8d06e1245844dd6d82286ed2844b5c9533de630bd94a1b27fabcff2f8ef1612b3ea0b9320cdb972d76e7faddebe63592aade26986e69f19fe9af37c8bef159318192f5bd3d1e69b4923e2c7496b657d8c6df167b503a7b7ff79a70bdb4c7ea3fd6d0c78b521a6e17f798d6ef5127ad59bc12cf20757e710947aadce5d3b5ede26304b73fc49ce258598c1f4178810377d31a84638243759f662f32084bfcaf21a85276e5bd5bc45c7138fbde262418be34657f9ec5f4949a368ca044243f171a09a756eb0bdce410e8e7ef0c70634b79303b9e0b7986f774f735ffef10597967aceb87a84b7650e7656a377a9d))
(pk 9 29 0x44f77ce21f1084debdcfa789342c6e0df3d74a55da36ae81f3c5eb8cfa828d1f874494c705ec47738f91b98d7e7ba0f8beed78ad67075f2dda6328dc665b3d9cea7255a712cda2f83c6d6ca6f26dc62584b5b6a4350867e68d012f1045c5e655094e4d0bc5891e95714e71ed7c0f978798d2578c3df1bf1cefa3c58ec74952595e4ab6996472d7c4f1b70eaf71273c97fc37a92af6ba43146a3da62f9e40ff8a8504a76738911b2ee35bb4cdbf17aabe0ef6c28f51a4696c372f0bf581d57d1a417b2844825cb0e4c17f58f52e397dbe43793454666d1774cd32edb9c63d1b96e5e7e19853b993470437ae47e00aa5466d7b4dc6397bab1561df1022fbb0c7eb2f4ba6eb6fd4028f6986e69998bc4ff8ba3729d748bada0ddec7f29f5f06f5707cdd16631ce9bd917df202623f0cccaac9582ed0ba5eafbb634011994eeb7a50afacf47b6c75404bc86b619bba8465da1759411257ced83e6238a147132606e8e219783e0271ff96c7edb1955faf7802827fbea85e759120169b53740276bc6356556a169bd5c7b62d52fda7603ed43a4bb4db649499947ef48d6d25dae3fac90dc60e9e9b51cd31790dc7d52b))
(pk 9 28 0xbf216c8961f63777e9a1e018f2c98e9387e9de9a1d07c9363410de2d7e2f482f68a19858b8f7ac7a8ea23d9339c696d16b36a77d44ea1504487a7b168add9ba0247768f74049bae9524ebe0112a79d67bead33696bf1ff723dbb424eecf41755423185368caf408a2abc58c823442f9d1f77a8a7e047bc84fff1eda66f3759ef321bd49b109a8decf79c5b4c17af1f9cea26ebd05c113a4b3bdfe0b725f1dcf42da40b7a77a1a84d2258fd245b6d045d68263e83de64bdc438a32f1368904b8a1b9de8632457a6d025e037b5849b45aae033bc8c728663558fc53c86ab12c5c7b9a87bcd642f1a3f6514773556631f85c0a34acab789563d3dc98dffe478918db5644b311f89bd31371a498dc69c28c70b9986ac61e7c5d672f539c247b04051a7f86ecf5939c246bd0c5e4c7a47b06d349ead3a4991c4b24df662d326bb58679d0ccfca50b1ec123cccda8d69b98545e498cd56572e3d3c5a8fd64f693510f7562e7390af52eff8e6be57c6e416241127fa140fbed15251ec1470f4118545652f0442f1a414285d25a1b7))))))))
(br 121
(br 143
(pk 6 17 0xcc486e1cf3eee39c66a517f18a0a825bdc03cf87c1d0b3d8e7219f0dc4733678c80a192f16f50bc2694e40d39e14ef0144b10afc4a5ff8a1dea71ba5cbe03b3e1cb22182ab)
(br 103
(pk 9 30 0x52b54529248ce4a6315815defd8c86c0efc989e25e43c991d6e1a9fa949cd74a1529190dbbc571a4d2e81fd28be1c0a4dff2c96e2f4984a2cc64e84d0f79bacee0b18c58d058388a2d7e8ee814ea2b0597adce5cd43c26f33bd8e4381dfed375bbc165e43f898ecc77bdc26899e366ef038271ad4328b192ff69a8af77357e9dde61315a8fa1d0f7c95e662478bcef4ba320531ab06de4f094eb64d4774ee12cde32bdc4b0d5672f18232bce5f11405598cda743e4f429d5defd8584cc9e0e15a74dd80e9d4d31ff9327c69179a7245ff41120487e31af16451266daf6a3dddd88f86751e8d67c1a1c52c40916a27c184c44871274895398df887fdf890e3d2f16b6352ef5d2a504c49ac697e093a8946f17a342f525ee1222ff78fc86bf2057f8ca2c362f71a34be789fe1b8abf0237)
(br 99
(pk 9 33 0x2347a69f13c4cac4630a0dd1c78b8ccab65e09ed8c6081b9bc5869d38a0681a2c4a4c5b0b55d67bc4f7230f29b6eddc13051b253b57f46a4dd67d9350ab1f57dee95f7b15f1be1ae92bee704a5e02874b576dde3dd7735fefc378b2ae473dd5f859a58fbc5c4c7ddf150a8377427cdeb2776bf9f066bf8b1b9ca1d6e937c82f165d1f9ca7de6a2fbe9c3ad4e37349745f2e1e9fd580db61236de89937fca2510546936ef059bf364526c24b6655dd01991941b8b070f61de68524c1bdfb48f4bc1b892e93ebba12b10baf6ac2f2fb8e78aca2f77a8a647a44fbc10bd1ec3ff8c437097fbb97e8539c1c12a28df9b0de39ffdf2191a73783aaf9c40e8d9eeabef0cae83e1bc489d25988e78504aa77888ec38b03b069432a28fde8356b3181d0a6dc384d98328bc9c53e4757dc663090683a0abf27c4ce4f78ef620ef11b90fb60751615040812598bda70fe22f9c5fe5d3b9ec1d2b)
(pk 7 20 0x17e098348af329e260d4799b371a0997cef7729c6f328f57e8d9f2fcf50e3d632e02ff004cd1eb555f39d7e879c72e4e80c22d78922566c26378287a8d87b36332be47e34b84c63e671c7bfc490532d96bd2e0d11bcd9b0d8485e66f49e773c6bd5574527dded306a90280ffe2f8dff7))))
(br 125
(br 139
(br 116
(pk 7 20 0x4c5e0a5f95844bf9ee20dec8582d4139f018d40b092415892897bcd3e855ba9556ee04bab08b289a8ac273cbdc3fa7e2a903e2f4e8d4a387fc1297f29d84154a9d495a2492979c070e2de2bce17e785ef5c279e881f1661517ae190af64fef9fba472e8bffcf567811a98c3bd)
(pk 9 27 0x25a9c85f3ae1310a75295498bcba3c9fcb761f9528a634535645fd83cd917ef8ef35290758e9ee111622895affcdf297fa8adca22d4ab234b503adf0fbd00fc629ab7c81bbe10ac6dc7f1a650f41ec8fa7a450d1169c06bd211ec387d3fe796f6ce149fde22f3da4a2143be5be7ad21a5dc0d7d22d969d0f3dcdf2946abcf3b0a34499b8204708257a12b27b6f8b209a4c9e56cd85e12b5bc53dedc99ec859e2226fff8bf44f0e0941f45597ad4cc7f89392fbe98d1a61431ecf2a24753e8707416f40728baef9be7746f839ef8933936f11497ef72888de74383af14fb36216fbcc7fd380e0617ddcf15ee66698be623c9ed3ef19ee6fbc45649ff9e304f405b70bf6b31516a03b4e691ae980c05139e045ee9545125d27403fe071ce104f78c5e9f72b0538d9ebff0985c8370e5d0746242a402160fe8bd18d3427c47adfa537e08057f8904fe2953c5882694130413de2395b5a1))
(br 143
(pk 8 27 0x3e5046a06999d519be4bd048afa162f77de8e9b09e6ef3139610b03eb742158d60d5c2b0ae6b9f123fcbc2d0a6355ef90cc2723fb7d0a5b275a675073e451c20fc2bf651c7c33f3aac271ab483a3f93a82fff1614185095ad8f83ae30cef3b36eb1fbbc3cbb93a213eb4c0b648aef215dd43ea0565eff330b2e83e852dbd8b28517bce7b69bfd044906e339a51f4db6b9e09a261f7191c7e93a02998056ae323a7d64f6431981c5b09f5be3727d646bbecf143445aae1c6a350495b8d85646a0a1666788693a5ae1c6bfe068596df4120b8720d1e5d07c565b6998a17acfdb09fb4d71974f64e9f40ac63502c137d050eff3dbd6acd37f8756b0f4a3d414c48ec23797)
(pk 9 24 0x6bfef8fe3f145ed0abb38fe9ee756fd29be0bc4e4ef89a61c55e147e9baacca697670f8f1692b2e8850facadc7f14872d507dafe2131539c9ecba8278c2893b987de513b8fc9717adfee472e84b6ffc691ed28679b045d4ffbdcef12b718f985ff71e9067797439de7f2ff7c6e04f89e30e4e9e60f759ac7074ea0fb4bfc65b5a6e7a6d97bac82c5de773d810ef2fb55be02539e84a6212ff056a61188c70a31a523914bca5ff71cb9e20e0d61cccc6c2d22dd90d974829f2e9840fb624a2abb0aad0594028ac5f1479e1415593afdf8adca413fe4bbd31fdf1adf8d3f8c3b36e30234c4b054c6018aa21b61afd1a45df615bbb92e7a9f0eee9c0458d50c5d11f1f469242feef3364243591fa127ff8bc0ef4bdfcef10931f77a6e3ba16f13d025213ef65c2ccaab9dc0424774377e294380b7bbff08df3cb747ccc9ae332aae096a0766c8305d1cf06fe73086e5f25de9642cd567b635c306f141f3daac4202a17d)))
(br 135
(br 113
(br 103
(pk 8 25 0x474b856f34f837132d88e2c1b7122c290bf223ef857a6971229ffef31fdbad6616209b3026eefecff72ab1c4c5d603ae225188d9feb715b1f2186edf4d43843b642cdc637314e105556f3927bfdb68a323ce15261312dcf27b7e769a5aa48cca4e57eb980c9b42a7c56d382649430b5b96fc6b587ef431d6d2e0725ddcd4378d0ca4279d084357f5dd1d6e60dc4c93c9be10bca2999175e2cc876c10b4894f3015eb5117cd7b9152493d856e7224695bbe42587fc5b972f)
(br 67
(pk 8 25 0x7f1e86389848cd14f3db0d2f6d3317a406bf7ecd684b9ba8d2ee725e238b9e7da0977a7cefb59c97547c68620a23099245eb9bbebe2ddc6c7df2df085ecbce25b9fbf61b01f6c02b4a38d2b68d739de8a579f6a13291c0a3d69091605b16df89e2b7469acb80a02b0dcd6b55b4db673866693d0955db9f2124716edff3c44b699d6a14796a9985d3e12c4c8afad312e30ccf3138d2851cd4f4ade88d74885d9cb9b8c4647167999b7c69ed78973621054e23284c6c13ab86616b632957f16ab96de6fc8fae94c74713cc504e5c063b5f4c47df33ce2aae2e3cee632bd75079c2b76fbb4365b09cf88ec28a5acfedf3dbfc5e16f126c1cc3f21ed95e607754c6477898be45673eda9)
(br 99
(pk 6 17 0x5f80bfeed69ad66355bc7c5fe7771814c671758c95867bced9b9891ced15c689b973ac8e0536fc4c4261b8b805b9bd)
(br 71
(pk 8 30 0x623df93f95f2f10a348e1b9f40e62db3fbb38c6cc71f9788fd1c4aed9c578b9bf7486249f6ce2f7677cb0c280a20a8f5de2b5dd5b85d84b6161ba5d1aece69bf057420778a356e24617a6bc5de724ac769c0621474b6724f7981d7e752bc244c4f721450b657b67b27bb881d49ffe1084843fe9709b5e0f758e173d79927868a15b29cc42609f30b9c40eaf9ce38c691b2ef9048dc2c018bdb846db0dce7ff34e8ebb80b896332988584c8e8e0c3429c49fa5ba366e3a95914f389c209bf189fe099589db0a41cdb8d3ba5f84d7fb40977c6b0bc4b63fa14b591d48131bd634e9c973cefcbc8d3f2d616ca42bbca42c9a213eb4cf63246589a7218286352474dc0a32bf3b8fd5f09a113ddf7fc435fa84fa5773)
(pk 9 31 0x46b1309e9f5421b91a2d278e2ca290739127df8374711cc57f6e03979e6ed3496c46167748d3311f6c49e0cc6b89f4f48e2f7c19de2f32b6c2f471e50a16ee1dd1ec6f9c1feffc4f138864bdda561c7b469f3b6d87fc239582b1732c952e16074f9e632eddb857fe4953e15fcc566ffc7c3c8dcef239cbfd3e17f03a5c2dd6621e57e37599e76e9b08c77335f8cb5e972f1dc77038ce4a8d75e5af79a4f0d256657a53fe71e7ef328ad0cc3e2246e8520e073229ea9d5f369d3f427ddb018a45c1b167127b8fe030b90cf7c4db4fb9a1721bcfb38ab8bff0accb14f315ae9219c5141f2844bc4f47ff387f1b8373ccc8983fd08cfa47d8d1e27f091934ebc16190b3886e8d3fa4f01ab36f91d1a3f69c669f7184dc93776c8c5b1fc2c12d2af36c7f3d0bdb88613190fe0ea115d8e751d9c4a5fd57f09d86c2c651e8ae304f9d56df5991d215889d0b458d189fceb0e91add189951bb6293affdc8ca177fdbf68fd895b8c9e3373f67e051378d69f682e7ae46906ff96e7232a41589eb0cb105624a46c52ff470fed384c065f7321)))))
(br 116
(br 109
(pk 8 21 0xb693e345b04ad4133106df8c8337ff25e3517ad7fe0bd6cfd6b598fa80a8e5ad1aff26dc4f9217ad651a7a37bfce2359e60b6fa37ac22b23781bfe248d11f24178280a13232338abe53896c30a3777c05120e41437d4bf093789b6b3b390b7ee734ffc8aa20de3c59995f096fa4e8a896538148f333edfe470dc5c188ba232cf4fa3ce4df0b33594905d3e539746662121fc6b185e3231c5b70268e351acf70d60299188dff25e19db85c253e3d630b7fdcc713169b0bfc0ab7ab)
(br 105
(pk 9 34 0x6a2d62df8a1c86df22f59d69b2d7f25e4ce5b6917c8e7f0d5a4582e6e1ac49e64fb9f88d3f759a6ac2fe48af2660c9fdc4715d04af317ad613627c19f775ec953ca5e2c329ce5376991d1e1291a5edf3318a18be05593ee2c261f72f3339564a9e97f5bbc4eb8d23aad64dd0d229347f4dc2e84a1191ac11999f9d519a6e3f5931b59156c3f9fa2068fe511ce15b493fca45152c48faf9fe7e470c9b714991c5744d8cc8d31f6a3fc535f7b849f14c5638451d28a48bedf3ac4a5f6ce3ac868508a2be50e231f9254f2f5b98bce5adbeb71f989fcb65ac589a3729e87616fa94f9fe8543b0adc4da4f3edc9ab093efc265f895c92496c5fe257c12a89796bab7c86649f7e17919d637b6728a3fa8a47de34fb97bce66559bc2d653eb59be9229dad8b68e13cf0a5a4521babef3a29ab11a99b3c7eeb0fe34cf19ab2eb92c616f6b2da7b95e132f7f8cd567131a7c85f1317c8c45e71cf2672da14d055afe0e83ef13955fdfe3f19adcc556cf43b5127497ef93e08ad834268f4714989cef51773)
(pk 8 32 0x19ea4c6e6bf0b88c86379ce8f6f8b65e133f9428a8f167b7a86eafb922f985d6af86865c463f10909b8ad39f0af5b7d3ad0b1a0281bd61738a35e21b9891d0a1331b508b44a22f1af93a90f79924b6055cc5b11cf50ac873bc56e657343d0ab25b09b50cb4d1e6f045e30e469aabc52f175ef8d51ba7235baf53323475d79ba2501a194da1ea42637bc5a6b59f5c95d2297b17c255f8e332b9bc50e6eb929d117c5a98414bf02d7cbbb0a78ac9edd65d3aa29f50b1e597dd59563e8bff)))
(br 112
(pk 9 29 0x1fd1ac29f2dd1de743c6292122dcfe8d091646ed8de05fa4cc12625b8b3edd63f9cb7d562845908118a3714a6c472b237cc4987824cc6f753b4c5429575837696a2df6cef6dcfb7d42c3fe6eaacc54f5f96e223ed8c2543a89af880d0747158a7bce7148346e2dfc563aee9990ee218a9c22388f6eba7b0f62c77faa958e879f6612b78956e7fd1e38e8976be315b8ad1f1a2285ff35ac7f0888c639878c8a565d52bf57fac477fbad563be7c5ad6db1499866c5c95f8176efb3d6be8f08ec6623736e84476a2b697a2d76e5b998c46eef214fe0cc4c6aac0923dba8aac3746bbd433e4fb8d362395bb8b74393a78b50738e7c6bbe71829669b2d66671a869e1f68ea16157c0a7278dac34336ff59e2876fbac4b3db8d84720b5606aacacdf0b55c782c8ee357fbc47738f445c3e62e96342f115b3cfae48e6e631b718b88e28ea479976cc245d8f26f6b4bf8bae2049c7bc6cd7987cd497e71092b3f6c2e4928cd15f12dd8c699)
(pk 9 31 0xb8ad397375019c4c4f42d7ebdcfe8e79fabaa879ba2d888f44a3daae87a9e92be4e3f70257bfe33215dc52563a9ef7c1677db0e6d9909782ebe1ffc408bd0dc2516c85e6097c50f01a2ae6abbee5f1be5e7b43bfc3fa938a1eab915e64208d7cfb1e8dde2fb868d39d42764eb5e7a8a9eefb806af17ccaf352330682f6d5f3b846887b2915bb3bee53dca1d7edf31fab4c1af13c4a45f69ed8fd2a1b9f0425eb34fabea2f13c5eb50b6a50ec377a4af91084adb5d2bf3d8fce738bfc5f0dccaafb7c666af11dc5d93ffb46785f4fedbd493c77c9e495b494dd05e9f59bd5157bad557d9eee071155c7266fbbb49fb24f8dcafdcde7311fb776fabc423d5456c5f23afbaca7d73108b6bd0ef112238f302d17671dd6d97e8e7c1b0c2776f1ae95cde2778938a54388d90988a4e737415909e621653ed45572f0c7451c12cacc7e27abd3ac3f979c98c3893868841ca267be439e807eaa95116de33e2c3fb4c2738859ce0b6152f1095cc43140bf5014bebe179c449f7e139e2d9cbc2da99))))
(br 97
(pk 7 36 0x9ee3b945f47db3035040157c847df06130d8925c63a752542fa2974f70db361335475563a9904fec0d01df45c09419566c26fd86d8685197cafcea4761512e5ee72ce0aae41abe47313949b4d6e2f60a91d6abdd7e8a4a90bfc36c355b8c65751aba5dad78fe7b035c6a10d925de098a3fbf6ff158857ea2050ec2f13d)
(br 143
(pk 8 26 0x1269144bd77414f20d1bb51921b0184d3ea506e2e356355cb8129e47f0ba6e653192ebaab3792ffeef3278bc8e4eb363f86e7397c2e8dd4b9e1fcd5a6afad6ab1f91694ac8ac9e42350902e7966c42ef1b92ebaff3924aadf4470708a3797f521571aace3df3e50a71095fbbc5f73974ea475fb67c1014370177304567782890f22b457c8794745f7797837fd905ce39f8c7398895ef524a57f52acd3e99d358b0272786efd9cf5f137fc21158ea82725e64ff52889dfb0bdce64f1befd08d50402897ec377670aebe8237975ff2ea53111d9)
(br 159
(pk 0 0 0x0)
(br 109
(pk 9 28 0x4b83e73920ab1f309eb421e6fd1cbac37c934c2f49f0131f477c9743a1cb1b4c7e8f75cb8e6d65b87cc3ab12694c9ea53d5b9f62147bbc04e22c75b955feca16a8d0c3520708be5373d7aafd0aabc23f77a951ac46abf5ac2dfb1f9ea964c6b5f02b8a3d3cb3df2032e455d23a8d1462b53e8845f61bbcbee603ace8fcfb75acfd4c6cf5ba4d5615bd6befd8473103afd6f731bdc8015a9e59eb5475a273a865c4202656f272072f2870a3504a77c3ac34c98b7382c1cdfab1cfe735156e75d2dca40abe0756b4faac9a49a5294fc53b5fd6eef6f9f62b1faaf08037d2fb9be56aff9fec7d2516f308af707d9e756fa6e6a97f318cc933aa9e49f992604c6ef47914bc26d308b080479f5051a835fe7d3f7425650816fc7fa6ae94adf622efca36e67f8acde1e53a85122682593f7ca765d7c80af4a13a7626fcdffd8248ffe38c7824acfd81559ffc600bfee75223a7c05520384932670d559246bfe0771826fd14be7f985c975ea635f9c4c59ebdd1e6a0fdac6a135f149ce134a2d6c426346add4117)
(br 171
(pk 8 30 0xa095f442073a96e2e5f16276fca37ba098c130b9ec2bf9d4864d388f3fb014fd83882a03b5e66779ecc8ffa13eb4c3a3ab7c1d0841f0547fbdbb380d4405a1413169b521c16a1c9fe224d0cd5df9e18fb57fe4f0185dfb027fb0b8be7dd7b095dcd140f84ed1e7542aa132b0a88d54413199ba8f2e7420aef7ef278316119dcca342fdacd1e0a235ed8fa0f789d229c8f7b8a2864dea8f45ff1abbf3da612dfeafb7ca19b98c13fda5d84ac0684d45ee17b40ac844a76474baa5)
(br 91
(pk 9 29 0x1e28af17a8af7de70cf08658c3ca90bf0cdfcf3c5c13e7e5c29620e2d94b9cf13138bfdd6738b8336e3f313c7093af3aafe7d778143e1894ade5c1aef7fb4ce7328bc2e8e0b93188c7ae36e6af914c3f54dd56ef22e98ccfb979945b4981ccaef493ee7e8d1ff31d7382ef55ef9b215bec473b74f5b2afb3e9485b677a1b0f4c47e6a78db9df1aeb18bd45a4c7aefd7c6ac2ef02be42bdf2f3c5e72f9c47af678a905ef7fc32164d738864d788d8250ffa7469ceafaae3f05b13d3b3db8c83e3c80cd5f6e6b674502bf06add06fc46eb13c6be8a04a54ad7f68f55623efb0b3dfb759ecf5a546bfc02e71fe93b9a940e335aa053f05be8c15f11e586934694aafeba5d6f95ee1b3db09f4d54a64c36f8f2655095e4a56436c57e013da34fac367afdc5da2f87)
(br 177
(pk 8 31 0xa40e175b85885f1520755a7d74b977a3c636f9e13615471d70c169f652ac34f1df14b9c563178b7c6f074b6b2ef82679f82fd4f57b16b631a1c87cbee63c484f52378fe93239947e2f217d542b55871449e46f9415912bd768be3d48d391b082adf78b3d3dcd3e4f020abeebc523ab963e0578bd4f68212d080f0e2b0a41d0456054b85d1a2f2d9f7cc2bc1c2e233d2fa7b69ccfaba180ecff3a7c7d0940e3315a15075bf9b0d236471f8a4bdcf73036ba41d3b5ec2bdf4f72f99f420fd3eb1f158143f8997de94bbaf2f388c677bb27a4f1e25cdd593c5fcf46a4c8e3f411a7ce5cc93cbc257a9edea2810fa1739c581c7e8fd6eab158cde7788a5e91d26f57cb3ffc6479)
(br 189
(pk 7 25 0xf6dccf23b0d56e5661f85efd66f5fb2d84e991612da4fd9ebd77c7af57ee5d65a7e22fd1d43267a80ac815ded3329a4797cb8cc347527b1e864fc2d867b5975c688ee71a4f747ef124bf6b5ac85ff8a42d65d67b30e354ac44767be9be738ddcc46859950a91ee6c31e4d26a62fdbfce7529edc5da2f)
(br 175
(pk 7 27 0x5d5bee02e43f6acd406fba5dbe2b3ed4a3d8f14f7b4d5f69238721d53d6b3db4ef38456e033ebee5e290bab8534224c8ed350948121b4acb288e55e9add744bd29f926362697ee60f65e973dea39f1)
(br 113
(pk 8 29 0x7c4f84c2ed59e73bd02afc1d78c1083059ba4da619854fd958d28e8d1e266be413f3f6072f33dfb0171f03f6733d25ea17a34b70bc2a5d8ef88608493c1d77dddf38a4dea7af899464788753a237aa169ce757c5872321d31158142b1788c9a657aef80da70cf99ce7f1e679e785f7c6c47ef0349fe140a972db36130bdf158170d43327b52f9eaeb1798b5e29c6d488e85add567a72fa04a5f29d26af8f27a7142bd4a4f749a4ea083af773084d4df4683a725ce0bd47f172e6564dfbda64152fd91b9ef1ed45)
(pk 9 32 0x4b823aacd5fbab22bdf42a156bc9ab3df0ce07fc5e7274f12b9b9e223db9f73ed642f7fd4f534bdd2ac4ddf074bff5c337d944d084474f2f382867277ad9e415d779be3f777dd65798505c847de7aacdf0bc137c14f1c377b13c483be7e50adc7e0577bac560e9774c310bf18d34d05af7c85aade2b2b77598a35496b37c9a7bad783b05eee637ee61e21f158675f80a2beb6790a672e8d8a025f167b5d79ce6577b0c8303884bd5f17de9a613a2b9755fc3f8b83929076ad4242bbca4260f140ea3ad78978aabdfb99be46a14af2fba098dcf3640a8a7c7ce37c1dce1cedf1bda97362b55045ebf57de2a155fc0f8639c17f1229bbbef3949ed6484451ed4b961af7286d63f17bbfd4cd84d5634b7c5c25cf37d9e625f7aeda5069d37785e95562f8ad869331a0adcef3f2943eaf87abb1a62ba4fa7b18f8bd436ed71))))))))))))))))
(br 167
(br 110
(br 162
(pk 8 26 0x2fcafad6db3d4a5294555af629737f18cab3dfd2bce2af83f5d734125c17ebe1b7cac390af0f5e1c62973f025b1099257e2f4d60f2533ce5d255929d9d11afd150ce56243d0383cd58651a336b765ab23722a13b7918eab43ae62b0e5831184d4f4d78693a3c5c35e0d4503d2ac21b0dd6487edb3c5316b6836265d462b049e8fddfd645f1e02b9c2841c1168fd06aedc18bd2f2cc7adc59e6729ad0a175fa4a4285d4e93b790f609d1b0d1ab06d2e53a157e566b9561c799c83e162acba159edb5cd7e2aebc9d2750951be69e229ad112e60fcd93d57068749d5372d9a95a15731c8125c5ce689834edcd1957278fed029b17a55711afd7244232026d53c0bff686e6d737cd46b98365618f9b95ba6b49d488f3b506b73250acea534d693a6e3f4163)
(br 190
(br 156
(pk 9 29 0x7ac17f5b6b7a1c8738dccda45ed377575f9a86af7fc838482df03df241ab86d0653807d19b59e648a60759616fbfdae213eeb304da7dcb4c9168d81b6f16aab3c85053ed2cfab7e282f570236667034b5ee99e3d12da6bdcf699d57038bf8125c225a820d6f9905318dcb5f3214f5720e90bbe0a6b57e98c71538fc39f3ff1feb4f352876f99245d3168ff08c641c1044cf5a64ed9bbc19bf8e7369a9cbd4ea5cdeb09daf5556f8aa2abd0d8b6cc165214ca42e98c9610681d65ae5ad216f9b6d44dacf3d40f343dbd436cfff2f7b99afa33fe5fc6b0a4e97e35039549d32546c22e5bc176b0f36d27869173f9a67b873fca6c8ea39037ffd4659e6fe072e714b9b2bd16f692ed767bb4b4aa6bca7ba4ec4634995a846040efb85d1b59fe32b52a9e8340e1ac3cb6c939a8dcd47)
(br 172
(pk 6 17 0x9b2ac9a61a1b3aae8791eb2d20f94a8fa2a231698e4799426c335e4af53d47c96228b3481dcd03c1a9759d381f314e6a3)
(pk 9 29 0x10e8503904f77f596176a8cf42d22638f4bc79cedf439942cd2783591f84c9cd6b306630d9d4f11a0c4e6a723f4e907d9d2fd15aae651ee8d28a32025a43f99a958652a693d650d2467135e557010d9c91f194adacf3b21301ec403cd419e6363176abc4bff92ec50e7f9592e41ab2659269ce9fe38959f92a1b6d9a92a656b34aca5e3c3277c273675061334eaf17a63683e6343c560e9a4f60d34f09ce87417aa907f84a73b61c5328ca5bc88d9d07c9cc56f95acb4e71f98e6127325f7c8732a15be26ce9ce2b1fcdc3f060fd47e79d6496b9bbd099ecb5e19072e2d72e18cb84fcd338ff3a07ca59457b3d2a1b1f969ae526d0f8d64ce971bda70980b3c64b7ebae61b2d165ac522fe6fe7b00547e5a0d57cc7154a51494c0f68f61fbff1e3b43e3d368b3ae10bf5d6d649e6ac304e1ee682ffe663a30c94ce5a6b86cc69281e3db611439e8de3175069b699cd654a4625a0799064f9e9c8f970af656fe77f676d62d2bf9a42ad63227a647a1e475b693b19219c0f6167ade0670d1335cde0bfb9cd0f71aabc8f072b259dd330dfa09b2b4b9)))
(br 154
(pk 8 22 0x34849dac33d871eb5613cf7ddfc691d26fd91a4fe3cb2a7674468a8670b4d5da33bda262316cb84e1f8264bfba6abefe8e37e04b58abfc6a09ed8d7fa7a76f98d6fc133f04ab412a6c612f8a106c7fb48c08bf2f12f7f4c0fd65a44c9b77f0d6c2df4de4a21c9b4f12c1b8fbe50a1cc6ab74c1d0579a789df0374e69afc9a1f29c6edacb8d6c80ffcb7cfe12f0cff369656a5c7f6fc894f928e68e6015aa1cdfb4953749d34e2c37c94ea4fd8056eba381fa2738afc3603f3a6d3d8fdffa693a6e9294f6b41)
(br 186
(br 113
(pk 7 19 0x5cd1e516209fcc36b9ff439e6523241cf34d8cad203f3452a273b651294726779c515e3fbcde98fa4a875f91f4e18d1768654752b5afcf40eab8aff30e63fa10136529f6b69d15836f9e8fc8cf3968cad2a2f31a41d3f0c91fa2757dbe7250a3db80f36c4eb996bcc07dac69ce9b462f6b78c90b0aa1c477abf488fcbc13768d4caa1478c7cc7ebf67d10cbd3b43a83)
(pk 9 26 0x1545509ed3b68c9d6d8ab42dd9b5730ab2ef48f471475c22f32fee66550b3db6b721d43da76b499ea2b42f0dac8c90dd6b348fc8aca726e66f3f86215d34ca129527464e70fea29ab9ad6bf2742549c7f2851c1e0d27f73adc261569daea195a4257ba7badf763a83e17857552ddce13c396b47bcc26edff169576c12e4a079f837ad32a547e1357ce21287316ec6e196d13abf67bfdfd1fbd1b6b412b9c2963aa9b4b9bd528b9a745a8e645a379b4eaddb49451e2f1311edc4ef69571f9884a131ced2edfff96a11ed20f32a2af3195b8271eedcb9b46f51bee4bb1915bf2a97f4bbe1429a1aff49c64c56b5233a99c465e5ccde17d28f7bfadc130eed238e5945ada77f8f196c86523e0ded5bef9090d98bb52a8ab9ac9b4b74e08eca13dda5d15c9ff047d2e131951db1f75bac995edfa2e7461167447cf7fa54dad3994b55e5196b31d7adc260d23bfc37c7ac9975c5bdad2edf0dc24c191d48b))
(br 178
(pk 8 22 0x1f2ff2a867723f8e6085c46619728c5905a827f3da6d0f319dc8d22725d3a2754a32d4e21f28f5c52a75ea8d34a3553d5979873455f2259c5270d8fe47bb1a91a73a1fefc6505ae6d751b912df2f323a9e5531a0e19cd0b89623098c7328339abe44b85454118e6140f998faca9120991c2c8334e5e61b54b94568a52e6a7f1b5a46e011aa3c04caa185196b9ff040f3f0c703f0a521ba9404e6b3a41b4915162bc051e24b28e7211e5d2763029b18b84b3fdf)
(br 192
(pk 4 11 0x25d8e3daacb5c46df7a93505feb7)
(br 214
(pk 7 25 0x3bfa3d6535906ce9eca4d727cbf9a64a0374afc526f22cb8a608cbfee4133069cc853d61f3b4f209787309c69318f777529b3aaf94e0787309d1eff739348ff921cc786478dd2247e15ba4e23)
(pk 9 30 0xf61b26b8779906ce8c6148cbda4a6c6f61b24a33a5fd5737f9a8fe7af681a29a6e519505c6d347dd9f425ae69eda5cd3c8729138a42972233da6eceb1853bf11f0c6a10ac607bfa876db918e4a34a0c27da82c33d598f08d1f220da3f088ecf3a84dbb23c0785c474f0276a3c6f4dd5fc7ca4027363e1ca7e1b08c63631df93723fa8f3721a42969ae74485e47984c78735fb3b4f11b0c9c097b61afcb23e23c7b3a4188d86c7f27998c09631a7e42fe3785d1c298263d9d61ef8ca0ae46f3b7114f4bf4f63c26a319cdc8b09cc29afd374d663a7b5c46f34b85add9d1b8d216a5196b8c95cdeafdd0e65287d05f21b84807c38f2970b7ed051c275f9788f7cabe3c9a91e0f0bfcd0a52ed09c2c9cd0482e22b251f7d37a7b0906b7674963cc25be4e616a3ed3ef227319c36777f675849ad5f134b4675f84d17f359298c637a2dff0031eff519eb0f7931f19d84370a53cf539d35250b0782cd3bee423d3d9d292589cdbebf4dc3a41f20cd29ad2ecebcc6eb75394f2e76e37906f957cb54a1b09d04a41f76892b2dfb3a9385cf6ff0083c29a85e6c315))))))))
(br 190
(br 62
(br 98
(pk 9 23 0x35d7954132b4e1f479951c45471b7a92e4791d6b49e66969c8cd34bb688f4622e9a8d2fda69aa88f66a1cf062b329f90e471f98e30c470f2aa8cf6fb994af15bb497d3b0cdc97521706c6547cd26579a4e3f9f253b31a7a7160b57ecb3dd09cdaa39143834aca54183e3f4fa0b7d37ce84226e672c8517e280cf4d54630cb9e6475e93df4c32578b34cfe03e8f0f0587b9f779b283eeccf9d5a074aaa3f52c752519ea0fcbb68f651f6b09f8f4ed97952290568f6866503b48cd29348bb90ca31d5cd04e2236762132fabd15493f9990cbd4abae11d55ed0fc06edf38f69b995041a0323b4da8da55579a4ff328f339599ceb5595376a799fc861efcde77398e795fd9ef473a0e59f26a0f1eb7914c8ec2b469071a63c1b4d956b09d50f038352fc90615ad77acaed35dab6c5a7f2677506a5c585c23a7139f33ab7cdfd3745289ab3e1e3f409e47a3b7)
(br 230
(pk 9 28 0x8253ae6f523985a493e744b2df7caa66b283eed57c0f6becad3a8fb9a83196dc1a155946cf3c2df4ab3ba6f36576a8d843523d3b796b90d2c918e3f51f3d83e697353ec43f49dcd6bc31f0b4d2ae49a41a1b313349cd477e8c2ca43118c735675ae79bd4fbb49cd467b57cc4533cc416532d1c55c223f9edc69a3e62e68d2cd066b9a8ef063f18f7e8ddb3a55bdd0a239fc9d51f0b6b834f55f3d988a6a3071a6c44b5fa820f8532730749d48a1d85fe564db9e7da3f23cb8659f96ed2efe036ecb4aa66b2b5ddaafb9acea7cc2c52f37308c584daa35cd4b5c7ebf4a6afa7c2c1f06ede346906b6ea73d12d9d564a4eca69b34b76176abe9f9b8f6ed57d84c73119a9bcb866f9c680d5e2bcff48a1d574b241a0fb7d5f4a94e31cc2d266f98b82dc3a6561edbbd4e71e54f4a8cbbe6925fdf29be121496af91cc4078db3)
(br 218
(pk 8 30 0xd394634c5ad668c927318ea329a54d2e43994e9390610a66e9a55270e61b6112d94298c7f30581cd3da879a65a668c72386c298960780f171e05b4d1f0b458c727334d4bb4d287cce29106f68a2582d39bb5850c01733e012f559a9f0d6c255724e687a3e6e3349cd3e078c720d7ea1eb1de62e25429b934a3eccdb798196634b91a59a9ba7d0fe68ca7e0d669699ee90c2ccd4b24638e7b4733ed71a5a6834a86c7f9d1a779e99186114c5d3743d33b7643d54d4f3cb3cf3c171b36e7dae7a9979d1414da42dda3fb7245372b)
(br 266
(br 102
(pk 7 19 0xc4259c8536955c07abca7096ceb28e4c74dc2c1b4beed3aa15a4639ee8719394edf39f528cdc57f9edcf317c2fb2b2d855f2de152a6207a4eccd1a4cb379f1beca6912c2ec24e607a55373139b3d35b85bbfaae413c64a28c7390a61732de93f464e6a3e8e106d72ab76c2cb4ddf73d31653348ee09ea3e27d96af730278d23248e348a6b74df9a5ba1dfe07a8cf6af98a3547dcd393f)
(br 188
(pk 5 13 0x657a83e25b7d46c36e72078f47beac2954dcc48e162e15594e4f6d28f33a61232b)
(pk 9 30 0x1848e69b2e9cd2553d0a6fb8c91f9248fbbf8caaf194c7478ad0f15e1a99d5721522c2870bf9e8c70cdace94a53f31a818fd47dcd0fc01fbc809a66e1b19cd85ae14d47c5cf8e49945a8f9547e41b9af36750c6fb0985e8b5c4c229985552c91bcbd538831b11f4c7a710ff7c966100ad1aeb8b5545b9649de992cb6e3d4376e1ac0f5fa9f58ef90b29d869b91ce49f679c9aac77c91d865a6253c3c72cd14e79992d2398f158b87dc83620c962d3e68790d339f73f0da830b8fca721b55fa8d34c85691f90dfe178f3cc3e0659a19c5f0d9c4b21873fbcdcc21cb347f516f2c26265f987c2e396956494e564e9d2139b344b9649f7f9290fc8d2714c3eecd4dda703d1e0d0db0a1ee42eaf05343c4b3db0bb504834dc7ed39a864a1835fed3b71174d274a6d707d37295b85d0f2bc0c20f7d6e5a7a1a7ce450ec23f4dc2e7981bff3c2be288da68f471c9a6cd23afd610a6115c91c9ccc94280dfe23879e75f1fcf8f6209f6e2976916dc4ed84c28d7505ffc8d668b78a9cdf23d473ce3cc726e612946f9b3a31cacd395e627a25fcf29baeea5303c1d6120d749a5dae4639d23cc75b8b97)))
(br 203
(pk 0 0 0x0)
(br 192
(pk 3 3 0x72973496ea7)
(br 254
(br 115
(pk 7 23 0x4e94f7bb74b2463a6e4196e33a440cef7436afa959d31d3479a68e7fb96503c329ec93b73a6ed4690dcd7fb3629e88c8e19ccd469b4f90fbaa564c78f4e487fee3523a6737f11b93fe61033eeb74311e1e7fc88ff7b29d9fdb2e21b48e4c47bb734b6c34b6e139c5c8f599585651ed6b9a55417a3)
(pk 9 24 0xde554869f19154adf70b99ed2072750e699a4aa757aa957e07dd8aaa46976db8d9c6a0b80c09edccf518adcd2c2e6ae6367334568f6985f34b2b6839e55fe52b71095469b16a6918e78d9d0fae4b92e37963d3cc52e4361587c7b2a6afbcb92b9d18897954191f4c2f85f15cdda6172380acc473e4a818f6d33d651edb8f6b72dd57d4d35b8ac5229b3a656bb48657a073deec411b7694e2b615b9a5a7674ca6a6397673035a5464becb219a8ac06cf4531a330b5cf57a974785d464e62d45542d04839d886f6a55cc426d18bd0562fea3905e18a95351946b6fae1efcd2add9aa2847ae2b4e643a3515220d479cf682d9619ae5891ef3e4e632a38376e2b4ae9865b66a0634f340f9a802a39b841f6243de915874ece8e7d4275eca8ac94e3dae691375293be4da53a731ea38568f52988c5c85a7c9f5791f4d6f2e675a62b05cf82f6f462bc0bfe98beaf8fe727b7ab76476b996f595464fc551f2733b42276c896ff7356b9a68346accf5967bbe61a5c91e3c6911f4d6fcd0585e541f1f))
(pk 5 10 0x4b8c70f76511817b79f234e7ccd27fc781e430d31eb32b))))))))
(br 54
(br 123
(pk 8 30 0x1f632c26f5add90a04b7dadf765db872475fbeecb011bd320b3a14d5f61a3d6bcccd439bdd50d6f3847d7b80c5603ae69bd0682fb5f4e54378cba8336ea48a7adbc64d3ea9141cd75bc7f03bcfa73516b37a2bcec2dd808f4cade3fafd33566ea85d6a5458658ba16dd0ed729768dff4c56f355c8c0d9155efb86b42b9438ac0e6a1701b9a7af9a544c2367429acc64b0b9a72d3bcc35b11ec4e94bd64a8f734648471515bcc0b8715bcc47da37a18f4b78b9aa54b5db0f)
(br 105
(pk 8 36 0x5cc4303e862f8085bfcaf37f195dd723bfb937cba2a236d884f06f9186e73ab4c47f139b3aeffa61ccbf34238b070692e2643cfb1bfcc61b0989975127a2bbfbfcc5374101f97411fdcb6c8e136ec0f2a390b5a6e5bb4a8b7995426ca15e6f03eca1cc92e184a9b86ffb91b0f1198837ad196d9d5f73118b28b1954a1a3513d7013d74b85dbb0f91d7374ed0aff274c6398711955f23f808afd447adb32c705e1e0d1bda6391bc588f2e652e70a19d717d48419aecdd315a1e9ba34864bbeee51ef93f)
(br 195
(pk 9 26 0xdeed7a98a08b70af722ff9da221bd940bed0201b7984ac1285fc06230b329952b7d0e52130681cdb31675a6c307df2fdbfa5a6ec56df91246fd054a870c8e45b9cc3da05cdc7e02620f960de17693284d6f76835a607951156b4c1f5b8458601ff05fd432119705d496656da23ce568091a0741cb43a541a2309a5dda63ae20e59a442febfc693f82c1bcffee21d755cca6d1a41ccb0690d2e3240acc49e267fa1ec4012ff98d2b5c39374b888d2566d9a4045c3f033772a65869d99709ee4c473a3ce7fcf37f83c721bedd2e322d663491ffe036183e63fd32f6c82f3bfc44727fdbc29372b3fc6913b334c504f90fb0c5cff5649eeadc46111f9ff151598e98fb1bc64222b306028aa1e1776a13d7e87bad6a11a83f30acfc9ccf3b307da72373a76b12cc848d7aa0a90fc8369d2dd8de6269d355)
(pk 8 27 0x3f85c579b599ae45cc5e1e39dc5fe7a81310594efb76131a56eaa04cfe0b72ff2aa1e63ae214beb75aca56f0999a02172e52c68d4727fad91ed25c8d172b0e427252965adc8e8b2423e03088342d02a06d94d52a321681531349063f66a5cdfc651f8a44d2e197fa592fbb9a23cbafd10626cd08eaa41c5927f91edc038151a7cd258a8369523844d23f0b4bc78239fdce7ba970885a94ea955bca47edf5cc64dacb4799ad78583a475aa3e2d654ce7de5cea2136ae632953cc44b70325cfda9da2bca3aa8266a3997b581cde0d9ccecb92b152bd3169965cc58de2d36cb94e03433ab4e2d09e28ca160403fe191310e1c6269098b76c645c45cbba4876584f7629dfe870baa8642b6d438585d6ee24396ecef2dfe3f8c45c1c6d80dccda717f8c9554e1))))
(br 102
(pk 9 29 0x16b73498ca52cf08a641afd5f335be950c59ba669d1cdff58a80c9b9f8c9951e392fcd2cae4a749d2a1bf318eed088530c7b58b1dcf54139f1cd195e9b804aa1b34963abedc01e3a07996cc57834f1db7f3170edce97b08a285dd506b0a8c13d33d8f0fec97ea3d14d26755eb36992776e174a83458396569f3a51c3279dbacc65472bc29e5c9469ac704d1ce09f6e31dcd2ced641a8f8ca65a0cd792bd47dcd194c733466cf9ec9d97eadc535189bb3b6b348c70a613273178a81edfc28edfcda68a65d90185d9d4dd2ab58fcd26f0f48b46cf0105e59eaaa196d30d885dc98764399ba4a8a85358e0d59a4e53aaef303d29c289630cc48573eba39bff230f6c789d4a6b589607bcd1549ca7478c77c8ed31c3e41ef207c73dbcd4a966428ea9cdca7c8e7992c6f43acb486bbd55ea3109399da269531190b9a7691a5b5c896b39d1c42ef51ca6e41c20bb4a15f2bf1e83e8e9d26fbe30d5fe1cab6efb)
(br 94
(br 117
(pk 7 19 0x34d061fb97fa08d90c299eeca6233d25331c7a1f1eeccedf51eeb0a93b66e4708dbed3626991c7e72ea86c359ce2b767510accb0ad1a9e8c959b08f67c579320da39feb43f027dbd6dc4fbcc9fd377f4dc8ed3c947b76ad6b77d8fb6fe3ef0abe1f826e56f0f69)
(br 119
(pk 8 22 0x37d84e736b3a5962722c8a88cd56e86590ddad3e4974c7b3242865a8127cde05814cebdc02d47f47bab14063da2aee8dec2b27e33c0fcc07f5c3f88f66dcc35bb927be136c46b3da20c8e1b3175437b9d35a4531f7d80d3e6a3f0fe4a3edcbcc6f0d1ab3d6f0f04411bfd6dbb5c7f3ab14af22be64dcdedb43cc2c4b7015fab7845d5d3173b71bdf299d250107cfc235ba959e3fb6df75ee165784aeacf96e1a1bd4bd)
(pk 9 31 0x34de808b54ec36b3098f763c952269a28b67eb8f6dfdbec21e683d38a90c2cc96fb1eea6ef603dd6aee8b5cc1adf616986c7a7f6e1edbb5da6750dbd573c3308d4b4f3f9a896bc26684ded9d8fe115cc4b07cebda11e557335768fc370e1e6ff02c249e66a8ad61845256d12a4791f4d6ece91f6257ac27536b6c0643810074cfb61dcd9eed326988cac07c2225a8b7d0e9fefe07cd4f6cecea41a677fb0c3dd2aed1583426d3ae66d6187835dca3cd7d30d62136adf30bf3391d442bdce9eeb1ddfda70948e25a675a17de845a884363b568fd33c535f6c5b6f1eb681ff56fa1edcfb8822b12d69e885aa1cdadb3211cf8d791698fdbe1b69d2abddb687cf1e83e837308dd46a9f0d33c4c6dc26f33c2da74dc8eeaaf7099d4f492996ed450e879b4236422a056624ba70a9f3a896ed1fda8d5af9e7989b6c0d2b196108a1e3790d65a46d456b807760300fa98a1e37a9)))
(pk 9 26 0xb7d1946af36b6d638262ef343c32aa599c91d6e325f72730b692fc2e6943ee60b88eb779955f68780f2c3ec262e5536e115717bb1a546468d8ac39da76c1b9105b2f5c096e2b11afd05d96fb9f6997e876f8085a4584dfc8f6969cb82b55450b8d33eb74bae6dd85513a31a6ae288be5f1d214496d6f6413c4639b37c9d4cd12cdf2b4f84b4705edc136fe71dd36a0b43c6917950cb7dac74f80d0a87295fa2b79a4a878dd916f0f09845f715b5c8792e272a5b9196f645bcf954043584d63ac9ab2cc1cce2dfd64a618fbb759658aca51e64b59f707cb73f8e6d6c3597d94a351e2da6f40f829cbafdb609dadda69191592e53aab4c04cd3f069bf1f669332e4ce69ff4d32acb411e9976e7e11daef463bcd6f1369c3f035983fa3da5ea822e05e446c3597ece32da76c31d6fda5ba5456521b79a3d6b5969b0ddb4634e8d961711d4bd4dade4d554d38df15f47eab99a8eb96957dad68f32da459bcd305edced0a6b9acd070bd4fb57d2734da47e18ecd1f68f15)))))
(br 102
(br 198
(pk 9 24 0x13ebf1249c8ea564a3b71573c47db27ee68f18a4e7f157b43d319f7abb75c2abb61da87dc29ce7b617dc7eb599a8f79a8608aa42c11b11e94cf55527454a84a6d6ed735f9498c6944a450a9470da4e8aa3dda2ac69c19f646d949441e741e26a8d1a876109c366ab984bb4da82524aae6a31fcd4a507768f4e96606298aacd63db84ec207a1d1a29d30d8fcc4b7ce8a1473943adcfb1f84ad99fae4f9cf692759a0988ca37ccf376c799d491ecdc08669f3da4d6da0bce393f20c79cdb5bcd547f0dd2a6d01ae66f3b4c7d73268b1e4a8e93812533dbcc83f93b67c9fa22df777d1a47bb4d6b32bee1bb223cdc3952c34dcb3db04b33f11eefb624df3a15f396515c243623b06c7c7e8d674836659daedc474fa08246c8fb59e7e70dcb33f4526b3a6fcb0b1c9d517d9eacd28c6c2f2647dc56dd4276c7baa59f996b0de752a8d3117)
(br 162
(pk 7 23 0x5987c2e8543a7c832976c54cd29d6e72b294c2f3f1c92917ad86d2729d441ead8b2901ebf1fa3dc36e416eff638a4085d9641b1590185eb701a1caf0b94c5439b792dacd74f9aeaf18c542f4a5ac9b0cfbc83382b8be2980e4eab84e783414a613b37545e1b85d9d21ad65bc99be605f6b4ddca55bca942726c25e60ce8329c9bc54c90a2b6e45e3f8f)
(br 178
(pk 9 25 0x31f14e5e1d1297dc63a3f1f0d944c98653aee4b3f9058dcc2c18fd6440ab374c33ae71f4129a50b6a5a57334cfacb8ebb49d368f47bbb368b1eeb9060bcb1f7be6fb830b633be5e611f7bfe617b4c831e5fb2395e5370dc7edf3d0276c134d66a496416f81355fdbcbfdf6722cd25257903fa0a9dfc121d24e7664323bfca730bec097dd9049f665659f9ca685e17a69673e0201f3416fa6c691a73a2e3ec519f67f0594652c7cda6542a69a53aaf8cded1dfc3f6b721789c83146d75dd2973046182df69b8c183dc895f82f5b239c469d83ebf3efe45b3f1869d1fc8309ca3e7f9d026b95782226b607be4d23068e3fd30056d3713afb38320c6e3381b9b4174679b515f96557fe99f659b4cfb34f4e244d1375d4ad3a6ef609c41e99f632129be110601eeac0541eede5fba169f4d3299a9b8749af69ae32e5a86c964120460da4a42f9d004d4133e13d09c8f946d63f436a51e0c4c8e14cd320d9a099b996857f9e978f4f60f82cbcd2172920d646e178377b7dfc93728583349f85e5947098fcb2277cc2ff8315)
(br 183
(pk 6 22 0xa5178b0942bd09cf614d9d1fa4e9b81eb307efc25d0bf6f539411eabf93db9548f69b497f0e1729)
(br 186
(pk 9 28 0x130584ffc13ece3fb6c06a22f1cd28e7ee3b7cd66d2378ff7ded632ea94ede56e1a6dc6726ba520cff1a6d6fbacd2ae4698f72fcbc19c482f0c9409ad7fe65a4a520469b719bf73fff74830febede45e5aefc4e07f6e51fa11bcfb79ffb3a2d7ff35906b35fc9cb71a40848bd155992c0992517abc356396bfb80d573bff5483592d8de0dfce3c136b8c94407e585987c7e8dfebf39162172ffa17bebadc1f1fc4b47c946408db0b4564a5b1fd57523792aaf81e19d1e93b0c1f0962bbd1151657fee92555470481951e2b9619cf623bd161ffdc47a526b59dac265baa82dfed235eaa0bcbed2fd4a2aff9c4d7ed154fc5512953fdb5a9fe0bcb8f1b4fe29ee65b9fed2165cefc03cb05c9ccb4720c7e32bd192fcbc69de44761139223f2588eff8f03f26ba55437eb70fe2c550b6936ecc66abc9a741a38aa3ff671e9aecbbf29d9de73058988f609e65d91f9ce6b27237b795167935df890c9fdd7dce27b12c5f8920cf6139cf6ad6238f34ac2099ae5e47398f4d)
(pk 9 31 0x1644d9c4e3e0b697c9c487de4f9bf1661edd1c47a56189d09d4ace9ecd3277fb083761098f23fb44382cbfcbb27b7984dbc8fe13c551ea507ddaceb09c5fe2f4d1ecb7715fa3e09aeb9bd4a752bf692a09ec37273674f56eed6f2c30d86f3d09710b99aff5fca626be505fe71479f9c904026697d0aa5596f383a0bb496f0a0d8234a6a9463e36026bda63fdfdca445ba3c3a4e21edc4e34e17fafc6a69c31cb0cbced2690feabf61121db96a2fd94615c9d52bc5cd2938e61c734a139dfffd7e2cf5268dc5aae2bff91fe7acb21a8a95ca532de4aaba7c1abf49df27e338171e24a7a2ced82171bcd217a96891eed5b72b2910dc9a0f30432ccc1328af7ac7d7334a156f2e5442761a4f6e0d8a3726d4e8fc0f09d2761a8a950a4df52ccabfd2acb084f0e478bfe48fbf1cbd4725eb3ff6b))))))
(br 198
(br 70
(pk 9 26 0x62cb08cb69af91f84e1b3d6cc7a8e36ae62dd1f2d9d2d9ed8662fb184e67fb45bdd8b3177684e1b23d18f6c9271ea4ecd5f8c8de87be4bf42bec272747e94c360963e8e6fdbcb862733f6b03e1fd4bb42ba547eb3190db3a1f89a10a5ea95df285e93fbb5193eaaed33df63f612b188c462e5375c473b58ad25321554e70fb72f5a779995f2ceabeb22bf66095961965d1966aae4270e68efc061fccb7a13ac8f6fce21755caa037389773736eedc7259cdcfc03df0a6534bbe59d5939e84df1ca96225d3b840ddbeb99641b3add9e94b5c7ea32b2cf0e090e28cfecbc2912a8e7127b1e3aab6274399439a4a7d86ce4cd49e8433571c8b88eeaa1942c465231ccf8fde641937439e931524188c7e389588f1e3924a25f20f84e8aa1d2715f9b065bcf3db13af5647cf32300cc947bf944fd0e49d48f53e4dd0d1e8e049e63a58b4e524e63f43c54efe572e247c53e64a676c7b9db1fe916f9a4751f0d63cc398ad44fba14e63f0fc8ecc623f3ecf6715cdfb63e4184ef57693525489ce8287364efe74a265194ad9687d702057da876ed3e7a15e583e195366550161beeea88d271fad66266906b78d)
(br 112
(pk 0 0 0x0)
(br 94
(br 113
(pk 8 20 0x8ced289ea74234784be72cc0c53272e70eb63b535accf74de6823f0fc8363151a62516e33acd6ce51c03f66d304a8e79f5403527ab65623afd34edcf355cf0ada93a87368c684533dc8af42b031fb4e3deaadb3a6c71dba672623b6ccaca28e0aeed4e8aa6b0a768c87cb332c1395c5d704a82ed09deb6e16a7de6f56fbfa8a55b71f98b0bd7d869d9b0959a6a5bc87ec45b7201db9668fb6555b3a86ec27b1f98a3ccb7d8aaaf13eabd532c8ccf8a4188a12c2569f31f311dc8a608af11a18d8643fbf79a0a14cbd7517a88c29b36db7920c8e561c4af3a34ecc564a6e7b45af57b25)
(pk 9 26 0x1a7aef4c46f3694ed6384ac23e5e949931f29df0d86bae314769bf613b082715cd3b986f2c4f996ec48f5730d84eb78de513fb5dd9c46af11e3cd7b70bfcb7a73aaed7bd5b2456716198b7623eba3dbe030db0a5609ae5b949675cf5e6b9a0906b67cb4a8ce7813963fa7fb442b52dce60bce353f3f727214bc906d6390fda87e25beb5bd6c7610d8e42456d31bdbe4726a28848259a38b6c453a6873f7bf9e613d6d0cd94cd395ad6d4d71586dda7b36bd6167c62f50d9db04f57a6fe79f73fa1551a6c42b8fcd7828f6109c36f515ac84b7d733693ea5da5f32ccb5fdbb0e0a851437475cdea139c47e628f0c80f4ccb93801c1b74951e62d3f32ca459ed34d612cac70896d6e12b5e715aab98908f6a0682c3da611b209edea8a414d1c8af59dbb9cc91f725f734fcd9d6f23f7a41c347b0807da2389104733211967a632cec946b270d9bc1b848fce56e8f798d58bd436c3441935b323a6ebf5bc9db2503e25d51f95ad))
(pk 9 26 0x3d518f5cb4cea8ae691569b795cd6e9a41556134fcc03d691b3a3f0d56b8f715ae61207f3ad35b9ae191f5be7663579a09ec781f20864d412ccee69cd0369c6b14acf56baa5279db82d6ab995a1d9d7556ef3452908d1d92ddb44dcdff714ec7f79de73e29dd82b9f092bcb59e07c5f894eabe7109cf505a904fe1354ed888fd5768fdf70a60b924fe7421584a3cc52adda6eb71f86fbeb332d388ec43a4af3eca7334c183eb79a85660d44c4cd3957cf6241d30e5ce6b267f334e2a8239ed2cf3a31939e8fc0839824eb0d44f56b7cda323db1d2946b769f0143228633749f08c4fd7e679838f00dccda61b23f8c4a41f7a6182b730b923d1cb202d7ae63fa090c46a22519e05dfd6f0dd0ed301bee3f088fecea54da9f6ed6462f684dd8b4ad2a6d6a0468ed4c2366d3d479bc42dcf7c5ce89e81f826ffec7a6f34f5c3789cfdc38f548b52a56011b28db9b2634627e39da6dd954276b94eb24d418f308ac1fb5028729ed53b97))))
(br 94
(br 222
(pk 9 29 0x61d387ee6b3c1c3a3d661cc123a47da47e505be8e154b5063fccdfce99db59ae8f3f027ae1e4857b37c4c85471265b6b1186afeb98b3af46190a0d7ca3d7317c498b0b7c9afb348fd6b7984ec8df0943c78fb47314f8be7a34c133a2cc86686dc4251ee3f7dd373490b4f65b0c13730bf7c7b86dc851f65500b129ecd1e66bf69150a1fb423d3d6653a90fca753cb3313d6dbee9a2f0af629afe52718d28c44e31162cfb42dbb6b84d842769253418f6fb1c4de099283d5aed01f318bb4398342feb5983cb0e91fac85c79da177318b6b7c53db91c2a86c9acd3a84e2ca39068f1e89ebadcd209b98b5b41213dd86fed1af4a1a3d31a123e1c625b9bd421b21e8bb573162ca3a92e685df1894add1e42a38b5ea1c09e41f1b335359684efdd0cef35b8bd29a4e550990a04831dfcde41809efc84da38ded259d7c9ab5b09c41386caa1376acc7b7d9d91d323cc7da6cea0c2412c1b4eefeb29b9a6a7a6e1b619c43994efda1d2577f294704f09a7be479834dd2c96f9f84a7e6db8f0689a8aa054059d27de99e6c18d202d73d48abe9bbd3dfcd31d234e9cdf3ef3a47e135d1cbc128a9f6473d8bec33889bc2fd8d3a76fbbfa6f3e17c12b)
(br 214
(br 186
(pk 8 24 0x2bebb5ff2750e60c833ff2dbb23cbd22721b4a9b42f0bf5d6925b98b6c46a65a1d545f693b46bff6e297e4d2b9bb58522873f94916956bd0ae6905e83cb4f98bce3da21b5ccdaddb949c91f0e63db70eb6e73423d2d310da7d661d28ff911eee49d34a4e22ffae66d234f874a457eed3079d2cd6f6458c4f61fc78f6e2529a768b5da8f2742b8c8bc26d46a1a4517f23dfeaa1b9b4ea7683988ffc9ae4a42b851f9647bfe1c1b2aa91b6e67f4645e8f2d7a0fd0b9d49c39935967fe9d881)
(pk 8 28 0x749ff9d1338b02e9eed2aac709b7f61a8464a537a4bf0cd3cb9a1c6f193d99cda5a0b414ab3d475ca7b56182cbcd2b6183755c1868f4d3c1f4398361a5365cfb9006cd0ade41f438fd29d7757e1b0b721ba29b4cd5bb75905b3b1530fc872bf619ed1e0d43b3a8a0f86f638df3587a69505febf47bb5d54fa2c92d0d5a4a77fafd1eb335d4bb458d3a7728f714867de46f22cdec35088c379281a7fada3d2529e7f16e7cff82415bbd1bd3674a6b27e1eb945591fc3ccea4e4d7663990e14d6e9a5982772d3718eb9a1edc17250dbfc6f325c3721eb962396d1efe40239cb6935d6e16f909d7e62ea0165c78952d450aed436bf4784cc587b439cb4f8e74e873d7fc8fd723de87333a1af93b58aa8c6c8af3b50473bd43bfcb70d7276c9439b7926be58742fb))
(br 186
(pk 9 32 0x1f7cf3d35cf9095aed1583a1396e833fe1cf65f99099fef4133d6b84d7ced7fade85a8b5da1f17ff2a10cad6d1aeb5f7291e95bb542539a47e1b09b767f14f8459057b734ff86d7e5bdcda70917883a52cadc83306b332ec70d8f6295717adc74a38b31b79c273486e19c832d306a5ce8b0730979d3e32f4e6d0e96b923eb22c2620d1c7ec4a105ad11d5731cb18e109945223141adfb4bf7b1884aae7deb94a1f4d1884c7e0ba5074a3ae6b759ef8e6b70da3ddfba3f30613334338c849965e9ada743906c2df091cb6a5bbed1cf94290694c5eeceb7b086c261b96b3e882b8fdbe12418c9a69e3b6cd6e419451ced5a60c64da792ddbe12c7ee626de641b7c26b7520da7d4f09b084b7cc18bc8e35efe3ee054ac2adb8bc8307315e742fa10d51f4e58e235bc51a4fdbf9fe439d6cc3fa38bc588ef3a88257bab984c64563f4f955e8832bc8e6d61098c93061d22f69d88911e4b4d7ffb34d6efe16bf23935e9c4753d9a2af68a78af6e439e9f6b70b5cc8ea25e4f9fad81ceccf30d8a7fdb6b60d495e90b5f8fc4db4b0b7da70570bed2c7dbe3fb703a832cc1cd36c415cd2a7a6b20dbe622b6fe4d6fb5381)
(pk 8 24 0x1dad9225ae4ee580be5e731fce86c1d29db30a5544c14ffcf4131b9060a7be2f62099ac4d67d94ebf590b34ec44a394f3799d94c9ac5ec2ff76c94010694eb30e4183e91413dabec2b31fb486bbecf4aa7caeefed7347137fcf63f2e7ea6dacebe2286eccf6b43f2e6fb6f25e05d3fb4398fb2533f8217e1b70d3227b1fc1f7cac9dacebed5f091f68e23a9d044717ef9e9587d858f4f5787349ecedd8427595299657b133aa469418d32533a56eda1))))
(br 86
(br 214
(br 162
(pk 7 26 0x25fde87b867ae683e5d2a1d26d1aad5180ac7191e8b35f92c57335e08a73551f6897a5769f8f524b9db87e6ee5e1ce6a6b1f84e3c4b9461b9d5aedb138c8085b92c406b986c9a7b43b0a0a4eaba914e8fb22b)
(pk 9 27 0x139c9c2fcea1d6e18e61c7badd2e3efb4a5a677f6694ffb9bb6972312953d4e1a5f66337229a4d546a12922cf9d46b6f6677f8f28b1768666b34e2c721f27e4f422bf5cb44639291896e9cba1c6357099c55639d33456abe98e606dcfa893e99f8a2c45162e4d53e23690472f3726b30693a53191fa6e6959c7944e522f3b5c1f019a4d32b7f978e55f612847ffe7d839bdb7025131f51b53b4de873a914e74baf743c7e7543a8eb9465635f492edae683985f4546aa7f819bb1167873eba547ea32abd009e98a894844d2cf019fc53dfe2b79c0cf8984dc5b13d5a61f14ebb0c6f34a1d35a3d6e3712e76a5f4e845513489ce9b9f6156cedca57502ddba663c92ce1e6b9780366ceb7631cc1a6e5a0fb0dae9134a5c5e56089bc558f34c6f1f8c46e4794baef48fb9865ae569125566622bff0c74fb56ed453a5d4fc8fb15a5d3729cc51f642f2cf0a5d7e7db4c9ae3c7f9f69bcd6ce86e2fa79fedaf507d6e306b77103e17e99a67e3db4bb46dff293fecb14d309892980f88a7466d280d7e1b7207ccd5184cd69e5b9eb9c7b1e6111d726f349665629ee54c1))
(pk 9 29 0x35c130df4f6951ae6913f70f1eb342a84b36fa39af5f4f9be8f022d7111fd58469822451ec8f064e61d2b1d5f35dc566c2131641ce91edf193523c06e633db65b446dd1974711c45646bd3dbe6f284af24aca1f3e69c593448f97ecd2fb513069ad9d4dc39a4e13bd422f30d934f6af8fca7e1b08f93c9d4e0c366a7b48aca4e07d9db89d21c2c6f48a0c7f68155aa285752ae6215a6d1afdcdefeb6c76a693ace898c8eda28a5a04db42ef90b3e47d92945a8e551fa2b6c6565e65cf7c05e88fa55ce1c8f5b99a2c512d4728d29ebd22f1f9dbf7268aff3a1d30dba138a39b4d3b9935be82ed6143d4984579a121a48853ddaf5283f452a09b99bb4e8f303464b84cfca31b8ab6f369b6b4a13f869caf07a8d42cf1fdbb2ad125c5710b5154c946efece9a80523e6d478b1559ea36bb6c6ab43733a2c6445041fc8bbb509eca32f3694aab477c165ccce89bd5f21b93f84c29d0b9734e8cb98141027a69f29debbd28454157b2f648788f42fdb0ce0ca169d98d397f352c42a8aa1f012bca7d74121fb437429699a9f03d8ff35284d6463a6e1d2c424e247f684e3373a8729e5d6e4ba90b8d))
(br 162
(pk 6 22 0x4dca8d961ba56d80aaef95cc13ed0fedc3f8f0b8c8e459968781e851901a897a9e928aca515)
(pk 9 36 0x10e7a957ab8eb97fb9ab77549295eff0d81334579bce0c03bc8fd9d118065c391637b3a3f4b97925a12dfe4a19f0bc730dc574f0e464f02d22339df3250e6914b83e34e3eb21badc7ee25983c0bbfc3a56e3799a9ad59241b0c873252709f1f1cd986f682a0bde4e29f5f9f31e1cd65bf91e4947ffe9a3d9ce81517a5d574abe4d20f81f17be4d37e397f9ce5510adefba7c2cc90749a13b0c72ff3f4d9c726f47acc11c18f6877205dbd9a3c8239aca7df35f166d3841165acc462f885f252d7769da652734bfc7ed3a2a6ce2b55c06554b8d2266fe390febe4bb49b5b617dcd84970b8f15fcd1aee44d6639ed2affe2b3b554de09813554ab76939837f4ae7c929c75a5fe04db76d0e9850ac8fffc9795349da3faf9067fdfe98bcd34d3fe94affa87f052729e2a179c47e9f357dc6f09b794b80b01f3adf6ec7c6f4b96e8e8675cedde4b9899db442f6a09c2ae4c227135bb4f706957e4aff8d45e460573bfc95ce19847308cacff4d7c9871e61b231fff158fd6e4ab506ddae2bf7c906a506dc8bceff1fa6fb0174be747e5bd9c16db0b0cc1a89494ef49a43ff903c37b3afbb794badd42714d57d651f0f))))))))
(br 125
(br 171
(br 162
(pk 8 26 0x11e60c4d64665a87b2cc63f290966bae663a2a0719e0e734cd2a1ba5fcc7e798ce59a49680f96632e7de01fe6a798c9cc7e93b3a9bdf9e68777f24b212ca753c2660ecd2f1ec4014d2d75a9edfb716e190ffb4794e16bd934af97623f5f975de0d4d6cd1494f8f2f09b97098ef9e43edd670a6d9685afca653166fd339254f5ba7dbc8672d2dd8d26a2ef03134a4c6853cc271e19cc47e479dd462fef14bbff70443b3de73b9fa47cba0b2c139323e14875d1663c2fbe9451bcccc5e8a896519e9bf2ab2d1e825ad7ef1e64b9723f09de06257bd0c16ccc6489626036b90d96c2f30d33d253e632b)
(br 169
(br 119
(pk 8 25 0x3502cb4fac21ac6b9e0be4e0ab9aa351f0bce4561a29bbc9233bcf2c9a8b6daf7734faa34f99efdbfd87bccf4db920d50adeae11c47e4c6a11f248d4365c08f8365d54b2d74f9a42c929306a5d6cea376779d730db09543e047ec845b6ef32bbedd5edd9d75acc86f37f95e0d8b069edf73bc0d3e23dcc7e679a9ed9d1fbad3f4a0b47b918c1bb75233b0b65771f616fba94063f23bbd1e5e3b9651e546aa52389abdddd7e95735b6cfd70bedb3bade0306bbd1fe707)
(pk 9 26 0x35e651dc35420e6b4137b33cef84c2662df5cf7384d53e51bb80b42a526b9729546b9a7cca1a4f8390af63d9180e776935fae3da3ec90a42b16f36e759896e0a071de3ecc6bf59796e31051ed945e0d1981c05c20a77e5d4d715b7b11b2ce783a9ac3a58647ef8d75c8f9117a945ad22d4283439a6b47fecf9c217ae9ae0ddbc2a04ec9545e02ebd35835225d6680af64b01b5ddeb3486785c896b2b78734d6ce80b86bf2e984bc67f304de726098ee8f35b259332ab92175ae0a9f04d67f669273f313f66cc67d92d2a889af47b92021b3ba8c588f692f3f608a38f83b32e8be84a109b905e1ef039b1508c564efd64bb35359d6f6b98772d5bb71c9f62d7b94c39eb928d40e7b2f0eec524ce81464b796fb3ccd5f975154a62f1f89b253335e9567acd3598c79e66bcb2ef35939807424d65e72b9f78b542627767a556f4f25466770be5e695b86c3527fe11d7d28cbe111f73ca3d7b7d9d9afd74b86c2fa50be0fbcef55299422db7733d5548fd827372ea1e3cbaa655b1751d3ec2ff068bc5a4b6b85ef65261972b))
(br 113
(br 139
(pk 7 21 0x2f730b10aed4f60ba13e98b6d7bb4d87fc17f9df8c73e19a48335ef441d17fd401d18f2f736d8c39a66999bccfd8983a19c78ca5e0d9fafcea329ab49b782a5eeebb78b649edcba7cacbdc17e9b5cf2ddaf43838ff33676750e6b785a8c5b037c9a79e430d37e0e9f036f699cdbbdfd42fdf16fa27ba1ef33d274a856a97dd1e4af27b26ecf3e836860fb1f5aa5f6bcbf51ff51a9)
(br 123
(pk 6 22 0x2f83be6b6551415511321a7c6b146a667d038775b1b917f6495bc13039adee03db892f5160597d15ec77318f1a85ad)
(br 157
(pk 5 10 0x31d773cccd7b8adde167781c8e373bdd5be55)
(br 183
(pk 4 9 0x3f6afeb0191c92bdc1bdb352fc918f2977)
(br 205
(pk 7 24 0x1942febf257f19f9925de8747e7b5d97ad35bbd5711c50bf949ff7b80f6d3e33bd72d838584c8a8603a7c5e2b3288c2c261ee4b994251279faeb714cf88cb6164315ebcea2c76be3c9a8777a7c261615c5a5e07315bdbc8b4424fcf6c2dec1aa1)
(br 159
(pk 7 26 0x92bdd318fda6ecebba7b07d82ac7df2350e8c46c77c217f1dfce0bf5df27d21ad3cd3431a4cf64df3973a9ff6e7fb4e2cc9e5a773129c1a21829250786d774b7e107c9a31cf4defc69ff91eb52e16620295e6fccf17f470319ee7524ebb3b7ba939f42fe97f67b086c424d8706d841d5fa9)
(pk 9 34 0x79924ca0cd2f2512c1f97f09d232be9fe1d135b6b1dde2b5110e3dd79e32abc86db4fff3c5baf6c959cc1d47b3b3a81caf3d9c854bfc20e83e8712ed523cb56a8bf9af22ad5aa579f38669709924af230e7baa49cb84ceb2516c1c6c5ba5e2a3d3ddd54f84cea2581ddc5792d9d56e8729513fd3e99ca4860709a3caf2b566b4712f9e7d7670ff5b2fb61303dee17a4c8ebf3e9abbd3e1303dbc79b3ffc5b0733d25de679994a7c679a83e4d11c947ed343a7cac05130d56a1db74415c96de75d714836972b77b4d84ea1976df53e872184c0f8f835424b9aed5ec0d74c4226335be78ab2e15cf9499f44d3bdc15ede1b5aa493a90c43e697e0e6795708aacecd76c6af60d50fc9af1f568b1ff9e06f3f0955339ed14d4af2a147afd6f26b10a7652ab4cb6258271e9afcc652f0d69eed7b92e73676bdd33baa752b2458c634751f734fa7598da6756bc5e26dfed45bb788c8e139716d9e869f0b5083469ff8381af3c051334a7c568a53a87bcc48adb514ce0526c929f4b859949ad5548c616f628fa39964cff11f5edc73)))))))
(br 183
(pk 9 25 0xdba216b39a1cd2b2ef00543b3e5927461f6d8cc0ed331967bd1c23c1c9616a1454668749a9eefc7c77852852e0b3303eee5dd61dee3f2aa156f3bf5ffd4cb02a4e0d178fd66f3039f619b1baedc1b039eb0a1303c6651f79b7afe87355fb11a9aff969359ccd7f9569adef5ff3adde7fc9ae8ba34c971b34edb1f7787dedfca1cfd5fb5eb55afea3911b6aa6dcba2a4c66a2a36bcef9e0ee973fbf17dde854fd0fdf327b8bf87ffb756bfbaf2bdd82ab7ace60ebd50e5567bfe943be594aaa52b51982fe59a8b59cd0a8a519532c4b2551c1403e950a8cdfe3b8fdadfb9c5145cb05e055983f7ef52ca7e8d4263ef5578a7d186bb90f314f95e2617fea05328bcd21b77b398c72e734cc52df989eebd458c5ea43cbeaa4527342a15d3e130b4b8cd4217f7aa95af33d57fceb1dd448e8584cbe697aace6cef6c0385a8dafcf7c80bea93398532ccf8b7ba9)
(br 106
(br 225
(pk 8 28 0xa529293ba38ccfa6ab981e5a2f2ef1968544d203d28222603cfb6ec9654aef0752ea7835b69339cb11ff74d75cd2652137b1ec67c9194699f765bc94a3cd63bcc5ec7723d0a89f6af03ea29b84c9ad492f0e937788cfb1482acdb7d63acf6d70be1d4288a8b6ca7d47775bf69396f7b34996b42fe1b24a8ae67d6d814bcb310c26b2efeb3ef0294bd63bc442569b086c0a7d6d994925eb98cc6df5d18f)
(br 218
(pk 8 29 0x142e6fc0a1b0a693a9e7dac893840f33e1d1512d862f59b4dc928b3b3502b6c8e739f5ffde698e40a5e53a4caf4544b593ed661a67a8b5e9f3ec4b59b4cfaca2bcca666bafc3e392ce7fed35f9d54728df56ed7071dd46d72ce74a77978ce3c2f834ef3c264350a44d4eced773888d76c1d33ed51a89465ffe10eb4b2a67bea8cdb520fc282fbbfa8c20a51a54bacc4b59267471982fb9e456e612844a6aa5599328fd412c7b5d69aeb7b2d46593ffbc1d2eb71f60a3ec936a80e649a62f19c070d11c9602ad5330ef9ad1d375ba5d42775fc98d3d2a4e334994ec29b88d2fd66bc0ed24984b6519b0cf6299ae23ad759ec5e1f3bd663dea37)
(pk 9 29 0x2952e0fa89c8863e8d320a8c75a762d3b21ad169dd1873d60ff399fe665e3dc9973870bc14eb853128edc8e3dbffd4cb29ef529d3749fbd84360bfaffc0a4949adc8e3711d150a6ff2499665cfbee137fa5302892467d755f64f8ce2594ac43ed8db835d63304d444b675d653a864c335b64b1da63114c62338224b053eb157479305e229fa3287bcdb4911c3e2d51fa9af0bfbecce08bbbfcf6fd83abf1de7b893ff5ae7310dae6cf0ef651e5a12eb9979d9961f19fafdef51cf84b211f3985aef3dbc5947ebc7ec39656e8f6149bbcc59da1d7ef5a20bed76c5a7a91fcf465281107deaee5f0c4be8f7aedadeea32ecc1d77b3c5e7b217fd48d7f113cf96abfb4d7eb54d4bf73a947596df7b79ab5e73bd48698eaee937fc73e118446142dbbddd33aee935d67b52ca9de7da3caf17b5e97f6bfb4d4a5a6b4634d4a5ad7f1165bfc841107cd61cd730ad3f41299d88e79659e2f5237f9)))
(br 99
(pk 9 24 0xee217dc2579847333b9554223cbacedac72e60ae95c9e1f3ff5e5f838d3967fdb83715ba856ff36ee69367d133cb4ff973beb81f622d73afc6e69ad26827b67f97accc7fbc1d5bc03e4d74b3468736f2c95a2255451e0ab7a1df779b2db6ea3a8bd2bf8fd516da56e624c144b03bacc6fb8fceb2fb709ef2ab987cb4acdb5fb10145ae74b84a877784c3cbb89b0adb2f7a22d2b10eb811f1335e5c9b2c7652c889b60e6bcfd51954679ff21d45bd9d262dcb993f3c753335d88c5dc7b074d168756a89acb67aad28d24732bac87ff3194617ee6b7bfd9e5b264d6539dee4f74f3e5fe5ad7f9116aa1544fd8f1d46e513055af659dc69ffe8ad61857269221fb6adf88e1f0981dce14e5fa387d0e563bafdf743a7bd290e23828ac667d0dd9e5a8565bbce7c7c2c787b281e0d43bcc1f3ba8b92ef26ca50701e7c256dbee7fa4e5c9f069584c43af25)
(br 184
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 116
(pk 5 16 0x19e8e87515299ea5e6f57f8aca1d35b3949473d63303e5e93)
(br 232
(pk 8 30 0x62494af9fcf7adc0a7995e4964d834f9d353c18eb1bb88cca037dc65068d25b075bcd6515bbd984e7b79f4b748ed946cb5500f649129772a91f3c4d2b3e47732d8ec994aa92bfc9b068ae1e34c1c0a4700eeff93abbadd0f15b6f5c5b3289cf82b25978a13b93596d711cfa6b53d9d3ee634dd33a1ed72abf65381ea791edd9e2b494a13bf78bd5e9331f69a94e7306055bacb5c1f7a94e93eb)
(pk 9 28 0xa128bea8c93daf17c50978972a1ba956f0d2dedb5528a7cc796430cd5e656b946d34d60343765996a3735bc52873b16f14cc934928fec9f7ec9b69c06ef6584492a15bd198a6bb8c77b8528c6ddec1baf777249f4a3556b8c4ff614dcb9f7eebac660e12ff857e2aa9f91fad76da6722bbe78eb15a696dea63499d6934dd29b5cc68565b918d1c931ba95461f6889b3c86239fe9af519aa9ea9f4a86ed765a948ecfc7cf3319a446f4b5eced1486873d9f4aaff6bb2c92cf32b1878125f3dfe64743da6ee24a8e8ab79a4facf0183862b35b778c684c69291dea4b27f6c0de7d9e47676bf40fae3fd9e070d623f34a63f69afd52a6e4750e589bdea273af73ab2ddc8a91f79937879e7cf218f96342c20d2cdde4699c0a06fe6a54dc8e3b888be493eadb6df6eb4980acafb96f1319d9)))))))))))
(br 156
(br 139
(br 169
(pk 7 22 0x1f596d2038cead2980d74a5fc1f10abd98da87bff67ebcc250e580dfbaced29924cd5998eee9968e5d01f17daef8d7e43de196d749c807690fb3de90415336f99693cb7b0fd4ba9730c1f4750bd1aa17b39fe2ebfdea9cb1faeeb363f8845f7cacd7b8c6847b336760e80cb4baba48e02cff38521d1e733c35bc0babcb1ca3a5959ca665a380fbe2d03a3)
(pk 9 35 0x5804c3c2171549c1d06b5e8539ab3aa1f1eff84e1a5f5ed4f21d8cc361a30c7cd5e00c3b345ea4c2aba1dea5a0fa8f8cff0b49dc625a9eb5a6964d381b56f53324a9e9f3196cb4860a03df61fc04fc1655d896c0da923bea9f2aeca1cb4c76605a7d883a3f7a82f174602019730c282c4eea182b845f17b2d4956a727dea159e5a9753cfb1f9884e6330a6c53085f868a85074cd495c6f93ec9a7b06bff4cc22f395bd1453c645ff1ec39693574874559ad6cb1e41f2ad374d31f2f05bb808c36227719e745726329c622f59a63ab599ae3438094e63390ae94c9d7f5e701bd987fb53ccb5a3f0763446b35afec202771d5871f2e8fdc653acc1d018f7fda67d98cc30a9fe369753c277a8150fbe0d9a405d9cee2f969764c2c8b62027d8fc9adfa10c4bd26c7c2719a878552fe0fbe5860e93ad308975a9642dd97701b7de583bfcff871f66342456dc980e05fd16d422ec98297b9861dc93969c22cf43d86ff332ad2e4f8380bfd26fe9f466f4613fad03a7f9a4fb0896c543b547))
(br 159
(pk 8 26 0x62c7d6cd27fbb9775ed0e7507d0ba61fc39ecea527ffec1f6ffc8f69a33aef867f9aae8ffcf1b149fcffc203c69777fa382907621b3480e8e07814252eeb9434f3ffd45d61b0a9eb24365866a730d1d680ec2df3b9d475f52d69c863f074a7495c64d491fb23b1269edbec20796a9e0510b8496b586df624988fd86d1e1cbac6125fd695ad86c2a32e859f65b221a6d4a7eb3fc66d20ba7bf65207644367db3b51869fe2388a29484a0946d8574a8dd65a7d9ed225d93)
(pk 9 26 0x2c9eda5e756635acaaeb3fc1c69f3a5ceea1215f63d8fe693ef4ce417ceeff428368583beba5e730ded88d249a0ffb51a4c7d2516d98a4c0a6dd09fed4dbc2fd9fe8e3f9dcd314475e742a0f9d5aec34dc7f11a2a4ea241693b9f944e700d44224eb51cf65f25d618fcb675d98f6c5a6619aa9e71d5a38042c5724c7bab7586cb662d31facd865d618a1cf0524030c797066d5678c6afa432bce4ab27564e4590a97669274269ad8cd07429a38b76649910a3429288d056b55bcdaa7b90d9e412faaad0ef06342d7e76347adc63f3cfae7d9d57ba35a60e052d3be58c4ccdf0620e19d6f55f2e880858fe77a120bae5c07259d62700ea27709d91d53ffda65dcf01866d25e6f914b415052603e581ef311d48b7acdfb320f9c5d8d1f805c25e4155b912fe52669c9760be48e8bc82078a7f6ee4d2ac9d139fb37c4f44df37ddf0812c137f3d848e8f30a15ecb823620d09f6b28e029fcb588df82112e956c2a49d5981e1d2adbe62f7462af7c9f626366c86076d8a5e86742a31c28febbbce3f84a3d213db36db218f3047aaa51dbc50d1a39446c224e81e01fff5)))
(br 136
(br 163
(br 117
(pk 8 26 0x13ad58b4c2fef0bf8c9b499248e04ad45e1ac1eee4936d309a4e5c0723a5c5e8f49c946aca1fa5dc93e393f2937fdf6ab58459b1dd293abce35a26ff67158737ec4b1081d224926a7d261a1072e3513038a74c2bce2b29820365dbe933abb3885dea2cfcb27cbdc1ce56ce03abc929ee7566c4283cd2d16cb50e4d4c746ac5ea13bf6c9ef3a0945e924ca4296b0c1d55fb38b56b7ecc49a6524bcf77435a3c746a7a42077dca4ea1b33)
(pk 8 32 0x64fbc8f82fb3947facf2fd23e767073367b622b6a33bcda8bfa17f39f5e35fbbce5231f31ceca39e081a420ddd411b78233dc9b1c8e7829112cc5c926c7266cf02fdbdaf3a98b36256784df74cee4a7bb54991cb6416504bde0683bd12e373d9ce9ee495bc56527f11c46163fa3d7ea09eb9a99ec92e19bbdd6b58fcfb7dd6f06b9d04c7df772357525e44b1d959ef303e9c39e08fbcba7bb5511fc664be7eb8375ccd47e97df05666115a23c87d8e69d1c8f2594bcc562f31724934926e5d659e6503a18936a0677bfcea1b92e8eeabfa0d3290dbe62173e3fda90d04eb910ddbeb2259f65acf2388e0b1ba3d227b7dd064cc4fb9e8fd373926dcd0d88de7de67819df3e5155dd5218fc461b7982ec8373dcf65cb))
(br 139
(pk 9 28 0x6f9e9ec5f6fb94f88603b6d38f5e77b915075bd660a29bf44ea4f73d7708915640f5add6070985a3cc447331cf790d9ef3c21eef9cff8e466fa3ebbde66ab40bec5cd1c8be6509e2bfda7df2385f82034081c0c7ac19fb41b581a2f8290c0ea8b0df402017a7d3bdbe62668a19cb9748bfe7fe9c878435335a35a7979844f99dd5e15bda72adcaf782d7a29dc72ea6fa0adeff429f566b2ab4f8fc3416b5decfcb4384bfd6da1cc41f0190f8639f34f81c3619908be17e7b2c0db2597fe9c2f75196f62fac91cc5f263679d437af3fddc332cbb8574284cf4cf658b6bc07752ac34b25f0becf3d4dd6aa1533efd448e810bfff84824f8b430f6f74d64e8fe87a0bccba5ec5e03973093e2fd5b2c5eff494278aa4c263e8e0eb2ddebf39d30032f69f0a1cea43659698d2e3f352b289a897471ddd4270163eceef9b7046bf23ef5905f66ff788fea7fbd9feba527a3f93)
(br 143
(pk 9 31 0xb2b4267a750741f2e82cee6509fc8b46c6b9e4f70700ffe41a2924361311a3ccc24f6a1a229effcb9df967cef86a8a436fa386f6c7fadc202bfa5a076dbbd6b7223c6f3b10dde7223fc86b7544e045967a8e850db0b19be2cef85f7a036aff5f81a2c3f85e59f3af3e9bf9d99de12ff5c7d1281785b6ced691c3ed463be51e25b9abdc2586bb9364fb5c84061290cf3973e9f20e3912f3b1252eb472662dc2e73aa4755bcc06db2cbba5c1a42b93be7c77651ddf272263ba5c035ac2c6071868e8f3976733918207c17bfea7cc380e652ae07168f07c7bbe4d35068fec21b2d7a8fcbaf31b996eabccbadf09b6cf53e074bbf60f8fed75f9c98bd48fc2f63d6130bad1158ff6aab8d594d383bcc07bf6bc8273f350ec20981a0ef4b92237792439b5bcd95850ef42fe3d06a1de6c2130dbd46e0bba40fbdb3b06ff7019f46a7b9e779aad03ddb65679896e5a1904e5ea19d1569bfc4b1591cfb317265c7bae20838fe390d04ed4566fff8ff6a2569c6b144d7fa09abe8f46e511185ad332f)
(br 159
(pk 8 29 0x1dcca9303b543a5fc7e9f59b2eb2ffc69ddf0bf67f9a72f3e81c42134792486b2ea8b1ab3e2823e0fbf6c353d1e5d0d1ce5d69a1d860707cea0d65dbcf61e844bacdff88469da994bd6f10c2fb0de975be7507c582d3603453fff7fd33dfe3632ffe7cf90ccbc331603b19ed26a452620d4396f7b07d14bbe70445f8fdff2ea1507d86d492cb31ad126a78b4d4535ac4b63e73c7a1cea0fb0dbe17efcc6d34fa68773e83ee49d4ba7b62cb352d3f855d956b03b8cc69307d865d0958fb5d705b2c65751098aae5966cc5570db180c1686fe9f416439703eb60705998530a7f2de66f3c36ff19eb89159199068f69b7d7bb0ddd9e3d757670ccb72ecd82559d735f2cff071fda88f933ed7b988966307d8649e58feb51cd7f5)
(br 157
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 164
(pk 6 23 0x772fde96bbf2c726603964332834ee5d29611ad16d9d41f5ace769ade7a871632c58d9966b9e3f8654b84ef9eb2aa29a91da6773ec1ef58bc7cc5cd24ef92e4b)
(pk 9 31 0x109e720e8fd8416febd28785fdcef3af7678869b10957a701867b929eac7ff705bb8d4091fde4149d9248acb3a61dd417d2a92673227f5dc7e0fa1efc7f37c421b3b935a7076099dbe95491396bcf747e3fa1f3c774728277128051b12686cf075056b319dc77d7f43df83e3bb843923c2e982d69afe4349dd26799f7ed78fda675f917ed76be45141f7c8f6c9bf04465511e5c5796ff24b3d3209fcb5a86543d35b9a8e25bf607ad6a78fca71fab27d835673e7c904b70bd9be593ae3d840f69b92632489619d6b913da9e87c32c82e4c16030d954faf382c29fef0e59eced14db7d2ae7cb3de77ef8f6080efc7f52195e95825091bbac312beed74f8fda6f4febdbe50e67ef8caf95d2f34bb4edf01aca4d4843cfc255c5085f449b510aa8a527e724c2116b465771e77a77492cf7ffe585b9169924423f61397dc2cc37d29d6456663b83a80cd6cb5e4d39cb3ea38b7fd8632c53d9ce49aa82e7c5256022a999e8fda74472ef3d068d77cca65a68e7538df937b599fedf47679ff0e9f6197456d3b78437a6fa9678a5c9d514b60226d54666a8769b1)))))))))
(br 121
(br 143
(pk 8 37 0x11c263fa634abf170e630947ece97f1a1b30d74b46ea269a6986f643b2cfe46dd246f5acc3bc1d1a372f2945e4683b6da64d5998fcc591bc78258a13458ae69a940f29d4f34fbc666359ac72686d7b9743a138c51b562fc1ecb7397e41ad56bd447ef30d84e7b26aad1e5d0504a1f0697e113153d1efd86c272e957a6476d8141f178fe4d457229596cf7f45f513923b055b68a855f815e9cffe2b2fce77f8f61563e19dee7fdd23d7203858cdf2c37f4260f9dd9b67c291b4a5adb09409b9f5f04075ebfc5e470bf5)
(br 159
(pk 8 27 0xd40f96a58d7a9d1ee9fafd8f75d4c62df1a6b0e6182cbf4c75c39fc26f4b873e6187cc151b14b1a095aae85e6a9f20d4b7e7cc297ba1d4b11e82b8c49e02e79cebdcf93285aaed4018d41cbd3e6397fe0b124160e5e524183ec33fc6d9d84a3fa364a00ad4a52fff5a07e5e79829f69301fbcc413d30bf8d6f74bb8c059fff07c7759d9d4f38d2494811a7cf719743f917f41a5b12cc7e603dee7b71b2c033f4f42331ef4c74075d6afd8fe0f9df1a7ec4c1352c363f140b622f0941f14f7eef29564d41e0445a7e4a27f2e4515c65f9fcb28a974996c663fad1a96dee0234d6ff86c17e76023f84aa51c750748e63f5)
(br 201
(pk 3 3 0x105a6ef31)
(br 87
(pk 6 22 0x3fa73a4f5123bfa2159350fed5c8ad3fa36755344f7917f48ebddc6a297024fa9c73dbc5a5e6bf3c7ffe623f975ea8d)
(br 161
(pk 5 13 0xcae4bf63960eb4e82023f98d1a5298a345613aae82f53de76676e751)
(br 157
(pk 1 0 0xeb)
(br 81
(pk 6 18 0x2de873d621173b93bb8c253056472c1d1ab8c2726b4cfcb2374a057f406e5d1498c634ba2b)
(pk 9 38 0x5709645a62f0dae91f9ef5fd0ec34994ef9310b594666dc885769dde974f84c32c8d932d1c232d935132f3c5a02b5d7926170e394783bce591b3115719569dd44f5a845c924a5c7e3587098ccbcb2358727bb9f0c39dadee799565a77cb0d81de7d3ff1edc6974f8fd0e7a5648c69740729db9aeae9a1ef488c0607ac7068fde6f3e5adebdcf756442a21366d9d8d65cee33007cb6299c93d44b7b28cad45e8273975e81ee9b12d6e5ec8e2534c6c2fbce12b36210dc885e62efba1b2e93a66d2269d94eda71345742a27e1cba2f0d8fc062f94eda77fe9963bdd5ee72488bc7f82a839e21f2cd3b78be538fd228d0da0976fcb79ce9f4dc2726be4cf8717b8d05a75ee8d0e73917e58ccfccfcec7f32eae5bd74eecd8f485af51111a97f861cd6a9242d04361d0bdf7678fdaf55cba5ef9b15873c126a37cc7f1086506bd24da156446211612bbcba13a5338fdf71cbe6085f7b9351af41780de79605b4cbca71f9741ceeb22b098bb2e7ad4739ad12f73284de653be5449a32c1da8f635cd63d6394123af7676c3488854436cd8e75386b678cdd5312cb0dd57981ada5))))))))
(br 161
(br 139
(pk 9 29 0x18a888cf6febd2f383a65874f9ca4a0d1cc6be4260255fffc2f8b7aa948d2f4b9dcba43b8c1d5ee7b0e62b49417ea634514ae6acb3f23d8119432bdc2a7cc4bbfe39ef2ac69da390e63cd36d96fa42a88ad567b8d7a5908cccfaff6180ea2777a45efbe5a7cab5780eea678ae038ce1407432ca7d46847d5b0cc4c31cf19cb9d6a119aae5d12c362f2af4c861a1af33edb7a17ce47dab1973c0f3dbbdc6ab8ee5e5d7fbd4589baad8b2c06133d83a3eb3c939dfac53c2df93a2b8d215217d42b83acb2af9e55b28bc2f7a634cbb5485d79ecbbf218ccabf5590e8e2197b4c1d23acf1b33bd7bfcf40e107a0eb3d422d2ee4feaeaaef511ac98c11dc0e9795617825238d0c77213a7b91b148d39bf620b3bc94b32af0fc833c3c617bd8c309c580c274a46c399e72baa12342d5613779ec1b3e7184c66d317a39428556a85fa85ecf3d80d42b3043e9781a3)
(br 123
(pk 9 30 0x1dc099799b110a8873444235aaa843ccf9641ca1a785827d3fa82ccdfd58b8d26b317fc9163406cfdf698ee0fb0a74d34711c3a3fa234fb4e09aaefaae3db670bfaf776710bea04f5d78ef9d827e96591a5e7d327e7bce12c11de450e30978e60bd8e50e6f8778a021785577a45b9f22b2c4a20c3e6fff4722f53d9d09da7f3c13c3b11c9dcc6ab04cfb1b0406390bf7cb317976c730daa6f87c1385402f67a0e813725d821ce103f537c1d55e9df88d62c7c15d8fa1eac1d71808347782f53dfec8a612f7f50efd84efba84c3de825601dcaae4180f3e139428e39ef718bbe7018c5dc9f03ac85906bf0e40fbe5f2e8fd09dfb71af7f5007ea6f97d861a2adc9543a39068cd6b09ceefb9bf45f2876991cbc5d17c13d4cb4dc225eab417ba508d77c35fa4da687779f5257192785775b7c1a02913ce5e37)
(pk 8 26 0xdc1b8580b17f9150c5f5900ac98b29c8bc1b82c05220369dbeb3e92362914bde73955cb8c53eaa3fd568e799e17f185be4e4f437042ee11a7cb28e4de3556b3236d617dcace63d0387c473987234f5f4ab97bf2fc7d79c420ec7d42163baf93ab5e557ee8b12cdde634506f6e44273d97ef453052bc9d05d9b2a1e27684a3de32d94f8faa2360dc2bb118d5c1bfca6b06d1c1606d9e34b9a75167b6d14fa5525372972fff289d5be6fbd1782e7b8beb26fdf8f5dc9d1fe972c1b4511a8974ac7a7b32b0ca5df3194ac197e1f0bf94b8faf755d7480d0a1b2eb5e7d82f5)))
(br 116
(br 191
(pk 9 25 0x1c859a73e8d3d3234adb03446463e55fe1b0cf0495df3ff0b3c87390db0dcc5625a291cc61b88292c4b5ea1ce259542b11f28e7d296823f041f613184788f91f6aa0a37ad857e63911ca441f08fa38c628c77ca5f51a9ebd40f028ad048ecf614507cc76f12ad4a57a2b7a86cb41f31b090e8f73023f0e053d1bad99646b96996a8f83e8ac2916f9dfd1c3726debc937c2de37cc886cf9c252bd5911d7514438d29c73ea71a3c963cd9ac6ac9055848641df2e883d71e7f8ce94cb5d3c0d079cb4c568d4391cc44b2f0af5a7aa5294f6311b846f53dce716c16a0f94b5635df33e8bcedb2a9ff15ea6f8bc377f98da6ab4891d1e55faa9e09609ff35a9455ffe9cd32b0afe0948d8aff7dd05f21643df7db03685363ac3ca8721d36f7d84c3050f7333)
(br 201
(pk 7 26 0x1b87acb24df8665ec4bf8230a346e825d5a0dfd5e7726231dd57c925be739d40f457ec363d17dfa885b4709ec2f6ffa866a710ac46e0974cba3591952fc5f0e0ce54d4ac8a7569c0a539754f4faca1482d4c4925b20a39bf5635630374c5b2b06e4d0f73)
(pk 9 28 0xbf49ad2fc253523c7d720b739a94e077e48fc24885a38d46eb7fd0e5fb3bdf23c83269ea850edf79cfc5aba6f99d2e8fcc6376220847cd5d9cc72c4b1fe7a73a3dc29f58dc8e025e499597e6daad6fa82fcb31750935a7391cf7fcc62b79deb445f8686c781e7b11f246d5438d75e41f5985880ec2d58c689d475f50cc965d3bfac81ea7a390e9242acdaca7188dc47afc2b896875586905c86e62477d9848ec641239592243cc5bf050e7b20fc8e7a763f20c79236a8fb1b9eb427515a8adca87b041d25e13b3a631fbfd266a5d3d4ba7da3c7e7a2eff8663f2f4fef90f50bcd1e635ac7ebf7515a1ee648a547e1ad58965526b52f4ec1d43c28f54e48df82763fbe52a694ae7295743323978f45effb98a266552e8be9f1356d96df6bc8ec455f4ecba560ff2ab9e110a2a9997694a75fa84fb6fb08df3326d1c568a738fd0648a281047cc542df3ea28bc047fadf991cf4a57511d062f83596370475b9163d3)))
(br 186
(pk 9 27 0x27c6e73b2d0edb58e5f9ffbceabd24496179e47a1ba1c91bf61b2822b6179941b8bcf384910dccc5fb9c0fe1fec1386fbe39c6c77f90d6c2f3ad3d94e0ea1c1baaf4223998661a4a838371b013e9e84ffce359b2fac32d95fea36fb0d651eac3b816545ec307d567b0db0ae8eac8aad6b75b8c2626c6f1e10e5e7b29cbac25a5b0dbbf8ddfeab626f86547c20d759edf74784e88abff2af2dc96f794eeab3a60ce755b8cb7839c6467b09a3c5e8734e3511179996f7520c6b44ffdf14437558be63f0e8e7b6768c17dabee09e8c269f0bc1dc65d721ca89d61dbeff6228c4222b796dde35a23b83b3c3727e84a1275befda8a175e2c9199bd1c946f4c9f224728cbe9f06d46ea2744a397b13b3dc87f38f77c0d1b836b58358fbbdbe2355b8c8301fac9a6a17cbdce39d6586bf5b974a295e94b4639a2df028c61d647a73fe7d29427de3931db2974e5b73)
(br 119
(pk 8 23 0xdb2cbb98bba9e25b3aca938cb35b8c32d9ab9ec93c78c2c7cc655d532a6847d66123d9ae920a47d20d623b543ff8621b20c27a541f392aa5257bdce2d9f8d35b9260dbe419671f1a27e955662054dc0f59b091c36ba5c64d77a35c96b2e65117fc2a523bfd0e9128f3de71aa8b9c371ce61650dd22fe885dc876123ed8ca8708772cbd53aa866adb7788c8e238dc0ffdde9782248b53bbb3bce1bad)
(pk 9 26 0x9ccda85e65739d695be17f1ce7f877445a83a08c685fca7316fb3b439edb72a1cf64c5fe9239d22fa5111aef733ece748e1529ce0d7a5e7117dd3e6555c1f7ec36c2f57f50e7d591b837b787d1158e49cf218d4be5b0df75d566ddc179983f732941f1282fb9c09e4a908779517f0272a0e2db6c6647a24a8bf3e66c43e90425ff390a95f5194d3b28be8dfa5b78d466a548b0ade371e911cf7a77815654412c6e8e77c89bea58277b9cf54123a47086a5ffe3531720d98814fab361b9d08f67f9dec7c7e9c6270c75a98bd4f571a3dd3b1b9043e21e17544406e9def50a49feef1a91c8da71f5c82ac986885cdf54a3bc886e231ab46785e579f44443e7516f83e6f86eea9ee51c22311b86e652f247d823aa8b537c3724444f3d2a0b0bb922c2239c8895eb9822c4d504a58d5a24eb1e44631a8755e1401e0c684acf029d544b997935a3a1d1e47f9c771b85f4a04e95be4d5facc8e1bb0bee8f627f53f642f3cf4a79d8b91222208a6dabda3)))))))))
(br 139
(br 119
(br 158
(pk 9 36 0x7d868742be436db0742736ac82dce6302add7e014ca977cb4fa1cbb96eb5869f1c8ad420e84e7db0c6c05e9438456ddea1ce4db2f9f61b3bb7d2fea23db29ad940579e3ffcdf3bade3b9fdfd79d1e0ddf8a1324342a8e1d4a19cf3e85cdf7a37edc0805bee70a586a2cbfe61ad1bea361dbc1470586fbc82531a17fbe3fa0bd2170c8b11e844e87e5c72caef46a8cfb5f0db2e47adf7d4a65014577a34fcdb3bc2bcdcd7f545fb07d8fef9fea4fafb80c220eade3f84e327fb4e1101c3968a779e3e8130d0e2c1d64e947858cbf61d2ff6760363fbf047a7fefbd9beff171d464fa6d3dc51bf567e005b77c1f275b6112d11c5c2ebe57e94ffef6906ce43346cfed0fd1b4b33e4a6e42be84087ef905bf36ffcdf1fa020d018f2634711ce583006a73063993e02a5afb0c72a15923bec3f4fb8207f420a69ef19505693e4a6e4d3efa956504582fa885c08054192991a0ab905ddcef508e6cf08a2acbe986df3ec0a82870e6938af1f4689)
(br 102
(br 156
(pk 9 24 0x8deb755912da6fd8fc18bab08ff7cbc42ac6891a9d0bc671cdacc2627b599356b1fa16ac2ff9c7523acbb3c3847ab73865ab7edf73d8fcc56b4bf823d6a3fe1ed36e3ac35adfe72b371b4c4b494a7558b07ec4ce98bab597ec1f06d1c16a33d62874fb8cc31a6dbd9c665f7235c180d4683a706fd808cf5b911ac4bcd37ee1506b3d83a32771ddc95eff29da694c360147bf527589397c299a19d358fd7ed3e328759559ce4e8fdf61cdfad67daccdfc339c7ec6136d7da188f6cd8d0c64e05845e3ed1c02bf2cd4eb7fc8c4fc275345eb2a2c39b83f7d868c51a2c63929b67d26a6e3103da31fd89ae466944ff7c1eeee8f636c2c464dbb3179cb7d2993a53e3e5982f8162ceb0ca70bcfc2f93436b23f94c33a4a47ff123d8e4cb0956724d5fa2bd66133b3eb929d1231cbf8fb37957be79ccbfe398d2cc49e37d59f9f7193d0b2f3091c3a5fe172ad5e3df9c639d5f74bf8bd8c1)
(br 161
(pk 8 21 0x18de68a1cd45f2c48eed410f6c69aff34cc6ac83642f397fbbc0660d298eb63b4fee31ce96529a95fefbb833ee470d1f72f3b9066fe0d8bfaaed59bfd562c39122f3d614176bfd64bdd0529a38ff2fabcab2bcee2efc22acaeb24efceac7304c26279b98d236d63176a0a34f46f5788fc60c703c7b85dedb0bb90d98320d274555d662cfd0ef5ad35b8c59fa0bbf7ddcd3e98c8e94d9d9f)
(pk 9 32 0x30c7bc2df1669df8d3639d412f20b4f8c77ff7355613a754c9881e82619ce825ee36fa2abe2dcda537d44eef386c339efaddee49a7dceffe7fc9c1b3ba0df8e47b334a0e977935a76746ce17be81a063960ca701f29904fcc209a3997b9c047ea5349dffa652b13189006c112ab324d3d3fc1b17b9294c5dc735f06397a2aae9ae3cc38261d58b0bf2f12f3aadcd0237d044ba98ec70af99d34739a47afcf51515fbe2bc4e2582609f2c1ad66162472f11f4c2eabb31568e1344c1b24dd7ea53133428e18f207a097b8d271cd5a28b478e653598d077b225de630af719dc1f36ade32515168af3a8c6cf91a24e24410dbeedb6bd14e7369e94e6343b8fae3c273120d2aad3e64191add47fd9d924ec2f9d42f9893a0a6e3f3342d4265754fb778913efa7503de63af9c24cb84e3618f3ad05cbf63e84ffb4d5fed)))
(br 94
(br 156
(pk 9 32 0x4d9c9a6137a6b16b9d1dfb7fac9ed67be7d63ececea7ac285675fb39d561bc02dfd6556853dff18fb18155bcc2830feb4a13d53c547fb17062aec834f61e14ef91961a6c6f3830b49d8f88f4f19c31b2bf013d2747f61aac2f96a84056f0b599ed8fe142b7df63ec43df36b0d6619c1d39c1a1294c634f1bcbc6f8959069f986d63ec9a871959a14f69f63e16a7849c1b7dfee43befbfc5f37c4aaea1197c96b3c6209db02094d81a2273aafac3f4abbf6159bd23f3eca77ed8f9ece5d625ad6855f7d333dbec6679573e160b618a69d57b585f3b8c8944d125f979c8da2fa38f6c621936b34f81184071f70627ddc1a3fc3c3abd19558c67b17ac1617c089b427afba7f6c3bb6cda55bd97fe548229f26f687ba120cab6f948caccc580a9bec672750bcfe1fe531ca74c28e6ddb39e773bd1e9bc5588deabc57e787a73d58e7112ae9e1888ba957b631b58d3422c60a8bd387a7747b7d30a19d4bdd5e3ee9c1d021c98894648ef317d647bc2215bd0a83a37968f6f71d68432e73e87c0f9a44702245ee040d3237964584805a542fb99fe71f55f5708cea32df3134b4e50a384cfc1)
(pk 9 29 0x1ce0aaaf4a2c7eff5fabe8ab0896c584e709d5f52a0849f4d30377f69ca58a08f98c68bfc4b2f30a0a28fd4b370973e1f65e6216d3455143d987ba756048965ed34faace414a569d9049fd192f2b1be034fa8892ca6a14a72897bfd56728e209ead6e5fe25a2a471e9fea572051fc7a7305a712c8e7fd3cd38a84d0224dfcf0f41f7dd4436d369c5f09728a75165e529f85e17bd4569d99a6178957ca759ac8fd4a5639ab11e7c7587691a4567a41bcca7438fd56723db9cc5458c4d59bfd5f07c6f5f88d64c50ed3ed1b6eaa88e7772f85f496848a863bf9c2fcf8ee7f04a6477f336cee17f20b3aa9eefe896218a5e55a387f2387fab76bfa43178c81956559fdf46f0861abf5983dcc5a63baa1049b6dac253b23afa11ff8d2ee21ba8da431601cf84a04027d07f03b637c133b010b4fa0e798418f89556dfc65257a7aa8780b3efbb922e9a1c6fe2341db0ca7334ec9b7e61fd1dea9))
(br 78
(br 214
(pk 8 24 0x12f6f39cead11a76d6661ab43bfc2fab9b7a70bedc2f9516030ba7c2f7f9bc751bcac05d4e175a9e3f699ce17adcf50e951fb4ffcfb08a3df42955a7f0a951eb78d1a7b45bb4d904a728d39d2aab8bcfa05bd7fbce9f3e88b4e3deda8cc26f0bc080cb717820f6943613afd4631c03820520fddc9d58d55c2e7d36a1d3eed591bc56641d4e74d1a3fa343b8ea1e9f0ba0a5ce7369f5db5f)
(pk 9 29 0x41b1f17d64da2d0e60dda522b294258515ffa67d05828fc2f478ad06ccd3a123c0cb3e68ee83e6599e9dedc028b29768491d79c36a5515bcc18be3f3e9e606288b57832f5b7f73cf9a41091902dbb91430416a47e2b28db8640c08720958eff6d81f1e390576949832fdfb80b647aaf16027d11a280c56e68fd6e862c2299d7b9ced7b4c460bc27f4866f9917fee7dd5e08d7c369382e894a51c205754278a87058662890cb69f719a1107eeedb77f88a67ccb78cbb906c904241b4be3f7daf5143b4d428576bfd849a072e1f8be3452511429b71eddb8a5dc6ff0f2bcb77d8d31ea5294591d23d0c73d7c5609415b99ae30ceeaa9e438d171e858a4377eb22947193ec0ae8fbe7fdfa8f14d28fba01474172b236be39db6eb820cd2a35e743b4ee6bcd3e4702ac88f6e9776bfd8444b239237bf6ebe3192bc8ea1e297717159fe379edbe85798a641971b444822ccd0df1e0f6c7cfd530ed357da4b746a94fc63f8699c9ccc19a566d38fdcd01bcc0a9f4b92e8e6d9bce5fe7d453ba95a62b95ab))
(br 70
(pk 8 24 0x34f6b09ec13cc8c82ea768d915dd1e017b5120989a5c664693f14a39db0eaf93f4a08f0ea5dacebf63f22b942afc869f3d88d5f28694fe33cde562919738d25e413d0495b08bc2f8567ef8a4c40a693096b5273ffb7cffbf308922ad2d76f1ca94fe8f30adf0469af943da2c5ac5b8c7a5ea56fa0abe0b12037de346788e02565aa1125f805886c0a17fe45626f7837661393e028ea4975befa3c1dc498d920c66dbbbe3429349ce14a8c9f6b347b7f8c477391b5f0f6e51a738f58f95e75df0180ab7a3091c8c80c327aea57a8c7b3ef3b4e518b9f43e196d9f408f4f67567b1f4bf88d65151bf0c163)
(br 96
(pk 0 0 0x0)
(br 62
(pk 9 30 0x5c047d36ffd8432da11d195efb90d159e349bd48da72027f6f89cdc6728e28ef949ecbc05af84734d090cdbff823fd4b9c0499a1a52847a40a91f967577dcb45e233be986f4531619ec7e32874f9dce723a3c56a56f904bdf721b4dea3477f30f4e5f0ce6d4fa85fb719c85ffeb673d0bd685f36a1d1ea169699673ed1ed0a2355dfe7b4aaf8b55f61822c02f85de7ad2325fc17f80cb517cddabf5a69b8591c6d1bdd45cdad384e705c543b7c52e5a621a380c17571ecefc282df239ce733e3ccea211fdbe7247696980efd1f88eb73251f6f18ea799bcf4ef0f05a6f4a410b9045c79da1cfc62c8e8a7b69a1ce654c376d7c6141e327f1f57cc4b51533adda70a71a059ec0ac5146f20b49e6647e8f05f6b4d9a57d1e2379bfc8e10c599a0f7734af3eb3da779c152b4d0f018886937958b7617abdc2776b4c83fe39a523d6e62ff52a29cef9a6a743914e6bd01a915e53af0c98b6abe2b97ab)
(pk 8 22 0xe3f49a59d3b8145e7200a347f327a6dfe60bed806abcf20bb46fa30e7378941181e7620f6884ea41378fec151900aab6f8b8d8fa533dcc2220343289f6147bd310c5fa865e2ca32897e9cf3411fb4c22032d28cc84382c26f0be32d369c4275452bd1c62d31bcb50f55c06f3239fc6da9771db06de11cde03011fdf43f94d288e73d7cc256fa0704d2af8ad15f71bc8e43d58a5ce55d28f6a1df05f19a13f94a03a629772097846a32bc2f3790aed57d0cd3d0ade015a2fbdb7de2f19097352558e7d55d66633d3e660dc740694d0f21f6f1bc90c94831c16918968bef047d29ee1ce7862c16d2860b971a4a7ee4bc3c160f9a4da5e5291d2f1473420230fbe356eeb7a9f))))))))
(br 123
(br 151
(br 169
(pk 7 26 0x1ec668993a053cc26bd8bb9175d59d8667f2ae0b84bbc0817f66119e7926335a01a48051d00ccac9df4224a8439eff3f38e6531d4640ecf29f42175911bd2c355cc54813ef678076e6f02fc6a1498deef2c7b59f6628f165bb7d849aece7d5aedc64cc059e752196e2c26afa4cc4c3de191bc0ccd1f80f1a19b9189ca908c6f9fab)
(pk 9 39 0x613ef7bee77b942aae522f8ccd0285202cd62148445dade71f4845af92e355cccaf9fcb58089a1e7f6c9c957cc95f378051aea8de130b98c0ab33d86617856b778cd114855b8c9ae7d409ec6f59f33ec170dc78636b19e98c4175f197c8afb27b90750a0f813da4e7db4e845d2a449ea23efabce7db05543851e3fc511b85a6720309bce3347a2e795f3f1d4ab0283e064c394399615d175a864a2fe8b77975af0b8b3eabf69d08841b34fea7203038fc4285310209da8c73c6fdf0cc17248b00e4cd4ba3f591bda6b4172359e236f8fe66d3351bc7e32a12b0c45edc2fca2eac2331687bcd1efafd8fd05ef814df2b1bc49e0e63e3c9b51a073da691aa3d9c3afaebc4d117c8129d5b2727afc227b6a1e42ff9e19f9cc7cc865687a4b6fd9fbf5ef131f446ab96c1a6619c7944c993cfc137788c0c7d6277a3e341377d98664ddb83f939f03a330adad091ba705dc9192da7d42ef4784c59fd22a73de16b70705701a9eef0e6f96f9369398c7e5aa1d30253c5a0a175d121eca45d9dacb3c620f75b99bf65aaf8fccf5d191bc73279b))
(br 156
(br 161
(pk 8 26 0xc42534e231ab09beb257199de10f28e4fb8d76287d19844f2212ead5fe89baaf3b5f80c8e12171f7fb86312ebd2abbd4f6fbbfa2f45bdc3dff47b2fc12acfb86934063795e8553e2f8c98f974e22f77cd846dad7f86f371935ea4730cbd053e32f4390e82bb1091781312bdd75694c9d01a8b360ea9e057a9748d668353e19a3827027b134f65d5981564663224abf32c9f4ea032bd665d06a7deb0f1bc625eda2685d567505c6387c685771974646f19b4c5e825591ac5642f49e55c11671a38578ba1cf)
(pk 9 26 0x622582e050db08c56d0aa6b7cea16928c74f274a739a57ac98d7e17b3288680afb3080b7c92998d40c7e11eb03e6f3ce317a81071cb7e4cbf3a86f2dc21bf3cf4c4249a6a02718e2fb7aa9e13ae3562770988b86fdf4ce319681ec944cd0bb7ccc1219b10145d7e4903d0a39f203a6bc67d80c6f15e597db8d3593a99d7eee60c6ab51c778782e3342f30b5d0bb7e5ee4281e89dc3384e4282b0c22f38ea73845d1e4f63600e107b101e42dfbecbf4e84b37a9e02892f2144eafc9a8a1386dc47162491dc44b5b8c2d666134e66eb35e48349a1566bfab0792fe14dc90f31c38f0d5afd5e03c2f0a8756114f7c3ae103cbc24a8ac8fd885d6b15ec631c0f0179d2980c36d7f2749bb929d4f08b8d9a3a898d1eff4067f5eb27b5e7d4541a3f86fb79359e42ef9d469dc66f17563d6f8c8beb7daa19b34c36783526eb5aadf3eade755788e160e01def9c633e3d614070e8101e8459d5dd6073d8149d313e809e77a55f670be06f50decf5a23fa47d357dc580a8798ad54680a3385acede2e13af68d179882e4eb919029fb7b0ac1))
(br 161
(br 103
(pk 7 18 0x5d0882e55d99f15659abdc8b1778c8b9b309dde93eab871c9e97f840f66c86132f1ca8aad0f5ee8766ccd8f34ccc6a7b8c560e84879bf0cde8270e13806e29f1ca7c582e087787b8c5e343ad2afd56a15923bcc2677d3)
(br 135
(pk 7 22 0x3e8cc269298dde0b129f79df2e3190cd09fb43acc9aab09c2c08c50ef462b38d00865893ddf4f5c6877111d0e1d2adeaf62bdc612ba3904812f187446f2d61123a4a98e931d62f59d82c04921d38bee0b851365fca3d9d14064e85fc5fc2235891d567521ac956262f80d3f9b)
(pk 9 30 0x3a611ece2e4161d8afa9f674865d318c22c5c392f0e2fafdb0b18d18bd05ba8f67159cc06c7df2ef4509c9acdd28a266433aa38e4f60816f57d2191d591bcc60587535e701a7c7d1bcc6331714ec1dfb2ebe50449142e842f132192446bf49d44e26318c68de120695b36074facbcc9fa18a4701a09e9934ef703a03eaf207c3b33989161ebf3888e62bfc2058747322a1e47ab719841d5282c484eef3151f31f593a0742d260db202d1d8a558e65fc2afd916d57193a95fd5e0b5594ece2e33183eef6164f6c93d7ee4a2c70edeef93084c6bb8fa0be34938b099c5e98cf63791cba9f23708c4be7518aad2579d9b26b3a63d3092cbce2f8349d178c45afc2f0e934797ece212ee18c68f29f1bc8612757ec33a3571dcf6cdbccc85f031c6e5844d125da13fa122f863d91d7eab17e12b377ff7d5846412c408310216e34694ed93ffa215aa5d0e445eaf423fa8749ac232a187)))
(br 171
(pk 9 26 0x3bc59891c1a63478ac8d044f5a22c166f118be2b79a7c051705d0e12864c15d16a0b75a53798148f04173aceb17e945b082e3407978ac1626495fb06a7cde0bb182e0ba82fbe9ec2246ad80cb47d829f7cf9c498b5d059d4338d2d410fdad92fd3e62b210fabcd4a111b63405f39e73c9851a0f8f2214dca72b2d255e76afd91a45a2f31591ad5d44aa6ae866ef2fc589bea7ecac06634f81c2fe6f0599f11468fdb41d514a8ea56319bc264fe781c2f818bad5fb2cadf92545ddca23d71f1085fef59cd93d0a9ea4d45a2ee295773c75499245f3191c26cf17038d4cc873f33f5e0b83be288367c2f513ef4e5bcd7ccf30b751de84930b4d8eec4e4c682e3c13033ce030b0716de7042ff59f625bbcdfc93dc904a1a17f63e77108cc7e7d1326cb56f03ad4b7d090cac0d27c58ccb78cd1e2b7984cdafa2bd27b5e6a07724ee822e04029ea33c9e02fef7df72d275e70881c6abacf1420a237dd9e139f0361c5f9fb1a0fd52ba86c26b1c9d1f43e5a2c16df479ec061103835f2cf3ba36885621df96a7cc40d49074a22de63321c1cf3512f020181e082f0fb5e7b0191d7997431d36b3c12ad45088d42dd53e073799)
(pk 8 28 0x5e073ccde13074f4e287508099d6f97b147baa134f91f667d94b048d3169eac820a8abf30d7526318710ed3c3314f85c66d3815268a26a2ef975c471a0a7d56d3bbfacd7dbe2359a29bc58d359987be2d2631d370e9735e69ad5fef0c635042d8dab57c55e1abc82fb30c3e34cbc150ea147e1318c4fce3294cf321b0a74daddeb30de1a29347517e10cb4eac3dc7d74591ab45bdedf8c22dc432053e4fd089bbe19930b81505c95f044bcac6f97968be8ef5)))))
(br 115
(br 171
(pk 9 24 0x3e9a4eb5ec7c0f17e8aeb2f16f39268eb235ed311e7b6b549d1fa167dff24ad79c439974714d171dfd47abbe118fbfd14e42e55fe4c598de76e10fce772485dcd50ac8de6da69cec21b7afc849b5176171d67a4c660afde9d2d8859fe73ce3319db0ccd51d1fbef19a4da4697796c5e23578a11777af743c7daba38bb2e05f176349bbcb686498d3de2c5d653ce5316c7b1ec149a3f617d178797d85c1666ef7ecde350de66c86619be99526e9dffc10c8928796ecd64bf2f8d09a8e715faef3e8d4bdcd755e63f02b4df279c4797755cd3db5e1b0bf8bc3e35ed05f1a929c5a65d32578fd612b07df326c42fe91de734aaedb1912ac767864f6f395ed7af761348be3cd6faf79c060de119b79df9e23999b45c17163d9de66f31f7098c7d7758e03218eeb3db7a70596d63b3c06f3cecf30b958db39431fb9abdc467b2bd26febfce2129dc2d9e498bcb839807e62d959dc775251ecc85b28fb4b9af14ed6cccef3ba7735fb607cacef03599af15b2b505700a56669298dd66939599ce2369dde15cb85e981)
(br 156
(pk 9 31 0x389a91cca1b197acbbaa7ab0742fafba5fcbf9e9c50a858854085aac1d53dc90aabd3ff3ff08fd660b014cce74bb4c02e4fb494bcff42a7155b11abccc8ff6aba55924f4e21f1e81f71353da4d6f07436ece2fbccfe353d75a4cfb1faccf662c30b69c2271f92acba0e9956f66c357b7d1c8bed0530328e9986b2bc06431cf2649598bb3b0222cb6f462b5bad8677018454f669a8e761b212cbe3471059ebcf085fd46a17effab476f266b3d4fe3368576183af33ec239ff0924a7bfcb6f3650fee23ece2c6096cbb43ffa9ec7eb30b378c3050c7fc5795f886ad659e1c5ed566f2acf27f9a5cbe8e65fcc3ba438967fefa0953a2115c62ff494275add62f429a0a8c76c93b5a5668dbba017f97df21bcc837bd87c7d0b9666f590307385f684ff2feac223da747b0e9a7b23d9bc3a5a849bacc672fa0e8cbe4fb7b6d974ff5dd7c8becf6dafcbb0a38bfc5f7ce77299659e3ca38e3a49e8a975ec7930e13cc3855e755fcbdeeebe4040f99109fe2ba4d9ef4032cca1711704a6f6daf707eddd2eed9ff95784851dd17d1c32f471f973c1)
(br 136
(pk 8 31 0x2f769cff3d43c65c9a8d5b4ef0f82d85ce03ef574065ff9abe75a1984de16c973cc5de90b85cb6d775f2617b1ee19866bfe3dbcede7faacde4f7b21ce16d8caaeff1abd8de23593317c77beb0c4b1180d3dd2e2facbcc04c37a02a19666f357f5f2339d80e996bd0aa157c32e2b2c25ee5f30afe1518d5672f6fd843798b9e4bbbfe1e7e5cf047183f05af0d8d574e2397a39a10796303f56a786ebe1e6cb0cda8a11cecf52fe4d42a852d9f41f7ca2a5d29c04366d3bb3c4b0181e3350a2ace17fa38ba417b1982e8eff0b21e47b53ec8e17640bff5b68aff7b264ba4c7356333e9868473d7d66b2028a7e5fabe19e1d3184c26f3d1e5fb5fbfc65865d352f2b)
(br 151
(pk 8 34 0xe47232067fd5be9b44136bad5e035990e535949c368a1777aadc53598b0b6c5f2d82e46fb9562c8afbcdc813d0c23f920cf9b305e76b31a0cac9b62f1a3f4cdc1ebc88d33a3982fa0323d0fbcc4f3778fbd69310a2b0d9b174ba84cab28e82760b8e5c55eb3415582faaa175e406f932ac99b8a1f1b4337fbe906b321a5c059fe72cd0413a0f7a155607a852eb262c63f15655be9cc123a93808c85d14360a5d0072615ebe3684ef78db5785298fd26855949d17d4720af821746b920818fe951e5ec0f619b48e9755f49c467ff7b502fbcde187cc2fc6714d69b906eaa5c7e052e9aabe56d3)
(pk 8 35 0x22837e3c94ea786c21c6d5a3cc2cea6b7b2eb4c8d0b87c822f624d6d5a7309bc58adea0b05a8fb6ccad4c6d3bbd86be614d614d9d369a8c82887fe77c98822c36492dbfaff17d9d368ad7b98d27d50f4c33ffbcd55f2f3be342e2c0682e417af1045d0b9a35471f82d7ee72bfe68a03f04f3411a87dcececb7ddd12c6d12cbdcd0c92a1f7a23c501b73858cd27e33d9e8bceffe62767313182cbe0f82e2e13ac725e93ce85e827e1ab36db0198d7ee683e716172826143c31e855fc4aced0c0f0db09c5a73b80dc987fe6d1bc668b561983ddb08abe0a7101ad83e6aab49fc837d7c5ee49b6b6331fa4d0407d4f33d9ce7a1b30c501e98f55f2191cc6ff6195cb84741c2934520ffacc56d346d9)))))
(br 113
(br 171
(br 114
(pk 9 25 0x394149d26390529c2cc1af23e32137073283529815a772921f5cbce653060351f320d986b28947b4bdddde76bcd22f9a9b59e1b6202a0cb8f4f986b3487353cfb4bace6e6b1f49c7eb331ff3bd663eb1872889df521fb39cea7927339f662bf414757bccb1ddd9ea2fd97ea74dcf30518cf9fe0615ece967b2ca65983d253eca24b388670fccc0d55fd60512aafec29b81e75b1039c4fb4fb90598f8280c33a6e717c87349d050e7dc99440aa79f68f6ed311c17f6ef77a80bfe0173bbf33fd25eeaf232bb99dcb9fb750845bdb67f596e790b192fc0e0332f39863db79cffd785f0d3063300f1f0cba8b62d5700d96673fe7cff5fbd9fe3339e886d97ffcdbcecf4818853efa199dd9e7b0ea90c7cd69abe78355cdbf311e5cabc9c97ce8b7d6ef0fc1edcdc7351e7c4777ff897d3fd80d053f2b)
(br 102
(pk 8 26 0x17f5f342fd798c331ee7d8fc1eece9c983314a6b739ad24707f835f86ce3f35821675989cd2f3ac9d6d8fceef380dd5390ce2f4948f6e1abdb0ad96e07b9f6c28f1e4b7d60791cfba179ec58cd33ff1b449ede1c7eed413ba1f7fe724747a0869de676f61efbce4299956e3f59df9e6660df51047e2fb3a7bef7aafd319eac4f5ed0b06adc962bcca8f8c5a47758ff9abe0794e415fbb5fef3bec36598696ee77544955c65d55986b9b84c73c782bf79feb79b70843b7163351f1a4161750fbb7471efd45cf334e98bf9398da64194c7b098351a3bad7a7c49fcd63e60cbfb7438f2399dfea4397f66c43338307d66635f83585ea622f77b91fe5e7fb2a3a9)
(br 99
(pk 8 26 0x1bfb5f6e9315a3cc48ffe04acab705439d41fb6de71569190062bbcc867b5b1ed8c7d04af6f33303536159895e436bc9608e63fe33318960565d38ff937673a86726cc615c4b3e9af5b9f1e61a0ae572e24e564d0bf6d7babeb34b98c7ea1ce4e73db4fa60e47ed2a3e7d23899aff4806b66fe7521936d3a7c67bcd30698982bb7441583adf657f50ea21e4fd3ebdc7b4319bbcee92653b67b7c66ffafc33b27a1c4b3fd1ca757c472b4698acc8f598adc929c3391c0c7b631f62b47bcdb2442c9fde6bc676f17)
(br 93
(pk 9 29 0x5ee2315bad573afcc758ba2033fa659d85676f98cc55d6323ba17f6bcaf725e6a57b8fbfe8cab6a20bf4ac75c759d80c4a1591ce417a7799dc4b935bc2f11a5fa74ce17bed1fdee6832a432ff4bf2b0d60634dee3bc3dfb4ed417513a5f16f129a5c74a53399557108be3243f31a5dced34ed8d3dba20bd48b13194463243397980caf3fddd1a2b7341a1f858364d1eef4d9e6db3da8b09dd8cd790e1a1276d6c2f051a7fa06d1191cf6add7b8f4adc4a5b19413d5dfccd3944dafeb0f9b2842a2fed5c35e6dea2db190b0ca95eeab899983eda56694c9d49c46f484c596cea3247019ddcd0a64d835e663096573e1eccc02b34568f3ec347fc9a48677b8da7b46f793dc5f0972787da3c57de0d602a47c27346632b367486c67f874b677f865ea07fd02b98fbdbfa8219dcb279e784dabf44b7248e62248cc8ec62b4687b81b3b841573983afe887648f27743c82ff7b6a4cdbc9e3babdcc63689469330bec9ef8324f1b593c5f7672119d78262770893da451f69933a9fd32030ccaceef51c99a8d31599f6750b0f735f6f6f17)
(pk 8 25 0x25c1589ad92e2fd66780d6f17fbc721ee15a6dc9248e64cdb2358363056af6505cee9273e17c7eab91d94344724f39cc62e19c9e0afde6d92ca7611cf96cea6bfbdec5c2bdb7f91c4b2f85fbdce6bfae71d7aa7aad81b3e17d944c65192d9086d39d93f6cca259363f0afeb1d3e53b3a884ee85f2977bcef3d382f9d426dbd796f3c7ba205e5fecbb6cf0ac5d6e5b77a8dbc32b1c97febcc42b79256e3ba4d89675512d98da767e766d9242e06abc7753ea22c970be72527bd225a1d93d2e26a23eddf6f183cf1cb288f6e7f9f6efd38273e778b34e08d9493b69f0be3e3185ade14323ce4b666d3)))))
(br 161
(br 135
(pk 8 28 0x14f138073950b49a6336534f6cef4dff194d24d9334cd3fff39fed30381e23c9db81bef63ef95aa9290685389cacc0a2f99709e66dbebbcd3a13a90c37da611c82acda6c629cca6484ccd7545f5ad3eb33ab6c3270bcda499cf2239fc9349eef69d5837f65195c184ea155dc60521847a7feab1ebcccc3619f798facef50a4d4f5b9f4edb309e6e0d847d3651985c272b468474f77132135cbfa92a15273fecdf21b1181464ea4307ce736edd2e9ba35a609959788e678166b5ac2dfd29ce556159910bacc2ca9eefd84e713dc390e6301d0a83ddeb37ed8f9e8af2e269894a701e34ec5fc20df6985b7fe23b0bfdc8278d067e6650b0cc1d2e43ab1861d279bb1)
(br 153
(pk 7 17 0x1d61471970549a0ddf8c7d371e51dd3b2f9ee88e2bbf67b06face4a142a0fd6c27f5d63d97df5b6108d9e919d10cdb62b8d2b599b9d9fd3496d3ecedde212fdcb0bd1f5459d93abdd42fe8be036df1a5c72ab43ff469420bf56e2641b2f)
(pk 9 32 0x2e9eb5b955c0aab6990ffc650e1b7b00ae5ea32edef3fdc4c638c69da1f31239da7f31a1e7636f3aae6569c20aa7ccec922dbb41ef70fac744430d188be343fc385fc151278bf9e1f4fecf5121f989a63ef6e469d8fe761fcfa0e9f5aa72653d9b7db4234e368714151dd318cd459ebdd429f47417d1d9ee33b1fddfc92a175e46d3ef384a50e7ebcc7cbf33b3dad6e4f744dc7da6218dbe99df999dd0877d3d133b5f77fc7d3ba5c0eece67d15aa65768185f1dd4dd0a9ec662b4698d0e3fc2e113e34be90d31d2770a080ee220e77572d7e710f05447f51f5eb0e3ba65194f707d0aed0e855f3cee232856d9b0285d2e654f84cc7c599d8fefa2ac3abf721299f443f81d9eba7b403b1f4285cbea77842741757ec820e9e449fac128bed9d668517cbee8fe19c836bc3f87db63c9c5ea11a3b4cc7fa0d9086417f247d75ff96ba25f87c276474e23caadc812ffb92ba5948d631fffdd31a51c174d0bf3c391798ded1a3247b70bd667511a4e857791fd50e33d0a83b3b5eecdbd4256233b633e03ad267daa7116bbf62651a614253ebd70bd)))
(br 156
(br 164
(pk 7 26 0x851fd2fb9313eda4f35b4dc7a7f070e769231937cfdabf3c8e82ffff9c3f32bb8ff7a0a6121505e9dc963bcce357ec71d7fb1468fcfb07d38d4f40e5b67dac5dd85db1e9ad108c6bfefdb09c9f40e5132f99ff5769ccc37d959e7571bd42733bc26d194fd3769f58187bff078a2ff6a7b2e3ffad1a07814fb3151431e9d5a70cf7c5f5ac1d218b)
(pk 9 33 0x1c8a78aeca7ba9baaedf01a4c2f04a7015ded94f47fb49ec65ed1fcff4e9c5e78205da66ef9ab438757a20bd0fe8af181463853494cd49b6cab319c49a719920518e669c94e6671d3c4b69057a1471fe660f2cc3d4ed591d3703d4f2ccfd1954e640bc122af6414d09d7ba1db61ce50a751c7f59df8e3576fbb5f66f85fff19d32decf01a142e34bfd1da784473e9bef439ed7b1eb347b9d80b0a81e0bc3fa9b67b392381466650f70a7d07c9ac223beeacc2338d6cd7ef38f6a7ff8f64779dfecd1f6da36c9ca1079a69f873bb110e313f8bdffe6b274639e3bfa9f6328e3c9eddb445f8cae61435579a446b5b2d99e83ae3ff334ab05679dacfdb00fd232f9cb35fa2e55fa8ca869711d3338d8c17799ea68f51701f7df62cf7c9d323dacc3cc2b7d8588051b65fab0bff87309d5729c1f7181e97319f72632c380745a7d6085abff611fa67bfdc52704a75981e873ecfc51df06a4ce70876693556bf627985cc925372334530b18dac63577113507ac85c27266e5390f663ceacc7c63d3f8d))
(br 136
(br 164
(pk 8 19 0x9b2b95adea4919a897ef4ef47311942fe15bcc5f427194f6195cbd82368aebe79fec2f85f654553dcf4c466e3ff194d5ffa71e8b6d5b72e3d8e41f7a13abec2d33fc7dc34463beabac76db3c58bf41df0d679b9c821f3bc96393236a3be4eff53febe6f9bef6c43919f7b5ec7dfe5eefa77b9c1fc25f9bec55f23e99845b39a677cca2d899beb5b098c116fd56f7fbd07)
(pk 9 29 0x14f859d836855bea797c2998c1b7b7cad51e50a3ea3bfa716741d109bef56f5f8799e5abbdcd12c7ea17ec6fb90ae9f13a797a6fd588d151ea688538a41597f7a9b9b27bf927d5eeeb1faadfb1edd28a9356f0e8655bdcbe57751c173d69dafff55828cc33a2a4bdad0a896f937c17b3eb1966e49195f65bdbe8e1e43a42b7fbc7bfb37f5e5983b421e425f797c8545f735427bfee707d8b9969d7ba57f0750a4d454b797dfe3efb49239d8cab04fadda8a897e66ffcbd99b3184ec7eab88d3e6fedacd885f391fdf2173d8f7da0f83b86096f7f5bf0e09956fa3d8058775c794e0f7273ff24801f9a8cb9f42f8cd385ca2fa8e1f78cd7bc3dbe9dd035c6ea25d1c966fbfc2de8f6ed47b7c1f319d4775cd3bdabec7bea735fedf1ebdabe035ada77103a6bc07be55bd9567742ff6896f903a1f23ce73c8067a8e57dbeea6ffee089f82ef0181e33439fc9887af9b71ec256d3))
(pk 8 26 0x5775abe937273904fd459e3d41438ff7c3ce740b87c7ff2798d87a1f2b6142bbcc404fd5d4f332852be2c82f679f5e17f6763f778a1932b1c91cfe9fa4ef3af76796d4456f4da369c5be3f31618711c7b04b6ab77bcdce0a0755cca0b72ed56b03858b6864badef32381d9ef4ca4babe5623f79787a5eab997fd1a2343672ea32e6815424d0c81d426ab798a3c1faf8d4372623708f2fdb6c9baf20bd93a313be4db462778d9cb89051acf6d83a7b8504d0aca57d04fc132bed68879f5a9e055ad3e539f6b31faf70b88daa8bbcc7fc657f9d584b31b2b69f684681e6d620e9de4efa8e414ef3f7f9943dff9c64c0957e72ef7abd993fcc5a875e1726559a3c466163311e57e857f9aa083f5f69f6985fe567a73a1c8e3d2f7d)))))
(br 135
(br 116
(pk 9 27 0x1ce717f4f68f3f848528e5d09cf79abef52cabef52bd1e721fd8858df565f9275f3891c2566d0a0e90d43be0bea13185c268e39f33e4488e491fd9b428de73beca1b596e7c6966d340f974c87e479f3a8e3257cc9add14265b198582c48662ed3311bc9acddbc6f992f0fe47312d6379785da850ad9fd568f5fb0c7e5d3ab7dd61233188bc2ff2fc5e51ff63e62c29ee870fe32e25faac9beaf92147f11228b3d45c2ea39a5867ccf0bbce715124be556fef34239fd873d80ae21a76e5e94ceb5beed37ec2e145d7effcab396fe7f79a320ff56c472c2625ea4c7dfe1723ef85e7ef402a38496ce77672498dfb1749fff798dfeadfb064be754f7274272edf944fe4ceb558b87bb5f7fb50e6bf6b3fc580b1e354529c1f0bc295784b742ad63f02bcd5f62379c6214febf476fbd698056a7a5b3a684bfc6aaff671accefd989247a5b04be7be032f77)
(br 164
(pk 0 0 0x0)
(br 112
(pk 8 28 0x77fa8db9f6112cf62b12eb5ac0e330e7ad6b53c34b7ab1de4e83557ea2b5fbd27f3cab5f8beb3395acf613b0bbdc51e1edbb137debda5b9664dfbc8f070cf9d44a736dec48f69d3acf7866debc1ae339558c5c41b1383362497a76e18d3bc1be35acb7ab75975ea7abed422c55dbff81bb71ea3b7d5743a8a3ddeff3a975d6c2e71c6283abf5f2644b028710d84a72c5f287db9ce116d8661d865d2dd661339028905a6825ec333e4fd09178c8d3ae1049c8699e8eff084ab3fdc924e2b5b4974c6ef310e3562b8d27cd2fa18b8992afd487a3bd52718d3be16d7bce7b04c6bb4df5d28e1219ce12d7c3111eade6b33ed6b3ddb81c9b510aeef758adda32afb5)
(pk 8 27 0x7f0adb62132aca89fc059f03a651c7b6b7ddfb524f89048d29aee0528e12cf49b555e13709c9ecbe3f656e20153e247f55dfb3892639f539cf69ee7132c2fbef9be1fd48c95efde98644e239be561667e89f96bf9c93a9ee5d09ce761429c5c67a3fdf8f3934af69865d44f6834e1130c27b6d4b0559d84a7a908fc5f5bcf6bf38b7cfe9a12c469d8aae3212f55bce717d2751499dd7e2c9329c9f523f69bb5afe62291687ff1da7f01fa22f8fd7691d0fbec7cc422d339dff5f35))))
(br 109
(br 116
(pk 9 24 0x1a63d4be854fa1e7da3a3c9524bf7c6676bdf6cdf626fa68bc85e4726866635fadd888154d5f893798f7f8243fe1eb158269447590b1c448fd1f261784fafac9a3a1ecd9890a5e49d952bfcaf6d944588eeb2596f3e06a7cfc2b09698bd9b615b9894e1724ffcbe51097f8e64c8ea5159d56c57adc7ec7bf14738d3c2a4568f05d298abe937c936d6019fe249f5209160b28ff8fef5299337ca614933f30f18b616dfd30c5d6be2949d296526325fb7d1c2fed926a2b712e7c05b7abee711c9331ef95d085b86a4dc947a3858fd4ad31581a45627549cc657b92db0b523ad7eac0531f931bf9785c3f57db65f0fc6fbf11d4e0fd7f26e41763ffe0df7f6e23cbe2c2b1f9341d29d6e139268e4b16c0abf58e33630db935fefd587c1979145e142f6d84ebf4fac8fd565d0babe09ff62311cf0b4a5b9442e1398aad4ab7bfebe0e8aed6d472620e97b98b0c8b44a39edb2f17ec67dc918785ce397105dbc2d8377da9561673b3b0aeb78fdd66adfff1145a54922f1bee4d58d285bc2319f6337cdfff93308e36355c28c74d3393e63bf30fc853c6d37385ed56e35db2cef80fa88bfc9a3bd)
(br 112
(pk 8 22 0x2c711bad47d9e6226aacbea5be135be264cc9e9f2947b8c8e73992df5f0ad7ed46249291cd5b8e942cd884a91957ca703b0cd56f398d1f4a2ea52ab3d1ac3ff7c262bce6d85f8ab5b52e96664ab8d2293ec1b13acc4ba7dbcd42c9ec7c27081246610697dc6518d559c693df4bf06879eb03ad6db7ec5dab3137d25d431232e91c0e319f7a24afca58621311932797d6ff5b704db9ce14cfb2de1ee6a3bacb7fa9df6623c7956e4b727c4e17ed6b0cd8824acabafa84fd835d68f5fa1357de60e099be7299d66eb1583a1a62c2b7bcc499f7a393ad850f7edb64ea8d5be59e06dd4be633127ca7675123d0fa969)
(pk 8 29 0xe4baf91988fbe074556bb7699bf4f619fe1d2dc3eeb798c98d0aef1ebcc8e34c5f7d28fd5f598b7779c8cace687ac9f6eb018fde693df57fd46aa579bbd0a631fbfdf2afb118ce4a71fbcdfe62ef26b4f09be5614ffeb70be2ecf9a636db0693e2c71cf8bf7e17fe42ea4e7e13fe94ff45513884e49e454738c8e0d9f127ce23d294587e5ce3a8eeb0cc82fa7d0f06cfeef5f8cf0b3d9db3ac5492a06edd4a62fd8145632af8fcc7d742b8c40eea3e47c3e037aef9f0651c9e3ae794ed6f07eede764fb3b388fd610c741f2bdde695127534d31facce4b2dfd6e6dd124d8fff8b7de0729ec462af36c0d4ad48aa55aa73b3d7ba93d5cd2bd64f315cfbbc0eb54f362db7faf73a81b4492fa3902a6769ce24cf3eb263f2629f524ee8abe57e94589)))
(br 116
(br 60
(pk 7 23 0xa7fce255add8fb0d45fe4d4785f0956c7d51e9ba4e2b53d1512ce2c262d36188a5e661731aaf7cc3b655b1f099e0c1a936bcb7ff9f27fe43f9ebbe3d9c5fba97f0e60774ce78a6f8b87fb59ff338929a392f1ccf8925b4fb118fcd281d1356c5ba51785e923349e79be43c0dcd8af12b5e0d3b33e63f96d64dfdb08ff432e730d3e528e857ff6dcb7cf33f0c1)
(br 49
(pk 7 17 0x3939fbcf8590ed20515b6c5d5fb9d6e3f8ff4d0b2f3196e16c4ab3898935fece9cebf31a1c56b7d31893e9207cfe55ff5a602b9cf5db03f7e6dffa39c6eb676cf3d9c586d304d456aed84a2b4faac2fff31e133b1d45c656e38b0d4bfd3fbfe8567c1)
(br 38
(pk 9 27 0x186192acd2eaf9219f885936a38b9df3fce4eae782cf455124c0be1f5a2a2aaba52147f47f0b054f4fa881e1f0e609cfaf07ea143c1f03f7d17d4ff8719f06dc55b9522b1143f336d96fac648acbc452df587f6e2bc2215362f2d8b6b266c46f9cc1157f8fab26ba7a2a0798d0eb7612931508ad061fe62662f6129c26339b7ce38abe50eea8c425eb50c298d674c3fc3a389cc51743f4a53b054733dcea9f31915cebf15935ea876d8bb856e392f7c853562e0741312ac96c8ea7d86950cb9db6c2cf8219905af5b636b104b66fd2f5906ac75b1c3189f8ac1cb1a5d30bdd8efc5482d303c0adb0bb0549a2b7adaca2e705e1cb5db89d6333b61c982b751d6898f08e51495ab7aadd26c1531b0b886917d138b4c56ab5dd4149adffca57f97402def850e62677867fb9c1793d05489f62a530c56de789f3582ab15bd5442e671f)
(br 27
(pk 8 27 0xbf0bbab0b0e081e3cbfd448522c79f62f2696e94a720aef5948c914a3d8c294ab1a38c3d6638a8e27d92c5641f505b52feaf73da4e3f85351ee09c5eaa5622392b0465f2c315a96ac3f2897ad53192791c47738e7c7d09e32b789dcf79edcb74163e32cf7aa944d732601ad249e0fec548fc4bf87cbcbf957fc2bcfa60b2961b1f61268d2179e7133e7cd5fe31f38c94b2aced6f870d223249f6327116f38157e39718fd86c7c638969ee5e5d26b098c56b72945fea0bf91a416f5a515d58e4fe84695a9562e399f186e40adb26975ea631c9fafd6e73c993e7cc79c85c7f04c1ae498c46b295fe832e6943f1fd3e232d83ef52ec9b3e0887ac9994ab60b5588c7e9fc2452f636b)
(pk 8 21 0x1285f93cd40d23dc9431982549099fd3796da43fbaa37ad57fdb9fd4135db10f2bcbaa54a8f178e7c9e17fecabf511cc5feab53c7fdf8a348bd4a8217cf18cb6ab414988ed59ed7cf9568f23cceb239178eac4a70291d4f294e2ff7ce9a7ca5ab318d21fcba8e87be54a2f7aac82d8a923e4cfe84a527b8293c6253d1c3bb0435833e459ac170fa1dfe39a52941fd3296cca8275eae6957bb3dfd5fcbfa1531a1557be07e2aee927b68703d8485b720ff86635e1f5bb97240f5fb0bfdb606a497866ab7fe9904a528ffdccd8882131cd3c73c9894c604e4e7c3360d581e61ff87f87615b8c2ff0d09a1e3789607b92492f2aca3ff14c271d3116ad8c09e113f)))))
(br 96
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 112
(pk 9 26 0x1d327b93aacc957f50e627bc31fd2cde6138dc314b94f87c1e6947d0ec53f613ae24ac116f3a4dce2905208c4baa7fcff0bc2bdc16829524e7f3c7d317aa96de1910c432ad47361e8e390b0291d8445533e31ff5ee61cf3ab2ab79ad1288c93f1bbe0cd5a9e4fb175adedfeb6167a7ccd389cafc8657ad6167553d66331a0cd8d62db5f93afdb8c0a5d3923b188e1c77ce8afe34fb0737c1bea7a8d6275e7491d64c7f7d499dd40bf5211ec4a6f91cc80be71ce9d353cfe967c1288f6c7fedcab6fa7ca24737df726eb37f2dd0ea5339ff660b39e3c47799240f7798cfb4785fc26b76f9ab914b115866409e6fe2c9a876f81a2fe9fa51df3e5586b0dc22489223efdb395e5f27b33d349fefba1cce5ea5fd8e4febc9f24e115f8f9fda52cff64fb1e6956619fb58ea0d43ee4eebe4ff524a9a993bf0cc4ebb7498648610ba9e7d56db27bfcdff7cbdc927d0d6f3bd2db6f86484bdc8ccc1dd4335fe67d59b1f15ee3b7b969d8cd33b1887ce6127e6c633272df7b1249b9f08c6a64077275b7b0c169)
(pk 8 26 0x127be8e87b733d3af39b744933171074f630e4c5e4c59d58ea7b901e668aad663758b793ff778ac7239efa508ec4e56b31bac56efc2415bb6d15febf20b9dea078360a147f04bbedb67a29bea7296535101f86bf22a0b102addfe4d31b930f08ac652da7b8c7f74fa4e9a8351da4fba7d86755115b8d267e1ea227d5bce7397355ef3b7c428780e65b69f4567bcc0aa2938aecc6a2bdd5165b7f935f2df5106712cd4c6ef4779acc0a2bd33088a222c7f193ff0c164261f35b612c1d3d884e70394b26ef31cf986fca54facc1f3898d7e878ff2989a5651f916d4a0eafc567143c2be310e786945198c9fcdb0d037fcca8e27e29a6f70e5ee0a9)))))))))))
(br 153
(br 163
(br 119
(br 171
(pk 7 20 0x2f4a7a6a78c73069aca705a158f96b90ee5ff234c5a4e6fca6b253839bf373f67e550557d8447fd625c11c8fc0f590bc592e73e68537df697f20ad8f07d839c9ae9cf8f96f83bfd1e8272698ce8e0f6ca4b4925cd32f2d49d3723a6875162f9ae5e0b50a6e17357ee7dfd0ff7c174416355a64918203a8b9006f74bbb15dc8555ef)
(pk 9 30 0x55b905723d2553ceb19ab2acbbaca8b6b27ba2bdd01c6635c8648c1b45ff04b77c7c3722ad167fd906e08b5b0c92d371bd29f721f732d7f32815dec7ef5a147b0e1b7223160593e0ef3913d775903722b40721c59667c8af49229c2f2d56ff87e1b3d84ece3c34f9ac1856592b1f6bf81e19d2239c31f82f4c39a2a411fd5896539a70ee3119a73e47c69c7643fae3d82dab71b9d71f82cbc95fe7c9f7516c6a1e2359a23bce7ad377fef821925418f69a3dd8f8fc432d665a96b8d2355e451715e33b94f9077c7dc8917fcff8a86968972e07cd717bf60794e8a3f43b4dbfd69a27465ff4556b26aafe40c9eb97c935228a88c6f6985dfe776fa7c4b9755aa91e592c8da2a85fd3d27bb5169917e990a0df5e1dbe5506c17aedf2aad543d33a2a9a494129d2e8e5583356e33a8ae13b4bf9ee8737ed82a7ecf61f2d62727d55f2767df4386d57059aeee05b2bd4b9a68ffe17d3f3726813945ed8fb7c5bf6032a86df2872697a9))
(br 161
(pk 0 0 0x0)
(br 115
(pk 9 31 0x194a3e2d22335eefb9f07a6e688c25bfa7766f4ecede61acde6bad80dd67a68437aa90c330b50b3af317cd30fd90aaa14f77583cd335ef32859906f0b8a4301cb9ae32bed24160eb5c86b24932b3669cbbd0233dd30d639a1160317c2ff54aab2f3718c71aa9d2e43ff29e2e6bbbc2d9b21bfa17823b9175c9229cbee6b3b43dd5109de7dd91df15fe6a3f0da14a7755438f96c474302c36a1590ae0ebf7dfe7019de2e0f3aed32ea68e7cc07cdd2e77c101e41ef327f41f457ecba0e96ca761b26aa89229d6bf288de16fbc533592182f4e455b16de85b8a5f0916629aeb96f321bc4d495a818179f483dc7dd37fe34cee4ac720c5e7ad3a1e727fd0bee4379aa871ef38c7e37047262a5d6b759bfb4e1be08feb23292becb2337de7f7990c642e5be0849e95525a4ef593ce14722e49198d)
(pk 9 27 0x13e306f4711ec13f0f45fe5c4f9fff906d62d6d3774821f1a4333f5ac220f209dfbe64274c3e363e13be5a4b57b383ef32682704699cff5f73c8de61bef2e7f51c3f0fe0ef882f6de1f6eb72f90e65af4cfed5cba3965238dffbffc7df0df26fe853b83e37b4dfe34ec6fba1a6fbfcffade974561bcd25268ca0896a5aeac7a331ae688e1f7b287a3c92e24ff670eee27f758f53ffe34a380e2c725e7f89b7be43bdbde71a558f277b901c10582d56578fd48b5e5526f7834f3518d1249a471fd338fd48858cbd42a5bcabeaa6727d247ea415ff42c5514f846ee728f7999098964d4284dbf538b65e3d45fb8d2371dfe41bc3917fc07c5935fe69d5a38b6169f09b5efb8382c4b7dcca0d59ccc18fc0685799346545f2241c935a6f97a8517dade6eb439367dffd3e479707b6f7784cfc8ea448e121cd7b9bf86ff3dffd450af355065ec16bae10b049adf694ba7d8fbf64973465568d170df096b8607558cc5f1fc0b9921bd2233a935563b93a850997bf1e8335eea2642ed51a2f9d7fa091b9fd8a19ece77a4bf608c5cba0710bce0bd09ee9876f0d995571783e122c128527587642adbdfd7caac2ffedd))))
(br 136
(br 135
(br 175
(pk 8 27 0x12e7a131bc7eb33ecb64953c8e353bc9884166524bee21332901944ee0308be9c73e07778522d222e1de4f7c77ab14bbd1e91fe8e3ab7598fb501db89397cd9f2075230a8fa4206a90eefbc6297b14c9ad9ceb274f6bbad41bd79f2f43d2fb36d7b3b293e885d9c4eb51299ba10be7b8a66d9dbdd61022452fe3bb52f8cdc9fc8ab165b75bcedc663361723a71f39b378ef5f0bf93f9198dc8a0b915b86e5ba4f670cc2e8942061733633020b22d15580ce30212bead)
(br 161
(pk 4 10 0x270117c93c7901f3b7ed2e0e86e71)
(br 172
(pk 8 22 0x7a123437ebbaf9772af44771b97f2e1ed18727c45573ef96da1ea12185bf649eb79e8ca9e2e192114ee203f7e9125ca70171a754f55b7dde4d439c465a805fb32ac90cd4f5b726677e712f441f57db24427126a442e873f81ba3ce5664d55bbdb6dfa27c9aa1e2ed328c389c0db190b5602030b05d5e3f96c861381c6399ab2d3329f76e514883ed33bef77c86eab015a97e7c8dde816f556e48cedc6a3e9990d84f42c062e49c3c170ffdf4200f797ad)
(pk 8 36 0x1df2272197709ac8cfbc6f0bc326fe318e5c3b811cd0e38c08b8e4442f0d009dee391db0bc3baf701c8adfde111bd65d497c302eeeba098b00cf8064c69bac5e53a9e3f47bba4ebf7ede49157963e488db9143b4d6f08b0ceb7e9a0748548d7cfe2fe4419736452613b1f1fbb9ec43be16b6efde8035f2beb6dc4e92203e39acc7e5d29c0f3969834caeeb7dfb1f64f6bde76f9345a7f66d26488deef6f93a4d79cb7591fd6a85f76f219fcd0e61bd3ed4f09dc45afd81e539ed86870d8972fdf6f25790e6b76db1f26a7c270bd112527f203d0eef03a285edbbf088deb26d99806849a174f84e17842beb42f1e371ecc151dcbe49e0e9757495e52a3be18847f21574968db7c2dbf01710575fadfe4f913c8a1cbf7a09442f9116151ab))))
(br 183
(pk 6 24 0x6a12a884e1b9d71417bf0dabe073ed647285a12085f1f20ff9644a9e318968f7fbad57a604a4684bfff55a9e378cc7f23f7ca92a7ec2ee0301)
(br 191
(pk 6 21 0x2ac71bd7b22427fd9770b219f4efa11e4c6c3046397510dc41779f39955bc1ba098d42ab5ba4c657ed49a55)
(br 143
(pk 9 30 0x886a5cb69ee3369db68a388dda66577b57ec3679838e3455f05efd65c5a6b2eb07de629ebe322f9ed0a3f59bbce4baab6d83547e36db9a35b2971a9988f252154d0f62e2dd619bbf4c473dbe9cc890a8bf0966fc0b9bdd6215bcee0369d9daee91eefb20bebd85b603bdeeb5985d567da5dfd6763c9c62d6ce7243321669364be779c9981f7c80391b2d6082f07b6de6ef57d84a75955924e68ad1fb1a7077bd7eb4efb37670e5697c2275045ab0c11dd7e33b677a681ea78e435f2d30dc77a342871aaee85f5dd3afe609de8e094345b567ccbfafd84175088a290a846dea3fe0bbbd14379f084ff5fbfa5d57ce2ab0dc0d23abe9f59afd049b172d772841c9ac28a7f516ee8eed7bfbb60b8ee998afbbafc5f446aea24997a4793ef5e6eb3ec271facdde72ab7f8e3bf1dd3fa6bc849a7cb8bd042f5d44fbd10f997f0a1cbd2163dde2157c271eb886c7bff9d84a7ecf5feb4cee5cb21f820de2eb86626e0523a3e096f9706805a159bfa5ea21b81b3e0ba78fed903d4f5169a2a3c37d7772689)
(br 121
(pk 7 24 0x55c6f05de472bdc926c5f3a812bfa87717a3d5b4b9bc00f475b1bbbc1bc9a45a84429e4cfbbd53c4b24bcc6f69cf8d32d4f80da9c66fff6d8f45f3fad4c8f47a8e2f0957d946a7a264f847f93da2ade1175b1f2957df724906131784d11fc1c779f6b3379640ec122e9c6a8e6fee2a2af8cb6d6f08fa4eacaa4111c6e55331a81)
(br 92
(pk 0 0 0x0)
(br 78
(pk 0 0 0x0)
(br 115
(br 159
(pk 7 26 0xc66aa71e83c793dbfda7f967493a783e4d8978f1657c963f4ba02bfc23c9b89ec93bf2ebcdf60b3e893fce3161b3d8f2418fd29c338960fbcc246f929f28f1adfb09ede65d4d288fb7f150ff715f9f5371fa3cb529d64ff930b6157cf65d330ced6478cd6b2f23cf3ffeb24c9a7e1359b1fd4435be4a733d3)
(br 171
(pk 8 24 0xfb0200c9f796c9105c99a6071f15e668782e84167781199792fefaff43d42bdcc6335175e5e6b26a9d3ffb38befdb0ebc2f49f9c3522dfbebf6f3a686a93bf01bee2f8de435943d423c97e5fb64945e59338f24aaa34d27fe379440bee436dfc8fb1a7b7ad9a70df7957ff0fe4c335506d429b053031276f3eacd84661661ef17284aa5f3bc0a0dfc746cd76c937f8fbef1f7cc0c1)
(pk 9 27 0x1228a592153bc5470fe43f30be65425511f0966fc8a9a0949d2bdf7318c7f257910c5cb65526b3ad36142ab77a22a5cbe32b2a1392ab08fd66f3699e42dbd023fa933cb36b347b9213b508f267b698de8fb79de0b9921a5c04ee6ab25903fdf2238e8b9e4b3560b7d85f595ac91ef379421bcc9982e096cc98d57b80956143c8fb47f9154192bbb221763eab1e43a5b7b044550a380da75bcaa4d013d04ed51e7ba21f4efcd9a954f506442450debaa31cef773aaaa5397c2f9e81d175f1bda90d82a9eed79ec360366c2e5550a5d6417054f3ed67f217d051409a6ab5905c5a2b9a02973304bfd4ce82e735bd1433bdc3797cf6eb29cbb5631c4766ac9a742018555f20ad9574fb71d52eeff4ee336bff790615238085ca70583c8694d6ef9493ae88f47b64d45b773e99ba20b023e8191e1711bee9101bac0f67447a19dc04fbe39738ce3b73311cf5f717c86ab27fe2f)))
(pk 0 0 0x0)))))))))
(br 172
(br 143
(pk 8 25 0x3d3ba44e426b232b617957453335f8cdb6301897e37d0cec8c6674cd726c1a32173e1bd2275e41beb8bef0e22c5e6be9ce59417d16bc658441c8bfc29ad538c941e46e0e4bbbdae490881d0f4d06745fe48b1ef892111cebbbe087bbfb4890cfa327aba4339d98568f5abfcc6973be0e5817aeefb60ec7c26d7b3b19b0a9f04bab7a89ae5e326c9df0968b2e0385a5c664497430ef2efa069dda8b20ffe2419ae348aff4c7f16877fb3619d7b92422133d0afd3725bec62f198cb6db4ef4b8b89a8505c12184c661751ab)
(br 135
(pk 8 27 0x24c664d3883e372e9b9ff967a0aecb51653288c73dfa6f4a1ea13e924f526631f6860319198febdc58e2d2eb6a22cf4c370fad06f6cbf7fae92efeafcfeb51e9a998b60a4309934ca5e07c5c022176c1d3dd595d22f79c9ac2ef438d974ea3f82e6493ce27a9706e88644ea442a2e58c83af906ffd7e71198ee2e389fc9a10afc2e7d3ec7f022fc577a5fb505c77879f6ba2d94f49f183aff1ff9b35ab1e99174cc36198b8369235cb08d7eaaea7acabe07b92d3b4cf90aeca0f8e24b075967fc88f97aba7f998251716136078855f2be254bbd6d83afda290c660fb2c38d598c5c0adb7)
(br 183
(pk 7 25 0x19646ddfeba4040632ece7777a89a8db9302a090ac6a28f03d4f268932787c094bc2be5449aef479ae98db076c94e42cbb4dcd095449a09426dc29be41ffd9444b2f0df2ccb13837194bace6c7c5f5b956de715f9747f)
(br 159
(pk 9 27 0x33099a9258fd108f12f483e71f92be36870b8cd7e2ccb138d5272e4d24a4334e6f319a7467b9dc4b2184a139f5ab8c930b19cb89316ca1f458096c86793bccae3519b92f9b14f7d5aa6543d851e1385d9b69a692e5b71a9c13420b04ff94f643784b25d8daa4c66cb24c5c432105d0fcad168b413deff038442766dc6870b8b3a9bbe704a91b25a66e8b57c275f98d0ffb00835a2b4b685482ae9db64bce0d125a20d7d17d6f1e4a7be47916fd81c2224eae329fe8f932ffc486c9ae304b2d43467c50ad08f5ac6937a41a1119cbbbd0e527f1baa2f43bf83dbca40afe8fbfd9e7b2779c71f04c291ff2e332c0689f2e33f80445ab8fefe96dd57c84a258b2bd682dc65e5bc8ab5e8b52e779bc2d96650573c9e8120a8fff438268524a0fd303f370962741eef2f0bcb60d49f1b5d7)
(br 119
(pk 8 29 0x13bb244574c33adc299656eb6703c339dc1d4f1f6c6538a7bc6c4ef671a6368e9b7e734c6f29d6614c5e6bb2acff50f2cc79f921e95fe8819f5c36e4ef3ee4c3ece5476f08bdcfa365b9f53a61b2f943d42b4b3274b70b516c95943cfb39455ad40dc8c79fb8f1190cca0323ecd6f4f934a3eb48f16879a8fb3c853b260cb3a16f2b714214ecc14efa7942e40c81c6c5eb36f2167907531d2751e057ce113eb35b85369dcd2736f287bece434ef938201d3388d5703d4f478135c60edc0f55d0f29c2989dafacd1e7dd58b415f5c1d4384e8f3ee4cb734c6d668f3ec23443374d428701a3d667dfc815ead74a924437de24ac2fb13bde77abcbe4164881d343d1e2442d5ac925e77c94806175a5bc98378ffc9f094197)
(pk 9 34 0x15c5bc575dd336ad7b86f7ba17fe54f16fb7719caee8f22fbe64c7ca4e53db859abb70e92ec67183d4f05e4c532ae8819f1b08645c2faaac927436ed7011b059640a66b0d580b7e42b5288b9758f934062bbc24f169749c06330bb932631c36558531bc36165383cb66507ed5aeee109c2df1e9a4a72490938b94c0f14e059a0cdd3653924f8e9f6e17c2c36a7d0a1e8f02cca24ec57ab24a1ea1850a69791599f67181e970a60d87522e49a759ab2d9aefb612af4cb3420a6997ba6b9316e375669d7c8a82a1e8f599f744d73dd248c72185d1ea149f7ff84b2c93abf39508cedca742975de1f1782eed91a8282e280a07fc4b388043a0ba12c94f864c778577da5d420b2585c665d7cc880e8163053df814baf953ce326b3319e433d30af0b3e8fbb326555085d22d31b3fcfd975840535c9b4c654ea1f6f12e2ea29a511aa89985979de2463ce45add0f1a799d6e723223650bc732de9aa263389bcd78c7640dd90587406cedbc9af78aae48f778ab0a93328580a192eb2720a1e565f47de119a8f43c5c77dbd6686089))))))
(br 175
(br 143
(pk 7 20 0x16917af35bc826bf79df7e717704a1b367d04d08169f77d3025dda8f44c75e5a284b4d1553e5cd3410712f2266037c607adf2e2e65a5c42da094d782b429d969f2d970f6fddea786c2605d725f0dbe6d69b951)
(br 135
(pk 8 26 0xd34390dfd3d010dc26e31985d2e2c5b19a2f9c9f46f3d49d4f4b9253ba029b3b8ca701e9ad3aeaedf1165c6cd330e5d740456cf4b5b2e9925be9f29c0eaba9e5fc9b6c93c324ead67f2067d69f9725e4c2eb36fd13e469d7c6bf27d2486d69e844cbdb4524ae526274deb4a71fabf4f922ee7d0382b839c8b8c0844fbbd24cceac2d011985c9806bf2fe2d2cd5f19a9eca730a82cef8617cd438ad16afb4cdb3303a7fce55a28cd66876fb4e896657c0d5c355a91972ad145cd349aedb81607651bd642763ee43b67a11197fd099278862836db24f853fa662e97a170996d6422cd8cfce65b6f3b1ed08f68821175d06e5d489734e2aebaf84c0eef393f)
(br 159
(pk 7 27 0x12712efde53a1c867d3d0ba841a0af90173589020738eae3335d94ba27c14fcc19d6336bcb8032e00f5bceab9686d4fd70dfde16f7f438b05cf8d684754580b3eeb6516999ae0e42abba60078d572ec78b3358932c9817ae02f92ea902e971651776e86b80ed40a4c48fc86b28a7a97292e898ebcbdf)
(br 185
(pk 4 11 0x65699ee83a0bab614b8fd6b3ed1eef)
(br 115
(br 156
(pk 8 27 0xc259e326c0a7b4a62d87d0232b5d33ae087eb93d82c6cb580bd729d7c37f25270fdab15672ca02d34571eb9567e4a6669287b93a56417d77609e6e4e0c55daf5ad535d840b297756d252accc75d9fcbb3a8811b2a5c0814128bd349e1402e33dacc2dae1b0283c5b2cd58159d335274940f512accd15c4353937903d6774b24e259c5466e33bc55e9c5571bd7b85fbf6f26ba759438a744ec85ea8aa7e82fb39bfc1a592e413b17127d90abae6642fcd58de6ad668a815d6a1078ee8238fc858deb632b8c2ebf223b86c6a39a9c5ae0a483b8ef1594ebdb1ad909d8dee485ecccd01779198670b248fd2503c49250b0bece84e9390c276a782760a9282b9cc281e3db883ae31a9986c8ab22cf901688bd592566abe1e9ad58cc273dd03c243605334f6e3539f7a193)
(pk 8 25 0x216fbaae676f20beab9a32f99fd396f2ea8497c0df6b3ef4c8c75595cd11b6d9a6b8d639a11950c578b8ce8bb20b998667571f5b35c15c5fc8d46385acdd6a166cfa432dacf18e3d309c06050dad50139971f68f3dd71be4363349195deb255c78654a7af9d755f22dbb90de70b82e2c9d2840a14cfb05d3caa234546a639654214ddd298042d95ae3306e5c4c151017e709019dce20df78295e6aab809e7d701689053ac2938661756559afc64639e680a17c0b0b8c46abf31d7c623f993))
(br 171
(pk 7 26 0xbef3ec1a237cb7d298c7306eb3ad35a45f214c0f5ba082839a0815272ac11180c86a29383f41db691026a0528d085f5906c9d60f2482ea1ef43cfbb30a4f7dedf7ca0983328350fde475f78ce5b9f85785814770b03b282e842e5bb6d0f7de8805b7dfeb6992417dee416050141af741d275271cbdb088d65054f0e6f9931662c0e7d8fc92bda9ed36fa8c7926d397)
(pk 9 31 0x1af6e8509dd593a033dd3bae935c858fc88f6c3676213bae9019fc190bae13b0c990b2fe3ce17d15ab7b1ce3e033dd1dd5255daa24f26d4a783a13b274aa129eea5fd8427358275473e6127ae0553c3d8b52afb7c8582e405a21cd270af4e83a850e693816cc46ca61d0b8c2e69d93ceab29ed343d9ccdb0275e769d9ae9d612907574d580760ebbf65293884fac35790555422941f38d68b29427a8be908ed593a7ba0ea7ba6b6994e66b8de950d92e9770bdbf580400db9de4c0e6dbdab1665fafa6b1ee0a1d0a0313ba67bbf23eed74153dcb9a23510e6df49df2b2e3196cdf645698056ba159504577cb0b8d463c75c8aade75ac0f7ca9e82539ee85780e63b2bce0782d6f6d9ac9c52f76dcfb5171d5c070bef08bae0511b8c2efe9af6b83a2e456f24515dc7b7d35e8bd25519d83aba5475c08efe71dfe5de2adf77eccd49d4f29dde9ac0af6557181a2e31f7b166dfc8f75dcd703b0b7d66706f9026bdd271bbe4cfefa548ab655b85fdf77809f6be6d957c35dd7780be608d8016ac36777c81cabeb6503d27b751719f68f69a2bbcfc75baa19c2ba2ab5a7ca71fb4d6ec38a47c12997)))))))
(br 143
(pk 8 21 0x4e8a1b7bbb088d0a6ddbc2517dcd1fb2dde5c731a61c333b7aef25ff6094b8cc2e8f77996f458cb136411b2cec033ba49e578842535cb7c9c46f1deeeceb5e2371ad68d7a4af17199e8c6cb6772f2233b971b0c899967b56658e40e8cb2d5f11a7c4dbf27fbc0b5639388981d61fedf2f41f253125bdfd658c8ee9e8064294c8e86d5f5f9c6ceb8c647d92ca490c6616258c7966559b09e85d5659ef50ad)
(br 100
(pk 0 0 0x0)
(br 171
(pk 9 29 0x1dcbc388082874ef324bbb0a778b8bbb1eaf2abf9278566196ccb75f82a4d0a71613c8fc2dec62e277bccd029f685285ddc8b35b16cbc64ee38d080bd6021bccc03ded715f2e1bc5816e5422e198c89637ff4f377d90fe4c6c8f1cacd571b5b3a9efa2d0fbf63bb060e815dde149ac63def2039951e5bf9cb4ee97578fc8fc306f7c7d9789763c22df08ce4d85e071f71e1a253002b4f17d9967371f80b85fb8a8abb28cb1e59979c9dd1d11eb3196311a5c64b7950b7d8619d849b06819422530346ecc2b9eeb905a6be4720a0e85be150e6f90ddf01ff6c305c788f43cca434decc96231df5c11f971f58c8f08d904e8db97c96e11cbd832a75c80e9a1cd8446c30300f8db92ae6dd0b9a5788ceb66fd89d8f30bd967ae0cc7ef80429828e65d2997984ffac3ed1f654f5bc8f02fda848e95e19f3f79223f93cb)
(pk 8 34 0x7132931c9ecb6db2f8cc388dadef380c19710183e9ad65420dad95471afa9e93056d8651abf53d262e2cb89ea855f2a83edb77b71668f71f91dd5aeb6190afe83e212a80d856a9eea157a4af1781f75e4af0bfbfa8555d93cea0285442361ffc87e4b979caac060f94ed6f7700daef8711c4e4feb8d58963c85c928a96d6b03b1a934d665fb1fa39af81d97f428e21f53cc76e38c78b76f16ee3f23bab4ab5fa6b6747e6a111fd26db57caa31cc69ba9f5717bad869d31fef1c45f7f4af5ee3ba756bcf41a38bd93613b07ab4141f6c92bc1a750e97ff29f6d844055503baceec3d7))))))))
(br 97
(br 209
(br 135
(br 171
(pk 9 25 0x2f990ac34220b11b7de63b85dbbe40a2e3aa7bb09f53477468599856edcec17cf3bd42ceca1f92dacadd268d0b9f0c89b7e9e6bffc3398346a281aff84f0bf6ce053b67cff7761bf65b38db3b14f69814369fed5b398332069081bff7d3b63d9e1fa4fd5547fa6adc33a2a69bb8fb7e3f05c68c523de77cf98c732649b49be726379a363c051de6b2bcb2d3bcf742f6f95a3c5f4f9c82b55055b38035b3959f436f32dbf16c0af350a7dbe72b33c90b9e2d8b60ab3392131234562e2a9f45e073959e99da1955cfbfd1f8bd85a6554f9e7213b628f83769996918bf2b8700a5693cb01f6e1584d7ba7d9e17f10bccb50af9cec0d162d9efcaa4342b4c2e1784cacbf5a21db97fafe488b05e5806bddaf3ddcf677fe308277e32f69581d3e04cafcce42b8f59a1ca1cb0b058b85f5acf5b98b481)
(pk 9 32 0x2845f4532b4cceca554fb59a216a102b4d88556bfe17b1db1a6659a350acf17cac7ce1079c2117f68b48fc8d7261fecc30e79dea3d7e154f586cf29df47a34bc4dd4db94214934bef3a7bbe4a236654f88555b4ec31d6785acafffc190be425e19db85c561385bb408d25085f7fbe110bbf613bfd569f590b773b57485508bc27087fc66b2b70b1f974c49abff51491a21ff858fd2a69a27d845fb3ba150ebf47e59c6a17fad32cb5a861b90e652c35607b8dbe7551591984c64ff5555c53de7ffa8a514b684ba559c80c39dec616f6bec856947a347f2609cd406fed2fd58084eb413bba1c5e658da55fb1942f85e5667701dbad10a859e7d9dba606ad8b709daf74cb5090cfb77b3eca7c261b4a82b97ff85f19567e4176b1e1bd966a2cabf82bad16810b5d29546a1cb313884eefd8f2b7323bfb51eb775154552165a930a3d7461ab2df4d1e754a9758669193b443defd84e6eef9feb708a6ecf3dd7ecb6525d4a9d464361fd6b991))
(br 143
(pk 9 32 0x17cd23c89717ba197c976a3332ad4f83477b32206a7f7c353d5eed35af909835fd456fad85afa5b3d038fd141a15dbe5e16c1bf2fcd48434a1991aba8362cdfa2488b7e5fd3a98bfc2d457edfaf834e18221453a958a32ebf8d2281a17448a0ed38fbf30c7564d4067569891641c2eff0b6bc634463a628ef959be0dd7f16d3e0515bfcb5ea5cc3c3421c9fcd486bf3115923073c6aab15bd943df055f3bf7cff20898f3fd88fcab7261daa09ba4b20f069918241abee35d23f4e872d789fd8c3696f89d7e37da4ac125584e16d5c67a622b1fafc149115fc917b05c688d5ddab972446c123fc4c148e130dd9d42b25ef04e4b51599569be6a7bf91d48d8a1386df2ab34b5e6405c8ffb08849177274f4270feb4ea1b357cafcc74c4b89509f4b4e556070b3561a3961e437bbcb2d6447e35126983a7d4412cf8d01dd4b2c22c168d0d10c696a1b5ee2e039a96b4d884cef33244d5447eced2f42174c8af75af90b3a853311f84d7c6989676568adfed2cc12562fb8c1a8216ab0ad1dfe092f5dd0afe35e0777a142fe211bde62407751fd3e16ab17c4c13a64fb90d96eb86550e1f5)
(br 151
(br 117
(pk 8 25 0xc22b8a870ae13bd8f23c84f74ace6656c94552b58f6f7422d1ebff30fa8f67e46db8c7fa0bf461593c49ec322297fe78a2a169c7e2bc2623c99526cf69b27addeaff0269966913be29e7ff6984d44090aef49a84c520ab4f7cdfcf03404fc0dceca21335c533341a2b22b7c6cc9f1e47c8c69a649ea2033e24cb6992279b165a3d6ab7d8fbd47f853ddfe09020d0d84c49e8efc824cef3cc3156f9cdab32e14ced0b74bfa237fa841a13827a99ddbb27b4d0522f909af84609975b9885fb30afebdc26499f91edf48b8d0e093f8d2cc0d778996e0bcda95634aacb6b782e3454993dd94c266d320d0ad)
(br 183
(pk 2 1 0x4109)
(br 137
(pk 5 15 0x104363604f3b55a2105bcf148a06350d22899e7ceccedd5444a1da6cf)
(br 189
(pk 6 16 0x3fd6ee6a1442698356624933f1ecfe6248a4e6a9755b931a5f8afe093e0d44f7842153960b136765933)
(pk 9 27 0x67bd8429aafec7d42757c83482d5e71f98add263be448f69a853dc091eeaf38fcc4bdde7b735e563de105a151d01c53014f839312613e0c27558fe1baf875137e63e93a23e4018bde1b5b9a7afa3c5bd5a3dde4d3085737aca19deb36a1fe86447e02acc7ef96125d0d6eb2a11e4ba248d6efc8f8de77958fee32685731d698d57542138046c797b04b10cbaf778235d24db30ff864461435942abe62ef198feac48b54186bd950c2eafbbd93c6604abf9a884799eea1174b0cd6450ab71acdc3612a109d5f1f98ddd820156e264c3f9a802a3f0d90c05845615d04ca629315fd69229350b08ad05566571814e44df56120371b3c420bf06f779a88ca05fd950c432b602aece11cf77785d4466048365421792cf9d42035149b55a218afe2cedc349054c7edc56a3a63e5a853afff957eb1ecf1e5fe62b323af90b41350384ec32ebd5c6bf1a9d52ecf03558074d26afeb9854823a24f664f619132790a89de3ad9afcd47e8f4fc9ce4cb8b30d897182708347e9b96018a5d19c68cfcf1fda7912dcde33509673a3f2f7d315722378577fd7cab5efea21c9ad05e4be9735f9eab8933d2ea1e3afea894542d4a18a8d03a7c2cea0dcec49b513)))))
(br 100
(pk 0 0 0x0)
(br 137
(pk 7 33 0x5e65c65aef323a2b315ba842bbd409ff317aadc6f15bb3c5676cf5a139747f4f879c6c1b027ba138f70aba485c7c20ab8c8e85767ad24f4b8859dc17f46a6772215cb6d7193ba7f0c2d457e8d3a9f42bf834f50edf)
(br 119
(br 171
(br 34
(pk 8 33 0x87a899a8eaf9edf70b9310cad151bc99cb54f4555fa163e23a4a8f847d663f699af05b51f9ed5f05df94acfbcefabbccd7d911c06f724a7dabe7b618adbe4d0b5963e8502acc7e2997badc47306873ed8f9ed42f334c9b28f3736456e0e43c56abbccffef7cadcca070bed57e5a935ee3feb0ac2dbeeb611fbe52f1e134b3070ddb9aff924bbc53bec45b83a5d231a2c9641e4491a155c3398febb0c1060cc80f6e934301e6e651bfd0b4c624ea351eafb4cdff791bff676bf91efb00835269f48995a40d03bb9264699cf11d1e4fc23c9853419755)
(pk 8 24 0x499273e65009c8380f47c72c7cb67651649a0f59271a00a0b18fc18381ea780f6e43d88c68e907e4b7d700cefd62a9f48effafc91ef195dee698d577998352779967cef12e88638532cc7c6d982b5b8ca8b9a0568a145699e47cc6b2696a238e6a1b72de9e99ccd1bdd523fcd9d6f219c461183c5219f4c93010508d2614ccd57cf6bf294172545d6a179c5469a9ecad25b9f80a5659c68d2a3ed7aaed30cede56625accf8820aa2d3479a407a3b90d2dc04fb31bbd7753e93349268a9fefb31a3893ffc7d1e0280958567b8d2f23e0bbbce542cf597d03c110bfe933493ac9e4d3fcad1a0153ce65798c80d3e0149e018a168d08be48ebb8568f4101bdc17268f83e4b4ce59e5177751a544652e37a85656e1))
(pk 9 29 0xf457c836e412b0530549e8f675de72ba4c4631a34e1dfb5e61c5235052fe2fa28fe93f7dd3b7ec1a2b0d859eeb64b1f42a46dd232d7db3893d54019a77de74509da8c35d237d0eba48e9d5a456ab9880c7f0d8cba7636735bf2abf68e439df4c6a7a472a81e8d3eae95102bce8ad343989096fae13eba51abdc432b0bc2138c8f42cf7147afdb3dd47a3fef8f61aef07f7d514737c86fdaf2a8bbbbf047b15d495f26a4e72ef47b0da6cf3bb1f9108720d5dfa448edba3c56410da2bfabbac9e41bf63e4162eceba50e13abed21a56fbe15c3687c35114e951c2056b9ee14349861bb7411969e15a01b154a158f859eae933b22f91f484d449b5615a489ec05a65635821ab4e299442aa48c38a5883297d49c91f7c43d0c8a7b2ad6bd25f4e0d0d8c792ece2ad6ebc30deeadc64d010688d2feb67297d21ed7abea1a269c8401917675fabe31df23b5439455725daaadb96e93d7ff))
(br 78
(pk 0 0 0x0)
(br 23
(pk 3 4 0x50ac90d9e5b81)
(br 187
(pk 7 27 0xa70d9fef615cc456f51ee0897cac88a24fb6e35a12cf8c1b3f1ae985e6acedf74439d90437864b85f13847facc48149a356107abe0ac0a3cc45e723603e84f93f0bef6e355b4cf2008be24d4d2d726b8d579e34cbcbd1fd6a350edf)
(pk 9 34 0x22156ce365d27f5c85ff0f39d8567e2dd993f864b9bd548d34a44a42e7507124d79bc2e5f0bc85d22bba31cb897040d9793301c596aaaefa51f5eeceec897cec2f421d74d4219df4685fc7e16b2018ac7c06422ab5166fa3b97900a1a8402010097daf7ba8ebc7b553083c308e605f830bc955342b1098857b54559ee6bb501ccb4ed2569cf67291328d92f9dbf618e810bccf759a63a6255ffd58637c50f6d467617cb84e1158466655b5022dcc3272eef6778d42357a55e9977404619730b28de55c29f62f24bbd425f00bf065b8991066fab65bd7c19b5b22cb296c564750a885c9201efb325ca2122f99408d81204d5669a04cc759d85e5a822f4bbb2e48886039d9e8e65f082587b4ed5f82558cce35eea2d310adaa904aa59b50169ebffa2bfe3c17622f4bfae942a4d4a6ce836e427029747e50ac9f6cc03f2413245690bf9d805ecff5561b8cf412c4b5012e47dc79a81674c4463f509e954f6b30ada5646bae139755f718cb0c5e0f00e99275679023f86ef2f7378ad1e92be4609ef50b81eb5545151d1af2096d6ac29358637994424b97ca70b897672185f14b36a59d73d16d54d7d3246ac1b017ecbad361a84c842d39e3fad))))))))))
(br 216
(br 171
(br 78
(pk 7 24 0xfb292f59f58da0a6a9f5934a08fc0512c7e82462d94eaa28a867348fc6f34c14bd3f96285beb3eb590b7c9aa7c7e05415b1a41c233ed4fb71f62e2560b4e5b32a6737db53e057235fd43a636b95f8cadeb71fa0998e4ef26591581cabae0bc6966130294256759d76ee4665bc98ebf38ded07369a445e33353b9db7e82dd1beda7d8db6e2bf5)
(br 67
(pk 9 32 0x26b95a6734a2943663f779caf748812dfbe5d69f68d38f915f417f38f65f33ffc17d551d155be7d17e7b84c2d3e50bcdaafc24f7845e7ea356e823aaa8a366795bce9f3742664553285fdc95ee7d05dba9ee0733fcc84798af5c6764ee3534cac666bd149a19810bfbaa2fbcffd2615c685b2f79f7966ae7fb3d0c6a248ad6e048e8beca1af99ddd555cca2218fcd661b3943dd633499176480a8e8ac238d76717c645c79817f9de57ea0973dcd79dd379668568d302a1a25169a84a12b0385f353d9792f9e088b229d4c93e2e6548ca852f31957e561dd0779c090c02263782b022e1585d86431bd68aaea0bc3d445f812f82eff43c6f089d5449d15975f2ee6be7c77afc0b4ce4ba115985cc4eaa20193a100afc86233a8be50f6adcc51a37a88acd78b856aa53be4ffa802fb508b1685d96d)
(br 100
(pk 5 11 0x35e8ad70143d2a6e8040bb75eea8b70f4f81db42cee19d916dc997)
(br 34
(pk 8 29 0x85bcd2e1726ceea1452a924c7da5448d3f1a60717948dbd422bf4fb68adbc89bb993016ca2f59c549efd6076f2dfc6d3ae2a4d05646d69c1cd3551b44465cf1597c4decd8c0255331bfd6690cea2de4222b1998c2f8d06c5f59073fe4c50b68b1b7d5041b0b014f9edeaa3af0a3169844edf51bdfe828d0cc5aca5c8baea2dd2349237ac96639835b2b4d42935a3103947acc72a35fcd3e9282cbcd2d3724c7de08de6ca72d346bbda833627f97a4ce566334fb631c8bfbc2ba125c6d939f3bcde598bc58c5df642f070bca74c1e29179556f679e737644a2b4cf9b8b5a9e71a3bca8c45ed22358b1a4c7b50a2fa90a488da8a4cf38d590b33f37ef18ecfb437a5cac15c6b09e776fa7dfd014ab2e0ddd)
(pk 8 21 0x76866c56e5a69beceb3247e7b0677275fa94596c343bfe4c7b0a7fe297926eb19a4a172b43c93b239057d7b3c33b26315a4e093e59631a3b96ed38a94a158fc96dd648811dd3f7e34cf23e9a69ef8926a5b03d11f836333c7d9e47c7d81292742ea117943de0a65b7495d62f312db4d646f50a8fb8e92760e36768bd6e62f50397c77f233d6c85c5ee4a7cb6ef160c41fce3416076585c46e49af0b3753dd2ad70beb46f5903b28c5dcf3a125327bb1494e45e8d6bd250a3c1996fb631dfbe08efeca3bd918c5d1aa187863b74ce054f96cbfef596998a1ea169b3)))))
(br 175
(br 135
(pk 7 26 0x2235b724d6d5aae9509a14fb05e7afbe445d8721e151686d15ec932d3edc67ba09f586de6950bb916d13100ad4054f391bcbc11db9ca67099553ef43b812aad8b4ac7adf2da10372365ea51034ccb5d088c3df7958ee9bf5610c2acf28cf8456596598addeab65c8a91f922332daca842ceef95f9a9d51948d7e130da7df2cb1f9a812dd3)
(pk 9 33 0x911aa4555146bbceeadbc110cbeef390bd5904cd425b2aec82fc8cb8c391772fceb916bbbcbcab0de983eeae5ccad71f9236e771dcbc0ad25d1d2af7c2c62a42475ecc5e972b155ae2bf535e5ad3a23bd6be58faae656fa4ecf75974360d64509eb5442fe19be9ebd4362fb4e4baa922878bb3c43b29f0b2eb7eacb77706c99ae5a9f23a115fa5c2da62fb79e75581e2a99586c7dc9ddaf1ee4dd9c4da235232dc58f7149713b28dd251df2de19dda7dbf5937d486c552b698bf231ed550a726a4743d65450bb714bb92bfe9886d3d92ae5c9755c1ac8da6b2b45a03df57e6aabbaf247527ed91122d4a3f66378571491b21f868f636070d6a3af96245a842a4ba260597bce7d769aea20e0dd58cc2feb58acc376c9975ea1387087222f0b9dd42b7a89e8353e16873eb741dbe75b221b0b23a622f3ba284c563f7a882efbea2d795))
(br 158
(pk 5 13 0x1a47eab619ec9b05aea25d3bd1ab5ea8739)
(br 169
(pk 8 36 0x3555b486aac56050ce8aad663bf5d21ffe435df7b0bf0c265b192441c0d7d198b79142af90b0248f791b64ef0badd74a84d5dca47729551ab16765fdbcdf592d8cd9d9f4065c1bf7f3cbad79bad71f4d5426be3593ca43a4eb09cab169bc0af63d8aab4d6e964f19b96190bde753bc5a0bf7ebc26c33dc88013c46b6c83db1ebc69ef0b328cc0efeadeab50b3cdd3a84d745502a14d4dd1586815da8cd42f942884047747f3aac87497522c9fbfda031ddf488dbeeb0559564568d1065e211dd1a4467e17cb8d27762395b9634a91a75c0ed7bd4baf384de8eea1196d42e977a06be974a46c82ea15acbbf232ed6bd9e55bac34ebfbd69427e1ec88fcc57ba1563e3221395d215c77b31a32c1a3ca4157cbdbf2c9ee76d795)
(pk 9 33 0x1965ad9e53be00aad55dd851fa2b0cfa7a2fa7c29df1a4da5f7e5fcbade42a85a6bba3fa1c7e21659f5567ba02bf5bf69ec15c5f8f8da9d1b5be4680a5d6e18e8457f9db92653d9f65f9789c9f2910adea27baced4236813eae9770bf18e978b0bdba1784ad476b694ae97e17bbcab10a58eb82eb45616a281ac4c1af4de74559ef3bf8d0f4a6457981c263675b2864afb4050b212f69e955960a17de2d1b16ca8e40a2b3d6ab717b5da4170d9bacb10bdab40eabf9eeae97c85764050d01654f48413a34e4fc934725a408574fb0dc67d8bcdd7b3b83dddd03c8b8f9f677a6a4a41be44d93a54c64f9c89ce31b328362b8674ccb8706fefdf38c270d8570ded0cd74ddab37ff61d4ab1bf2c03de63692adde19d270da3a011ac4ee990f330982e567781d499676c5d7214fb2e32fad56632fba2b46a7c2da67da5ddc65b4bd85764eabbda6976b8fe8d5a1ded241be56556daba77a177c3785a5d0e9055f2330b84c0e97f2ebd376fe441454efb10b013747e29b72df5)))))
(br 195
(br 135
(pk 9 34 0xcfe12beb348bac81de7329fe662a8ae0f3da64bafd9846c0d87194c3eaf40d3560555a241994baef11acbf61b931fc057fbf67d55bcc080c7211a109d489332bd4f7fc583312927976e3f0578f06407b5f295598d1db4436c41b768a628ad2a5d7a954d276992100b2efcff50b2d86d48d0c99974f4036a695fa846f7a8feb4928250f3442b694798bf6bf3777d0e3f1a5cb0cb334a3cc534527f1a4bf036e15bfd68b7cb6a5bc69783ac0ff9daaaa531d047f67ff7a8b0c2743b1f7c935beab8fd2a3269352d47afcba63a62fc5bd4ef3945a14691aaa4d1996b4c0750bbc465af3095e73bc5c66d32a814d272f562268667d491a5e0b8f23d3e56137fc551b02a3c2deabf03ac8980a527fc99cacd6e3ba2f8e52633bf417325b8e69b926d303cb30565a142e456dcb5bc94896d27681566c679c689a13599f6c42f12e3c089)
(br 143
(pk 7 27 0x33b30c7a356bfda7353bc4e12131d7560f22c7ced092b4511a26fc5ac44b8dfda655fb4c56ba25e34ccc2e5be09af8b62d6a072f244e5fe8d19bd0978d2b0497b8d569fd71fed3cb0bf7c6f4b8cc8a2522ed676173e8b15fd7f51345b0db0dfe5e113d7985a5c653ef5a1)
(br 151
(br 119
(pk 9 28 0x2f668d912dc1cca378462d4f269df5609d30fed38f1a40ec443720b0104d9ff806096e031dd7a1c8b4d265581c2d3e3f979419ee489aff31fd6e82634203a904df9e7a206cb5c68751f01bfdc74eeb5efba7c474c2115a6149e2e0ba930df9865cc34224c5e892f1a0497d57077d02eff2949a3542fab7845fd1f6f71fc46d75128a8409940e162bf9fe59a08e6dc569323e344868ab81aca49e698eeb48de24d090457f1fcd39191ab5f4a30e16421903a844a0b195084a7cb7823ec6a5ec9c9263bfe18e82562931e4631a875f81ad785e685642d2e07122ad34c6348943bbd1a03722444e9b523dde9f3ac352661ab1f847e755c13fe08c3435b282ec4b7e989aff00837044b4d2253420ce126bfcca0d0937905220e26906d7ade9f0d9278c9e7278d55)
(br 121
(pk 7 22 0xb23301b144c46ad6a469f856f9d34f826045b558fe5c8a6ac4ff723cc08cc66dcff160920a4554de2de28cc1c79908ab0406de7fa28aa8eaafd44a45cd719347f06a7c2fe495baae16379c8cbd50a3304dbe1cb2227fa9)
(pk 9 29 0xdf7f926ff17c6a2eef47893cedd2e8d3fe883fae5260d1718cac2495e182857abbc3ec0bce8f676f5159f50a241205429f5eafff3129899bd94248ea4ef39a47744623a044b7f464a76bf84e6314f52de24d68837b93109d274794eef7aa28d9270e27fcdc6319724a530aefe9a944d46baf5bc4824fc092b8226b98d1c8de41937a81e8729d450a83556980aef618de8726a15564ebfad34f77fa084c8ac82e651611184485c92e3268e403fe02d5c9813ff1e0baaac8d2b3de3be44cd420ae6f05fef61092b0c7deb35add6b720cfb49c3621429a8acfe48e1825c672c2ba09f515679b488d26fb84403657d3fdab363561cec026463498b91eab0bc892637aa82e55b961335d602ba46cc2667fd9175c63f017085cac4d7fd0c11e6052d9955633352affe0bd4f388a28064ea2ef622746a274c4d8245c233324866642b19ad9d7de198ac66cc6ad0910201474452fef9341b8d1367df3850a15ffb4c8bfd00b2a0a9)))
(br 137
(pk 5 22 0x1afe03af1b0fc181b79663db244a4e4759db0d1a098a4115c4512067fdfbd456ab3d66c7f)
(br 157
(pk 4 6 0x24c5351120955c1178ac7f)
(br 119
(br 175
(pk 8 24 0x8b2f45e7269f55fb75fa7dc8c2f1114c11cabef457edd1d0f6adaf2680a7bb7d171f1e0f4c8a298a6c97e21888b12744430e4385349c072237d0cac8291d710d04a7e457edcbf2f4109cabd735d3a49b5e4e6babe47644d72b08c0cab018ade7d36a029a995e725cbd54162303afd149d6b9ae064fd935c2cf3b54fb5ef9a201a488e9f53e910380c2f6a63de7dd5456971cc989)
(pk 9 35 0x1847a72856f25512c5f04c36b69144e5a464d6be4118ce70b7c642bbf61b09daf2aa92fe5c0e2dc0ac7d27393f19930eb3adc8adbf7ea4aafd84e3f2d6f2af98335ab0c212b49877c9a3f1a6bf7e4e86cd4774b6ee83982f75c8541675656d28526b4e162f2cc156f85ae873ecd443225f866de3429016fa345eb786d442cd4e6fc5385ae07ef01585063cc7058463b64a535d2474423ba9755c649a4e84e9386c7e8f17b5d0ed3a35e701a8a4daf35f9245be2bd30368b6eef0bda40ad779d0556c4692a98c0e03c30343216ca3ea48cb1e8a32aaed246958c74483264120c781e4db4c649578aa3486eb315b9af3e34c985fa11899510b0249a35a68f312488f8c51faf2fc2f33e6af3397c81e39b331ef2dd7e8d75542f3735141a52378bd2203594a68f698389))
(pk 8 31 0x61f985e085f37bbd6aa2866973521a14793ce08120a6904c6081e31dd694cbeea4e1b42abbaa26bc0a2a4ca7b76b8d5d72214c33253de4539350b1577a8a4c485f355515605c9f2023513a63ced45f517bfe05f1b826947402e317afcc6913486c730556ef498f247586be18a2a3f97598bc071a1a90b04bcc63f755c641acda618f56052b1af24d151b2ed39e6b6330bd540619c3c4927b36016518cde09a11a6fd86d355dbc7f)))))))
(br 188
(br 135
(br 171
(pk 7 21 0xeff51bc26177989afb2c9940e635250dfbac77fab914e98e7b4c7e3cc4550344b1731b737dde51eb2f32c1a76aa98d3eb28f18e1f1a32e7823e5974e45f915f9baed511bd9ef51c8b97f6e8d2d9f45996e68bc265ee63690cbfea4e6a45145f0b758157f421784ddc8f1718dc8fc5bf31f76e296234f69e73106a04f4f84e340804cad317bd542b246f7ad)
(pk 9 29 0xd2106f33c1b0cca05592d61bf1ae3e556bcef8f0d9dfa60845ceacec696a65096b4365d00efa3c5b845aabda5f8e5dfda2c615b9a81565df7e5ad30b770b6fd0e6a210b5a70d2adf395b86f2e44bf009a82c35e59dd9d954655a5bd991511970152eff82b9e8de69f90ad856edf53dfb7cafc368f3d3bb2c5f1a2d0badcd588916109da4d4cbbf2e997fe113d512d21e2e2b4711c1b5fc8922b4ba3e0da9bf450f329c85c2de69f317fd087f17bfd56eb5f969beaab74f988fce5dbeae6a39891d15bfd0f10bcd5b37f4dcf36546a7cea7d118274898650c9fb24fe1a88de00a3bbce5be23fc84e53d88bc4d63633220981ffc9f7f8df9e03c6aa84431215085fff21d1d8485d78b886ab84d64fa108b8b0842e168d238bccaf46fffb09cb4ccacec21029112851876f8d974ffb0e5a9))
(br 143
(pk 8 28 0xa10da443b28f4fc88fcb7897c82f56bf04b116aac0e8e2cad618d1cff91a5635df04f1462ea76e9848bb9abfe84bc1344120700e1a3ed961915d2f91f6fc7f04e799f1a34b5097a63a99014d4917d5a3bcc60d08d689a6567988dcd512f0af5e7fc531f5f8d7b44f962444db55581dc9179dfe2b8c47d30be3542238ba7f2cfacec597e42994ee214bf8fcba07bbe6ce9054c4c6a1bf37dab4a57f30a75fb7f85f2d1732fe59d9bf451ad37a2d34fa85e09d9d7)
(br 151
(br 183
(pk 5 15 0x15f1224fcdd61b7949073b28b3b2b1fd222107eaa0355cd2d57e4516b25d)
(pk 9 38 0x1af221209d7b3b5d23f7fa14e423ee367aae5b6c90b984d225be93decad10c108672171fc6f69ad108655971ad625ad57d0f2685db97dfd5bd4402ad0bb54f8cf5a248bbfa9f198d069d40941fef75b2215cd7abe774179ee32cf83448a18b1690be47dff512c9f42e4f76377af72d699dfaf5112610b8b60abea2d7bfda63f2b066cbac8f160d72772634494259463176b96236c9944917169bc662893c88ab23b70184656329ab488227b38d33e3261a2308e6b606c688714d7eb9aff90b027f803cf0b8971be47f615bd44cb8511d5d10ccb3b57c570e1339a9385dfecf1f974c4043ec1afcf2d9e6a5b0b128a5bf9d8544d251f736c84c1c6184e8526ad39514fa283426754381d7e03ea1d4fab2a23baceddef50d98bfefd0a12e2975f28752010726f724faabad5bc2b5b7f59e026582d33cda9221a5bfc905233e71c3922267cc686ad2f946b083813affa91a37d1034e5dea78153e494101c5cc65b9bc8b1e6518d05ded246c880ba62442bfe677852282cb52aa2de04655a3bd68bb3b5f82fea753e80435fe06d7d6556e3698ad9edd))
(br 137
(pk 5 17 0x82b2ff46a88fe9f28b5558340e170b3a9f4f50edf)
(br 119
(br 171
(pk 8 28 0x2aef36bf588d67fc85471af93d8c7db4ca6028f2ca3ae90180ec693a280ad2d7a5fd0e6bc636bcbe9f0b4e82ba3ffe443068f6f3fde6a73adc84ddb8042fac4b1951d1f4f09149630798542af8967dd118c03d603a3b7cff82390312d49fe3edfe0e59eb34adef9d301c23737ace5a60794447fe413795769269d62cbc11815924aae11f516bd42171bd47d680414c3cbec1351f8d67d37699fea703ce588820e9ba9e162f31a3d3f1a3acbc0ee6ac966842e231f85e7cc02367ccf80ea1822934e11ffe6e4f9416250a9c77318def)
(pk 9 28 0x10a351948edbc882ebe4730828d484c3350f568bedc56474115c030dd97c94a88865415398a16f957c67a1645deb784ea22157dd415b4bfa539945e4d3114fc814238af452b23991457d1d77bbe40a15e082b88386e3433adc8e4840af957d44c6151a5a8d2053c25207bf7566a5b3ff9f6b786cc25ea798abf6e11aaeef4fac9aeb81a6f732853e81e450a9688545ae6ab714a45eb1df8505586a28ad73d7ce3e4f896ef1598cfda65d20de65b7474fb15aa875c22b23ad547954e5fe6a5f7ecefc7dd9e447b86f91a8abb7015a456ef53dc63670de0962982bfb1b4b0ce48ad5cd5fec7e1423558220b4a8574b0df2ef4791c49b2077ff34a1036985be12ae0bfefc9ac30aef92aa90ae880a6e353da44b03bfdded7f37f1dd3961b4c6ce6a03af8ebb7512aed2ef39734a2a4690369979f2827e0cf757eda40eef3928a9bf7c91c77586d36bd8f954cef8f487efa89aae92d09df2637797ea5c68f15b5e34ff1ad7c060508644ea0bd23d7864889d842f8f23896ef31a14d2328d2987))
(pk 7 25 0x23a842ec21ac07051abf591c82417c466fb70deb7045b6a2dfce847d0d6915b129ee7acd8adc643b220d58b82eef6910d42b26482ff1bce51e2f159e85ddeb5aad3413a677c6ad20a3548471fb2af73ea3565df3e3f834657c8ffbdc32ff8b60adef5f30b8065b4910e8aca53846bcc81d0cf32af7891567c1a79d0b7c2604148dfafab9a8bd3e2cc226dad1))))))
(br 100
(pk 6 20 0xd89178dfffd5655c64d20979fc813cefc1ad279b0752b4980c48cddcab8a799091e722e15c6b68d2f504dd0b39b2ed704b5)
(br 135
(pk 9 24 0x2282e98ad86e322d12dfd4eb5bd5a54ba71fc9f6872dcbc7ffe3fa3c850097bceff4dc2e1672b7008a46c2cd2fd943da425d3ba8bd47ec4b76a5a13404851346e840b0e29e3478530eba129dc7aa1df37f2c53fe09ca117c2bff4c0b21b70ac1a2e15b53fd6a39da65dbdf8671a4f93f43e69f391945e5e40ab77349203025b71d137de1792d3dc4724cbcbbc928f4a8b0bc83c9f05f552f26f05314fa36053aa7b954cc2f31a3cfbc66079e65624db8b88e4d65616a149bccba65db857be014befc031eed14addc943ea3cedc5d1a1a11cbc9c8bc0a258056c5f1bd42b4167262213cdf26272637f8111a4ca4221d65e720402563ea93aa8844cc8b577dc7d9f1bc15f98b80a52495108bee37a7edc868d0ca2b0ba4a2317d1e31fec0943be69fc9cd5d1fa3554233b39785dda72c35b8ee955a62f90c6f50ad1289)
(br 143
(pk 6 20 0x3e44b2f1910a8696fa3f046bc6098acedaf13ba6cf6b9be82514d7694265568d25f5dc6cf2b229d47f7fb8c5e8635e24faa11f5dc5ecf676d715ccb15fc8d7a1b66c63f52d)
(br 151
(pk 8 29 0x3bc7d814575abf2ea1c7ecb0672c351e0787e12958925cc4965415411f8ca4e2b11bbcba128cdd556e30bc86ce4c74cb7d73fdaeef9303605afea1af8f1282ba42761afdaeab719c936345bd7b81df16e6c8d53bfd26334f75baaea2f5195c8fda6ef1bc2ea12e9ae2dbe24d72d315b8fe3e0d75a80434c9f9b61afc278a46a90a3fe63438c74d49279a9164ca3ea28fa869a67fc9a4ecf450de3e293c99d8bef545b78dfff69958d5687236ab6182bffa3cb7ef83457045b418d35e1b42a1cff18dcdb8d62896410d4792fe4e93988d3e823f2b3be4c631a1fbff7c02816fe98955)
(br 89
(pk 1 0 0x93)
(br 137
(pk 6 24 0x5b8d3b12c7e4e8bda6f950a3cba6bff96f868d1abfe09eaff61bf0621a2dbc8daf99ddf857f069d4fa7adf)
(br 23
(pk 6 20 0x625583962ad09bfa651028a5d7a948bcfa5bd1cb23a2b08ade5bbd51f42a012dd319a5d045f0bff6bb3b1bf7ed4ffcf)
(br 105
(pk 6 21 0xa48e8d5fef9a51ef9699275f23a36ac41cb498bce51a52c3c1542a6fa35050a948af9491eadfeb7c0a8aed7b5c6269876762addd08796653a9ddae690b1996daa8f85ff551)
(pk 9 33 0x156056996ed44d2346c0d81f3598d1a17fac662b82f31d5bcd700a9151b8f9af6ba742a897f612fe362bddd008ac42894ca03ae3f4f90c5f3e9a92c179eb4ce7e0d6f2ed0916fc1e4ff1b06dcaa837e764f7ed8f8aa25ae80d77608578abdc64f325a8fb0d570ac5bf355c8aca72360322a4bee459eef922b51a8882bf78061522927e65e46aaa0d924ca111977a18ee1297c3195c6926ef198ca345c5ee2febcde5b8f51284456b742b41e7eb14bca35e710abe4e8967da20b52e05fd2b7f948be62df0bc84a622f55148b022257fb7da86745f3a62449dbf180f10c55078d9758fbf62591d7e170e0d01a554bef905abbc55e68d28e3baa169883bec4dfba4558d3f714bf522f1bf046547159c7262f3e42ba9ff1d4b75f86be96805c744e7250b468ff6ba4fac9d12d277dd5701bcd1e8d118fd3e47699a456190d4bc0bcc0a4d62987f1e75e991d1ddcb28d2a123d11bc34f3499d6498b0d3aeae9b2d1cb19260d0789cce525de2eed082e821ab7aae06a846f3063c91d5bd546ab47e6301524294dabec7dbe6a8f468ac1e26b7d8ae4c1b3f714721a8f31a4c7ed3653ac47930353981ae46f1958c0f14cbc89cb)))))))))))))
(br 90
(br 209
(br 119
(br 151
(pk 8 24 0x38c66d9e7c251e3f018060ee68cfc2a531a23af99e6ca050c9bca20b336e49a7c735d73c0e111717e8f64fced4a3785c265c6533dd40e420fe8255b3b91c2b2a507c9ee275a1fc1f094f8440ecf2be7e5ad48f0b4f8f65f35109346f6786f3f835a701c0c6bd1a0616119739ab7ce0b724ca075a993f3c9a01c8848de071bbfc3aff4ab308dbce17f8d1e2c7e5a65188dc17a27f6f7028917ec486e7a6f709dfec9e3add285515fe7803ef49bceab69c0ed408525f32b38d2bdc91bd5f3a935fe51c139b9e2373c5c133dc19a21a037eeb76a79c2f3e2889e146a06d102069de648cb767ff40d6555)
(br 136
(pk 8 25 0x1fedf37c7f36be4a4e695f1e4a77af92959ffab33b20ad7fa48655fa22ade85cfb1d792326aafac8f5951f7e410b3d0ce259a9bec2b73d12d1c7b224a9fc349f2cde8cac95865ff1b8654faceac8ee68ad651e6a630df3c552d12391cb2d288f2efb2957d226695e0d0b88ed4feef9d457d11ef999f0f1695857645aff4afec9e173183ececea7d1957dbf04913d616faca298c3a44b38ebf1e0dc8523b3f7cfe6fa1d8fa6e5a2dfd81bfe0782c5d9e32913d9bf0694110fef54a5bc567b4e0365186fd4a8f45353f3fc2cfdaa8993)
(br 156
(pk 8 38 0x11ff79aae4eb4e2d6a498dc9a3f676216f9168827f6cae34ba1e357d724ea51550f594c86c57cfac8de55956550b59845a9f45c05f9ffc345a553aafc646344363ffb8caff491a94e418dee34947eb33feac1c2d1ecbe62038943c7d378cb67fd44363d5518baff4311375293ab188d9241a1bacd4f75df9ec7e913f8c4e308acab53e494286f86fc1a07758fce566df7d80f1a3d885e7610b9844834126f0fe640dcec475a85f0dfcd195a43ccb6608df3926aadc7043763)
(pk 9 39 0x168831ea59751be544da2b3fbbe6f89c49e1df9870e613f28d992e07e9522bf7f6341ea1d26a793aeba5269e78252e744ee19772428fd1a1c9f86cb492854462fe2efa2b4a2598cda7f1865c1449cb8dc6d29f4aeb5d2df5fd7c61c1511572e3f6be9446e498ccaaf86eef598148ec40152356930d80e5c2e55011092ed456a530fc86e4bd1779940ffe25c443f8cc53280d3f649f269d73c2aa39885fdfb0db9adf478add53a9e6652237a95668d22b0494c37468391bfd08c8e8f528454491ea8e5d4758508e04af1babe8d1605bab3e7c728d4794ad48e6237892c72e4fa8d9123fb4e98e84ecaf4f91d0bf81c393f97e95fd1cd9cc1ab302be41d2748e6379d1a0309cc19ec360a66384471b87f7d1e91cac4d15d220b46a7de71227deff8bbaf42ea3049982515515e1bcfbe641473d2afcd590be647b3e7a4fe0901d945e7a9))))
(br 117
(br 151
(pk 9 26 0x6cbb5619347d17a8d6440d82579feb4b7b316d8bbc82923cfbc8ca2a4ab31478ad063493022d515bb286f753fc04ddfea7c2de4c1a94dab9ac21b249d45c75852cd26735e7de455b3100b28577ee786d5b499bf9265609c57234079211f1a2556fe86994e693e27fc6932a15fd30e7a90a3be0326c7d3ef9af95603ea17e4417c49fd79d9d9bab32b0284eab29619278af626bf0bd4b67910367ccb14c2ef32a4609268f3137f46904fde6d44c7d84d1e46f18f722af99dc10c74ff6a7367dea676e304b6db83824013cc95e912922ad85fcb54492d393687b3d570898ccf09a28fdbe753bc4bd4a41a47abcde47a08c73d44a41c135179cc5a815990b8995e62c24daae1143c0e66c680ef3e3228641c465bd50de139f21c57e10b9abd2df7551a87b3a4db4eab845c69f93a3)
(pk 8 31 0x1d45b827d676d792453a64c4775cf7abf658ffe51ff417f7b33c842db9b9eafac76bdfef53d8383449e865f73d233fe28cf122e014a58f9ec9236fdbfcf41afeaae885e4713946d43d4beff82febad268ab482fea7c1b13159d51adf290f93e3e5ead0382bef84eaf9ec92f506b48d20252df7aaacf41aca28bd3296c367f9bedd2e27fbcdfab7dd6e3f0d8ef0506ed5439fe254857ef979be0571c78b60997039941f3a8c81289dfeb5f21dbe270053f9e67fc92784ea39109787ef9bf6ef56205e8f137ef3d2e7b3d8d2d6d))
(br 123
(pk 8 38 0x127835bbc48b8fc56a2afa44a76ab03f68fba013c4daf26cd40bbee8bc178a01c2e07ce017d1d54a941af3cab88d170c07ea8eb0f69c0bd1f67cf87f113d4fe97e23fa93e92044bbeeb09fd522e8887da0a348e8bd1eed13af3bc8f145dc313e51022e117552804fe79cea2fcf2aed4587d59ac7123e3fd1162bd278afcf47b9201c4ef743cd407f34552844ea2b5b0222c420b887ce05510bfa559e3f8fc044d79808fd2b3ef412f393e0708f69afa515b0d9e7a643dc3352da1eabbb3bd45f0bc082f098665147f01832ea8ff8fb59eb4a2119fde6df09834b6074fb3cd464f4de0b045ed9)
(br 115
(br 106
(pk 8 24 0x5152889c8470224c37f9e8ca0709a752cb95eb2043ffaf368caf5ba014bc5392d25fa8f4bf6e15595eabf86c5e1d22f20b24ab81522a64b0d584ec317a533487495e3254fde4e56626c917fd58ce1ad9d27069281f6e4a87bc902a8ffa94cd57d1e725c822359fd247caf10a3d5711d37de55c53b46eeb1711c2f26555d9d75ff957852bc3399a8a896a78b1dc67205337fd4b5626ce3674cd0288f79fd458f023fec2690915f6eed30809e61230228e3723e28d79cc5e4c6ebaa1195fa749b8c6ef25da3d97479af59947eae72d3a4c456eb611ffc5ea219c2e07b8d66a3e728f35eed08ce465845f868f45ef15fd54b824e4f60577bb51ea3e25b3ae3935949)
(br 116
(pk 8 24 0x5637a575e36c98c4154ab739478de2f33e687a149aff02f9191cc4e56e17d86f95ddfebaf20356637dc92f452b768893143700ad957a70be29d7e41957aadc22a50dd59ba4920b18f40657f45767769b437091714ec05f43dab36adc4663017688e3706f4d88cc86407262f06eb67d3f8dd3db222822f482ddab046f5e9044147b7ea3d02abba4dbef26118dc1791117adc24c44b7598df7f322d11f747adfc4d8f397f92233fc4663af7677684a286e2eb2089bab6d3b5)
(pk 9 30 0x156654a950debcaf1fd449b619c8590882a4d1fda6d17a570b8c9ae681e857f86e8a1908c442355c65af0207afd51f79b52dbbcef559b4922302bc1725f735e9b24acb8cc96c325ba6dd9c46116a1b8d5157ef50dd5f528bc8e727f3786a22210d9b52a1ade97670dc7f01197d00564464d65798febdcfae686e8afe95e07a15fe11844113272e3479d65e4dbcc0f5fad5de49031e64d31392381369ab0de7451fc6f374fb9e2ac45fe4d12dcd090dcaf679a86f5b75a4d15a43497dd6932ac6f2375442f4a1e0e60465de6e96d652aa57a0ded276a686937add0f49c10155ce3599364711cfbb728f98967a23b4b53bcd7ac77891ef36989a9de3752f9f680b2637a291ce73c934886c27374baece7d1236eeced47f1f6545662824a87c6ee1bd47dafb3ddea5ab17)))
(br 143
(pk 3 4 0x1fd7f9222ef509)
(br 93
(pk 5 17 0xda1fefc06da6bc6d85d9c1f02f3b3c564bb4844a26417f52941)
(pk 9 35 0x25c679ec6e6afd84e3f9ea5c1f02c331a4d668d5955a440281facca9306e2b8c06abfe8de778b847fc27354680417fffe47e8d01c486d22031bcbb6e00bff2f1eb2756192621468598d65deaf81de9328fe89443e0ba91864d6e1b8bc7ed20b09aac7f4f825a4a51ab26ee7bd5b46947a341ac2b73d99f457e6a5fcb84e651796e3fa883e043745767df008fe2f7abb3925fb02abeb2973d329582497628f2bed2526a9115990644884091b0293eb702b9a4203767099ffe73d3e60983749e0755b8d668f04c88fcffb77aff4025b5c7fd55ff93dc4ec1f23aecef529ddf8fe2adb42dc71a5fd7cef09a6ee3069f69359a3d1a91097671fb50d4be6d02a7de911a5d5f7f4ca1089dee1b484c80e93484bdefc916a01c5cf0fecf5bbd49d024befff386c3fc548e13fc9f123f5983f131a8ae34babe5604228171a350a1383e8755af779daf6e832dd971fc6f591bb9e096a07a2469a88811a2a4211bd14922f85a4c10b68f36d32934a76c9ef55b3bb3891278b39ac39ea20437a97511b84dd29cefb4e47adb84b0d3583eb2328e1feba45ebf71b3b0242016b049755de7676d7ac96d14644212eda5)))))))
(br 195
(br 115
(br 116
(pk 8 24 0x2445b2b47f698d63abf0bc686eafd34698a0302f24914923c6ef523cbab2539f6695f86e49a50c6b2c448c664312594ebf3ec0a2b24a44c77490a2baf87ef5334fbb71570407d9b4abf612de9d5ba1502bd4ba538496dc87e02b12320b0d0f3ed651ea55bffc12807ccff310286ebf57c241b7255a694e5d0b454d8afac7a3d4e95661c79c8b974e5817ed349f7d3b3b51ea2a519b78d2a58a3b6ac1e2ec54afa082987d4ab244d427ce3545695101ac893de99ba553ffc48c7a0a2a5727f71586b409ec2bf1fa4aff53df2079f6b716e255285cd797fa28adf291e48486e5d248e56ec28a91510dcd2ed630969a2adcdbd153785bc2ff41093e9ca3c9a9eeb799b6a030d6e48c9746f012f)
(br 106
(pk 8 22 0xfe469ff4b2363f6b0d5aae5b1129525441112778154a8dd390477888ce186c252f044416111ea81424af9314b8714124bd05151a93127568a44056d6e91a8283106934886e725d21b977aca747935fea28af4312302846cb69ca73b66e0f98817bcf544838a8f39948c8d09ef248241565451f66028bda453c620a4194f1522afb45394952986b79dc6692da340f1db22828dabb715646a3e48a4cab821b98db91ab3490a6eb478b8829a4b)
(br 164
(pk 5 22 0x274ff45a8fce56f1949412368f12d4a7c9596f861ad949aa3e5b71bbcd28d)
(pk 9 31 0xdf6e5f82ff00b85fe56f4a955f0dc24ab2359512ac63b72cc0a7da8a4aa539652dec8fc376a32aafe45789b6bc62286ec20579db8112c4dc786137adcfaa2af80d5bad6446258d619515a9f4aa1179c36a5658456ac05e7394782a94c81ec4674e47f6e9b9754a1babea7a3d8424565d2cb454cc99748366f0179d6e03512bd241beafbc579e70d8ad4a8a98badfe9311c171a88ca2baa02b60cdb9cb4eef4980d1482567d35755c623310dd5f52905a70198abe1ba4cd4cb654404fe15e723fe0afccdb753c2437529bc56a3ed38c9896515240625bad26ea955cd691a9a5d6f4a6e0311ac8098b0a88ad26a50dcf3418d78c1dd596b7ebaa9a0df04a751f454d40aff75baa30e08c7fedc7e72af86f2b04611d65b712bcce64dde5b3fcda2211811c5ba57c6ea2a52abd08cf63448bfcba6d7aabf6e7fc99cd8f24d6f84b7727fbea94b7b78b7b7b09b5228aff75937da1ea0d5bb4086e249db271a0ab81631bdfeeb3744bb7891efa44d96f574476c686e0547a4d22a515afd618fe7aabef24cab48db9896f1a1b849d62b52f789b49bbceff4b93cdde8a878446f4698cd23ee88e8b517))))
(br 119
(br 151
(pk 7 23 0x16ab51097f80d6fc23f348fbaf0dc5bc5c4eab8c505a86fb20b5298c25fe37adfe7135949f20ff41cc7cd6e91defaa42907724e4cba3c9782778fd6e4611891fc82d5640737a7cc8c661ab7786634174f76a28b50f86549d65999071acf80ffd08de6caaa3902ade8abfc236a7986e91351773493b73cc0ba71fc6686e7a5c8c995c62c1b0486c5cf81)
(pk 9 30 0x234fdd16bd3e6bd3a93610d80cfaab2dede0748ff811bc27348d65d6497325b9a556ef499346f489fd8679d4f4a6729355a5df71bcffbf01ac8ca92be914684949580f9a56f7e52250adfe6202075512657e2ab2b7ffa1cc3df4a657c6e7fc885f61cafefda1507cff2b46853ff8eea8dbea465e8b761be41f178ca16af129543256170180f3be5ef57bb3b351085a2a456c8f7fd3e1701b4ed2558c7fd51f12da74f86c1aab81c2e6f05be586fea1501a3a5f82525c077e64691673792173f89731f32aabf67603523481cb7ffbe8a45f462a8928c24ab19b7352a811e85fbf3acfe9a0c8348ff97f893fc5c9abddfd1bc2510809a9fe935ab86a31465f167fb48fe5bde85e833e6bfe782178f4972f7225934c44d6198ae932d598f8fcde3ad341cab8a987feef0379939f3bbd8f8902b94f2f34ae95dd72870d84bfa037fa9a5))
(br 143
(pk 5 17 0x1a84c5ced231bc565b3d5bd5f0dc5eb2694b92e65fea5)
(br 123
(pk 8 25 0x2341382ab37cfa79f37da0dfe884dfc0e53b7549b479af79d7e4749b69cfab6cd8fc09e7113d4fe49812d8394a447e0989478ad0f088845b098ade97d046ab4a93cf30bd5c489488fb422123f80c53cc2f3e288905e0a28044e3f05cad5f528458679f365d1fda8ab41457d522fda3456a57a02dbc475e746bf6b792514042747a9586bf23404ba2166c8a80fce46adaf70393611450bf84a0ded01fee3f9aa7cc80e0d80503a9826f89d5492623f979ea0982e3616fa1c228d48aacf47b4a0514bd6325e1385ea56155a299a328d37d566bdf4660a91fc932cd0efb55a454aa2130ca935e8272a2c3c6458f35ed1608d546acd8296caf3d064be1371ad56acf5f74f8983595e6a5b3d6305c1c7dfe8fe6f1ed9)
(br 169
(pk 7 27 0x12e25328ab2b599353ef318cd234c98b8f33329f68d7b52bd3e0d47497ced0a319bc355791d42813cd6c17734ca9f1942a941c35ed29f66cc493fb46bfb44586f3131943bb6f7a7fa4fd5541734908de1117d6f6a6903bfd3ddcd0185fd7bbfaf30b9eb096caf2493fc87ce0b8b3cedd64a47f)
(br 117
(pk 8 28 0x1c62b49befea1ccfb9780df59ee499499274ff1b14abca3fb1f9ff0e7fbbffa7f89c0d4d37e942fb12bea59f011a49d79d0ad479d29ac6898eb487e17b78c8c9499246f7794b9489f2fe974365217f7a9fd0252b146946defd89389ea098926b1f07c270670a90cb2b8c0233be09cf9ff9b1568f133284b8c0629beff378c3560e49b08cb7ede3291e0529b5fc9d07cdd6a01623744eb918efa1dc61bd4d28b313454dd0f0131826d4cd2cede319719a7e7983914263c2b455de618bc60c7634a43bbcef1772389b54c68774031413a991ed)
(br 93
(pk 7 22 0x1ea1080aacbeef43a34363ba3357178d4791b6e01931fc25089745637a1debda328bd0e691584a3f9754842e522c202fffffd120c44af5da8d0d84f9d9d81b85e5dde721b6109dda0201120369c22196a3781ca688176e85f2e468bf8df6f)
(pk 9 33 0x9acd1a052e3f13688961a1fb4227a013f8da272eaadbe379df5f00e374f85d31d08bf64b8f45e340374946be0493a3736fab13d4dab23f975be13aac2c8d972aebf2618bd69234ed031e2b1887a0d1bc65b5e72e84e8f0b970915bbcbc1718cb815869328893b63c2cd236d7da831d8d286f179144b907abf7691a2fa32e12bbd1eda715d24d591bc0e2b3b45c021747845748bc586d0269328be2add9de129644197ae153d0f02995fd15848bd4944262f43b0af742a916767a313cdcd55acdbe870b9dea45ec29f05db8a5e811e753ea10f54f4ad8a6ae79dba3112a8b69fd5b86d868f34aaca425517dd220e8783718bbca4ef47c98bd5655db9eb3b488103ebd646f2dc44ed06e2ede3ae2ac357cdd457f4568f4f8da5b023d75c9ba761af58918a9c6f43d6f9752ff8525b88a047750ef359ed4745337009fc09ff8fe8d34acfa449e5e63088ac6f6d3d3957c036f1b4a7d46d1b6f742847d09ef386d1a2112ad9c7ad59da446b4b9b))))))))
(br 188
(br 119
(br 96
(pk 6 14 0x33ca5451a8f3b568e6a4b4849de2c177e96e1a6781a399436a216bf556031fdc62b069199e1203559a42e7c3fc5)
(br 78
(pk 6 18 0x757a2a891fc272dd48c8cbdaf391a8bb491f43c29a6b05195a51a8f08c64ac76d5e8f8fb4712d3ee68a4a3ed26f)
(pk 9 25 0xab14ffb0abe4741ab314a8b985686f128d2dede34fa4ab021bc8c1845c37ad513494a4896c6a3ed13f9e129365a64ab0bb505d1e0da8948bfcdcd51fef18bfd5f23a34e5572c757bbc928f18a3c8eff2f2de2896719d67c582fe7808fe09458fc91f3953cc62b2387748c236aca3fa55ad1fa1cc62b1fc8c232deade6631f89b37a8f8951a118de8d8a0597c12b2bf67d5225885651f8cbfaaa7279a558fdfe8d4a98cf8525ef3ef7a19455b776bbcb40b844b51f7184546e6803510b3cd4f7874a2ab73bd89f67fdbc5c176a014f34eb9aa385af719945059a9180a8f631dbcd5107d5f6fa3514647e0551f352b39a67b2b488d560579be4d5e93a8cabebf5250b0a55ec5951e2f46bbc236379c56e6bdeb0ca9d5fbbdfb39a0bf6995144b778d9480d443ad5cc2ca035145ab234bc7a1715eeaaf94a88532dcbdc13d89463c679ea2a5357b9a76c78f4ea6aa31fc101d8e3d1ea3fe4360377a8ff9cd9b85e642fcf820c2c8863abf5bd5e957f995466a3abd4505ffcea21137f478c8b1c91be08ebda45fe9f465d6ff1fbcea20347b9b63a0589294707)))
(br 115
(pk 8 29 0xc6657a1611191fc032335494ffb23281457342e378c6a7f1b936e8f238bf55e5923044c8478a8b3fd4524ff720785d1e0bf346f122399496478c7310b8d124acb27218f8ce4298c709c0f53c0a62c2ff09b743cd5a463044df47c2760ddd61017adf20f9f67fb6db96e7f2dfd4826401597fc6f12d47da5bd1f57d450f08c6b6ea3ecea8c4b4503d88b717e68d31e137225615d923a36ac2308dc97fbd2f51bcf495f684814b28fde4880812ef159bf9a23395bad98482f47f8470c1f2e99464a2a8f09238b158de0b1bc14824b0b64be69a4bc3d2ca6a4109310df7902a75fa58c650500fd7b46a65ab05d56f4722b118bcde3da216e622f5f9b708482f3ee8af5e6a6324a8c15de728d32096caa2eb17a34f63c12c2609eb8c255bf3)
(br 117
(pk 9 28 0x6f808692947759ea879784256afa3db434e7dd2013ab10098919e7093236bd44a068d252b577cc40688c63446a913807ff00b2823565589cc76e09468db6e7a8a0d57dea2bb7824ef55b17abfdc400b131fabbdc64d558358647468bc471b489bea2568fa31bee4718d618f3d185723ac20252cedde0d118446448a464845bff175945bb79a6089169478fc56727cff9880a35de83fb3fcb7d1b5069955d1e915fac27257b8c4b42a8d47d45cd77baf0a1c64a2aff57d04d47e8f3ac481a4b3fe89058bd4cef7898cb6e4d8ca92328ac32c1c28a32a937f48b9a2f8deefcf0461b1a1e646958fc8a1a6aff057157f8e7d67c92c82222937a889b8d6eb6098ccf9c6753cda8d73cca9ba883853456e5127465028d1faacd2539e9ee51329922b5028d48c65bf4533e5bd9e6a2b51010288d468bfd630c60e0dbabbceff4814492337f27dbed26786d3603a3688ac050d17ed)
(pk 9 30 0x2eeb4655fbcc78d8e8c1c7ef48104d479e09c53bc0f3e2308f6ade09bbd1e53b23af488d0e17f248156c2bc2e0b919268c0a0df784c228f1638d154bd21e098f4717e247a620516c30880cbc4784c5ec20e9c436cf3d61d1afc063f827e6643e9e61713da3f8447e0b326247179eb50da1b172b0251447da024757c563f178abd1f77f7185cf4fb161119a22ac17c5c1c9b2daae114f82f6f2f77a11aacf42671a9028b28bccc8f61e2b0ca382cbe8d87ea0adf5e755c1aab2ae881cd56f378a594412de241a65075840a6f95a1c1f3682634ab71a88b450247179ea44edc36e957645162096e9c60924abe854d40f1185a1dba05456106807f34565ed1b6ac623637acdb85b8cb14368702615d3111fd47e5b97b68a688ed00e154fb9a0733f0a8811bc226a8224136f59ff1da635f8933e3b4be16a3e0e0ba8b3626b796cea10fa905e8bc64128e24d915d1bfd9e659504d3e159d76ef4256f3569))))
(br 116
(pk 9 28 0x18c263ee85cdfc920d4a882b6a5799541aff7a2d8bd6e826fed4645b17a3505fe2f2bf5ba05ada348ebf414946f26cdfc1a2f2bf56eff8ab2c63239581aa503dcbb1c26026d0d0297bb47d95975a8af9697f6bdda1cd47dcd4aa2859969a025a6d15c78a50d36ef92a6d769684fa833b1036dc4d4d64b0fe342954edef9f5882e5fe47318c7e69cc5a12d1eb68d7fadf8c39af8e51e3f29c57c7e9b31c8315c4b0e4dfc68a1bdc48f929b44dfa997fec3349e62b528a91e529b98da70d68e08383e76e6fa951eac97dd59fe327a42d2a29749f9c68e7d85e6dd7e94bea5d291566b9704afb2d1f1a174fc49c665d5a09830291cdf03157be2e17ede7d1ac3958ba4fcd2f5093d7fb89638982e042b5a1eb7ffdda7109cba3ed1e8e02b73fd688fdf439fa29e6a43f128d6d93)
(br 112
(pk 8 22 0x3b58cc48eab618dd5f090da1d5671d29c4c40bde51c095251e3051dbbe1b0985738d4bfd567b047f8b8f1e93d22563e74bba0ae428d574bfbfcc7193e68febef1cb48da71a39cbd269335da8a1babe122f205319f6636e29349f6624b33a94d1e60d1512cd2ab75958abb752814b712ed12c731e1b868571a11df6bf49af0ca412df78339a37759cd4194eefece85dcef781441f99971e4dfb42bd96df4702bb6dcb78d93)
(br 117
(pk 8 29 0x3cd48df28da94604a382b61ac0afad6c348aa3d53fcfe897a91acf39a318d13d2359bf835d520d2a9cf36a1c8e51a57aa2b9cc35afd755262b25aac1744b479b328da2226b7882cf32a4c4de703407d48da5559a9905f0bf470446a533da835566f06f51327b9623696be191a85f5b135bc6b9e57b486f3d3484596f3469267c0af357f814466f829375abe2545e766c37cf7453d46ad28c720ae6a6ebf4f3622b017bd2611f54624b46a7fb4769a4575b393dcca89eb2c7a82d46f17dcd4fa34b76e29e3)
(br 119
(pk 8 31 0x5a23456faac2b84ea54112cd252ea844ea3f86fe47042213a3dff2632405de49ad5ece88fc65b97867469c8b1c34720a9346bfc0562318bd621d1dfe72b758f567183c4991939923e8d3971a3caf4923dc64b03f8dd9403268d55a3ce5c66a327503efd160135e01bf4ea2f3c02c601f33e869b1cb1e0aaf7d4a3fa3c471b934ab19ce4b7f337e2a623f468ac4a3fede29e6932588e82c617f5f11b48e7fcb782628d15f582beb11a4c8e63053ccc51a47755481e029bf6e474a936e3478ac163fbfdfd35438fdc62b02bcefbb4868bf52bfd0e6d0165468963f1591cbc58f6f7ebd1564ddb9bcab5bf3412a28fe32060cd5788eac647e2f27d815e62b310698e7c826f2a4ed724debe1b0947b7c6f06c6b066ee828250dc9cd15a7ebef)
(pk 9 32 0x46099f03a757b3d6f10aaee358e11ba8fe7a3352662ef04bec7b7f3e55e3c53168cca69d56e34d77e8b05b7788d638fe02f4d18b0cda39f679944c0bc48dc496d67b8d7b9eb7436b294aad3eed03edc7bf7115eb1826563bd1e4f81d7a8b9a3f439e8ac06bf61adced6ea94c8056e2b0fecb9b00c031351b4e9ff31fd2afb5c6a32d8147bbce51a2f1973c8e5d4166c7f193b4ad4a7a3dc34fb508cef09512f755da07a7c446f2dcc30140f01ffe2202d8e2585f451e2c126f0ad8c0bb7ed1fe2dc8ca64798dc6a6f393f82d44e5e9ff5655f343cbb48ec7dcd0ce7b4eab0dae95f88dfe0eadc095bbcf5e2b5fbfc120a0e824fbcd66c571a81b0e0883da050250dc112f3a8bac1326ab15a29e80e8c57d1ec35109c1f029f68a8965b735e6031b8ffb747a38be7fd58bcab82326339e316e05165bf68cae42f0798d563bc6e1f12c0532e373546457a2b023fedd461ba94c547dcd15a3dc632979f8c63568c615f6e19c0f69c1f31758bce4592756d205a5e37096f91d562584cc68732e1bb53e2b7f9c8de6995))))))))
(br 83
(br 195
(br 171
(br 113
(pk 9 27 0x5aae2c5f31936b72dad32ca51ecacec5a7d333d2330bf9c0605fdf4346d9f1885afd156f5b838c8b6167d1306edd06616fad7948be5b328ca7c5a06cec775d7937426f383608da3365ad9cfa32bfa10c84c66fd84a6ed11b5545ab719d735d042e325b06ad55b3afdfd0184da8b4eb52cb0b8b535ae3f135c5de8747b4d15272de8d19e6fe968ee94ec134385de724f7f6de320bdee2d3b076767f554bde84b7d116bcc6e0b09acc0e5565f505bd56e32032fd9f05ede3e85fc6e5bfced3479fb79a84fb79ffc93651af79d1afc068f3286e267a9b469f30704c2f22798cdef8d1344d17821262bcf5c9146a4d042e7d0dda864b1c5bbcf3136b80ad465bdcff033ccd51e13038b8668b741779857f996c468f32be8660aebca8c06f3a892749c4e5a665694607195a89b22825ad7cbed)
(pk 9 39 0x2f82e3a578de330981c1a19d1a28ca17088bcd21315e6f42b3b19ac8b1af169a2dfe96f05d96761118e93a2ffa7c0be356612bd4de177fa8417d6b293198c86912a3a0b0b89d234a9d8c6172b04657f0c84a06598de6bcce7bc139a32b29ee3989a9ee0f5a0d17c0e134f836b213118c9fd2fa3c8213178b0880c560bbbe3417f9389b4263461d663b3822d1b3d4be419f05e3514fd375f4160deb5bb444d20895456ce93bf6bf1375ea179c36d334bfd482e32b34a0cede1719498fef9e3435e6f825f257fa1208690549953e3683857ad0385dba0ac6f820c756d2bfbce8d29a5552346e3b45c662b50be49a554508904fc11030ddfea5375a98fca86f1480c1c8e82eb5d794508bf66a16a5237cf9611695940d0b0d9a54a653311b46379056aa899c5a951a692df06d9c3305e4b1b468378e88f333fca5d55bd6e2d1aaf0cc855971d5ac61bdaf4280c7e32b3de2dedd519e7cd0bfacaf77ca08fc068782cc9944c09c6adf4415c6ca8b3df960dedd799c54684f1f8c98c06cb6a3bc26b73946ac8b9fd7))
(br 169
(br 151
(pk 8 29 0x6bd2216b1c921b4547e5591d5958e59f301b76589d2b0ae35e71280c39336bda7a13cd6f17676b42675e53dda9641cb25a6501bac36711f9c98bd4075c018bee5662d163fa845204d5e949b2d5707f4d621bc262e2ec78b67e46a3e4457462903ac9a80d422b7985c051a6416c65f4e49bd6f5a9f098340e3bb6ce6ba8cba32525b8b83a132ae34177100b566f1595726659f91862118947ef75ebbe2d059bc65f72da7ce699b4e7a4b6cefcc775638fe0d6bac81c26223e8fa2edd)
(pk 8 29 0xd7234aae5a5661bcb03f222b028f7fcabcedea39f3a156bc52bd5b9fc03ff5f4bacd9c4590bdee110b2c85e35af2dfcd9db4e27b9bd543fec8bc2e44cc91651f966856f3fd6f7557ecb0ba842d6e0fb90e3660e92bfff9ff9b1586df568d7a53ba47bfd23f205ad2defa2b5f8b75d2264ff1ee5810aae4faa462095a437aa84c06474e2d7b36f519df1e8d34a02f3954fa717f5a9be3d098253202979557ba156593aa411f3f8fa32365a19b7812ef8ff0c3ddb7275891a6253ae55f9cd78f04c063f42a3fbd4ba85075ae9a2695737bce1bcc8fcb4c57483eb787eb7c32ac2e360aa6fab79d26ba4abc34798acc15c40565a8564365a910b9f63f2ba3295fedd))
(br 175
(pk 9 28 0x6ea2c326a442e2f5ee72d3ad28a906a7c129fdc34fb4ea287cb22d287237a45a75bda0afb709ac9f655b48ac2fdf4394386f5daa55f8fdf5169b65402ca4beda4d6bcef399f06e73a60df5fc20a85a2c56a5a2f434c6ef427c932e1c7b2a9176b4fe71c87a8baddeb6a1c0ed39989db782f49b6b1f42a7d76b506e5b8267aa13e81d48f761514b056a0a87aa51d3d25f3e4fd6d26afc2fad0661b9354c532e445bfcb2daade0bf826370c46eab4e96e7e92775e98d2ab5f81c660afa6a44d3f0fdf62d2df5ffb263bbe2d4591ed06e0319fa93e7d3d0994d1026585a554a6a335f86eb7bb59b7a9dd02de986b545da223faa4529d5ac36cd935d67a9fa237c988e663a39fd8db860229d379c5396b78fd0e65c896aa8130dcc5a6ab7dc7e076ff6a1c775459b088de2b5917a44aa7aa56e93ea50e696c734e1a1b66c6b5705c3af7329c40465ed5100aef3159b8c7e9345eeac55eec7c22b79cacad294f44cd780ac9981b2a52a1fd45ef22b739523555d7)
(br 165
(pk 8 30 0x65c5da69167bcf4fe7d3b53a2d3da53b4fd295db7e07168ba84dd2a8d2edcb17eb40834ed9f004e3aed4ca528b7b54660c8302a4ef9499bab35d179da7695a952755a3f4c37032b42fde76bea2834ca9f0981d426acb3d950b4fad781c2ea134a67ef659ab4ed34fa8ca31304c0906659791e0a6e8b34ddbbeb73acbafebce020e867ae0b690ae71328bced55e19eb7caa1ba90abd72b1b)
(pk 8 43 0x254fe34e2d697bd284cbc26e2f19a2bda5d70b7bfdfa331954da16db95e1b778eeb882ecb1fafda766c43cd691d75e42c92036bd3e3f09d205c58649cc81d4b1a04db53f1506b3b1c4662afc8bbe5288bce77d918b5036bb465180d11df1a16dd0475d42cb028def569f68e6d2b2c2f1ba7ca5ed32ecc834d6e330edc6a0a6d870248682c4f5c66070db36df5085e9544d7a33e9ba65c695402b4da711aee2a2bf43a94457d5bd7ebaa3265676b54646efbad6ea17ab2fb47a552d1925b4a97495cd84dda7d36a8c0755b1f3208b15138809356fa66302b937ccb72330b86dea025a0576add56633e86e7136b496659d72b05ca7319f63f4f99466a7aad64d5be1ba84f57e2b7a814d2a32ab2e4c06d2a89b5be93be4362b005b7b40a1ba9)))))
(br 188
(br 171
(br 182
(pk 8 28 0xf49e617ccd09b5961ac50ada45a66923a0839ea6507cda66bc91d3e692f2017cefd118b505af6f16f175789b9ac33ce699c1931fb4e6bcc058273569da453e99c91ed6be78678107131e62752684cf036bbfa5ab7b7d7e8cbf746931d35a6711bb5e0c6f286c9da62ff6b9a565a8d2d37f5da99caf0988c0a37f2416c73075bcb5271bde94d66bc14919b8d3fe76c536925b2f929e3c247d364580e8f0ba3ddc94dd9d0b8d2559665f995e6eb5cb4ab96c588c26416740a8a110754f5fa4ef90dadea27217462bc26da01c4d1f1ad32f)
(br 115
(pk 6 20 0x2ab3e856d6f7688c0f65af73686f11be85f32a3510be51dbc6f5117699ea32dbc51bb64b33dd1a0e56fdfd35b92478a2f39ce851e8d51590b8b)
(br 206
(pk 8 23 0x13518bb2784435f25d5167651dbdfe0b91e26da76a0b2b3c832a678b76577cb05c1787936cf65988be3403ae3151157579b446f5027d6ba8d1a65bb85d545521629fe06951572cc4655b22d08fa226eb535ec8d701b1c0a6a32e5a1cfa26c440d722d89a885d422c411709b2ca4aaa2777fac96ecaa17a929bcdc923a609a0b2cbcb22cf35ba8aca3cb305885d178d07074a848b245d64cfba45b3bc54551ad363)
(pk 9 32 0x6950a2bce17f5ee115fbd435b92feb9a2301a8ade0d02c52ff1f81cf7a867b5b46d7d0cd93b57e264177194de7fa0b50c682115bed57f4069f69a4ef384d642cc5db46508be54631898c6f55769b5af519ff14224f8b145968475b39609c680f72ebedfe58ec4e4ed3ecd3a6019f60f28d966f28d97647df997e79d1898d2d30b7f9786334c8a8be4260d2a85988ab063c3bc7c6838abbed6e70652325ea9f29c2d2506b9ccc58f8c41e728d7fa9e57a1e2e14bfd1aed43c2715e6775eea213e05da0d03e2a258de7746b05465642cdd79b50d3af31a8a35a6aa1ad2a1bd042d3e1ace4bab79542fe0359a3d71c748e0563013ccfb7363c478a9377232978f4b2814638bd468a8ca6f3ee9e38eb1d091eed16479afb74d9140e774a8fc0f65a8d427d896c42f9e6d7c15098c3d1a39ae73a13ed0f5ee99c4637bb5aee3a168d2bd6c07097968d0d49))))
(br 165
(br 151
(pk 7 17 0xca6a04cb071d4450e1b6145c653f89b9b00afceb351687d779cd732df3ce33463905dbf46360b2d6e456054783abf5d0fe2768c260db7dfe2e543f96608fa2e657f9e60482227fc51f566347fadc2f14ef7f93a0e85df5645ad)
(pk 9 28 0x2acd7cb388ee8ff31dba3c5e9ba5fdd65f3a8ead76535da8bfbf2ac126b5d69063c1d319d44b439ae18b265db846fc3e10adf9dedcd4f5275d28f01ef8036e6ba61306f552b3fce54987e70b6aedd1ecf2df5cd7eb099240e5b592cdee477fc2e752a8966eb7e297e6335d6a1dbe7d83e5b778967fe9a391aba2097d1e027a0ea342cc9a7486766f04bdd651c0e41710af4c7742386215c4d51a7db4e923ac150949a7a856dc1669d36fbe5ab9617a6e47520db7dc9ae4769ade4f4619f0a1b35618056bcffeb26e98cba3f85a2c7dffa3996026e8ff56558b51cc82dd41f47b6820d370c1d059f6ab47950468af42e32cdefa4acf80cb63ed0956ca0f56def642659509f41a8a643fe78ab8a0d50994fa47478fed355d653e950b8b0c82ef77c0372ddc26df67811646b4fa5514cb67b7d0af835b3bb3bf65fdba7b8cbceea1fc1cff2d55351c4abcd99e5a13027d33d5447750087c1664cf5d2cb9b1e7fef9d6e5966ada4501b4c04aaeb319959ec3190d67112c265bd769))
(br 169
(pk 8 26 0xd96f9603f6f17ee28aad6b28d3ab2c56ef7cbade71b02d19de7e0f5ce5b48f92e86d749c63654ba73ca42d72f56768f13aba3100a90b0a844dd09d82bfc9c7b4712dd2b56b598d9e9b8ff0cf52ebbaadafe5d2adc47e808fe1b42a92af9d8abf2c33d7f6b7814ca06955a4cb34157532e5403da2ae785572d4d92b2dddf169dff2074ab3d7494ed7b86fc3028aaa5ae16b2ed35ff)
(pk 9 29 0x5d1362fe6070e68ed6879aacb1374fb3286d718f1f89ba60091f1a3f5962ba57f9e0e8dddf159a48d5537c9ad4b4d657e8e61bb41f35318de65074ea2b2ab3c8fae28fb48eeb678fce4d40a6969996547aa39c5c6f36fa8d6e3f39374d68451c69c8fd1575a3cc66577bd4d2b7b3c8eee3114647537e6a851fa551e2b36e5826bf9513ee59e96e5bf581d64fa07989be6595e993f427cf781d42b91dfa6e259ab2ace445b4ba5dcdfbf526eb5c7e6a9543ff8778bbacb6c3398d074aa3f508de6569bfd6832dbb6859f607fd863fa8c363f26bbc1f468a5466b7ef52ff5c8751cab4c568f00ff79feda3fb4a8c7ff5a93751ac369ef8b7ff291fdc75ea5b1f7420784c560fbbcd23f4dd1aa369a562a69b2d2a62053507dfebf6b859a70e8e6fbd574c337db4963d45ad2f))))
(br 171
(br 100
(pk 7 27 0x3bde68a5d0b3e8160d016bc0f7f31280cbbd6b7a7c2229173f625798fc1d2ea0bce49e32fe9dc0ec5a35bc12810899b3b7f8eef52e9f422cede68a371bfeaeb6d01a2dba3bd28b68b9e3ecaf77a6e6d678128fccf9a110b80d1a17266b9e746170b08b535d14f36d65)
(br 210
(pk 8 29 0xa2b77bd57eed7351e01f32699bf6ed08f3a4e653ef2eaaae62778532d8bd4aeab9a8f72031a9c9bc5f14e33df11ee42f11a3fbc0a2cef17cdc2b0afcd4a716fbd42cc5377549611927028fcbc9cc6f0ce6b8a8e45c349420dd329ce24d70e5d5b55dbe031bcef2f86f6a198b9358ef99f4e2c4d7cd8f02866a5728e7985814730bedc0b355b4cf3e478f35ba1118533353e1cd6e2b0bb191e178d11d3758e14d6e8d028fc066f9353e052b93)
(br 199
(pk 7 23 0x2bcb4f796f0ea530634b889d6376afcfb4d63c1e9b3a499fbad051a273628f3b47d8b96c926fd169bd46f1d5eb4ce9ada6bf4d3de9f2158d1ee43f2320b1f7cadd1a25b0c7e8769b64a2a2b23a3c834a5e6745e2318e4160c83358f5721a322bcded926f85edc72daf90e692a2a399f46f98025e653be09045a3c73d639df3be7c69cd6398c7e95888e736e02d1e6b93ff)
(br 232
(pk 7 23 0x7d995d62318e60d1ed329fb5ea57975afcfdc781b044650cdc2c83359defb0534d89dfe4cf06754469cc9bf351ab734d7b9ab1f4177a3d1a5e7785e05509d6fb15e742998327315401cb36b5dda9ac1d29d96dccea48de50e9f0b1bcf0653dbc547c82e993fcd0ca5e9f0d1838f26b93ff)
(br 243
(pk 8 34 0xa1028269b74b24c68a99a2349c7e8715a6b495a68f1fe01e7a8c097bbc02642b9ee39e3a2860fdc2e4d672821769d9da8d1c9ac552f390bfccde248966577f4116e8446bf458658b263f6551bd44e2eec7cb61719508a1ffeb19974476b8bdd74619ca866e473ea0b6d768688e1672a70ce3479c9cfa6e6bc7d168aa2d30dd2a0d0ac475d79e8cf37516aa8231adf2867c1636b7cb7ed3951ef2040b11d71fe04f51ba54e5dc553496857146f4f858bea2112e8c9d4ee9522eb86f9e3fd1ddfd9d0cfee7dfcdd6626305db863f78ba2e5382f3e0123adc37652de8431ca70df0a42d185ca1ef69b957866179f7de17511749617a74025641552577c9f651256f93f042fbc7eb751a10be346e8de6e25)
(pk 9 22 0xa3f3578e4de2bcbc647206aba4c57807cc3750a0b28afea9a6467f5462c822e248e536652db4e7c2e9273e62f067ed8dbe53934df653917a674942cfb1e0e3d1d1a18b2bcdda1746afc8237b9179f76efb698f6b93994abf7202f68dbea7f9cb2ddb048f1760b1f0b2580a8f2b0dd72ed0cda4062b49d456fdf1d6fb3f3fc8cde4734ce6b39474f8ed72322392edcff5fac8f899cbd762a0cc142c2bed29cdac7dfe7239eb174de9f32aff4cd7cd96ed1d6f743949245675c785c1744da47dbcff5bcdafdd2bc93abddda60ca78a8b68e659bc7d20811185e2cd56f11c6e66af468fb7fe71e5d29c32fb6b8e595a7d6379a64b118e51c2f163936bfedc7292239f715066e4fbed1ccfa34c926b87652e85da72d8cdcd11a7c29b0ce2bf5fa0e996fb675e63f930d))))))
(br 169
(pk 8 25 0x1aedf3298dea1b558fc64df9532fb4ba20cd7feb1f0e829efa14c5cb2c0f8d87a272a0bc31cb506e84df08cdfda769dce5e71738c3372f95098302b0d8cd73fa300b74d3a15d6f49dd6f02b3c2e65508cad156cbdf55fc7eb786d54c3d719297a1b088ad6f6bcc3710b808576f83e6e9aea39535d694be66a15f692617cb8d07d956af77a3de74603028ac65966e80ade71ed146ba4e6cb07cc70c7efa2575ffc32ef989741bd54ca3da135ff1abe8f73655f680ea34c4a748571fae837be31badc88ddf324173ccdfda2bec70de7a0d7a467362f08e1a5ba12ac73a3b7)
(br 175
(pk 9 28 0x69d2aa9aef556130ba840adf4bf88f6e5b8125fe4cd7328cc7ea1dfb50c2a2a8cd1557862afa85be7e588ca760d66dae331bc26a47260a9c55542ee3bbe9749968fdfa239438a77c2fe7d162a8aad6f735dba1795568f58795154ab9379935beeb5ac26333100ae3021940dbb2c0335a911cc45c47a102d7ea3af77356b1bc66a179934c5d6b44eb887153de11d495866a1f53ec26aad49e6a1a262957aa1514f1ad6712d3ec36d335722ad491f0ce38f09a05fd3ec39b1f02b0df2e32f1942c2f0e3f6d072daab3ed1ed3311fabf159a812e8deb7bd56e5a9565b5c7e87ed03406165ae343a15512d949a4ba1114be9e805dad31dd7674fbee2f84c6f35718ed8a2ced17513ced20bb3c4a06888ca3fb7009ee5bd4164711edcd2b5b4697696dee29df22bb862ed02a4db5ba37)
(br 172
(pk 8 21 0xdf6bfeebf6375ee5537caa656a9aec4d7e696837051598cc3f509ac6e87319a94eab2ee1837e36fb689cc3752c99c6d77114ba60b873680aad26052e8acc6f538b7f4e3d06994d4ead3a841be5a94655506e5ba66781294bcdf5d2966b6b943ead21a6674ae4bdce251b92159eda03f2c6d32471c3bfa77389546c9ac9a0f8133c7f0138a8c6ea41a9bf8c7793328caaa0378c5cc37d86a37a10dabad35ad7b7)
(pk 9 31 0x1568a7a2e9c87ddb4a2ac38e569dbe6a26ae285d703f96a13ea8c176d067da372977c5e1917b7faceb2a9f542a3017c9b50a1bb7d87ea6335c2c2ea14f80935466d6f9c4c68f7ca4c3761f786a495c43fdf63e1b37d752aed7a935c9dc04da6355b48dfcb45012a9475638874da4d6197436933186e36f6a91ae872a855d73757e1cd2ad416b4ea43e3e38c5a57690aabcb0ffbe2d660dd63f53586d0a4d76b963e4d70ecb6f98dfb8f1c50ea4fa02a33686fa6050171ab6529cbac36f9b5d47dadf698fe690b5acaf33066e6fd2d73705cf8e5f639a102c6e72872ab2c05424d2f00f2fef106c62a9af0e7d1fb7cda02ca35cbce7d4160a37e2996f4fa717696c6665aa84c63e9d2699b6fa8439f58ef1a79f6986f3d7a30a39ea10d8cf6bd4469ee2f8fe7a3916012f09b6a9620b74672d72aa358968fda84fb2a9a9ca1d8dad9629df14b685346cb9f1b58c1a1705fb46f49aaedc43a0cb5de9f1f8471adf2b)))))))
(br 188
(br 76
(br 182
(pk 9 37 0x727afaead468fb9cca536f4be435922d21b3dafcc62941df058b80c2916b641f553c3e9555e05c8f26d62bc2e7d0e623fca78d37349c66f2aa1cc4e30b4a96fa98f08a3ed7e3137d68769816be3b4cef25277a514da027729248b0aed78d157693d2df34cea55aeaf9881e260dfead2553c0f7eea3dd8605699c1a6e579ddd62c064e613bf4379f8929f69b7d1aab099a80c2ec848529b674b6d735154b634e47d64076ca49db22c32aceb4d9254f3d64fc60504f4c0d764d584c6a7849896ca3138249cc556c2bf56386c06afa4504b6d3e487f03a92d3357830c737f991cd70b41da3e2cea556f9f396a21ac641784ff526fb6a8c0653c4c6df5438daa3ec416631a65f7f0da37a7303dc6956596f348e659a9c6b5a47ed32f06d76a0957e626aa036186b1fc15deaff1fbbbac76e1488b9db6f1dda87e37b49dadd1dd243d690b8ca2e59c6ed873ac09df5adc69462f7aabe8a1b0146bfc13edd735c771795124cb5f8647eafd1bb8beff438d2da11f337e90ffce6d3375da1335b234b5c7e8d7681405c64d85caa5b9f2b)
(br 190
(br 62
(pk 8 29 0x7b618235ff07514db6e3d7b01610def50f1b5c6dcdd34805da5afc18ff220836ef4e2ca6e96fda95518ffbe7f83cb7e37398553694a1ee3b73ff5d9747c5d34a55dc1fab544efcd3b5961a5bd5c195adb818b4b73ac151905e9dca3a2951701f5a6b86f5567515468cdbea15e8a6bbd76db9aa554615d1f3bcf8957a7705330b29c5daa547c0f6228fdb923963f9ddae71c138e8cb77a01e0f736dba45d4a3f53b434586faf8b5471a47)
(pk 9 28 0x645c691a436ff1a60975ea566f0de26bf499cabe615e6f8a996bf5466ead71648085637adeb283c7417167a9ba0299df665eb86feb29f2b0b6bbd597da6fca8af472dcb403fe1320bd2e905da0ebe5c4378ca915688d45882cedfb7a5f99510da6e5b963cfb584a545960f7630b60d91976e32ee0367eb391f47ba6ceb5dbe187837fad6ed19612a9f76e5d38b48ffb72a914f7da7507f5c4138a89d5141d07edd87d4619f69cd1c6a7ac36e0fc16b83544b73238ef9fc196fd6416fe6fbec2cd27ffa88264d5142617da2d471be636bc1368aca6c965ec534ab29da08ad3b9ba8a15caa6d1bfe123b138cf3653b75c2e16635f057d6ed0980ade9f202a36a162b1a3f608d9cb1172ccbb26e955dddfce25a957684e1e15522a3e8acb735ea0cbeedfb482ee11f2286b8d46c31890f77527a15adda437f0d31158b90f030dfd4b7c4ebecf63ac8997da7ac358e2c5bd6f0f8d30c836f3aa55da01132deae69e3a15d7c8fc9))
(br 206
(br 94
(pk 8 24 0x1a96ade41952c9ddaf82ad78172af4dd43a290548b43677552574c0b5a7a527765ff996175732c5f4435cb2a8686aafe5b4816252a6e83ab795514ea3f4394a8fa8b70ae13820d69a88fd17b4092f0294b0a0ad7250359d7fb4cac2d16da06b0fcadfeaba172d449b0184dea35ed09451ab74779532d5e17be03585b479936ef14ed6e8d60839bf06374c8fc1c94cb3f1aa2f398dd45f488af4e5abc35b71f818826d12bd1a68b6e6d2ddf23e3bacb3cf5ddaa249ed78c9f833d1fb9cd68f46ab4a4da138db14dd7a80bda7695837bf8a5222f091dd7fc1adca22b349498d855e196d77f451f9962b43814d252013cda1a7fbd18faaa914f4581)
(pk 8 26 0x14656bdc04f424227d69a8ade6d157fcd56e69105547ee334c0864ad6e5ded01bbf9c62dcda2e2ad7d04adbf80c8da338c1ee04c8582f809ef923a3fa89d4065e7cffa13caf1aa8c779517bfc066e9b7363edc657b37ae0b3ec03a35ee2b1f62f15ad657bfd54dfd9bbf4d7b20d45caa12d3451799018595ef3cb1073a122fa8bbf80d7e8fd6ef3b1c2a97adede51825ea82aa8a474a35d02859f4136a15ca946f413368bd2bfeb61a095e6d70227dbffcda62f675027975552a053ce2adddfd88f5e65541676cd96ed4ee8ad72de8d2a12e09ed3469eab757afd16cbd0f314d9c6092f5a63))
(br 162
(pk 4 12 0xaecd1968737684a9e032bdc9192f3)
(br 100
(pk 6 20 0x13e7db9d0a6f4a4a296750ef4abe459117dad23fec2bf3557c64b7c7782f509798bc8e1a3ed399af2a6bd928f8b0b86b)
(br 214
(pk 8 22 0x1a4536e13b6be717f907fcd23f415b816256fe1aedcb438a337889ba3b9075d555705e6f0332f921a95934c305fe9534857dab701ad9fe2f3ff4d68875b0277f08a1d9d625bbb4fb1bcba1d292b3a520bc234c8adb8b49448e9a4af5024906e9e14ffc9a2bd4f0e93ee095f7c935843a564efed72aa91a9de0b12dcfd946d0fb53efdfe7d35772ebd4dd38bb4d33b6dd552a1ebdfd9458efe5bffabe3f7aa0b28134e8c657a56546c4f926a0a5405dac73e1a505fe9529ee25be10d3117)
(br 112
(pk 2 1 0x1bcfb)
(br 113
(pk 7 21 0x1e716dcf5fb15f5f074cec14891d369b875453e90b63e58f568b457f68bcafdf323925f679adc4dd3db4ce95848ff95a1daf2d610916e991d4f9285f76868d2b73b4491c120bfb69556d5f01f7f2dd0406fdd4f86db71cc36ed6143a6e3ed1c920516cfb2d9fb4ac097ae74f9d8c7fc17a96c567ecae3aa3)
(pk 9 28 0x190697fc55e858c15bf429b4648516eeabe593edd389fd5f9d4c49af317cfa7b444f9f6f3cb66c25253745532f50d3cc13a5eca90597ae5b8f657a546d453e8b8a8fc5f5aca32e2a8566d45be6ea5406d720ad26a2f68fee3518e3b70ac3495bb8fc361cc0a8a5b9647097690e713ef5c2bf30f445fd05894cb8a0df6a8996ceb360eb4d1568b5ba0b6d6535cb79cc1286d901a6be0aa9e8a16feb0de734b4c0ff69642eaed78554db2c7eb3fe7684f44ed8728ef8ac6fc12d7fbd3b5c47a48ad9520bb47e910750e2b3d6fadedd18d2a167579cdd1929f07bb7c1a2b6b8b5ebb92548b6b2a8da9da1f4f47ad585a6a36e6d269dbbe34b0bfda79679c945a6a8eca79d186d7ad73ede6ed1aebfbf8becae6b8ea8fa8cf6b23f81e2996e527b1f98e2d20d1f185bdfe1e32a8dda3ee1e07bfcb634a3a49967a5a2c349df2d456f01a1da66e954b6d735dc4d5fe5fb6bb4ac53edd05222b7a96a6c6d32ddcdd23954345e6f)))))))))
(br 151
(br 117
(pk 9 26 0xe3113186dea0e3ff8edc229281e7b26839dd4dd9ed743cb464cf43cdeab33d3395e7b429cbada65befad65a350292aad943ba1a7344d1e2b4d4941f1fa9e259ecc6fda6e37ad694d56e30de316518c286fa3194dddee3721977c796b32b4812e6c0d9f799d5c91bc5cef04c7828d2b7aac2da3850441475cf79c1bc571946f355bc7edfcfffb70fc0fb567958ca3889a7d9db3609e79d48ebce7f8282bd5adcd38609e96b98ce4f531089d5fdf95d2852ac05c667efbe587fcaba33d584ca1709dae32f6779d3b3db982a4110955d14d5e75598c04775c9248c79e2daae0e17cc8eb03896f3924c6b737057ad89b92f492604f01dbf85b0717f147ad63b74190771aaee481e8a87db9de7e24ad8d04a1525208b808fcb39e5b8c9d3d8ac050d30d590557ea6d03dfb07b379399a425d6e9dc104c2ac2e303dc84b45585560536bd40fdf2de1cc262676d6ab51457aa1ffda6fb)
(br 115
(pk 8 22 0x1ae3fb0fc853b70177bcdc64d558fab772172c9abd464cd8ca5b129bc59379a8144ec7db712c5f67bcd5f4e97bc2815c62242b74631bcfb29da9e2f85989a848b8d2ff8f26e7e5afbc721bd6ddeeb328e6ac7dffc304ab269a80b68d628ca094fab2cb02dba3cb3de4f74d5fa09e697bacf98251fdb4b3840108be0cd4025f67a16290437f7bd2052dd19e90b42b9008de778b0cf99a9f62f22191b70980aff94e77d1be4175d389235f1b6fd1fb4cac82138969b98a3c36a28a724a667d9514951ac750f3555859365b8d)
(pk 9 28 0x14be806a229513ac5d57099566f2d8cbe8578b75aac9b8b46090d68c5ca4c5568291617502f4615aae7d0f01b084f3c82579de339fe667bbc4e8df4687b189a6adf3146a094974261115e0d55c5bce4f992da3de60e5827b3dc4a2136f0fb5795595903853719f6b598d1e37be40a91c246a4475070f993c268c1e44ed426891d644fd02c488dc26407e7246be57d84acafff8f651c8bfd4813a6b09ff2c6282ab2dac81ca32fa54e2ff617aadf9b328cb72a32eb9ab2938151eff3bcb7162412c4ab827f8999fe6468186512a3111587b42c8bfd7b98d49c4cdfaeb8d42e0bdbb747b039175c36a3196793a3f7c9fec401f9a34faa33545134269383e621b1faaf725370277af1e24a309df3fc5663039a80e178d7118c7d18e1449c47efb024e213197cadeab1f9ca6e9daf8d582a753e9227f247fa49e711e4caff3cf3dbeb7c11b5151ab7019f6913ea0e115e79bfdde2b388fe85828d6e81)))
(br 135
(pk 8 26 0xf92d42a917a1e5b126a8e2d04a3b88fcf6eb214e2122f8fcf65b35623296db8344ebf613d1168ad75c62396adeacab720de5f842bdf18aac5a375f04c69cf3d05ed2aa7cb8c2764d15eaa9f388bf6ecb1deb4de48d58b7649109a11951c37943de132392356cb3d517c8b1222caae6a846f02a7c5e13159749af95955dac09493c7ebe426378be12a2cec5b2d64cfcda84a234e7aa8ee9e964454ff85e31f5ad634a1caa1751318acd7bd56f37184f1e310985a3c1b1a23917088a64333e879f46f12293f9bf5f2282ef5a416ca0baacd226215be72a4df1257eddfb3155026a1095542cdd3eabe13fe2a9a4bd6451164755adf5)
(br 143
(pk 5 14 0x41d72d6a0d5173685bea320994699714a1127f968b8b4c613846941f5)
(br 123
(pk 8 29 0x135585d0a4eaaef3be47e1b02c131759d6626aab0ab9edf1c50a8da7b80e09ea2513baf6e8749c224d451887fc71a412f4891c077590a04a4928703d1a4694b11f62e7990647bc7dbcd8ccf5b85d096fa23e555426fdbcc4178211039f4a29a5bdd68a53b64f1663fafea241396412098c2fef1279d0a8ad6eb04b12344e7a41050df5623a0fa905de2eb41742f050aeb49d1436245e7b3143a8935beab46b8e3c5ee091b47294ce0d31bcdc6b5bac7f57cf6fd84e71d314b5c50efc12b)
(br 105
(pk 6 38 0xf33ceadcd43d7ba848edbabef38b782af8deb6ef3e8347e0212985a48e0569a450ffe07591fc1f3a8c9ae712a83e87039aff53e39521ff7c26173fe89ff6f3fadd)
(br 119
(pk 7 21 0x1de03eb8bc6900fc9a83eba1caa75db82fb7b58249a03b5916ba286c7ef7a8add6f6113b35c4407351a40beff80e4b3fcd35f0f9ef008d893ec075097836299deaaaf80eb3156106a38d2560163149d6b703aa9aa283ec3be0b0384f1a34b5c5ab79131a36ac7f)
(pk 9 27 0x2295e3281c5e02f390aaf19163f734650301d8c2618d967c83e60105b29e4f3712cc68ca076a0afb782d349dfd31275d66adf015bcb7352f8cad28f15e924117cc8b783c690a5796e528d03b06c67f80b051d54ff7f4d23f9bc4b010ba850a8cc8954eb62f90961f57c7e7d20e13fc717b758573107c926318c822e25988141f45550de5e719542f422de106f827d3f916cdb96e39046ddaffe7d07c92351702ac8b03e3fe0aafa835910161ff0dbbd2719159a44b2698f4cab0285d04641f4705bbe34a7b3d6f089c9a42fa1197586c15d4f50a3ddfcd22d7e82c06dc0a48d931735e6170e45b5cd2afa1e053ec65628f735e655594911d8cff3e85fa10deebb232dbcd2348b8495a7fc67bc11196ae022c65238588e1b37bfca179f78cbd659031ab4c547d06f7dff3faaa32f3015b827fa298dae2f955275905dbc2fea2485e344ad0dd66ffdfb0d934d22d717a8cb9af34f85b2f59719c5ebae0d1fd568704e345a2e2b15548eb6f6fd1))))))))
(br 164
(br 110
(pk 7 24 0x6449d099755f6a8d718b516892fbe57f4c647b2a01f51a9f9ffde2d166fb4d49448a02f9623f26bd55f4391a254aeb85b1448ad04415b4a57cbade40f6fa1cc7dbfa609ef0ff09dfea46db835a2251262a8fa14da37f0569c170ef32bddec68c316937db4a5047e41128d7a94a6a832e28e34afd755)
(br 182
(pk 8 25 0x6f5d84fa122da66d296fa8c316fe1b5e3fb4ca4d7123fa537fccd72b16aa826888ad47ed7b3b724fa55ab9af1a1575c5f55dcd1301837125ea2dd6e7369a880c091a35d7bfa31c64c56b5bd6abae94262c37bd1fdbe7f8135c3e6bfa87e33a651a911aaa5606ffedab63fc0b5cd52acb2496b48e6d1f0fd6b4ef31ea498b928dfb8128134b4d2aa571b5c7f6596a346b)
(br 98
(pk 4 4 0x612bd33fdf63f2be37)
(br 206
(pk 8 27 0x13684ad52212c2df06809f46426951e6b67982b6cb804dd2f206cce358235068b14a2235c4c0d18048a672c57f4dfe6d04cb60a99c1362e7334f5d96f480a9b5527f833bfb51e8b36ac766d856947eae4ce061aa086bfcd2e7346988ac0dcbf1fdc0d1957c05463fbd586c282a3e8d1596addaee33f01b46ff28e95e728f5c7f0886e9565b4e0355d33bd2879693635861c9d6aa15be7d2aa0bbf8571969bed84cd05d7c12812dbe7435d78a356e89b57f06e2c6ec391482d74e6faab12fd4f698c76143add371206809f804aa65c14ab4ed24a8ab04ac5af51fb6948873102df5f8fd04362b290985a4a550565)
(pk 8 35 0x4989750ec20d7d9354f1f6836edf65195a4f563150d84e3f96b4ed74941f4124ed24181e8d0c6dc0f43a0a34269e0546296d6df36aa801d72d653ec1a91348ac249a92e98b7698f5bfb7d952a6d5196aae5b51f469f82bd7e3a5253d05a662ff970d67f84c47ce3be91399947eb78792e0d0319d6fb5d6e871fbd1581e8d51a48b5b52d714c3ff0cac6dc5bb5a3e0de347ba63d8725c4ee1b4d0efa61a329160d9dbc9056ed3bfc7a92522bb5a8de6a3ee6fdccb2d2a90669495047e2b4db8c0bff049ce9b41a912eabeb5b28c4da4951976dc63bec203099484afd05c74298fca24eafc2504274f4940f0fe5dc7150276b2b05)))))
(br 162
(pk 9 29 0x55f5d2a6e778d9b4273bd547e94c3705a1ddf5fe3244082b9157c5dbe07e5694c1d79b8a2af9439afd6df4189bd58085de6260ca56ac51ed1fb8a1df2eb2da4c9a8acb832c3af9349d30c7ee217821078ddb560cfb5c6172b495e66ff5924b671dac831526a1e9e35fac37159b52a3f54f1f94b5fbf20bbc0fc8ae94407d7c2c2e0b9ba1b9b5ae8540f519748a1d8315613f19de269730641a9e411ff7c37513bc6d48edab4b96be4c186edf7a5d65d5f97f3714c157d8cab1e974dd2d836e76983938133cdbe9384e642cf3b271a48362e2d0db1f68b5745b2a2dc35b9e9d77e15c1c2512957fde2419a3f8caac63844dd6b9986b739a8dbca6e6fe57db9e6b613033f32d274c719216634fb0605d9a18333f318de8bb154393464b9b2e10a666fe57939dba6e32110b4fa5efd1f816b53699afc2d05ae1acfa5b66a15375295ed3a50f6f23f55f2460ced438731fa7d15336ad3714ce48c943ac9c1bad6e6685ed6063f351dbb354a706de42cc1a7d6b4977b1)
(br 182
(pk 9 32 0x7a7e1cc03cd596f20798c0ddf31f86e7ab5b34d2049ccff76bcda99b2c13a121b66828fd686a033743d59d69a014cfee012abccbe24424ad371f9bcf06324d70298e1ae92f405a726cb73e31f31f36f23786ce325f24d559e0cd2b5a7c2607b9a2e1584922120904fb4659b3b64526275487337eacab99fcc527f3fed6092b051ab7dff06ab18f4a9f1939d05ce4b5c1ee1759137d99d04ffda6725f67833929cd4a2c161b8f528c17da8a3fdaa933b72f0867afea4edce80a696306f0a9518d74d937ed7350cbd4abbe76c385bfee23f05c375935af8d229ffa53fdae59ed0dc02499fd7ead33aa56a7fa1c59572a03295da9535ffc3a63155370502e17dadf3180c375252ae81cda54aeb375fe2b07cba0edfc8f18b6d7d7f690750e53a47dbf91454997436b7a54a5df02fac6ea20f99656f502ffdc49ee2edff6922a429f56d2be53844dcff197e8a59169353ac5a4c80a9b41f1b5daa4e376b5d0fea626698e7a8adda62c676899c977f126be9da6af)
(br 154
(pk 5 19 0x15f3d6919995a67120f6bd6adfe31d373ec871730b6a54dd3ff5c7e6989)
(br 178
(pk 8 25 0x6741b89a0e74ce8e61b7c8903ce25d268b2261b3481ea3be02e13ad05bcd7c33507adbee4bc1866abe67a67d8373243332a7308505df03eac10b15ce82925652f3e0dc1304fc0731bb064d55939b4d847f6b0fd561f6b79d699c932880a85718edf41550b94666e68fc4d7eb25ad26942ac160a2a93b4cbaaf95e4bb3a373c18c95ac9a7db19f209d28737a9e827cd04a694b56b23f215df61044589231f684c10c6376155a9565d796558d0562a0798d851574bada720a74166e1c72d342232d42ba7cda2594f5f71fc92b23280448b058731fd0f3199824026d653efe412d201353485c2ebe0b1b2c9e85c6785beab19a16a7594042e331a7ac7e19d18d3ae3acfb0ba8f3b56c26109359b8f3a75560a356ec1b7)
(br 186
(pk 8 27 0x17da717c84e4d559a5beaf99671155960af56f352b2b79eb8b2a44d41bad34a5435027acb2d0b674abd60289008c9677aa0fd1b2d3484bcdd6783192c7dbf2e8712bfd5be1be4028aea2eb34d7c1babe7e16c2abf4bfe010b4d24eb352bfea376be426971fa4a1ba4e12cea949b7e16b870b1fd286bd2b1f1fa13bfb565d0b49c9d6690f7e635b9a405252695fdf2be370294a0cfb)
(pk 9 34 0x33613832f6ff8fe1782f907d44cb52149c644ed82050f3b5f62d3229bf34e5aab70a1c6a3f0dbf63309ce2cd8c8feed61df20b740ebaf26e84a1143d456f26bb4a4649f6695eebf43eb82e1281e524d08a2afd84edd39b5f3467fa8d842749d7edf1f73a7a6ea8a2a1cdbea30b4eb2323fb0eadbe3feacfa138fed544c3da19161e8ca350371334299a422172f7c287944ccff8a3fab1969e1fbec3f8b5a5130ace589015db0e1b834db8a457198531fef709069b86dbeb78feac26711e9c4365b5bc2ca53720c0697099db84376fa1c09da64327f6d2ca1ca7d4c32fd4a8a1d2700f7983dd6ece857334d4363fab2ded53cdf488284d18377fb764c38dd61369c9d6f25a9390784c20ea4ea28a853d43dbac7352736740f2d66d46dc2eb78ca524740bd50586ed24ccc65b293ad4cb8730d8337427fe7ccb8d57fae5b9f984b775834fa9f4396e5aca1b0985cddff4de442936e130c1691bccdab4aa9e1bdaced659699a6a37a15ae05edca5bebf61827ac3a558ccb5fd28b42585741fbfde708be41d5d27d31974a45fed2a51a61d868a90f84371a6dcdd51c984b5ebe55))))))))))))))))),
(br 119
(br 117
(pk 9 27 0x2f1e6862b7f55352bc4c8870f0beaee69ce211ec560452f381866cc3cfb4fec10f34ab5993cc0cea219f2ae52d26fea1dbc1ac1afc56c79d5c4fbcfb4774c864ac063e87b8c33f9e4af3392ba3c5fcd048bc6a884b6abfdf6c0927ea6b64115ddc3bedad6b542720d6f7545e529f1cd2c53ee82db67b5148e76d9b7f778d4c5ecf7a4118c5e57e8536f2d79a867455c9159e89653b6cf528a64c87cfaace752c3363a39e755f6c562f7254b58e91cab1b5fa1aa657857b5f9fe633fcc56110f70a995a6caf07bbac47a6fcee3a3ce9b726bf9295c5ff73c413b60619a5065af75483db3da7cb37d75ad663529ce9308f8fc5e95f9a13656f3acc5ef30191caf3ebfb14350194e72473aa2b5f56a57f61e35e1299b781fd2d2c23e49eb3789a948acaf5bca5c54fb6d2b91daf678bde8439352fa46da3a956c55be5d61167704a585e6539c83e95d1401894ae579ed4c8e4754af4a1e4cf4b7797)
(br 97
(br 106
(pk 8 29 0xbecc9d767e548ae68544b308ae529ee3de19576d2cd1e31da77575eab7684ba99063dc30f297cae2a6335d4d63d27695d63ad3a679709b8497bc443ca7363d56f3aa71476ae71eeb24b4e99c9ee5e398ab3bb7dd6d3acd4b97539c92a63625b95d6499385b2a60f24a7bd5d27699ce7109a8d75e2d98e60c29afd725a716cbd1c2f1efaa99de772755e947c8ad38be11427bcfcd3520d7ebaa99d563b11c3b3343a4639834dc8329726b5885d6ead9)
(br 86
(br 172
(pk 6 20 0x167cd17a576f2258be17cba2a4bc984a126a6b23254f6f28a85e244b49a47c6a12bf54cba726de50484e4d4b9ce8253a9edf03c2bd9c7a5704b268a8a6d394b929f)
(pk 9 31 0xbcbdf27aa7a152e49e6af38656ac85e24b31387793b3557322b08d50953dc2703d4f755a71cb82ae53e77f3566fc0cf98481e64f685366928d503d26299daa707a365ae681fe7532cd9a4f754ccd630bdcdfbcdc7dfbd0e9729d5309d860799aa798de7768e60e64bcdd15653ea99f8e5390cc17dc6a9044a4c0f0cb194f371f87354cc720973eb09c91f253e51faa6b5a3dceffbacbb5d53eee53f63a063d4c24d4a9f9d4f76a3dce6c751465027bcc76253e50ed531903dc907bd7251949bfb3795cb30c9ca24099a72a69bf87614c2b9ca358beb79c8fce5092f3d4b95731b9412ed396a6df1ec8d9957ea96607975f2c3ef20565719ae45f39a3b0497a4d2e366bda823e1295dca04d99ce048295d34bfc25fae76abb811f1f0604dfd57b37dc5f79daf3912bbbf54972f350ec0e3c3bb951e3b24f3353e0efbcc191e4972baddec35321d4beed39caae26803df5775a7cc1bce78849ddde54c6557e500dcd7e09637db662cddc3b53e623dccd6630493e79e1789b4cdb301b8ea6b6fab24e5f769ceb14c5f1f6aea7395cde4926ef3f014d531d29f31a4dc75c9779c80c772bad727))
(pk 9 28 0x12e45691d7e75a57238939ccb4e6a55de753019d435e6563a2ff5b9cd1ee3a937247530b91699a98eca98ea642b86b24bb873990f72a7d9c772a63be692baacd404832d4dd66477355769de71423acdddaf40a9af24d427aae11cc9366708afd1267d6b558ef2621755d643350eec8599fd0cba80cb41b7d6bc456ae2fcce8eef5aca595738ea0e3c07e6926a93b220d3e3b1af32e45e798bc53af2cfb4e563a52e7c4795da7430a4c964be4d86b758bf9b9e07ea6ccac747584f5fa6aabbaa9f7673da2acfdc8f33cfbaf3ab7d7e61123ebda294fe66ff5659f5a57238bc56b58060c8f314ded9e9b4537f8f704f23e6723ec747e47a99575fd2c35e7d77f7366e59e7896bf46abce9b4ce474ae3f739a4c134b5ae7ccf55b1807a705675915f9bee72af150c3e849d708caf73d9bee72444d958eea1812c9aa717ee7980eea6ded0c5eb598ddfdc912eaebf4aee52388715a758eaa6e3a0f74ce3d9538f31a4aeb6fa4c7dd58eb279ca6713715c7423eb589b2b799572f4ae0afc9fb89b1591e7da92515bccd527665c2ad7eb533bfa2b3aa6cba52939063f6bdc959bce2f1d68f91c358762fa7d2bacbd)))
(br 77
(br 116
(pk 8 31 0x72a6d073de70b2396c8e84a2a69b05b1ba2ad5ff2975d543c3cdaf8d997f4b2a65b178ee8beeaa4563a1e07acc52efdf51d16d1de73ef2af4d796c2c8ef6a7d6f16ec8c3566dfb95379bdacc18e9fdcd676ab9a85a2a6c4debc3cd3a7f3ebfaece12bce95d6f38371d17b92358334c98f5adc75e77245e23e79c94c626d4b9323aca7cc9532b24daff485055af676062d16f28376bfb48ea7de71da65f44d958576f0cb0c124eca1e5b58e80dfd430fba6f3cd5af7500e68726e6b4eeabc5573fb5eb7ac7553724af43dfd3aa7cb6cfefe0b7380667673a6cb69f4577)
(br 151
(pk 6 20 0x126fa3287bd284f37f24e5701a541b9fc831d806f3b1c931ac72f3e491ec654ec89f54f3d244d9d7ee39076fb991605f34af7f5e70ddf71fd653e03355b)
(pk 9 27 0x23b1bbd4b4ce2f0bcd7884e74983e8ef10dc0f3d8d524f731659f59731868e2397a677ddd62ce6c9d3736aae03bf30acc3381eb587666adeb2fbbadde8f49d5907aa2d5ad56a7a3c1f417223cfbcecc7961ae657a1efba285e3b7980c6b9e9f07dd153784255916b37a3df39f4ee096ae23b92398ddeab5ad670a4e219ab6a963240f39daf16c5e3b16e3c5a2f39f13211e865b59c29f192b395cf1519e9457a10ad0185fcf1ef9cfa772cd5d34479955cfc16773542f3d8d53b9f4ea3f84fe52ccee9f5905a08afe197d023e2dd45b0305ace781982effd1cd33ede0357d47677efb82c17995b21bc4a74af84825b3990babf843b31cdb2c253b824dfcdd51dcf65e2f81e3982f162dbb8874b0aff73058939efe80d732bec7169aa244f876b1dc932a594b0cf2b924da3aacadcaeeefe215cc9aa3ef38fe599271fd6c42578ecfab7b3ccf75065377e875f9bbc5673847dcd334cfdc5b164916c0c1ac5fb23cf3eae2bc5de3a5b470766769b9b5e212b2ab99ea83b239ccae20ad6bf55a3c765fa8efb9f966497994babcf875123a8b1fcef09f53)))
(br 87
(br 139
(pk 7 27 0xa99b582a11f5979bce0691a34f86d9d84a95be3f8d536b9427cbe9ef67096bf39461272538d5126a6eaee0196ffa79d690df734e1d9535924befcd4cea5163aa7c9f5b7a12ba4ad764861da0ceaa7d66ac590929772d7e72d3d7ddfd7d10f5eb788757)
(pk 9 29 0x165783b0b14f5bf31fa6747b8bdd51d8af3252e248b63b31c7d8f5977e52fc2d1c97febc825ddcd6fd36061cc0fd6f95d547a55650f20d5603b58bf9f4baac39ad6b2562d8affa352534b9cd7f45a3dd5bf0ecbf8783bf35ad669651ebc4d81dbaa5c641b16135309b72df8ad64251e13d58d75e1cd4b2df882f2f92e650f58e87347aaeeab0c25656f0ec065796ceabaa18a477164921f9c7989b15e9309da927b3b9776717dcd08fa1eb7bd2218b4ae7f6bc06f3ac927ee3cf2e24bc6c9e61dbd165dd6ca597ade0dc0677594705f974307604e5123bbe86b2e7a56b439ab67d2491d6f4ceab16e7ddc2cd486fbac9092632728fbbd4f77f4fb94e65a72dcb90d364fbb9e795c06b7982a2433645b26c9a9ac065ab23b25424360358e5a6a1d83b5b5979fcc7f4978154d96cb4063af7f0ec92c9fe2392116c64cd2d47a5447c33af11e66ae0b6969b1a7490ce533a14c1cbc7bbc421d8b0439754d369f0187f772d084532e9e96d2b8ef0f6bcaf47a5))
(br 106
(pk 0 0 0x0)
(br 164
(pk 4 10 0x77cd72a3c3ea92586e4755c05af5b35)
(br 82
(pk 8 29 0x4cfaa6b5bcf737f4e435baaee9725d364bd5887bbf5adee491d78885af7dc86ed1f7b9969643584afe9abefaf27df42a6b75ef484aa55fb7c3709973d23acbf9c97a79e76f3ad0c9f212094f892a9777cf12aee4db3b1ddd5da3f92fcae499ab591d7f44272f4bcefbade5ce7de2d7ad9338ee0ea5d2948d19ed84c71fc3747bbcea6f4cf9e7c95931baa41968ec9735efa75d92dbee435bdd5ab83f1dbcd8454e8c35b0906b786eea98c927ded7348e2d5b2fd4aae0475d9a7c15d67ccb28327e57ef)
(pk 8 36 0x296fb94a44cb0c3739daf3ef4a11f4279bfbd3e8be213555ea6937670cecfd7ef51eeece6a7df9cc36b31ecdc8e11f6bc572e54ee695c296972f0f3d2336b2fd46861f7676c3767489b5573ea6ce76bea692b79e924d90900936e7343cd7b4a9893b619bbd2b1db3498848663778fcfb92f5324acd27a5849a5cae197695892194da38c209609ea54a52b953ed491f61e6694bf310d907353fbf3990f15daf3c6bde32ea3767494c6b59d5de9343d2b83bb53024320d95bffa2ebee93b77aa6ed334256f19355b166c2ea5b0fe95d7e8f75ad059e652a4ad921927f4933f399063b0a792b4b824dc7f7e6687e565fc9c8f71da6c4aaac25e68f74dd269b306cea4e6325dbf847e1eece10dac54ecd849bc12c75ca5c8eb6109ceb9a49fd7a4955b39d5623ae88f276414d26a591e5777))))))))
(br 154
(br 164
(pk 6 22 0xe675b3f6cf1553d8d686e3ad39e7c936e04f674866572e9732ab3cba5aa3eb7fdc009e35ef21911efba1edd5c26e35a3d0dbf8cfd70ec0c32f4a57491155f63803ebe39e913ef)
(br 172
(pk 8 29 0x164248f78e8fba70765164b3a5c7119bf8ea04b20f1f92ba6ce39eae3dcc7e4dbbd4c1ff2892e7297151b44b7c7e991b55412f4eb9156bc3c772d71d1e3f6b9bf936b1e545aa5cb8b506a78b232d7ab24a76d48b1f7ec42026d4977352557ef419b3ca5500d699f638fba678d6148481e5ab1d574994c1949e38531514c946734ceac910aae5ab79a80b8e5558e6fef4c3c6d2cb8ea480955a720567ea638eb9c754b325ce6455259725d06c626c456962336ae69b8fc0f6fe1ade93834aeb2862e623928996f5cc42111f8ca55a743d572d21843c34b4ae49e48265a08b8ea4b5ea5aae7064353c8a64b3ae29f9259ce920c64a5769c9ba3)
(br 176
(pk 9 31 0x1af33a6b1b52a64fdfa52c90fc6b7551e3da1b3bde87876fb8c714afda559d31dcd119bfb8ee54a6a7cb9b6c18ef51990a69bbf749a11f7a56a86d2ae3b4e8794b4abf66adb51eb8a59951fdc063f6db00b6f79547baecf3889bf7a9ceffba8c0f4ba9418a58f4ca5c6d552308f92faecf173a5f1c6df48a40d358db368d737eb38e5ce7efc397eec353d9b7351e47f1e961db5fd4a92a4e5530619de94d69b80c35bbd6bb429d5478ebbb5b635d37359c43573629771cad5144611f5be5e7c97d38ef7339568b66b538fd10b951e2ac95a714e23e9649d5cd11b9cdde4b81a4ef48fd73674f66dfb8716d47b3aeb5cfaa1aeb88a6aadefeaab08eb6feea9c1b3a41e5cde9e98f721f4e35e568046b478dfe5f8e5cc76a3a992536bbc87cbd90a5551aaed5cd460784a548d35b4e7701b3cc1866a7c9)
(pk 9 31 0xf482639cce21d8e2243632bf7989863cd61ae4a5a6fe39cfd3c777847d577dce0ea6669ae834a6a594b2aa281e25b8e3c70b0c20c3f4b106e22de5094d94b60c41b8353ca59e252c481e9b0d8c90199eaa355af769c54eb79b7c7400de7e222f98cafd3d95eeacdc73d5c5e4ba12a703dcaa5b8e133075336d8c4db94b4f6136754f39d86e3a1f2529620cc3a5a6d2595973bd4bb22c86bef7dcaa77306020353c9b43d4b2a6efe3a4831cf9c48dcab580b3cb525d755887d6ab80dcd49df708fb51e837a5de1208f5c0d558e41a4e1cd8371d4918ec619eb77a6be3812c19eca73835addf37098cdbc5ca128f08fbac5389cd61adc90ec15d9e9649ce63b49d1efb99a539569b0981aae136b9bc46a84b967c2631c23e3c9dea72680ddb3700ce51360c4de3a1ecd6e0cef137ae60ceafba4d4c725f7ef6184847d7edf38bb4c6ab37f6da963d85776a19249b69c3b506463b55f3a6bbee137686b0926ba9d1811f7a4d93f))))
(br 161
(br 164
(pk 8 28 0x228ed577dc8b4b2188586cdd19b43603077df16efc866da37dd2ee394626cd8fe03e528c5b135f8122bd6db3b5fb27a45b63fbee4309c52fe541cf0c174b059e5fb08b87bc6dc73959d8eaf2c50dbd30e09b459b6d6ce4da06e6396e66d83e41bbb8e1d8c81ea5b7cdb2b895d57f66d8696613d176084e876f9f75fa0d1f7a5f3cc309c36df4101b6cd784dc70aedb489ebf61b67c5d720aa8dbb343b7daecf1e4bafda574a68a550aec207a9624a36b8dc5ccda4b47)
(br 172
(pk 8 30 0xa3175dd8fa0a1d2465563c8fefdb5dafb26d14e9b0d667a1ac70dbfb97164eea349016bbf6324da5db6f441878997308f6d078e099f4f4224bbb8caae7a885b477cdb6c5d2c519dc0696714dd251921b43a5703c6e0c6cf3bdcdca31b6c3dae32167c89f29dedcc3ba9c482db4046dfdd2cb214d2b858d8db261673fdd2c64b22d05a701d182ea62cdcf6c3731c4a9b54687aaf4b21f24735b625557e2540a77345770dc270f5b)
(br 176
(pk 7 19 0x253174373d953a378915d773a59d7dbe709caaa30d6b226c59dc36932d80c535f8da7691ae651a7d75264cee41b4ca6b20db7da2b92767b95531b1d78e2d9ca930dcbb7ef4cf228db8e5cddcb9f9c1b15c08ec231da46bbc91cb14cd9901efcb0f4d6bffb96624a35fca99f37)
(br 188
(br 139
(pk 7 25 0x9ff507c2be18850e3f84cb61c7d46c2c77031ef897bfa4c3da1ee6d64263ddb3e8fe878f47714e716ceb5736c2c073c0b2fd538af5db2204d05b6b22367bd113f68a5b78bb436bf4101ca97e7763e1d94bb2168acf48a08933cb225ea136d047142d8b08beac727d2406018983bb23bd2c49d78efe755c12aba7f3c55cae6cf502678237ea9badca12bda3)
(pk 9 28 0x1c49bed11c521bf61611439cfae454ab977a96753eb09e9dbe21de5609af9d9ae243b728867696c5b38c53348c63a2d908ef64868708c0c7649e1ac923d4647672f4925572184c7d77e4a09052b9b1eaee830f03b10ac7230a672d7aae87924877e831d3ba8f9c9242ba6eabafd66c647a8ec4c0865e90f01d735c7d3b8b10b364355c26834b0ef0406ef31814d37561335ea6aba6e0ef94a9f6cf8ba57a0a8f9c80c641ac4c5de48ea273e8cf354ddbb6196171c7d6798c92135fa57b8e0ca45d6132db3b0d88d05cdf3a9f6837c922909ea965d093baa8c3da711c46c7113bbc67cb9e62609edacd4d4b15553f50910caadb1184d4b2d9ecab818267bd4049b2a73f4627f3d64af11b6d245955f6c262fa8d4b1ee5d0f7a8d6157daf4aaebf5e70e6653724a4ea9b9245cf0c9fc35a08b6d))
(pk 8 24 0x16c4cf5fb9afdb2740617fb427b9a08c973cf6f8f7ae3d5cca9f69c715d07c47a80dcd9fe7106fd2735fd43b559f4642776ca8fa7a8539d0edf788c88794ed5d0c843ca3885bed3353612aa0ae6957ab6839d4e3b49c9d0e916d6fdaf709d371d656e64ad5987ca5cd846b14f9e02972eb7dae328255771da1dac7112d85b9f4abb8b6260310657364a908112dbce13d787677320184cf59f020c8b0535b37f26cd79248efd50760687a4ec04779f7de283b2281a1e1351f21924a5cfa086bcfa3)))))
(br 105
(br 121
(pk 9 27 0xa9c78fdfd57c6ecec4e97bd4ea11d1acc8e3f91d17c1bdbce728c845ab6e39af3223a960f8fefb8bce447d781e95c42f1479cf2a2d256ae09e27386ea99ec4c2fa55fd755ea6ae73195bcf834b91d5616130a7db3b9695e23516f50dd0f7f4b56c6696adecf4bc99e65b1a90bfa16f1e1e4908c594bde3cc3e471125c23ec15fb94a212d8bc46cd29655d5297d4a5a94ca6e290f6798c0deeed2c7064dd4d6f1375606f4bbf05fa303ca724f6768a0fb0fd4a5d9946f514ca5f88a5d284e54b5f7892a9a5d8672f496d9a06ea37aaca56968e30d9a132daa6f523a560953255cb67e73e084d79aad9de5e2fb8eea99e23e29f23bd56f7f76ce3b89ce13356d8fea6232973eea8450f1e6b56ccff93ef7e97fbe0cf894b2339ce5b6fecb94a07d69747916d4e09532db33d2a996ede2f14ba57cbf6feb7cee1b31a9edb11acdde8f95c5a5f14bbf2d4715fd62df555)
(br 166
(br 172
(pk 6 30 0x1145b98be1bbce32a501374aa6ab7a8ce56ca3751bb6493b6bc8fd33a962f2b1d2e16e39739f05b3a4baab3834a6462c71613e48b6af)
(br 139
(pk 7 19 0x1f5b6b6125b6fbad9eb3e088b27fd2cf4d84c044b7eb863f48a9436cfcd9eafe91d789689459a6f8e492d3cffadb4aeb6fbb8e2dfa42672977646cc5bf104c23e4971c582983e4626eac7f147abfb660db978bcee3bee5a1fd5bb3233944acf7cadec371053898dadec34124914447e0be3b3c13fbbcc4d96e7e13ca5d9)
(pk 9 32 0x3ee23a5598ba55097cc3b17cb31308a7ceef3badc7016da087f12e1adbaab728fbae488f88cc9dd9b09443e6f3af73ea287aff44695daf4d8fe84f11dcd969db3b1092ef3ebc92e22f3993e2fdc71553cf6c73a6e725cd79f8845cab59d63b0855f7a4dfdde84f51f49d83e02557f41b72bbdc5e7b32cec72cdde82912eb0ad607915c48c9795d6cdbe3ad097a55bb782df995fdca2f92539d4b10876f3a4ee38bf869f1b81f7334af484c5f66c9ad56ceb375b3b1086deadd6dba96623afebcefba671184ab6c8a53faa53eb36b4429b17d63b9a72d98978f67621455b7a5e708d4aee2d1bb8e132bdd55bd65b62c055f9888bf2e9b6bd9b10ad2bd6f013bbce13594fbd39e1b69b427f8bce05f9bf9d28fdeab5a96e49d42c8a4679810894aaa1b95eeaa7dc74901767ea4ff9ca72ccb6b41da7c26645afbcae395998e5995f358af9b8f4cfdacb3198fa3)))
(br 117
(pk 5 14 0xa594a83e356632dade4749cbbbc9211ad17deaeb)
(br 113
(pk 5 19 0x8eb4b6a5b7c3708fcb9cb37ca1283ff28ec927579c2682cf51ae6199f)
(br 123
(pk 6 18 0x394459ba5936e4beef53919be532eb27ed6668e5165e2afee55e0675e11f0a6774f88bd4e2b2cdad8930f20968ec9313)
(br 101
(pk 7 25 0x470ede6b2b582a5b3fa8e973e9ceb5c717876f34daccf17ee7b88ef324bee1bf9047a55a42eb23c5f2db75e28557cfa215a04568eca538bad6623f33c6f76bdbe17fe51c48e2f6159abe7d5efea79a3e54f372df9e2cec8ee5820476970ccd47bfa0e9cbe22ffb92436473e8dd217557e82f5128b37f536cd91d2714264afe7296de9f)
(pk 9 31 0x72a282295c25d3943efea455f12bdcdc4c3b78b78b12b7c363962a55c7a502dc7f28b4a916947fe23746e72d58729fd2f78adafd52c5884834f70953386bee672b9166349927eeab257a57a50f0cd1646e3bcc3b5a12bad6bc3771c5bcecf4a8449b2ccceab7f57e5f1ba375669505ad867c32ccae61b1aac5eb9a39730e5b98b256ac8e1dbcc2648bb91e3585fd571c5be2cfc3395bcba3f8212a7c1baa916f94e0f9df2b886e6fe86dc730d1cba12a1d4a6eade2de775057ad52c2f454adcd6f29c5fa81308ad63f55dfbd5af79876b79aa13c8b1e822fb948ef381dbcd6d6ed8b9cabbd56937aa0b6e7ca552c07b886f948e43df423e16cd9cbe93186e6fe798d63ce97925b083e55aa95fccd07ca724f11595a11b941fb32977c45fb98c2b86d64262f5fa961bb8fe222b8704119f60bd2ea8fd53df72dbc426ced64e21b1fd2ba94f72a2d0fbc9529baf39deaceacdbaaf484d64235b17c7ddc64dbe1b92795625f51ea820dd5f5b3baf2bdd4f41428be1b38bd56795684de7677af00f7886b319c5e73ee1bc3f94362fa544dd284cb1d1de959cf1baa57381acad2cb70f03ccd5adaf4aef37286e9343bc5f79f2098cb6dfdb2976f97)))))))
(br 189
(br 77
(br 137
(pk 6 16 0x61390993afdb5f9ad7b0aac55f8b94b8fca9aad8577b45ac3e566c55099ed1ee53545bea7f51d6437)
(pk 9 35 0x76f8e7813849d2da44aa2ac3bc28f0904ed8fd23dafea576193dc7d2757e57ae785221955427bfa8eaf715edb854ba0fb36b45cc96d4ed2ac972a190caa8bc3b04f6bd2434aeb57ebdd2a354c3730ee7bbaf2fd884ab3fa57f61bfa3f43295d662339ab7b65d39d9b7b15e370f1db598d566c429f24ac74ae78b52fc77796cea1b876b98bc0c5521e32feb3c43da1da44e7352a6374aae7e729661ca86e73b6d7347591af3af686e78e7858b616750dd3eb7d4d9b04cab6c3364e7d733b21a5c7e030dc3fe38591c5e09a5b5d647d355733afa81a88fb52efa0fa150ed9b54d7e30da9af3368e8b67876ed1b9db7b9dbb617b3c4b5d686bf0b0df5533235f135e42739d4617db9acf28e5323bee90ecc617d2ebc465cbfaab8e63cf3ad8b1f06060caad2bbc442b7b92180c7e8f72a1eab924398d52dfdc167f00df7cf03b7f459783b018fe591fcf55d9058465b55df406b2b98ca392a4d26c7f24f5943c166406fbebb36296931666ad6723f5735fb94af43c065b6782d93cbccf753b464257e2f3d3732d7f476cdb5157cf66e7e8c0bed1fc6a9f5fd350edca78aa6b29566c377287621cf6dbd57313))
(br 84
(pk 9 27 0xf604fe22352c92b56a612bf0358af9e5d7abce72e384c465b5bea63576c1f2de3c75fb6df2cdc593c1f3af6825bc49221db156de1d96ce7351c9e2a5389757ec3097ab9acdaa83ee539cc9af035a2de9cf133c8f5a2df49d7c711b9a2dd9b97b4f53e9e2139e2339dca71a999b2a76f0369ca9cf8244ca9d2d867688c77852a678b667a6cc867ee3f99f9b0b56d0cd7e9ccf33fb406cded8062667ca9dbea4fb51cf2adfae6ddcc00c34eccbd6cd0f7f5e91f063b5aab4ba6749a54269fb20d55a12d72f153ed196dacb952e3b4495759aaaf73ee237b01b369124cb765c76d9ce57b945b54daad16fa8bdba1aae56784de7489d4cf55356f986e630ad5ccea247b2f35ee5d72e7cd0ca5dcad7f50225c04424353c35a55265b8f3364194eced4a5b76afd2a717ab4eeb53d3fae37)
(pk 8 26 0x599ba4186eab09b8ed39c9d4cdebb7c03e254e94d7dcd2a9f03ba9b36b2cf1d66726d3ebf27e577dc7f00ad2cf5c645e57ea962fa31e39ea569de9a9cfbd52b86eab8d527ecbb52ab99ec4676ae61bf1cb6161d457db37466ccbeed3b3c7f71c8654c07221bbd4037d3c4e75cd7e3543364276d46b5245a3dd2846fb84286579fd7d7550f295e9118d53dcf966b6cd80a4aa96b2cd5c5bc77553ea343cb6cd8b6542dcfb98bc5a2c76996e8640e1)))
(br 172
(pk 0 0 0x0)
(br 182
(br 63
(pk 8 27 0xd3a29ec096b23ecd35acd7e3b3354b4789395d7373cda8d7c5054a64f1d7824e3bc8b46e618b3b98975ad6030e666a0bd4eecd978b659f5a9c7709a7c1f6d8086b01edb9e0ca3c37e55cd4aab11a7d2729d9b1c5071ee0ed66cda969f758673356b124b6399672719a418f9b8274a20cfc1da96a7b23acbe572978e49dc9659e133d3af495b655726cb35b2ec7a8fa671de6b2e7d504d660413723f3cc8c71b59e77e8e59ff71bf9365b9f33d5e95c5b33e8c7264a328e944d64371db8f5304a0ca8f17a96fa50cb575865c45b5a3a91d4d054b17aa9533f65aa3b35bca3bf4a384f3fbaf3c4be108be6b22738d554a9b0dec5bea54ccfe51b9e3be7ad29fb413af9566b2dbcd826f32196dc795d7)
(br 77
(pk 9 30 0x11d58241dd5a9619d2a1bfa9fb6d073f33d66ecf16624138609eb6b28c0c132705e2c13063c59c1b2413f3d4821da96ab21859aae6244c59b686e13bc5ba2dcf9370dd47ae1686e25afc702e0abe5d3d8fc3ae1a97eaf33686e831274785973bf6789539735fb92fe570594ee4edf7095576bde657cddd511876ab49d3ee385a263c2679d905e9a9f95ca3cd99e66e8ce7d728cdb7e51baf0ca3f13acda36bbb0dba1ec599fafef5558fcdb7305b3d56fdae66d7a927ce967cd863f1e0c4d6f063beb6b8759ad74a2a5cfac7e259479d7aafd867383e2fdfba65b4becf947735e2dd1a2ae6cd67ad6fbaca7c6bd659b7e826e49f8af79b95653e131ff89e6cd86d7735e2cd7bc42c4ecd33baa5d268fe3c18e859cbaab2019af27766d735b4fb4e133747609e38b2da6ebac9aa30b0edc71b9d72bd4c3c44a0bce5a2d6d05723a990ce7613d9dd6b52ccfd74ae2f55)
(br 84
(pk 9 35 0x296e6f167a55f701a090e6e22c7ae6b67775e59ef517d04b4926ea7d5603a9d9937de51ee04ea7d6249537b4f8b70af285b535cc93c8c03c71b4a5557505bb3018b7b6cf11bef5375a3dd3fcd2a6b9a7dc76791eeaab7aa0bee23269c51ee9575e1075e384ade6d17909d4de295219c416db5732d1fc1349ecf4f9ba03a99d5c761b347b8a9ad9b52a4301b0f5a9c397d3664d4a80c77486e3e18b678b0adedf7a87b5a2432dab990d3ee3d980c7678b943b1b99d4182319edbb35b5355a94831ba0ce74d464a3dc9bd4c35ad75f2bd493130ed3e034ad91dc5b6d5296acd864d415f864b88539929281e03f124e7b37792497213672ce8769ad3f1416ccb6c24da45b98ef3eab8775358eeb5915d862312c2db6b3c861d968b46d01c9d87355a6f645add4a8cfe6dceccb352bd9531bb8e41b34321ce962d61355f9ec1939505b4ebb66da08575bceadd0dc4ac72a8670c3384ef501979530193173d1efd84ea67b2d2188ecdd682df7a8867a5074a19213d26c857ad4dd4ab609b3d4b6f35e1acb6cdadf359674b04ca9caf539629782d939cec3715590c5edf1ee95eaeb4aa96e4e508c3dcee5b4af24cd9c4b69569dd6f53753e37d7)
(pk 7 22 0x8f2965759ae67257aa6109c76be799f33afd3e8c91654d3dcdcd754da52d188c58dd11bb865aeaa1f96695e973e23ea6062a8bc4ae5f9ff70ef66b9baaab8b7a82c6e45a305e6df711eefba8f94c9eb2a12d463304bcaaa549cf4d4c5acbdc88d3eb652a7d274ddd52593535ad2bd9))))
(br 164
(pk 5 13 0xebe52d96c1259ef959f370184c398db2661128f0dd73)
(br 184
(pk 8 24 0x63768b794e71baf1a58fd01b7ca5848658d54f11e212b4796f83e715f80c36c7841101ca89776c9e18ee030231b68aa0f8430183eb26b2e879b45713715f2c352b96ac6a6db994b1b973598aa6a7b0ed85b6b4da29d66dd0eecf413ab3a6cc6c913a09ee81e1bad95ec2e0c1fc1d9b094eb61d8e9166b65560c09b3199ac25353a6db7f70a78a26c1eab3a974c18f63b617214e14c0f5b130ab9b94e9b3db8e98dcaa59565a1fa366a52ddcc6e559b31fc1b072e4dcfe9f5b69b19cd33bd2fb9d4d426cdac81bfa64d584dab98fe0366c1af6c3f73c4dba9647cce6cea677a438fa5fd17c22cd884d4fa033aae6dbfb9e9131ba3b33a5b168ed8316c6eb325065540611f136358845f7a4ea6df69a9b7730df8f53)
(br 159
(pk 0 0 0x0)
(br 174
(pk 6 23 0x4dd9cba9433ab252c971d3194e93927675f2244d9edc752c949ca78a92e3a4c1a4d0f21e77b226c96131ed0c7be51ca0d4f61)
(pk 9 30 0x9b9e916d5ae6cd25eb247b70603e4a75f2a6d0f219830574909b921ec07d4d4a139bad9373acc99a953ab0d2f9d1d7568316c98cd14b537b55a54833aa4e4e16c9b33533d4d263b125a98e264e1364ae84fb5644b5fa7d159d9a9534fa5dc46a8e3e2f93a8e3ea769ed9b952a6e7619e3ca4aef9cb8408f6bc439b7ce202134fa2990fab465148a04af3aa7db6130db9449141b04bbb944b33c4ea6c20d6e593872b65a122d8ae4a786c2cfdb1c584732a625ac90dd61dd58cd6325c6df34f625cbc911d11d3fb967c474ee92da08c4bad12dda3bb6cdc3ba9893272bc26c226f95c96ed9854f3b661e36633537cabe13cddcd1c4732cefc33a4a54c241e19257b18e5ea35522df57d8612f64a663822cd9aeb674ee12e1cce2e3a325bb33c64ed33d4df709c501fbc9d63380f92883538a86b14c831b464d59e5a4343daf0d75654c7684f53019c4eb66c56fbe4eabf55c9d263b5c4c6355e2db3aa44eeab07d0537618e32e5d2595673d2b0aa8394d51cafdbfa1cde0db6cc2b8362331f69cb2704b34d54ab99ed6ceb59d5b3a92a4e9e02bc548ad94a624275fae638bda9e0795349c9642ae429967be3d9c529876c69357c63c2a7)))))))))))),
(br 140
(br 157
(pk 8 29 0x3b87616f18b4a83b33a7b71096166cf57ea77ec1f614d66304eddf86255dd74ef9b853334b78918ce283dd9bbe5a982dc68a3f9fa28afd33a6eb5b36b781cc62f9f6a6234f84c2dc604028614f535bdba7785aecdd85abb634714e662d571cf4040eafb7f94bc77f47a7824ee15d4f61bce9f0981cf4eafe94e434a9ba0ec09f829dde0f84ec2cdb8e7da21adc9248cc1df1835691c7e071fa4317)
(br 163
(pk 9 27 0x1fd1b2c8ab466e396b169bf286d2aa794e470efdd97fd6e553d15450d8ff8c7a6caece3e38bba223124161ad3a9eb44ad92cada58b61e43df772b4eb2663d66c929f67b8e5d1fa2f90cea070fdcb1729e0bf9dbebf0cd740e1ba310d0f49d4f11beea3192d380d3e07590a6e4adcae6e8f47ca1d4e5aab52a1b4d7de42aba0e84e09d2a5d0de745a1f2881df97b11b94e396a557ea32e86c0f07e6e28c3f776b786d762ee28bb8794ee3cae659972b88ccd5185e9651077de0786c2717d46232edd6e5418b34b47376a622957a2cf63eb55fd7edd43f51c266eda953171de5d91d2b85cfd1614eeaba296ea1703d193a6e9466608ad12778e28a3b85e57439f94e54c66fbb37e92571b05d1c771649eabbbd4efda157e1b335866ef8c8307c271fa9ef3759bb7139c3b72a8a28cf8e4aedd57c2567)
(br 166
(br 172
(pk 5 16 0x146cd95b4b0d88c9b0681e030981cb6169b85333527)
(br 176
(pk 6 22 0x31ceb9298dbb5d3741abb5aafb8a588d745c07021bab3d1228a652e5431d4e0699bb2b4065b135d7de9389f5dabc455d8b15fc7)
(br 206
(pk 7 30 0x3bbc5fa1cf659d2ae39e857618f6e23b9e75a7a1679c4eec0ea23c8ec5abf659ec27674ee1318e1b5d0767e826e3dac7518e93ad61b09d867b0b0231f760d17dfd3d011fceea2b21cdd509923e2f266884af4559d7de8d4e16c9d44298fdc23ee39ad61306acd2c518ef94b5cdc66bbd063bb74bb)
(pk 9 34 0x5a00c5c031306826b6fba4e85076af3ee9b494bfc2a71340307f292787853a47c3b633649c4039516e533c46c5b7b23dcb5f70b84caf038999c5acbf32cbccce65da963bd84256d64ea9f16d149c4629c4c04a5904f172967f14e13253f758d2c9006ef5a17296ee4e95e9f0998e26c583b69d3ca5dfa457a961693b3a4d88ce50d9df9d4284e5d7a46730d9dfba324fa6a13f7a6769dfd456749d1fa85293bc6e2a090ddf864b192794c4cf7ec3617284e637a53989b456545dfd9e9a58ec938c969d2cb5acc6297d5177288e1e5db7f06e9edc40585bb05d6a4e69cc716f9a96a719cc5b592e560c2da5ad735853394b6ae0ec9385bbc6383be5dd8538ed4569de266ee6b0a62d77f99de2e60c92b1877dd98c270b96b961fc70610315fde3b7ecc3a59ba1656483a28afbf3c487ad177dc0be3a97338b597e6a707667338f2fe2d5f89093f1e1eb2fb81cc3251185b1b3a77d5c298e6076a704e9699d575649c7f94bf85317c5a22a9dc654538d927513aad7de31f2836b39762341857bee2e98e8a8ef9d33cfd32e54f4d2d27538ce6ac90a6ab86c836683677ad3c6fccd38eaf3cd066ed750f1cbe7842997737))))
(pk 9 26 0x710bb631dc1f76a26180b2e963ba900aceaf8b709863617a2ef8dd430fc0f192a22594e5b31967bf05c0596a598c66527e87e5fd2c4e16717658ee04b5ce3aeca4edd85e13abe7102f76619673c7a8ab603c4ad2d7c79382f648175af60975376b385a5ecea29d45a24b2ee232ce3df157e6e2da327b90cc6928677542eeb51abe12ba0866e75a6ee3daceace8bd07de05ad454f81d9e2f8cc2e5d809b254bebef2cbd968346abc55f6182ed79652cb5e2706b580b194b4185f9b00a96b394b712c8be531e6894b094700e5f4f28c0e5d9c5157e7b03d270b0ba6e1b71cc6a41e3441f2ce22166d467a03812932d6c5d331773e45291711689481cb6215902f02b3ace78d99e8a59c7ffb85e7dd447f4f70766c0457c557cfa171986c5843c705c5b61924460d57d4f19822c617675e977f16e3a1e5d8bb52d5f3db2b6571e7453d974f54bcb08cbb7714bb2b43b2ce3b8980e8659e38bf5157c06073ab8eee211e5465aab8b87135544f6bf2d55dd6e384c3b65a1c86070218d767b7ec7d5a240d7460d076b425c70152f760998d3e17f0d9dd4f24a671988d3723bbd6b5b3fe5))))
(br 164
(br 157
(pk 8 24 0x3d92e51d707aefc35a21893deb8e21d12dd71eb68ebd78735c09448b6f6ebd9de4351d38433370d24518b3682de83a4ec45b014725f08f40f1ec977d2edc7098b60e5112886045f5f82dd6bfa3624bae9f70c4e5d9dcbabdde67ab426073a8be0be272ed180f2549fbcbf25d6a8cfc3daf9d5b79451bad8a54dd210c52a9bf7815ede956feb934e3a33ae9e331f91d2e0ddd8ef3bf0d88ec1ec9a938fda709d3a7579f28e577bd18aeb7da77ef5cdd0ee963d3752aa30185)
(br 172
(pk 9 29 0x739488a2c469536ade0f9a8496c73d11ddaf0e123f7c8daddf289b5d9ca667721c862a0f82d2b99a41d3ce7257df479341c632e04e7ca0fcd26867de4a2af934e75a0f148186ee5c9adf453d0784d0a5dafdc70b9338c3362772d2edc761afd1e4b52c51e524deb5fd4f0cf24f119319b177607dce2128ace2899a9376926b8ce54258681c1253e54666187ea935e575bdbe66cf4a41c7fdd9ce350cc93976ef5cdd8910f280e52b3819eef3d241a6bf96711adeab99a9502b83a192ee75b8a8dde1934a32edf1fb4e41d2c775fa4a41a4e8f4aed384a9e030392f9eda12ef64da719adedd924427397e11a21383e6b891ec552d682617f607e0e120f94934e39712c1f9638c27a5ad542a5d252ce1207a4e53c277ec252742c51f9c795dbe61c7a1c3324c5a8c267a8adf29dd8439eb2d9bd755c92fead52cec212e3a162a330737649f1c0c971ead1b0d64cf5aea784a4922a3ea2c98b2ce65eecda71d1827621f898138fb442fe3ee179dc745093a84c442521f5cf4da6632cdb1522af5576ec7ee3a4a330728cbf849bd455aab54b36fec03d180f966d12dc72d5d85b4596066b8a20f46cb71dbb53ca6587eb5ce7924d4b3d109cedd)
(br 178
(br 137
(pk 6 26 0x1475c4df29386d2b9d54f3ebeeb781c9b67976057778f23fa5faf8e016b8b38eee21a48afb37c4029775c292ef46bd124ade6d01d7836422ec761efedaf4b)
(br 77
(br 235
(pk 7 26 0x3fa7a2d9749c97775bc97cf676d78fd3bfc5570b45fdccff300fef750ee2c7665987952a4bbb90693997e74b297c70d68bbccc2658e0e2aea396bb09d07c49ef63f435cbbcec28f6d1e2273d612e99a955fd180ec9e4317de728ddcf514ea19f9eec6d439747909d2a437ec26f31fdc74bb76a435567)
(pk 9 28 0x729caf6f93bfad9e851e2216ec597675f7be483209e2765ca70c2303bb87be5294282f0dc750f7dd254b073e38a3538641a6ea7b95c73bbf67beb16ebf9af2ef329e532a03d2fe285213f2c6a92f844e1af86b6ef2e952e342c9c5ad4fc318e1d8ce3c1e52e9d428763f44ed1ac8f94a3e1c7b55fcea854cd2943b0d0a5d61368d5bf513d9750e8f094f486f3d75fbfa5d9f56f35f3cd54b0d6210ec2c6d7705eec4d2b9e7678a654d544ee5d94b09e8c1666a3dd9cee93ad369d79614b3666c21cca33747bc486b5cb91595c674ceebb8c49f9b38dae15e577b51439ca271afbb61f5b0a4e7529ef28c666ab8319dbfa13a2eb927a88846a9aa14ba1ab9eb38b66788533230cfc5c74a90dbb33a272ea79069399d19b8e3f5bb16e48137a851b65d2720e961dd6c85972edc7b58b63349288387b1666afcba6ede96cda65caf79459e8f2d4ae7742afcbaeff4609416b4f1cb218ee80e7545a23d13b7ee3b3de3de2ecc3e5a304d963cd2cb796eef5c0bb869ba30aeba50a93adda142631df74b83e451392edae38f2bf521a83c6aace015))
(br 102
(pk 8 24 0x21b5ecec2735d72ec3af28f45d3df2eb8f5f4ee4f721cb3fa7e8424359ccbb78773d9af2887362dd5dc75184c42fd81efba2a04f3e9e9dcb39aeb6a3e6bcaab9982732f5e5452da35c26865277020ce5747b99ac335429766d10aae60c0596e3f884dcae4aeee31db24bf939affb55caf0bfca1fd48f5af9fbb0fe7ecd7d1e7a8a29aa545fa951eb945aef67781fe249c99f94eed74579f2cbf28d9deb97659c21776ed6f66c04e6f8bd163b8eebf51a914999a8fe02e3b763b)
(pk 8 28 0x26d9b1fd2ba55ae2df7136eeefef336af777f69d2b9afbe75a2e684dbdf3613cd745de316cf77e1e44e19cf33ce970a26f5e61f8859c971f2e0b1d9afc7085aebf2ff943b520f45eb96f2416ca52ad771ed67062d245a490b66d1e5d67a54b399adf28eb94548f64e94df8f65af1479061d2492cebf289672d4ea96271b4f613c2999760a4f74f1aa8f2ed3abf25d9a07a570cd247f2ddd85ab63514dfa6fa734fae55d2fe9724a5a48d7d392667048fd2c3b4dfdcd7efeea8939279aa9fcaf3b5e216ec056f6b927cccee572ef2c2d35fc429b07a157e66ddc43ced09e1e9984995d6aaef63d97c93ca9cb966beec08d362d575d8cb16cf19fdcf172b765d131d4764ab2d48bb6def))))
(br 77
(br 182
(pk 7 27 0x7e9d5afe134389613b64bd3370ec9b272ede61d84c663f7dd7e73a4af4cd81c2641b5dd6ee3af5e13cd72697c5a33b8e16bd936d63d679d4426bd117db24bb51c786bc9341f961feae24e6e0f8fc07938901c266a7d519d7765166c8613451ef5df75fb8e3310a902d6b129bb07b0c4d5b1ae6c61e7a917626ba177371fde66a433d30d6ad6136d35d67)
(pk 9 32 0x10e0786655c5c7876e309afd02617af9b38e5f059d70f4f3b9344781ee3bbf925876c91773d68672537a4268aa23f4f7d6e33aa6f2e06a4c2616bb10f1e5ad7dd9ae6bbd03c1cd724a9397f328986a7976a32481cfdb42f1f3f80de6259f50e3f05bd8f7dc935d84abe21c94939b9065ae4e49d3cee49eb867454120e1dbadc6bfcb0d538f45672912753d7f46354f6b5bf65a13a2dfbeb3681fddbcccbd733a860b29511aa464184dc7092ce7194cb9f2e3876cf0d6a3093aa89673fa59b24eb7ad74278b576511d8fe0c8405c3ad2ebc4eaa39e57c1c438b66cd43b67a880f09e215fd18b4078b4d079d72f927a5803debc5c75a71e88b6be3f52e5c49dc7219ea4b0e94d4b17d154f3ab5f760b5103b76d71aae3bb94466da3d59c5aa865f85838aff58fe5c2f8ec16eba5934d717c0f05eee4f966c95d2519e57e5d3da924aa2c29bb3a7b2689da783e9394f160703e3e57))
(pk 9 27 0x978f49d9e078d72cb38ee658ed6c337c735871adc9248342cf2bf78fa43f1d76133bfcc5b4aea4a23d3efdf4619c7ef335e6bbd1aa67a8f9c7afa4d3be58cfcbdd8ef9b0fe3b3cd671279e71604d72d8df179605d1bf6217a123d59de653338039f57167e38b677d1b76ab8baeb1e41a35563e591ee047b4f71dbc983b586a2d5720d2553cef5b65934793063f79c796b269a8fea32d8768f67aae2d816d070a3fbd71f937fb9fb8f293352cc349bbc7e9349241badc63332c4a4a59ceba580fa7b7c6d5d2a7a9369fb3d4f2ced726df70b1e9b49d7dcf72bb8e0730efc59d2ba483a77933a4b14f67446ab906eb1fb5c0f6ed2e121d84d3b2601f2dae1daaecd9b7bc6d2d211e87f3d162377aafedfa59f755cb6878769766dc70124f678f6dadd8854a19de1329938e0dde291d8ce0fe4dae008762179c9927bd3a9aec33a977bc0e77ad802f40e9212cd535fddf4b1ce216bf8090c25b4efdd92e6d523bacf3dc4941e25c1e7e6d53ccb95c97336ecddf7f88bfa265b5de6d7f3a924befd84dc7268257a25395d49974f55d9b2ff762132c48474b28bbd67eac5)))))
(br 172
(br 215
(br 125
(pk 8 29 0x4c070709cb19aa602cdeb90f2bad50fc04c4fae3aec878f05d1825030fe4ca32a7969a4383c1f1c7a9a4d4b059980a8c6188b5046f759528484ab4a51e77a2d2412d5326a9602c7d69ef282d4617f52cbb198483e024d4bface16f9461dd5bcfab2495aa53f8cbd77ee28d762e3aa616d3ad55ee15c2406e51fcb5c4a983ee50b51fa9466a491faced4b1774a2d55288c78b43ebba132944a2dd39f20f38b7dea034fff4d75285)
(pk 9 26 0x495c7010e6a54d9ce0d0f12c0f24aecb48329d26257fd9263986cbb5aa5a53d8cc4e3c616aec2761a1c663f10acae4d27596419c587c652624544575f45c72d80967369472c24e26a0e1998a1e33f282cb610dfba7069ac8303f298961b93e505d25630392b99a4e64f8742c7887e32ec1252623f2d9ebc62d92c49c7cbf2807e5e38b4935b1fb8f29887bc8bb728ce0380f15330cdc747c3d36394e5c324cfd31873428b61f8c8c1b7189b1e12626480f8fc226acb09dfb1fb6aa532d54d4d632433a6e25b0c8f71e4a5293d4c29860e4d1ee5da535903b790cecd048a9b0ccd5a12186cd24f54d26b408a7c99c198b8f941a9d7d5a49218a70fad516813171c4df517c63cb9b21509dd4130a2e9504edd592ced70c617358090cc6b70daf6bf9476a9fb3f52735d6abf6a985dc4c3c2df1269de519a4183ec4857d426e18fccd49deadf5913527d7a9ca798ccd54d277a8ce0159c1fcba3e15e8b2b45a2edf0a712f949d6a84e3f52a8526b95be54dcb15165dd0e62583eba4c353a4ee520c9785639618a74a2f93883ae351827fa16023f9eb2f5c9a93b08c7954d2c498cd685b08be1294f169fa6e8771f283fe53742bb88fdb54a9bab3823fd6f94a950ae7))
(br 205
(br 161
(pk 7 20 0x719c6c50c273bd18cd2ebf463ca67c3c299ae0919ac54f71e183e93934c74b01daebb3946c7f0230ebf4aea98cd6a9de54b39ae5f84a16333bcaa148366d570ae4d52dcae70e3c366d2b98c9aa34a86dafcf72b68af43cbb53cf52b90629e96e55dd2141ee32fd4fe38b39fd531894e9ba142b84b18e36212d798c5e50f01d7615d5360aa7b83b0fbb)
(br 112
(pk 7 22 0x5a5ce50b05b887e5af53149cb9ea62eaf45a2703f57168efcae738f2a5d3edf4284e52c87862182e979e3dd1b169089ae710c3599a0fa4a87f1c0ef53a9df365bce759cc319ca89af54a9fa07edfa1dcad7f751202bd173a967566c8acb91eb3a1ca5e192a93918c72b827711fb53)
(pk 9 30 0x971228b1fa61b34e59716cab3cb39b4dd01fdd99b430d8484c925d81fb219d18227e92bca99eea04eec1c272ce0584a5c44cf4d9f39b38a8cd4b75c2ee9fea6781886dd870d72d3510a880f2a85115f9447f37f5f94dda49d427153114a9fa53fd40eace6ec3f1c212d770a3ae1b6f9dcdd36aeebe4b54eafb949ae725d86134b115ca875aa634aec47131906c36f8b5c731e500fe5112971516c3a165c62319fa7843cf52ade9f2cedf19a1534222ccffe8fe776f8874a72882a52ebd0e1319a1564eaa29f2cf9b10d7638eb50e851990816b495d8d19c7134fdba31071b5465a36296a993fca2ed67976bde710a8c0ea79fa52fd461d3c3355fae235943daf4b8cd53951c7bf7c96abedf2ed0e9316f2b9c0f96cb78e32f14160975cea771138e4247cae3dd1fcdca594bd749ace4ae93cc3f38ee974ae9371e948721c29b0f8e95ce3530e2b7eb83866a3ea68a4b92c2661a2a0ee3914ce54df1c75fd47a8b4af460cddcb65fd4d4b038ef0aa4c9a51f9c620fe5ddbd)))
(br 210
(pk 9 32 0x22a6333a4e32520c1dae19d7e5a9b9c1a1e330cc5dad7acb826d3576d927eabe7a96e6ccbab84f2a146d4a8c97ca8d0a7109522ec5a170995e4c5295d2e635392ecd24c1f728b39f98c5383b9c19c921640553674294e6696c0e0399b15623101d8f792fcb4a714c71c55cace93894e8f716e4cb40be32ece22329ca65721dc620f94cc5def263a7895c86c6a7c786263a3ca718bd4274a67064194e9345452e52ce17aba9e9bf19764b03f4d25e570ae5a121fd5d0abb35cb59a0f75c7963c66a91345311d4c4ae62438b019c5142baae4de33347a0759c1f1892c57897a88753d4c1fbd7a9ddbee519c3cc65f848077a973b9faec494a76b88935682254de826572d12c2501c7895a9c28c600f3385a2a48f939a7ea6a7719c62995766985e8264c127e825761ddea9534e3e56f9c6879765fc9934c65a8f3f3950647a56146363965f99a5ff1a4a4183a0a6aba9de753c87e50ae6353bb)
(br 124
(pk 0 0 0x0)
(br 161
(pk 7 21 0x12b8af2fc6cc73e6681d530b26daf10853951ce2b8c706c487ee1310bf14caf335c9cf5198cc463857dd9bb95c12d5339c638530aed7dd84ee243e1a9e045749a77ba8b863f4abf875271c4173e0eb3c09d888ab24f753a310af6a8276304e2e0f849358696a7)
(br 203
(pk 7 34 0x738cd5f8f916176c97ee99a65d2a158a89641d2c176427687b8c39bd5255fe1827d794b214397e7e91552cfc22a7f4b6143890d8cd52ed50cd09a5a2a171099209dc2ddbe52720ccd38309318fce34b43d4c952ff3cdd0ba890d154a13c781619d2f0c7f4f2a6950aecb1f95366b8dcea7)
(pk 9 32 0x11e31f54c8565dcea35bc4d13a31d4efc1f2d5a5b086d5f7a8cddf7a07d880bb5e961386d74a4e8558aff0c0947f431723ab2a99074b248a5cbbd249a2d74cee380d263326cb6ddad136dd8ac96f85d26f9a5e1866270d89dbf37753162d4b814c4e8f6b8fe96490e6628a93fbb2cfaf19a13b874b2a62e52cfcb66ed676f9093795c334998d2b9baa310c5d5309d4b611eef9fa0e2cda5a3d7e241622b862e0bcaed38fcb74f2fc87b8cc618f1e0993dd84e35d3a1cd2716d9029adc2df1fd2c31cbaa606218b85a1fb541fc998e5702f0c1f71925642eb552b89d5b5fb117edf1f95366eec1c8f26a974f09ab5cf962978e953182dd707c59c1fcd9c7a984c879fa54d7122259350b3d79f2c2d8b3d1984e7b95754c970325d6cab99a6ca9cf8e32bc4426effc90c726e9cdf5aade51eb2632d8cd251f80c263fa6704a483eec277a86c7bad70b8035b2e6e9ae6eefd6703f9600d6b2d0f7196c6692957383a47399aafa78e0dbcb5c2c1a5b69d1516abc271fabf43d2af50e69331c9cd771c0e49caede42e9709c36f509619c7a78a70ea72ee8c73153ce0dbc896a99834951e95f9401d379467)))))))
(br 176
(br 151
(pk 9 27 0x2cc5de0d7b198ba5d0a81e2ed95a0bd1946eac21768d48b61e369752e754fa8dab3c0bd177ace038cdc76e82d675c5d1ed65762ea9cb3bc9abf407b5fdde9acdd1190602b26a3371a1ee3908f2d70854a5cfd08af1f1dd520c669f4b97693a4b3afcdd26b2c0f0e778fdae6a62876581f922e90eef7b458f02ecb18c9a92013db0dbe63ef29ee20d43a5ccb52bb0a69ea54bb8e1b9f311ed4aa782e7f374fa022be8871a2b3bf653cdd03f3cda313cea2634fa301c0ca7b3663438365328c0f75a1c87d71b1ec921743b2d6f190eef8f433928703ca5d5779deb3b2dd6075188d3e1985925cd66cb382eef7d01ac9dfc738f86518382f2e4be78b3cf9c70ccf26a7b389671fb0e3d9c59b5f9e771d1575482503d841b97c679c6d8a5a0f2078e7a5c752bbe516ce50bb2d7404664fb1176b4b2e2316d1680576fd94ecf4fc50f27b09d1617388cc06ba1b52350153d153edf0b9481f3665947e7528fe1b1c4a5b59b515bfaa51b2cb4ebef1231f8ab38133e332ebad29b3d96523f0e735808fa54f5abdc0e5d9d514a78e176232196c42b26a075fa6d5bd9b07bbdba3b)
(br 163
(br 119
(pk 7 23 0x274baf4ad59f7ddcd512d98f1a4c3120e7d1e1cfbca589025627e99c161dd4cdda963c9ed643b03fac4fac81fae8f0a68785c39aa641cdc4352c5d1fbe4afeb090e621fdcc65c3d435a633e87a8c6bbda1bb3ac876177dc06755f9bbf48483e79c24be094d3ad2fe3f4babf2749ab262f49f8f3925534f93442770ecbe1e5d42eb79742e2968eb2f9d688867b2ebb)
(br 116
(pk 6 29 0x174aa666f8cf6c35dd1f8730d84b8e129360fc996769d64063f4dd2da7c2bbbfb3cd772974f6b215ddfea654d3f2a08a968f2ef762293f4b22eb94edeadee3acbbf90c252b453a77)
(br 182
(pk 8 25 0xddcf969373748f72f2bf44d9f4ab3a119087601dc7625a23dd9ae95023e3cdd69ba19d185c3b0b0cf6a9afe624d0dc9f8ca32c99a2969bb754aa8b5d3749d06377c69bf24a271e558633268843b20d530e6a3ea9c77ee86bae5aa231c9af6cea4a079ba2ce2ea38f35fce232681d1135f3dfd10afd3380ecfe3eec1edeeedfd59c063db75f72df14366ece386b4301f582cdd1d8f569c77596d10b826877e724f07d1aec0e7c711b3aeb49d35b957e3f0ce31d3f4b)
(pk 8 31 0xbb17746a27b22dbc46932d90fb2d79a84666cd9ba213ce2ecb796f4f88c9fcfd7351c54f0d935fb7f68fce9acb618baf5d4f4552711a4f8d1e11999baf438bad26a9eb853478cd65af10a13c9acdc50788af43b9d53583df701ac766e8c7603ef49a75a694e8f61a2be749f18571e8d9d6f608d8e6a494cecd9dc9f8a27d766b108cc3b3745947e909f6ecbb4dc2bbac4fd1a9e4e8fd3f07b360f86cb3f9c0efa5a7019bb0a9462435c1ef533b9a31dbca2aa99aa1567a3c3b35d0f9f9505b7a3b21858cdbb69c06b43a8ec18bfa15c2347ce5d09a338c580e867b108e20f9a90d535a2d3be6d2a2e514fbaaa9b3c2cee752ce6eb5c8375b769509a582c52ec9d6bb54d0f22eb82f8c361da88373e0b174e9dcead38b40c077537aeb2edfb513bace6e8cc0fc7))))
(br 166
(br 124
(pk 9 21 0x2b98dfbe40e49ef38f7fb0e2eeda2cf6a8f7c7374618ec2508a5d68a4cedfd1823af6b8b4c50ab3a172685705cfc92df95ecb2977f89afe2926df9fa7ecfb9ba7765afc760ecbbaf14eb86b22a49b24fd1341c93dc73c568873cce89d77bb8074ef9c77f9108ee38eba5c93ff607d48d50af4ebe44267bbe59c77d3bd6eec5d18f2ccf1aa92b2de314175a08f4ec17e39d69b80e7ed7f4fc390ea47b2d75f785a8b256d09aeb0bf38fe8cddbac2dc72d0d8c663a2a4d8c1c7a6e53e901fcb13ac67b046230ee4801543a6c4db3bde52171eebb768777884da52a34dbac2211a28b2d3e85d641e03c7759eb38371d3060ec41e4be17face267eeca29b377143102b39e2ddcb82e62e9d97442a37ddb43c67d46f5675c519fc392e1dacad04549bb2d45e38633eddacb3c0754a4b8e5afb85fbc3ed127e8d9e710b934d7dd842a3c7288ec1ed5e5)
(pk 8 30 0x6b9caa4420311b764fc387608ad14fdfc718ea306ac87794b177019f239ad520573c29dda8f1c9243d9ea24d5aa99c936452d48c7d700c3b43e3c518ee9b0692493c8c1e47ad4180544431e4e98bf63f5e91795fab79e8930f00dae5a22d3a7ca78ee48b48c63cdca583b63965b7dca5893d2e7c0f3748f9b968b0760bcc7e7949b544a2ee1fe583b9551b920e1ddcb3e93809886d2a7b4787631cb3968b8ef43f1d748577ec1d0d91f449a523f5d6078fd9d11b2d2c972876a585efc47ad2fca70bb95bb2e92796935c7a6eeb494b6f4ea6ed2afab2479469667f2bc72c7b15c39a9f9ada74db5eba42e1d2b2cb3d934bf8abbfbac7e5d3b88c4d70f7833c4fd6ecaf0791f0e23cf65398c7fe2dd8c769c2c2e57b123d0e43c53e390f0f41e29a997))
(br 178
(pk 9 31 0xbb9f16d5e0e723e783177c7739833f186b1c463bee1beb6b9ca774558ee6aec830171ccb8707b4e6bb20d4f3061cc04a77dd01539ae3f41501e6736f25b074ff548a8a60da48c947a1e17657a1a4e6fe777a565a77dd3ef1290edc751e878e571c0e6ea4bc4830ecbb7065a32424cfadb19d6460efd5e345447c9008877d6775db8e9f0592d39c1a4efb96c2ee7ca4b602e3c5407ef2b1c928f071925a234d81663072d118c91707beb5b47cb82d1d8c76ed060880b2628ee2e9719c36e6914eb754831e764d119ebaa47a716324ed4e106c7774173fe325e3c52cf43f8e29d38a42e0e6b876e3b7497f1c6fdaecf759ba1d30e08c1e527728cee5a5b67afc76490385caf8a998520f10c08a1a2f5a4e774f8761708f9273537071f80fb243a95d82307e6c7b66f8e5387e5dd0853a6bf895f272dd213b5129c7e9eebd80f872901c32795742e8ce6c907a4ed73830677b1fa26f3a0bfa5c7bf3e5bbc66b9cabb0ed462ed685cdd35cfd788d8f6e320c0f674bb8f35c57bb802a6a339b64a4e1b519c62e3b98ecf2d5195ef)
(br 115
(pk 8 23 0x518f18e773503df710c7726e306a9601f784a53c5c4e9e83492129ee83a8b9b3bc1d81d933f2ca203e4c22a79060d52c07a9fd65163213f2d34210165eec0785dde8f2e84ad7332d811779d73713b5f49c37c607a8876cb1671d142fa738d1e0bc3c17fb9269b05f2d6420e4d64348155b1e8d94ba23e53bd608c3b4e327c3819261121936bb05ebe49947fac1e22a5be357d1f3797)
(pk 9 32 0x170c9cb0db36354d4cb2eca77666f3c1759c330ec425b11b6b4e2949cf82fbca79ae10f29b1a6e7e3cb7652bb38feede44919c074dfaa318b28d7c35e9f3ecdb760259cc643350b13b664c9f9ac53e671fa6e93418c64949ad835d77274f24e5323047c6662ec5d9f9b52fe6acdabfde0181cda163f0d95e19cb6cd808cc771d9aa8b3c51ae85fdc3f29a7b4fd638d9e7d35659063f110ba7e1e5aaa796aa0e9601c589bdecd9ab5e3fce3d01d0d2625d5e750bcb2ce6d3ba5c427d32f76b1df75949aec5d8ecd73d231aebfb3fac2778c5cfdb7e9635fd774f2fd485d8b9b4b572ca497cf5d086c6b552e3541a3f0fe7b85dbca4d0f52e7cd705dc407f563de26bb0df73d1b5bec349df9eeb3c6a8fd4f13583c33cdc59d7fafe210db44c735fc51e362ec579ae02bbeb3dd20ca459e7c7e3beed9b3ada8bb679b577be297e4fa9788d5389ee9ab76294193acb9390e43f197769652678ecbb1c68743cf741d7c85eb8d9443604b1d9b6efbccf14e6d742ec2479761da5d4b453b9abc7))))))
(br 161
(pk 0 0 0x0)
(br 192
(br 116
(br 119
(pk 7 27 0xc7e4d54284ebf43b7cb672f8aafe0797477af8783b5cdcc180f5394b12669761cc66b963c3b85c27a5d2a4a4572abfd60903394ba5393ff73d9dcb41ea6da9ddcb150e2fd2a12b26a8706cf96b977626c1ab7d5dc917447c93b23f956c53b9ccf6b9ce5a03deadfe20699e3f9ced45c59879caee07530d50f7cacf3bafc6a97696078734de4c6ae5ed)
(br 105
(pk 8 29 0x2d07fc46c263342acebe56cec9ec5299fb8f2fd673b93a1bb4b6ec05358fd3765dbee5a5bcf1ef5d29953f1188d90ce70bb73dfb8f0d2514fd661a690f71d74a990b4b0dfa8e7874982754ec40f4a67b2ea4a9375b88c77c9f7ecf619e19ce9375d7c857583af904c3e61868136241be4e775bd97629efc04e9653a557f306bf719761cf0ff61b1fa5b1f71196845bb0444e97ad2dd61b39c398c72d9775314e7154d347b16a6c794b2ce2e52cb64ca9c3987be9b9746e9dc8e936abf8730da6e53a1d93cba3f6bf4a6193ee2f92d678a9b69c41a2e31b7d4a92a96d749e750b5075f11ed42211d7d3719b3d6426fba7cef263d32657c353e0408b559c436bfbe77611e3f463c557cc183fc452a4d6c3835a1f8e57c42bfb674fa1b31e196dc6713d91507b1e5)
(pk 8 20 0x1ca739ede2b1c868a1e245b583c13f5a3ae7584b68cf64f6b974456807977451ec61ede344e76ed9a0bb8a030790cfa04b5f1c6239e8b946390fc6773321e4cddbc404db0a27db6960d588348f13528d696af90aee3bfa9537d592ae8631e39e30e38f6d1295cedd0e75aee5a276969b8fde56f8b44867ea395ad7c5ad1f27da175ddd4c439d6a9c72b0cfb2652e13de97a9894e72c3d0ce519a4a73b6a1e5bca9f3350a6fe625390d8672b9cc3f50364ddadf8a8f6b5ca887a9714639ecc198b36455684a3c35ade669f41b53296e508a7d2a13478ccea62016df117)))
(br 124
(pk 9 33 0x129918e3f288c22728d65deb024c36ef9557232e927ebef0d8e23191dfb7c23f116f3ba1f9d7581ed675847ca13b2c2e4977d7c034c1eba1c2e461d84dd677d7ce38881fd4638f02776e543abe7384493dea430983cf3fae6d375c5e8ef4657d6700dca3b78aae3bd278e03b5fb4e39eaee1d9eadb20639ca1aabc554aed67b8e22b6b418769b3badbf863e748e563769ed150da9433bae4ae3a758d687b924dfa40ee8ac821e77bf5cc660dc90bbd287ad6c4ce9e8319e83e8c4d59ceff900bbdf7451abafee39b50ec3e53bce58781dc743bd2fb968ba2bf582b9d6b3bd859c0afcfd3bc71fad3dd368bae10786c48726f89e25d2689b7593a9bbefde8f0692565aecd3948bd61e46aacbac0e8a9a855f89acd2163cf99b8c5ec12baed05f3a9742285457dd37bc87d70d5f1cb09b966d4f80a2968575fa14ba66b9c1ed97def4bf63c906c75d7e5d26bc67d0a659fc42eb7f43f893fd3ab95963b9ebfbe91de2bacfe8d621b279cee3b3c45de50d1e74577d399e267f567119f4b7893de2f9ec2ef783f1c4902659aa2cf7addd8dda1dd6f4f1c0f724ef4d9ba6d7dc1a59cb09d5c77068c72480f073d29ad9a517b135c5583395ce2f53)
(br 108
(pk 8 25 0x67b1dd8274b26c06b5afd14feca607377d652fd56f2be6352dfb78ca90f0ec493e621addcdd03ba27a046bc98cc8fb2a5a2ad1694bb5a4e8f7a9880f799b089ec13ae6203da19b7ef767ab3bb61431ca69352c5c5a20c765159d2a2d1726b20e1e18e24f1510ec9a77ad311aafd8f287a53319830bc789d14c7b4a857119d4b69601853d249ef76758e7a44c137061fd3a2f8d75c0e8fb5a1e60c8311bacef1d85318c28f187a1dde67f29fd1dbd0534553e4798e8a1dbaec9fd453ad2f7753)
(br 100
(pk 8 22 0xd4d359bbfe91ec466fbbac3bef127af44da5114c01dad441abf564674654dae6d3eacb765133019de1e27c081c6a2203453bace316a95d735e2841b18f2a6639fb78cd64afdc3efaed56751374da43e8c628f60cb3fd189ba05ea5f8ede9bb2cee509219b454e7cc5c921adecd914ccc1eb9de06964a68a97fd62df7bf6afbb3a143b306fe809deb596d8f19ae6d67a1fb44d58e0362a60d1f5377bb44d12712a72a9317)
(pk 9 38 0x144cddbcb546d39ba35cc6b596d0aef938ef72baf8c4aeba2974795f9ba3550b4b23376e53e8d529dd9c5d474e77781bae07d4c7199ba58c4cf5c77a99ba0359c03e4f9e3dbf63542751bd41a031cc7aa299fdc2297931ef5b648781008eba8c8c39b9a4d7a860735d3e8555cb40649734040f7e88a07e50a597506356c87c6386b67674b6bf7df2c27d775e96d2c06ef03cce4ff68b7ebbbf92046c7bdfb3181c6efbc3cb76355fb29c2766cb4357d2c47b4b590393f2a6e9de5addbb53381c4449d8e5846bb537194b0194d4f2a6a5996c4b50e4371a4d831c4c56c768143bbd670eb96ed77a1d2518eeb49b3d4f4a7f7167330e63b0f75d0acb03aa6ed9ac7114b6feba8571d76886a673b8c3b32fc4c71529dde4d53dce73598308f80d26956fabe7121989267c7794c3596ac717077070132e2a669065b530a6af9de07e301e67106c185dc96f9c729953ce80fdb372fd43d93c0edd9ba027eddebf4964e62d759128f)))))
(br 151
(pk 7 21 0x5299a8ad09368ec1da185ac8f31751cf0b45d854a9393603e399b3121c382e2edb41c0edb442220138ea9805763b6e804221721b51bebba36b9854f1ef8cbbcb33ac25d06f36a526b8e03ec3621241aa6cb10bd80f2ee4fde013d27b17076060708a2b5c4c032e77ba7612bcd842df78f20f16c6d445d9b4481d0e09a32cecbe5)
(br 166
(br 124
(pk 8 26 0x1c46a9ee84f2a8cefeb4f1014bebc3cc280eb25afb84aa31da1c5d095fa950a5a871abbb0e58aba2ead0b335445f64f1aaef394484ede2ab8baef4dcb083274d7ef42a5cef6bd9318a877b0d7f18a6d6ed0ecb22f2b9c5d71d03b2eceedae62f37dc3b06bd21bbcbd74d85a89ca31dd97cd71aaa2b389b5736a8ca2b43db769b4965c8ae7112c9f4ea0d2481df74dcba1179a1d6a8beaba5dae26e79cedd1835648b3f1c2d358748f43b668fb5716b9cf69717)
(br 116
(pk 8 24 0x1681e391f1e8171ceae6ac815d4e6320d37c403f950e66cbf9e22e60c22a6cc1b8fe7647c5a4d72a550e0bcb494c733f2780f6afd99a6307c2bd10b5bc26e39e2f52fe92b92872eeb9ca15decee3b9cd71dcb140601eb62f287d943eec8a09b161ef35aa5a8310ae592cddf4ec6226d9714babf66b92175ac0d16c3d7e13b9426b32fe630ba5853a6d4b4d6d764f596bcba929dc9a87096e803152514f2a03f5dbb35e1d9638e93d694b60c8add18e5bc5c457a173c6559a16e7)
(pk 9 28 0x14b18ebcc50ec35fa5db25b1ebc44d9bd70feda9acb24265f292a217890606778ae3bddc53c57ecc1a1e419dfc1d0eabeecbf01ccdf3126bce71b19e490f3f19bdf9dc39ad66231419aee76ec1c080e79a55efdcefa31ceb42d65f9bbfa1c65ca84b94368abf7edd546b23b33a8a2c09c360442fdbee1216e6975654b3d6e831d9d9ac5c66d6f873d1674390f20ec85b5cb78389d5be2eec856b9ebf6cf08f98d759617a4ea163fa8bcdeca8ee2e0b84d935d9dafeabb76cf1925d61c381ac859e9dd14835a35e0309ca8d40aae0c74e89bbf2c80f5cb2b7761cf4a1386de6a26b81cd84593b8312d252d1b397e4e84e08eb86d93d744df76b5892ddbe56a69dfcd7126ceeddc66e54cd814956b0b0455702d36a7ddcd60389b2e9dc0d14eab24267ac822b4763e56f28abace2fdfc7)))
(br 163
(pk 8 30 0x71b5c4eeb969863987c858557e138575dd095bb38c5d466e8d7c318e9385c3a57e41b11079d09af42ff34b03fbe0ecd70fb88d78a93861bd53b126b8e139bb710185d671062d10cd4ef14e7970ec2edf495260303e5a1c7112c1e1b07b29d6762a5f7803d67ef594b8349a73aec53cdc21dad2625bbd6a934e75d02d681f5d77b8d4b08b2cef4d09d450e7b4df942597426e0f18eee93a4a09e751437de1d9dfca0ec3e77d2c5d17327c2897fd70f34b07c2e8551a74776e89)
(pk 9 26 0x19a0b61f976745b7725e9714a58e94381fef3bd4b0cf0c3b97f30e8d2caf2d874b8de7438766377b7f35d4b1ac4dc777cdc7490a5e762b9a877dc865df24ce8cb428c7a5c56f2f396cbb0ed366199630787143a52fe2c0798fd2d84f6210ec6afc86c5b2d65d9aea71e5570d906a787c3b070c607fbd4bd7938a5b5f0c2cbb6e9862e215ae079c58c0ae4eb35c74de5d0e1716c0e8f70b876161bef12bde60ccd0b3bb761da969753ccc5926fbcf789813ef389836192c8a1d26f20ebb1202e286f5dc72ec8a04bac3429df9d22b06306834b8866bc571c7b2e79a28151cf43914d729e4e41a88892ed76e84e0f65c8ed2ddccebbf90c5d6707a3378cbad1bb26f8b360f9ec7912e6ea5aae077192e079ce9acc65d9670ed46752dac82396030916848b85ae8248361976abb8d4b03b8312fe2361335cdfc661ac9b0d848580c0fc716b71e4a2d3339e1c63e096bbdd9a8fe7ab583dc66ec3b35d76b5c752c4df76f6175128cb3e6c6f2bacea68177648617156a8d440ee3ab24270b96d2fee37106ce2dbde25c5d1c473aaf0acb8bbd2d72dad596ed462ee58e283059c75def05ddebb05c0d843ccdd450e1b93e5)))))))))),
(br 139
(br 112
(br 156
(pk 8 27 0x1763259cf2a30bb1f83cc601f0f05712db31c137e87a15d8d5ea78c96c988693e498a4e415ff185dc98cf7edb66d04b4d58546c7cc5bca4ce47c64b5ed39e0cccc33898306db6ae1c77e82c252f56fc54179e34fc9431cbe57a5353c34295fa66de4c59a21e3f2ec65eac20f725bc98a9ee4412ff94c4e4e33f3c8c96f2711c58cc196f045b4f4421259b3c996748c664aec1c87866c662df0a666834961998c1b14dff1a530cc4e2fccc1ee3849833912cb6445fb952263c6878fd6103c4b499271fb92ee8c904f1fac20786f9238f0f14c9395e6e1e0d7629e321e24933f7a926b4c414c56ae079c53ee730d629d58526695ccd2b)
(pk 8 32 0x124bb0a62b393342909ab04b19dc64de525ca5abf311c959cfd25598adc64627e4a31c4671c2451b7f3c84c36d9c3ce69643eac4b0f5499935c9866a5f2806b46febb176ab49b0c6602b5432f47a5e8490f8e5a01b529f476396390c6612935ea32e50d652f6e8ca61592a3287b6c0f4944b498467f29b9504bb0d8f568d399a1e9292525929c9929ca890d029d114b3d6f17cd4dfcf3ff6d538eef0f69c3f1ac43bf522f480dfba48f18498f57b92b3887ed868a4cd2a71990678d1f7e47ad034ac4d9c8d2729d3703c3a45f519ab791928a8fda771c8687a89676271cb3865eb8ca4da625a19d22bb33600fbf3cc99c7a3eecefe8a76c7e2cf666232eb2b85d9907))
(br 119
(br 109
(pk 8 26 0xa496a51fec8fc33add8695d2b86dbe851fd96157d86e579cb225c63d5a61b6b92c6018f425a3e476d840d24bf76fd754a54a2957d666d22acdbf1b79587532a6ece2f5babc15b1e9c2542644f47f5bd7e81ecb8c12da17954cc99a76757bcf3e22b64b6afb0d2b9362f0bd5ec487c9826962fd1e06d2d4a3fd94cef3a559d2a2935aa59b7312d26eac036d9bb676ece627a0eac901d26a5cce31f38f4c58307f20c2ba955f39db69fe9d8a5e935bb5bde7492cc289324d926cfc1252a539d5f9504ad539532bcc433b9)
(pk 9 33 0x134cf419f33d27ae904e4f0c4468baa5111f27f4eab21976294afec9e752f8fe2a67d15cab8c0c2fad27e4c3fcf7069cf64250377e7b2a13aacc1a14b5f2c34df75047edf57ecad9dc9255ce6d257b38861110a7cb62499d3e06a3b6b78db01d936e1ee3a4dad9cb6e49d4875727fce2f193c0617cfe868fe9ee54c4ac34aad05f6395eca8dd520cfa4c5b524fbd26dc91799073d4ce42551f0d6e6aaeb1db69332041104c3d3dc9b0941a623d2ecca899fe769cabad80db8f628245595e0fa9dcd6f273935f31e852acafab8572a72a3fa258d5f5fa54d4a088fa998d2b8654c6714c54ab323f311378dc916ce320a7c97d306dd8fc53c29349b3984371529d251923f2d9c4a297d645e463862268db8a56657f29c930dbe08b12c998aa4a1aca363836e73ce9a851b76f1453531146d1ea260d4f0898cc919b5f14a4a14de726d358fc0f09b32289aa2256e095203cc994d762938f0c11e52f07))
(br 113
(pk 8 28 0x4335db21ee32a6068510fdb52668065e0c857a9958b7d4f0ac70afd228cae5243ea6a72a6de5cbea54db66690dcf1cb1ce55321aec19e390e96292ecd4342b0ae8d6d7b81d1a99f5bef490c62467742a8dc6a59a9b59eb1c560d2da6cf49aac72cea3129e8bb26d25334a4677c77a84b6ce5a224996795f6a6d01a26bfa31777ed4c5dc9807854dea8cfd8d772b90e5d949c794f8ca9925e929c9b2b0348c87adcf8faa33d7aa3cb380dcd2188dc693ab059f8f26e315aaedc52b714aedbeb7aad63834e3d167afd179b4d4b6a3d38c2b7e39b6a4e7094abb68341f28b5729ea8ccc0d77ea6e72078c9179558ee66634796dbc85ec1849247b533507)
(br 115
(pk 8 26 0x1aaafb65bfa834643393687896f480d5352cac99deadb00c7921f6d864e9ea126ac366d4b0f953c2561967b6db407ce718d6d8656ddb36a5f29fd1373cd5c71795facda1f638e3b53736284d6d8fe854ab3656158fe7920d5f718c998db07cacd50f7193a13b3612330ce2afd95ca9a6a1c665612b4ecd8c9bbbdd05855f3123e5720dc613c88c322aa7438a7db614ae576e0938c9d9164ad2b8c80d26866d91aacb25b2ce1bd00c6586e4aa6d3b361293672cf55b6c1a2faec19b3cda6abf48db9b624c3ca668da9a8a034aacd9b4117d533d11)
(br 101
(pk 6 21 0x148884cee67147f1dc4adf7a9cd55c0f444935068acee3fcf73a82b77b229cd8da3f819774619bd218a5bbcfa0bfadb)
(br 124
(pk 5 19 0x24a29d5fd6fbaa2f12ce28587a4db6f5d9c8616749dc745f5bf77655724e63d3bd2290351)
(br 123
(pk 8 26 0x620934b11b2bf26c311e97acbaa0e25a4d1eb6724abeb657cac8ab7293ec515a96956184abf51e1bb25b989fc521788f2964778ab784a2412fe86b3c71b14a86c874944b956cababe6ab786d9f7e5f8841ab7bfa45b26a3fbd287247d7eb922fd396a94bb27a5bdbce52ff530d642fe3f2485ec43fa8dba3dcab1c1ccc915589531e34ce120e5b9f0bf7ab95499a7cb38982b5b835a7724af5faea9af2210e6cd9bf93693490306ca6a6298243)
(pk 9 35 0x21ee3a9f71847da7335e914d2d56b7aa76403ecadf7e2b739b924d8b2f52ab615b508cee04a98ae54ab7c0889cf0bffa3ba2a547ecf17a883ef4095b59d38222b6a1cb0f21ee263b7ccd0ff8edc8f593091944bcc6571c765becf3504addf9984947a7d3dcd522ab5faa7640c4578d142c99937c65e449579155b16eefc904df8c79435ac70fea659c5e0e4309ef65fd8aab9aadecd8f7d47a5e4bf9f09149b557e99c4366a6932ceb79a8bc9ec3b4e2fc4955e3c26a643e4c7776cbf4da14cd21e662933ca6c9e80f8ccf19f671cab2235be1e3fa1c276390ff48237ab794e8f19a1dea9f167f4abc525e1f96e496a63259b632b2c75fb92fc61add8cad266adf2f8b2df098a9f6f21ac29936b36199a2f6233f278ee910961a93d72d2c31cf9f56f2184c2961c3c1d09dbe43db15391fe8b7b0cd51f533d09c3892359ca13262bd9a61e31dc14e1fa71e90ea586f4b953e2ba5843d4c830d62349c3c1f0990dc6579f4d5af66c0ca5b117ba8a56e0fc71c7521161394893eb3c1))))))))
(br 135
(br 153
(br 156
(pk 8 27 0x22a72c945d643b834a78a1772665c943c7ab6116fdca0e98d2520dddf3539707fbfab87aee322135f386a2e271c49f5933fd176a46a7729dc7b62b2ae36c6f955f559dc9a55f7f2c770668cbb6c8a878adebd26df9ccc8a179321995935becb290255d56775fc11baa37e5d7284ea998d57169ee71894646691ac75ee45495919b6c3f2eaa60d4f70949b17d224529efd054f2bd44ac5dcb16c5336f922c90cad97a70d6ae028542b8fe8adb3d393532bc86ab170e25606595584ebf55d447a642edb5dad)
(br 161
(pk 5 17 0x2198ee5b3bdb09d4b617a4e5568a7f584c927a5d2a3952ccbe52ec2b8bdfba27ba71)
(br 166
(pk 8 24 0x5a5fae8c8856fc422ecd8f2ab5d0560f85f856fecc8327422cb8a0dfca6e0b9a906075115c3eaeebcbf35af812c57293aab17d2731b3641be59dabea384539ca71d0ce4e96eae774ba8abe3fafc6c2364bf0857e4df945a795bc0596a3f660397d2e2eb92fcbb845b9b7a15f3c975f23343e634dc0f00f66d109cd9aa7bf2cf94afe59f97e3f564b365daae2583e15cb32b3dd4884b2cc571f81e72360b89d960b96c16bdc64b65c97cb05937e906c845ddfa12d66ae2daae2593656cdae815c7e12e6f66cb66e891e53e1065765b5f850baeea2b55fb05d685d5a3619130b466fc51b3776bcd5972e0dc88d59b1d9daedc2a4f9fb8a6a2fb5e5b590d9d44e6b2d79acb906854fe09d7f840bdf83b5f95)
(pk 8 31 0x3341015928ad16f2c2281cd4836fba76afa15649d8a999c4276cc9bc296c0f2ed8ce3274fc325e4782e16af8be94d648355f8d0a31e5a8acc9d2fc5b7adf47979764be506a8569d9b5905efe5d05fd7c99b2c299760719ca2bf930858a8fd74a25d25cfc1d0fb7d2a42b2cbdb74b17566078fc2569c9b219445734efda086c0f6f22fc2a5b4980b2dbeb26eb34bf064e56aea9365b29d462bbbd249e033e8befcbb974cecec42b21292504a396f3bfa956d8899660c831e45e5d069766d99a96a256ab))))
(br 174
(br 116
(pk 8 22 0x1d2b30a62e5d316bdca51a7a3d560e9062590ab4cdc31927067129c834a8bc9b1065387d27c62d0e9a98d78bb95c83371414555330f95264d9f927643c4c79e2a622e5789b0d05c581a661fcf905867153dc69317906461c1a2a53aacfcbaf56687e8eb7c5d7aa081b3e2ef2b90c7c7af14e3fa9bd0c89b2ecfbaa7d16bd0d6e48a7397186955fd0fe2e3edbc38e2c54e52666a0b7dd57c85ce55d1606b951d07e9ba98c5875f96115ca4dd7a7ce48eb379e38d889d6a813f1d122ca827f54152513898aae5a02b79a872c52af938b7cdd28fa9751649279d22c43115f89cc179756513f229982323a663543383392af0f17d380d21a7342a1bb0a520fc52fd5547ccb3f17e4b42a706a3e43fbf83edf0ce63218b89)
(pk 9 28 0xe57ab36129ba60ccdb645a347b936e4b8c92213ea09eb6c1a51feb366687b4ea404c4e1271520fb09eaa8256859b7f5bc26fd9cd331209db75547c53ca2e15549e9aa8d1eee50fc5c6b35ea32ea9edb558ac4545c327112c60c2548bd4f2eaac8333e69e9726a39190bbd04fbfb4fbc90f21e932ab8da7253db38a935192d26d0c148cd999a2e8ab8e98326d273ecb1eb094806a4eb7c55ea124576dbf8ea3f097a9de1e7117157854a9c50a93a53c74458a87e267a11f0e6cd9aa8cc83a8b890224e1ac253961f83524a2c271453d5a4dd4c8a8e24197536010b894104fc8e302fa6a61bd0834dd4c8a32e14bf12138fe9b5105c86a23f9dc26c68c32ed9ca34141ac74d99a3314e8a93a275bd8fb3e544faeb2cee6ec98cde199a82d7a452a8537424e685e8afc43cb7cad02eb0c2d1a9136b504a32d120fb7d2673ea61a157ee33909a8339f53184f28b))
(br 181
(br 166
(pk 7 17 0x273f4943f8f28e5712d2731857254dc6ce0d2989693a3c2b5fa143e1fe189cc7e241727546c37a89651df84b1d98b32ec0f1b31c1b4281e637aa4ea46a7aa34fafcbb0b859dc092b237112b85c221f96bd5d8e63c856ac221ebb7c9c6c87f7e232997)
(br 116
(pk 7 23 0xac925a5710dc62f07ad843c1e2f5b38e6ce6ff1527c8c164f7f5b906a78fce564dfcaf4d9d0b2761ac1eeb1c5e415e9b7544655d15bbc6631fac7395969ccc51e35918e5784c7ac4e5046352d3a7c064319c35e1aa3e72d3998b83ef19d47f593ba7c96030b8c859ca0867cb0cefd05e3f0982f573a96da73920ccd960321f24d798e3cbb)
(pk 9 25 0x2d5b47d93b8b70f01948ee326fec7dfb67cf809c65b1603d06e4b181c262943c5c95f8e86586d0ac303d94ae716bc43fd8080e078b959207523f764e22d87a8d59202b6c61392863868bcb22496686134f80e6576162f8f4c9084346d8b86c0f4d9dd3b42afde3016175907e3ab842cb31a1ea42ec855e43cac5e0382f90c1d3e26d9cb43ca56c166a9f51808fdc0a95ea30b2ed275e0b2d3b80accbb0bafd158bc962ec6dad94a8cf4cb212ae641ce387834b5af15f262a09bd52dc5d3e94d5738a8c046564cb7a7709f196b5e7062b12d0f19c8a833acc3c2dc935192578ac8c0eef59f58e5b38e6e122155e2a113502ee89e62a7759ac70955ca72d1e0e9b21e2da242786969a9279881f8c22b1c95dd44d3cb089a23078493a85136fd098ee645c85519ea6c16e365ac3215747e5b598af19c70f38983ab8464ae9a71936ae712881e7e53cc929e53d37790bbc6b24b24b1e5615a8cdb110112de93ab4e073d2f29e51f185a094fba41d5904fb643daf1341eb24271b8974b0cae724dd8c87b5e63a933)))
(br 154
(pk 7 28 0xcd9b5bdb09ce241b5e6648f84d1fcd39b571f86773983dc6fb09762a9b77f69c33986ac77a4069f2ec1f64a8529d7edb1069b9ddb602260bcf8421f3190f5dd4c13a3e16c8a8c273d268b5c5040f616febc9f3f28a486a075c5ea9f08d4d46524d0988cef649bb321adc4b)
(br 188
(pk 9 31 0x55a6d5e7a174d619bcde4904f09aae1d22d47c0db2493068f71d494e0c071bfa3d25c758c631ac47b19361f09b0b81e11514f84d66ac8c77558a4361e47a2be90aacd6bc461307c04b56c635904aec2c638f034c92cdb093b6cb7a449430b0d6e4b196c6488c9b06853176a6570e4a92bd39956bb209e854f41f3c18965b0b56ec90a9fa5747cb807cb3d2977f2d5180ac710a5ca3eaf0a366b6c922c8d0f01cb5af6786ce15ce0cc6a231c922f2bf5467e01478fd0a260a73e2e9553b96a5d149cc0e1652bb169e8c85b3c222da2231f74cb1ac0e1190a5ccb5b0854a8ec818efdc2aabb2cfa2f8bc98d3e4e6bf49d3343595e6df246446490385f34bb0350f2ecaf5184c929f4294fdfc230375e736ae9f1259ad76bf0bf4986af84902b153340e7e734d7e7ae909cf514db65d98d48bd4c03bf6c34d6497a529c547e23512f)
(pk 8 30 0x176dfc5e2a1299da7176abf1d6748bbab04cbb19c0f0701d5e475af12c65a7f6e4c5d85a876e9f192031af1d30692b34bf48635ac77a415e5a0d095b6b1da743334580d570385c38b2e5758f250a6e3a921c56b2dbe5569d3e075b32ccb2d86b7a56386749a8fadcceefd01432572dbb8578b5a9b24ca4f4e3f5202a9286b0bbd2b1da73196e5c0732e573112c260f92bb6c054886bb268672f0045b2f2617b526c92853b95ea32a8b6c6172338c02a43f12666db7c9a60d84e2829298cdb49cae09f4a5c1f8f059ea164958d765b059982da80fb60208991cd1176335131390a6b40b136dd592ba0f98c0fd58fce5478c3d5b1e0cdfb07d74465d8096a88fd1e932f03adf7ec5b7195c1b06d485adc9b4984cb617812dcf21))))))
(br 143
(br 125
(br 141
(pk 6 26 0x854111a76718575c973ba0e81dc77a05bd597f73b6bc7b9b33f4e3f87f6f25fc484d7ad417e5dc7bdc6303a484a3fae26ac348c53e923b60321dfda2594fa28bcaf89e51a3)
(br 166
(pk 7 21 0x1ceb37cbd3903c1b38fd0f539f52b976fd8fb6d8647a144bd4cd82de9cb8ed77128d69b63d61e5fd2e881daf2dc226b0c49fb68ac2b564401d93e9af3e41aae04d9cf456bcdb7a5fd28cd0735083172261b54c3fe8b38569f2e7cb06b976584b4af6b8581ce627b8e8a9c5670f2bc63b363eb9dd504a9df224ebc7d5a12dc7511322adb2c777a71ffa6aa32b)
(pk 9 34 0x69c95dfd7a9461394b4188441cae8a2bd6cead780f2de905e0e2ecfacdeafce7357a4a3d3a145a280d6f7715ecd80f95ce7d70b60ecd8a8c32b99a339c1a1e1c41ea54894efdacdbc9922305b5ec86783c54338f75d1447c71968716b4f923d6ce20761b92bf44f42a1e38d2d8c770b3e9aa4a8a2f0eecd9ab0b8f4b0ce89e875fa92a4e878bd364b0d3d2c298b0f78ce66ce19ccd4501a3c35b8eac743eac52c85fd09545c6853e9aa458546e3899b6873569c0761a2129988a853be33971c863f53c254d9850e233e85b8ee4b7f309990e5e14cb38f3aa53b17d1521a7d9612b34060cc9b8ad587a676389b92e1986335b6bc0f9717e5b7ec6786f5413b8f5b6ecefeb5e5a75d735249cea32b015efc86a59abe407d9a2455fb1f1df9a565fb5f5fc2fcccad66a581d747d1643f08ee337ecbb466bb09af0fc71b6b2e6df853d903a45dd842f8b6bcd72ccb2962bdb8501d64d7a58ce944292d567d03a8e094b3eaad851546072be2789)))
(br 153
(pk 9 37 0x2fec94b63faee3b09c842b5cb0b71c65edafc7f5aafd8cbfa4d7a1dc5ddb2b6586764a96669c8bfa2f40f0bbb7af1f2bad43dcb35910b5a1df2d7e4d48889967a15d9da919aa5a3ce49a29d5f07b2c8309d748e54b5fae0f6154eaf8f72cba4e9d4221786a66585bb23b9456ed8b7093b530aeae4b894cb9f35190b38845f46352d0c8798c9fd73eade15c65fb59bf4bfb5e0e9069155d6a85d4c9a26d2cb242de4c1a155dd352eb0b7ce3147d0afcb6ba6d1f5620c538e54aca1d5f38ebb8efe898fd81bb6135bca3c7093f8ead0b65da9e9ce91dc7f878cd2301b44b464ba497a25ddc77a2a4ce9175317029b8e7c71c435310fa9d90b3898f5ca3749f4febf76f02efc06116bd74e7655adea2c7ce4a709e9638816e2d78b2e1c45cc9aace216fd4b5d2f96d86c792fd75224d676c28755ccca982ce94d9b7edfd732d7ff22bf8e2bc5cfe8ce6319ac8384271319f464d5c7274b78bc1)
(br 174
(pk 9 27 0x6fe0765d13d45beb792ea2240d1108fb9229490b7710b5e43f6d5721d13ba457e823f93ef43a5638c8131522075e8ae5cfea18a73b6bc317ad4efe42cd81dcf216aedb4d86fe9f089ebaaa98c9970351d2488563b5e1069d2c709c838510aabc34153c830d9c4544d29e9ccb88671cfb5ff2074abcd75322a0a90455706b3c86db71a9e2f09e68837d294fd36f977415f9aa95a7511ecb8eea722a241264a2bbf8848aa19df773a413ebc2ec8867710b5e2cc54a759b7d85ce63faaed7ed8eedf4108fbd1dd4c3f2c3d162359159c47acba99f2f5128874513c7a170e55e8d6824424d65ca56f10bbb795958e89fc759e87510d6430b131221070ab331858aea6b1e5c57d13350e32df0929e388a522b10adeee4b8944f43b3cb4cc415d09daf196c963e2fb3d93c796763fa27ac73d6dafc92d390d454a8708ace1150ebd3ab4e62db4103acd33e8b2c56ba40bc302e7c5fe1c66f539adbdf09bf9558f21384aa2a49f2185b9a7543967363ea9f1c433be5ac8a556664567c4f122c8cc330d5bcaf43c2224db54ca504e2bfe39670acb394bbb7f1e94edb7a9c99acb227efb8ea261959497cbf1e8b218676423465dd52add7)
(br 188
(pk 9 30 0x48b6a654c1e4ba1392ecb7d2b94e54cd59d8d5e92bbe56834c755c5bc7428638bed953429484919452f562acb629ace0b898b6a997ef4b4efae14a1426a69b38e04cb75c067d3badb2c35b924d924d4a22e425944f2489607b8e4ba92ce8a4da1c3dae9709097b24499b974b286b1dfb03ce2b610d14d6088b724266b96c39ae5baf30f1c162e8526bab2ad3628dc5aedb4d64d9672d01d5b2285a9c791e0bc3d642efd2a6074ab23976fa1ca9a910906247e6b06b2585aa275a9b2cb7cd22b7e9672fcee825aab8c96e8c55c7eb9cd16aacd5b6df43a5dae44fefe46bf4582ecb4324b3ee3b34029e5d4cf061d23f0b2199617153bfebb8eb2cd0700e42cbb0c7833f5b1dfc96a47bfb0d6f4ac70b71c92232d2f0a9cb874921280ca9f1c268a176bc109af17a9a1cb504920790e8c6a6309c7e83962971f0b7c9b2b)
(pk 9 27 0xa3846585ea6f5be43db7cb8c1a59d9d81d1850c43676a443a3963bb51194567ab5289152f48c96726c846fe3831726e8c30d4c631398a085a95f2e310b4f9764318c13e885374ed46ab8932c66a2b53438cabe5143b3b522ce5890b5180642237a8bc2659d6c48a3ea7c72882786e6924425b69c1a1b293308796f5d7944bf0dbe504bac365a27ed85320c1d30d06ac062889df04d4c6354cacf9522dc395746f5d73aa5b1de2a6310c5b30b7c17f51a37c92513c8155155bd353131b8e5bc5d0ccb218a9dc2553160b3358358e5fb64660e4387a0371c863d3e434aecb30a570861ccb89e43fec13acee387eee325638385e94c532bf18e6e5aae9f0a6669f4d407770986b7a51e25dfa3b8b8c45e3ddb6f266896338864578dafab086b68f1e99a57971b66646253e36fb4e037a4469283424cd438a867099673b8cc333b8bb8e43aaccd0d9cc18bc64b7919867d74ba3d5e4ae20cc279e36302412c20ddb55c2317335dd0bbae774284ecb52b1c06f4866922dfc9b69b16d0c4b4ae574f2ac16b64d8c9198f52bedad)))))
(br 123
(br 125
(br 106
(pk 8 32 0xb60957aff3de74dc2f9108809aa675fb573e8847f1ad15284d6499c7203f1a6eac7d21b7ce5cb0110a498ccb8f04b8321de75a6f84fa8af15e109792b83d6f4ceab83bd4e0cc7a719a6112b78cdc35fbd2725698ea671966af2ea2ab7baab2d3aa6ab259ca5a7d54cee72cf2bcd6962a60f9d22fcf5292e9dc488969c5be1393136077d412896f81e075bc95e88a5a6cdff2c2230d74e2bfe3064a969b71afd2b84588a5afd36a9acd24c67a98dc187d6698d6e7c5fadd2bb9439b09842558e8f3be1889c426df33)
(pk 9 26 0x622afdafe96936f849967af3c7bb9a90eb60185714c5c652a5a4c4c5eabb4e2d8ac5e7552d26df296c2526a24c50556aa4d9650c8f090d72b9c733abf2c923f45cf22d13061fd4c134a0995ca22651fd9e77a31e52dfea3f8af71a8ac924131eab22d4ddc07978383f2b4990c8c18b88fdea120eade1dd9b962bc0dbebf5647f07b728ad1ea562598d5689e2f52d264d924f5bea27a8bdbe5112aa8a95d6ed3a7c087d579dc7f453fb659b045a9ca1257918a5e986aa38afd868a8f59725d51f8c701e26572cef855a25e03a5e5c91fd05be5b6e456799b113a9dc7f3d7f4a5057e5659f50ee250e45fe94b6299df29ee6ffaac898eecdb3d057edf5faf48bca5674e14abc098f59a247efafd7ab922f07330b6f3a95057b9253efeb3b1fa96b7bd203a1e78859b227b517a2808fee50756567))
(br 174
(br 100
(pk 7 22 0x1eea98d7f1d52b06df5fa5319b8d548bcbe95922bbb0c422aa7c41a9f13c1ee20ea619deeb1c8c8a2c6bfd2937a4312633232a8f24f8b3951d17c13af0a9ebfd39e29d0d482aadffd4572809e46455a9a155941228b2cc4a0e9cbbe0b77529efa9152539317)
(br 112
(pk 7 18 0x5b530d24a6ce24dbc0dab847c0d3248aef2dfd2649d8eab8364d3e5394a94e2df61ade2dc2a9accd4582daf29119ab36b7998460d29ce0de919b7d6f54d664229454f50912d1e712e99aa7b3673263f43)
(br 183
(pk 5 11 0x611076596930d4dc2acc2b972c6687163c1d1f22975ea870e959efe2cd9cdcbae5505b9)
(pk 9 26 0xa2b7895966d84ee66c0d1206ebb09cd16915be29e8164a64de5bf6f260c2741cb01a66e559b36c27b3dc710cd9e243990cbf1613a1cf505843a59c125938b068509c1397cfa51e5413d65a91dc0d33d447f4d9684e09d761167a3366fe40e8648b44d4fa3bd914a18be24f584b39659c4a0b659c1b363f5bc04b2ee7a5bdbfb3d9d35304487333b82d36129067acd9c4b3d28d70d09d057e1cd859b719ca95544d886cf08a14b62b94fa0d353b822af19957f218869b16a7bab14827a3cfdaac73318868ad99164d9b5be5333a583035159b21163ca67e55dc188a4d1633b242aa9645d332c8cd455766caf358a19812d0cbe954113eacbd24cbe0b044cd16de31b8c2b3f59b831262d0c8ccb11923e70621674954ba53a8fa3ce4c63f71da996ce4d2bd6653a9eb78bc460b6a3f2cbbb3dc74e0cabdff0c8a2eb5ef93a84ad92a2cec8a713c8c8b1ccc642521a3abdc5f01522b4382ede1e554f4abd2fa926293eae988bb84027917bf85f48909ff06464dc335efd6f6bc5d49a4ea798c9ab35ff399c4a5324520efa9445dcb24ade2ea4d6fe7331a9e53ac8916cd8fcb7868efc7420ce352eedfccb3bb839f))))
(br 166
(pk 7 20 0x6bd0e425a2f8f24dc9483455ea9b895c8349dc49a723f7aa6e0f1924798e12230adfb633d586a435c84efe921ccb56fd64b2b49b8b8f2ca7c26070b5d8af2edbf88c777ab5e7a8bb3cb4929b9593585a6c4dbd4fecc3834fac81c2c67342a5337f55b8a6b2bf8661c8846176b80976b224118a62b01a7cbb4da6e096bcfd9aa5)
(br 181
(pk 9 34 0x19b3f786d3b36ee1de2a421755e29865f1e403cf590ccc3870b8bed461bbad843dfc7a2fcb02fbb839672efd14f4d8162f5bbd4b4c4e0d29835362dcae4f83f8c2e13578e34da3a1796ce34d9063c92daf1897e3f95f7c3f31c1661b112cbbbc80eb0c3a5298fe2a47befd987a2c79411eebb3626d862221c9aa22e14ba89e66d485c7a5dcb05f8e8bac199b2e843876eb2bb04cbf17e4d4595ca3960224935eadf03cc4df2f55c9ba0cc3523c1d9996df6fe27331c58bb2dc7b97eb061facd3794e2a0e7060d2d594319e62b233438961319c070d2d9c198320d86e4bf689eb36f2e21979c1bf4859c1aaed7b8c929927ec6b01f92595ae3a109996cc5ea9bb0d8c039672cc6025a89f150ce2e998901e070b8df38d13305f077a5971d03088261c7b9621e1c78b77d678422e32efe4322d916fa833af3c86704bb16c4cb712c7e9b18c0cac8a14fec41aea27e1b5ed395e475ea034f8c705e47e4199b8afd22efb790902ea7c5389eaf70190c2619e1a09864dde41a562497c8c048d968b90b3e7a3219c7e074798725372e4bd43f9b82e8aba2f27c2e0f30d0e8f1124e03d777e1c8b0b8fd651f965fa993)
(br 187
(pk 7 26 0x11452c695c262f6b96a5729093356393403147e339acc1d1e2b098bccfb22dad4310c2fe9086264b07f4ae42f49685c34b326ab1453606c9ab559a4549bd997ce3539c72b9656fba706099324e3c5dbe9c65ef4a150c4363096b4587195f565b49425271f884eeb214c567e98c8c66b7)
(br 188
(pk 7 24 0x4851125e5398327331a538a8847492be1976a3e8f3c19151831362c48372bcd60e0bb885db19f85a8659ec8821cd48c54589674a8f9761ad641d2b9c548aa164785e24f065386b18e49433340652b29f0bafd2ec9b2585da6d6535a3eac455659a6323)
(pk 9 31 0xb716a56e0371d66cc4e586717a47e08a6d56bb1d64a069198c660b06ad9ea77322ec8395c7f114581d6732e3cdf38986fea94544f31d730d1e7ed76abb2e88e2c31c49acd66d146513d0e6bd12deae51f51b0cd122fadcee89e7acdb5fc652b82c2ee25dad134c329712dade59c25058981ecb1346d6ef5e3174e3c3439897885fdad50cdc4b586b1c26f480cbb5b94e0d12cac93719c6634d6f22b24abb205504af47b7c8f5b17bd41c17e797424b5fb417adaa2681ee0c8f0a78384df213154d6f34a674a4c6716d9d259c9653c932f86712d9a038b653e4ce0c5ac98cbb15827935714f95ccf1241637a9683f77c5da51fbd4b613c03a6eb90e137cb2cf405ead71596ad8b395749892db54ab92f5fc4af1e43f189357ada536f271b180ebb3929d13c56e24ae0b838ac075bcd95738c3ce194fa5099366ca7a6926e0d298670d3794ae01cbb3eb2d0b1512d8617976c3a79c94e17625863f4e5367668af7101f79162ec67012d15a6c26ce11168f76f260cb59a4545dae8718e19c468f03c4d9867ea532a9c567ab02eeb8971a8a57a7b09c855cf8701ec3613155b8915138e3ea6315a943)))))))
(br 119
(br 163
(pk 9 28 0x7dbe854222d2647a0a530fa1d22cf7f492625b3f574a2a25d871e5a62ba4e6f2458d4abf20df2f87d0e917c9750a2d5e29cc729e2455cbc3c0faec12c316e2976b3570fd4d4354c5955c656826e2c8ae9169f03ec54f49df243cfc3549c3f8aa6a9e89e2409c39303e0cc98c954d0f5598a9f2ee48a30d362c1295fd4f03f59bae9a13adeb2b548ecb8f7e45a167213d4d4e0ae1f96a9c5ae5230e678933fb50b191722ef99e5bcc45d56960b6fe935862299c7f2d2490e0764b22c0bb3bef384a35e2d2e860978caa0fea6f7764b9c7bb0bb923399c18c96f219d152ed0f26cae26b766efceab8ab5d89257322ef5fc64a9e2187c5dd954c09a9b8d2bc7839e7174f615269690cd42e824bbcea5a4e5ad753c58165ad78f7c8f2a7aac9655a7335f8c3953859745702ea6b2490690cb6df7f40ee352c5f4132e7)
(br 171
(br 96
(pk 8 27 0x1dc445f7555701b827a7d566a63b7cfa523bd99b74b39a1151fcf69d3dc775bc5327a7ba3a2476e7dd58789bc3e5c42227e4f01993d246b0abdba5a18ee43e2a67192430ef0f49dbfaae3bc955622c3c86b51e5e42152cfad7aaec9e1a3ba055b64ba14fae52d1dc3e6de7c3ccfab99e86d7ad84b558d6964b86a7c0693668ef7e8d7d2c228153b8072e522f23bcfa2991bbb355885a9aad84facfdb32790967ca938bc83892cf093f760e1ac7793124be17f6c77456d86b878a40e1a559099e86bb22a4593334027a3ceeb7968b0342f927bf41a599e4297494b626f2a57292b)
(br 177
(pk 7 16 0x24d8f979463b9eb6b316a292f5e771793cb67c18c80ba8b73e25e4d749319ccf0b0180b5e9f15c548fab0f2e5a982e2e8793f76d66aa0ef35c78bc1c559769769d6e8677cec935996c4e75314f6e8a9dc2ede21e8f49d45ca43cf3a9762ec59572f6bceff148aefbb)
(br 213
(pk 7 22 0x688486538ac5e316681b3e9ac9adae7d2d30657a7d2bd9c54e0d0f1148af3535838ad0f068bd6c494e60b68f8a2c067d2580e878b96398c4b19c5d1762f3cc985a4b177267767a0a3e5cb32c78a89cd768fab2fd15b6772d2de5d266bc5eec5a5f7505b601d735f9a5faaade2d4bbe5b6cf3aac72aa7d7775e4d6168279a76bdf43cb074b)
(pk 9 22 0xc314b037e7d18f5e0b212a6639b805dc630780fab0fddf2964ec8922a49acc619d272aea731d429533376d74d9b5eab2cf649b277c43214fb79315ba572d8d856a5926bba78b6a994b9717a145daa6628574eecd3fca1b03efaae63350b35d26eddf8374f292742f8df1b3c559ccdb3f3501bfa43212475e2de0e210b07f177f5c5bf7d9dd110d694b038b44e9d75f14d4aa1762bbf9c4306b5fe148a6a0b8be5b498586d2ec9fb603f64a887eef9b24ba650e77e567c2a0b3a8d76c977d36d5416ee54e7c5ddb8ea6a16423536c5eb85eb647b6d4b4d6b780c32db2d847caf24a7dfd4d686e69b6e552cee931705db64217ca5ad1fa4bf294bdf6d9cb0a59879935d8b8a35c4ecd70d9672e852ec2fc9836a76ce5b399b68f53803caf74b679ee0b6daaec9e0b022b43c013c34bb3e80c4a68aacd23e64fab976625b432de173e9d364aa8b65faf259ca29258675f93986d4b44f4884bb3269267e7d2deae080fbbb9ad7f35e0e8500557bbce7d2ab3c2df283bb))))
(br 183
(pk 8 24 0x59dfcae973213a08ce68621b503e42a594b851790ae76d9f22f41c32157e217caca5717b11af7e215aa3f42739cd75fc35974aeba19428bd7edb52cc4f207d2b98d348526e5e1781eec625da4d057e00fbf3dd95cba6a857c838ad1e4997aacfc07d065c7e07c6cf5729e14cbb19a42a24d214ba579e935ce317720eec31a452bed9eec50875c3354eabbf16caedc17b53dd109677e42c384b0d24c3ec35926a9e499f83d0701c847f8aaae25aec5db186398c3c9325cbc9a362d86cac3c82d8e2786a83a594b1fb9e5)
(br 125
(pk 7 16 0xc37a438b2ef93518839862c03d74112ea585aef296734bb0d665e498bd568751f67b9a4507590b94c292f6790f442cb6b229626b2b84b3fb222109dcb53027c282e50895ed3b9a4f7ab9f447a9764a762f2ef3cb28616b4873d450ae553f)
(pk 9 27 0x2199e165bcbbb631bbb8455b3b8aa4a49496aa04bdbc23ec3841529d91f338a4c935eb5c7d17e570fe7a3c9f2ba8726d4c6dd7da9843e219e9083daf839f9860386e29656d4d86938593785352a62e4d912181ba994b19895f3f1ae07913115c5a5d311fa4a5d8ac0e521f36d3747e12a617038595ee683e3266d580e219761d2a72e0bc20f8fd362280cd794d67d2191e0ed70bc89abe4aa3f310c666c8a9212a72bd98928fd375b07cbc8a83a2a6bb31078fc93cdc2f870675d18c962ecba42726145514f23f5869b9744b525a2dcb8fc878541e43a8e986ae1b382598cb70f7f03a424d39e321c3c92cbaa9dd23d218bc3387c1580ebb3dd4dd13c9a879880e5e1f87deae92a61fd53179680e2a89f84e4e319d3612cc60fa5759aa672d794c2e542a0f8576c935392174f96d64978f32b541b3c95f72ae968bc43264138f085a6b31815d6a16ccaa4d0bb675315787f25d32662870c4bb661f49c7e71f29c95372c4f2441f3dd1e4e49a4b9bff18fdf26293a1c64a4c4dd4d9a0f22d665f4b)))))
(br 115
(br 163
(pk 8 31 0x3c8cb0c22776797614483ad703aab38a89761b595aa6ebd02326e5c8b77696c311b3ce0d574dabe5d29c36b1d65a7428b229ba66496bc6ead5129296c3e108483c6a2cb744c4f1075fbb12fbb71c0c4b904fa5aac36125d03c33774271fdaf059c1a4a5387c5c38ef4670d27494065b59248847ae33112c9d2da4ed7165d03c36af90e2644850b9c73dd7195505935c65daf7192180dc743a5d564552d250750f17739144da6ce3ca4ef49244da4e9a715bce0c41d971d1920b454e4a71f9c1b36969282d6ca2061074b18e1122f1e1e4383ccf045aeed7e8dd52d0f5ee0308b3d6f10b4eabb77c92aeaa19a3973b567adee39151629de8b915760f54f640d1749cbb01c4fa98f47a2e0ba183e89eb29143cbb54e57)
(br 179
(br 112
(pk 7 20 0x29e0d3d8790f433369655f1d0364b2e2118726649225e96259c1fa41fc980e5771ca5b8e8f613969c1f718b72ebc211202bdd6f5123a10e19152412e53287ac74ae337148d84ccab1984326a5aa819c9489e2c8564e2adef955bfae7066c9a4ee701ac27aac919dfb55f8cc4e395c0d2583f93430a6ab15db8652e55c679433cd3d51f3971d6e1753)
(br 140
(pk 7 22 0x231662999bae495e87396a7da58661a4d884b60cf3cc3dab0a57dd83349c4f2867ea33459cb4f394fa02f9350b7385bb355a4ebf613ea57109cee51f8ac1a66819bb5d804af52c42f40d55)
(br 154
(pk 8 26 0x164dd0bc92f4b53dce657acde931c553de91e4a773995f1584255dd7c98dce37f4310cc965caf4b76b318dce60d852433e48b3e50d1158edc32430ce0d4d8e51ab9c36b79398cb084b1834faf52e93666ad9bb95cc2729bbe3927a586d6652c3a71c8628350e616ed4c43f288436b783a77616ec54c13af0f615171de39af24d8326ac6e753c8606453969652c9ba9bd38e03551e953b2bb)
(pk 9 26 0x375a76ed4f2d9bb331ba2dca2af0b0c07b3495cbe03ffa455d80fba42768730e9e30dab4b2f7217283e10d54139542badd8fbd5fb4aebf23a7d8ab5402b3c2274b5628a5c2fab76fd891ba332edc6976ee1c123fe5186d5c33c9ca09853e84ec7c1f11b8c31c85846c09a5b776fa21c94e6a87a3c1f0af8a458f69c065daacaa632ddaa1e14c1e71f5d4b5bd0f44ba193cb9ca5b94643a16dbb9e03bcde54ba4d56f95abc695c0f229fadccfa3e45b32cec757e82d5673638c3a5e105e5caa5a1e14cba5383a3f249cc558ee709b939cf0e1188436ab2da1ce7b254d1e595b43e670e5933341f16538fce55692d3ce303b86a9add64170fea5bb5c1d54d56bb1261f74c79b511372eb371d5b926e78aa9854e972e4987845a581e63879242e6708e1c1aecf1c435ba896ce706aabd))))
(br 140
(pk 7 24 0x144abeda288ccd15bd2d484f3333f944232f5b252ffa51111a8e0e9695c662e52d36031e1e21b2db72afd26c64cd7f6a6061980c56aa4559f24a5978d55e2cd4d7601b3d47c423354155b38344667f299a2f2bd85c926c65577f56cdd8bc33578b)
(br 154
(pk 7 24 0x16aa4e619769e706b28af4d2d2e12ccdf259d72d53249b0ce2a61a5d74c622cba180c36a725efcdbc26d9a85fc9b17caa57bfa0d21ad8bf53914a7333197e8f19ad90f84bbdd9b66323c8fe3a9e3f19a1cfa47e10c7c7258d68953b79c7492aeec1a17599288f928ff94078fcbc9722eee57)
(pk 9 33 0x1f4dd808c8859e2db6033767d26b6c4687b5c64af29054775cd2db3b429af19f6615df457eec667930e1a4432aa22045c76b85fdfd2595f7b8dd81b6ec83287adc66db1159728699ebb2debdd9ee56db5213dc71985976362c9af5992c465b59669762f47c2a4a6bd8c3cc99e78542ba7443accbb593cc9cb55af0ae03b24c34d35fe57e4290ec6771b30c0d8bfb0f3842f057a5866c2c797606a3d2b937f74f2155319bf62f9b88a63618be115fb5c33d2c3631c29a3cbb26b0a4eac0a68f972ec872f71c3f9354c5b23591dccc1e2d8589b86b2422688f1b0be5e7906c0fb32d5772150f3722fecd794296d4f2b548a6aa3ef98f03faf2bc02bb3975c5e165ef0fbb1b66eebde75ee036fa24b804a594bdb2ed263301a3e5dfd3e95f1442157db018a494aea98575980c1a21d79af6d889ca096962fadeb3cf14b8bc736d66aa036ae23729af7d324999aa5accaf0874504bacffea1e5123e68495d94fe5b71f48695d66ab80a3c581aab43d5319e117)))))
(br 163
(br 95
(pk 8 25 0x1ce971674bb8cfd1482a98b96aa0ace43b060f70c6feb3cbb796bd8953f5a58844117306e392f45d9cbae716ad4c1e2488466b64a6970fea66459c0c15c06240ce872baa8fd0c6968721e86bdc4ed12bce703ec354c237e08e6ca783c06ece17ae351ce2dd9d05a70184c22cd8e7772f8b34b296cd999af4f03b5e4355e278e752dba0b5d85d6f9ae7ef47b2b9a92ba4f8e05fd548a8396d2459d9edfda70b3c384d641d4ae7ad71107e5b597a5f0b786a9a574fcb8f52f8b1674b819ae2407bb92b9af5389fbb)
(pk 9 27 0x583c5501f3f0fd6719a573cace6914eb8e3f43f0bf53d74996dfb09d3f43198b3eed56912ee187edd83c07cb6618ae85555647ea9ee38bf0a0fd9bbef4856fe033f62972e330b57d22df2eacb8e95deb5e8207b5c42dd2285fd4d4e7121bd2e84466ddbe505fd738a3860f44556138fe7ed39d4640e031984ff5d9cb39bfaebf39c2e1c8222ebcb81dd9c2dfd7ed6a848cd0a4afbb0e843d71bb0f3774b89e7a454e5d5766da7590b6bc317a7345a0ebd2c135b0380e66079338fdb7f004f4d8cd27c74104d7a55c37181d892393d2b9aea2247aba6199aa9bbeec2581d4b591fabdc16a596d6381ebdc65d9d9b1ec3f5d0c51e39d4b396c77b2cda0944cce38b490b385886160ed380c7f09eed179225deaa632494ae078856505aedd04d4b19a57039bba9c4fcf091a9a4ebdc7e0765738ea9ace4aee3a152eb2c776ab8c848abd789e7525d549f2a8ee0f44a992d15266eaec7388fa780fb0e5ce2d796766cc5bcb3ca763edfa581c0ff0e964d2eb9ac7cea0701b361b496a6aa1e5834ae4930c84233f4bb0b17))
(br 125
(pk 8 23 0x17e553f616a56e5b14957f60302c9ed3859f68af730b8ef3a7c9abde5ca2972b4294457ca2ed3394e036d8a7f62b58e490981c52d4f1e28bf52070b45b2294fb6c56030385eb9ae29970143b08af5e5b3a67039f449db0b333f6b2d72ce8557bb8e99c2cbadb6a2bce52fd15f22f38e31d6bc3dfb9717c5784c35adc5fe69fbd78a41f4bd938e7d59ceceb76bc1cdb516a35e1c57f28be855135f658459fb6155110c7d6e63154802ae54281ca7629c576114fc96a958a6442d9e8c548be4bad5dc5263317ed0ae4b7c1f3b874a3c7e4d2ff0c100f2b84c028215f5ed71a8b2d82715a73eacc4f)
(pk 9 29 0x35e71d0db65b1774f0b2cf8e0751010985327d778fb922f1dd6d98331a9035aa6075efc703350276713c54eccd65c027e54cac1b2a671d8db695cd771c1d452eb715dfb1245dd4c222b29157a9a4a8aa13cfa111584ca546fe29666d83ad9164c8f01cbd0e6203aec574f5536cb3e387e88aea60d2b9ad99f45cb39f392263a8394f93087d26dad8b60ebaf8aa94314ee8daa05e2bb82ba799882128730104d55b6a9bf7ae7ee14d47eab9af170fefce39988bcd165fbf6b79a9242e3342bb8792f9f696179660ed717d7e3f0094aaebf23a5d8a52cab8bc782ed487e495e0b81dae2627c0aae435d82252d4cba089f55c60d6c1de92de2e474ba136f27a467093dfc964afb6935582eb5515099775336e5c21e5c93133f04d8354c424329a5aa8aa6bede5d1794a478e2da575eea9ade174bbb9f56702b9738804f2da29dd57ae930b114ef4b01b6d4a890cbb039f50a89e4955c5f5ab643f4a7ebc932da9e178ad0f7ca4d5686aa4ae59eccee5fae83cb279dc5e08cf08bf229c577aea59252e38a2958b3c385b2b44fb253d742ec285e5))))))))),
(br 154
(br 182
(pk 9 28 0xa328cb4c954df15d9e66b76436585adf3202775d8da15d0ecb2d6159b3c7665b9c6df50b332dadd95546cb09d0eea6599fbf13d2a7edc67a0fa1d2a15d27255fb327ef7ceabf39deb86257b9f1d042ec674586bbab1cea03755a77a4a3c70dbcdf709b5fcb6ab99ab3f14892add9736db3aefecb0beaab66fe194d8abf725546cf2466ba3e08f6e1cdda49b6ab8fcf37b518d630ad0cf76a36588ac700fa40beb6aa8645d38044606063bf69b9d0399ed86dddfa0b94b9fefac878f70f69b7ecc8ec4333a551fbee64ee4949d156384d7616ae7d7c73ce0976c8a054675e11b57375678673733dfb329547cae24b6466714656b7ddb6f36132debd58fa0b94366ed5433a295cb557ec2e555db6c30901bcc330cf76fa6d3d0d84c135524bd8dbb9a8c1f4384ec35fa8b2c3b02257b9fec43826056d7351f37f4aecb26c35a185f89b6e44a31dbe5843682e5514aeddb2f3c0cbdbbfaae230884d0d22d392405fb3b8863b5d8ea0740a2ac7dbc9ed0422325db7caa5cd278e3bcaa90aac7df29386c48274651f289533f13ac278e71c06cf95ce38662568ea990996b4e51e3aec71fc5464d96b534f97ae19076336fa9095d)
(br 230
(pk 8 27 0xa792e3cbe6fca7ed8f6b7fbbf60d87caa2d6e8ea015146037e0d87633b6fdb3a9b89d92f35b8c15e1cf93aa8dfb076eefb9bad72a89c7b5cceedf3efca13827557ec1e5684e5d2a8d5cd88aa4099bd708cbf7aceceaa59e3baece99c7f353d72464bb145132aa63e5bb6efe3ef455e35d3925ae9b1b4040889dad53ad19cbfb2fe9e7287dae5fad057f928c36db72c386a89fac2a96a9aab62309c2bbeee39715477f233d6be2b8e6ab74b9f4b4bacf6beecccbb1b643e111cba8835797e573099fd521aafd8100476db6d17fca82fed1985552712f86a39128ebe1560eb8cbc2f9b7b312d6b)
(br 108
(pk 6 30 0x5ce57195121fae5abf4472b90693923e7d3a8ca88c9e6baad39554f58e876abbcc26e3a25887b8ecb82bd5cabd14a61ac6573012abbf876137563cd72d55d2af3493308fbd24301acd6b)
(br 70
(pk 5 15 0x1ff2ad949e3aeb70d5230699936f3495ea6e80dc6b3)
(br 124
(pk 5 16 0x16e53d65a826d57d66f46fe359f56f09a18673b8960989)
(br 214
(pk 3 4 0x26adf2addf7)
(br 176
(pk 9 29 0x3d83fdcceeb54f64d72a894be72cb4c39e02fd824eae50145209e237c96cbadbaa1f5bc896fbc47772afe8c6a89a04fbca969c6a81efddcc03d499cc1b54ef2b9afc64c93795a6f25b8ce1b6c5ddf1ab9b336a3d7154fa3ead97034aaa325dab4e5a7d3f6e5b7290edaecfdd915ca0effa29d3a5fc1b1cdd524f074f0641b5eb7d1abe225ffc97e42020afb6cdbf65ad74bb766128efdbe07bf6025a3f72dccde54f6c909dcaf97f59e11eedf73aada5aa33543ddf97eaac7dbeb997ff2d737e5cfa8721d69177624bf6ecdafdb94043629556f8d54bb5c4efaccc519d5140f439af01976b81bfb0f2355fbf93e5692ecb7ab63aa9e13aabab250d5450aeb78cb5caa7a7536885ba16e2a5596fd9a76a3f5ae3aaa9b57377f7ddbb7540c0e62d377e54602756bbb3b4eb66b89d9556f1fc07e78b55e03196da6e23755f743)
(pk 8 30 0xf6cf618fdc5121385704b16d5f7916f996c3b1225c97cae7306befe3f8f20c5b93a8f88c72894bf9545189bf0e7d6d3998050c09735e666519fb9404f5844c519e99821ef284cba03cce6338975b2ab0906efe3f69f92073eb0daee81e3d6ef96dc6f99a8cb522cb7880f97134c901974862d25867d70fb84dae33f290c6af19482befdfd25f6d27cb30a900899cb4622a565db25698554dfb737c3b1aab9bf61b913975eccb557e21cbfa32fd541f12b314e148a0905b4c251f2bd04db963ab7acba8f658961a026db95728b6fc0406b66ba9ebf72adddc65730ed475f))))))))
(br 157
(br 139
(pk 8 24 0x16bd34eee0795b154661bbcc8bb3bb68daeadfe530c3dc3c2df6bf760eee5ef7f4580c0af701c8a016f8b6ef947ee39b688925a3f01b5e6d5ee5d8b5e87c7be62d946df5f9462266fba9e322dad79b8e025d80c025b26d0d6651afc7ef37dd638ca1427416117cea5d80b8e0f6e05bbe2d2c435fe1831d1b09cbfe563e7a212593fd411eb102330c2056a9ef0c4213a8eed2a5ab14c33d32199e43cd2c0752a757cafd27197d2554b0ce2988859dbbb763c8efe73bcb6331312ab5bba3a09dee4ad12fc074cd05effa255ec21bf7a0381a300fecdda287c7b72b6a9)
(br 143
(pk 8 27 0x47466870d845e70184c2c44fc309bb884453d976765bbb0cd24873df7866036bcc8765af8e5107519eb6d6dc90f229dbd333dd37c793065b0736e5c36f9147bd0dd3b0ce85439134a6030da5d457f864e87a21676e32bc2be183c7771afc59dfc707e07517b0e18c5ba4b413038f7bf460d83e7701c10a21f19af6f52ee39d4063f466df1ef6ebfae450eedbebd749c26c219c874e8e73a3df784a77e9c2742d2c3a82e29ece5af46cd8fe7c8f2c33da96f436115cd198f9ec36423f88c2c1f44f771ec861e45cdcc7d04c5371fd0ac225d98bf72a5f786366b5bbd9d07c1d619c86c66df3d83c518b0ec363fb36a5e9c397bb6031ec06d70741f04e19b98a876197229df8e1cc3fec325101cbb6a9)
(br 121
(pk 6 25 0x14f1fafdd77ef1e48eadee43387353df2af9881e77b349d7b2e9bf0e1fae557c9d1e5f2a7a1c6c7a6ff29f813df1cbbdece51b43846cc6fc2a5bcf34b1480fbe03d9dbd183ec3)
(br 135
(pk 8 29 0x2db707fca3d8503e2954e0c7efeb4e666fb9724fbdac0693036a2f50c4e868b5988c4cb7c53eff3a3f85a580f21b5ea5dbc52c8dbe5b312744ee181e1b019cb5ecd971576c85071dc0f12efd9ca08c703cc7ad377244b35e5a79a6caab1c46b666a96217a52d44ca4edbb3248ea2df95ed1893de7de035996dad0186de95bcea972dc1d761894526f57e03f0e5c6a976cec42db03a8de6ef1300f851092e19a5dcbd8f7de10e766d90c1c33f27ca684d41332d57b779890e8c417b42989241d7edf2db10d98641a233d26925cabb28acc6d4833d6bf2d88c19d8b4eef2d1facc43c30d83e0358e2f9dcbb427b363b)
(pk 8 37 0x5a71c335562070ef0d9d885fd44f1ca04e33311087993b91decd4abf7e5bb349d1cc381f465b9f85f1ab4b186aa1f7784521723c91d49d6675118760bef2d90d638163389826aa5a3f8f07fd01d9a854c30b46db01dfa1d13de60fb0d2f6a9caba40f7c83a876107ca52ec3391b055c30184c1f52d29a4f0e3f0da0abe7289e8aef3d195fdbc0e9ebf61398833daa45855049a5d334aaa5af71f93af34b83e5a89eef5bd87bb057bfaf43fd13ab7601ecd7e297210bd43ddc29070225a4c1ca90b8a1b3d33394fc4d2fdefbcd781c4243d3827779444c7f5face9687a303a8b013b8e74e49fbcbaa43746bdc75f943a279ebcc7e3b0bb7b2284ecd13de6ef4396ba58fd55c76db0c55972961f21d4b0ec64eedda4f6f01ef9bedd)))))
(br 139
(br 169
(pk 9 33 0x4ec853d8c74aa468de93a87666bd0d6d3976123af94f39cb0bd06b3c7e3db347f28e52d8845f5e4e51ad6f1ec896624727b0977c17fd0701f4e0ec9647c9e5803fb48f788cb380f725a783a1587ca121cc669bbbcc5485d8f2ab8be2319e56bdde91798766d0966cb394a3ae382d6629721cd1ecf088cc1eef35bcd49ba9e2475e39672ede91f88c644c778073dbe66876bdcbb798f7c70896fcb32fb38fe0ef4a4c612ce7b11798fd6e7a662958e8e96fe711eece51c966b58382e3cc5be957a5bf9848f5b5bb5bcd4c35998bb3ade126a2fd199685023948f7866b3873cab33109d3752659d5661265996ed1d008e5489827c71d56f09cd74fb2412dd9dfe765996c36e59c137a853aed830f2de88a44d4dadf07c242bb5e0ed7613012ce0952a371e530cb5e7d335b61ede8b2ec12e509c7e73de0fb8eb46d89d120dcb429a84d298299b9c8ffac07cb0ed8408648c12b4b3b714eec94d6703)
(br 181
(br 77
(pk 9 37 0x38c1e9b9346abf6bf1e5afec7d09eba449a0dec42af84e3eb0b4eafb015433555ccf23b466ec0e139d4b7e245771ecb4be67ace2ce747b96ce0b41bf66ede8f7e9039deb6af8b3ebce7333c47f5ac5f49b3dfb42968857e4d5981d7728dd4b63ca3dc0e3b1ec48f47ab4e7326ecf427cc8a336ed664333cf60e91d1fd9b33e28cc5bf6036bce752612ce1d4f20bdd986f6cd8ff4651bb80f12fd9cf44523bd15ac7ec9e6a757ed7e73bcc86292d6bdd521ac77a4eaf5b461b3c273a8763fbce67bd5ee39f166e8cdadd80df75d9de3db4ed7a890aef57daf479d50cfba888492ef4783a28b5b8c9e2d1eef67a696f571facceb10cb6d79d5a74517d576ec77427afd47a9e8503e116f307946af9dd459e332b84d00ee51e9b6ede8fc33e701df425d980c16b59ea27905b7a167751a4ccb08ec3231f756ec596bccfa07138138387695c75739aa1ebee64b75da13d45852ba96da3a9ec4e58dd8b13)
(br 87
(pk 8 25 0xbef11949feee58933b94a1e1efc7376866a0bbc057f75b59e25864ef4b02c7f79dbb350eddecffdd01ddd26cdd19461aeb1ce5239c5ad81eedd899fb1a98a8b367a5b0bfdd331e88c4367f787612eb2dad147765b81d59dbef152c3b5119bd2da14da3d77491096dd9d93c1a0369de77dd0f198767d6edaf55cbb5a77b762426de84ac9e7709cc82703a2ceea51d3c57e5afd84df7038c96d97e665957fbbbc95d7614e5bd2ce2309bf63bd76a5f1c6267d50d479a36ecda071aa2ec521b723cb1f257078644e5b9ce6aa3c079f97e5fb94decc165b3bf9a3fab8a777962fddc4c3993779bf8d552c0e6a5277e3813ef52c0e126aa2771e557369ce53fb75)
(pk 8 27 0xbbe3852e3a3c6b4cea7876497240ad660c01eb851f72d299dff75b83b5b0686d770dac778b3c3b2db7d4642fb8c8f27b3e8347f082a6d79c6652bdde946b39a8167af3d19279b56b28dde897bfec5259fccdf750be79f55be3d6d6784af703c518f7ab3385a92149b8c713bb73be4e6a33fcce706b7c3f5eafd368277ebdc2467bd527994db9d66aba8fa09b687fa335c0540858e125f5b8178b36df1967a88ccddb5e382fb0559ecd9d459b5f70ed7629d8eb9e67d5daf7670f264f60b5b068a40ccff379c3d5b3a8cbb82519d920f6a56cebf2fcf21285a14faf47d4d678846aaae2f80fee05bd1976724935bb01019dde6bdc253ac0f21df308902516212906a8d84f62f93566355bb097673b808f5f6fd109eea33472c1c21e5ad)))
(br 187
(pk 9 28 0x124039d758444b760dd198ad693b8cfde18b75b16c07913d9c86757c6aade64f6116ee0bfb8f22d8184e228b1aa3ca96ddade572dc2d0c4e817d625a9784c3a72dc08c9fd0f80d2b84e35811c27d47495c0677abde912c3b5ad260d23abb08785c60313a79c3cb3bcf601877b6756152c2f9d6dc1386ddb8fe60c3be2598e5ad63f19dbc286a84b43048ec13cae0b020ec0dc719ca6612d1dcebd6df12d26b5e590c46025a5db8e33b72dfc44e8676e02430edc76f86cee8e96e64c32a23a7e8f52dde03fe2277adbf2b987bb0586d6fdb7a2140a8c22bdc1f450cf760313073519e0c86073d2fbab1c93f1cbb19e2d867c83996ea66add9d1bb7b1275aeecccb0249cccef3d80e6e3bc7e86749dec6c13fb1ec23ddcae51f01bd219c35a6ee3addfb2587b163d5f7563dac0fca60cdee9e7180f4693976ceae903bcb12c6c66db2466e02c40d839c67b1694c1d274061371cf25aa51a1e3233876f33e8090c1f03827c724f6380e330ed5e05d8eb6099ce9169caf455f7475e14a632739ec0ce380605760cc500c1de601be8eec5372182d7694c777a4772dca9)
(br 178
(pk 9 27 0x196c259c855242f787632148385ad4bbd9d17c1c073c9ec6423e77ec8ee1a3d2b8337af365f89e66a8cb2ddbef895c2e396a57044b70c7be24aec3cb33b1e453fbf62bc2b96752dec6a80fbe024bfb7cf6fd84ecb52bb4e0f752c665d87db62c0b308f612b6c279157c57efade29b583bd26f99788ff96332ce3cec2b3976cb290275cae79cf3e58ec01d5eb7e59e8766d1aacf1996ebb78967198a37c6b798054f1c8e833b75a3665986ea1b3504429d83db8f223a3184eadb6744b0eb8764e1bbc270da937ff60cdb254b68d408a52a66f7cc700731f09aa6587c03e59488cd4f43b1aaa5bbe28c86614c542b46b38fb94838b394d1b762343de93d011aabb02e8ebe61807e1d180be41ff114bbca365b3603beafcae30abe3c8d56f9d49b3503eda2f1e88af6fb0d0ae58fea266c1e0e03b3613c516d245b8537dd69b7a52b8f4cd0f0591a965ac367199f4e6e1ef0cdc55bf0ace1d4beef3ea17ccb7b76b7e3986b75a6d8fa2c7607db4ecc86c9a3ced2a03f3c46e34dd6a84e0f9670db2c09e1566f307c372209f6c07e3bf6dda908d0ac35f77)
(pk 9 32 0x789846e5748922ee131f9ce09b5fc5b3f4ce8d66df9c7b1124f84fdba8fd639fbf4a3dd220ee57123d83f5ef3a8f7077fb489cecd934273d0725771c0fbc228fe13e5996f7de85495d2a3c9346427a2c33501f7626812d3bccde67a738d50f806cf6d276182d9bde95d2a3c8966c911392bbd39c6a9c92be11f83341c49c9ce3543e0b2cc0efd897984c05d51993479393356c95e4a9d0a6a787960ca32980fdf09b84f67225a44166681bab8362cdb110bf44668758535a6e92a548bbb2d5c30efbc499b617a4ae162fbcc2726a4acbdfde4330d1e344ee132ddacdf851242cdba295d6b13bbb08b360f9342726b019bb8ac7c0e78326896eff8479376e4e716d2b9aa78c8966c2a3457719bef3b92beef8e6ecf1e3bd0b7dfe6b3806e2c8844f6de429a4a032cf2b9ce3554f1fbcd450a72c393)))))
(br 169
(br 182
(pk 8 25 0x77963dcd789efd9c8273735fc4b5b942759ace5a3323ddb56c9ba0c247e48eed8f9dc66850cedb0ae3f598939c3b04ad01f2ca36163fca6d3b0ae25b692a0ae257e6d610f9bec48539d6698e83ed92139e94636b39bee36585751876a4a35d2cb03aa5bb352d42b9eb2d71e092a8da12a436a9e314cabc416cba24a59b0758e03aec27598ef2272f48c35232266ec8e8c0ee8f4e2e952957882b89db2fcda36894a96746f1750da25ba2ab94e512f110946f110afcf4aa66015d9a777374073ba09dbc435a72e5eb895c30edbb30d6f09d2ab339a378acf9d01c6ee8d66fde18e40fe22bdaf72bc75ca36ba27ca9e2a359c5d65b0d496895773c794fad784d84952dd72ce52222d6e9d6c2a371cb4dd07c48b)
(br 140
(pk 7 24 0x3f75b36dd80936cb2ece50706adc63bee6acf6eccd78dad6f58e95e5d98a532cee5c70e5874611013338eb75a167732a39e30cc6fb9b5b8cba2deb1628f7d4929891745add6f1269ce92f29695404bb6ed29b5dc71994a55c873094dc4bbf)
(br 161
(pk 7 30 0x368fd191fdfd07019ddec7b16fda5c2613b8ed6334a6624d72951edd66fb909c9a5d72d982159f18c7ac6c0e9b73c13af6976d088f25526b3b4542767be4c69e31c315586958501d2d62d5b5f2b3b275370e6f6094f43e1bcb5d22741d67ae96fa530e69bd1892e5a9ef95d29527529a14fae372b3e2a2a99df892bd9b40e6f7d624332a8344ed1b2c064b)
(br 123
(pk 7 25 0xb7bfa57866aef3f29e72ee1993f3c7bfdcb15e10f28fe159b1fdd9cf38b74dbd7f47f6bd9b5b04a3b05b2d220421755541fc2de96c643b770f45fb7767427bfb7b9d66682e6ede4338933ae58f0712d2672999664775cfe9ca9d4f7058947e0f77a44675068c89967)
(br 119
(pk 9 26 0xb33af6d1e06b831920deb89d2176f94e68916551fbcc9287bf385f596699c8e8fc865d6a2bfe73cf956f5b3cfb606e9ceb626d98b947f2eb3dbb191fbb87776cc7acda5a9284a15676d38c9ce3f788d8c366f240d8f97394db13679ed9f457a198a6e7bb3334775569df71f9763956c4212db6deb8a8ebc30eeb66db76b9748303f1e6ff284977bc85beb016b8eb0d3249030da7deb69c7ddb3d1d9e2e50b01bccbb4ab5c24c43b19c729dd279cd128ef9d884d40cf2df9b52a339d6e3852d7861cc6befb95e26d35f3b35620fd67ca9d05f9c3d8c7495f293b1b55ceedb10974856752599cdf067e5625fb950a0d3f033afdd6f672ed8fcba4d15f6672b57203767d662e51adbb0ffc472bd975bb268346db3612d6e5d677f3db99d2dc79ae95030cd2754f3ad98f7370fd75842c33b951ede448380fcba14cd53d85c63c9cb7e1b0edd7260733963d299e9d50a19c7662b5b4e5571adc1a4b)
(pk 8 32 0x362cf2e936f83f72a7b97c308c7e5b7b599ced790c2fb51dd27823272e5fba97e362d8986642db0edb46d071ddbfbb06b2a9d59ceb2ec270af404aaacf7a03022aa54c85b03ca89d91392e9edbeb71603e0d0f622f107c1b2e325ac6de8966eb8e9369caa032ec3b19ad0f4b7e26d012dbdc14f9747b6a144b49884bb1966d66eb0103bd2ce3f69c06df6ecdde502d697659cdd6ec7a0e6d49255e3ae2cd674a8ccf66e9689))))))
(br 178
(br 102
(br 135
(pk 7 20 0x1966451bb84a8f7dcaf1dbc4262100b0996a4267bb65faec0d6a554af94e5acc36a329268fd124cd09e75657e522ba895f2efc777a4affb0af1b55336894621d12890be4bb3be79b254665a9b1c22e59caf59bdb2297ef68b3c57f3455523973c08aa663f8df69f2ddce5a3b7)
(br 143
(pk 7 22 0xa31e77de76d9bee4fa6a51c8b5e216457edbe332e1ce3afbc42dd1c2519b796f66ed857e3229f909bce1f2573f99642bd4578e798f999b6cf59c77fd8439bb0fbce8bd3aae921d67094bfcec7af678e7b3643e59e22c359e34677d7)
(br 155
(pk 7 26 0xcf3eedf1ab8c4e915bc36617d7f4b65d7b617cbacba5b7f5be71dfad924ae36914f7db1d6ff2c3b2445be5e166c3b10bb944cc6fed9dcf65be7aa86f2aa7b58e49b75ade2fe85b979a7284df296c26cef6c7f3ba574881efda15678ce29223aaab74cb32edc090e73585570c19807ac9b66f3cd45f4533d763f99b017708827dd8d3b7f40b874916ed6b39f20ae77cfa3)
(br 123
(pk 8 22 0xe5166bd4b8d4f5bc5e780a15961b30b5ccef7d9b7a1a74d83c3672132ebb8b6d3909bee50b6eef514ba3cade1b2ce855b84e3ee5bd864766786c3bfe807f29fc61e79cb8c271fcbb0e455d60575bdbe7b39ad3e1f94ae813d6e8b86619ee14e5873e6be7eecdc706e68821d39cabb7dcd5fd438ef963babc337c9ca52ba9177f49cef9e109dc4c323b30e8852d7cebbd6e4dfdd124868a77dddf9967acdb5eaba44ba5797ea44293adccf3f9dc52b7ddbce59d9a04ef9459f7eb82dcaf42705e58f657f1)
(pk 8 31 0x2d915a855d63fedca4dbef9e35d73d924227a4d6edf2b3835992ec3b71c3940b5cd73d445849ef95c0b7a525d6768735036ee274ba6fbd21d4f2abeb7dfac7395eedade431dd55c211acaa3d7d6766ffdcd419cbaf3353bc56ecafb737fb38166fdfacd4f8a6faabe49d353e8855fa222df885f21dd773d0f87be5d797e4279df097e7ac7cd4f68703f6f0c6ee8afc9d395dcf6e3138ee29db1483e852bc27916bffa616ecd5b66ef7c3dc261675bbdf03cfa5de537e8e79caa2df48f78ea7c81b7bbf69ddd9d9ab5e1acd7aff3c7577c3b17cd4fa7e0da757dc6f951fa23d3de1caef399e3941ebf77a1c7585435be4e56a7a6eddf7d664552355d396be5fc8bcfae37f5d7ee5614ae4d489cf8e58b60d7bb269556f1933)))))
(br 110
(br 117
(pk 6 24 0x6ae197db08bcd0ea584d6f7f41f12bd17ad786a90bbcdb326159cbf6a2ead6ec1b1396f306c37f4b4faab8cd1945be1b6ecdb6e61afc36db525fb7de2e3b6c26b794b3697d7)
(br 97
(pk 6 20 0x9d9e3acb3eb8772a15d5f42b0809e2b4ba91123e313cc32d7716a575d2913d9cab39aa2deb3c381e1b354275f9dc9d2eabe15d226a89e95cf5decf255677d3bc65b43eb6a9)
(pk 9 30 0x19be530f0985b5a72dd2be7669e1d22d78cfa35bccdb0d1369aa0f85addb5f11e20f42885fb2d974ee3289e8775af766d6f368db6e9107c6aba8b743935bb5a755bfcc5bc71b4a3e55bc1f1fc65e84c03ceef5af6148b8eb7879f35b51eddad1689ccd43cb830e1cfa6a83e57942bbde7ca133db8ea26efc4652e7ab7ace11830e7f2d10166ce0d22da197dce519ab84d9ba31cb2b8ec5ff29b4ba9161ef0c90844f2e9abca1b4783eb552213adef359c32c2f37783ec3012d96726a5fc41d65cf6bf7a43b09967335d5a3bb06c7de5c36b676fbaa02bbacd8c8ffca59de826f16ecb3ca84dad1cda346ab947a72ae922dcd8b59a954b9e8b8a07714659b7dc26d381d9de2b8f94b67729f3bbcf19c1db6b7cdf24e79719bfafba17ddc349c9d7ca1e962122c28bbb171fa31b4270200efb6493ac20fa1d9dbe5bbd78daf5e6fd90b2e59c21950db8e3fa917e04e0fbbe2e7f8ade5d57ca5f28701e63ea41172e1974f6d3b36b799b1357c36519521e95f1a328d6739134e48c55a7884c46d3b37c7d7)))
(br 174
(pk 9 33 0xd5114ab8e2d9d7557b9c79619d6388dc91ac5ad76e8d38b9711648b5189a279ebccaa706fba2a16f13e4bafd21d946f1369dd2a5a6f32e38d54339cb885a73bb8ea41acfba71c4f7dc3b0044dec3c6bf1d43e28a4f36ed0f4aaae357ada70d6232d374aa59df76f957f6d58e88cf61abc6113ee9a139c1a57ad846486742b9ed6aec9275a749e0d63a2590c278ad9ab24e359991f38ee4668c96fb944680a9d70e4572c7bde4e531cb3522ffadc73973b4f4cf2e5fbc58665f2a54eecda8f5ce5e49967dc44c27bc34a83e66bf665ebbaa232ce04f2ac3397ed49cbbb32f6dc728ddc49f2dc735d3875e14bb9444cd5a22e5b3a6a8d39a888d72cddf1dbe335cc39ba6bb0d4ff1169b1cac36b99d7a526d51957cb375e7153069b3a1ef4beee3a9219b45cacf6599d31dd543d13cee518c75235aba04f08e4e99caf0896724b7f)
(br 182
(pk 9 30 0xc996a48a4d8e4d1922c2a367e59ebe5fb525d8a7764339265a951a1d9b2ed86646ee575a26cbb32cb09d0e4d6ed7e6fecda27b9252fdf297495e44445add1d865c9515528f5ccb1479d32358b33daa884dab7855a3cf08b6cbb6ede61d852da044c03f94aa1b55cb3394c898232bbee66f89be52a395248464ae66ade394611f1d6712b9d06d7e13b0d666febbc72c1deecd3e79f8310e8fa1cd3e1734ddf1cfa07bad33ce6e1acdc6916b9268c6fa6ae8b351e166dbb28dedfb07d0fca0130e8d2a5d6ed671bf465d614383e59cbb7c86dbb0af9103f2dfb71d48a37c967cd2aea3c72576bbdb4e59fc5d661771ed9a4d5f8f7fb32f8d9b098af516584d46bf3e9ddc659e5451f2c397eba1c67b6dcab5f2b976cb3bacc26855fc880f4aa9111856a44ba873db8d9b26bacee95c11d76e8b)
(br 238
(pk 0 0 0x0)
(br 86
(br 206
(pk 8 29 0xdb66d86c213b25459d436089b6e516f41f32ddc32dd255f46df332cd51b40addf2afa3ddb4cf53b66d6b1b44a6bf4e0fa1d774270d90f2a30edba8bfdb910f6eecf35404a7b942c9d09dfd439d5b6cf6e8dd10db59b2e099e5deb6a4563a27bcc2c6a898bfcb676a4db1ebcf2f5c659e80ed8ee6a884a464526bbd58e89e2d9d8f426bf33545a76d0ea0477be6587797516d1b59a212d5504caa3252210b3d6bace2571d83b52d767aae67f280b5e0edd56f28b68d515e861d2bdc33c76ab88b0c4243015b94e587efdc956180a89b5e92b13c7766b7c361d50c4e8c51cb2ce55799e9e79735e54271d4764a8f2c7cf5ae550d8eb96a453fb36f943a8ef3c75296d1966d0175354975aeac5)
(pk 9 28 0xd59fe2b7afd14ee6d2abda3af446e6b0969174e772887c7baf17474b6cf159c6db700f85e5970db2e026bbba911d099aa78d19b6f135cb2672dc1f0d5c36f949dc64afc733947b81f8fa3e28d4990cd1932ff7256c7248efec1c4f28d8640aa679738d9d3b924cdd7167e681f2cf13cceb7459c4355d2f96a3b728c2740aa90d56752a7e8863dcea4edcd71ac724a27f292c9721483f4e352d16e1adca26a9afcb66c8b2a59c7dcbed7a332daf5251f69ddc52cb03ce62c5229e336811539d66da72d374766b8d701cf518f233e2df0d5e57c9af7e2abb99a3bb3a850ed22c2870dafd9f2a6d65a3dda71f38f809b407e5acd63bf6a41dfdd6e3750e36e2e58ee86d9ba3a5cd7dd36f4f6db777d3abcecfb6735396be1b0e6fea3fcc26b788fcb69d6f430106ab0153dedaa90ab38878f47b84df7c32290d9a2ce1b9536d97af394afcaeb834edcbb68abf01679ba3559ddf0379e35450f8d53752a3d6d33cf5f7b79cd130af2d567f19717ee5136af3d618f90ff88af772188a91578256acd8f73c86da6764ec875bb365d1efba2795465275a4b))
(pk 0 0 0x0)))))))
(br 135
(br 116
(pk 8 26 0x3cd689b334b3aa2acf724a5dac31da9dd372d89d67bf612c3a41ee3294d63bf70a5dd98d4b6ecefb9f59e722633e142666599f93712c638674554f092e9ecbb5ac7ee4b3c6426330786624f16e9e19c7f4a77eb36107c36649ece5254561421d3fac63ad51f8662583c1fb8dd74b599bfb92579dde65bcb2cd760687e99d6c0d19d25b580cf0a66169d49767378a1fc7acb19a2a4078b4cd4b95cb33d8670f7acef4f1cad974079f90a7b1f9ddd9e9619cf08afde14b6132592bcddba215dc640cce80f338f)
(pk 9 31 0x93c1d6aa4eee3af2d9fb6fd94f5a3b825db511e4cceb231960ebb7dccb26eb6fb88c7e8608fbc673ad667555c064324bf6fb9760d94ca796d2cb38f28bbd9629e0f31c339ed272e9d737395fab5aae0d1bf7efd8672ffbc7e013f4926dd5d6b24efdd1f0bebb28d8eac9073f71e0d3b076f8fd7a446cf3c89ba5996df47fdcf310a22b4ccc9def68a8c8f20d26d1e94d4f7186730d1bf6fba15679ad111886b4ef51b2d6ccba581e6d56fa6ccc07bf49bebf80cae01c26d69ba8f30ecc76651443bf45be73ae13cea1fc0934256783b77257336dbd093a6ede50ae583934339c9681e429987995c4bb72fdb67d01a2bee7edb664225d898257cb076fb0b5e5b12c661bdb7c807bca34b1172d2fedfa3118fa2251032d6db01326dbd01d4b3f985b60e896ef1fcf5767eecc0203d143008440f0a0ec66fb9779e36c081d668a7a5d89a9))
(br 155
(br 140
(pk 6 20 0x22b8eb54651fb90c3b1b6b3d2cbb0b296dd5fa0b52f2c4328d2cbedf39c263f4421d85d167b5fc259b1dd6734ee0dc719a8c1c074d01eae0681cb76b)
(pk 9 25 0x32eb73ef0a16f9754ddcae0ec86210b75115e29ee0f6a6dbd87ee7098eec37d24f8e615171a150ec26fbb8e333df9836f14aedf12c85b36e877dd8096c1c3cb7e960b6cd1f0a164ae12164e8ccb5af52f0e79bb0b6d9f46183f09eca2ddbb9bb5ac089651a5acc6eada480f967e2b586751f9dcc32bb8c16120728b55ee3f71a74282b8f97619a5712cbb5ac0f6eba4f6738884b336ddbc48fe388e81eccf16af4bef441685112cf0c25cba96b397bbc46eb8c22475873ce701d26bb3e80478baeedabeebf1fc199ec325a15375b240d6a16c20fe277e273ad1ab3c2f7e1c2d2ec0e223fd19b61d90c5b10d1f2645a5bb3b762c1d94b17f71aad135bb85452e29f7935b96d0e21afdecfe758105bbb3c43e310d9efbd18d7cc4375a8d1e874279c8fad66ddb925e97d1a87641ad55bb8dd602496789bc7ed92cbf450ed2771adc042d46e4d9eedb64903d6b022db1686ea80a3dd57087140f4963c16b60bfb9dd6621d1896e31fbccfa1a511d62d0c3b69d764278eba27597e6e51d92bf49b0bf6b55cba4d2feccb3162dc783895c1c4b79897db09d275ab6603aec938f25df486039a8089693acefd7e9e94bbb945256b03cb))
(br 123
(br 77
(pk 9 27 0x196a290541d7587e5db54ef5a89efb80e9e4f40f96602b9e879a9447605c9f7689e94de0c783751ead00f63ae9d5773be6e55fed633067d68b9e12bd22355cd4f274ed75de3f3760d35197deafe6ec1ccf2ea9d8a3962111bbc7e536383ce1199a9fc9eeb4077a339b254f51afdf84e17cf40b19f2c3bc5523357c128905a9d2f39de0f09dec77678f62cf4a75d9b21d1e3f52b9f46177a25d37796cdbee2ec5f67bd14bee4906aae5b751bb8adb9672fc13a1eb8b5ae492af140e67d10cf673d2f739bf1d5a21a667c982aa5bb09dbaa95c426a17ddc7752df7cb14c2a3c52b5f78a3bb75438fd0865f7a5d174f45ddd969a76a515de784d83d4b2e885f745d71786136880f13dbb05bd5fa84f17cb65fb5ed65ae1409ed6a7a4a858f0feae393dcb59966c32582c92331d7761d885aefb976bfeff1)
(pk 9 26 0x1fc3f89bde44feb4294f52276b33566cc3f39c8a4f2873ee52f107679a277a279fa24f86d71fdaf7a3b913efd86e5de8f24b363cbbf876437dcbeece293206b5f44b57ce6bbcfe2abf5479e899beaeec5b511e8b09c05d9daf21944cbeef38f284f59aaedd9ae58777a43598fd09de761392966cf3eef3cdd9bb3dc324bb387ee78f7ee19bf198f5e7d70ceae35f7cbf167f37627e4d719beebf1fa6a6bdee1d884647f5d3aa7b07ecaed74d0907a3d4b42d15f9d6d752d7ee42fe61dee0be0fd7f093d1db3301542bbcfe7784aff7607b91d755bb2d6bbeea5afcf2cd86be1bd8922d6a7bd8b11d53ccd0a9afaf07404ebc2e453bf397fbb7792b83d66376eb268fd42ae31e4eb475cbbd4f59e3e0773d48a2fb9e41d376eed921b3b383d639de92f39de243caeca3ae851de0344feea4f71244b36b30747933ddf865febae884f3c985e73fb76515a51355f976070203f5fc469ff74b6071dd74eceabbe80fd52aeeceea4afbb3763f8c7414ee8a6c92212efdc5d6a0b0ec08f658efb9367f2bc2579c0e5d6ed0f2cbf038083475293379d5766cbfd7377d9c33017a446ab9765b49076861fc33cffb8796ec7fcb076b627c5))
(br 119
(pk 9 25 0x1277af321a89d714d56aa5fc7efdd176035ab2990f2642853d509da149af6f903cd6d609b6b7b8f1d506c54ae8a8790f767be42770a807c9a2a75c9d0a51b5e135dd61e66e1973667dc9642b6c518a43166b4b012ba9ac53d36ded666dacc963a9dc34eba580e5c775ae5c7deb12cfbd2f0abe19d29a4e16f09efa0e7781c080e2506d74b721193ca7744a5299740e3b1ecaf6a07beb80314198a1eeb375baaf909dbbcbadb162f73bb3c056684fc2ef44f038fbbb6c912c42d722aeba83c94b906d0a53d6039d7083b258a6ccd73f0f3b7be610155dafe7ba975dd42a9e94c7d0d837c7d6ef12d4b1fb7e1c1606aec5da19156dbb6d9be938fc47c169208d99f719c5b25886b3ef1cf992f4b06cdb0b1773d2799f2758e7544add8b6863af3dbb5ee7b297554ec2f859dd63c504a8a2fb7f5c93b320e17664762d02f6fc5dda781e00aa142cba42cdcbf2ed9817df849a36cb70f589b9afef60347b9f7bc7e9cceb0b03c670764b04b1d8fe5301e1b42a9e3c8347e7b8f29ec27b47cb8f63c84696241bf0a84fbb27326b0838b71e0ec6b14f7bc5b9712c168a9e90c4b4782653253972ed7e0db3f1)
(pk 9 34 0xefb543dd59d6a8083d6645ddfec27f133dfb0e8b39dfe3b24d73fb1f167726ed746efc42cf2779fb1fcbadb59c6c03c4d7dc2c22c7c7955fde793cba259b01d7803e29b84e4d0da885844badd3eb0ce70f75abd066ebd76d9bbbe167374a266fbf8cb8474f221e4f3e81c5b6ec6a66210142a033bdba3a805a83f8974e1be61c33087de0712a5b0d9b374062780cd2eb39ab7c79096bdf2e3e7f8c29bb0f7bd4b391e5be1db8e5d42b9e7d074e74b80158742df8640e77f89399dfd6c35fb7d26113d4baecfdbb90f0f2b3b27b5e8a751fd867a1b3b8bb6eb7d4b5fe1288dd7a0213b10868eff103eef75813e366a592c3f7de4b2d84e95c7ea5e781acf6a07906ff780aa9677a6a9e1b39df0a8ef75d153d4b0f767a1407be94b0f802a24f6284d7a4e607c96789e43ccf75ee7d0e8858f0581d9b2448bef499df6b7583cef95c857752f09ce30834b667b5d7a89def4e73e8ef1e49611bdc1d873bc03dead9df85c76ec6786353d72069ea2df8f434ec2de6d929b8903bf1ef89e455991fdebab5c677b76a277874368745433bac25d3c93d2c1dc4f7b29)))))))))),
(br 154
(br 166
(br 108
(br 74
(pk 8 32 0x4febd142d6af6a535cab165c2779d93d1e9384433885251ff89afece2df48d5b279cc6b6f0d7a95562ba859cbad57ca5f403fc708eac32a3dbb9dfdaf01f15754081f613d808b35501ed109b7ce63f9f4eea53f4619778f294a3545ad50aa5586964b9b6b48a3f9aebade217553ef480bd16f556d8fe9535d6bb3914083fd735d567c957d49168ec4bcabc4925dbb4056f23169761d8851585d54b88ec804eb73)
(pk 9 32 0x127b377f268db9ba4fde4947933beb79030f7d693baad3bbf9f23e8f74151790cffd1de3b0a619c2fe952d2983b079e82e61528d529ddbb4ef5558e469fa2cd9d405852ad767ae65a211fd3dcd5a70ba2b6c0f11eeaa89e5a758b82bc398320cd7ae907492d383e41b0c7335d2a5a41a957372cdddee6813a55bf9570813bb5e2c377b7f0219c0c772a86c426ae5016bb3cb573456d81ef42becc839f005246abac03ed6b8077352c9e2a0f7d6aa07b6d143bce90aadfcbb0e694d1e78c9dc18e73dd85dae2bceef101aa96976fe9de3b356bc5e53f2545921aebc922d1bfb57b0af038ab1c2bc57971a8ec057035291d77f52dbb10aababaa35edb35109240dd552d73510ec64ed757d0eaaa66e897601ad4a8abbb58e4565dd58543d9c5cbe245b9976515a97254f6a2e69c5d50afd7841fa4a885cbb7f52e6a5aeb07bbd81503b457bd9e34e5cd5e0efaaefe06706dfd6f4592ce93d3ee92a5b64594bb5c64ea55268676137f7781ac777f754af69c5e54b3833d004f13aaa02174aa5dd558eb2463599d8a206b5ae3dcf9eac88cbb22b2e25709e9eca43b6beec6fee0c7069fce911f))
(br 116
(pk 8 19 0x3b45552b4e2ee58abda2a8dc5596101e53f89af0e529757ed7ac9c446f4cf77f350233de3177616d862b76b308b6cdb5f81ef17f59d906c2fbbd809b64cfe2a58f1476c83ed7bd1cb93ce2f10180b0c385d69e3b6dd9143e3eb55b7545ba720ca7309fd7b9f2c753eee30dec57f88747b4b16ca57a463dfb85cc2072a2671548a9b27df79a06bf4f061d2ea9ebee61b26a11f1199)
(br 228
(pk 7 18 0xd0369612b3e1abf45db7273aeb43d2551f77a4e0781b13c8c49eb4e68182b8d6cc36b7b6dcaeaa1e517a8544642de4037373c15d13ced8a619512ad61516bd51baa2cf3a462ad2ebccb3d67996ee7d0119350a67d9d6d33a46c206d193f47dd4dbd3806e4835ca53f7)
(br 112
(pk 8 31 0x49e9f99c34db4fa47cd79293ba4e013cdb89e4b268a4ecedb1d5faea95e0b5da0f73ed16c96bcdacb51d98f6ee0793e679a06d1f1eb367d4f974eeb78caedbc858e98eeaa4fe91d93f9e2ef0c0d22eda7c2a974af0edbf8cea8c3b94ca3069dd8ff59ec3ce6b69162a459281b27b36144f27cc81b47c1df55d4759e235546326cdbf9b4c182c94592c351f71d4540d92a4e7a79a87bbc0f44f4f91913fee190103d0ec2a351f3ba279da5d9a82ad11911d9967467744f36f5e547cfa06f541d3f712a46fba27e748ae452e916ccdb15d4a7af15bcb31b32cc8bb47db2439b6660ca703d251d2ef674afd1fb6bab0f9cc35edb44f1ab6e1e57b8eac7b361867aa5d8684a80b830d23455dfc90879f8c86a7cb5c75c96138a55e0c069ed15b3031d407a7)
(br 117
(pk 4 8 0x3d39e7eb7b09ecf52519)
(br 140
(pk 6 23 0x7dd68b73de943b36fe99e06d3a7c5bae1c13f6d69eb53c4c393dba9bee8f404f3fa5b63a1686aec78ad2ee8ccf8a309949176ee5191d901)
(br 88
(pk 5 22 0x7e8315cea9f1da3d275bdb66a53b3acf75547d2c907b80c92e4b4e0d59)
(br 76
(pk 6 20 0x186eb5bd653e7d22badb604dd0d66d009ba6d51b6deb92492e8da36dbd7e873d52865168db63beede2ed5d83b6746c7ee8e543b9ecf8c868ceaee6e0fc7606015b)
(pk 9 34 0x4d88a51e5c3cb4f5c7423eddbbc66c753e57a3d2707cba7aece5aceafd21f339a8be11f196ec518e63fb3c36f397465da3d5a813c1ead1ce674795e938b73a2d6ab64fb3aefee3add847c6576075e30f663b248f47f22ff43583997632fd9aa8ddcda2dadb24a60fe55e364a743893fb3b98376968b747ae3d1769f43b08c8ed7ea8f811e8da1fbaf2d766a028f729c651e93ac72bcb65ae6868cb01b656aec93d027a7c1dcce32956ecf1099fc465af1dad36a7d1eecf3bad996924ced45a5deb8875da3e59210eb68a6db329cd58327c09e3845b27db0b2bb6d5bd5f78a946abb4045dc53e9a9d42d7a2d76b51d89cf09836b94e5b6e8924f933933e5ae65a6ea8d277a0f76d93c7e5d1aaba53e5366f4abeff8343996fac265d1f34cf8a2d3ee9276ee1f50fb303dd6db7a4eebb1defdb2510257cdda70042e6f5e3cd67857247cdd2d32f0817d765b15da21294ce7d05927e0cf4255bc91fa3356745a6ff47cdb030f191db4ed70d6e49247a1a830875aa328dd66722b065381ecf49caf22ebafd3e9dc59bb9e39ed7a1c7eb1d4ce07f35841b1f81267419b5a70335c51f7f43bc5ae32ce83577d5)))))))))
(br 174
(br 116
(pk 9 34 0x137eefdf5a7d0f7f5fb37f4da6b675be8726b4e4349d9dfd27eea9c2766d02ab31f7475f293e1ddab5d37fb5984ef1658c8fb89e54e304bf766d8566e09e99d68b4fba26d3f27629ccf72b8cb486ce8fbab34ded98e3d093a9f59e77013af9427194ceea9545c9f094a968c8f8fbaefeea85327319cdfbacebeed3867bf1eaded39aa1e209f8693b6ec9b4a8cbbf8d634e19d1eeb34aa6c2e1ad5e0f53e94cc95dd09d9b1791f75c13cf0693b3a77b6ea98e172bdc6cebee1ae9e33a865390657a6710f434afa5c74ee14d4f8f065bad7788f654ee177dc554d9748c0b9b6468f0d6fba18530cfce60d5046ef2af1092d23dc86dd08e4ed59243faa2bfd2dfc59c5429baa19f8e8874f69c229f0db17959a676feac98795e110a6a7c7f1c87b6ec9d667afc2752bc5867571c3c651ed70b9f7579f77a592bc2e327af153f9a7dd54b3d577f1e2d4e3aa9182dd3fdcaa8f6b9e9aa6dbb331fba5176fcfbca84acdcbc9)
(br 96
(pk 7 20 0x22ab98d56df183edaa271ab6657efdfb7dc3b36dc72cc6b5a5391fd50ee35d190f08bbdd677518fd3e0d639b8f13cd728c8d1e3fbee2de3a38a4a6735d48348bd55cccccb45735c13d47c4699dd549d3fa70c75a8bfb29d9ee33f7f74f88d271ec7abeea9d4fac213b7d4add)
(pk 9 38 0xebfd8d55bdfbab557e4689e57b762cce51fa94d46aa8dd5bcf587533c6cf171b665f777f6785dbb659831db4e491d61e2e632a50c2975dcf8e034c9badd8d519ae80d3f65b3db657ad553c837dd272482e3b6ee7c0699353b90c771d879e3974dd6ec6a8ae65b6dbb5ab2a5f85533c77ecf64e6a3120cc3568330d38bfadb66d1567b27a3d270ec9b0b671db6daf19e6bee3339b13c1ff343dddfe2833fb87e3bf39f80b3a53a9e60c6384ab9885c6cb75422dd9f56f35374aadb0d63257bee0d47a19cd41b4e3d3e82ebf6f26417f3bd2518ec021779ecc3a9f8570ef6c37f3f4323037f3f0d1928157ee94ede43385353d274545dbb26e7c7ee27a943b1223a1ef9a0be0fb362b8fcaa4dfcd986b602a734cd9d2de5bb53c1eeefefbb4eb489e1923490869f556bc2bcd54966c25b61dbfa77f0ed69a82efea2dcda7e39965a7aa30d64906b8df711a279de568832356f9e4f47fc74f91f66d388cf1fd839895bc5a1acb1fd23a31aa7c86e311ae8b4241ae571b2f6ca7d7)))
(br 110
(br 104
(pk 5 25 0xeb4cecdbce7f7eed7b3b375f3cd6da1ca37a6ae3a0cba12efe0f769c2e5a5b2959)
(br 230
(pk 8 23 0x113cb72100ad1935e53b636f88daa3374b4fad3ff4830ea7baf395b4dd3eb6da74d9a8b652af28ca352170104f89ba49e2aae969064dc3c53ae3d374abc73b5465a76ad8d536e6c3ee6c2465bece9dc7e9ebc4daa33b54d90ca295efb924e577a1d7e324d5a3d4d8b45d4fb99fb2eeec3d2a969a95e87965141fe2e335fd67dcfa5509d9d4d46a9e9dccfdf09c5af16e8ced9e25f891aa13eec6dbeeb5cad75bcaab27adf52ae9146dad72ccee33d49d9554f6ef8f2e01049971fb4f7cd6be2ade6bdc735442aa7f6fc7f15405dcbf7a3da50062f2916e6095beecddb50d55bceaf39dda7013d71d736ecd5cb9b1b71494ede773d69cd65c12a3e7b3b6dfaeb2734ebe50d792d7b36b2642e60e8c3bcb935e278934ba77556bacadedd23)
(br 238
(pk 9 27 0x91fa27b3aa4adb136c82be6df71ca673eb3af7926ca59e7ddb609232ab76f1970c74b8fd3586b07bca64bf24eb08d747ecf5ccdaed2bcb4266e2bd29b06376779761834fad77696ac8fe67136b223321dd67449f732fc443ce19867e7567a5c1c41e521be269f7603f953707f2fd9d323f078d77663fd661ae9bb1246163fdcdd6eddffac47bcdb8657e175648c77b76bf2ae626f0c8a4db759b3da8f8f63565c8b9e1fa2b8a54d3f1746aa5d4acf2bf765a51c4fe30b1c8edcc18645cc8dda02a31e6dcdbd749da8ff24faea80f5bf1a3dc39a89c72e1fc3cd93373acfbbc8de65d6a0c76bfa115fa291ac70930694cfa5a1cd3381e06735bdfc46d72a9f46af4f9e35ce1e3f36c46cd9f5fd67e9c234184680a9646cfc7392e395e4d8347b3756417f61db919f77d1876fc616bdc4f6ed7f273bf8fc358d78e718684969c7b1c07bcbe9cd751f71e279374f0c7f8e72f687b9b326e94aba69db4cd8cb8f9246118cc4f07e3347644d12597d227adef)
(br 182
(pk 6 16 0x28fbd918a59dea81518fd4bca99cdb729928d13d9edb36913f9a4251ad00891b5b6ed4ceeab3dae5ad3a6c02cdf1c2371ee63365d71d2326cdad3969dbaecf24baa8361bc46df1b8fbb)
(pk 9 27 0x172bc65e27b2e0f1ec7b14c3a5c471fb8d846f136a8c7738935c77b1098338e1bc33e8732d087ee2d71db713e9e0b96dccc7d7336bb4effc7306a3521c723a7b6c0dd3ceac2a3ed1a9929efab994f5227036e3975edf75cda709ce3b3ab1df75cda7a783dceb9b1684ee3eec11e3e6bf35bb3b9fddb6bc307c7a51dee6456d0c9b56f6e8f6d4b9b8e9708e9ef493d180f78a9f13c29573e3a9e6acea8fb9246d39b546413d0653d6beffb3b573369ecbaa32d0b81b89f4f6edf7e51ae66ee715ca227e6f6c22524de5cbb6433bf70c7b257b9ae3cb9dc3a52726a9eefe215cdbb8f227864427f4fdc61ab15ec04ed7503a211e5da221ee9e9386c073a53df4355bc6abda5fc04fa13ebd9e0476f45da756bd9e7d71b68750db7c93c8bdb46457722d935f9e5d4bb8ed7e53b4aa354daececf7f405baa46abb4050e36993e8fdbe2a8904a4f08f3689e7365ccda5c66dee39a8050edd1b5f73ef28b78af497cf5904ebed80d172bd0f4cee5354dc83591196413c5a371c03dfc7ea7dcc457a457d35090d5cf52b8e55dd8e297228cd908ae2df13d27bd8d7cbd3c7cf2a4e413d456af1c0d4d82be7489ffd2dc8ea95465506eecb7b9adeb)))))
(br 182
(br 86
(pk 6 21 0xb7ae279966dad950eeca672ccfa13d639366be6ce35265a7d464d885736bbb89fe36d47ba8b760204b27619ac4655)
(pk 9 32 0x454f9de055152b96eaa3c8e9e2dbe3ade5b659d17c77cdbbf815fd3edb3a8c9ebbfc0a9ba772127d540524e3e9c3388c64b9cd73113d86b7b3dfd3df18b93616f2372a6b2ea4e53a2b4ee6a671f955e2cf6d8459b172d26c834ffddbb27caa495b425466177010e69396b8ef11c7e359526ed06fbb3a175dbac1cc5fb02a9f5175404da89ea32ab2e6ecd993f9ccaf58ebeeeb1184d0e9e686523e78335cfc922a894398f79b13ee695e9b090e747c6be7eeccfefee38f48c009f37b2bb1d5d729e4a6b155d612db4a89b5acf58e8fce9a9da5d9ab3d02ae6a278b93ea74318675233e9abbfb3c863dad755f769c333e5382bcd63d51a90f758604f7da5d1d9d64904319e68480cdc3390675ac86720cfd25148081b927749cdb176747bf14ceb1c7acf5780619436d9bad73c5e94604b29a99c9b235dbaa0cf1fa41278bb2cee5ae6f1ca8235d9ac706a73d202f4a7e12db6580fce99c770b991e954d4645f5a4dbc4019deccac4f00c89e87a708f7633cfd6144f13563b0939873494835bc332a527766dec04b7f897e9ad9ed3b0bbf90dda5b732c7ddf1c6b))
(br 108
(pk 0 0 0x0)
(br 104
(pk 6 17 0x32ddfd14ea93b012d209ef49742d3a974a3ed17629965af73398e4ceaf47ba4e436783996933ae93df279155e309e64e6d89d8b2a2eff2451e408ee47cd28a54bbbb)
(br 125
(pk 6 20 0x2182555b602d3a8cee52955e99e7d6d84e7b4a9a818f4fccf124366d6ca5cacb51336d546b98d56d8ea2725faa2ffaaa3020f704a3b1527)
(br 62
(pk 6 21 0xd71bfeda9546ed24f7dc956f8955af54aed7dcdbd71ee78eb14276f9088eef7f2a93424253e9ebeed3b5118d50c6e954f4465a056c6527)
(pk 9 26 0x19d0cf54862e7576c5dd3c8b639a8baed3c659b05f8d63a7d2bc93c326dd17a16bdb72dee60eb33dbb539b276feb7822d72db2754dfc1719bb76ff7310b4eee3d86b2e94847d6f3aac75060f48b339cd3219770ebcddb2edbf8bafd0ee2366ccea96edfc863ad9032c96f7f36ced44f7536e89766769e17c9a325af90af6e734bb755dc3db985744f2ecee6a93cce636dd42475e690c757a952d58ef49cd6dd15977f20c7a513bb6de77536e6724eb4a293cfaefe3bdbd763d05e8cfab7b2c0486a3e5a49eea90773878db9571be46a83e7109529b6dafdac74dd3b3a18baf96bd37267e558eb3ab477eaa8d96f6d75bc25096760f9c54aa23542fb53747d72d8ebb47a24ad72c07af3b408d9213f22676a4cf3751f5d5f88278e672bb80ad229a934073e5c11453b5baaf32ccbb318ee533e6eb1d71bfa5b73166f4856c3d16f2a55d52dcc96eda754848adcd46b6a795514832185cbbfb9b666d73369745c2e8bac769e2847de910c0ccdb56ba2c943dbcbbf8e6ed9f8372a948af495433522b75a7976749d47d013ab953dc251f6e6db528eaeede42206b6d4442b7b795faaa6ea8dae8b252e65f75923)))))))))
(br 151
(br 161
(br 124
(pk 8 32 0x21a7ddefbd1f9d31d439c4e6876f3acc591d3aaa6f4a4e9376727c8e8df710f3dfd5932192101c2e88c249e7bad9ccbc53e2128e4c0c0b9f21dcc75df1fd9b02baa74604185f47f0770e649f0216b9bc42501e449a21cb66dbe363aa8b6824aa6512308b940e217b6785743b7cea916132a3218b865972e01d9efeb1f66d6407461bd70f6fbc73ac31c862748fbd2722b66a78da4d49d9b7593f46b32bc1c9fcf15f3393fe949aa9e70d)
(br 104
(pk 8 24 0x51499c8578acf2bcc19158a8b68641da700ba80ea9d9b3b38d66865d0fa64c52212b4edb019a7e49441f2c28ae7872fce4cf648a9cd71f5acb4e0317dd11d4c17a3ecf5fa01c9bbc0ecb06754c5d939f2a603810b8fd26e6704fd529efbb7d66e349a8829c9d7eef2d9df74571f59d7ca79ec7475f1ae9578ea2ee68c6bf6c2c0657ad9c223f80e2ecd80f14a9e78b35b3a2a538573eb6f2e888c9b95174d19ee8531c7d77e15cea8d82f2a8abbc3982bbbc8ce30ae1759a452a6d9f9ac311f4049f32013abf714af2fb80ea654d7529d181db61b06ca32a0acfd4cfa879609ec56cef4e59465183f28e5f7a78078af4b6808b11fa7166c7f6dd4d7336a5436e50fe0fc9122c28afd94e5da99b4e2e3cf41807c7)
(pk 8 24 0x8a0466cf498c75ce4d75d35c43c718f95732c9772c14e8cdb71ce3ebb2d469b867f721f592ee3cac3c6c916cdbaca393058c8bacc0e48f9d6e494f2c3eec903a5331bad260143dae67d533e884764336ba4e5c979f35f8e7591d0cc6d554f06434cf28108ccc2ba89f762da0743ac82cb317199c91d0cf54633f460ce881d5493a6e1991ac8d60cb9459ca661b17fce26e63466bfceba154467da2f385dca21e39c71564e5c9f9506d4f2aeb97925dc901c5c0c7060b8393659c9d7301d7326d882fc711d95594b923ae038cd1bce3945b5cda4faa81dc739ef24e1a93bf413f96fafbb3c7f368380de966dae65a285ceba33068a8b3adc963a466bb2e4ccf554b80e6666cebb308bf65d3a85c7f48a5cfa3372afd2ab98878eafe3)))
(br 119
(br 143
(pk 7 19 0x878d6a6c2176b9d4642cbf59d070a2b7c6af01e9e03ceaf580ec61cdf70ba5d650ca9dcc1768ca82b64fa6107d4cdb513efb242e32fe839861c7d194e9847fb671d88781c836354c24b6b29271acd4f038faaf7243535843b3d94e9ba9ece84e41ba762e83dd571835bca4ed78f13a9f3579d4aa24180cb4b398bef)
(pk 9 26 0x8a827befd4950f436761da8dd61f476db0ba98879e3eb92a3320db1debea606d3bee4331a3c050f5bdfaa215da97e843bf4bf5a8cf5a7dc74fa1a4f9d5ef43df769c5a3bce94983eb1ade92316bb3c032d1d9d6a615c5dc98fa6a1ac233d762613c4d4fa4c1a033bcd79917327ed9a93ec554032ed7e9f065a1d806641a93b22670303c86eb0b5b1bf80399c03bf41a5faaf318862e2c7bf5e75d9e7491bfcfd9b8e9d6f3e748095bb38f6f22a8b6c56585d54f8cd4c33bbc1cef2740d59fa58613967c6e524f6b8f6094d52f9cb3c254d66b42758cc805ae97f1fd8f85709dca53d534df0a44f61f9ca68eaf1b104abc1d83b17879849ab45a1972b393f59de61f38bb598919e481df1d2d9fac926fe8783b2ee4c5dacfa4935a0ed6c7ba98bb63033997596d0f912dc1dd9e117e255e16c76c44dc3b4fa4e5d9924833f249af4b3a50f2d8fcb527c631c79e4be1a8f66bb60d19a985b8c035765de5931768f4324c2d5e353975ea79ec2c868f5b24cbb00ea7c90355b0f4d091921a3cbbf197))
(br 112
(br 123
(pk 8 30 0x2cc36e5218341de1010b3ebb38fa1a3f86fe3b69c8e13c06fb954862de13c46d44ecf95335eba4301e789f84f638a33f5f0e068d63d29bde010766b09ecf08a1ccf19be84e55615a0fc76430b69df743efd38d66c4b32a60184f09b9e227d5bbaa338afb909ed57ef240d219f42d3e43c75c27c9c861cc7ea7983754463c8ed1e30e2a7cfa0d53c06215cc93c793daee4c10c5070f830d98ecc99e4c668f123a8938a59ad38cbb0d54ce4b102cf3aa0e1760e14d6ee31e5661acb50f0689c6a3ab0d4fd25f03b755d6ef17cc67d4fb3c860d0099c51d9e29c839686b51cd8723b39aa299dd50715e7f19b6b0f4798ce3ef95)
(br 135
(pk 7 22 0x1762ed377b1ec575b86293f79a87e5f74ec79191341c15dd5713befde34f8aa6afb80daf21834bb4f9747f31808ec42cf1fd6f0d643019abbcbb4f89a554984f1deab7e8c63332a981d993aa2839868c2a54c03c2ac3ca2fb3a50f0ccf80f44e30caefac3bb308c0f35728475397)
(br 117
(pk 7 19 0x1d4c5d85df1c66a66a4657a9e0701e3c2bf8e23457a4b4076fe879aa95c94301d530d27dc7931999e1f9690fe3b925d9c757d4ca20e49c8c07430d91e0f1a86a9467e21d78e3da480e61d7a4e636630b1a3a2d33e338c52b3653afe6e0de10e6868f78f78b569d493d47e8aded792593c87cf86b24f8e24e8a194433879184693bf40d71d2e59ad4fd4c8bc91341ce3efdb)
(pk 9 23 0x5f479c6c2ef43d259b6fa4ea26a090d0fa25be43350ed1f26331eddec471d7601c3c5349d9e7d18f530c7932dee3cf8bbf4b9243c3431cbb122a733bad7eb36e688cfa434d65d8ec24aecc98803a983726a3ee4a5d9d49c3b06887377a4c4263c715cf8c0ef8c1a3212db479f4cc5dbfacda448f7b092e612bf7597c8f6bdeb38222488c11dbe4d536d8ccfe0c42fa00f088e4471cb89c5f2b24db7f06916a71cd7be945a876c9e57a949eee25dc278e316fc2c69117d241a453343d5310877e91762ec4edb3addedb19f19911ec69319a94d448128651e3a13d7e88635b4e54e441a49e10abdd4d26d4e688ca9aec247654c1a8157a5226a84f7d18f8cb74279983b427f781042234985fda70685be92993a86a505f286377beb954f45e305fd27806c9ea561088cb94fe3343cb78cb8c66c9e436a218c8ec9135db5d0532dc4697e3599c7c733e1e1d976ecea39b5a71d6e8f755a777b360d07))))
(br 182
(br 143
(pk 4 6 0x38f8e2db6b5e2b1d45c9)
(br 89
(pk 8 25 0x1de754a010e78cfed2b09afe3f13cdc03530187347876f62ee4e49ee638eb54607191993e079471c5a46222db9967045ba8f19679b5d54f9c7fba8731a8d148ebe56569675cc3616ea9ba9f4d2a80fa4e39cabb1cf1f585dbad5939d7f5c75aa939e961b9946334d6e3f29646ec70cdca45e395e8719529c75d8f7ae6bae956f7147caa501167e395e6d03946bb176aafed1005c71b49d9e011d974c50ea3df)
(pk 9 29 0x3ac033742c5a833081a9a4c761ac92072aa6eb2d77243dabc7298eafdae71c853436e53ab4601dcc4d02311d9f793ac87b72248130808cbfbc7e68c42c65c72a91f19c72a6e4865b2bc643581d65c96b95493638cfa9bfa5b1fa01e36b95e55bdc0ec08fcbaa9b8e0ec44af1275cab3e08c222cd79f7dc1262a7c22c212a8d9f3743008ec175302287d60edc70306b3235d3421e3838f621a6a7d4a5a031949d5378aa8861acf63980ea99559f7baec5191bfa49e579c772d72ab92662a672331df590d9d9f5af3571a6e0ed881e880458bbb1cbeeb5fc63f3e08822bb7553e622c734e4766639d38bb0739cc2c2483d7f27c0c735c97763d1805caf13eb6dfd352fbad7f6e8bb1f967019badbbf4af0a26d4d1d9f4e56186d4bc626a19535d38fe568d7920138eb63c21afe6e1ccc411a52db3dafe939aac719a3de29f6daa94af13deb80f09d00f28b5138df5f7038bb551be0fcf9b9c6c4e33349db69228dbef745d909f5e969cb6fbb5caa33077fd37f3a6abf402e5236d8eacfb98365ac29388d22df2f9ec1b5fa4e5da95cdee9b)))
(br 189
(br 77
(pk 8 25 0x1cd24eb308ea60d7dc662111e2ee647f1df4af0924835732dbee0654d7306aec5b3b1b649748e83526866bc866a0df15a755903842b399d80ee389d7024d50f09c420d18df568fd0b70aec276ea9673aae74403bf1531e353d789a87c77dd9b7589d977241a932d8356884afc9b6783953232fc8ff16a78b8ce34d99aa9d6335f8845ad5263f06acae659c0e8fe511e2307b91d09cc5224ea8ad2db92e53a9f4b3a540e331d81cad8ec7f4f8c67341cebc60ef4e2d9b27c0ebb02ea60766d63e783b0316afe4c0b5bae03864fd67bc55493b2190ecb4e4ba128f33a3)
(pk 8 28 0x1b603788846d9984ea98866ef8976c6d3ad09dbfadf33b9f1fa93a5d53a96703aed3664fab78c918e0309312d3521b8c7566c1c07ea8fbd4c27316349886b608e5e1e38e1e6606e1ebfdb135671eaa4b85bb25a8fc641af4a4da71fa5db7d3e072cfca2d351d9264daa672139f06eb18c1c1607ea8fda70188d9b00d680e67461d68e54f161b999e2a67126d7679c65d5318bb712bd7eb6c1c638f19fc73a86c46fbbcf0f550bbe3ad0c766715f93671ea6fb834840df1e4c6ebfa9fb247ad90f71dc906acade32cf135bad381c71375c7fd330dd5d9b666d76fe6c66c6c0fca69c4633731697ecf48969c75d73162d9549))
(pk 8 25 0x21ce5c5ab2069b72eb211ad87847be7211f54115781a64cc092276932d7ee9d5d507b847c8f8f8e4981812fe96708baa9b53d9e972aacd46bb12f3743dfba94c3996cc50c75abc94d764969db6938b10f490e6b21693b18c2a51f98c9abf51acb3d0f5d8bb2a9b65cafa98e2015d8b540a0c4db74d93c671dd584f3126b1238c8cbba3218580d1b3b094dd6d9a988cbaa121891f1caf333c4dd4552bac27fa01cdb7c49c08b68c2b86772bad4f1f9abaa32436fa4dc9465de7825b439a47268ab36eb0e662a9b0155b4a8c6cc76176d7d1b279279c5fd350a659cea6e8ba57ea798a2a86aa5b66ca321788765199b6d2a0e12703756a63250f39ab61d21d8b6660d5181c61d4d76e38f))))))
(br 139
(br 112
(br 163
(pk 7 24 0x7b84f288e4b3b8909ebb8a1373a5248bfd3faf83297c77a8a5db4e9bb8df74facef390ce391b7f361f933e6da99b139c7bf466e2bbd45e7750fc5df7b138e26a4bbddc199c99ba5bd71d9e1d976f48937e80cd4c845a359dc7312f9c7393d8ebd66247f788571fdf5bd226a619959ccc18762f84e2c2f893be543dc504ec8a562849ed9ef1855e72696fa3cb)
(br 181
(pk 8 26 0x1be4999c9ea9aa9e725790cf75d60e65fda729331da7d1e24aec3581346e2bd01fbe876bccdf9cb3865d659c5f09d8671438d597f27c09dc4768d1f2649d4f1eaec27577d68f0d0f57e66933efde7e1d62d98b707a6b47b8ca566eb631c89d5da6b0ce873ac667e6372431d2464bbd1f609e53c16df49fad1e356965166ceecf07eeb1e5660f29b0ac2781d2ced7f5d26a7b6fbaa3c8d5cd87e9d28d18360ea153dd53d373da901d6f9a8f203cd836da7b59998a03fb02fa4c0aec499cd1ad6693baaf4585d90a3caf52c7edf754067b612cecf490bb7a65a7126f67c7ad49b9770f38c928f77e394b759cd94c239b929b8a9ee3a1e8f28cbe5d8cf937a4d5c70b336676e0bb35a6c9046669249fbceacdc6a81ea7947d0c3b59b8ede51575a1e5db1)
(pk 9 29 0x1de4d3aa4c328703cb43b778bb1612711b38e87abc6362248ceb73bd4a2a1f7118da53e3331c6c433ef9394a49e0d85467acd8be9ad6e6ad39d4648c7724298761ace526ee38e8f932537108edc4d8a81b1da9e629b925c752498d64dc0f7790c1b495d94f5bbbcd4af331dfc957c14f78da48fc6af1df92659d0f0bb93a78c70ec23e4926338b3c547d104f1da90a63f03135de771943c937067169c7e5272b711a7e8871e4ef747ea217c494a9e31ce69652c3f9f310d80ecc16b90ce7191998be7501a8bce5da7c2417c9b7e5a3252a2f3c993e52e3b366c341c48c1ac347a53e359a9e13b795118e8a9c8530ed0f950af2c70d5da1e069ca938f3581a648e5358ec9b89c6380b854a49d0186cbb678777f6606f191537313509d9ecda1e6638efca306aed9b5fa31edc0d8d693b796c918efb877de6351eb)))
(br 119
(br 124
(pk 7 20 0x27cb5de1212afca464b790cea5087dfc922f586b0081807b61ddfbace0c79725bb67875f2d1198a114dc920d3ac645807b609026ede8371e48ad930be4fbea8c84f7ab245dd80965694d4c4fbd7787645b245e4809484e43f6dd514a1bee93b1)
(br 156
(pk 3 3 0xf6362bf)
(br 52
(pk 8 35 0x3954ab613afc92758070f73990f3ef2464f45479340f1d84e59e53ad8b3a728b13aee0ee9e79c815033b858e607753e4ad9531ac7486ce783383247c299c939bce13afdca3262bf59d1f81ea7b928aa4d983b19c1a9300fbcb24fb92ef43cfa19d4f390e63b41953a5b4e16c659e7a52e4a5463a4d0f06b9fb925319dc0312a509cc43395341b9214c1aa5a4d8311e3b52d4aef0cefbb953ea9cd61e98b3cb42ddfd6df777a4c92036761b5d68f49b3d46fbbce13a424c4c1844767d754d6d3a8f835af5796416bf0d64906a4d4b2db9ea964b737)
(pk 9 37 0x132724d6c7eefe16db75372afcc6c8bc835ce64912b27a597eef54c6f83e79613ad1d1d23b52c1dcd6354f6e353c6fe7e2f23d11f16fd249f9247b183dc0f0d76649144af93a521381eee52efc8e8b794f48b04cfd9a4ec92754d0fa516c3414d0f4981f348f2531214c6fe273dd53d35a95592e50e63f3160da70769552c33bbd53076c425d7d5062b7c67562b92a99250f06fdc14b0f754339dda709ed501afceab9cfee4a993ad2a475e7197dc06b63b125a9fee963d3c1dad0638ed4f43ddf7ea4ec5b4b7238dd6123b1cca854c584e7d53dd6dfc3998e45d398a3dc92d0d64939a1a228faa371f35e77dd276457a62b1c768f2d5b3eea347c8a95ea95303579c67a67da74d6125a75ca63971a532d1f848ec9332036d8c63c49df55276439a185b5379d4f7286c270198ca5cf9890df7393addfc6e4964e6c9c33bac1eeb1d47da7218fbaeab9cd1e5a637dc76188773e0219cb464e4fc54e1e39a0c19e4acfc3c2c66c9890f0f70ce57a4a07d4d7ebadd569df721bbce42dcf8c8f2950d6db09cb3d6a501f1b9337))))
(br 161
(pk 9 29 0x776ecfa066dbbb3662e5167f130b773e0ecfb178e2a63b7292537a20d2d8b3e78ee490690d592d3bc5372cc855e0131cda6ed14250696ce39fceecf7a219e80cc821a7c76efbf24834c631c486436f1679b4f5c916117dc38d884b4e0ddda6ef1190d8db23e395e6d7dd0f332cc77bf7283553b29517eef3d83a8a8378d2987353d26a9816f629fd67ba72c2e2f13ac75a9ca8e37e38c596ab921bc7bce3933ade8ec751defd33b3c39a4ab54a9ff4f50f53c779305b109c5316fce453919f7fc657998f60a77ef14a90631c14ea7373bc33bf12255064fc3c6673a70e211f718ec0c77b143c1a7738c0c0d18a2f417d0c1b78aa60ed8bac5f1e59e9b7a50f02fbac87b3e4fd4c582f9271db6a3048dc99e2227f5e21295e16e559b367acf54c22920d36aec454a94ecf3d3bbf6cda1f469f79c86e371c25654f09da76d953034b)
(br 105
(pk 8 28 0x1c73e0b36d3af3a965486eaa6766c39bfafda9ee5dd80d2c778f3ceb416251537771c07db6c68afdc97ddfd2d1d9cb262d96f591ebf33336e38c4596738e04a395758cd1fde5fa0ba3320e53138d4cb33293819f00a18fba0cd4d6ab7c255fb36c27d4947beeb21ac4d88423efe3b9226e4c1a5ff59e75a72d2aec9b94bf177afc2d170e950fbca65d66d05bd9532be447e19218ec5bf396e5f993339467bb3a8c31695a52ce52c64bb4ad928d4a61a9589698fa75dc1d3be55ff356e2d6f6d90ceeddbce9f593a8ccbbc2220eba5a45e29b86cc4585354d1efb84569d459c6671ad8edd54fb9232a543c023e466459dd47f5b95349acc1f5bdfd52b278b2a6af2cd8c7dea82123dd89b3184665bb49e3a895349a9e72632a70f1dbd2e4835f74faeca9cac5)
(pk 9 28 0x2a63f3104962664632021272a1f6e455d8ef2a4ac78ee49e3915e7a538e5da3d4a5b031463b01d380277a985d9cacd35d184ac8edc771cf81f2ee4c3219db0cd900f7649aed3e165786794479c7a9a4d4b43c08ccb6fb85835be31b2d7a5688af51d388f11b978e332ecc52ab23b1849206e352c1afbacade5b108583b9f3169c652aea24fc74dcaf71ac93425befb84e628f0b4ab50a5f1d25b61d9a8097675cf17612e531a3077639ca7d2ce322df39d43986a84e7559b116ed816b63c935daa6230e1fb0338fb68f7a5fd5fbc5be04da27f8e920349e511afd6f54d27529a876eb61acea277dd9fb01a37dc9f34f46dd8b17bf1ec70582dd444e526ea375c53319d8f52803c718efb8cfac481b75c9df74dd33baa1cd1eb628c5d8b5fa9b0d608977c9076660b99c0ee7fd23babdf769c03d528f1cddc78335ee04eed3beeb3866e3d8e6ed6c71eed25894602019b405c76da2a6d9b7254b5fa8f24a7cc893988b6d82ea6e384ad1673165aa28aa395ef)))))
(br 163
(br 140
(pk 9 24 0x35c852731084cdfb7b35f3c7ab449cb3956cb2e5bf421cea8ca32d67b3a6e8ddb23af2843c6033978e772ce596acfc3c77f2f2403c6f3e267aefeb2ca3171773a28ccc2e32cdae92e84bf756833f106bfab78c9dd96032dac85d09e7e85bac531676583831c14c7e338bcb9273463c54cdf7674060d2d8c9194f85bbdd6460338b66d6494f5cb3b8e4905869bbc6f111873431460e75456f9eb795fa5b65bae9e0689d8a23ab48bae6e85fcb3af3c6e993ac13bd73a947f21ffee8d6a6ef679e99b32cbb2253b20bad19c59d71ba5f1235f965b2a3d66c1f388c739375f726d2aef6b94f3e33cf4cc336a1ac92199965a569e0965b5d0c47b99b1cf5f8f4b317a5c77a0d0f45ba90cd7cdcd565440759c5da352da73ac0c7e99cb2398496964b662e38734ce9b8a623dd8d73f0b9255326ce272e7b365bddcb7ace166e82f89396074333c0f466b91886dd01ce55d773adc628d78a5d0b8bb9b210079617124577f88f4b784e5b7d9b48967dd886cb51acaee86ceecda2aa64d8cfe33b89befe354c1a4e4e6b7acb2e7c2e87b1153cbf499607c2727427adc92eb5fd6f337ae490b967375e23f44278e7991dd532cbd5abb)
(br 119
(br 116
(pk 7 17 0x13a16e5eb5d86806af43d373129f1ee4895090ce3d8f2a8fc3494eee8d507e9608aca1e9f0b80c16bb4783e8b5303e2d314dc06ce85d4f7bf11a9761a86c9e5b3eec6aaafbb3c0d08acb3c64f67a8e97eee52f9207be9c060fe1a1154ceecf19171751564c4065acf6ecee6a83a475171b854e35b)
(br 124
(pk 8 29 0x7710bee430ba9afb8fc43ba7cedf06cf693c31ddc880c219ff9d1e72afafdd616b2fba3dc365d72b64b1f6fa4dea475c75a23d64f0ba7dc923a4948833f1d4999146a9b7de962dda440709e195a2197e31d0a96eec2c2e32191d8bb469327448391d885caa34f92593d2293a41ca9bee77bab5e9a54e1e19596be4c1d87b8913da98ea2c2fd909c9d07b844ef09e03b753da98eb44920b931d48764e5d701def3a4bb14ddaa863bbf1)
(pk 9 26 0x25432162a6dfc773e71ad81117d64f83c95228b066fc7b2a488b1d927fdd2885ad352a6088bbf41657b8d3f4f7203be6c52d3da8de73512b15464331499267c6a9d02ea63f094c50f7a4feba3c1e45a54c78e13c9352d276fa880c24398fcc4b59ed39aaa610c5a7dceec1d96ad4cf5be5ab4b20d2a218338ccfaa675b91cef9a8b0e68f09ef27c666e2a6a5afc6fe2e7ca5c7968737dc3596da738e4cfbf592703b2427aa84d9f14f0be3b317f6288693faa3913b3ac67e433cd38c8484f8f0c85f6b8cbd352aa3fce125d0f4762bcd40785d0f8c1dc8a6b0995788c463226a31a309c29afcaa3f4d6df4787309dd97e9bb95594782197e297f2aa984abc5e4e3ecefe89a19c5e4791aae82ade553455d6c54f0a621788739b807ac73b8f6d517c7648fb92490b6ed370e68f418386fe4906bbcef2a3ae960f21714832740f0fa8cf67ee99a9a9e3b05ad3adddc9d62167c3de20bdd8dda281dca7705d3dc91d78baae4ad94b1203d34728b77eb94bb29ba3e67)))
(br 182
(br 143
(pk 6 19 0x11e24b39a923c63bbfa1b7afd8c9896df724458c7674a59533d94bb259d477612039f18f543deb918f6af84fe26bb8df72d8cb5e72a2b2b47b17)
(pk 9 26 0x6bae8fcf613aa6d73a83b54ee92de3596c1d9983d5d8ec332f2bf40e8887e9778d37466babc236a2135dba0e9136bab48a5a6bca0ece309d76e529f3c9baa61cd270399ea213baab20701aed7e8b6de330bf1ce39ec63a8d9d144dd3db5586abfb3c7e5d71c076183ca31be3076161ebdc54ce55ff940b947ce7e823ae09d3a61bda3489caba6b85c49afc737c7759cba12916b9edba2a6f422175abb4d0e46c8b6ab7c2761aa81cce78e41b8dfba3f4f8670945b1f4b176076e911eb4e323086c886a99c81e8ce35971d3e077257bb7d151e6431b7ace0758641f2bd8e34dc836fbd9c9d6891e172d396a3e5ba3bd1e7836b79e96748a156fb3f5e263a5d5bd761cd0a94e13b7c36939cf597b83a1b0a98cbbd1c510adecf3d344d5be3a8b817a359c475d5396e8862c4d2ce2161a3d9e5a6635e38ec59caad702ba09eb4e47f4bcdbc42ce7edc6f40ea3f3c49f8f0ccf5de391f465bcc75128dc6fe98731d218c70745d9ba3d68b4ba13b0c39b92a33f07bc76f19986832d48b3d88c38ff1163c78938fbe4f99e2a73e7faecd974276bdbe1dbfa3d9116710ecf1cd7a210f8e462ceea032d5d883391f84a8a7e965193f535178bd25adf3552c6612abbb))
(br 112
(pk 9 26 0x7be355478863b4f8b41f5d8e533c76b3bb866ea679fa450bbf3a6b63f442ceb5a629ba3dc60ec1c3f42ccc24399359ca9b8d183b08cc7c76fe9edbe7b4672ad16992a867e42ce468e8aa7b2124d0f363d7b43d6f01a9e432e90752e0fa2b4b5a2de38aa249359ca5cf944760dc894b0ae0dc88b0423da5aa99846a5d4ccd9aa1699cc4bacee33e457a5987c954cfdd0e82397de45b15026973e0afe22d9bb8ed40e94b5f84e1b55eb0b3d2d2e9f54dc9498ce78e20e37f144073d3f49aed35a6771f9ca98b39213c1de6e282766faa3d8feba52c5f176161eeb44d13469d144868f6a2171ce6811f474d65c32e3234dca9aec5d53fac931d9c6a5f1c493f8652e6666c8e81f32711fdd6ba42bd10c865c976aa12b46af159ca5876e48cdca2f8fd4fa8a5f3cf1751f275231aa5d2979b67bb8bb67838ea2f9d63a8d866c9e7509f37142f9fa03b12fc86f1088465f7a176f4d5683b5d06cbae52d3d315faeaa7c58ea268e152a6167a9c2a1c8ec926a0e0d21bc49d95)
(br 105
(br 210
(pk 8 22 0x2295546951921eb628cb5dd6cea3dcaa9ba9eb6bf42fa4baa430697ed915e0e16920d49c5f3063250f2d0cc98656c934316c5ac823112d1d89530f1f57b3c1c2375f297e9d63b53cce62a8c84ae567a8ac751486758ccbaaf0b03c578c5b71c437299c5f67925c906baa07590b3aededd2de1db3d46625554dbcb8e2306a1e939f35c9fa366ca3489c4f6325888d64a38780f6f1d50759eb22b76e50d0474664e56e893c71bab487a8dbb59218ec7f5bad721e3b4fc9915c72d6796f51d4d26aabb0e3ad59725c649878bb070b06a9e432d8c98f)
(pk 8 29 0x58379e0d5bcc1b3b4ce9311ebaed1e19a59af2115eb38bb87b1f15f2afeb3652d0f66dcb2e4cefbb528cc47e59d2be906f8e3301c765a33cb61e2fade21eec211fdca5a5b7dd5e49dfa192d8ec4bcaf25c62972e950d6bc212d5bc3e26b92b25b6bd537583e59c7f67e6c21eb8c8942ecac895367a1e0fbce5b0953e3fbada9e74a8399e1d998c360dd621e3e0bdda7c7e2ec5f1ed35afd70eccf5a118e6cdd18882c23bc729f2f4b2d97f2a2bc31e1f530fc57479c759ca996aec43ea8761ff58bb072557438ebc88ce2823ab42ba6e724c873973f75af43c6485324f1cc4365b01ee1f48d4cfdd9324c768f0cb8e276ea8f7f22d5d81c477accf5d5bdba19924af754c1974c43fdd8ddfb92f8f86d1497722173487f1ca5a19f76bcf8869fcf0387e4303aec5dad55))
(pk 7 21 0x1cc5755fb3cf643354f92716578b3a4f71c8a2bf8e564998c873d71a87cd79518b740f9593c75a71c49c7679af46165addaec2ee8c641f0cebef846cd9ca7d9d35679d58f9c40e53c84f3eede287aa9e2556743b3dbaa4353c7eb7632546e38f))))))
(br 166
(br 124
(br 135
(pk 8 22 0x30ed9eacb093ef661a332d77943eedaca7d477e4d9cae2cd89b11b2d64bb2e5179d54170b7dd9b3ef2f9e75b2c4dcb9259b13745276b308c5ddc05f95e936913bbace2cdb3cb20f5a308d5a275bab5fc2d9e710fce59d4565884e2f52e338172d1e5f76bf9c61518e5c2fc403766219f3bbeebf6152cc8ce24db37e913e9b4b9c492215971d59bc5f737f7a4c95f4889b07e83f57ad86f1ef04e1b33bcb04fe2a33959eba67b883344f41a7178aaa9)
(br 155
(pk 8 27 0x3ce2aae3ab7d1248fe878340e017709c2aacf9e011dbee915199b5181ae381a5be7e28760dc3b8e81b250390fe931b328b89c76763ce3a28fd3d9883c1b67b64a8fac5c1d2068bcb82e2aba88c10bbcfadee3b6d2ec35d33c580e556e81dd17584e0d3b8581f762aad38f64dd922ea2ca4fdb4383ebf1b6c73c8a3dcb81cb3bf57544b72c1b289ca1759e29888ca331b202f48596c4f)
(br 123
(pk 8 23 0x162e8dbba6ccb7a6318e8fcfb3c9cdcd1673e3bd96b3bf8a679cb3a2e1173eff92451c68adfce63b228ba2e1a72877f7228bbca15d667a17089ece6b1c3137e513b15e76b96642eb2bebaef3f0cf7159a2cfbaddecb1f9cace8ba4f04d87b8769298dde7211e18a4e2b3eff3e3bf3435b92217dcc8a28a3b22bb974a39b6760e8feb7b3dae129f417215a1930d13c0f2927dc47dd7708c5b5cb4251084635d90ef3e3885c85960232cf5503ff291476ee3dbef453386b22abc1ddaa288ece516322eebbaca7ce0eec8421a26ecd9e0ed7813b5c338d9e915620ed68b61c628a9b27d1565f72d9b826bd2d09cb363873f395063d427e5bbcd733d8a9f1)
(pk 8 26 0xaec2b21e967109c9c5d5874a63cf0e4d2d63674195b13c63c3e24190fd61190fe2f66babc0d9e313cbab29161cf71cc5154dd1e19c831fbae283be538879f92e986f65789bfb2278d845eade552cf1d229f03859d4b393b0a8e53dd14bac83cbf527efbce52d26cc4af03ce396ec92ebadd511834f671e53dd8557b2fde8f6c80f0ec2bf48a5a3cac8f434c607cb862f4be4bafc58c517acea59990841d5d1893e642779d48652e756bacb95d675d1afa472c621d968bf5b8465c73a8c73ccb552cc572ce9177))))
(br 174
(br 140
(pk 6 18 0x455a2165839a9d2a43f6dbb0732eacd29b3aebd71a82eb5bb2cbd71d0d2a80b3c234ce0eb3d46e53b98d2acdb0cc8c73e515793395ee575a7f8e4aa6c72b2ce97593633f7)
(pk 9 28 0x1aaf38cf0ba35d0fd34e2938eae5eb0ea59ecddc8a3f550fce46728fc472276cc3b0cea2f10e45cfd271dcb22cc1b6e544ebc5d659dbb4a80955ae19e6b7a1f8ee1f8d538ade53c567b5edb170c7b25aa8378cb8a32d5354a3e27eeb2ca458654fb81adb139e9de5c4a735baca366495947df8f19748eb92a8ab29f179628caa23177ca6b7dc63a4e1aaeab21384e9aac357c2761a2f13060bcbb6c1d8fe5483183d715c20e5ca2a27a3f9742cd7f9db61a4d9e4e1dbd2491711a3d9d319833e5070a9cd770878ee882e2eccbf72d925f5d697e57ecc4648c9c9b28dc52e277c4ee6d2d3209f71955fbcef922bbbd61488084efdb94aa35416b78e510c69ae899e5b2e8f71c9a71d3be2f94896671dfb94c29b881388ead6ba7fc522f993927cb0573ce31adfd9aa1aaaf26be509ab52751a6b1f26ad983a57b2dca59bd9cf59f2cb1d6e2b5587fb5d06af59c9c49a8f72dfc392e1ccf5af07c7f36c27cb1e544e5f75aa36f9405b59e09c1d7c88cda9717795c4b398befdb975c3ac5b3e8c0446172aa5db62b9fbf135c71cfe3a9))
(br 104
(pk 9 25 0x2fd964ad1d98b3cb166bc966bf772558319439c40e9074a8d6458fecca367810749a731dddf793b28ce295789e85d8e0b6dbc42c903f93b9691678835fa933dc4dd6d863a679f05c38b22fc6cf9a18c7ef1388e90149ddfa4ce7a22f8e590f4569ce6354d8ce29d47de0ce59d1818c9dbfaef46e50da914ac7bf397c4d56f438fedb2c75a61f79187ab5b699cd45a8a99c640e042cf1ef2967a3dd2acb4783c5f9c42b9a8e47cfe1e325a11ca902b86bf43f9f27d23e36de20248f9ecb39ac3c2cb4c70fce2c3870181c5c4abb9ea3cc5f701adef12568b2db6e6b4fd5147fd2bd9665edafc6ac27a3aed9cda328f9c5f12a026a75bf67bcfe93d3d9ca3295d21e45a3fe8c8ea0e7f57e062e3bdd6fdafcaf0bd18b02f2a61a37ec7eb947e72f89c43fbd2cff737431c9593eecef1ec3afd2a91389df462ec50ce0785f51d128dd6f49aafce22d0278dfc5cceefd5ae449c4e61ac56dad05d19ef2c51c3cee514ea4e5a1603171462e5a476628fe7564e0c649064d94e6362ea86706c1e6a8513066aace5fcaadecf7581ccfef43c2343ac9c8be5d48bd2ef5a53c7)
(br 184
(pk 9 30 0x1366318343e4a165e327e383e3515c634623a35478c3f1d686a81ab93e1d6b19e3960da8c24d95a45cb3126cce516d02e9d95215bf017770e9355746e8a3c7177115ecb13a2e87e74a32e9cd07db49de5b321e9ad4e2d02d5b07d367383b31eccee3a6d496f364b37e87b6626759f18772c3c274c76f2c24d96e88f103315787490f9ac490716f3b3709d0cb87a744ebd9541a0ef3535b8f66830706af7eea6ce0f717940abd366bf41ab21716fb8c9f645a6be281b7611f22868593678f1cbf1ab0e71cc69a49dbb96e5c6da1d9b2bc7f3e8f5aade3552a6bcf1c99dcd5b0b25fc347a711aa9271ddcaf49d2a6d38ac7536c9e0f751f3830b009ece908f9cd5b24ac8fa1e1d2b1e889b07327a5cbcb2d642ece83c4dec9ebd20e86c2d457e7d0b892031910a880f896f792e3b9e9ba32d75bcdab2176583cc665c39af2ef77f51b3bd5)
(br 74
(br 83
(pk 5 18 0x35cd5271546df26e82f2a6d51b2c955a0d14dcaa2b25b7ec73f7)
(br 244
(pk 8 23 0x1cd5a1d4e68ed9259e49d82f363acf1bb27713c7e8a59cdaa3b267b6d8906327974a49a2ea338a298cf87b03eb7c4cfe6bad463f2eb36bf5d5d716796d72ce7a6b4dce2032279b7973eb67453c5c8d68c63e7d36a8d976406b67397b950dd5bdfc950d55a1777073227ad01b6c832a80b9ccb647227b0ae7d11954cbd72e80df21b3b846f59e49dca81d32aa4f17114b68c51564671b6aa2e3d0d1b46ab083af94abc4f6b67453b88d6cb89ff13d8d53527e1cb41a9b)
(pk 9 26 0x4a9c755db2965bfbcddb3a84ec2cf95439559d8d5353765ccb5a010d0d56792ab75e09c46e20bbaa7d57ddfc46b79eb3de979d2a4db5f44510d575118fc5cc5b449f6ce48326fee2cf6c46953dbeeb63d169d4bb13c7e9c4daefecf4dc7b3e93b1de5df7754b3232cefc5bc7b21f93e89e6a5d489ddf7db6796cb2b73a16b89a8fd7dd2271ebfae0b6cbb3954047f72547c8c0637fbf5aaefecf7ddce60d6b96ce49ba30b8d544f4a9b4835bcdd1fdb259ee3fca04f51a296704e09cd551ba89ba2d1bf04ec8afcad89ccf7ae3e78efb96cdd119b4b404d546a211bee2eb781841cdcd5b68a2d93b2d46977dc47646e9832684e87615180d14053a59cce39165c62ea3f9ba361ee6fae0dfc8730fc4e316bc9c975a71c8cf949c0f4de8b3a2d4b8f46c7b2ad75bc346a739bd5b14b5d0644f519b596cf7249297fb846e3a5d13eca3a3d0bb8fd5f1)))
(pk 0 0 0x0))))))
(br 178
(br 110
(pk 9 30 0x72a0c111db3c59a2dda5d7e1b6fbaf8e789c71db7d7ecf7a0d5871d21d21ce1eb2cf37f58e7772b4e16823466d6ec76974196c7a1d9dcdab333a4e160707831d6e054fb92ef523e49d81f371b4b5246d4bb5dbbea82131edc6bb7647c90aad751c3de2e3b92a41d8b8232d61bc59e0769d65d541f78e6cbbeed3ac72481eef0385cc1b76a357884f170eb31d13548c7b9b2bfde0d551db1e6dcef4d13a2706d19c9d31bbc649a2fca7f61c6d5bdab5c22df8d538917bf9279ecaa3d0bd3c8e8c229aa7977eec05d8c8c9b6eca7876dd9b56467147caf2e91a1c1e36f7ad02c903c2cb6815067590bc3c227afbcb9b631f36a5d9b3de58aa4737eeef0ecb79e08bfa57b3dbb49d65276451aab78fc63fa6ab6dca751ecb62b0d7e4d67b7c7e94e03398ef6245ba780f29cead92939bae519cd4f31f89afc93c5486319ea4fa72e6d09e218a8fe1e10f18afa78c62f461edc59ef10bc8e671cdca706331cf70f8a8b74f0f63394e9b21fb664bbc57f5c4f3aa978f)
(br 234
(pk 5 21 0x1ea33e12e4bc4dae3ae6b2df7059252bb0b86769c9203d6c3578dd50d68f)
(br 182
(pk 8 30 0xfd1d72c2e4d596d354382f462ecf967375aecf1fbca5a0fd0d9ecb6febe5fe74b577657f36bba91e3376f172ade51b699bcf05b54b24cfd7f38facaad72d41807b91fc33942f13cf1e38493e0b08f8a5b56f26d63a8ca3f76bf95ed7678393453b7dd3fca1b78ca48d860da6fe26b87611beea352b7b0d9fc938cbbb373f01c29dfa35bf36039960f5dd58ee6b36e3dd99d35f96cdb0c25e293935bb26d63b9acf518fc6b71cddbc5699d394f7c628c1ece84a19537e292dbba910fd3d86c9bbe5dd3f14ebfb3666f0dc726e4eb8e3f1216df8496711b37bb06cdddddf14332df7789bfb360679fa371c7dd51369688c86b1ecaec5a2ec496df72e8766acb519b43631dd5719363cea92257e7c2513dbe13bd96906f195)
(br 54
(pk 6 27 0x739a0540ff46cf1fa1a4f155daccaa02706774d902bd52dcbb63076b62d99cc19f790d60ed383692878bb8f118c944f)
(br 70
(pk 7 26 0x4689e033c4f20d3e578581c2eddb1a55cac689e87395496aee872c4f37f275edc46317cd523f76594fad8afbfe34dd66e0d36703c5e54f202a65c5444f11a677553ebf4af038590156371fa0aa0549b3a1c172ad70978acc80aba0aa6c18e89ebf4af03b185f79)
(br 184
(pk 2 1 0x865b)
(br 74
(pk 7 27 0x11992119acb915eb366c9523d870d511057128f5ba6392e0f1a863bbaa85263810db815974cf9e6751527349cc1cf8e95b1e0c46e31da6ce0f7052235bada67739bee41f5b5dd5b1c1d72ecf3f4f69b3a4e2178b941ee1da7cc7de43583981ea3e93c4f71c2e5d867)
(br 204
(pk 8 28 0x1dfe27b3a4183dc2e19c9b0d9dfbabf20553e3566ce318d6079370e94dd0e7b26caa9703abc91f0439b81d5e0f6746aad886bb074b184aabd6f3a407bf458ea6cb6da2f2f483dc2e2d817152ea3e0f767433876af191f28d764bf34a3c7318b7e90ba6cf02a38310c6ce5b03d3673ee9140ee69cddd9b4c60f708f80fd513635576f49ba03fdc5ded8b646e385c5e79ccdd9543b35f13c3dabcbb0af1ab9d177357eb3d66b70715920e4e631d63a32527689e864dd362dfa40791acb7f15ee382c908fa5dcd7a4eeb2232da2783dc6beb)
(pk 8 31 0xc79f033d1518fcdd1fdaecf079af9b19368769b0592cb3b8a2ee4eb5c322bedddfd3387611f6bf2cb7872c740f0be69af9e33e8f1cdf5fb5d7496767b9ae39c425484e7cda3eb0ac9e68760ed5fd6b31f9830ce078b99d37f3399ae1adc70bd8e93865965117fb88349c7e339b8e7759f1d147c1e03debc41649484596fb8ce611f9f3aecaec277ad6c0ec0f43f5a2a676ccc1b8e8f72cc7344f4b85c7e0eae5f5a8c35847dae6fe51e38fc3b0baed2e89e86755069388de969d64a778308c398c73241bfb9a3f17391f306418c74f96c1d660f72bc3594e4da4ed13c64b83026d8f96bb3efc7403d769b95e5a9b7a5a7593069f11b8e9744f29c64ef20cd8b9ae03d0c2b9c4b3b3dcd2750e3b8860f35425460bfdfad65760ed38bb9f29674b8e88d2e89ef48c963)))))))))
(br 115
(pk 9 31 0xbb0a8c8fa9d1743b8838eba5cb6cec2a41a6b03cb71e0faddc6b31fc56d9cbd18cbe21efb13c0ead5eb003e5378aeeb8c5438ce45718b6171e5f289e19d1503b4b43bd18d39bad74e78c9e8a53c5de2d793433929868f64da724c0dc50eba515198d83398c63b5431b8acd153bae908a278750e43cbf80f8f719743786228ce6de41d5db8e41acde21b3b8c5dc4f5d28aa96eb439c71eccd7496d35a2a97f075667289ee3c39383784e352d299270e9768aa4c22db3db0dfbbc4522bbb27ae92680df84ec36ed660de177b1f6bca587cf987478f758f2c2ecf4642d2eb36bcd72cb631c1f199bcc7cdcfdd44f438d5fbb9607d8ce293a4cff932ccbc36a8638be2c30c13c6cba6a8660b7d2cc76bdcb63266ec80c176188afa04474c6a59eee100c2acdd105d4bcf0cdc9aedc60ba58223b597a52c2e6a844f333d31fc489e088d544f63209e49acce45e1cbf227bef14bb7880e6e5fb767a70fbc934385d671e11e9e8c3338844f4db658cd741766b25b0760f32d4beb0a32983d761340f1e4832dadd6636cb93909e1983dbcbc45f5fab3659773714576971e49b8f26e17c9abbef6d)
(br 135
(pk 9 29 0xee0217c5d0aa4ab21dd9b8e9c1a3d59206d66eaa3e154d388382e3587062f922ed369705f4be588d6c5d869f71363d0dcbc51f717713301d651e01d7643e3c0f26e296c2f8ee6709710f338a2f8bacc2a0b839447603e58ce02d76771928796c9b068678543bf494f2ed1fbc8a2bba3558615a581738c4d8c7d760e86c522999ed641e5b94c63a96f4f5808fac1e2fb2c0e65a6f1acceb7547ebf49ae736f21adc94f9bfa1e9726d76f480f5b47cdc7b01dd67ef8c215d8a2ed2d65371e998eb8b9e2979f2e0876fe4cfa32ed481b176526a3f06d36296adf8bb8f78abf377a483ef32ce25ba93d4f77893eb70398d7e36dd637c13da7174b24db75b0d7e071aa639ac33419d6e4534b479d6bb3aecc5f9384b99f181d961994f1fbc6a4f40d1fd2c72234bb3d67d60ce1738dd646bf41e03ca4e22c83fad2ebb3925db6d7e7765a8dbc8e7acebb317d4b9382e52497ddfb3d4f9d6bb01f924fd9b792dcdc5dacd2f1e06d48bb7b3526f7ea5b0c7e5d47f799)
(br 123
(pk 9 27 0xb37705f3d965d8c3773ce4f8bb4e0326789f9e38aca9064fa51eb31f066ae5bbd7447fa66e05d1eeaf197659c1c618fd4dd76027a5b592f9659fe200a6804f6ed6ce78bd22799b2e89f717cc377aec71160746ccfeb47a6e77f8ebb7c6301c760ee4c664e86701c6607f182c840b939b93732f8c33f589fcf1c5dd86cb2dacae8bb4df5c5df24dfa594b37cc60d5dc4f3aab32ea6ee4bc5486629fba4e1e2d8ccaf0b7181cf6711dacc270380feb71b9231e6c03e4d745dafedc5d9f9263382ccd4b0fe75ece2e1e453b5d86abb975bbcb1743bae809d6fd377671c71f7ede2a40bd11d54b3fee2eca42f5c354338780ebb5914f671dd5f13e53055fe1566c6d8dbca4e3c179eb2fd74a5bb0ec63a963f06f37df1423a4983c937500b1b36b3758d9271ea593a20ce548a75cbf113afbc59337ee9d5d9e27c9c3bdfbad86ef33c360dc9cf5de3b1d7c6723e773f3eeebece14bbcce3b8866e1fb1da931c1e4a4f47796778cfc44192fee5fb3ddf1d55d8f1961d1e9d6fde70360e475dcd929fef37f093f7b996225d3be297f668f0f386457c45d631dd47360bfd61b2eb88b3279ebb1c4ba43e1bbd13dbe8fa599)
(br 101
(pk 6 21 0x6a52b35daee4df26bbef38a44e010ed2779de81afa7672ef5e17d27a59be6faee5cd7c33bfc72ccbcf00f972e8f31e37dd545dcdd1e90b3671)
(pk 9 34 0x26edb021d4fe7547f7b17590fef4dbb7297fba3db56ecb72102e5b01f967e9ba4e6e8b390e7e1b3e7a3c6e8b3e7f1c5db8f84ddf7f88a2b77eebd885dc67f1d865db1f5d21b79c2e5117fc7dd8b70bc566d33a1cd4ddf8bb381ca292a5b0c758be78c69f5d9448408e3eecfe9759c9f5fa2b0dec453ee5de796dd6a5acbc45f1fd6789e19e2f9ec7f13c03c7f145c27109aacedd82e9d1145c2cbb79d6aa3d2709d2fe6ee1845dc8aa2cf5facb1f0159a1c2f2cdd9961709cc6a7a27c52156ebc4bffb9145927a58768f33ed561e135425d0e2a1e0275929e59ed84cb9b86e8b5fd277c88465839f935c9192706e3a4d96d9b2bd2ede46d8dc9a1e31c9c5dcddc78a49bdd85432c1c7e57b364db925b71e2c4f076d59e330fd71fc54b083cb8f0e5c78a49ded377c976a50e0d516976eef83d8a2ce7abb03ddfe22ce649974f1155d96e6e31ba802a78e1a3dd67b1749ed8d26337ec252971ccb31df287df22bbd277e6fd2c10a1f18bfcb6bae29ed43546acf0da2f581c2eef199bba5916e91edbbdbbf2cf5d1ee39ba67876e38cd7e936977dc22b397f86715d)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.result
