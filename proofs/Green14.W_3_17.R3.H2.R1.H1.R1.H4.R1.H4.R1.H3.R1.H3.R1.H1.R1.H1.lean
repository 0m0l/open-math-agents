import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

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

private def cellTable : Nat := 0x4000be001b47c9f1800689f07be000e07b9ed800529ec7ae000c50006a3d2f41ea79e0017f000ba3caf240031600116789e18006ac00100efbbd000c03baee1e076cf1bb4799d980066400110ebbad0002d8007a4003fe001fa749d13a6e81d473e00066739cd8001f9cc72e000e8729c93aae440016a000da719c538ee24002ca0007a709c18002c9c06fe001790003080078c00068ddb750010880003400272000166d9b536eda40042e002146c9b1366d81b86be000386b9ad372d61bc6ae001c5000db352d41aa69e00194699a537ad21be68ce1b44761a180023c00334cfb3d0006533ace4002ee000bd0004a80073c00386000306599532eca19864cccb2466991336c840026e0017c6398d8005ec00278c5b146318931ec440025e00098619858005598460e000eb00058800211805fcc0afc6097d800614003b2002030000d2f2bc400030bbaed000fb2eaba17a5ce0010c5c971800731705be001b3000e02dab616e5acbdad5000578005896859cb4acc5f16530eb21a058e00161000dd8007540006e002085795d8000bc00038adab4571598007d15855cafaac581558006f15454cb0aa50007380024400174a7a9c5414d2a2a64000e200076529498006814851e000e251945800464003c2001ca50941800191404fca1a7d000b327a9e1444eca5a750005c80060c000aa00073000f326a9a40038c99a644d93126e981384be0015e4b92d80025c0021e0006c4a92925694400136000aa4992524e9212c48c9ca45000a68003ec003620004300100800874004148da35001038000111845c8ca2c4711523a8a40004200014449118007a91043e001d24390d2268640010485a144790923e8412041e001590009d20a824002ba0011b000df202801023fe000d03f8fd2067e1063ee0016f000531f27c4000a6001443d8f5800120f43ce0006e3c8f18001a4000b20003b000008008ac0043c759d500011800038e839c749cc3b0e5800890e438e00204388e11da7040009c6f9bc3b8dd1de6e0f036e000c8368d91ee6c40011a0007d000b81aa6a0d634e001970003c8006a0d033c6899c348cd1ae660fa32c90994588c98004c40033e00190318c518e6240028c61985000a48006bc003be001f02f8bd800110bc2ee001e5000e81725c0ba2dc5f96c300b5800378b42cc60965000a980063c0034e0003d0001f8000a0ac2ac5695500023800130a829c5494d0003514a520ae28c579442c0a18003e4002d04f93d000548003040010c4d9342709913a4c0a025c5892d0006780027c00324499242509180056c00266000a02388d11e4609022e000ad001078000240000c4390d0010c10a424004260001020881106400881fe00229001100fa3e4004583d8f41f8798007f0781de001f81d87580012c003d8398e41d0718001d0701be001dd000200da364003b4358d50002e0d23406e19e000c61986511232400146000e5000ce0c23006217e000be1785d0c62e08a16c4a8b50006b800334000a20002d0000f8000485414e0002a148518008305013c2a89c1584d8006e04c12c2b894160498002d84811e000f70008f08a224002d42188411841800274001d81f87d000b607a1e4001a600093000d60721c4003481b86c0e8350761a0400ce000c300052800724002681785d000eb8007cc0004815855000138008682809e00222098258007b82408e00032088210521002c07c1683d0007880018c000ac0d8340701903a0c03005c1882d000a18005c81404c0a825000a08006201003e00111000c301a0600e02e0008b000c6012044002a80380c028050220203200c2c80432001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10020304000000000000000000000000000000, 0x69401c00000000000000000000000000000000) ∧
    ClosedState 279 (0x410020300000000000000000000000000000000, 0x69401c04000000000000000000000000000000) ∧
    ClosedState 279 (0x10024300000000000000000000000000000000, 0x469401c04000000000000000000000000000000) ∧
    ClosedState 279 (0x40010020300400000000000000000000000000000, 0x469405c04000000000000000000000000000000) :=
⟨(br 156
(br 155
(br 124
(pk 8 27 0x941fcdd5ee5c49bd388a8d1b745098e345bf38bfc1f90e181620e1c9384bc2f2d81df612b38fd0e44ad67f7090524269a12a4d1874dd6ac48540f09c49e1053f346a1afc13c1307141324d9493c51a496317e274e1fad82f92ff2482a9d8ac49fdbe7ba475b895c52ef3bfe058b3c4168a21cbe57994ee21504e4bd0e66e7ddbef3bfc9217a4b91318bc68a2e468c6ffe9)
(br 112
(pk 8 26 0x2696292079eb6ab6dcbe7adaad574db4698c8a4d135c45dcb14271f927284ab67dc9609ac4bcdbb2224255784c5f63e716b4b8b9a6becf9fd94e8cf8bdc85dc4ad178947b596c8e85b9bf9db79e40c9b8bcb6d933c7ee225a488b6f09279e9981e65bee9baddcf4939632689a7f3dca65a6f5e391317d02257b7b153b116896d33fabc9adae79dc72fa973f912b15133a55c2af4dc263f4926963b43b2c765942ead3dc31ebce3feca5d2a714a9280630f64fc5bdf9c72ce8fe7197058763f6c8d9451d132b4e217c262e3e0e8d9964a01979375b094dbdc8e426390edc7ff9f7b5129c4fcb7cb3ef5d389d3d9217d433aca00e543b1f9c91a0f0967b08e2483c4ebb785edc2c7d7e46cdce19d8af3)
(br 109
(pk 9 25 0x2e22cf86c0e4df1c4b34f9e953a965c1b8d2088c7285537da04936fc04dff484b51423b696436ce04b374ba8a41493909f2c2aeb1fab41b31e5c826dd89e7391d758fd5a73ac5de4ddd3b4a2b38104c637207a8a955fbee31feb3b4e0ce9a7bab4f4458ec23388c90d8cab112dc584927e33c58371a04d35cf03c23b1efc04f79984d12efc0f4630333ec7115f11a0a3ab592155883e3f5f5be08ee286eb55684e0a634963df99ff38263dbd3dcbeff982933736afaea56c3d0dd238e88789abe8d81b4d2fb689626e7bce09a6e49ad6d112db39efc21d92ffba9445160b56bceb50543a6e86e44b1cf5b5625f53d14871195118afb682b034689b94737e46b69113648be93cf1cb6c372fc4c1129b5edcfa28c6a2b38cb5f5144a92e15ac3b5f46c9ba556e5f98dabe87108eba55ae7d1)
(pk 9 25 0x25c593389345c904dfc4a117d36e63b9f2e6d4d2fe8674af92edb1cfb7ca63f9cb5adca6d2e4baff325c5ce98a923b2d61625c8b69db92fb424f9ee6746af71958e177db688562b77f6f672f49716ee7806af72e7b9fdb5ef91c2ea62fb5af0c16a31608760a0b748f69babc87024b8b8db8b25d7d43ec4592fbd06b2e67225f6bf090db9757b1c9b243fac82986ca75d2a8ce7cdcbed1925e743704b9e2141a865f46e44bad2a499bba55e7785d63a7450f534cef3b85a607bec36e7b680896c75b8db2e2fdb80585a6821ece72903bf4dc7f02a078f82cb61d9eef38952e06dcbce953f9cfbf873cf5ab73884b0a0b2d6270a8ea06bed310387462f5b3cc00f496e82ef7d99cf57e639fda762122fb84e75aa6e5bca99e87618ed118f81d0e675acb7cf89416e5a67a211d927ea7))))
(br 143
(br 120
(pk 7 27 0x650cf94c744e553104adc453080b16af08f4252f6092c2a293258c780a676fbff99e58c397885b2c55ba493c4b373ce8233b1872d351339e8d24bc4d431251bf0e1815268a46e2590549bee8f0aa8a634d5fb2d4eaf)
(br 160
(pk 9 26 0xf701e4af4fe612b68845659fe5cafaf651a7111eac53453cdcc89bc96595b86b722543d2395a1658f102fce11f92f3d78ff320f7248961a1c16f3888c9b7b64bea1b9e796e655f5536c892b63c43c7d0c8bf1def25ac26507ba4cef39ea8e79def39d9a25ba97b1f5127b0d6a0b17e4add9af3b896fd66e7bc4ec53ace85ef39d324758a89054c85f4e75a187d11510894ad92f9852e7e4974d7810bccaeb3a6aa47478099e49d2122954e25a863f7a331c169eaeadd7d6295428173b57b31ec4fc25f506df6aae1e929d8ef9be53a9d4bea31dfed9121782b650e1d8959493d4c6c15892eb89127a31d15277964d3a9c7ce7a725f0a895629bd78145e630fdc93c3b4dcf43fe21ff5077864d65e683b3b57954963525a4a10aaf557b06d7cfb7511f39ff0bc93d65c3daa0f207cf3346a5f10f57b3acbd139e2385f9b8139e4dd9a25d548ef3a243ddeaa8170308ed92be4a6bfc25d5b26a8bc238448d7ad166a3e1f7eb5f4ea4a621fe0f691d9f679db1d5b2435872953dac92f705f27a95a4b7119cff8190ea7f3addb225b7d1aa475ac456e92d926e3e12a9c1516b5addcf5f054c83a93d5fc2f3f8c85f3)
(br 165
(pk 8 25 0x1ffcc20b99f8838a631ceb5ef209d2ff1d2fd5b20942cc73702c2a35d20ff985f0d9931fa5fe0a8be24b935820767c741bcbcf550169ac416e93a97d9fad33bfd7e0b5e0ffa8e828effea0712a9305b0537af0545ba51a890eb4d1edf3087f9de79601d37eaaaa1e7fc649ab145a35d6135f9d5cd5a168a3ad69ee44b9beedf06b2fdce5a6712d384ed7e8f5155e1d1ff34deb5c425d3eae992479e8c43f11ff1abf56927a9244c3ca8a1ed347f9913326c907dbead24b3b4c0e517a8ff3271cd11f988417e4a26bc3f091e8c9fd2a77a3d154ffbd1167d2e6704e5a02e788474a2843869b9ff46ba58213ad92b1624154e45)
(br 85
(pk 6 33 0x714edd40da626de21e1b45beeb72de33187469a365badb212b187692049de28c69a32c9af15e068863a4de8f70421717387e4d7a3184299a6373653d26978929a2639c4aafa7)
(br 170
(pk 8 30 0x14842677bc2a52973a4fc25badd289aa1d87f5a74b999c64bc8233abd45115cfced9154cefba3c825ec50bcfce495432a8bc43d6ab7390a8947e1db666e190288ace52151ce7e8719dc8761f9281505b24472f38d87e0e01df7050a8958a350c25dfd7889ce610ec454ddcdd62f3311ff51ffced1052b35ef52a2aaa6b60bac72a199c7660913a89c52074586d5582b5b8bce89097a4cd7befd377f87ff139c25d57bd8e09af36dbeeb08e662a29844548e7fc0ee6c1247bf3a79f34ce976c876a22fcff20d781de7eb9617a6eb76582acd635bff998befd4ea4b4e0a6ccfc3ea3fdcb047a3e2251cb8d79d50422b75796fc5b221e926e52d9128f621459ee73839c55b6a03f331836117de4f0ffdaf994b392f23c9)
(pk 8 32 0x52671c8a4dcd1ef5e97dcf69bedcdbda2c8f12bc7d3fefb92876ad7ff2aa7b3e074b8e23d5b8849b5e3b57a825ca739ca6e1129aa2690b3e971e83dac7fce72f8fae7ab4751e1369b3e55c314a9703bd18e386ead330a5c459f098eaa88a24c429bb9e36412bce63fe478a2dbd9e9e8dcf4bb387fd51fe1de5b3e970d81c829ba93e91c8cfeb464b34aacd3275a779c521e94a109d5dee79c6a99f9649ce3cbf2588b4e6e7208e79b845e907d14b259e523a5c1225885d22632a2f397873a67cdd2c3293fe07109c904273f))))))
(br 151
(br 203
(pk 6 18 0xbfb4ab7c9e7abf0a97d94f5ef4ba31619487e5b462f47c23607ef4615528c5be2251cfa7d94a31533ec53d5953758a9d9adf30a342abf0a1138e5fd3231672c7696e8217)
(br 120
(pk 8 22 0x452267c512b7cf73d4397fa6e103f39b92f367c0d2096f3933abcee08f3e1e797985c66c174abcd19637e73c84724a0592cf71b17cc297b70fc2422d2a5eb797013725eb7afdd2af39f94e6f461784e582dec2352f027081372ea528e25adc12ca44055ea1bbc3f098b82dee66eb6196c6b5e6c162b1d0e6955182442a1abdd3453984ceee957afae15aa1cf463f22482089cf322482b7970485f0c9b96fa7)
(br 160
(pk 9 23 0x258ef942f2910888bc15cf501bb04b0f1492c162de2cdc5be061381b318979a6b4dcb0f5793d4362898139c97b14b6ca1792c72a736ce712c442697af33b0873d4e962cd63ec53380b2f48159774f595e1d14ebcf7a95f95160b48e1530b99d50f376088ba70c5239737d80549d14913a44c17c42f18e42530946d6a3205c3096dcc37a02e1f531cea926f358a64713b0362bd2a51b829d66b13d472fa263aeb71722deea97390a8a66e7a325d12f64de6b22c750e153911d8691def46f94fcaf22c0b2f3ba864ae2ea3ed4809901c4aea970da377bd8e2282ec4659ec2644bdfcf07ec52517b9f371d39a94613bac2f35098471ce35e22d04ec54373c2575cddd5c862b6f251d13c4a294ee3dc0d374ec722f6584d333bb2a6e02d488833014dec59f070566b61b07984af7b358a9bba586af6732c538e758dba8378667657aff)
(pk 9 31 0x148f4745712242e4160a76c505bc9549f84b4ed6ae23f9bbac2085dd4c2bf29327497b8badf72fc257bc4ee799eeb717dd8c1b62a568a09f05fe266370e1ddfee23d1d1634875b013bfd0ea4c962c43a0b045288a1727a35867774afd499845ee6cb75949ce637217d3805f517047112942328c0fd4ceb73fead393bd0ea412259d5128b46874c3b7e22345f4122586ff2982d49b050e25d0c0a53fc954a6b03c5386c143a54e7cd2936081c4a3540d0e0b2df596e1777186ffe93a71c16ebeee5345865fe25a556ce76284b4984ace0b74b050e0693d96e3371dd371cf5a71471da2823dfd795e179c9b68710b345285c5bebd8474a2e1895d2738b16c2f9ba90ea79c7ac2fa72bd4fd47301e9c656b7fc219b98c63a2b14e7b4e2738619f8db945ea0bf9b0dffd6ea743ba49f5b7e5bb9b34e7499f85))))
(br 123
(br 112
(pk 8 26 0x13f5319d77c4d0eb2f53a86c1b61a09960b1d37319d5865b469ff3d129978adefe134e89a7e523511618865405bffdc752ae7ac58efe074eca58263515ac9e721d9ea6f9629827ea4dbe9f7b502aa5377493ceb9629749de10fb85f09e81e9531b892bbeb50fce5d54571024ac69c728ef307595fd967a05ed29876637dd2a198e44c7f6714c1deacf98e764ec0c4f4be3613ce805c8c7032f8e4f47eca23d2b780cce93ccbd44f8d09cbee8c1d9d9099477dbce24a5682ef477ee1d2db31b90d84c42e111459e9fdc4a6cfb3c9)
(pk 9 27 0x32ba7ac274eccf27ad64995c2210120d150cce173a85d1eb7339a303cbee95abd7312949dc385ce1565716906762524f25f33cdc6729b6ac4f416a86255a8540437188f77ae953173df6d312a0c2aebc4ce7f57442da0230f588a882f7ccc4b6231014dcb7e9729532826a6323bdc836f464a9e8c2d8e9bbec0ea4258b7e574a8629c3114dc2ef4cfac60c269d3f77d8081c5bc4d48eb699c17842f809128c6dc8dd3414543fe9ae139ea63a02b54ddb689c56ec774bf98e2d4140dba8becf4a5988fe6140c6a0fa474625f3d73ccf808faa4020e1ea94d0b852138c46cda67d491149cb391653c3cc5201f5a709fd9f9bff95aa6e23bd8e747a8f7170a68748477d105923685b29ce1724cdc7f708ed0c17656de2711d39d376566200bfa8a6e227253be652584c132999894bee2585ea7e3ac2998bff9a35aa1ccf1a9242a9aa19e93ca445cc16ca9bc69be756f853d197d5d038df957f00b3804898eea42fb48ea18cf0648f1884728331989ff2c8d4d2345c1dd98816581ca6fb8e8c2ce73a316509e1ab48c5e8c236a345))
(br 163
(pk 9 38 0x1f4aca44af885558e7a30b9989be64dfe271fb8bf5e1fc97f1be87e295295f9dc447fd798f341fb7c2cf46e90494b884ecd578999ae46daf31ad8ff1fda9372be930998ca594e57dcb5389aad2f1962697a4adc9e872daa82cad2682cfcfb83c8f84d4e3fc7eeea4a771448b17582d8eff49713d1a1c264550ce93ba66af10824fe671aaaa9d953b3ee0e87057ae6e668198885eef15479174324fdca1df45213134666bb85e164f658a69dcf08a271939445a25a3cca2a773866e634aa8673bf0ba9cb63bd3b03a86174317b66365a37491357c62668f46e232aa6dadd5a8f7168553b927e5fafa0dc73df4224a616981cff268beada19c9c72f9bac3ff89148f4481e0cc48a3ff9913244b47b18be429b9f70da90217f5f192aa886d37195225a8677af1fe262ae518f8d9370ff0d6e22217147a0dd7d26e4b5415f6f2bd7d483f53033b9942c9be58ca89eb0c7c347985440f29924512c0482d96be52872f26e2617c4aa48df2bfd43e11dc2f268cb8c91709bafa1f84453317301ca58fb691385344b40c2f4e037279aa81a25885f632c97d18844b229f78f02e860da25620908cdc7f8b95eee1351a2f5)
(br 111
(br 179
(pk 9 34 0x20854497f70987547fc73856f339ce33b6c6da6d79a52491433ca7d67a330ebaaa016dc915f95966d886888b4024b50f385491e651f14cfead1968cca3fd79b65295fa6224fe9a61b2c7f294044569e388f88fbfb1c82d34a301f7f53a9b6aa06a8d0c520a95fd70c528f622b2d887111f036bf2bfb4d62034532d24d197d94cb52068942a8de908544417f3ab872ca18abdb13e34a4c947f7395fd23d88b8938ed251ba4e94939d86ca4daf3a635c93b3ac9988ad35b85449a3c67aa3648ea06bd4332fa4ce25589cdf821d86072f8a852d153b7fbf5261d464ce4d4ee4b2d62ff94a4ee25035c273cc536d114af7f132a8dbeab591a9a495278e2692cdae2fb514a9ff47b4edc6d91d5b9402674aabaaa6492a41a94e3d249e5d648c6a408ff434a8ff7e2584d954c490226d5d58a06526a550cbebfe787f47afcda9a2bccaf2bfa5c839bf81c42eb258aac5ef09b2abdd212d4924878c4f52f99c529a304b15e3964edc9c65785fe1352a7fda6677bd4b9e47cf463e9c2050e8d19f98c74575825f08999504bcca4a33a71d7eeb39d944bbce4896133f)
(pk 8 22 0xc8eb922510bfe39c95397852c2e28338c95b96d34a28467c41a714baaa98a4fc27f13a4bfde1fda956fc2ee67be76bb7b87a2ebec4a4157b022691feb4d6e4bf4939ca5b8b7a6aad78072f4913399ff7f1c5ff680586af1ff084d73c26f7add5ee91fb0e49252e96a54649e217bc035788adaa8b2098c269517afc7ea1b9ecaa625ac449537f0e55e633bb8c9b52b4078417daff))
(pk 0 0 0x0)))))))
(br 162
(br 151
(br 120
(pk 8 29 0x21c4ae13d14a0a724665a8b8e2c81b7143e5e3a8a5b051293ea1e5f17ab8fc2323ce7c381c4fd1289ff09e5c8b44636116a369e443f104ea19793643b158927dc78b582a2898ee732738fdc2a4ec70c3bbb8b04fc1b0e8dc899ee9551118fefd6a289195cee7d1c9c2a3f5f928e58a15294154591aee13c30336191b43089ead51ac48333ddc5b456082c7792b19c44abf2fd8c9608b46278ce5c4cac227e295270abeea2852d9c21351a7e618cbc22e51b886a282fe62de9f56514cfbf6e9cc2c1283011894af312d13992c23f4ec3230967f7904c5c6327cf738ab0532f84e4b6af4a92b44b2dd418ce5)
(br 160
(br 175
(pk 8 23 0xcb11879d88c749dd78ce3af21af3d4e0213f8e0df357af202439f54f0308df423330499f0dba9ff31c878890e12a475e7887a660209d36833388640caf25ef28181a96f52bd3c0ac3f321c9f8b21f2caf3ae2e6b0891e47d6384bdccce899f4519644bdf492da720699fb6be17886cfb9ee61f4359dd4c4442f7b94f2d33a5c1c08a1d6a0a4f67cfa55e7ab48440979295431a54711422af2e791221947ca7517ac9cf11ccd1f407a4034fef)
(pk 9 33 0x873d523ab0ef2f472d886131f88e8f66a7dd6aea988883587e699695d7a0e39a991dd22b8d30e02caf40d7d6f119a31957c479661a4e3f659a6c4c47cd4986cb574472380f82e91b19b178f861f5058d8378fa54e1ef56b60ba57d8301b2f57b3e62e0995d32e4bcb528c433bc4b92e6ad6951152738b30e0c61f5e7836058f9e9aa66f7897206bea51661f4afac7d337bd1e218088e380e5f73d1e2510c1557b341301b5e3f6911829d42c755f7a1db58f62d4a66f7a783a36ea2945adea6074fc6c0e64f791ebe1b66b38bc8382f6767d8e332ec3a709eea9774b159f52af0531b2d4e537a3a0caea1e325929d9d3339d8e12047cd32827692bc477960847cf23d3ccb3598ff4fbc33e5d38db1aac823f31cc1c36e92fa902b9a7388c11a3ecd1383626b504e7d0fae97bd4c58ac7ce750f2fa0c8610ca5645f74b388fd7a9c13cc4b5e3821b344579e62f7810fdcc69af6531fa43fcd1e97acea69bc99ae923ec75e5965e66ad9ce9f878ee2f65015e4e6a47ec50a8a5a30a5ef658aabf340662f87833142979e91b7a999606e0fab9bac2c0b82054f9d8cd225771c7a2398e7d2f2435390e040e577399b9))
(br 170
(br 95
(pk 7 28 0x2f36a7382c5e1388c4a723a296712646b47afd0ed2a28bdbe4edea623583a0dd2ac7cf75744a2ba623ba7f2ccd2dd262b27f1c0719e9ccb4f1283598c9f2daf265e6848c1727e6696c7e2f5144a5295119118d5e4ff513e3466ce536d71a8a2f3188f1)
(pk 9 36 0x18e13a2ce5ed8bd1ac533d444a17b17a8824481a525765873b97b67769754a8649579a70ae9d6c73a9ca713d8e6ed753b40cdd0cc3dcba733b48943b4329ef2752271e9bf7bc91c23a78d047ad146720b8c46992a5526be0da3594d8366a339d28bfe8e235a9651667cf75f56a15195e4a6d3e14fab90becb723aeabf5e69d58758ebf139d4f49f12ad97eea575a3dd47bcef31ba9417503696ebad1ee62be8d29f0d435e42712a8b9a0bea756d2e975295c445fea2509d1e3dd0f0339fea56df6588c6a8f392ba21ec3349ce8372ba771d10775b278fa2db913ea1eda593d1288913d57c270e5a48c5f3d874e9440dd5c3d7d1a3a571119f4abb78477b7d4ae93de3911b4896e95f8eaf2eb4e5761a9af7bc82eb12d1ebcb0d1614aa4dbc5e22953f1a81a1b13e069de355650dc9ce3aa9632f222b62321e3472535e292b678c6f45f04d3859a7c10fcae9309fc31eade3813d25f97e5e2baf7585d3b61ba58f9623ea4cee3bba85ac165a79d49f5ff117d5e738bd86294f54ee2eb450b))
(br 175
(br 95
(pk 8 21 0x1379639eac72f6682c69533b98f49b8e0cd1827b4fbdce3486b106d2a2daccb098be760a4be0c8f8358878fce83bc1e3af2ca0b14a98fc06f532e8a2f137c472f6eae4874f3204e09f2e0ceefb9b40ecf9962e7fe22b8cdc823b9c7264cb63acac5a390d74e208b2e41ad0fcc34c0c4f66f4b8cd94745bcbc4f7fe07515498fc4483ae8456c22074cf98466831112617f1f11a5659cc7950451efcd4b8965be54a3f0bf3e970b96ccbcd1912bf7771de8a9f)
(pk 9 33 0x95e6e32f7b6bf1df0dd70e6709f2f591ddc874a0d186272ca4e7fc0ecb33d7ef6c27d4cb0340e77ae91ab60a5cb499cf7ac81d2d1a41a04f0f4475298333899d72a39bcd384fe3a937bd5d2c9de673902d1381c5e5b3f0b7afa3fd5868b63903c6b46bdb065afb6fa8d473ba33a26c755ffb9d427eb38f482dec4e59d09d16157dc66930390e50c2fbfe54aa1e7b7badb6dea7596a35d6a3450660ed416759387fc826949ca4270646d1bbee738334b57c06e1b6f52e941c2dfd5f703a7ba4cb49a2cea1983b501c9fd60bae883eaa4c16b2439f77165469651ba4f8ee4431873b6b6145cbea9466547d1a0e5df2da5d2755265fff02c96469455f4fbf14d499c59e0b3b96ef20ea794d9ee24c2a25a06938d4cf5152e072daf2329f1dc75cb05af8cafc218bb9ced28dc1982d1607510aa863bdfb91c8968b61a4eb54b82dd6074f87ffad15d245de7340a5dda735c5457b6596737477512baf8b3ef46a2cb62da9b16cd45b0771526675e48c7529749d130bea2e4139ef3fee4d2033ea751f20dce1cfb7ba23e43c1d3114cb45f3168a56403743bdb5ad4bd89afaad6bf515f0d227591668ae94ae58740e176719ec5a7533bff8359cec7516e9642da7af))
(pk 7 20 0x1487767dfb4b0d3350f04f57a3a2c45338fd1a14c3a34b26322ce41ac28c687638359eb6ba97a5798cb1f824ef752f251dcc6c13ab91c994a8d4160a1371ae986819b7c18e5cd6c95459481cb699806dd10def04a0d8779)))))
(br 139
(br 166
(br 140
(pk 9 32 0x38efc1c9a06b1d034384b1d83b8dc875faf2c3fb9794f24e49ce9cc6956d58a03bf83b5f3182d9a49c8749d9a63bfea5e59c5e58754ce4d05baa07c4738f89dd533ad416c5715e4c681ba850bdd42f93b14fe4a3fbb825075e56c2f71396291982875e411c1dc6b51dfabd0cc5464e6362b12b506673b2dd43b129e827c746eca4d3a370f05a06e22588f649ad7908db32703ed154bc3b12b69fccea2bcc6201b8a9436d7ebae78f58ea60631eba239b4fa73cf628ec73dcada6ce8dcf209fc819cecf70f3879f47b259b4791a6d988bf1bc78a5be1b32e9e9464a94ad444e69b39f1e53c231f29ad0c3ccf2f98fbe638db7e95c633de8cc4f7546da3d9aa8cf4af6ce77088f30f384a4139d2096c4a0e06dfc27192b2ba8f6791e23b148faa0719eaa255a95aa52ba82051b2eccc6d847568d4e4f5bebb788a1e8c9feba679cc381caea3cef2f89c7a7b21d12938fa9a028d8693e3949c59e12d1318815c55a230ce29e8be4a3a3ea31673f)
(br 120
(pk 8 20 0xfc63a2a34e7976988c8b6197c4cf7881c5597ca0b234bcc50dec93cbf25dc44c5e8d252d56c6d0395c3cb855afbafb2e0b60a1cf49ae47a30e1db54c6aad4b633e8a320ad9339b217afef8e5ff81d5889655f88cbe8749ce43f27afce1256c95f1c6292ef28f3150e67a7612cfcc5c31317f790ab6896c36547c7b83f7a4b2695dc28f4a323ff700ee4be2323e2f0aad5f76549c1f57b6731d8ab609847dee5f1aa4224bc23a51a352762afce465e1a1c7e2f1cb9d5ac51305f942fbcd143f4f095fc7babd1)
(pk 9 34 0x6e5d1e2c8500e174487691a6878772c3a6624d91e2605637f04c8c51d9c33127934cec32fccc7899e3fbb8463b08e7ecb04761934e944be4d6d28a08d4a39f6390f3b60b7dc5961db6426175d18e971b73c6631e670fef25f88c4c0edf3e945c82a1e5272244a3aa42c8392a52ee3a0eea86c81f131c275e59a44a373f8e84d7c1f854b876a272ffe7749c776784626cb27ecab048e4a3e9357d2e5bcd21fceccc5a312c16739dc8fb1c3fbf73d9b0e33e8798cc526c139d21d7f860ac9c7b8ee59441c9711f1da263bc9030afe236c84ce40aa7a8e333a0397cd2cd7f04f0d8fa8895030ecee0b8d06c0abe7a6599f65829d998aaad815669596da447ef28dccc4bc89b0dc4e2132b3aae439c48771235633c9c3f778fff3c1b26d3104cf611c3dd4e3e26ab847d582679792a63ed2553495356095d2b2684c5f9f73c720e1d7f2b99c658d99db65c15659c59d2b1e3a854e8299d8f96cc1ca3d29fa67548b395e586e62e1e47dd4892d918675645979dd892b99548542f93b2cca8f87fd59b03e12fc91cc68719885716d69b2c0eca670d97d4d06cfa05e3836ac7797314332c8cc6a81468d63a7675fc565f45)))
(br 161
(br 124
(pk 8 29 0x94257fead1df49ed361fade40dce1155c0d14dfdc3f1d9d6e94dbd82e90b09593cac5a294acad15a9b17f869dbaefa15468a6d3d270344a56f4e6c0bc49791dc2d7dcac3b691d5fc452b09c0effc533597e8d625165bcad1b93c19855d60760ba5270344a8f80cdd39b7266f2c2f9cb495dfd5acf8d5be9766c122fb6c694d396d49faad596a18bf791a7047383857eabcad5824d63ecdb2c3ee7bde3ba2c0307d492e2774896bc3f13)
(br 173
(pk 8 24 0x26b8b19368fc4a73d4261f97b0cbc91fcd99b561d812c6edd08d126627e34656c117e3174a1c5f529733978fed2c3ca0ecf7c38bcac26c1035d28d39462e711249e312785dd202c35ab15d61311e58ad3aabe55ab6ba4ad18bac27452ba43f3ce5ef0cb7b2c059b295e40d1195a4e72134635e75352fe6c12c33311939e9a5e43e6da3da627ab7488a52618af517af3dd256ae57b48eb793a5a6d456260cb48bc08cb65cd934263225178552e077501722bda27857791eccc55a8f12f36dae794809f9d)
(br 103
(pk 8 30 0x226baaf5e3f75b4d7902d34e4ae8a88657e58160b54528b95a65715d345f0fce727b29de1da449e8ab0f0d22ab2d904315250cab57ea2de4129f9d1340fd765a05182f94aec5ba50f6498c86cba567f3c3da3e655919e82bc824e8b865747468a315da28569e41b91c570ceea76d293b4ebcaeab4d2a2d4673d8667c2d2dcb7f1a836112aead08a50f26a0d5a97ca8fe7994366a65af7452f27ef79c86a198be040277dd1074c68c5f3fda56bde1b066bc8083e8f2ba65a6fe1ce7f12defa282ea473933147819a4e7fc30973339e9a39dadd013de6c47def26abd481610ccb68d3becd90e5f0fc088657bc9ffb295e741fe6e0dd96db28a2fd7934d2261cfbf193dc2a8749dd64ed0551af39b19edb09c0e525e5aafa20ed43712b640e7f09a4ef7b2d9b23)
(pk 8 30 0xca3dbe0cce40e1560a2ca41630f33895d27e114460a303997de21a344d8f617294d04a73efa9a87058ec4d1313da423d90fc46f7978755d4504c0a31789b4688d1e2b525909a1c538a7fe9a1f9143f412b89f86a29cf188469383a9ad35e5f5b43f1d396f9ee9ea2810c9a4694f3de7ed31188a8f2bbf90e7dc7bc3ab4bbdbdd60cd8a595743f77279d36a26e187e057e17899968a7f3487f950b28b5ecf0d4751f0e586eb4d231d9129dc2f9782eabc82bf126e936d45cd88d6a021d7fcb))))
(br 120
(pk 7 23 0x27aa8940e67958f764827e87112cd8bc4323e5d1dba23394580dc274a33f523d8891785ecf73c436ede55e10efc2533a0a3426575f329cb0416678ac9a5e641fe512746eb55461385545a8b3f39469ce9e7febe95c2b2cdf5b24f45)
(br 171
(pk 8 31 0x710d1e6c0e741d70a7876be852372946e1954148c575c7366a0feae2866d1f75a1b88d1bb76a89ed9cf9547697caa621fa2dc55836cd8f79fd6bf955a45ae062377385544c693f8c994fe527a32ad73dc21d896a88d1b84d27af0173aca0166c976ef48745ed5d2773d0dca4f6a875dc47961ce5b859b5b1792f23b6298efa5367a8d2bb2d5e016d95a5c2edd00c4307d1e52410495d6af6c7eeb4ec7b77692f2691399b939546a970149c3f092b91f25f2c94aa2a39e25e5c5fcbca3d54199fd96af2be10fc4f3461e688268c45cd833156fd239fcb6350ecd19e84f2c61f1af49d968a41bafca4a2852f)
(br 111
(pk 9 27 0x77710d9ceb502b48f68f95719d24f023f29b6f6cfa8a722f6081c61e6d450f6a2927cd89788144e135e4e93f349efca49c4a0a9a66c6a0971a0dede04a6e082fcb68c010a8f9d2726928a73f16509ebc577bcd22f1f88b3587e0f54dab206cfe0af14d6384c3f73852e589e198f7b513ebc8f84d7f69388bcd2dd699a8ffc61fac8fe0e711fed36b90cfbf1a6d50617268035f7925d031546e78cf7f5142b571582a3e469586e0cc4a9390ad457399e77a2ca72c4694fbd5ec890bb3c8a8ff519378804942665713f096969784bab448f673ba948f945572f38a5155fcf3a74dc61d2a9cdd55f6daf2c95bcf10c1b152bbd1ca6da6c7719b605a0edf26b84daa4dae4dacdbb8bc2fa8ad3cdb699b5725c099b998242e52e1aa15dfc8a2f9a8aecc4a2e1f514d89e2b26a9b0e958adf5dbd4575d5082ffd73649ec5a2d6ad78a6d1f361f7d2bdee66c823567d8e1b6f85ce4a45effceaae2b8af9b178fc0e4de792ebfda1fd357e95026095c05b57d1ffbf8bc299)
(br 106
(pk 9 25 0x5620887795f45614c7c0e71f782c084af43d02aa0a3e91d76a549b8a32fbca4bcca8cdbcbd2570c95c5182cd52ca7b15494ee0bd20720e6c7a23d91dc9a87384d2a43bab0a6512c13e6df8bc15722b9ac8213054e42f56ef369a5be350d9c99e7780959dc5ed9e93a979cd06dfe5c7a53546e94de4d28705209dd9477af23bd5b93f8aefc4b2fd0fed919be56bf86dd4eac72b6682ed0fa6523aa6ef173caa5e5ad9a8763ba4823573d5b7d1de3dbaab4ee3eb9e41739b5f1a36d135eee7b04257266cfa076cb6efb747d7188c431aa0c9ee7a54df4d3363605072c8a45246f4cdaabf87379569ef502845cdb294dfaf95598807cdba70e5a5f4f4ae763f9ddd22fc2f0c82d9118ee9ebc96c5e25158543115cd66ee523c82cc43dfd40a5414cc46aa4750b27af2e965052b62b91580d50a6d9adf7733d0dcef50c4b65159ea9550cb035536fbc97d49c1f63b8ccff998a92f286ecaf7a8a4ea7b797482f528fee94109eeaa66b1dc0beae420e6aa9e89cbe839ef3a8588dd60736f3920ad9792fcd99)
(pk 8 34 0xcdbc903c520894a4f4ef3376bab8cc893bdffd0e0682626799aad9f2b97ecf95bf85cdbbad2e7a8a0bf1145ebedd7ba447e3434e6af214ea876295d1abf2314b8e6caf087950e13bace4ea46525f9e94522e685dd22f91f05719a66af7ff3bd6a13b29ede4662011fcaefbbe8d9f049e998ad7adf949cba5a43379a237a0aaccd9364e6433d359a26579a99bc239752f3855e13514aee7afd9a0acfbaa5d9bcb02e93400b49ead6dfbf2b0ec12975a8d4b661e6c4a06b2f34cbc23ae8a4502f8a4e13384bc165411bfa546a4d659cba4ac7216b53314f)))))))
(br 143
(br 141
(br 118
(pk 8 30 0x563f650587fd0621a1b80dadef69a9884717de8864488c169aa623f6189aff8932b8f61b8d8270967d23809dce59f7e255657786a7ba789e76cfc46c3af2231ff331c96e197d6b24d5836b59ee24c8d63f06b53104a474b5064f67f1f0e55cb8f7d573671368c909a5f27b9bdb10da602ea543748e092b557a3f21ef2c481aa2fe1fed0cf7bb8b0cb7af265f4b14c6059c4e396f58afeda3f6244c2bd7d331f8148e4f7303506969fce8891495d54bb989305d3dd440ec4b681a7fad07acf5ab055a3a9a0cd9f4b9cd5ba5791f99dbeeb6d2f248ab25591)
(pk 8 31 0x13db2ad544a05dfa34e42a97295783a23e2b581318a63c3fbd5adff1cc4c895c15933bcf32c3d951a67f15f9cc4c13eb15c8d863fbfead0bfc51e576194d79c58c6189a78ec92a309825452e2951ea1b0c731d052f80b1dcf5a8259f114ba8c97fd5ada57a949d3467881beeac4a63066153fe4d15a91105a47e626d108ed15851d011265e0731b99ad78f8469a633b6412961811c6cf71260d6aea0c6a725f635b9ecfa5c4544ceff87d11c78a5758ec94ec276549d5f9620de9d2ae2f36d1a415e78b9bad959e49a7799ee793d867f562bc4933d918ef58d5ada419d2bc1f10def4b4c67fdb4ce2f15a7b9e23239cd964d8f15c9d452f45))
(br 161
(pk 6 17 0x57247e5eb5694622df5e22409cf6b910f2ab396a4d01a704c94257b8ce74691d0e92a9d8a9221efe73dd54ec4b14833ac15172c564dd9)
(br 81
(pk 6 19 0x715a822465fbf9f8e8c614db5e570ad94a318fcf888a21a5cfe1304a0f8436769d11a695e9ea2a9d188d4cecb)
(br 166
(pk 9 30 0x1791ca34465e93a3c2f130befce13d85ecc40ed90551a235a489127fd486f2b0c32de54f169b9e714d0477384d23817f0b6f059c59f11f39cbc9dd55312f3d4d20b7206232d57a3d70da846697b829d4e7e545e5ab1790db0ce7ca571f415e146fdc752f631ec78535494cfec8af8c690719ee10985e361d2919a516aacf24e269339e8efc76c895557e93b6b7dfc229c2ac6902f567fe19209c13ccc8c1f5cbfe2b0a06f84971c93790a80dab31fdaf6c963fef5a6690c773c905716b6b7ca4fa6389c3c8e13d7b68725e1897b4a3391e8ffb855c6e0749c2a238239e9fdb272db1e4ed86938554339efc3a81f76e4b4b7d1e0a1db8db5b22566212d123648d86267ea73691f24bf81aaa662df2bb668a0ed81a938d98d893924b3c8d6a620f97c1ac43c4aa717f532ed6658518ead2f84c820fa98b65c726476f99c5f6ca8bb51a6d2b64a69989d)
(pk 8 34 0x1fc0aaf907b6fd5412a1e9982d73faa2cbfe26622693d96c32ba932ed629e136c9c7f3f3a579a8fe418fead23ec107cdb1b74a34e8d4a44a22d971ad6ab243f0a6d068bf6a08f814917f88fc36743bc21db92ac62198a4f5569ce13462e15ac2caa4626874af55c691dbe8305a312f3a817b497aadf249a825862fab956310948c5f4d228ae36ceb0294bdc972a288786d4c4d181ae3559f11b594abadace6198d16e94681a52228d5c6b5828099e9c727f5e44a8f4683f5e5956a5263c7a357d867fe48ce5ec15143f1304e3131abc67753faa8bd87c265cb2b9354ef41f8cf23e21346a48ca2070fc4e73384e7e133938f487e3b46af8d25ea2a3123719ef2a6211c43224a5d29da3161bad270988c5fc2338553b6596af26ab)))))
(br 123
(br 103
(br 111
(pk 8 31 0xae8e8e2fafb8a1d87792b93482af0bd91ac6d8e3d8acffb6c577d15d7f62f184ccc41b722b52070ced158ac6d9bcf8259355e367bb6892cdabc747628c8d6f4729b2b935b40d7f5666231dfcbecdee8ff9f2947cb47f66dc2ee1ef155f1ecdb36e3a3c4fe33933115b6ee8151b9715b36ee5306490cc1b2be584dcdb686c5e456a348ed336e395c2609e5998949b673be06ef20d91f63e6ceea284ca798647599e789eacc51c19f72981af7439c9272cc31338ca62a2b06249b51fcfc2477b82d47a5dfc3349d8a514a42736c655ed2e7b9fdffc36ee2b3b811fd8652023f5ab1ace589df06f6d1)
(pk 8 34 0x15990b0147bfa89c454411b6acf75d2a66410c87c0d066cfad5a6e3af1147f440df17a3dc706c237bc8d998b8c0d65a5d6acf877c415f7e61ce0cd6b5e68e7612de652a2eb3f8f0ac15ce2792491fc9265bb947d67c04442e52e347a5a7ac70cf35f0a39fa3eb443998bfa8ef8fe0a35460ce863debcb7a37735aa1c3b71b0c9a565799b71a262146af6cba20cc165166293af2228f5680829ed14a266c28c3619567ac32bdb613866a32bf2dd69382abda3c4652ee1f82abd9b1195ed36b36e311998e285725c8feda752af979525e5c91293a862956f36291f11abcafc2651fd95c5c699a4702f12d324b31148509d1e7e19727aa2a981b7713))
(br 106
(pk 8 24 0x362e52c17a6fccc77af8062c2b32e40e536d033c5f8ab7f0fb8b992b9238de456657d3929b6914567bcccec9729a4c3273440b992951e33142316871314b7cf63c1456ca2b138756eecac133e3111899526286639d6f14a68232225957dd167ddc50c516721439678f23119a24aa88143613568b8dc56c3517f149fd1bb69c88df747828591e5605aede640d05395a8f6b544899224ab095e8af8828facc799c595d693b1c733b3ee14e8ce23d9f6b126d9ff0a9b42399c6c1249d4a0c7363e6da0d6b4b8e8da3ce71c4d9529822ce1156528332f79e88603c2e9)
(pk 8 31 0x2396b44b8dba68cfeda53af30cbe369a66dce1713c8a8f113f8091f05a289e2a3bc8f856f20ce1ba30a288a36ad1e2202e12f829a517f378e5e4cf18986a4a2abfdb2bdc9988562345e623e22539986368dd8e7398d1e39c3646e957a8b404774f13c05a3333e6028fe30a82bee19733aeb29c90cb7ce133fcd594cc63bca82976f675b13c4636c47499e8768b331059c84e228afd6170a934a518a4841a4d6c95527cd8a4ae5cb25c61e2a3d7925cad1b9ce4661a79cf2d17188777b24a615edc4a931d1304972ae3140c4b4193dffcf733b8d6a09a9b6af28f4ab7e89befb9bea2a6b8c0ead5a96db4f46291876a2f3392989b499c63138b389426a327)))
(br 95
(pk 8 32 0x25a46996554fe2ad2b3b882558b3fea2a984ee7a18b392d27b740443ced948caf2ca411492cd1d262936242747b9ee1699989ef960d19e55a3dba662d3719979b938cb672f149efafae35688697039ee7fca40d197088797d34759cf969d84d2734b871c7154789e9e355944563b36dd4edc267096d5e253638935f527af62f86b06613cb56bffb8c65fc34ef8466a4ee332ada1555a578b8ce31e7b8cfc24d23736ad09d4c53b06b6242b672fe623e178d3c2e332db3a4e6decd9352ae3439fe9c71225c6662dd4a8967384d3cfe0684ee69d8a77d63934fc5179b19d0bc9446cd11)
(br 100
(pk 7 27 0xfcef07f2a1313a49bf1899634b55b39d267357293cb5795adace2946a3109d2aaf09f18cf4e3ba9fa92a3f03c91f82d4f0e0941a3d966333b0426af0132d261fe6db43fe133d7e4b21dc38632c87bf7b6e6ee2fd7998b683312d25a48d3927a93097361fada313484b4ec349bc8e5c2cd896caaf7383270b49988175e93bba3704e263bad9ff12d791dcbd255bd)
(br 111
(br 175
(br 140
(pk 8 29 0x1bf3b268d4db53b1d549f0657735a949971ae914b2e54a393143710796c373a4c73a4c879d2a64397d49b997af25ac53061db14ebb2d41d538c39d74444f520f9e517fcea49b85c9d50ee11939d265712c9e5f3baf2c321ebdd21ace60e1262cf8bd6b96bc945f71910f27af3d68a024d55de22912e6a8dedd2693b28fae7badbe20a9998b97b798ed1896ea7e46b2c8fb9e3539ccbbf0a997276391bccbcb97090f3b1a373dc226ccbbf49ce4bc8ab9b1fa97965afd49a352729372a2e7862378834277d72a35499b7a1ce7259944e30faf59943ab6f3b6d1e2450fde2a7e61868d1241e2bf3ab3dcf14a93d78be6ed263f4edef65935d5484f293aa117e8d06351fbefc4fbdac1686dfc6543f7f13ddb0344b51e91b2d6dd3de7e3e94a881a72df49d4e0767)
(br 105
(pk 8 24 0x328a2e528d45aa34e58fadd28df841a4cbf8e0b417ad6ab3c2a9f9044667bd26a29e7f5f8fb06c34ba5a32aae2af288358e0b49ebcf51c996fe2e526aef30698371116937308e177552526b5812aa8a98a62f14cae3eb3e97e78dbcc8e616a0c7e31315f1909ba4b7aabf89e06a8a1361ba51aaf1941b8d4e47ecf32ca7c56b1fd6c3f1fd07c49997952954931199961696ca64fa4c758736c6a2f14d3ce55784ee361d6a352f6322f0bd34a4db1a9a4c3a2531fd96b78d81896dc6b5fb8a6dcc1ad9f70abaaf3f9ddcf7581ae2722f67)
(pk 9 34 0x1a4a5064145a4e73bb6e17181895e836388afb8354c44b51a662f7d50bb0d335158e6f9131af6e8cbf9c265b2afd16e5eebd3cabb789c3cd442626744570b94af8cf32bc9c6c3a284b61dfe4ea8c0c41b6dee23fed198f3022afb1cdb551b1f53b67c6a52e7c3d4a25f7307086e13191b34d7b84320d1aa98eb27ab6a9c46c9a0d5f23f965374a6646b5314b516c33a31541a9da2c16ba7284e717380deb33c529564edb5e34bb8332bef2e613a4ccb0a7d6bdef2fb852737d9e1acaf0cd140e555f01ac739c276d14b499989d64ee6a243ce252dd5173db40e06a4ee67f671c5d7de069988fe433f12d5f1917d9ca6da7799eeaa28720e9dccab4995f2703136f5e4ee3fb519cbc0557e939cecbe2875e5441996d4e6dea3bccf07af057ac262f978be7ee64f33b932c64cb2abdb46b69ff5f9c8edde586772af51b2932fad4a54597eea1ad44e2ce13d78cf4e2f1f81)))
(br 65
(pk 4 8 0x6597abae10bf9a9d5eda7f)
(br 171
(pk 7 18 0x32e39b68c71cdc9cc66fb956d756b17dc2d2336e546607104cda995c3f72346b5f11a4537beac58ae997fcaa5178819266e988af2fa8acdd5038d2bf75c909894ef962bb84131770f758476f92698979974e557f39ed)
(pk 9 26 0xdb14a5a9556a474195fb4be9a3dcc8db738d4927f6d29a5ea8b594e49f9c44f53e11fd499ce3f4903f329324dadcf709fd06e79649a25f8e609dee9dbf98c9d990cb13192af1ab7c92976d90754136c373d7e62623f7f0ca9ab50ec5a213055c24d0109a1c0e7ba90dbdfd0652e1da5d294d558962b684c6a77651f79345c41a055fd44943ae4bddcdc2e235016fabf2fa849ea70a7a98536507d495d2f54aa534d1a887b98a7be0715e8b90c9fdbe57b8df8d5451b271d5555ab5a5a02411f46b24f71df49b881d8ee69399edf6d4a979cfad28bbee12bb8687ea26d263f9ecc3c738d5189a4cea32fef728b962abaa9a921d51c9c62693af6353af31d7dedd1ab98d184e4b639b6d3034fc325f698d49ae65e4ae32f761ab4db39f5e73db7a1d1abf12b2d27a2638a754c606ab46aa3d27532e88d443d2d46a9318953e2e45fb29cfc4648222b993ed60714c7893cbf2a73c4a8736c7b115796590e7e417331a4e73a4c93c4a4d49541ccf70b1d2a5f9b))))
(br 163
(br 103
(pk 9 31 0xace718f34520d1edb4912e2daa1b7d458315bfe7d1df9fc135eb549dcc0b1366c5f2f336cc54eee17f0e277968a72218d2cc413b6f46e399390fd6638384c77a733860cc4a66ef27099b32bf3939ce6bc95d61a3d957970e6dd693a7605b932a902dc2199796f949cd5870c838e73fb99def6ce49e5f691fc4cfc11fca5bdce02c30661864b3f690ffee4ec0dc9dbbd1e655b0ef81c6e65bc8ef025fdc66831a9ff10f8446e16968d57e43b9e8b40d077f168c9473d1439cef3f7089c77beee36a6546e2f2991f39dc903708cdb9d948f39f856a253313239d4c73b870c819a5c351866fc8f8d33b5153c5f09ccc49e728f5e7ac32e2b56693c0d47b1abe481323f5e8ddd6bf04e43719b7c4a939ff40d86662cda48242e25a779634948d2bc9989ce662ad1ac0cd25f225a652cd871f47f218d36cc4436d297dc4e7e725e4098c10d7d1fc234b98cb6886ca40c2c8931a68bc87de6f6d94e4ff9f80bad74af6f1a56fe1e21cfe43813f2a53ffbe1261d95359fa3c04d1b87b852766dbe19bc9c98d6c4b248edad49e0b75b7d98b2b6a3766dc24498c4b9d9c4cbc266d9891f14a5b49cff896eb5f98c9492a61cb497b2d4eaf15)
(pk 8 31 0x290da37439db1142e7325d6a1d2677b2b8dbe66d240d395b0be4e22497f0588f09e93aa8c41333fec726b7d2705e58c4fe8b66c4550ccc51e8ddedf10396c3993a4ab693e646265b358ddc26bb92737842966cbc2ae2a4c167f346afbc918b9ca8e44c9e39334fe74e6d331f58eca8f7ff3ffc6e4f33604927f259036388672f6d9a9bc40b13a4e9d9250ec739624218aafd1e13a4e9da378c55a462462e77e662cd3294e6e5466d8fa931933f11db927faa39551342c68c0d395a886cd4ecbef4a0e489ece74d0c531899b7966f84e11898c6fc4cfc77a7))
(pk 0 0 0x0)))))))))
(br 120
(br 139
(br 106
(br 166
(pk 8 22 0x38934141bb17ff3bc7f05258530e9bca35a928dc944760ab387f1314af83efb99de75ab6f144adb4ce9a238cf358c2cdeebd515f93c7a4a410167d2e2b338fa0a3b6d19c0f3daa7dc6c7a49945fdbef3877bd3fb7f8c1c0701c47511143c9b63e8f6973fc0caa5bc5eb5126727ae31c92876538e5a95aa45256cdd7e94625099ed452e572ab1c733d86c107cbe877181db4fe449790da1ccf61a5eb446638ec44d12895b919c3de8839fce1976fb8e6e33c1dabdd09ae4c944fb84dcbdd9)
(pk 9 30 0x11b88fa2b11fd3dae2b7a46e06e66dedad59e482451ec15946e12c48d344dc7098cfd2104fec5ca722092a6b553d7528f666d1bde4cee909bbd375f9449b44ad3539191091bab5adef0d99f293c7d6d1147825a697c06e94611c27ae3fe3946a89bc27088dc3dca34d61928ea9b24ba2346fe26ed1bed1db82399bc9b2df195368bdec7266c33212ef226eb91baf9140aaa5bd19b84ac717f9f9e2ff195d1a9048979cac4b5896eab47752a268ef08f88bdb21e912ef03b90588baa2743de4abd274914e75889e974e9dd3ee4fc725d459b30a76694e7190dac6dc4f7139225624bad9151cdf99b27982bc92c28613ddf190153d9e6e046f82d3456ce8b67caa658a414b876350f798534765f898aea928fff82623b1426ac7de4a26ac49663e434dc8703a78e44a81ba53b799e174409a699f689bc649c0f8e1ef4425df5adb82f67dd03b6763bee2143b04167ba5cdb6faa9e9be5fc4e10a1ef100928288add1919edc6a05aae11344a40eb68a5c93ac5458fb21ef167caa9))
(br 151
(pk 8 30 0x1441f989a3c3603ad99ec101e05a2b0b38d99f97624499791512d162508ce8b9e0907184f611df2ca0c235d47978c8261783a0def04885cf2de98860d843c69c8388a91c4abf33d2e8f71e6596f99f63f458e326a19e0712f3da16ef20954414e4c68b36dc24eef2153bc1cbc73564617c8e516bae957afdc47b7bc122102128acbcc297d722d7ea2977109db82515838f6b53dd2fcf8c8b5bee9450100a8a6ff356c3128d42f97419ce8afd6e73051395)
(br 161
(pk 8 42 0x22d96b121ce7cdc9d93579e6d1825ef108a61e354bb8cc57946411344327546b146e3b07c0d25ace26af9f72503126e2543809ba380dd45af449a0c43e52baa3468749c82020624614a3746a689667ba53707da602b2438872338495de0375168a5031546678089ce62665ade19d5d0e04ca5115ed854272939f2720bff91ba2d9615a8d1a9a4581197bf377481d8391b2755e62ca1c8dca535d362e4cae6c134c03a296f74afaaa076ac46738948396032a5e4f21f156e076e472cf4b83e5f338e6c5796082d2deffe62a8b0e76c2362d0c72198871c8edbe7badc9ec52c96f137784ddc82d12dba7789c6e3464a4589d2a157dd9527d90777e7f)
(pk 9 29 0x22c70d503c460f8fa8f2f86dbe70de4ef7273d5436b625c4f15a655dd17c9aa42f024137655b56ea29fc71133640b8da6aaad5e56eb561cb8c82cdbca42b2a2322d1a0ab645e08af0317d31ab4ef346c7c0d2df161533d27059b7a35fcd30ce4ed51bfa9e452d142876bc9b7a4e6794569f1ac4a6fc3ff187254bf5f2566c03979376b95a9e4456d5a8296a471a17958d8476e0d9a36595d152707b538671a1cfbd14be4ab3b740f1612f452282dba4afdca4be4d4381c47790bc7b618a92e6bfddfcfb96c36c329439fd430aade26e6cd73f92e956795a9164be26d81d977f948712b158662959185e15c6a29fd7e1339c4e1e876229047b6b82d9f13554d607010abee1e8393482d706e4ee23d80f54bcfb81c94479589918e13d628cd6e3e33ef8ceaac3b5054ca9a0b61b161c07bf3882e0b9e6268659cfe0b4f))))
(br 109
(br 143
(pk 7 26 0x309eb3e2101f2ea2a5b5549a9c363270ab6fb4c1f1ed1a5f208054e5fa279f5ca5b4a231d267092a8a25af2410cfc3cf051dfae8f099c2bca930aa3ca42944c06e21a35c80a68529b8e51e3)
(pk 9 30 0x33ebed34a823ab63b7cf715ab48b69246d9b04a632fb7d9c372e39130924acfc6c11ed45e6a28701c6770f1fa86df66d821351e673996ee2c6072a73c72b2de67bd0e78477a4ff70aa8a234691b945fa2b138686e30ce2e25d3d46a37ca43de494a26fbd258cae72ce3820a7099c3f2533c0e13b681ecb514a339e6399ceb855436395ca5a6025bc2ee14399e0ac65ac443b72cf8a5e658f3cb1410358e67c5c16a862596f114ae52cb31899ce3c6363bb87e572b7bcd72b95b6f3bca85f2180a3d244b6d63994d1c26b8856a836763904ae522531b9a3c65cd3a933752a2526e7ac10994d2aa19178e63b197ec435e3374ae1c020f65733b16999d7920a5c1c2e5267a974d60f8542750e35b4cf1a020a130ab2d2e0f26f1e4def29d89633e367a7b63005ce3e3dc11c85e1c9728a5f67e31e9292f162db8cffab1dbe119cf4daa285d8c09b1b1f2d855c92e7b1cab07c1c631eda6572bcc390ad8c18952521f98cd11040733f35aac5270a8e1e64a67c0582155a8b825e7f705d9e3d9b9f7bc96f1eb9a7f39c2e2ad32b3d5))
(br 106
(br 123
(pk 9 30 0xa67a078fa2221193778c1f50c8b19c86a20495c703986fe56f09641507dff69912f6d8677174cc21914461dead0ecf8985f09bbd3b320a3ff96fa31b813a3cf1de4b05fee22e882d0581e515287418288f08163626b9d9b7063c53270173b61af225a37a187aa71c05f88aa7622d01ba8661224e29747792c460ac70212d86bcca944be7f4cc428dca24b50daee78ce54d39cca0d59c9a135268c157a13688d5cf25d46ebe510732e39d2fe097c409c5975c46ece294de10d48b3db9ca2026fe3ca85682ca8de876208344fea19ceadc52a43935797a0cc9be51ff04327bf7629c4764aeb9c426ce2b0edbaa36e3965da49cd181aa18334bb123fc3b2b058a8b0edaf5ab5384946ac26c51ca2ed49398a278e0ed2e873c4af2bbc147221dcbd5b81ae32876a738062dae22e7671ca872869a33b9c13448278e3d072f32aace14a91347ff916c1047b505912a27f269c2ffe07a3f1e48a5165672b53bc160cc3b0550d4595f7b10dbe2c4a3ce7628bcf19512b04250b08e491608e234dcef09abe12dcf6493245e189bb44a84d35946525c667526da229497a269056b3094a558a8b0570b13f725f3)
(pk 8 28 0x2f84f982085d795fe2c7d24178ddcce22651532c42a684d0a4b09415fcdae613c1134acbe533a59d82ade30ce530ae7163c20e63f2a3f89e28d0ec44b3bc0d21eb4dffb90e07773ee425f43eb51cc4cb7f19c2ce05a735473c59b137bf7f1c6a51ba6ee60392e4821195227dfca9295bd028cfc41cbb8b173c4e73d4dc4b034fff6b49b844a2f3ffc4b0760f315a5d499a98612b39e8f6120a8e65ce9565bd2617dc835f709582a1d8b8dde715bc196236f99051f4401e6c195f39244905e79b6e91de05862fa4db987623db1f840e44905430994ac82fc3f170f5fb4c2ac792e9609675d167b9c20e4f6d551354d433d059fc597384ceea4c652acf))
(br 99
(pk 7 26 0x392c5afc56aca7f059e82d1905a2dba72b7cac709c051ebf09a8c9278e6a8f41ca2b239939ce9c1179a8904c2175fb296fce3d04fcea7950e1720b4312c98dc554f506258c91a8984b7b36bf3f93c26cb7919ce7ee77)
(br 97
(br 173
(pk 0 0 0x0)
(br 114
(pk 9 30 0x398c6b717ec67b782ad5bd814beb707dbb2eba53de6325304ac59d0633ab0b8e965ee9b64b99c16b750c61020ae3346da32b16329b7c2f49f9c9a39c5a36931deb0f49d5e05e530e8633e793992dd2aca4ec4561233a3d1653293339b633c6c27380436da7711192fb98efbb6e50cf6d4e34be282f061969347ab116d41b15af8e7300ab5b86e54955b93456f5aec4ac58a3da4c677cd7589df9b159a569b12f6cf75ac65b59f26a4eb1526d76529850ac049b49ad444a6176be5ec8f415c6a4fcd6f376c5ab116fcae78ad7c67c55ad6a322c4cf05a93f3a3dcf3ce04ee4d6325c4516775f5be2fab26e5833b22e5264d537dc73f39e94d6e5f2bd7351cce6cec105d34564b255ceb168bf9b23e0ca4ec405be5785198d2e656085d96b9cf15f77f07aeec54d871eb365bcd339bd2f9fc778f1091ae71ecaab193461ddfe1c69bb8b8f72ccb6a5ab194df74f)
(pk 8 29 0x46a4f339d6e0b05a8f4dd4310ba4649ee3399cb38b91f0edba73b85894dc4fe919f14770a536bec814963179d8b1c4f050ade99e25b12e98d03525aebf58bf857772b588cca846bf9ce1727ba4cf58b85ae952dfb2c62619c3755f30a85bb263055fe539e7350d7cb1576081a1763f9df7073e739e5ceec105876c7c04f73d057cddf6404dcb3a9bef9611997b36a135e8e75d62af62bcf0e15afae307d2bf3b8e3def0488615b933ee8f548e53c2fabda73b76f8f5970e3d7b9ba422b93d04179571fb2dd7f13d4c6ca78b862db8963563b8d79193bdb7ce057f27a1c82521763398f46cc35257588a78a05720bafafd344d9693)))
(pk 9 30 0x26fe75276ef3afb39047b3194a6f1e3b8d9fd2a0be612fcdcd13ceaf4abd149c39a80d0b439c309d34a4cce8b6094d2b7e65b9d0ca4c164b0e57eb16828d2ae15605cb71a88e7874598cd182ca6c54f0cf720a6cd26b20d1965cbffec97d5e8750cee70cdcd925989cb19d4cddc72782d2a3b1cbce5319e6e7f50f5c7304e889ae60cc0e3b39c9e63609ce1dbae5499fc65a4de8c172ad2098cfe6472a4c1a5a92c593292ce70b0b5d967526caa605a9351f6f1cec131828dde48bf27a1d178a7a2ba36239293e63391e33ac4dda4ebd2a32ac630202dde0c561467732d6554319ea67f418f6c4371bb28b19f5c47b3b15be818c884dda4d9f3fa54ffeee1b9716bb2c1527256c2cb906367936a87526a1abd2ac50579ef2158cf3d677b7b8d498cf1310abd8adf3fb12da32b3544dc1c0f50c26572d9dc3b04e6240b3edd6388b6877c279c0fcc9e0b551e78733d135dcc1a03993ce03f35e582320b0ed5429e7e301d79737a13707f3ac846d1729a305c9671479d7c9bb9d8225b0d8fb8d4343da8eefe739529a7))))))
(br 114
(br 140
(br 141
(pk 8 38 0x37432fe0769ab431dd3c4d3b74edfc2bf1dd4688f8114dce5bbbbad596f6ac4ba7891f5a9ce35639b6d34bb0ccaae9db151afbafadf17facb702bcad6ad0ec0fb2312229de679043b5744659d0a3bf689a7fabd797a3db10ef187f56b56e9ce3d576d73d44a6cb556704f7fa868d5788b6ab5f7d973c36020775b8d6a1dafd794929a8859c4feb56d38f3d54a6a3373ac14bcc6cd)
(br 111
(br 177
(pk 3 3 0x73f2af24f)
(pk 9 33 0x50cf6c4574bae1b4ce2bea8d544b679026f1c322df9a514a3aa991f571ee115fca6e715c9f447feb18aaaae13b1206a2cd19b6fbbed1aeb56811f5f40d258a3626a76c565d10ede51a620f6364f90647711370c1b325339ff6dfeafe2fbeece2fcae512ace8331b2db2e327cbea36a2f8ca5692aecb57bab9c053b46b8cfee78a5dd0cb619079e1633a2f7e529aa8cf56f87bfb04a3caf0257f4bf89eae7bdb60da898d94d4e795ccf89b052f59dbd1d5ec145d130c0b4d34625fcf7109b656320907f74b7309baf6da64d4ec529f6a661572088fd7987cf32f2a889674bbd9ce2294d291f09cef73c9a4165eb1456b94ce4f19ee9445ad31f5c44ffb4a8a519f751e026781a5bf4997d663771c44b7f33ad60794c33d4d5c064bfc75912fe07aa99c77923f14a99cbea24f95dd604ab6a2b80baee9f6d2de4923ad5da69a47ce7055e75c65bf8534d4a95aa97c529ce5702d712c57ea29f1857a34b6294e77f6be1f3c41ddc70e7dbd140d83950e738240d33cc6920a3d8fa028d69bad1ee97f6e822babfb04afc4613fd536ce3f601351a53bda8fea6d766218943a6b2d6b45f6e20a021cfa2b5ca0a73bac055cc65aebb4ccc5bac72f))
(br 95
(pk 5 17 0xe267d1f6397d4e95f5e53ec4bf95c0e71d738df87f4fb31278ced7dd55298bc27)
(br 155
(pk 4 12 0x39e58978ee8abccc56ec72da9d257e87)
(br 177
(pk 5 15 0x65a7c9a5ebc98db4f554ff954e4f57afd259add)
(br 139
(pk 9 36 0x12689b91f6983e831edffed959633d7d7e8f19737fb8d45fbc9f7d2575ab7c3fd347fa1e571af3ce78d876210bf7d73d0dfec32ef2bb0e8f32fdcfbcdc2ba6d88aea6c8e112825f108c9a941222ac51f5a5758acc42bf3cfe6629ba6786655b8843b6fab4cc5337d95c8626e99177684d77022fa76e71ce21b0efc0ddfabc3b1a95c3fd4eafb84e8b20b0436625fef344d32ff1015eba63513299af261a6a1c0dcd74bb866fd9426e6af8d4cc56e1b1df4c83e32a1fe9543d11dc0b9e019b87fb76623ff199a7fc712aef7e3bed561866e4126ad8ee058eb455dc5355ebf00cdc3db3443126bcbf9375b1df4c420f962cc5e87732f56f96f43af2211dde80b8a683ed371998b1cbc4d56afce700c1f5bb4d1ab1618240f3310132cddd61da2c2774b7cad2ab52bd51fc3fe698d6ab5888c80c81cd61b082eab4499cefb952fb2c8f8a395867fe998247d111151e03625aef6d374962b54dcd331cadb947692bc467ac47b39db671186055f9ad37a5b9f7cd357767)
(pk 7 27 0xae9a75564d478846a21b4c73b316da22226fd9878ebc95c5f654e2fe04107abbee8fe5e55e9af764e36a1389acaddc51df345f19331638095c2747943f1582e2eb74a6e92ff0f5358c065fd377fc45ea8f10b8c6aaada536081eeb5faf2cd0595d2a1d8d802323bbde25b31876b55162b6ab5c6e7beece2f)))))))
(br 155
(br 117
(pk 2 1 0x145e7)
(br 151
(pk 6 23 0x699fe67cb48e17f32085ead8a5ff1399fec560b8d894ce26a1d319d17a6eb5052de46b07dc7cdb4437dabca6e7b1d0f2e17ad8757f06a2b7)
(br 111
(pk 9 34 0xc15f802ac4d374ce4d0bd88fbe1a579962e7965c8d3985b9f0fbc5cb9642917a668d82286df4d759cec705ab5addf647cfea646826ba37b6cb1378a8719f27c3758e72e8f861e26d7ba596ff882e26a25bb996f7ddd6355acc6566dad52e34d6eeb639edad6aea64f9cf9731a6861e33b997ca53fff19a6ef18dcd1f0274d3f98ec4b173657598cef9513eb17ddba77a342ec77d98d95cc332bf6bfc067a37895f36d10e47c304a0d44be0cca6b526de423ecff13f8e396a62964803cd989271ff7e0f06b14ba1cc6fb0d9a369b042740db4ffecbe6a2b549014977e0f8bfe692cf1ee7dc2fc48fa1db62c5343324ee71348d73e2875f04d93df91f39dc45ab9fce4b6bffac7297f43748276543de438a35b7c96fb225ffd275741997d440f1089327ca67bf18cf6536d8838ceca6314a9db7c19a891f39d2774ac5de4382a8a4eb56d65eb3a71cb1952f)
(pk 8 28 0x26998849b9e87bfe22fd3f2a3311db6419a8f3256d40d2fc2c4fd69c57c4d4a82506dbf66738bfcb653c503abd245e25d0e0f9a346964ceafe25f066cb5e59ae29da6e7157cca633ee8ae427f5789a9f0cf9a53970bf2c05f35f167ed621461a550e5fe6af351c564cf034b79583320a2d5a5f38d7a86534a8d4c706737f8b2b1053d066bcbec16fbb2d5fb21969a952f5fd12d82148e0aad673d51439fd372982d5f245e53e47d5ada536ead4db3db738a5cff4907c5fe3c702c05a9f3197839cd98e5))))
(br 105
(pk 9 32 0x2dc0dbfd3414296a84eca47c533273bee0fb997c2e873194988b0db2a5c4224dcf882d1131aa5b27877ab27f1a76ad2c84f02dcaed836a60cc1bb73ee5664fbf1314667896e259cb09a375ad3037a9d074375ab73467b81a5345b05a6c67369ba857f39b310279d7191f7ddfc7be28ca667f503109ba51aeb0ed16c143a93a2510d356ff01736e9ff03d5a06d2622870b998828cda8bc9d56a67a93ca174d3313079944c8b2e731978137ac67a78bba5955195774aa4f021345d949e5288d5798c1579655fa9e18d199e32ba53193d6a296dc5a9917f32aa3e3b6ad5b8188b7aba23fce7c4168293cfa551797fcdce74448371ab49e635569965fce749b3949cdc2b1103ec7e2bfe6c6ea74fd949c69b7a765264213ac8c949b9d1ea2eb3899ebc26c138b3c0d1361ca253034ce9e18ce727949cddd56544a6c15f53b438bf2c02de62fcbc6f451196740c4c6fe1d5967d2e1daa171ce51af67bdbc3bea671ebad166373c2130b38765e2bd9e39cbdc61d1b51684cc61783134afbc38063d55e6772f7370bc2838329a730710c2e163a53c69635dcafcd)
(br 95
(br 175
(pk 9 31 0x837f15f988b02fb82d1e19c0beeef6233a99d19f7bc84bcbc40e1cc0bef62fb2c6351eeb5f8cfbae3749bb94cc5b50679c84a65e012fe0fb4d6e99bdeb5a76da74a63213ad404717f93d50fb8862bbee216138ec3dcf2245d86259d1b695ea6751e952daf2ca0b5fa68bc816eb694c0e7f23d9d57ff92a2d5dc168700fdd1632075f994960fa4ecbe6e333112aeefeaa539b875f6176e998a5af6cbe68dc60726ece01956d1ff1265b6f12c64e6161f2a042e71cf9c712294cb9bd89c42d956a13ec89dd8bb9a343174b68cb8a4e0cd86ce8f3faab74cc4a621179b7b8c0ebf65cd538dd364b7b1245b6f3b60623ffdcf7e5956d674cbf3f15a81a79c2c8d79def39c9c9aaaaf4aad4177e9b81d3b0984e9e09807cfd419dff98852e02a70ed16aa8f09abccc564dd01108c93cfbca13bee719397dbe8f3f8a6e6f79969e5f3f904d9939d3642c03371db13f66bc44bca5dcea825b9bee5f2d9d4d668bf73c733a3c45556a6deda13808bd6693)
(br 203
(pk 6 22 0x49c0d6593d7efed94f6599891f1136d2acde213e5933109dff1213efe165bee89fd313e0e331aa6c8bad41766ab59c172f30fa94de7)
(br 154
(pk 6 23 0xee95e7c40a9cc5ea0f96fcf10da6dd0ed509ce327669be5e1dda6c90bec4f8394d95c659)
(pk 9 32 0x4a82f614a94c437bc1239b0e59c6a93d4e5798f359db4b7048ef1989072fd64715305c05797303d6eaf61a5426cd6103b4d895ab6a696e162345d2b2717e736eac52ace0488b76719556d655269d84c8f81d2a22b549c5e59970cddab2cb6fadc678b3b94d5a0b7f1852a3b8bd540d10f5f56aaeb12d3568841211bc79ca815b92e648b0b6d074c3c49563e4d5d29a3558d69ab40d62465fc3ab2072540fe7650e8be33afad3e6f7bf8ca76b5257ce0909c0e1265f7e32cba5254fe8fb13cd978b9e71b103e18feb174b3445964e9f06468f9a540d05c6afc42b76d038ee5fe58c896695a6876558b98b12574ec0386bea4e9f23d9f49df70ff34316f9b693034e616fe05ade3b9780de33ee5b8cab562a4e340fe7027caec2974ab4dfd0c40de63ffcab1d3b5acdb66bb8aa63e62eb503b120b17b8c43164aa9cdc7f5e44b32c4b26b08677f111fedd8222d872ecf233d16b04b7bb92e64c1da609ff747377172349fcb18403b693652cf1293b503858b09d19e9369b75f6a60bd913400ac56a93f365179651f2edf553157c1469f2fc1c12217180764b785cd9dd29f5))))
(br 90
(br 165
(br 111
(pk 8 24 0x39e2bdd47935955ce712c05b6fc13ebe2ffa4ffb73a33a19bbed9efc7025855d5d30dd24f411869f94cb13f57ecc48ff49c0d5758b2c4dbada69a2af0f26ac4e787c965515fee2fc4339342eb719e5fc52dd8c65b4cb27ca76231a7bfc4c6cba31957c6cc2df2d8be0d1906332dc61e0919f74786b703676e20359e07c931365ba1d8ccbef1fec33184ab8cfe198c64beb1575be417df1c779ce47c4a37fafa06c7258037d9f64ef2ab81a632dc3114c0fab935be27c26fc40e871e5758629457a1bd1cef7d8b60dd0c0d3d8654715e38821220d89624bdd2ab0cc64dd315d415f882c273812b4fb80caebeb7dc606a0c4d561d1abbff898cffb551fee34f2996cc62e0ede09bfbfbab506969cf44a4e2b97d9e3fcbe96ac443c4fb8f15df605be73e8acf5)
(pk 8 31 0x469b2adf6df6685ce29a4f3ef0c5fbf517728e2861517481a56d37db649eeee24d6f85d97ee63b1aaa4e5933ed34dc824d37bfb6c81a1747b7d97ffaba6e9f41adcbe76c7bd3e49a8b5a63213ec3cab169ec99a4265dd32cae046cdbab405a7e0ddc7762ab403df32626c92c42dd1b1cefb9bfb22e27f18d95bcde3e887fcb20b7dcbe21a2bf565fb0def51be4f889c5718849edd69ac527619582cc505e5a3faa8b405d21775a6eff0cd9ba2dbe4f2689fe2ee7fafc2e2bcb49d54b2ce2cd39d56c61847ddcd929403a27fa3cb2bf15de897d527318991e135fef6ced9deb14682c7f964e77ff5f49d377df6554e9cd015175afcc6170996e93))
(br 141
(pk 7 32 0x14ceac589dd69b281ab7556d2243b039340ed4d9c770b15debac575f56718b99467a7adfce46f2751288cea67a0b1338df81b3bf7061ef6d7e26d3b33d62aaa293da821568373d2e07196d7dd44a73715ac8af3444b663)
(pk 9 35 0x33fd98594eab8435436cd1f69f75718c9ee5328eaaf4eb373ab64ea26aa8b3b99e3bbd1fe3b7dd0e4f9b2ce9382dd29bb4ce70ea4f2a7ddd7354f441ebba9d5c4132e94dda6938f5cecd27cce220e3ae559096bfe21e44839fe97035c6fb1475f3393e3e88b8f9c6729ed1c56ecd09ab8ffcafb53aa87699afcf5d7741cf9f13f448bfb9d4396c161d9e8357ffe22bdd1eadaeea7033f73b83b8dbad330bed06b50349ff388b39ca7c453eaf3a1c0e9e2e1552a74b2e7ab97db5bb8e4ccfbfdfa57e213d953ba358a7393e25afb1d96fb5ba66589cfba610ab2afbba370f40f0f89c42c57cd0aeff5bb9e44984162959bd6da2aabbed96eb224f4b60b31b354c7fd10ec19c1691f91d9f4bb4d337b63dbce9f6c93d6ea7550530fcd65d16d5a94cff43cdc7f93e0e7129a68756486229b26a7db2aa209d5f9fe20a6efb39cb2cd71b64b786da0686cc6c53d29f519cac0ef3b6a2ce8d822793544c6a6aaa72d8766c9a31179c9f26a881cc6ee27c2c4fbcf3709bc5d5e8b81)))
(br 141
(pk 5 23 0x37e3c829bbac4299ab719cecafbf11060d275e53b0ed8ab5515f84d9a2f)
(br 112
(pk 5 14 0x1947f7775a6e2f6084c425318fcfe736d9a215a998addbe575126b14ae543b)
(br 123
(pk 6 19 0x4aade66287e24efa81d8a637738ed09c95fb802efc671eb0178d7f60b153b7dd349573876399ff8bad3b7dc0e13a0c4b75bca4e53)
(pk 9 32 0x15811df97b50df79ac1698078ca9ce662258d49a3dcb2de1349c73f3978763d2b1cd7e5e57ea197f345f74635334cbceee418b8965bd3e1f66e71662210ed4f0e1cd872bf71783ecb1cdfc2d624b7a0c42e33d1a84d6e4f538764da2137955b8fe9a832deee0d04f98626fe0f97ce8c41662ee73a4ebc96fea0c299f3757da2c12dd3313f884083bbee35999049e078762ffbd5d02e3419e86e8a3ca34e132683827198979615bb6bb94c955fbf9358c0333319d89a4b1357c662ffafa331e339fb7b1ce75ff52db7dba5f8d93c428b4aa6e56e3940bf2a4a9914a176d135eb4dd29bb8ddc3b4fa9c9eea06b2ccc41ad6f6a1e7bf02e7beda6176d1aa9dba17c1ac368d7f0cc5fdc4ae87fb8c96f3b6dbccbfcab5268bf063f828f97b837ff06b309ee24d0e46b07c02832fdf5e72fc6d3fd5376f9db2de3bdab3eda3571876a7a20085d1a352fb8d2a76d370ee8b8909941a5fbcefb5396c3b75a4e8f09a350c4b78d59f6fa6e835ae58027bd06e24d7d1953e8d67fc0f19108d41ac21c633346a2d0986dc74447a9db2de06a35f6dadd4dd2b6e53c5)))))))))
(br 102
(br 180
(br 111
(br 97
(pk 8 26 0x14cfc54d281b24c39ff6293ca2d0adaa18c234f339c0c4ad965207d198a987c3c962384baf08a137cdcf2f8fcd2afd1226f0d8a341894d185d434a35a9a51fabdf65f3bdcf65cf2491847ebb7b6809ee533a328e078ab85434312debf6573c860b98f9fcbe7dc2989cae7886a185cb792d8b519ef0862ad7cd8d2c3735735dc861f7c9c17061e061e2ea186cfd51a4e299897fcd89633efc747867bc7ea4d7da2a957d85fcd2e8a666cc4af8f6187bde062fee7866482a2e3b8c851489b60885270ccae473c349052feb877d5734a97db42e152f116175acae480c59eaa7295278294df6625d194b0da4d7491a7edcf5a93e72cad9af3364a07be79b19f5f278d)
(br 53
(pk 8 25 0xeaa773ca8cc837555e61a76c545a492c25b4b06899e066624d9b74b4c614acac51fb747eadd1d0e3f60a51a493cc6d23230486935199561ea713eb21b225ea4f92f9efe0979b670972a03f874fb4eb89f57c68e6e3356aae78085c4a635699d824a381b0dd5b36a1fd3c3faab0d3fa98dae29caeb63e0aecb9eaf469a353089e67315511910aa3290d9aece5956aa844e6e546b92cfc6133fbc630ccd74b79e158fe48b9442a9546c0cd7532f0af575ab12ac4a637d99c5e591fd3e952bf5dcc5129adf371ae79cf13e370e4e67cf79158649c8644a54ee1b03d1e47afb9efb30f9823c3129151b3d86779a593c21a52f13)
(br 86
(pk 7 30 0x1d5ef1fee95b2b7eaf6f4594b6b85822fc9338accf6a2a695277313b92f7b6894ce5e019e6ea3eb0ff8956ec49652a893fb85b5de3466b50a9d54b7def49d9b11ce13fb370314f9e14f3692e1ec13acecce695d6ae0b2ef93ae7504e4bb447fe6dae134a939c2a415574ab5dcf08e9f0434f0a4ed25d75e5471a46b9)
(br 196
(pk 9 27 0x699d8ea2b3b67bfb9a55c23f8333f719bee9ebf2949df5a1c15578334ec149b31b14d712eb36d18ef72759253251f5b989c1fb9fb207c3043946d2836f4ba4331d4601f0e340a2615c966c5f68c9db905eb463ea4ad570979aecda6692fb1f894ae9dabc4fb64c6b4f75beceb3f546c36794bae6a73bed4152bd2e94ceb8960b0c09fde5ecf2514644986ef7d827cc49f79f827518efeb316815576d4a9fc7e0a8bb3caa333cef15c2e9517ca334a0795e154482bae5784c272244773dcd8657c682e439382b5fc55f757f534a8d1fafc4cd55a48d4fbada85f64f2db2b54c459047efb29b279546cd9dec7c425e250528fd93c94c93cf57b5785288ee17d85fad3b6080462d36daea8ceafa50bed41f8109bc35a9ffb487d2810907c032ae10bf987d3d9cc8a327941266e6c5129a39d82fe8ce34c7c5ea618b55ea512438987f2194c7e95708bc23a76e784d8264ea75150fad23fc489d9f85258655e6945692f0d2477b93ad462d8960c477e084bbf708935aaf7095c9462fd624b19c9782e75cec97b1a56a31979a36c8fd5197d0e21a5d05398990e6de72eafb73608fd9b2b8be4f62d)
(pk 7 26 0x1de11d3b49d8649d5c93f3c534486c2eda3add19afd7bec14448fd2740f995e262bcb52d651b488a7712b65822997a1ceff7b14147ea8dd6c30ae4b04c67f14a62d44b642f8740c69c32ff1218b494b16d78c1b16a98becf02b0eaf3bda31a4c916af4f8292ce4870c5a5ebf1302692ce0ae12194e4a31527d9b339de67bedcc7e11cd721c9efa8d)))))
(br 106
(br 139
(pk 9 27 0xe5b31b8fa8723011842f375817d405e69748b527311c0a2e51f78f544fe175460225a78fecf3991b85a5c36aa4f03c2391b9197ca78405259ce37758875c1793803fdeaf644b0ceb2591babee5bc2eef02f77fbc4b719b87aa34382a3775e6c39f8651750b1c62c292f06515be377bca2be7be6b35c24e6bb7b3198471f452a878f62289609cd8a22381047058bd5ae222cae6953d70b0d9b530322cfe4f04717b9a1c6a9ad59160f1919ccf61b86aba80928d48cacf237e65223016fb049e9acadb344177788703884a3a5c5f1b824528f60217fbc453bca73646e13e8fbc23a5ccf2db05d6872b24fb2520aca022f25ec57a8cafadf4b8855a3d82b9b054bcdb1fea339349c25f4ad7ce5276f8c8b847251e182470f4cd9f5b88aa1ca3348474b9849462ed77128e04016b9a497b39619deeb4486428ef512313d0ecae105aa31184566e892c4f3a99ef5aeeb49cef078235f4128b5f9e43187cd16df129492fb4ce19cd877cdca80acee46d9d736567710a2c3b4d629582c334b14e5d74477657a73d771cd)
(br 123
(pk 8 22 0x7a11c4393c6a7d50efe68cdb6d025e8654719cdb83016d50e152fa2d5836c3c4c49eade10d1b9278b914d48e39344234914fa9082e21958297def25ec1528a6b322dfd44297487d73ad8637108247b28eb582b6e75219e82a67af91b8556e729d82fff35cce219117fec3f85bed271185543c74a3dbde218d91b886ef29e11c2e7914126149c2a3d904a38657def1f4897d80949de0f276c3008567d0eeb49c8dc8c2a1b418460aa40abe12d195147de059c959d551f18dd359cf11c149da9849e630f0492ea6b2f85423823a8e7a3a51ef841573950138a9388c9c9e93b9594673fad278f)
(pk 8 32 0x24a1f84ad9cbe481c73820903d8a39e7b2e69a305686669296c72c4a1c0f3efcc0e1467a088dd5ca887e67323259c2420be769529b681ebb7854099a348bc4667895b6372372139e27367d7c0db92fbeeef02b0e720729b6aa30110829a59aeb4ed273bc23e7a248dc0b9a6933c52a5dd70cf10ebe7fcce5e1db7cef1de259ff8b8cb7ae6b909167f70b8d0e4a938290ca51e323fa2ceefb338ef0feaa72fbaf9ff6fbefa89639029da2c46d2819be7216ad22a8b12ce53340d7dd6c6b109dd27873364a71cd237668a9584acf734634f511bda895036181c7b1f4e42ccdd0cefcc6917e378f2482d9b39b946e7fcc8938ba2ebed3328efba1c10faa5d3bc4b661e6da3d76f0c3d866be68240f3bf0844afb3654e6694971c110f9a2352f5ef)))
(br 123
(pk 6 29 0x39a5ce2721560a89ced5166941671679f75a1eb9318540586c106d9d6a05ac85f70b3ebd0312cef34ae6c336f8dd8d62192e9db2ca3582e35a856891846e105a7c9387ee7727ce727)
(br 101
(pk 5 15 0x68ccd9e979ef699dabcadf6676546a4e0b9a3bd3c871313fc40e92a7)
(br 91
(pk 9 38 0x66b688d0b1181d829d9f68d0170ad58223076b2eb16f7dcb33b920b9087b26bd8bae0999e8b6d3685b0d5e3ffbee8b5f97b7dd6dad29388d23ade89ae2394db7b10f63e679e9ffade4a5c0543290b81d28df70bc2f1362523a4ec7c36975bd12490c231db6a2c59c338e6dbeaf7785e642faa18d616d20cd16329e0bd6f447b296697c0e6319011564b998ca2e12f15637230d8cbd237058b8f768462385e432a34ec0eda3b24fbd27ea2359a04e7aeaa565f09b8abdc2234f8dbcce697d70a6b8bf2febb48847b456a2fab551a37dc1621e6bab23fed6b5e2b90c971709debe6f09b4cb3634857be9c75a28d0986c822f05086049edf192973d4c3df9f29d07b4691deb8144c6554a62f29066cdb2867e5a2157a4710d5a67d332b14a8baca218470d965cc436b09dc2133ee0679fcd1673c96f0515fff0766a7dd4c5ffbd738db8caa93e482f77b852745b7c574eda0a224f5bab55465cc1c1d9f72f0bd65ffd0691db49ecd5baad12abd27d9c4f66ba9649f66d0ee21325)
(pk 8 38 0x70adccef797caead46885647b84bb5cf1eb5f8aa36683d6b9a34592d102d5f085a94a2bf75f9af9b0aa695658d76b24bca35f9452e7a0d23abd7ecdaddb55a5745a54fe3d08d246a7ab55b82f5c4a6bed47a54927aad6703f3298cb185e6959ec333727015550d9a349f29296f0599e56fbad93cd202a5e439198cf5b4ce5bcef38e6c3b02ea315ea95199236d5273fabf29a59a4f4fb8576f07cffc2791142ab74312bb981ea182339e975ac905e543150d6528c4308d3ecd3864f44737b9b2debf1eb1a3c7bc47afe0270ed0b2aa8367c7d6f886cd115b98df6e2af569ff299618a2029dbee9f7bca5c263690b9956caf53ea13147ad384fb4aab36a745b0cad244ff52985))))))
(br 186
(br 141
(pk 7 23 0x1c545cfaf31b14ce25390524eea6e0b0b9b5cb485426138fc436eb127733c165b3fbd1ff64d9230bf7a174ff38bc3d023f4dd33191845c1f505377f4b8791fce54494c1231ff14513a233d56a371f5b58a57b7f690fa260ba8ab52eca56bf5708f749707f308db2af4922235658a1d9dccf73d891f8bdb5cdba0a0b5102fcf9a0bdc4e85fbb9b)
(br 153
(pk 9 31 0x1bb1bb3667550667a027f6b9124583b252308e1db21f7ddba53a2785019c38ee291bf0f2b3f3b63748d6c46fc22a2257e76cddc7c273bb1544168f846a8cca776b9d2bee01be281e7a0b8d0efe6d71cc950c5b2870512c154f3f2b11cdc77f59cc294bb879855f86c891a937af07784e1dd03df644db9cd6eac678663b8591aa2460ef34382eb9ae5b7a0778ab5713759cac4755a4696289916230c85b8c42830dafd45ae70b5ddb26e8dc2681b74ceca76c3b3186d1a5bdde22558044feee6ceeeb2f0ce2f624c6253a2bd73d3b82916469bd387e23cfc5e999a474092faeeb098159d031ebbd5eb77d87efe05d388b3f6299db29ad951a461aadc6d9b0e6894fd5df04a0112bbd372b714f91f3b68d53bac26c533becc62f06656a8b8d2d3d5b99c19beccf6562b986d0613113195a1c773f234bd2fe7cd)
(br 177
(br 111
(pk 8 28 0xc69adfc650c499df824d28731aa99e6d8fa9729d4f513f168d13e4becab156bc411451f1931b76bfab9b3c813388fb909f890a097784fe2ae67277b74fc567f74becd2751533a9c430bb984d5c56db9b697338d55edf5553bacae67a373618940ccf2efaf6091f694382eb9c6566799c7e35555ad44679a346a2eddaf24415f8eb2949fcdaa323e9227ea9e756aab6b7dc64f95f52f)
(pk 9 39 0x36b388b3eb5d3a357ee9624db56a3c538899dcbd278946477fdd558253b186dcdc68766c9f0a9cf3a9eb699d4fc255cd88feb9784cfe2bc57f5ca6e997a7f7b79052e679235d9dcc2819af47b3e25809fcf7aec8a2d772b2124d2bf40c4bd4c6e6677a5927cfecde68ce4fad9dc7205c43d1a67734e53d13abd3aad93e1c25e8f30814ede679588cc65d49ee7add5e4de9cc1eb0498cf42c73e12229f84af4b88ff0b482428e16913335372d83ee1e227708fd7b4aa33acbdd2ae14f55fb988a359a5389ce12f1a68c0c2f3ee8f99e572b3384a9ae9c62d3abd46a6e70858d2456e4f1500ad34fae128c4d39a33d066e4f705b04f7a90a9af1a4fa1cc60a22459796c8cea5f7859b97ce732c80444a2fe674b8a7ce6da7c2e2b7a078e47246646925fac912fd44acf235458430b39087331eceb2599ca474737067e622bcc97dd3ce40c2e6821f9c8c9b89692498dca5bacd77f08d3ae27b999c5eaac48c8254f99f751edf02c1735d79b3f))
(br 171
(pk 9 30 0x1e74ae150ec4a07d56f8ffb5b2ad2b1a784aab2551cb4b6959fcaf4424dbad607888cb8bbdb627c28045c773664bd1de3bb4cddaef386edb9fcfdbe527a258d977d1468295bce63496b9196e26064fce9dd5e727095c2a8d015192719283b5911b64acdd7a1fb87ac07b84eb6927eba9b80fe2df1f6d24fb9e3f6e89f9b9e8b8a6d6e1dc53d7f3849756ddf3937134f234693daae14ddb4acfed75b1a446591c9d652d8cf81f3a373d1875c7f4dc9badb5cfa346af67e46805248d7e33ba711db0ab481ebf40c75beae11f3a496906640cfc4fbce72564630bbf8430eea34c68f067747e74ad7f0eec8a5496fe6c2ba34289f300b9e0105e62f3b5dc2da7311346e81b9e79248e846e10ecb79c874b324233e97eae27cc7376f91a26cf3ccbc0a15a091f41a3c45c23d228dae458edcba50331814e83315e0b6a9b8a9e711e2815641d152f11f40c44f5dc2fbf3fb374e4dcdbdd2cd99e23ecdf09c34e70ac89bd3d78dfcda9e899b7f0ff884af4053f0cce2262f49cd)
(pk 9 25 0x5fa7d9b33dbe56ea1b7e2d138ec9cfeed719b4f25e4b65d2c1458b7f1367122de1627db214d9eb24b8919459bc502b8eb9f8d2e2235698daff66c8c965558b5e1308fa7d24c6b733ddcca3f7dd8aaf555b0fc752bfef337daab34432ca5a33251a130a88cb6f4a2029ba2db5be1b1c3d565540b014786d37cd1dfaefb711b7bd3babcc68d5f84c94d7a7047d5f8894f783e294fb8cabde511f0aa24af872b99b23f8a40ea355248f60cda4c549dd31f50fcae1f9c4cf7096f47fa95da8c81b748fabdde27cc6d389103bf7bf68694fc6a27363627da4c6f7a0dc632bf3868b7db25791fdd0660c3c28075ceb5646bdec5e78eb67d503331ba51724ea150f68fb7dd66367957b70547d67cef30b5caecabf6796fba91b9b07cc646b48947e93ccea59a7099d)))))
(br 198
(br 141
(pk 7 24 0x1fa1c74365b19098bcd2af9a0c0aa47d57885242c810eab098be88e7e76782bdd319ee3e84cafcc756eafd90e906ead2799edd4cdaf38b84b79c586c595b88537059234b385be6460912a0ce745fce6696e9fc88b71ff9886758a92af49c6a575131894e5d69d96c162f4dcce23cd8a4fe69cd)
(br 153
(pk 8 26 0x5782b4811f8f6ca531dc3485870ab044b95814d67e6349f99c4db1fe6c9bb363f77814d4e6cedb85661ecf30ad3d495ccf31b29184c8d5e250562b2a6b07d1e3afb6e95d9b79d82690d9494c42b61bdc38898c4ac7d44cfcc1ff305ec84c36fb2db74a62174bf8c300764fc8b5bd8a1db3e719ec561671c136635458fadf986cce2174eb85705a7d9419a34c6136be686537d5b1f7d8cb7798f72327c26f389f6d8466a634186e1c42e92966cbc9ad9b113f98df6d7a7)
(br 165
(pk 8 32 0x4b836047d03141a5dc6f783edf438d878143e1f52b94767c59a2939d478c21387dca3f6d46a6ec131a4e01e2230996c17b23aab82abada0b1f88cd3ba36f02b9e134dc2747dbab1a56e430fc160a92dd2b98c5c6166c64a95cf31a87886228e8f89c42a6e9382c4649d9b119f8145c269f3643a9f77064eb365334fd944c3ae3b816ea750a928735c552713f9b3f23e8d388996c070d1ecab19f0e4ed828b43c936433129258cd931ac89fd73676819b640e87628942731a7614779f84ce9249f6c9a48cea6782c593a9d47cc66c91895ae3f0fd3e33726373aada4f97982b8aeadd2dde274dd3f10d37037b22110f10cc87f5a27f043aa6132d8e7c5a460f3daf7b389f34b3666fa894aeaf0fcceee1346a4e698928f5a7)
(br 140
(pk 7 25 0x4fbb93c42876255e6377a5ca4437db6464ae530db77510fd4c5393a87a470feb453353de52646797625ae74d79b9aed91929a89181fa9b5ce9b687059afb29bc937cbc521f0ee9f1929b646793c61dd9f34d7a775)
(pk 9 26 0x47fd2dd0ecee1331b65cf1293e9ea226b013a5b05af3ecf6279a877041fa7b8b2877ec027d38b18d214fb5773c5f25b40a922e223b8fc2e9b8fa0cc3ae426691796a3f1de8d3aad17b2c912855e7e627c3b578331f426dae2e9128bce6aca79a08df6dbba2f115173a71b2ad4eb215d5bb22f16423669cab30b7b28e2224c0df34bdac6333f296b73ad5112eacd649b3b42f066130b88b6886c51282fbcfbe92bfce0eb90998c152fa73685c3a5e4279d4f5cea1a5b2eb09bd1e88d26cf5921e56e27c8caeac442a0a609654464c26eb3854163a179cb0414c60b0f2225993cc3a2f09d8912a9c36320b27de71115c8c8627ca769ba42112cfd925b22e6ebcf9a3e8173a11a7c3fe3dd3e6710b69855a3def57f9df60bd9c9f0915a90ecb8745f24b22b4ad92e4ed8274f8390bade6770e7858ed69f95a2ac12dd9c79e6667ba91b6688114ee59f4cc9f249f8966794725d46dccddd099f692741f10c669ff3c79f345ccdca6523d707)))))
(br 192
(br 166
(pk 8 28 0x1b2253cedd4f9c99ea7753d3cf2381eb72c9e747854fa76939b7bed55b4b696b8d6edd2c9bace1e76723a4ce2f41fee93c7795058eecba8ce5ea7561e9171754b8ec91b2f45cea15d664a9c4b4405e7e56fb71876cb0d9f950bce85f1a7fc3b7e86e722b88c44ae48740f4aaddf6c563158ea1d6c95cd0fc56753ea763fae0a9a444987b207568d3fe252d8c8ac893fe938cba9d159a44708854ea765cad6275c8dd37571581d49919c6b76c87e16d72b9dc3f3b44348a89f6d6bc6b36fc67711911ef4ffa24748dd9a9ba1ceed797921da77f)
(pk 9 33 0x28b915c4233c5d5be3e88415b50e25625c6ca339a0cac974aced72ba8abdff9e6319cbc738a5b19cdac74e75dd19da472c511b36d71103cb0f2da7ccb2a27ddc25ad5c4ce93b7c128d07bddfb28b7527ca6eca8bcd28f1f87e8d390a0975fb42a53eb9241e74dd6b82d9444b62f4a88c7e77baa3db40f0af9c33c93b861ee34aa9c443624c07562de6cfe157a33914fb2c8b3cf0503c2a3dcd88b65e711693017d13fbaf3dc6482a34161b6513e46356f8c8cedaeaa1fe71fe931166c2a7a2290c1d49673d2b3741735befb377654e33d515ac8f5576849552b33cd20b7bc41476937538c67567b82d4e3f48ea4c4a9527e88527ba4f711ab7d0e07755630d1f3a92b4611157d051110dcf03b8d23a5a7b8c96dbe920b04a676407fbb6bed499ddfc2fbd64bd53bced717))
(br 141
(pk 5 14 0x6766d25b625dd4f6d15c66a8ae889fb217ac888dd5bd57f3645c0a7fcd)
(br 171
(pk 8 30 0x13fc257b966d95cf2911833116fa8869e12bbbab733fcf14ab0fd2564922eef05207baad5129b4ed1a056e70a8ab8e3c28f9c33734955c22e27c4cb50cdcf075a6bce202461fa88d1b4ac8c21f8b99b012bee82d23e233772a6e55a324cda49c787653c27874b57885cb670b498ab2fe51da13d5d9b1584e043b31b14e42955e2022942731b460129af14a48b9fc1995428ca75b62ac9e7a6e23531496eaf118db7094c2894ee9e1d132d88f9c118173c3b23649cb2948755dbe5ed705605cff39ff88b685ca439f3b08330a964c6392f1ce28e11501ebdcf3abf1c27689c2ee7f66e9c47850cfd791f6102e783340c8d772767e93886135f9494cfea26b9ff361399f9229ca2fcd)
(pk 9 35 0x4b451bb65249e27c5d16cd8288d82e212d53f2bcc60ae394b613348497dfa871936eae2bfaaab8474a679135d2dc296e2a0bde61e193d8e8dde8f84329412da21d84b28f0ab693d959b9385cb0f09cc4b9e7e2c95b480c47b184fca68d3187eb2da0ae2694ead2e36c813a0162d3816ee14e167730886135795d8345242f9a0beb9c2cb245e1da6e153848c6a6da9de8e20caf9e52b3673f34caffc7fd4700689a217bb9473e3491289f849a333178948d64f82aba971088a9c6a66f0c78fa11ace199d13ff57b5f54e7f0d98486289f84846ea2fdd06dcf39ec2691171d50eed0e3b73f854ffd5a21a259538fa0946906c2da21b3e07b365664271d53e30a8f9cf39f98cebb29771a3469cd0d8ad3f59158c3c34e66bbb68e14fdd289854efe3cec21da3ae73c4fa5ccf53afae36f6352c9daa752204693847444fe833f0998d5e3eb74aed917070cf187ceb1691f6d1171114b66927cda36d913e56f38ffd4fc2e0479d43c457103ae535bb2ef8235d7b293e255f52f444627ea8fa24dd2a9c052712afaae220acd91316d0ba9)))))))
(br 180
(br 106
(pk 0 0 0x0)
(br 84
(br 111
(br 118
(pk 8 25 0x1b6fc87e681abf5cfec493e0685d86b7278d7e6ce596d0188ff5eb0f587826268caf5c4ae28fff95ec5c02b73535e1c5be61fcd82be57e57d98fbde6a57463a3398adac747866ba98bea7885e535896cc64f538caa83303b91ef7f01898b969f5b986b209c4fcbb0e54e3b409c0df5c670a9d1d78fe17be8c2b6546e2d7c1006faec172715339e50a5a9cce2ce7102aa4497ec27ded40d01da517c4eca2ac36385c9eeb27ca4a63ac2e5b5f09d8607af0b40d825f13135eb143afb8d3b732998dfca42f4997eafa225a5e8b0bd5add5ac7c64c7d4c53ca33d530cc34432a36a0bd87ee6b94d6c6785a008dd2633ad6b229bdc5671e305a5931aaab58a32dbfc9)
(pk 9 29 0x142c85e2773bccf66c27278169e57e0f7cc2e13d0c0acd92cb15f144152abf03912a7973c2ea1b6f305a26c73360a04e65319c5d0e0705aa4db5b21b2ca8a91c8660225a5bf2f25c90fea2d7e62a1797df712b2ce2de7e51de0272e2d2a30ab13dd6eb566c0f6399b1ef9e416588b5b7ac5ffb6af61b7d80949844b0a9d1912ca735e05fad49b6b5cfe39746951df995f8958e1819e2137f73cd2ac45e179cc565e2a0ccc6e78b7cb133fb694f5c1de175fe213a7920645ac117d5f94150b86ca749b1c41bb2b8b71254a534ecce630356afb8189b6c156ac70c09d7f58db2381ea1ead2c9c99c2ea62cb21b11404a40c5820755209eeb723d4c644bdab544c639ca65f58670c2665af0cab4e416a7865fe49ddfe14368d62e78d5fec1438cf7265b4a57c9ce3860bf59c4e4292724f625fe6017705527029464e770ae59fe02a792f0efcdc405552a2597dd79b35cfe9573ca0b82eaf6cb064e7f9643607656d5101529f))
(br 141
(pk 9 36 0x2f66f321f2ab5ffcb7b8dbe5668ce52758b8b582a1bd0d9e6fbbf8bce525feaa3fed04e88717affaf04b92047fc31ff9e6908ce43892d06e362b7e36be0f87227526740c536a21903ad69096c6f430a66f6a881a375a9a509c46d38e349488d5a972256b9648ff430ff1184ccef5975e71210ffe62349d9a4a0afb705b495f6acb11c950d2766ac5893fb0688fe6413393392788944211b18e6a31a42c7bffd2766ac582e2d50c64bc7ff520956a060b426af63bad27668c9ff863188f685f6fd6249e2f4d18fec634e192485d673251a6bd2e1eadccedf62885a68b68d382a18c81c0924761fc8f6411bfafc6ab7318845fcf591feee53002a5865aab03dd6f5823d7f94c5e695b0bdb29269718b8a1bd65109a3589cab5c6a2532b61b04655f9b05)
(br 101
(pk 6 25 0x6d61b2b9bdf6ab6ad31b8c4a2f49dcf75beeaf4f85e2601870513eaf1719586f7360705d0eda27e4fb205dfefe33cff92a7)
(br 117
(pk 5 24 0x1bed24bab0bb9e5b49dd625d73186973ccb7b8d6a17c398ffdcfe8f4aafca4642659)
(br 81
(pk 6 18 0xa272ff0b94cfe2deb98cd9e26b898ff2df5f99c56f02dccd9e3031fff713e147fb8e09a57e59)
(br 91
(br 161
(pk 6 23 0x4c0ef645e155a93efbbfca419e616cdbac68f288fe72477a875e09e1a5ab2417ff0da5cd7185ae2a5e021da47298c96a0bb724e696f166bdbe01eb1e91ac4d7da4fb49d66cc917)
(br 157
(pk 6 18 0x1c42ff66108c4c565e2bdf287eda3c427dcc9ed8bddeaa3fdc4d362138b69201fb6cbffa3c2a13b6aa8c8508f283617524f)
(pk 9 35 0xd25f2fd7cf876694cdad0bcd59b18565271199b86ca1783b17b341de52c9049e5b11e7c67c9effd68d533e79cf2199f0796b0bd840a3cdf227152b70615f2d6cfb7b668d586e7c9d74396db2651d88791200b4b348910f6fb05fe52cd9cf2314ddb874615fd196f3b66315ba366d238d45fb77ff5db221fc51fccb5b9a496523a1d2d29479c40b656e4a17a5a91d5a2566dbf8f8cfb39ae3b4f8610979a86eb066b21358bff96f43885be44a4ecdbd1f7d9052cb2b9bdec766c234f992d62d635d733a3d6e93f31a42f08e56351280eba3d647369588ec938f93e8339e6d86236c806bd8e523605e3495e7c2385d2761952b7bd710f0bc6c432956adc65cd9cf49f07091cbc6c69024f9af5e5227f362300856c8cf0ed640b97ab1a63cd9324f13f9ffb389a55e02078275a49b7399591a3cd74f9638f96b2511051cc93c399404e62e5993aee78951e6ba7cbdef1081ca5b2332e39b3ecd578b792cf50c4bae17d4604f5f9e0b9904f0c2caf08f09ab7ecef9202cd58acb362573c143754d738b984c4254a256c93ec203e5c4611d06cd95aa948ced)))
(pk 8 27 0x3fc7f996ce5e6d525316f6467f11feef3364f990c67f6728ec8d3f71908c9467c382b2e49897127d3c0a18f5cbf340a77b9e97625b5864f6687607a54b64a82f92e2d624bed233f8876055bd71ebfc64652eff5698db5be717ac6b2d81eb512e472a8196f0662bcb45bee87388ec1764924abd06f88767f25d2d81db2a8c94bed72de69551b3e1b5b61b050303beee7985450e7799e7f6693c3b714f84b9be6c7)))))))
(br 111
(br 104
(pk 7 26 0x7502d1d6c68a5193e518b2c9de677dec8a4ea2fc662b950ff575faddb58e1b1edabafbf8177f4105e4e5124eaea2d27a3d2a597ff5f86e1c3fc7f49f9eae1b29b6d0db28b034b268d5da6a2ffec4a55c2da5353c904a5eda4efb09f0c562799ea7498aca6aa6185d9e41366862bb16a1d49b90524e7594dffae45c9)
(br 194
(pk 8 30 0x184ad7e83495aa54e947b225c42730903d70480d77af8b2a5a4694126632a63a3fb14a7ded9d5c5c861532fdae0292e24f5a9cac5a47253f6dfe291aab5a6414a82afc65c602d71a788d2a6f6c03d6256c93e34b96799461fff6e175b8a0699b4c53f6d5ccfc9dcf1c2562b7f27c532113e0e10e28d465bed9149bfac96bd75709ffb526d903a93876b4c05fb4a31dee8c08cfa4ab81a5202d35a9c8d5b549b5c4961534a8c94a709a52a270a7ec962925d41c313b572f8c8759d9feff895a9cf5336a9096692ff09ce5)
(pk 9 34 0x7f89d9e4528a40bf57fb693e25012082b88c80e18b57d24a6e2d201f470bd8a81713ccd431df86315a6ff50c82c3713bc1733ed8757ffb762113d4be4f85f5aa25a5c533eb2c452c0c44f3c967501c0e9d9d29f4ae157b54a30b460bc38f6968c25f193dc2417e1e81adda66d5253690d25352e11ec1e17b0155f17573aba337780f272c49393e2eda1385efdb2060343c53a4c14afb4a08dbd46abb7ab56a9699ccf4a861056fdd57ca394a76779d5fe035dd0ea4d24a6d2570fe91ca6cfa8b08b8b26b8bf08a4ca5938a60f08b79e34897b4102a2e7f904946d277a4e58c3a93e2d4ba2f961ebf1365758a9e445a7fb9e0ba950f29a4e10f2722df6f889749386ff54baad16c4ad640d4c14b1e22bb900a2524746946d22e2b9ff8088ecd8c37e4edff330a549c938bd0fde3fc7f8d227bffde974438a834f79a50453c27bf8a76eb40c92ef14c1e32cf22279e0355c5223b0ce728fffb)))
(br 117
(pk 6 25 0x112bee7aa85cfee162416874aa3c9e818855b1c263252e30d39a61a2c0e570bfd6fd449ec1772b686119f68f578dc2361b044cc1171f647ae677ab57dd8a0a59)
(br 155
(pk 7 20 0x964cecd0594dcb050ea2d90514d9ad2f6c87230a97cc60acae5a67f010b94cadc8cfe2e331894b20a34da847459fd9f679219d1bc977811afa249f6258e4b588b78a33582632b5733c2720b8d0ed90513)
(br 118
(pk 8 35 0x1ffab8c42ab9a56fb28c6e5b19b3b4987e15acedbecd608afacffa2d6e7f192dac55ca2ff03cef0ae47c6fd48cea05c4a37e752243bcb7f5c7027ec87323be68ffd6517fafdc57caa4f9ff1095ae95d6bf7b79deb13dc9e8b3fd822af4724b8929ae372f8556a81f53dd62d3572894a1393dbe3211cb72fca3292899f9a02bf3fb8ac99a7f31afdc5c38a45a8ca892bece24d1530708cf5731b8b8ea9f0a17dfd6ae232bf3fd24b233f085ca68dfde2375f259f721ce555c5c6217ff318a5decf95897252e3da224c6e77bac47a66738813288ef7b35b693)
(br 101
(pk 5 12 0x1f69f3381aeb95d49f2789405437aa22942e1371)
(br 141
(pk 7 22 0x286c53919eb61391839922fbd7fbacc6871296f29b23b15d954c0463c95255da2bc9c937e237678fe154f15d4cef30d4a518894929b4d434bb2c9646f0ec51fee467ed0149d63c4527ffdc272543a660782c65b594fe410edc6c32995e685756c32949d9ac755196d2dedf059277ae331a1c13bf8987fd91705)
(br 81
(pk 6 22 0x104ae52232db84fe954fab5c609a9654582c65a611f3d9b7fa51b1d2adf010bec8478212f8afc14b287)
(pk 9 40 0x3fd13440f1f4aee78fe1ca249ee1ead193a37dc2bb295709e8cb3ec42074ecebd9ca157b6671364ef1ace4f7299dc6df2b6ca3c528555af6fee633642ceab681bfc70fa2aafb2cb2d3d5c70f5171d56e4e1da1cea8b43b29282815470cef0a56198208e1d8adc67bad44affbd1ca62cbab67ec3aa4f2db2c8d9d73e0b951e0a8baba1c7a1ff9ee50356ad366cf7a2321fecf675f1cf13be485bf510ad6e395a6175694c649efb88a3c410ff88e44b683303c4256e127dc554472894eae2fe08e2eff08d6d0fcf0ca92ff0ec45a5b66d1e0a2942ebe278dc04153fcb19a240d05b12e23ea907ff55749ce8cef0511a4b9e06e05c50d1e596091abc6e138f6025f29184a558ca32a8ff5906dea3c82038e73c08fd4be51c161dab912c7295f98c7afb33a2d7e5905b9012868b7d92b047f5b0509c8281a1d24673949d0ec7c3cd3a852b040d29bd27dcf1fe2327ec87639e5292b34e799364f5f60b29c4a1c52ce0ae25b6392c708a22facd0db4f66b4594c29453f6173082fab905bf44131296d7ff2ca4e6374651cf8cf32b1d914ac4e1256705f8cc17c1497fa1c1423c313))))))))))
(br 90
(br 192
(br 153
(pk 7 26 0x1863fb74cb9b0588d37375a4436e375fd4764fb092d8d2f456db3741e2234e6a9c3a5fe775ca766894b60a0799dba3be70ea88769c147d10b1444b6a4edf1e28951aca1b75b7c4fb39d568c8ffcd8c7cee199bb515c9d4ecd2d94a6e220788ea827ab576e88b5d9ab741044af9d1e8eb4aaa9de7c7)
(br 165
(pk 8 35 0x39f64c885897d9a356a7a4e5bd9aaa6927d828b5f85969876596e82676b8968b7d8ae20a07bfb05695bb9eee6cabac54398d7e0a256bb6b893e7a67fb869b7d32899677eb4e755b3ab641b4fe39b2771737ce230abdbbed5a12c6eabab47bece79ecb21eccb6406edf6999fd417ee978baa7ce203430f573bdf462596c2acfa3d5aa2672b6f9574c12d20ce548e25dad6f85ed1e0927ccf34d7430abbec7b27dd240da5f748ead69bacff3bd5dc311623338bfcd29f170aeb7dd9383df8a7d5adf0da3d6e3228743c0edf57b3dc23a47569ecef5744b9460bb4df6572df75d2821a7895c68be5b57b16d071c32afb4c83d5276c85d1ae9da3495c2ed733d39d)
(pk 8 31 0xf44f24db86d330f7f65f29570e55badbec52fe68459ad3078cd5744cdda66a08ac28a414aa777361de799ba71e9588ac838ab97f756a74f5b527394dcb63fe488ec83a11d39047b6081eb72feef9c53abeb9d5e73fe8327c3a9982fa956656f24ee5f79d06a7e799c4a4936d0e253389677a9de723658a63c5bab690ad49093e2b7a9643394ffa5d335b9ce6727c4b9b4436078ce41cd852aee7a3d895393e5b6f8ed515d4e4481e999f4267d5eb7cb2692093e5b538fa93bce3bf62bc76d044f5184065f53ba0932379db2cd3ad508edcc26727c7aad9b6f90488529f0a11a89f64dd7cacc26305a727c9bb35b5c656d97f8f7ee3fce889ddd7071459daee31ed8af39dc4b3bd96a71117)))
(br 141
(pk 7 29 0xd9cbcd7ad95b9a595cf2df6bf84eb51e9196d8aff6ebce294b95b740a1c69770ec56f39ce67b12dab50ec46dd12df9e7369fef5c843442e2b57d5a82c468f3efc41b5927806dccf13c1ef574a5605f585c4648aceedaf38998eb12ddff362d850ffc48af8ad6322be78e9b7026d526d6d9646ab51dee41b6ddd31fce278b9d)
(br 153
(pk 8 32 0xcd116566799ace9f2de27c8dc2d23566d1aee70db9fc68f64691a734ceb70349e879b8b6158918fe7e2b5318db13fe77f846cd6525007356af7b2c4a35a22dd504e261e9dd2d10bee132da6f0e8d1298e9ccbae15a9e457dd218f46644f4ac5d6187b3ca2c9745fab8f677b8b4974a4edb3cfb63ce4a56bf13d03e27f1936c02054f23a5752947746607ac44bd2946012949759b2dd495807ce2bf0fbc8184cf6ff1585d1dfe8925d50de947f5bb5f9888b45bf311950f36c7b3fa86aa71b12580634cd9ba58a35ba0a9e69db807eccfc43ebfa09d2cb36c6562fb2b3bc45ae11ed9b45a06e714a078e15d3dc2778fe1b29a1e38789aa47569b670e3a8b5c52b2f2a9c638d4dd1b53a5be75b8f77f1dccf1dfad8bc2b515a9f5ce3699ae02acf7b39fd542902f3b84646f8b49d)
(br 165
(pk 9 36 0x135f520744eacd872b46b48cdeaf4c527f845fa7d8dcf6c833b2e30d9a5a68f5529b56b341677926293f893394e27faed06443459a7a6727fee1e979ef795bed1ac5ca2170ab5d66974afdbe5933ac68aa99734f416c76d0ba6e637f98e7ff129c29d5c494776c8994fae31ddd6c3ae6cc675bf510a8ae555bf1098316abf3c4b7f9895680d75b4b74325d39c0dbeceb6e8965abd9d774eb540c3d2e87be111fbf31bee5b0ae24ea0d1d7dfb4bf6b965eda86779897b83664417fa189a36281a8b0ab7cba5fba4712f1ca6d32a3e187855edbacef32b9d28c5713cf21d51f2b4a33fcca131576992eb6b12679df03286ea12f8d8827d124ba6703596aa27abe56989406e946eb099048b4051f5034ea574baaa9acad7a501ba06c5698ba3b3d62da528e17fb8e38e29f1bec519e2e114a7781d23dbac55a75ab38ede906ce7c8ea1ead5896d8f1a4b4e23fedc64cf49749d5dd1a076fbed5a5bab5f8d928dba6eb3ee13ff7a394da3eae01acbeab21deeb7b78db19bfae0aaddae775f9db2bda32cad13167369d56e7763aba893bd45033751f4683595bed3e113d4b756b6d2006075670a7db4647b2aee8b84cda57e1771b6f531ba5cc51a76c4a676bd39d)
(br 155
(pk 7 28 0x12e1ca89eec4bfc941ccdc2e68dd6c499effb14396214b10b67c461db6473f6c10e88d6cef116742e2667070ac57e7569ea1c0f759e7625f676d45036082d9bda4606c596d62cf82c2760bac2abf6240d40ca571964c60a3198907759d16c96e92062efbb14274e92b571)
(br 171
(pk 8 25 0x6957b07688c2e103c0780bdeaecdeea4db8d257492911966a84c44ace101f25e826a27bd6519b944ee22cd9ef3bbe6eb37b449691a784adbeda5ba96520a6e1b5756c6977551951569e98c3b27c4f922513c2805cb6db5cf1a7851b9e79b892db136e8756c445ce108c0a8b3a07afc8fb6f9d1b8f63544459b099669cf39eb7472eedadf36ab377368d1dcadb689b5c564a71349cd)
(pk 9 34 0x4496d5bec36b13fdbe173ff4e2e44952b29efd456d2d319e75f615aba35f6ad349ded35f91243c263a386d8acb4a74f3ab18e48c36757be728ec8eaaf68f40bf386c7d2d88a7cd311dd036f38fae36fb649f238e089aef9d375acc6d963becb6ca1b1f4f6dc96b65062367c7d478cb4db5bbcf0d27ab741d12bbec4b09c82e96503dcf1ce9f4ccc6870d8fa5b116d6ee6863f3850a2ee0b04985cc5b59f0ec267ff512a5c51b73dd905288ea7c3bf53d562d9fe6e9d27ec41734913ef0f49f1eb90b95b67a82ccc3bbd51cd1d4e9dcd29e1c8968b6addf7057dbdf4e0b93c33c697223e74644af793f2ec7c6a05b9f2d8ff2b85f5053a9c8edad95a5a8b12bb92ea225206755b525609dfe07ba4e7cd16d2e7f984aedc3a171321ceacd252ba07adc2321ee4f73082872b7eaae9fcfc227d973613f6e23aa03efb3c21769cdd9f0594b75cf12b8c4b652ba23a3e8098c47a816d27dd563867347aee0b2434e8aba0c364f98d965b8c88793e3a6902d90ea5d26e4a1d129ffb7c36cb7db3e974582fce2bf3d8e15e59eb9e7bd38644c7d056d1159)))))))
(br 141
(pk 7 22 0x63f3f3552b711ec45749a4a4b27a16b2495452e692dd556f7d58b349e722165bd12bce32b2d902513a6e8ad9c2856156f364257fe287b245c11bfdf71fe4a7738c396ce2d23a0acd62bf8745f9b)
(br 153
(pk 8 24 0x23567f29f5c6bab03d8a2b26cd77fa4735e5cdd37d5d108991feaf302bce123ce57cd6e1b513d62895484d8b66be7d443687279dc2647b27ff399a4b61a9f75ca4e9f6539b14f9d0e46353bc643afeb755539a4538f9db03c36292b7ad9108af5d9aeb66c541dd3e2d4ad3e468706be6356393d9a79f8ba4d2bf39b1f1ab356a069cc94c6672f1fe77d902f586769638d436bf3f9d16c4a02f9d9c44c74e293fdd602fce4a6917eee9f6cbd19f31f2f3a0aad3d05876252da6e2362eb81)
(pk 9 36 0x9f18544014fa6669df31f2510dcf7d8ae3c0a2e1c8b9931864c63eb285c26ed817ac0f0053e174b59768d277cedd39e6c4fd513fb215f3591664816f3bd00804fb3d1ecc6461ef752d6359fe9277b484a2e63985b5442710d43368b84cf43bba53fd81bf3b9cbcddca5b809de729fd704ccf87d02aeab4f4ac3b6f9e797008b82e225e6e83cdac201bf3745b17f9cf5a42b693a2b03d9f3cfbae7985be3a17131fe11ed055f8e8cf8b8ff4dcfadf09a06e32f6e94701186d66d09abd7e6a20910815a45c17cb6f886fb0faa4b64f478c9ce2d65fcc3b0e7cf371cf3c9b86636f9c8cd7130e75c9423b5009a4499deb5dd35d64d7c500bb8474430eb913da707d7213346320939d03050ef139ec89b74afd376511807744a593b88444e2f545d724346744aa24f8f47bbebea4b8ccf2324acb9f5437c091b740f6db700f158b8942b89dcf594ff5127f3411eb93ecdcdb38daff6f82cee62eb964e7438284ab627c91c9f0d8d3b78b9e398aab3ffb9c91f3677129ccef3205ad0fa022285cac9edf5684ee9759a5549f7f9cf5c696be38690b625b099d064e894461399efb9cea2670b9de48769c25cd19cee4fbd7f)))))))))),
(br 156
(br 135
(br 153
(pk 9 41 0x1fe725772eb7b051f96e452e9683eb597c8f323e88f08af9db7f8f60a87434ff3f224c2b591ac3b1a9d36e0a572fe067287434b71add82b2ea40abfc2423930f25fe197e7d1ff2de6116d9967bd4c18b71150d01ac56ec8a2ea5c779198fafbe98ae0797fa936df7051f6c47f434ef568c8a6c73e11578251e1174f1ce2bb292996fe463e3d96cbeff53106b17f26c14b506fb829c7e5ef439de6db1d0d29ef8833f62a5af9609fd3c39e63e8b7e92fabc3c8247d1ef8aec76c0ff7b4d06435fcdb3a0ef33fb4cbb5b36de8c297a533fd98eef943abcf92bf117f26cf9e8d7622ac50dcd02959d752d115e91ac5f3e82a1291c52f4619118f65867e486f76a620d61e8cca6ebb21e3da6614efa3d96bbbe904532e03591c9f336c047223ea98b1f759a388cdbd9ff06b7dc457ac75ad66bb4b949a94da65e29035db908b7d3109477596e279edda94795c453e56d9f5995eff1ff9332e690d109785ed1dbff63e5f67fa98835895931a87e4443be6195dcd7e11c99db7da2f3425109dee64f6598c6b2e39b1c8d9ad406b228b334ca988849e7782c16b43f9b94c5fc2b9129b64d5d3b60b29beeec2f47ad81)
(br 157
(pk 9 43 0xb3032a7372a2d1bb8ba43b2ba4b3d2bfccf2edde19872ddee739b622a4e093373e3d2f0bed7930fc3e971f47dbfe3c7fe38cb93570fce85bf5c9f58fb7fe59a396e327dd5dcd4781e1d7b9b619353ad685e4d9976b32cb99b9f2bdf801887af1d71bb390ed6b7b665bf0560baf2696ab5f21e41f2b8fab367d8e9e0500f9e1f2a5fecbd30674c76c4c9bd19d4713ff7d9de6166abaa4fd1a93bad1ebf114d1caecab7df00fbb1b6751f0d16794d1d6e7de4c7d69ac57fb4ea7fbf8c35db04c646b1947a493dd6fce8c2bdfbac9612614bb76d5a57bfb10441c73ff30b26521dba9f8157ec757aede633ff50c16ebbd96eb15d8862c3f7799302a943596be90d40eddcf46eb150d2efb45a4e68087342fcbaecc32ea3a74e390ddedf65e2b948af5e44904cf56a4ba9f7937f976d1c098e52b73153dd50d31d625363296b2cdb56e9993ca0b37)
(br 163
(br 165
(pk 6 19 0x935bc7ba586ca44b1f15fab8a47227f98fcd174174f46b315f345f68e647b0aead9ff7166b0d955e643ebe8bef729eb533)
(pk 9 38 0xf46a4db1ec9ea703ed61f01eb58158f65dabe59fbc22ae9991f7d3de3dc1f1e5372bafb8e75c3048d41f8924788a9d2168703d62a70be342f93a1a68e6331d5d048551e0782eb8afa77f5044a4fd6c63a8e86aff287e26c5f371470f23ded23fac07cbf638255d4dd7c0f83d1bcce723857018951a99b529db17c0f52be9375b26794cf3245b3dbde1e5fe37b31e6e19903f68eb15f4cd7ecd5f4f460fb8d7807a3f6d6803fccc91292fb1d5f6e137da45c4498fc167b824aebe99eb73fe99bee35bb3356642832bae68b1d2f71ac193d9ab3179945e5b323de9cf7ab55d862f835848deeddff6d0b3c57dce4cd32a4d87b7beaad11506c336c6a4f0495c8417d9ace4c2c8a6ecd165e7722a1af835a0dd238f6739247b0f8f46ffb150e8d5ac498641e29a704a66be844d55a5fed07b332736c78a416ca819b6c75b2ed8c5222355ad3b53163ea756ba5c5b66e2f966dc22a7eb5791e427d15d25d47eeb32bbc931b8c71ee1e8733c893471d5a3ad8ff7117e583547ad67fdf717bac1f5b7489b8690dbb10dca51d24127f9143bc2d3c03da39488a99acd9ac9bac9e2fa70afeab2b31f93d2445c3fb))
(br 143
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 169
(br 170
(pk 8 25 0xff6da3c89af0ffed8e3a68e427d1b36fcc9bbc64f36989f2218688f68f4e2bdfe4369d8eb15f86b30c8a1d71e9104c9891e619087bfe6ecb0e842ff31ad61d88a1ef9a6e0b59929cf0865c2122fbdd95a3a8dc45d28b639b664dfe228ff748ca3cdb435cf1eefc3f4484133ccc9a5eec1986b472bd7737df3a9ce1acd64c11bf435d29b90b1f2f21a2f5da3d6ce2f911388751e228d2eaf613dfabd9ac9bfc65d577a9de5ac45fb08a15459fecf31da390d0a2bfa66e3aafa078e876b5c353364cffa726e86a5c4d9175d05aa7bb0c8cf3f45ad416c50ec4aeb5787f1eb5a6e22aed333fd935bb7)
(pk 8 22 0x7f8ffea74ef8fe499a39d25ad7c8784a21ec6c537def4375ad5e9bcb410f7c828fac7ad321ffef46b3e61a195b389cdd8f7b3f9303e65f23ff4d76737f1f6dc57a0646b4764d87d5762fa739e3e106ba65d5af26e209fa4ea4b17bfc7d7c985d63fec4cd7785f76c33474dd0d211035ac169dcc43547578a847267517b23594d9cc06578827eb632641a7f784422bea6296b31985edb6c71fcaebde453364edc45f31d5984677600eb7a422aebde46b29b209b6e95bb2cfa0c90d53d7a062dc6332ba756bb72f9ee3eb9f8f844a1bfc74863c68eaf1faccb67fb260eceedc68e63cb08aafcd0fd5eb7e9113a6c109f9eecb31b35d6c99ec2df5669f4c3a7fb))
(pk 8 26 0x4b4b78f734128e733e91f8e6173cbe11832fc7fc7ab9d71221faa1b371fe161175ad336ccc7631044dd1bd6bc83434beae437997f9b4e68e3d991ddf2ff9068fbb0660cc6f936c89115cd2e19ad6fba41ad767f9d23f3e2d59b6e2ccfcef57a6fd47f859db0896e062975fbee76d0edf60c7dd976fba1a778b21acd0a31d0db731b05ef053a4dc7e26def4ccff8e9fec131aed6cc14dc8d7cf02711287f7673dfef739e00bfc7422b66445599c60cc7bb3dd9fd3)))))))
(br 139
(br 165
(br 170
(pk 8 25 0x3d283b2cbbea379db458ea8a3f3da473bda61560abd87be6710d615cf6498537bdcb99f33e435d11acffdb636e3c6db1ce75d2b9fe4c6607192230977d44791e6570c8508c580760ad44376e20a973df1ceb440a8b3a1d04f38e3f50c49f3d6658bfefa753bc6f2de11434b5755762a1bdd833ffc28afa2d74571262b8dfc5d413158aba747731ce82b4a2de0ba9bad5d18cb58f489f437f8e274444f7f8de4debdd4ed937779122a7505308eec82a30f33fb7)
(pk 9 35 0xe8f77a6c7c82f79841f22573d6c8a3c1b3e213fdcf2ed45d3197bd25d6449fe8dd623f209dd3757845ca5db2bb7d4bb37865a53a8a8473e24e1abc890a9847d07da619e65767db0f4373ba2eb4c534a86e86a4854694cb3e3f0a5f0642ecdb817f9e9b1f7bd1e0f95d062120913adf5cf871ec6123cafbef3ceba78e28b6e8f2f98e51983ed9e639e4482b30ab1fa9d5fe5b8f61e442beb61e86e44b2d2dcf8fb5d1b6c7fb864e72516bb65884453a55ce87fb2d6244c5cba1d86eaefb845e91ac7ee6968498892b0c3b451872a0c893ad7ab4f46cf8f60e1973ceda78568ef3ced93745ac5d55df4615003575f41c9d9cf41778740199e93a8e8a6c8a41d3b734c3b760b1f5d57d2dc859f1db324dc9bddbbce79f9373d1ba42b5d3d80e192495eff5746f15f0c64c23fd04d367e15b7161e25cdc44bbc063fc4716e37f3db257cf9ff2dcae453ff10465e8cea7d2cec50dca26fa68f2b8ae5f215759f3bc7d4b88a416dd1))
(br 153
(pk 8 30 0xb01e7317ad6fa2116defc72211b59cc545bd931e5ca4ff37bbb029697c873527a0cc7d6a3fb7510852e3d904a443d2d67cd1a1bac56a44b893d6b194192f6fa6192963b9b2a5a5ffb98e4bdd9d0440fd8ee0177991608e8e76df2e5d0d6ba24c5ed87a1bdd93c6475f652d341beedfc99d267c66fa24c8a1bf37bca2e4ca6dd601b4cbbad1083e17dac3f3d87e74be5f7eca5b211c741adc9ecb0a7a33d)
(br 161
(pk 8 30 0x1656eaeb3e9eeb129cafd5aa1439ce1f9fe52e92dd7ddec08497fa7afa876fb0c7d3bc6f9ba4e2f32abe8a574dfb70b11f2792f97a60774529108c98cf416279d2080aba1a8d4de49de2f49dd6771fff249155f8fc3fd9ea8315b0dd5d328c5a65fb03824f75ab2c2c2bcbc39d4049363e3a3aab8934377cfb10e996e0fedc49be49edf69b3d7e616510b1f3e8ca7d7dced9047b48e7fdcf126ae96eae354b44254adf72e9472785a569b2758f80fbe24d0e56cbc58beecaf1d23f622bb7b06db9f9482ff1fabbd476cf62b9360d6c42401b7dee209945995de293e812f47fa8ba6e901b3)
(pk 8 32 0x37ecc9264e66a2afa1138ea2d7b055ed6e3fc54147b828cba93392740a3fc77f20c5bcc2c087a55fa6e46b5f4ae4a6f4193313be66f27abc2b87d5ed9341bbacdb5acad750a95c5e920e23c1dfe3fc21337d0de27aba4e138f6c311178af9673a35d3f603fcc81bfc2492c98aec77f993eaaed79d4fb7162bffe6cc1c120fba96665b2c7cff8d44547a0c42c99cd8ad9998f4bbe59c1b866fa3a9ffdbacc9d78586f868b3373aace8a755b7a1d0092e99043fc7e77ab5be22a28164d94a65c6c9fa4ef9017f37bef9de8d58aba1e5f20910f43a0dcdb49d7d75a0d5a5983ad64f1aabc520956ad693b2b1f65e96de8c3f2d67332eb66af0cd15375896cfabb))))
(br 143
(br 125
(br 172
(pk 6 23 0x457ea1b0d5aaf0fcde47c0e4f114c6cb0591217f17575a9c7517ab54c41adbe22a9eabfcdfc9b64eb0641)
(br 198
(pk 0 0 0x0)
(br 163
(pk 8 30 0x4454aa74a48a8ef0b49f99d2ff12d431087b7f497b884a26d6f5a88526fc0f3d21372443943d1dfab8658c3f4f1cd78e9bfcb14bb84f6691adc8960e106ee2e6a465fe49039e8effa8259b663757f9decb03996aa48f64488bf60bf5eb112dfe3d9131a1ff58bf77a71cf86084fd240ec34195d95d6bfc9b148194928f3947d5f926bd1bbacc60b31fed7c653317efa494482552420888e3eb1d1fef147229dd8622c1a720b071edf1491fe4c92af573157e6deaa9ad272ce292ff04bcd2b95726327244be613978e6e6c493d39bc2b9dc9ff6e6c995e64572f49266af6332d937a318dbdb7efa31839f74f45)
(pk 9 33 0x17d52616f9f9a3493bc35e69ad1a872f759feaf0fd7fd4179847489114fa5f698835a8647cff722d675cd4eb5c365844b919758de0e4b4e416327fb7b45d7473c75f5960796b6107d1efb73c24e65ad4b0c45e20379fa37aaeb5f91bb93199010051bad596df5fd573b5a9d1691db3933355c320957d52e65ec31d1155aa76c98cae9705bdc0953b6fad4fd2e0420d0392b99bc74afbf619d7d4eaff65ab6a98db2725762e503f0a4bd62be88ae9250edd72d0bc1e0bc958fabc3b1962a1efd24af43f51eebead6334c47fba6b49393314840f541785e72e946e15759f81e8d0edd42510df81eaa4762b6f0b5cb5cd48282dc593034aa429748e7bb144576c25cb2b98d4e4474afd6b03dcbd91225edb15434393e5a5fb9ee32d51d7d2e077bd7d62b9e22915893c94e6128d6197d5f9d759d35e3a5cf3dc4b46824bc1a2fd75d6ab2c651152e8f57b0d5daa723e86b31813936c95d4e91de8c4ba9cf476b224aee6df56b6443e8a83))))
(pk 9 30 0x1ac35f2bf24d1594e8fa95ee4fbd35adb2378c63aa29123f1cd78854e39e07a9cfca7593bfcb71905da845292bfef3475922a08b68aa7758f6bf0a8efb23a8b4900d959f29c9832c1750739cfb31dfe9b9df5eb541ba8bbe4cc190b03ccf461dea2f52bdca2ea8fb4dd456cb9757e92058e7a3735acfa33e5a7a4924909785e197fb7d2eb5a8aaf3d18ff7a3e8dea71d557b816971fe837235864ead79bc7af469720a1b24b7a72dcc924168b6562b266348e969eeb58de7a724a3d1bcbc55497fa9d9f4b5ccf4637b345e7bf25549cb220793ac773d37297c9fe2228cc32bd61ba47a3a2bab1f17ac5b55f221e7fdcf69b2644aa42dec74b7024192cf82d9ad9e2830cdeae213bee3e6a9fa499a868fdd5634533494ee72630b5e59c4fc4b555a8d1ef0d57b34757bdbceea760a8a573a0b027a34b5061fec85))
(br 163
(br 125
(br 103
(pk 8 32 0x2889506139df347b224c26783a3c7fd5115b4e749d862f7c99b4ee60946312ce69e06478a8ffaf2b8d4a06f7e17a9da398612fd1f58ca8377fc9025aa6d95d06e43930139af6ccf09ca948912f6223ff29c9f7f9178fa251de9d86739a3fd92717f69fe6175b8abec42f9b666cd69d99e0cd4e77af69878ff396d81be47fbee8d7c99f1b84386739764ab101b9b79964a4e2f76cbb716d3fa4a34b7ec8037bd8e2f8ce53fcc79263aa9dd7edf523fced948947d8331cff6cd7409e6657f3ad7e7a32762a44af5dfc8af2912dff9a7e1d67ebe32fb07cf4664e76d90f23ea4b2d1aa717ac586e6ef)
(br 117
(pk 4 11 0xc55d9b781d1bbace73b82d427f97745)
(br 79
(pk 8 27 0x55c5733ff14739fe698aef3b98d96eb49ca2e7928b1a1512fc945925176945af04a7e7fa2ca57e7be4cd1d9419ee43e92b882c8bca7e26caeeb493fc7326d5593bf1df2cbcfb04ae9e6c7d5e45ef3bdd611f7d3dcfc4aeb09bbf3fc41bef912fb5b54aaeba2866bdf7d7e614372936c7b9cd755a57c998e223f517687e255f5feecbf0ffe668e5552caeb5f4bd8a7f5787f9a57d15b6c4af00f0fcef1ecc753037ff57bad932bb257c8d699811d4a3d1bb1fde24e57f2b928e692c55f4ff49d5eebcb9640f1f619777eb1514de399f8fa7f3b6be9b6fb3bd45b545d9193bb554f)
(br 71
(pk 8 28 0x24e6f33ce4eee2922ffb3fca6f96d14887bde3d93dd67f884576d826d62bb2664b5d14fe7d838dfc98f692f78fa6110f0384b5256e38f7af65f0fde8cdfa29fea8e4bb17c855a3e9fc12ded2a77df07caea289b63d746fd568e7cd884a5512ab4fd452a83f31be92a465b51aeb2babd45148392612b18e67e77a8acbd92a9bf7699b6464ae7fd1068f57ed8e76e3c3f18b76e21fba4bd1e1bf2caa0ef6c958665c6ec115f54fec488a5765b144bf22ae50e735f293833af17bfc1657a3765eb4683ff9b132b185ed1c3e6af1a284bb37d)
(pk 8 30 0x2fdff96097d1f4b0c27635b12c17d8fcef28e938ffc54a9ce8dc66f49febff9096bb49cff37994a527393478d3ee8a0b28aee27613833059db12ce745b29f98247cff31f151b9ce2f12ce39467ced160bbf3341a057e5160b779d3273b81603b906646e8b2f3bb8be494bf129c4e7363433c7fb939cef49ceefa37cf48258ae334d6fbcb1edafd94cabe9536cef46a2c17be13a87aba2f2fdce770368a0fd45679128558754afd60aa4e49f29037207925e2c3629bcf992b79767c8aefbbb3d195b1e8911190debea937d541beaafa3cdb2be4cad68f5e5f8e966a356f2fdfe21f93e72ced9cdde0731ebcf91545baceeca11a28df62326aa3f2de953f8c9df7c42927fa786f058958c3f0a9db7c8fa6ffda4a8a8a6dafa7f10ad6da07116075f56f8fd9)))))
(br 115
(br 165
(pk 6 16 0x29c35df449ab56a26e68eeb577b37b229bdf3035ec3c3a3b6f3aed1a3a6e613ff2fc8a4f5b8bfcdd4ae83df8f2fadf2262cbe86a1b9db3475ba0e3d0e47912bf13fe95)
(br 185
(pk 7 21 0x1a391aea90ef82a1624c74d7adee607016d58738aabdc2987af610a1f04e26ff37a316f2f086b487a721d4e5bce5b5376316f37fedff0a6a82537115ed8bdced4229a380181f56bd6e57ab9b58df64de1a50c86abf50d799f7c63cad19f5d95)
(br 153
(pk 4 8 0x6f67bfdb61e5fe4ccb5a24d5d51)
(br 190
(pk 7 27 0xcb75aab4074f2dbac79987df40303db6920f887b260cc53873158c4a049089f1675ad2fa0ff6716fbe436f146fc98fa4f5110c1b997348694f04eaf465159a5e510d40f1ec53de9c04cdc6f4d625bac0303d947dbfdd68ba07a1ebceb7e7a3c70bee4d5a64f7c43f654a24d7c03bddbdba94c5ea747b1506b76fb8a92dcc7d4f3)
(pk 9 35 0xd1d7d28b262f389fe379b6346451f43dda3be937837574a977dd50c4fbd157c25870f7fb37db611c873ed0cdf37e0dd8fafa0f184133b37c07b47c72fbefaa7dd68c2448fd453a4bd0e2268630d7beeaa1b930f23e9b607a8b1dd51ac7b9f66ac70a8586a2fd1b72990e28edecf98373e7ed0d1a3613ef1c9fbead1ae0909875ec29df45ec66fbfe1ed6e0e7d87c5147e1ec846390b4711421b764fed4449aba61998c9a7ba9d5a38f70705ac15756e2f6d33c531a3df424c45ef672eb7d1bea3b1d4d6e49178de39bf757c91276c7e64c9b6380c84535baa4de1b1e2ac7d3955e8c2f8bfaf2bcfc8527ee21ee26de0b48f679c952a0c218741b97db517d3198427ba1a91d7dd878438286e45b7b071bd90f518adedd484169e8c0f8f98c7b858c7c84b7a0dd0e079e8cbc8fa72a88523db95d7fc72e9091ad0dccf2de7fcf77dc1f3d1a987dea82d47a470590bec4aaf62f538f4af7a3d4e0fa208b93df5217ca78b1d82d87a1babadf1fa6e3514d9131e0f9ff56f3)))))
(pk 8 29 0x37eff101b29e8dcd0d1ecc2c739ea95d92727724ad9cd273487525586e1c9bc1ce25ea71fcff397117a1b94858c6ae8bc6a96a0c8f72ebde6104b0c7d579fc57a701caf371ecd1cc93b196291ef4668ec353d516d484a83721124aeff3304a455e0fea578a29ff37054455cc9e8d9a0f8f64488a4af301889789d72c4df7dd6a8f4657c32d4a2e6c91e8cafeaa717a76f1144acb03c43cba4392643a9f9088ff37b34aa7fbf80effa9d2b5a5a87e257503c7ed16f2665a271128e6bd3b1f96fec19731263e83310ac596da4dc555b1ec9ba94bef642d8af7d4ff573d19ff9a3912a29f3d271c726e450cf3067a85c783edb7d)))
(br 182
(pk 6 23 0x92bb18c2807a4d1c74ad21e0cd62cae78768db8957d732dc7d34758b7b60a2ceecfad6a2219500b9904cbec95d3419e8d6607)
(br 86
(pk 6 23 0xbee7aba41109f76e75923fc1e88955cb77215e88854d8abeb346ab5b882d8e299d6cd6b03b3ee79eec3193fed37eb422e4cda152a757a373)
(br 191
(pk 8 34 0x1fc6f4dc157112d049e68e0a99b05fd9a02c12079991a933070fdce334fcc2079fe8f210e9fd838e0a87c3796eff66baa5acfab40eae02dff2c5b9fdd84cd370243d96c7129ce0f9ef8a054cb05960b1a81f4c415d9cf44389840e04fd1e356593d1ac52bd996e07a281f84b1567db4ef668065b41a8afe7fc0f39d776ea306e05b055176991d63e7b8d56b3fd8e575d8147a2c1fbe87f00850a804fc02e70d38e38bef1c339109cd8edecaf9aa266541fc7bd18a2fe0520afbb57cb326f8ec7cf707d0e7397c1235039e8caeae93d6fcf07e045ded0ba7f8255d3d1806e6832b8d442d345e4cda5bad806b3750495cdb9a35fb)
(pk 8 32 0xea0fbee6e05da7fa0ba84e2599e8b629dcf7066c370f14ea31aa1a255755abb3f02f32ef4c109f96d0db13ad0cbb0739cea4596c5b1f8520c7b0d9f65aec33464fc2aec6f4344bc44296bf976b5a23a9c4fd4d443bbe886b680455767eea7f81c53a21ffd9dce91604b119df40c443d4c199eecb7cabda0dd8fb3eb58de0b4cf278d40e1d9dc62850ed0d1ac5813fa8d14379ce7758baab524da7f62d143178ad614eae5d7f3275d5d81d2506739f858fee60fb974498eb1d96beb0cae77a2d9f1097da6fb95))))))))
(br 162
(br 114
(br 135
(pk 8 28 0x64f54e1fccb0cf43f5f1ec7e687e7b19a7edb6523c57773537cfa3fe7c2ba45e8347f15e67a81d8c327a44fe80f17e58f6ec8f23ccb4d9361ac47d17ad656353a1966b0dc63e93d4fcf37cf5640acda2c44d2ca1fdd9eafcc7b5b5a6c9863c5e30593fa87a4789db2d8af248f9508fc8bc8d32631ed3771b58cf4ee7d03995580dfb8e8472c968e9dcc6071f5646298a47e5977c0348a1f63cef36acb29f8bfcae2d3278d40e952b1ff7df7369dbb11ebb81b7cdfc332e4cbe3a591f40ffbcc3f336cd2b4b597be6da981f0cab9a5a622cfa54cd350340e411794db57659dd)
(br 139
(br 152
(pk 6 22 0x151a3f7c8934947bb0f2ad61b8dd2b5a5c37eef9ee6be87907c434b877440e9232592d9dcf593)
(br 173
(pk 9 28 0xe71ed96cff122542be938762f15f7c67b4b4d9315a5f98aec99a59f4b5a60be8e3f8288e8f0ac28c8a2359a8d34451ad1d61b9b8d933d1151ecbea11401b9fbe349bfcdd240ebd42c55f0fbc65fabf4c26d8b1e38f9fcb2637dc68f1abefd42ff2d7a068767cad1fc43abe2b42d1ee89034389b57c5847cea3d1681da8537d714ca5e2be0fe45f0a2fe760693be2b543be798eb972d5c6f82e5eb32abcbee6c99fdd8be75a20aa115f31ab26ef0fcc976cbc47b3b6e336797ff3bccf4381d2d349c4bc3b47a5f9ac55eb5815c47d6fb9a76c9a3cfcc5eb02990fc0351f91ced5d6f97b666517ad8e2ebca3ae95ab156627674a11b68fc3876c5bf0be355e7173cfcb60ff7c28bf316845ee33d573d9bd82ba5de65b125cdf0975aae5f468d5c43b578f6b105718fcf4b7d426795d6857e9775e4da658c7993339b)
(pk 8 33 0xad02f8dfc7e9767d86cab31f4acb7cdcf162acd5966f83a84572cc77192be5e6f7abc196f95f282d5ab1ae89b019655ec499db1abff8791f527ea197146e626cf7ae8d55a3fbe95174ffccbaeb3df663ecb865cc3e8f336eba665468fc35e7be5d6afbb39e33bd801af8474b4ff88a51dbeb32bb1f6f69747c58824307bf346bdea3b7b7a39ffa3dbe29b01a0cacfe93bad9b57be47e0f44b33a8fa2f49e89443e07e85d2756901e5d6b2c48651d3104cb8ce72ac9bbc24bff3578fa5673357a45b362bc78e3e7a6af10cbfc99be0ea16d83a4b8eafc0fd44d9dee9348c8afcce7bd9a71744b2218fab5b266db8d2a7a7b)))
(br 143
(pk 7 30 0x5515c447d15f975fa77922befb7b4198df2a77af943befc4f9678068364d9f1c57dcc1aa70ece79657bba5cdfc4b65baaca7219c79e6caaf18ac8f77071c7995967576996077c98d5f272a845964bdbc3c81a218b537a06a756776f68373dc6da6d633460cdf25e18ecdf2142bf364c9e068fadf00c15f28324a0dbe7e8f31f508f23571431979d24d1)
(br 163
(pk 8 26 0x1fc32cdcd8d40f3af26e903a9d62e64f07e5feae6228d5d31e337d6a886753e4bfca44433b9938f546e99223c8b9aaab892af34f5fd0bf547d4eefd869381cdb114ae266c549dbdbee03764eaf17cb8cc60ff32ac1a544309e7f1e1cea9f52b423495c5f8faf06923cd1e8303bac436dfd66eec64dcddd5e3e95f54e76240dcd3ce37d491dd8c19aed39f3fb66579bc738b66ce67e21babf47d2bd9)
(br 175
(pk 9 32 0x24e06c196d44a22bbd4eaae5af7736136e9aa5ad6fe432cd5385f448d64b72c6a452892d3fd5924a912bc1de69d3c482035dd163527a9eccdfc9906d20ec452a4f553e5fd1a8b2dbaf30587e4f1cf3f5795c1160d2d5fa84e8887f6a7dcbccb69aa29e692b4e6e88f53b8515e0682a4e2f29e5beeb15993d25cf28975f5cf17eb349e61fd5dcdb451fac57c1599d0e9157ce39ace35f5cf11c72eaf91f4bab516df73d96ea926a0fbcd25c68356a5c3efbd669ac23b4be49573d3aa1f7954f46957a97f9b298bd2775be440f2c591f6595ce8efcd294d8d4f732f310d8d64f4ec8b92297bcaa6735576c5345904bf57cd93b3f32b2fac357fe12d7e5e743a2f46be41647ece88530fa5c4528e55df73c432b9ffafa3747e2cb41b379f12d3b65bc23aba93879719041f67d247edfe6ea4473076fd5ea83e21b7cb522f92092a147e1d054cc9f5ecb6d7567e84576fbad5e6dbee3b93144e9d504db17be47e750f82b3e97117134ee9469d9b76734b45eb3668fc16a73795e3266ef8eeafa2067270eed5994654aeb36c43f36fa59373d9)
(br 157
(pk 5 29 0x11ea33336d06dd572083f76b166a55c4c6a1e69e31fad6da21b4cfe738cb26b31bd5aa1)
(pk 9 30 0x32b895d5732ea87a2eabf44685becd278fdd4fdd936c8eeb36e6eec0e772fd432d7307cbe7bdd8fce70eceef910dcf69b2cff9a416db456610734c8646ced19e65b758bb39cef8cf7193f5f8cdb7767e4da57f1b2e87b1ffbd9611368cb9ecd091eea696519632cc73e3bba273aebf8640cebcdbbaf94a8faa26f289a583242b99e9769b268faae68b6fa4b76ef8dfa6358ba81c7b87eef97eecfdeb093a13b846b6ca0dee37f1589549e6ffe97c7ea17ff58a48532b6f53ffc601a47575fcbba2f92bf2c64b628d539d9635038c9fc7ee39b599d065fbbf6b003da73afc2342a2379dce33acd5740eea578a1bb66a8a54d2378479f195f930436d1151ca94ffcb4d373c1f574a94ffb27865d93bbf034ee9269511bdd5ffd067fc792bc77e5fc6450eca8aa888fccd3206be73614516cd8d78c4ad5cb765362254af7abaa758b34ee37ab87b3981ff5931ab362b8fa07227766a48de32c6b5d688b8f24eaecf2e5d6523c88fbcc96afa473076b744373c50f1fe8063fc1bff9c7341af195fa87737767e88a3d9b1a97c5eaa0eb58cacccdd1658df7d)))))))
(br 118
(br 135
(br 164
(pk 3 4 0x1d4c9594c96ed)
(br 166
(pk 9 34 0x1662f03b57b41db195b4ec7da6c99670e27bae5853b4ca481e47d03e3e9156823ab0fb7d65bdb7523e13e52064d81f1e56b5251cffc0f90e44fac560b2c4b748e74d81e2a73873244b0588785453d207bab2d8aad4394e466be919d53c2f4381e40cca9c4bbf1660fa1feabf533b1ec3ea1d2388a2cbe5adee96afa07ab71f15b989a8253364de8c7ca3828d40f20b1c123d93f1496c90edd25db6d33e30e922567e0acd27afc223b65b8d8a5b755def98e2277b6905a699b7c1c32e3eea921e54995e8240f208e4acfa1f5ce3db7cc7f1452640e99c684411c0cc55da2ce58f7ebe31afe49c78f8e4227fd25f8d5935f5a6e39d8a51ca4c6846ede629f481ba77e3c00d1e3e83ea524e89e2f63eaeafaad4599eea02d957d72ded8e1e47b857ee99994d4120aa7a2c924649bf2483ab40f0bfa8a635937a64e3c4b4fd1bbe057a58f8337dc14ef11afd828bda7387bc96318f1596a7369d71ac84447e2f52d829d2c6a7088cc38e8f6077f)
(pk 8 31 0x19a28b5e9db719ee56ad6f958bdc6c482c5ed8fd26de23da7de4b15764f0ed0e2b5336e98a4d5930bc9e74f7832f734db10d1e1e41266911aa341c37c8ab5f7652d82b3e218e9b7b8da6bb193f950b6df5763d9f05a5a77acdc57e8b6574a344645a782bf8a64394c52f55b3e7f3271e3fe988f7a351ec65be6da341e0c3d711f5e8e76c74fcacef45b14e415f76980e9e3d8d59336d9f4a94c1a23ccb18a64f3dcff966585fad2b61eda71d4da74b7df74eca6d5d9b3e3a7e7bb05c68b1798d96a759)))
(br 139
(pk 9 26 0x1cd7d6388619f55c6be08c7e9e7332bf4b8a47d0fc2baea8aeaffff13dc8dfcaeb05cb028d55de1d9cd6c3f5d978f72253b43757bb80f25f3fcab5658be7411ca61dd665e1a762fdd9ffafb8eac39afd5ea0af5aa7aef7caaef2d9645ea62adbad333ceefdf78c51fd54b9ff89b31a76c708e416987689c6a59f5f5ef10cf621d8a3f4ccbe21ec117bad96e338ebea8878f9760e732bcfde8a271f339aca5d9f0f7279cb05976b74a1268928d312d99f0a2cee8b79d5dab1657d1efd63e07bac90aceab40e0b31b1f6397ecac74bb7b3182f991724cb9f3bdd61dbea576ab9afa56e5da2516395bb9a6e32bdd1579852d5bac7479ee64e796fe2b6f82c9ea3cdeeea0a63839fc13a8b260adf44907547b979cd2d6fe594476fb87a89723dfac75a35e15da324a3556b3f9eb7c0c4930f7b551c5009eb44fe7aab866f8a798f5ee0936d9f10ce71e973983b74574404f4bac2a3efdcfe09c282f6dee5ed7eeb0505a393eb275429735e6f827a8155f7d13cad163b3f0fc23e66365828bdd6bf753fafb760cf58db3)
(br 143
(pk 9 27 0x5eb545b0c16df6d710a6fa93dcd24e35477973b6228b3997ab727319e77876d4b5824f0f7d5227de2ce45774a3dc2c9e999dd872437e280f1a24916f93ceefdaf1dc38f356911d2abd1e4f3b81e4b6af924cf2af311f51c82e96a727e73e9468251e07886c9ba97b7b53bd25a2aaf9ccbd2ef7a9d0e0756e33dc28e93dc5fcb67d5a5d8ae364d1a51a7056d7e8be0c92076319554e77dd45a431624165bd16ebaf4ec092f3a6d4fc87231cbb97d39ea75235a1c1a25b0ffa1e81cdbc1f5f0deac127b91ad4c5fb24ab8b240d4182b882c9e037a8793ddba2f10da6c98245f569da1c46eda9c04d7bf46aaabf5382bae583c9165e0b5a93c49b8a1d82119bc87770fcf6eabf63e17c9124fc1d4ec525a0d3dce904e3fb5118e4878456b3b17f7c21eeeea390760afc3971939611c564d4ef7983dc46f4db07c82ea8fe672dd1f586c504886d367d7d4b8d423dac68db31d)
(br 163
(pk 9 28 0x10fbf545f8f10cc609cdeebdb40ead2b03e9e7ecb37c7f7e57b2c2bc4bfcd3acbcc7e48be2fab350de68e766f9545f876d19e0e65efb7b2de56219bdc644abfa037e3d7915f55a13a664f17c44fa08d55984e9993dbf1e2183e2b27b14435265ed087fac9993097233caa9e27d0fa51aa73296b7e43114e299e465ab191ab64688e49242c8d2f0470337857befb8ad4f10457c1f711a8258fb1ad2463e445e99acc6a1f77c1ec9a76f7203c1c0787d0fb7e458d6fb98fe28feede37cfa56a9048d40ee3599ef9807912ad5f506a1edf4cd2d41b8962f4ec0fb4770c8ef5f1ec35db2cc6c527afdfa0369cda463bb1f2bfb26066da8f294ec66a8d419f7aa8ee0b875f825d67387e4453866de29071ab2d7623565f47e7fc124b4facb64cac031a81c0f638fedfbb2bd8594a9f9846e4ef3b626dbe738bf9421ee47fc9a0dc7fc7c56ff8ff7d1ec567d0484512071123c8120f397b5f4e65a7e826675e6dee63be5d9954e4aa73cc43ad4fe5a6371158ffee29d8780f9147959ab0c4b389cc0694ab10cfc0e1fc7b8d7d08b88497d47bf81e6481a3e655fabc65b0f7eb0dce239253997887fcb7665560766c6f5)
(br 83
(pk 5 20 0x1fa3a2f69b88f6076e8bf06c7295747d02fa93df76687fe66f1a94d93)
(br 115
(br 157
(pk 5 16 0x3dea947a9b65192f7b1d2a9e67dc7552eac7fee3a6518f1b6c7679d58f9659e6b267f)
(br 201
(pk 7 26 0xea529246b03b98474b4ffd9f71ab5befd4cc1f03f06096f6970463f4376690fc53b36d3307c5f11e68d539d67453455b1f1ee5449562b5f2181e8f1174506219eddaa477bc7b4baaafa07ee8ad45ef6fe982f793)
(br 216
(pk 7 17 0x154ac157dc6c9b7b48e07e0b74432473a38f37fff9556ce624c1291c23b264167c0e2183e035f7ff67d8ac99040307dba8f6696c0f10e0cdf73438fd249e2181dc8ca83560187357948faf8af681c01ef81e2790d1ecda208394036381d937ea3f98acdec5052d954e8fc7bad)
(pk 9 34 0x7d7341a8b9baa480d8ec54ece6737bb14893e92447aa5152cf97d14f1c371b67b39e3e2917d4760b3403052dafac7d8e82336887ef760a48f6c7d7d4bb1e471478c28ead4952d686ff78927f41d11b6ffc41b97559f5160a971265b6387c15079c633c6f5fd329dc67f4abde3db2c6f6390d930b35f1bd9f7356c9b4def03cb60a9755638380e0fb154482d3638dec7def07d32ed506b035e3b8ce3a2cfaf96d06079fd93da3b67f7533df759b14e5a6cb66a55b555ef1bc0f5f58fba07dcd8ffa7e94506923f7f63c78e3a221a3d8e378fffa122fa5ae23a835110c7d6e81da60aa95752383d9f55ddac9ef612d5f53b3f2a0adeccf10c0f1582a9deeffe07eba5b7563e91c3798aa71f403575d3cf688f1f79aba536735a1bfde33e48cf071cabaa77556c19103ef328e26d3b36d5a11c7fc7aa56a08241f0072e1783f0dca3d40e513dc9ecb67c49886837bc5ea46d51d6d9303e219efc67bc57473407fd1b6c667b8938f2bdc673e9236bafd63e870391df))))
(pk 7 19 0x52f7d522d066dfb4ab0dd3b22c5f0e6d3792dc106bcb6e9955f44a6c74ec6f07c43f6983c4a6eadd178c9b69cdb447e4aa7b932c968cb90738951ef906777163835165176c774f20e9c8d6a620a32e6fe29c9)))))))
(br 106
(br 60
(br 166
(pk 9 30 0x15f4bd119b12c7ce8c6adab5ad414b599e51d4a0dde9ff13e6a54a0f90de49d1b3e77824dfc9b4cb5a4892e59eb5561f41f0aed59095628b034149625a8377a21e3db6b7c328f1f4ffaf92d3563f4b3a55415be0e458f77cee1e523b3e354b8ca96bf5310599e4950e760ada5607ffe2b0289488265582a21488bd01f953ff18fa33f4c0e59a3eaa894bda598e59e9d92ea1dc651cb352c981d82acc9c919eb3ea2b15a8b56a07aa29df71a54fe0a33a50ee3678a43e3b724ab1e6fe4d7d4fdd8cfaca96c13fead4a8d56b5f4bb8f23f2666f8cc992a57c3e1c0e32c59987607bbd6fa90f2c1b332b7d8e528b50d1b99f51c51c51c060e97562cacc298ea21203f95fdc605a595de980f3364c7f491f582bb391c855f63f644797c060ba3d81eeab6d99f4e62fe2ce291ee637d24d6b7c47dd84b661cc901c95674d9b40e778ec64d7d01959640fb22c849cc5a6d0ead4ab144a8f166863c84ad9e30fa69b3dc12e625636729f48a5f0075ed8e77919bcb32d67ff22df638259b6293de86655c6ad0f2cfaa9fd33149bd93057551cd)
(pk 9 30 0x7499e3ad259e07dca090a93e5ec150dffdd766c524e1ac464143b12d503b4faed251eb63d12a76aed2c94feaf60f81a727fcdb29b4db444ad4b39d8a321da768f712c89f5dbdea31c9fdd07d1e5973f6416479190ad51f44ad93781e586cda8aaf4e69143365603d9f57a75a13a5645f37807b3353de3d28bd8abe05b5aea595f46f167695e5ac958a8749754596d9b6f6ad7a5f4b31e13eacc87bd65c8ca0d0eeaad50aec8d503ebb530f4bba156c56eace5427db6a94dbe22593d07d63c60d7a50e9536d8ae7b7d5d57832f7ad2c2b7a9511b04443b17b8cfbd2d25c4b29dba52d12bbccf9b63e8832c5ed9beead01c7d7fcefc76f619926d228f73d9ef95478ad3ee35db9e59d91e8f77dcf5aaaa1d5aead901fda1155bab755a1e4c865b2a6e31ae68b33b87696b974cbd55b8d7d3bd621959886ff4a237dd2ee5d4aa3c9f1d2bb11abdfd96f659a2a45695bcf26b57ab49699541c9559bfa5c7bf1851db7a6caaa27b2992a6f15ef8575e12d57a298fbb14d2c65c4b2cd4f158ad77d59a091ec5e1bd94228defe0acd2da4d50c82f79aded331bc123decb8c256fd2c0d6564437ac8f5b793))
(br 66
(pk 9 27 0x28a3752d7601aba59ea19c766ceb1e1f4be93e5f5d7655b364ee9637946ed48b2c7719fdef75222fab115d98cf0b403479640b4964a9bc592247f1a96fd531c9f1b22bd452b0c5f50c44e7661eb5b8d3b6f9ff3e824eb1e1f486357a2aef9046f2fccc5d9ea946ebf27d66eb3f965ba5d9139c53474d81ebad51ab1c17de929d9654b5299a373aecbbc59814e9ee399e0b1aa4b36a5854168896602b66cfaa0aa597875d19164f9dbbb69be923cc745a9e1e73b1506eb579db36f6fa4accb2a594ceb7231335b878acf7a9cd92f2aa5dd9766f31fa9c3f0d4d83bd259999de0ad369e6c958ae9644b75cf63e694b1a96c7437ab3abf8f554c8ae84aa44a1bde7f4cf340b7f9326627c7292755a3dd43ea3e96254ec3b68b251c9d49628764f3bdd416ccbef182a8f4963b7d9f5159bf85b8fc98f4e932c54969a3d0e075564cfe3dea47caa76e3223facc16956297d82e939278abcc5a6c8d2447e9b7314abd08dc656c981d9b9989d88d77db267273a9ced0ac2d27dbdd11553e1d191d99463d2aa6ec2f87d2f3bd33494ec0f66b213e7a720b3fa9b58b49d85a52a19de67d6d762dc6e0a1f6fac9ec8129780dd7e411504a66c36ce6f3)
(br 72
(br 124
(pk 7 20 0x3be96e535ac5820aeb4591b82c38a8a1a911e32b0548a668fdadd39d5369294b870fa3e74b20aab76547161d98950ef7e4150b14b11159211e2b4b29351fc2ab33deaaf1be523d91201896354cd8e56f4de0c94cfe0973d1673a66acdf8f1ec89734a92a45d92bd1e2559d1)
(br 166
(pk 9 29 0x2924aadf029f2a299afe1ba5d58c5a5124cc135b362b4cb32c9d2cca5558f88ed094f4ee8f0569d2cfa155ee79051d6d69a6652e3c0e1f6898b2a67951eec6792cca388afaad4b2971e999ff7133c9d3e8f26cf50520b95331aa5c82e5d49562b51d5aa46ac7ccbacfab528cffb9752eded6b053e90fa6079db8e7c8497607aa6cf164c56bb7a1cf492b0e44956c93e99f1805d97ffb3515f555c6c99ebe46a221d72b20559d2f0cbb71a4b1c337d0564dc4165fba8fa777cb260b63b882ab3d112fe966cd897d8f7f16449563d9fc11598f0d5e967767fcfaf9719bc3d07ca4faef0945dcbc3ad4ee0b09f01a3d4b2c9ec91ece26fa7e2c97c7c95dedf26d2233c756a771282d8ac7dd4c7eeeccbf1d71c11cb8a49bc3a4add8521ec4c985980d12a41c2b0fa5dc632091ec0ed364c82f950d8a52ef15)
(pk 8 34 0x1cf64c7b194a2feed9d3bafd9f4cd5d1946ee2c9f527d5896327d524240ed1ead94956ad6d31ec52db3676a66e27d14cfee904b7f1c638f7b2e964fe419eaf43ff5498f0d5ee591587a1da2a127c07bb56df3dd481de1aedd2a1ee987a61dc9a3cb3662c871e53bd59f47d2cca2ce3fd18b33e978ddea753a8f2a42a3e964288fbb228b3e457e38aeb56bf7b0c3ee3e0a096f82a4515b0f9e599ec0556a17f0397724e9d34788fbb2be31c77644bbc998e5203a3eec1ed24db0394dd8d726f411593df59aa1968f5191edcf31d488896a58d593778c9ac88a0b716b050e7f5d8b3521ed9ddb26718b3b64977b3c524b16424b341057e5b26f)))
(br 78
(br 124
(pk 8 24 0xcdbd4afc9c5cc736b564de93d1bb8d5a0a971ecc823cd1e8367c7b2082b75fc054155d9ab51ec563ebe1de2faf9fd8faede89cd943d3669b8ba8dc2bcd889fca51efe4cdf1997b2cc64828f64d1b84ef82c723fa3c7b639b66d1de579b105ffde19e627199fc85e720e2fbd267cc339333615091de15c3a588fa5d4604c931ac3b0344a66ed52e778f67ca25c593059f215ef49739866d0cbf8aec815a594b7794aaa2cd4df2fd789e7cecd1)
(br 123
(pk 7 28 0x194f4ae1f45a60ac77127c8cb5ccc67caab57d71f33d07d0fa14387e5e6ac437bcee46928b521f6a36e9bf1ec98a222dca7709e582af67d2ba9506c3054798e456e94d93738934416b141b26e28b0561b74a6fe26787ed8998655f32964ca72715b7c7b675e2c9c3f99ec77b1db6511f5337b6c77dd1b82586c9a3d66720b7615)
(br 143
(pk 6 18 0x33c9f86e5f13f555d1ab680a32f250350f97a90ef7ff157213ecf63fbc433988e4cdf07b32ce0c9ea2f9)
(br 115
(pk 8 30 0xd32967d2ac988806118f24f1ba3051580603771a67cc7982ac98e8fd1d6a3dfbcf92d6ccb7afab035160a8729b699e5273aad4781d8f8f62b49d3e29c9b4c53cc74622c9a4fc624e7b16c9c9aa22c326cbbda0dd1e9b4f22f9986030a4e5d1e6c15b666ccd91e2aaf69a7b98db1e4ba380dc146e312dcc587ed8442864695e692a161a4eadb593399d08f182bed96728d5edecdec0364db62b3fb0ca7062b29850ae8a55c6831aa7d9b0f84f157c82d6ae34cd1ef6c4a0abd64d5ea5ec9512f0eaf15ca27bb60a5749630d9e9fe1e25798222a73572ec15986e8e2a7d39e3581f294e7931253dc6c99a8ca2bed8a43ef364de81496e62037554cea30edf329b6a4e99b0c8f2339e6e967bc7becd58e8a7c6a58a7255ea8ded93e526794fc7)
(pk 8 25 0x159c6652c28a72a4919d194d4425aa4f962e6121185846a6cbfe2d16f67962e5519b670f23f9b4d82d4b051539aa9a84f725533fe43dbb665738af3619f55fdba738f491491286ff20a310d2e411ab26ad240d50a3d7d71b4d8f6a673ffe2b5f5f72787cc9c0d5673d79f2fee1e5f78c5615668fb1035a0dce8954fe739bee20568456653da6dc6072098a96b8dbfcf3649f29cc8c71521453623fdf47f0a308e88b793e491f934f91ecdaaa88fadab358929d)))))
(br 182
(pk 8 30 0x54c980c1b776f5be1d55bb7527cffa4d9b3e11d587dad1ec9d2d52c87532ccde2ceabaacb742fdd8e8de77ed05357d76457cf1be6b93f782359d509e4cbadd00d8e6db26ebcc4e62dd32ea4e4b24d99dd2ea1e018facd888a96db2531359dc54450646b29bdadd73dbdb269463d974701b896231bf4d81b22abf663a952dab6e82f79312dcf63a4e24f57787c35327b39a07f0c553d1132ee6d4b03847087ebef00cbeac1f1ec9297664f668aa01bd378f55a019d43e0a3da493e25b752a8f73c0e236dd90b75d6c93e22c312ce8f4d992aaccbb7549cdf279cb8c64ff83eedb87afac35897643d2d7c9deac76d67b25966d1)
(pk 8 28 0xd516a584b9b639c897b051ef8f511111a4e0b767a515695bb0553e72a596472bbb3191108e4cebc73dca64c0dc6fa25c3d6625719833c6dc3e561b1f44badb535a4f76110372cd50479704aacd82fc850d05589fca6da59937ac15b1f29e2b4fa4e5bb58a28911854651e65411152cf4b2b34a349e49d65b653963888654fafa85bee32ca96722293b05122ffc9e994eadb6193ec73d554ceec8b475567aa5bbcca1b6ccdd568927a3c123eba95f354fe31ea8faf4de70f01b8454b27d6ec47bcb282a59de7a5b553d82fb6dc6da96a66a163e54a93ead14741ef8c9e8f65947b27b23677d454bcd))))))
(br 98
(br 111
(br 139
(pk 9 23 0xd3a209def21ce92333d5c747c67bce95761a93a6a332fb643c9dd7541f31c739d394cb230ca476a875f09cdf11c138575d52887c6ff482f318e646bba11d8ab0281594adcdd2e2dbb57b1634285d241c3b4ea8bcaeec5614ee333b04b3293c7b20e1eec145796732b62badd31ac9d53be08ad55c6837584e8d39ce52758baad6c7050722dd6480eb2638e696ad5d6decf73a60cf791596875732827bb755f2bbc755257d047758f23f2647993a80e55eb949e5dc5a4bac93f4745fc75cae6e336ca3a6c73aee84b56b5b2c7bbdfbe3f83b2639f97a7a51f69b49c2a6d81e3eb1e841ac37e64392ce737c1d5a4efacc9a66e91391f1a39cb52277c0f62baaf8a8e1caef481f8c32d5e849df321e669393b7f138c1b9e4cdefc98e5ce8d3d844af90f93afab9b)
(br 143
(pk 6 23 0x2960702928be7d54667a4edd25bcf37e0c079710da63564cae32b9aacb7c80f5ae3517149)
(br 135
(pk 7 22 0x2b57d3f95cbbe321be3867f5d4e9ca6d0f9b7de1160c4373cdaad71e4ccae656a912dbbdf7c9cad62f073ae6c8f23def39332a19351b5f2a4fe3fe5a9d58dbd45ecb3936dd8d52a53ba27bab26e337f36dd5349)
(br 175
(pk 9 28 0x24e39dae32314979bf0e6d8d54e3e54a993d4c41ac7492696b1da6eb53a344b3aca745b2a520a0624604e25a348d6bb4736211ba7e439230557c9c739411b37ef1bc65d651d66b597d5066fa7de37bac8797db50e8b6527f10bf2ac32b92b66228ee64957108e8d5adcf71be4649ed336c1f4cebd9b64c3504c66c758e588b2a87256cfde325364f64cdbdf60c194257651969b53913ba390a8399724cb4192d25b9b73c5afc936a1aa8b656d2993d9353b75fc7cd54eca4d194cdb1be46c375a1c0e9dacc641f10df2e4dac3718862594a369c9e934423296e8c8e68b26b31c81b8dbc43f367d1b3672e2c994c393b5349ea732557c286554e28c5f5720d8a37f1bfb50dc7d2579a2403efa0dcc4472a83ea6575061bc47353a48a9d8749d3ef43ab88a7be762fe3b9e11635862fa949aa29dffa8d428f546a01a541f03f39681394eae6c2277d7d718af8e86e9291cf773c4507c43038d666c995ee7a6054194b2b6ee8ae6dee901e4e087e28d0675ab9060ea94af71bad1b0e925386b39fdce7a6739dd1bb)
(pk 7 23 0x1bf554dd2554f7ea9d8e7f4cce5de683047ad64c52a32a3fc8e7363b9f422b6ae08fe0e73da66cd4da832b435af8fec71f4c7678bd4e6341aba22a5c6a07a54a621b9e2beea3c3ea924e6e5a115cc7dd3)))))
(br 116
(pk 8 26 0x254cab333cd193d62939ce633bad542cd7ac5710ed8226c8f0bc357deed6664c4ef45753519240c8c7164c40ea31e851b260cda60f327d64ee86ec658ab38705dbe5ad311b350c38c5ae2d3289cb3cd13608e1e6673572572c2393565a80f7ddeb749ee7a3d16d36f6073567d2e4aaaf19fcab663d37474eda6e7a1d82072bdf1c7bda98a40f9699f3357f68ae848f2ba376a7af0230e327542aa0e875e47e4dbd98d2ab324cb35612b6f2fa5e0b7a3e8ece8b04c9ed15a9997d1ca39f1e90eec3b72552b207666de40d8cb37732e9c5e7dcc60757a8a4eb5923ba4cec2fc999351539285e2759)
(br 143
(pk 6 22 0x13a9ce44a25a76c9b1f02f122cf61d8cf9217f543d9b2ce29f46f37cb8c7ae7a4ec983beec551)
(br 115
(br 174
(pk 5 18 0x4ef7cc6e40efd07d9f3dcfe22da564fb8cd39721e4ea749)
(br 188
(pk 3 3 0x3363563bd)
(br 135
(pk 3 2 0xc7e547a0f)
(br 90
(pk 7 25 0xe79fdb417b4b456b352fd4ecd1ab542f474cdc607be5a744ca50b6cac942d5088fcef2b040b62ccaf6f2d2423e3540728d573cbedf32f466fb9a8a16f9be0efbafae34f9fff59a4a9968fd193bc75396332b525357068d7d3308ef477e81ec7cae3138885356e563b921dd4282af446a7c144d84e7a527b)
(br 83
(pk 5 17 0xcb2acfb89fd06dd10dcf27ce72e719fd8e227a0e3deb1ed980ee4a673dad3)
(br 136
(pk 8 27 0x13dfdcc1f751ab2ecd9f09d2ec7d8e2b22078f639bd3a78afb8d5a2fccd3baa2286e3563e0bdfbc0f25aa38be0fc69123d87d13b3e01f1b8e74bd2bbbb2a21b9e737eb1c7b63ee37bf690e0e6f9284a2aa3e874b933e79d3c4a1f53a72d5c2737d7d1a469f47bd5f741f10d7d04be910c1f12b9fc6c70e3e927ab8fabe83ecb10c151b2a39daa352ee7ab0ae0b55cc8a038ae8d03b2eab8ff53e0f7aba194708ba3231ef7eb2dba21d0ca2969d1baab1ee0e0faac88a273430f93627e763a558884f8606b1aac54abc4b3df6d0a1f4b6d9aabd2349445ba443112b11d0d5c07316a91cdfc0e7356cd81ec7609e88aac9)
(pk 8 33 0xdfdf5763a7612cb94a98a494dba0710dcf39ca6fe09be4f03c18473f88b8a1c83c375b69c44a74daa1dcf37dca9d1b662b81def67d96fd1a8474b53b3f9eb75cf07d8e21b6a56664689f87038a54ba494db447a956fa6f8504903a7d5c7d3f8a95be96b1c238a553149aa219cf5f5a9ce532e0b4db446b4ca32e1a89be9f490399666a72ff36d46badd41cc370fb4d93e998d49692daea6621f2a2a343e5115f2d3294595dd69db35d44323f445f8d73ce7bf92d6f82b1da6316cbafa23e5257f78f52e0f66ac3f8db968d582c77e9eb6a88882b7d3b07f993b95e302fa7ebb55f238caebeb8b1d5b5d59a5c72cdbd2bacba152a7c1f983e4a91497bc436e94db5a60f)))))))
(pk 9 33 0x7d1ed5f551a2d2bd20ec3b46ac4e72f27ad58956d2d550639ca68e6a1c777f651f3cc942cd9be909d593d16259fd1a876244b4e29e96cb27298db4bea336af8c19a7630947bac57de94f9b59a6371a9da6227f0b3a56acda4e3d8cd09faa4e1566d6a730a55f66cbcaec994be9773362cc7fb94e16ca0cb2659f35397b1268c7216f975250c74e5f059cba61c53f34ab05f71159331aab7dd2155abf8963a79cecea9f7a193296a5f7eacda2d82c482dd225a7af055d20cdfca5d5737999e632f305fd16fbb293ee3756182c4b43abf88e5f24f850cdfc9f2157a81f305b899a738199ef7b6aa9cb7faa2c144a53514ed949fc50234b1667bbb8664e75da24c437a52f36398b552be569c4b651f2f47477bd96af41e2b7dc477b529614bed13193e462b73557482d08ee4fc9)))))
(br 82
(pk 9 33 0x7c9e88accdec72d86f535e3a59066ecd0d03112cb1ce7af4d6cda97c414a72506f17d555d78898cf4b2b3618559b52c16a225258f91d50d7f588ae6e1e4fba8419d05598de1d916af710ec1574756631285d1ce303cbb21de332d9475b2b20f7914ee52095dd5c40c59b59a7caaa1f913f863ad0d6a7bfe58ec5509ce3ae2d12d39c79903104b3337360be4dbd0f4b182276ed2cb3af3648a75e327caf7f4a332e38569f03a5181b54ae74ca1688b14a1c0ce79f27a3cafa257ac983c5ae250fc94ba739f8793309c0dc01b9d6c89544450550904a5cc712dba940c5270ecde3d904aea71d661f358e74fa96f92bf879432db649e13a846f652973f6c13e6c5bc325919437b622a5a6b3bc4d9c8a51169658209d4bae3424eac9f63b9a062712cb2ea633d712b8882c159b1074b0ac8d65449f3d65d996c3bd6721d97a761de9)
(br 78
(pk 9 40 0x32e8d5116085a07cbecfbdec7dd74371ca5a89d1b997144521c54c6df6cb1c73097cf2b0d45a831b791873b6c70aa3723ee2ad7d1298d8b668b0aae3c6c703a2f2b2da31cf8c1e43886975681ed303b1acd1b1dd68b65b932fff106ad71b7d8e1e5bad375856a8c5266dd1288a07d5caeba213bde634fa3cc539a7bb398507d1cf3673cb5316d2bbc4530c51a6d832ab957ab0388795d61171c056addbad8ed9e332e2c6e8e14bb73299ca2dbec76cd68a69cbb6331d9e5553ee81fc8b552ae310c0f9475d5a2ded06dd050ab1d3e5dc79d17754e6bba22f2995ecf56a3c4648717ffe68303c6ac759a3c2aeb61b699e74c625395088a9cc8e674e7b2a77711bacd76adb24f88fc9f2ef1fdc61d4ffe8f939d9526bc2be6e331a54b571b1d0effe3503ce488244332e5be51ea7bb7a2edffcc6df4cc3e9d57e541863fd2b3d7f08afdcb5168a69c73fc9dec3490ebb94eca77a4b929d2c3bc747b0668739d25541299b3e3527d7d629ca5d0656f7d9b747d47886d37ca9c0ed9515923)
(br 84
(pk 8 35 0x3b9d420fa9d3bed1aa48e7f55319697c665cab3e654f8df598bd87942a5b0ece503a19d61c466c767c73668b61ab05429be4a75e330fff8771525435432451e20caae6c30394a4a7ce98dc744a5b1dcd9e0ed2ff49e45b693c950f73a51ccf715794d521be38884563bf86fab71af81dc799cce744cf6383edd10cfffaae96d7d755681e0cd9baa2f4aa5c1f20bdec710c0e22b3c7c4fc931d4c1503dfa5359b1fda17cea755f3f29cc3e8abf59f4793e96287944d8541525270312d98dfae6ec096bea2a7e4292d79dd976a12530dce73772d53e195794d0e1527fa825e5b32ed669697d5f543be529aab92bd3d1ef97a57ac8290756395f2895f1964f69c655f6081def4939db5d4e5437c9e9654ea5c6e46eb)
(br 72
(pk 8 25 0x5282f8cb57ae2cb250ee8626cac66efa92ecf4ef927d1e39c4e9b3f271739936cb1e847e894d5b2e66cd0a88fe6c895936d51bb65b3fbe71492f3882c5ec9b6d98df00d46efac7f22aa3293b692afa0bfee0e17ab03493b231fe6747719fb06e55c9bd09474a67fc64bb7b5a491de51599b43694e256cb6d3ba3c74e6afb303a89a51f42759166b2af25d5e937617ab1e93e854334df30ec2bdd9978b2d4347ec943093f7e42acd8dcdea593eeac3)
(br 90
(br 116
(pk 9 32 0x2b9fa827d082715728ea24f67d5d6382cffa3d7ddedfc925daba2c28c1987d55524aa3c89dea71c55f34573d29ab2647899e4cd9daf7a1eeca4db44452bbe295156b74c9b5c9fb6b04693540f5f4e3e78336d69b2632a1393bd66ad5315c6444a6a2722953a87f24a9a8ae524622998e9423a842a93b6dda9c9e8b04743293b55f7006ed3646d350a07d60b25474feda73be78844e4ed8d57673f282d0343ad876557cc936bbcee49294ddd938a863952ebcd33726acb310e4aaeacc232ae6a0dda6d67bebe94ab9ddc611ab045aaff22cd4b341c12d9ed1540f4cd7c0ef944955954e07599bfb3930aa46ae6a334a51f5407ad04b66ad1f5120460faa8f3501f8cb35612f6a54df40f264914c3c9cca01f5593123494fbb0957652eb33ce52d2b19059ddf25284685e8f47a3d00f2bbd6f6bfc52738ef8763af9aa12eb482d3719b25f63ec11f40ef93ba4fb473cf781d24d48cbefb82ceeac7b4e55c98ae88a559)
(pk 9 29 0xa214dd155116fabaad4b29f909cb24f9e96c7f254835ba74b8d4a1efb8ca6a24facd24daa3d652ff4df298ca893ee3d9369494d66955163016ab71497198c4adf27d8f16166a72929e2d5d5baea964e832f416e2522bdab34a943a22b4f945649e757e93d8aa247cbe0b137b29273bb84fa0dbee307c6a4381cda2fda92ceb9e5594649d2ab7c4b8e59bbb89de50f3e678a59d6dfd296b20e7d7587d4a4a6758e75b36d66d9f33cef2cb8a4ec93d427b9461bd2de68139ce06bd294511abf51e5f6f88a558a8dc5f107c6562581c56030aeaa8a8ecf895e3225533f1c67ecd084b27cc78a1ddf2dab9444e37cf7b125b4973cff577b598895e528a98acd92f9d2ad0ed1c7453d5525ffdc528d8d626cbee2d50d06c145b0d4ecfab28abbe4b622a4952a997f68b917db69646117a296ec5393))
(br 92
(pk 6 24 0xb35f2bab52a2b8f2e79be06073f53e40d6c379908cae4f8c9d29b621903ea0f86aa385731dd83ee7b0415d4574f81e84c57708d12753a77904ab93)
(br 48
(pk 8 29 0x34affeea63bb17ad45df32c82accea5e52a1b9ee3326cb0f659de0b2d4746598732ed4ed9a5431392cc3b0db799ffc28cacc59dd8a18662f3bd4cb5dc590e8f955d48f8c9659e7783b54de0b2ef14511bdb30e4fb74b252720b194f1384f37e359431d5b237e8f4b3bb17640d3d5af5b2522273c2f711edda1caf66ad05b26f47fd0ef2213ac9bc59aedb4432b9640f7ac9b9e635105e59b259ea2a9479dda7c7f046f49f13bf56c145b59d2cbbcd9966deea74945da189cc9f3aea5923e26c164f5d2bff90fed9e8958a33645d921cde1f71cb6465bd160ac9aa3258b23b)
(br 111
(pk 7 19 0x2517603d7fa8daf7ab7571d51d1be9474a23e55747cc430ba3ecb975d18955adece383a2c77ff27c6f410fa2d806d30f4192e8960a5f56e37ff520f7bb74643d99257dba938cfe933a594b592315482e8f364f)
(br 93
(pk 3 6 0xb292e64f5696d27)
(br 87
(pk 8 29 0x49095c77673b309c0e679de06c0c4db2cb256392c978aea0742c4ba9d68ab1ffd5df40e0a50ad60c81b4a40f9e7239d99bc53bf767786f5939cbb6312a5776f4b53bd2e72695cf27f10de6402d75bb561f16ac503c458703056fa49cee21bd8c658d6e79dea259e315946edc60797c0e40f9e40e66c328b8cf4f73fb0dc5bec73929ba3399915ac9d7decdec919dc72b3a58275b)
(br 101
(pk 4 9 0x39b69fd2aa24f2ca86e2b3)
(br 81
(pk 6 17 0x889f38e2dcf75bb233aacca43ecd903a59642977632ffe4f91f181b47c41460b5a9c564695b790c5de34ac69393effe0df035b52dd59b2505)
(br 69
(pk 5 12 0xb7b24adda0cc635230cf138d52ee96249bd6437b905)
(br 216
(pk 7 19 0x155b22f7ae315c13a37716dd82cef65929255a4e491a35db7cef81977ba7b7b237eecc74414378276cc905e32064ff517613c92f231c64b982ac83b9e324164d55cc252f0bd3ec36582964eaacaf66492cd2c25cd84fa848c65937361a5d176c6e2dd64c2708dcb7d55d492b65bc149b)
(pk 9 29 0x2cc0dbe1e8f3cc9ead2bb8ca25d964273bde94e4803eab68d4432b9ff56a55c6f5cf3e877bffa84e72550cc693b8cae952de35893cccf05b68860739caec998cb293e585ddaa5a13b8d3596d27635b2debf87ab2968cab1fadf0cc9006b221b75ef09c9e83781b1ac73965b49c2bb216606bb0aaa9de7f63596d2727ba3056dff7b1ad3ee32c85949f79bce425a1731cd6dd46fd90a7c4fe27eccef27aa84edf1963582ba942b67b7434aa96068fd717af78fa7eab8169de0f8d6ccfdd973d2a9393e27dffeec3e90d966ca78289f6359fd24c633d47f555b2ecefa592c0c8c38feaaad4e5e8e3bb19059cead6c9cc9598547acf3bd9640d3c81ab1eac96ca193ade2862f6e9db1946e634933c16778f78855a6db576834b41740d0380c7d56b8cacdf3f87dfdd933c433bcde1fd76cda9659514927c16e7ba92a784a926305afaeaa59672c14932736c5537ad85ecb2d87e064b)))))))))))))))))))
(br 174
(br 114
(br 140
(br 155
(pk 5 19 0x9fa6cb32dfd5d0347fa7d955a7a9b9dedacd6082d4e1d8bd9f)
(br 135
(pk 6 23 0xe915add7cb766997fb155af90b9ee33893abb60695ac63bb7f28be16fe759bb8c0e2f3d15ef594b0f22620cc1f7cfd8669c42dabb)
(pk 9 35 0x15c5777ea57886e2eca493cb78779a1ed7d741990d9521abe1bdbd65fca480c7ab3e5f5460ced4757ac60170d06695d910c39f22bbba578cb5e9759d6fc3fc341c7a770669574a6eb76d56364eea8c8b0b31ba5ea4bad7ed32f9a90d546f90a7d8fba1aa300d66334ffbe95cf8ee9e3b8beca76eb0ed7e92434288e5086fdbd2f2ddd5fe751bf5d6294db9ecfa54caa3698febe22b774b2ceab7126047a7f47ab03a7c27fa96f1e2bac48cbfb7b58cdd2211edffcf75ac9fdf6096c0e5737d2a045ee37d8d4e8ff4e09d9fedfc51fe23a6b38f596c5e0a30c3401c79d4c8d4e952889de9b9ea7df6db5474bac6b54757a4abdd5524155ae927fec2e5f6d6995dd91749bc7984be738865b87dd29f651d1ef9377b93b3d94664bd57f34a0b1fcc96e0e5b32ed00a79578df207886d5bb10d21cc6ca51d075f5d492d95d4f5526ef906274dd82c67f57a5dd4621af47f547b2e3479466fb55951beca1db8f658295552ddbeae8bd9f3a33bbe4c66959e465c6074a87677a7c9e28ef5fe756d1feeaca22f9b75da2e94667aac217b7aab2c3b492d83338e2c950b255fe7563038bcea868beec459f2b1d3521c14433096d5c95a7a1)))
(br 170
(br 136
(pk 8 24 0x5793e77886611101ebb43876e354abd4b5e589dcdc0f1f96f110a2f3fff1899d55688b8c9ea7c10bd6c60bfc937c2caa64ac5b177c7bda2d541ac42b702959266111da56d56fa3cab0dd174432660e4110afa569f27a9cbbe32d8c985b2aefb1a8141fa3c3a1766dcb6617d81e2b7f82d4c51c45b8eedb64f937630e7af771f6db031f93e60dcf9a70a73b136cb5d81ea1f526ee23f05a1aaa4dfac39d46b24a75b22d5bd)
(br 116
(pk 6 16 0x33ed9c3e21d9ce9bbac07aa9bffa9f10fc6495afc56fb2221c2d6ab6059dee2e3490ed6a873f66e352f1f7c4e9f6eb3f)
(br 111
(pk 7 17 0x86b1227daa965717f3bbb10d22f186aeca6da4f52c9d8bdb65844356d3b324ecc2bb170161acb2f17f5fd45dd57f8b6532c85cd4a5a3cae9adb67fa5266868bd9dc144f3f178b6dbd4cb35d3e482f6c627e28ff1ffc9bf2bf62fe2c4186a1dd60cca39b65bfd)
(br 98
(pk 3 3 0x1ce0a6121a43)
(br 152
(pk 3 3 0x3b93e27fe54b)
(br 106
(pk 8 22 0x16e5b85984b7bb12a176bceeb32dc28c22bb7eb05b9b88a593d886b3aa1ecb7d4a1983169e6c90d0b5183dbf885c6f79652e2291d6b2bf6a1c5e5695a58c34ed5eeb7a1142ed92deb9584f2229503905519a9ef6092a6ad775a96ff3acff2770d758f1b6f41659dd8174b296ee2f6c9a84bdbdc7a86ad87b5dcb96e9763e2f439466590bacf8bbb707111d6b6c1da57ad60ba75bd4b8f6bea1d76d95313dfe276a673a1db25b27dc66d9e8d49dbfd27a88f2ecd61b2bf605e960ad77d816fb868170dcc4a1c0c9dbbcc36d8ebfb73130a3dce7fabd51e68fbeacd11297ef352aaa1a52d556c174f495367c5e870bad6e36d749fd2aaa868516f4b411e852d2d3727aaa07d652df6ff3def9563ad6d3e3fc1617115d274bbb0cc20ab3d9052b0d46166a8d54b2199)
(pk 8 27 0x6c93ef90663bebd865ad2c4fe2a488a27facae2b3b8ae9f0a7bc4721a3566d467590d9bb0d2414eb335b10d9d9113ea8ca5d0c8608ab60cc159a5959a9622920f37be93dedaff13786b5c5f375782e888ca48283586caa973b1372fa70d506fd4d73adba9853ea2f8189f5df5809e7ad825b86b3e53cab0da4e2b7e9186f4bb956ca96596bb88ef69045a19d44ee213ce6331d6eeb770f3467174c381ba5241e47c924fbfc2bebaedd27fa960e6bbe45bd9109fee92ca97b425686daead77c97786225e8a51135e31f59656b05287038691f7b67a5493fcefcdfb3349bd7d514ef44396cef0d4bad6cf93c0f5bba888c816a614f5fe4b7076d25d2564f4a95fb546e93ad2d5ee7)))))))
(br 210
(br 158
(pk 6 15 0xeedf5df5a76af20db6fd08e01bf8cd32a67b6ff0f697f608aadfbd7388beff193d5dbed9aa7e935c5bea86b34f5fb270d4db3baba999e94037595ef4ff9b84f9d3abfd5)
(br 157
(pk 7 24 0x77f18c8762f4956ba9eaed4b459a9845da1af96cdbb34c235edeb4479f93c29aecd3ff9707f6ef59f0fecc654334b989ffa2ea2d2e7f83339c9e13a3edc4f22b36964346f6d8b7d75d96d9f5f4645e9ba0db27acb22d10f4b5783309cdb6c96c1445a9bf5fb107c62ffd3f6846db651eac86d5)
(br 165
(pk 8 35 0xe2456bf29da4e9b81a5ab9edd174451ec234efba989be1ad896593c174b1d40c427b8be51d59b6335b2bffa2871e570d23c7bcea06be7788dd822b4c8f326e222fdb9bcfd0289b3ff1bd26dcae5b114dd3ba13a93b49f98eac66573ff65a851753e08ac12dd0a1a5f7a2b4061d1fb1f7c803bb2da076ea1a9c9273bbfd3e950d0757d5e21884f7d3006ffc3a6f48e5a97d3e5bb9b4c42575788e5bc787ef45f6d95a41beffbf5caf0064db087e109d4b93cb6a705f4f927763d8756afa0feef7c5bea1137a4d5)
(pk 9 32 0xb316cb7bb2f80b77c6ae96fbe3dc8976972f38c93d70f722d72df8dfabba587f806928b1d6fdd96cbefd11626b4b711597522c9dbc8ba51750d7e99f99964d745d2f8937a381efd08e22f1a5c97b34f96ec2b594e220e4a9913e02d9c1ba5d4e953fc757d71d500f2739c1ac9f7192fae86ab99f051dc8ad6a8c4d97dbe35e76b257566d84522dcc5e5d88bf27fa57ed5e591959845a596cad2445fd96554f9b375278432ab34b36706e28f331074345be5fe08b17252a6fab0d3d74b3adf6aab67e57a1b1e0cfdb6441ab5cd6b3be7691d373a3a59f716a8c0f3fdef40c7dd0d375723d6cad0d3ad5ee3126354596c4503f7ddc2bdff1f42f4379c5f2a7869fe7fc0312613bee6d8bce72b1bc779a96a1903434fc26dffebabcb78f73d6b109f4a13637b9a9d5eb588af9dd2e0719d3))))
(br 190
(pk 9 26 0xee1975472adfba414f65637f5dfe5b2088bd1c9daa3aa37a6b5f44676a4ee8b54ea580dcb76bab54b058cbae297e7b2aca8b2d73a52ddc95d9030fcaff019f654794b3aabea5c65c67dca995fe6da1a0f3ee8459a7cad2492999b6611ab8c7b5952db2d711c2259964eeae96edc9f41ba5d6b190f86414e32ca5c160f95a7c1c31473726c4dc067f8ebaaec77577ea1147dfa54363c47b8ba49ebe9ff49dbe7f9d00347dbeba6e0fb3e2231449beeb8eaaa5406a7434ca8247b09d5dc86b6d2e67d54f7cc63ebeb7b41b135198555be6f35e8620ec875ff87fc788d089f326f9cc7406eb73d5bf93745958475f99749999b66aa8b2d959fcfb927dd39bc65d435d29baa35ff31cc4f9bea34df2803e67f67ccabaaa33f9596f4b7726ee71e653b8fa3a1fdbfc52c9e52d3341bafa93ac85f0dfb5f967165b12621aba11c3ef4616b86cc36dd5aebf6aaa153)
(br 90
(br 230
(pk 8 32 0xdedf22525d576f4705d05dae7e7fb9884775becda5f018034106f7a836d6d9f6b3613ecc9befb1dc5c1722d2b3fd96966d369169d3aca1a764f3fe6f1e2960a5fd77c93ebb1d29657d56fcf3ee55fa27845a65d67fed24ff5d82b6ad6aebabf482e7a9661184e85c17321aab530033f05d65a9df67cb6c340e4f8d5fa774a91166e35f54edec199ce999b65b5ac5c656e923524babd114a94cb3547a13d4d4edf56955527e84b7b758cca6cf4a44afcee11d96215545d6539cd9a1df3df35a9cef66bd1dcc4197686b53fe3fc1fde91d25e8ebe284fffbff44f9923cdeeb04f22ffeb347e0326ea17eac6691c1756e7b0fd1fcf2a885be5085d7ef46f6cb08f49f52cadaebf0b885d63d806db7f)
(br 240
(pk 8 31 0xfa5a187e6907d7d1ea1e999976864496e743bfb36d9436f280c9bfa38fa5e784db088b47a7dd2cb2ee6d09e537378a5fd964ffabaf4705418331136d0e7ff181f3d4cc5f0191ac5379422d6d8bf6e753a7fccba355606dafd0d4e01c7e9883572a1cfb50ed34a95991edf9be5f19fd5535c71a3d767e3af9753d23dce95fb7e958caaa9a84d70ae87be519a965b6f60cce700c74fa5308ca55941445a595511c058761baee7ad6a5b2c3b17f683bea22775394e35fb3e4f584d7531908e278f4fecdfa59d517)
(br 260
(pk 8 31 0xdf6f80dfcaed0c9ecd36cfc41322262ea84130f2b4aeefbfc7a663502e9f66d9bd1c6f1b623899ec97c6557f44fbe4b601b67ec552fb7dfafeb5b6bed66352d9d0ea9f7f4cdf68f03c8f0fb6850eaeefc7b240191089ef19fba67daaca8fefb531b68f088763fa823b77c2394c6429f5fb23e543d77cd05e9c715f195ad9f1171a663510fed2c2252c6555bef564569be4481cffa3deb687d96693fdf6530d4a1c366e36d97411cde29b6feb9e65cd14d9a7a8f56be5761be2ea6e1722d0ea1a9d9a4ff2d89309e40f29b35b5cf1bdf4a2f8df7e05d9f2081f0d1efdb4cfe01a7cbba7d7)
(pk 8 27 0x41ba768f2b3fba94be03f3b574be7386f9b8fe77fd03ea6eb1a61a07d585645a44d0c5d03e23916ff0e9dd9a7dad905bd8d4a587cbff6df6f6f78fd29046a449f8be3a45a1169bc27903e5b65d03eea3aa629990de238fffa1120fbf9f6f5176868659a849f37dfea862afb7b1bc65fadf32ed0c238d4884da8535bac6cd0dffd1c297b4423536c3e1fb2e9ff5744554db42952b08e7e97dfc7f08e32aa4fa54b27a5623ef2850450bf82efa387a1f5095904c2a7941bf2f3ca18fcdb0539c955fd30febefb3ecd4df7ded299be6475fa09e78ca5912cd3e3ad7d58f4a69db4c89435f7ae3f958d79e2b3ba974e19410ed517))))
(br 70
(pk 9 29 0x456dfb2ca2e847419fc7ffbe36f988b3546da246da0b99841169143f0df03669b633cc0ceecc3cc3cdf794e77e2df3720a9c11798c907988779b81b80c9b8dedf208c959be035527d4261739990350afdcc6f39c99c197754894d693985e94b61fb215096e6ab59155d41b3e1f7c6352287a452cd4d436f333f958f70733ec6b3d326d30ef87f9a119b6a5442df3edead632aa7f9dbcffcb199267dac976567daab99fa0ce79f5f88b5940ea8cfb9ba85b602290bd45d06b6d67fed5d2b3f9ff912836fddbc0d59f6ff31d41884a66da54df7f228accafc0eaaa8c5961019f6ee1146d85d08b0d6f9108b5f9e36dae833b38cb2a5aed54db1cc5b6fb8d7b799a9c99cdd271952cee0736dad0de6a1fd2ccbb087ede828ff2a3ab58c9ddcf1fe5cbbda4136c1f298ff25c627ff41f2a632970feec42f76dfb0ffa9f7be7a774dd5d3f9b6bfa59c7b21bd646d01a0dd2eac4fe984bad697b49f5f9b6aa1a6fe9a49dc3f3fead13e826d885fd42699bca5aaac96a774b9ff93e11c6a831ddb632a1b4d42ac01f3c8e9b)
(pk 9 26 0x4f086f7f119f76453ac9b08a06e8682c5bea0a1ed239ffb2b9884501aabf4db2c86f6539d0d1fa9e452f35acef08a449f5bcec71c539b6c93bfc23d460b97c6f08e35e789f2cbb91e6d8849e8682845aa115e94dd4d76f93b8fbb3fffb1e94c6dcd10cb61da4e5f00c9e2dc8bccff1d1b26aa7ae18abfd73bf31fb9e5b29bac793b49c5c4fd518a3a77a0c0e35d71bd54a7fa17fc6fdc53be1b330f67f8e93ea187b86a66d97e8456fa10acb3b1eefdd62a53f50f0ff9e5daf9cc2cdf5fd7463215ac0b3799a35b30dee7ab399cfcb24ade6200d3b3208e67d3b329987ebe7b95fbc65aee76325f05759767ffd3bdb30d08b4019bdb65691e42224ef9b7d9f1908dacffcdb3af7e94e2f7fb23c15f6da56ea5b6f8d4a6aa2b8baf6dfad93fe841f96aca22d6cf373f5c2eaa7da98759b662ba15befa13efe2d55912eea976ff1b657c63dacdd6df24fb247a989ffb13ef65433449f37bd76cf8529fad4bf94a8efc4ec8a7747d0c12607e7fa50dfe23e06e77845a01bcf288727177b4679e27a99277d806fd1713c49229fb2facdab76bb8cadf66bb6f339bb8856b13ecc5e3b6646a5939ca87bfda99f6db3b4b)))))))
(br 96
(br 118
(br 170
(pk 8 27 0x3da94de8ba11c174141bc8bd636e06f6ce774abc7a56fb965d414174238a9584df17b628a9d60d7adc6e62229bc4305d36ebd8d73b6a0abbc5784f207086a4ef7bf7cfd3702085ddef7ea337b3f9ebb874c55796cdecba08637ef911519363a5b99933308b83b175fe94a94bf4a22b148250f2fbef03b8d6ee62998251e6957e92af2a53b96e8217537112ddb63d495b9ddcc51e611d533b02eb4db989cc477b09e81c177ad1e5478a339c8f7fe3be6621b3e53b6c9d914592275e28a6cba3d5462a5d734a22da530780b772a05bb982074f86faf3acdfece30762c82cf81d0ecb109debb62b6efba85cfe533b96447f40a9de76cfa549e378fc5ebf05ce96cd4a5a8516eb2975229a8c4cdec92b276f3ba5cfe72b72bde95f596ef7fe99)
(br 210
(pk 7 25 0xfff69d8d422e98ff5d6b35d84fbcf8477e84bdef96a446177020e9a67ae457df304512f7a6df115794d581e115f4a3f97c44c2e60b5f7ea3f9934c1c75aa35749e8f0c669b82e9de3b92f611c0f7a3d11398bb7f2defbecd3c33edea9f5c65ff83b3b5d94c3afe3099112b69bf45c7a6fbfb9b8d24a75463effda6b5baa9c425617bd578e8c9dd8a975559)
(pk 9 32 0xf1d623b08d4be8f07d2a5303ff627c9b05d6c217a1d771e9f83fbb526bac844c8ac411bc23cf5c1445dd7f6f36b097c6408c1beb985fa0f885d56b039ee52323b240f84de9a7c3a2e732f9ae6f197ac50ca98d3232a2f9d45776f5a63dfb15a99be752a4f995a7ae7f7e8acc222d73f94519b62f5e1ed7828de173dcc27f05ceb15f695737717b0c275fa998b626dd5fa8f554927da6bf07c173f15a98a6a537af3ba545b159fbd04e9991452641bf5c89be20a7dfc191bc5f063a9222b2e65a81f45d291a9eeacdfb526dd65b9157eca11cdb34cd51740f3093b73233d709b6f6611165290720c1d9debbf5fc61293d8b2ee6b8b86fc59daf15990eefe579cdee7fd71140e329f0319af9b4ff541175c7f6bc7846a9ce6e771841f171902e9d1cf5ff4e7a65230accb89f04707f9ca86ad7530bf374abd17c2e6f9fc88ff5426c84e5f7578c94cb237e28a8228de59216ba3d334afde9b)))
(br 106
(br 115
(pk 9 22 0x148ff5e5794ab11f5e52db15f1d78869988abb79847b36d4715ca9b488d41ffcb91e623dfce87a7faf1b78661731a8f65221d9087ec46b37d47aa3f8f60a739d8fe1f2dbad3e7da9881a3d47209033bc2f6831a9074d2e20882a3d78153b6d986430a3b9e1b08af0badcfe2fdf67cbe8dd7e7fe22b987c619151ff7ae15c18adde5b70f2d48abc2e0868617eb929cc0b7694cb82fdad3751aaddcc14d717b3a4b843e34f9c6572a733ff115e8ed941b7cad424a88abe36cbed9cc6677807d362ecfbf94c8f29aa1b68f4fa6b546d91fd58863f8bf4c6a611ff7cc12bda551a843bed33d9b5494d47150bb7916d84f2af7bd3330a0c23545bfb3ec851e47943fb09e55444156a6127fac7a7f56759d39906f1e2221d306bf6a61271cec455e0953f432dafb54f6df1b75e13ca3c4a614edebecbf2ded3a51eb77253049d75c7ae75b5cdb29ab105d67456df47becbf4ac6b0530a76c129d46306849b8a9c88a537d85cd4a3b6a266a14ed1e46b7a2deb904c28dd5188959a8257a3da105523d6b9fd6e12abc54a60a4f98477644fca81)
(br 123
(pk 8 28 0x538f28628e0b07e859f5bf5438ea0ced95db5055de3dfbbe443df0877de8647a8eb5dfcd2a30a2fb081f32fe6a51ff85e6b1a6e8651cf6e65783f863fb9e986432142eda1da91fca6fbb99ede2f247bb695904ad8f4b805bd7bb1f67c82e34b85d5b8760712a162b536d14d79056e8dc2e6419ae9867b46e0cc1666299eabe842bfdfbe975ba3d42410510dfc7a7f291282b51ba94be9a85c15b64aabd843b2408c7c658a97714370ed240b6ac8b702cf7160702d65b52e8dd2415f3f6165f6175f25f629eb9b7b4182a489bfdb9b0cb2a792fa6b4182a49ed1ba3c241702ead9a6d1e287bf5e09039ff7a39abd31a6f73a0a07dccaf5fda3d1ec080f8aab4a3824055ec216c1743fb3ed4353d7)
(pk 9 31 0x6fc8647f0b824a60247e254f29ad828b286e5ebecaa9faf08f397df57a4129a5516069747352859f2f713eaa1456444fb6f69807cbead5adeeba616093e76da615d79aadc87e6f90967b62bec0d287850d5b7eb8d77b242b6fa57e52416a42e83e2195e7b4a9ff5ac6a613ddcc51d5f1e55c30f65612256bc5ec14b1f6e085fc0e2f608c8d412c31ed577c238df3ac28b76e072b47a7cc235352a5c082edfda7cadd4c560baabc629a2c2f25f62761564613dcfee2565785d4c412f16ec20bb2e29be7ec97e60ac5c1696c550333c228494dcdf651c3dc90f7f209e6be6b15edb162f2982a485c47d71fc352febe9859c51be43a814fd7a5c0ba82a8d35b9b4cb75307f1acf93dbaf3040c7ad7e2b5b9eee327dd57e51cd727e3d5e9573153e6a8d4a417d84f204b5baaabee4da8146d576e215274eb1cdebf8617d8b825cc4a194ae6819be2bae31afe6a32864a276f7a80ad757b4b9af036f661d36352982bcc65f61f0283eb26d3f94d8d6166bc924a90542fb57da5c4b2905f13e654d702abafcd)))
(br 98
(pk 8 28 0x4fc7bf4e4d3d7292a56288be42bb54eb55ac9f75136972a57ca4b2949dc44bc16951913eb230cfea3b69bc2f53ba81cfeae3fd50bd4c2f66d5ef47347a5cef4307d2a7f15f5abc7abe53553acde6d298541e6bac8ad4e6830c58282faa9f36d6e05fd297535289b3a355460b6689f22113786fc53d0214c25f3572d45407e35997b7dc8f73df1fc119703f994cf74d996bd8c4a7c943a3d392e6bb681e97b50a09f23cd2e8f299ebee528305953288d782b9b1c754b5d74b95b69ff3d2d63d06af6fccc4f81106ebea5cd39569b50d33e666c1e0fa0dd6ca521281228cf2a3b36af53a5d7cc51847057c83eeb611cd3baafd39f19869982a0d9a6952fae33c6a83630a55f4a9480abcf61ce9f4df467f556d34ebcfdca5202533ad844d9dbb)
(br 94
(br 115
(pk 8 25 0x2d9e88a3da540e3dc891f55b49762c38d5f7a19f33b1b75a2bd52862edbf66290adc8f61b6ab0470f625fb14a66e5d6e7df1df09d9efed84df21fec7aef4bb8db466f985d30f51f770f5d28cfeab72b039d3be7f02ee5e6a8cd7029f3ece4532379da57e4cb24aed4e68dca656e2d61a6b71ad525d5c4c67d87c9e15d909422fe5b2b71a2e81d2ba60a1c3eb94c2e86a1f08ca8f75e16ccaafaffa66d48a1e1f3ec247b267fa564be9b288a52be1afa6b6023d522115dd78327c44ae8d558530ec22ddb825d345d47f335c47f4df12b7b17b178cfb99ec5b505729c7f66f)
(pk 8 32 0x33f5c05de8700b4c57b46f2bbd4db1a97c757f4a8de5f71ef6e62bd7d92ba322e1eceaafe56e02e6352b94ccdef6337f20f9ed1ecb546d7d962a76837a0cc250b2be2d94e23794fd9c88816d37dcbc1ab7dcc7f56726f45b0d174ae69feaa9eb285df657813082ea760fb36ea9f2ba04afbf6fcdbd4a92adbb25309f7a537cb6ab094eaf4f729c1b9cc055cda444fe98ea7df6b0de82eb4ceed97f01ad91eb070e1c3eef4a67f051985c3f6582af6d3188a0dffda643ab3917adc2c6fabd77ead8da6f0761ecbf5d3b75590afa14796cae5f1ddfdea2c452afb1bdcc5e596bd397d0aed44ae369b5d2fb29d964d94fc9))
(br 86
(pk 9 26 0x45dcda544d6af0575c52828623dc5ecaefb0476be6ce8fe5392c11fc46a9aeab27952b4387704ee06bed558a311628c9defbb670f8893c55ea1a76eb297dc2c06e6828a1c9d5e7f5b0bfae5b55292b3bb36f4aceadcdb1aa493e0795dccfbd57e8757c1070c0f1a95ca674bf9e43b273d15a966bed9f0511ea22e94aac91d590f53e33675b4e94cf49f2a31734a2a54a5f117d82a6f0e8dea8d470e93f275c3bd492b2336864f859fa172f95d9f2949190ea9bedd5556a22590a77055de27d6c0b2a5e6cd08fbaf084add7693e9505c45fc152f1aaa9b74d8fe5674fb5706b5e294158aea3a4107c4530a98fd36c6b5e1bfecc222eb85e0fe6ccf855befd3083efbe61d369b5aea335b956be6b4a9fccd82d82956bc3136b3f0dca612bd1ef502ce395c3255862f9d565531c9b508a0fac665f0ba2ebd1c579b4cc4315e7c03f374205a4fe199bfb3ed5c22ca8753cd72b7f08a7f378aea61bd5daf299716dd4fd61bf9494c53fb045975f3a9fafecf16bae4a33db73661858a6f6f6b9eabc0b5f926185d9bb)
(br 136
(pk 8 34 0x47c9ceab8b318ac3ee34ec425767c7204a1e6c15824f2762a77a370e7694dd7e44a3f94e059b7a0a82895b28ded4d9e21ff360acf8095d3b3d80fc7c93647bd4741e41be405bdb3ec34589415be92cdf5aa8e35473b8f59dc9dc903dc699a4e0707ce5be8dd9f2b3d4aa7ceadac367ce465c6a75529fe8be44eb0b25c7fb71162b7cfd5f3a85be45fa7608e33092cbe07a76db547f07cae8f6f82c38ff9f23db5c6c105b3e226ff545d5627cae48adc8d48317dbe2e7f4900ab4ecf98f7a1d95bb)
(br 115
(pk 8 23 0x616f8e8ba7c1f03b4cfe725317c0453f5a3c62d07fedbefdd71fc2a6d5f2d82a576414bd67d80aba2596e876e14a17286049ef45f6959e427fb75575fad34d65b12d249b03ec3778fb215204e0f4ec1749e8f439a3307e3714cb622554fe7c49e4be7a4ba7f439f6db12cef7e9866667c23553b4a8475744b69bf64e296fab3ec9ac08849f2f9de7a5b0a95889a8d95b30c727f5b875b943e336c7589d59f79257b68cc56528ac5492fbb51f3f7e2393cc3ad45292804fe74be6f16cdb2995c13852fd81751367de7c8201953f8fe445b566d5f05cd)
(pk 9 35 0xcba9b62b176fc1bf122d5d8f3a6d98cc28ddfcfbca95edd64e6de315a9b047f927185667abd2573e5717ff4ea619fca673add166136ce815522d2a6a1d01fb14d2ad9722b959485404de1bcee723a4a0a3678ac8ac89b2017a56fbcd159642c2b293a8155478a4def4a1ec82802f4ad54c60fbabad24aef9ad20ce876dc0213fd8e56eeb951e9fcfbea287b25604ee952fa2dd6250cfc8eaa85da79b115b07aaf7f68b3f96c6f020672a00f51260b5f5c67295613dcfb2200dc081e8f1bd5d2707cbe00be5ea3cffb4cb24f67d6e8b114ab68deac159b1da73886f66a4ed351d5a973d39009859a974188b4c1f6da9c14b67d83e1de30e28ee71c6745c239f106742ea7492dab364acf46f5f286fb0b1cf1beb811c647b50dbee34bb3efd37e5409b69983e776c9e807ec32acbe1d592a914969802742e5f07d8292d367c45fc3debab748efd1281c6a7ac7cfe22f967d83ae61a4e4bab55b88bf4fe3faabf4078b4dd66f35cb672ea92169f))))))))
(br 72
(br 106
(br 124
(pk 9 29 0x2267c8a09018285dd67351f5def55292b5b414ac0b8c2d75d0e771508aa385d54fe02f7bade813cc40f8a50068328e5e098f36c12ebccc73b5a6624d239b6d773d64cac49ceb505a1c87176080496c2012c8ec25650bacfa89b619ae8f00dc5ae9114120124501f30247669b7d2948031737c2a2261c52b9895b5c3b61a8e36e29b7a1c4b618136c61ebcccf78850e3dad60fa3ca5c6010bebb9e07611bf66c51b8b40e0b4c51853b9643b25f9088af5ebc722a8aa1dec90423b9eb0416b7560252f15552ae647bf85c52775a80979d2afd7df328ed25a405520562a1c09580609547ca7bf3e02f6a4033ffbe0c59413de4586e622c9ef039eade96f961a5cd4a4114aeb1ef4db9e50f0bdd7815527bc1748b9e417f8034b3f88964f5d2d3617b61a87b9b9ecba73137debac240a0159165decaaf00d84412c94c15229e9487cca01819bfd25cf30a55c7543bbd9997d2b4cc5cc82f7a0760bad9f4a94d6aaa7f19585434cc00d86bf5dc66bab0942c2c885545f664d8a58aad059935cd4d70922c09b70c25770ec25399219226b89bf90ef3fdc6971ef5c0e1daa96503e66f)
(br 103
(pk 9 29 0x14b3a41ed63e2171a8525cc6a320c9d5337c644b7abf1fea82eef67c41628768f36da6355094c17921590adceaaa91db0d55e19cd4b093afecaf7d94b07f90ace665f74b2273590f455666d298d51bafcf44536dd6b37c9db719a4b8b44b6185d37a5964c204178733e32bf392959a1c827a3f9efbc1f1de660961a3c92c219f900efffb1ab7dcc16594f80ba59dc0d43816f5558a15bd0390675fc3b1fd3e10c72d78d406ccab24b353149e96735a374962905a60974bda227d813f8235d171e9fc610229597d85dde3f9653e4cea99045fd4b3d0776600ddefbe6d20a24eed8f412da0ad0d532e7c51dde0568549bf4b69808adda4444967558905a9622b6959e9b63f9828f91b755e8188882b8fec225fbfa4a476995a964995404d476c150353bb)
(br 166
(pk 9 25 0xd7150ed55c4ef77d2ff496b96467fc924de635b4910e99e466493b64bd943a5ecffed4a71693733c562c3b8a8947576d73ff28eee90a50d940ff6248a9a6d43abb2eed43bc31867fd984b765fc92fe96e91f78614c3e2d65258c311ffe7746e2f2fe06691d1cbb7e4b6505870bf71b7b5ac656e0d6ad3fb7c0fb08de4508bffc78474db45437fd81e5c2ddf61581a8e65d3ff00dbe97224c27d8c7c3b3ba54fe32a3b7d6b67d2eaa1391437b7ccba074dc3b0ad9e183e00613fd8df139d37fae71b6c13bfe9b3d869b8f153fb5d9f55663332e8769991f25f624fff619dd9e40ea38154780df63a1f1842a259fd54ffd033d91e25cb936779763ff9f64b767ff2f05d724e74b75937c758d60a774ba1c5ee4c3e23087bda9171acd9f6359dd3eb58a5afa034a9ddc6b5a5c23a699b3e0aac059532348387bd9854b207193ffd2cacdb5ade92e6bef82d3767c14db7f248967dbd08bfb8d2e15aa2cc8a6911460752c148de6e51c87a19fa508a060566f760ad2cac871de4ac90361a5cc26da1c8b7cfd947d7001ef9173cb3c599a5be4da6ec7c4a6d8559e5d2ef09)
(pk 9 25 0x52c7a1502a16996a257f054044209719bc3b29724fb53296ac0adcd993e042a0480dcf30a960feb852936599eac8a49525af1d2055e579bda60dfaf24fe3d2896953bbd27da4df01128335aa4eeb0ec06e9ad426157fc828fb091e817cabc2acf95a54a5bf8f4a99e2884026a2973c8256a66fe998a3db083e29f78e1ff6af0abad4326ec7a0480ca6173fc53fb084058a01b6dcf297481758281c6f62b3eaf4a94cdb3158542e78c32f7659c9285f6324ff18f7a7c02b2440189fa17f1d21d8977c759461295985111950bece9da00d652403c61edd9a94c963bcfb75afcc20749bb7c8fe9f1febca1e3108ef0a3a395911b700907be5dc5876872900c7447addc5f2b300d3efe21eec8a28f942f009d171e9a85e3a648765593a7ec7bc0911ec913ef90b94d0601bbe367d569b))))
(br 118
(pk 9 24 0x15e75bd4dc9f2cad582e932d54a93dc4b76d0bdeafd940185c454b905a60b568374a9ee22ee3aed3b9f69f7f94c4fbf9d7ae29b5d5d3dc424f984d73fc4566ba94d4b45888171b4d547775556512d9af42abf2b3fc926f763ad94c9ff147dcc22e539ad03af1fca78645d049147f413aed2494c1995bac831e715901d5e0465e3d22085ecbce2ead1832fe0b81772978a4599e729c985762f6b8dbe230c912dd62a1a6e978b7e02ee7df2958cc273fd7e09d317fae115fc127727d2404a617fd3a69b4d6a66ddf197db4ce996ff05accef669bf543aaf7d1a3713695196d659de22aa2a57a7caf7ac513eee3d590d47f877ed9fd730afcd19049f2c8f7b369801ebab19113fc91fe3b34c877a1dafcbc3abb491dfc6227fb5c3bf666ab026f01f3a423258287316ec27752fce85e52966efa6c54e7089bc9bf168033ff209b637e523c5fb93b93ebb7dcbf3aa5ecd4a9ac7fe3d936daea76dd2738ef946fd370326eef7df3)
(br 98
(br 111
(pk 7 29 0x3e54b755b8858a37b28bbe62f699fe37b7bd74188fe6b75f5ef35ebab5b8c6f5da0c0ed3497cb7b2b4f842b2556d6bfeabcaa642df9f152c14456530a0dfeedc697038d1cab15962156ad67e9901dc844c79978cdf34f92ebbaa7fa5ea55590a3a51b466be28df2d3dbbe7198548c2a666ce71146427e5f15394eff12dfa2f751bc08d337eaf3013154cb20735)
(pk 9 28 0x7f8d7bb09c4b0ec12dde507612cc4929aee45e39bb2799b67f48fe0ec17f85eee17f52cd961c22cb87cdfe775da0def108950ec4b8d2a7a5259553fb1477eb4e5302fbb128840e536d7559b92c93fa617b0ceefbc939b9c7a61f31e987cdd65a9a8475df72594db435731174c8f26d4e491d9978a61b7cee2515e4e7f9c90f7665d753d982ef99151dbe7fe7c5916488037beab6884c57a834cd4ff46599e99378a67a7f6d2ef7c7b3fd162a54f5382bab375e089f47766f0208fbb57b8aa55bb8cb26f53994bdae32830561057a70a964bb6bd9bdb3a7ee1d93ee215b96bb8d4b712ef05fe13977950eea659212b5ccdbd28ecacb052cbaa1c9f61e2f330dcee2d019b8d752dc4f49f49d96ea26cb5bb17a1cc7ddc0e5d8549e602af2ed4e02e7abdc5a25b09ce83f9))
(br 94
(pk 9 32 0x1769560bdbc16138736eb7876cb2cc0fbe21fb43b8d4b2c9253ec3052cf88ef945eea5d9dd544b0ec9ec215af57d43b8b5c52a0a4f965c7f655f9fbb141df76258337a227f0571a96592b4a8bc2f7fd3bf47f8a8ab24cf6f9d27f9765e35dec9727f1856465b34f84bc422aa998bd4b2ca864f9852bf215b9da2b24dd82be7a9d2fb66c44149f6d2b7565a4bb8777cb91d94b2a9fe489c7ff2575051aeff75e38a23766dd6ecb27ac51a5193c46677be61cf917a9656597543889de9c53fcbdb45b8a49dd970f98bb47fdbdbcac6adf7dc2ef6ca77fb89f7d49efdaf1cb9c33f6afbbe45ec12bce9b35f58a7f49aa7212ca9f3cc4f7c88b044202adfe6149ce7b414ab0efd619bda3c144a7fa547b66c51a82dcd5444fe5717d395e56b571126570a82a49ffa8ff53a1)
(br 78
(pk 7 25 0x1de395a65dd53daf3bc5de6f99942c64f6ed47df8d2cee63133259de4e3bdcd9b6d5532ca9dc9310104818b913e39d71d8db27fc9ccbc095085c9401a6600d5f347b4eff0575964e7)
(br 70
(pk 7 26 0x4fe27464e5ffc55f967acce2ee93b3c961e1db36d946b5e33fa0b7311fd25f99e94809cd84021227fd97659aa5dfff388356a7329858cf7ec9ccfe5b4e4896458888ae632df2cbe734de27c5456cda7752bc2876c5)
(br 116
(pk 9 26 0x4d62a9a92e888cb7c27de954b6904fb9dfef25cbdcc523d25cd094a509c17b733bd2f1742ccb94b08b0f161f271ac54d7e784984988bf959e8f4bca6c98a8492fb7f8e2d927f9b79049e81a37294f78a9c41a4cf9eae2cf89cb3cb15ffc2acd26c34d80dbefb29bf55facc527c17bd7734a965b73e60964a64f669ccbc763d37ccdda143a7925d627352af4949f0964e49ce99ae7609fb24e2554788ad49f1d7ff33d9e54ea136e86ff35cd4035eb5fecfdd3065fe7382b2542a603f760b2e6ddb120a313f54e3fd7ff12e9284a117f8662b14f3edf6273c99a40dff2a11b5387805deca76e1c873364f5b2cb527c5d2bf929582dce7dd0f4e00d9467bfd4e74dac15a8d5f692b201d252a227fcd716d3f4e53e3aee6b876f34a6fb6fc3a54094f95aed9f0337f906764e45a6b9fe3b23c054f26dbf41992c1554a95f137eeca14f1db7fa9df7f238d6ad72c95e6b2a0c65424f67dbe26df62cbb8eb4c6683a8474ff49d76cfe582507a71fdaedf65fd164eeab8227a9dfa36d4e47e4597c8eca5af)
(pk 9 31 0x8f82bc4035b4ea963fa7cf7a8f7a853db5c8f78cca16789e2f117d9c95db54bc119b7a56536b85dde3a854ee59423b13c7ddf6dbd4acba3b3c9ae9e32421cbd2b27c9e3d27cd54b05c9f3a9461eccb5e4a56bc66f2854dbc4e108aa74e5b60b45b7c272518277145d1cfbca2bc112cef62c6ecd2edae63659c4eb68f7ab7d8bcc9999f0b94905bee7a8610997df361383e1dabcfb3d996377c894c1f78771413277f9cc75b59f753528bc7b2cbe5dc14a75f6cef5d89b46ee21fd9f42a5b5c52b34a122ff699de45a0d19f5a1a1943be50ca89e3a64df56cb5e0a776288ae62f819b59f3fb5cb21d95a54274cc14ef4e1f24f32f51939290b8ed0942270eef95fb59aa71e929f34b0e4744a22ca935ea8dbe678093e06225fd9279924bc4f8ecca7a0912c9c25d77f964147f8ebb838f5ce018730803eb))))))))
(br 90
(br 136
(br 112
(pk 8 23 0x5d82a2e63129c8f6357d80906a61ffdd77d4026a75c55b916cdfbc0a33366a75fb9289f6b2ecde9b8ffb8b42a5f926ffc86b8203cea1f7bc4a64b3724780d3bd29cbefb43740d82636f6fb8cab4cf1d71ed307f43ff507c0f1fcdb5f7bcae3d8f0f7376e2b0200c78662b5ba987a9f2a1be2ee628347855efea6de7c7a2987c4aa7c0fec0edbab5f7757f49fd3eced85f69b453ebc7b28b2585d335aba9c8cbedb4930fb30f48566a3366c4404752a390cc213529b3e57aa753eeab9e570dbaa7dbd66f988f4c87dd5419db71ef65f19b76f8f74db2817237116d58182ee8dbecdb2d966601e1e112f8c87c5ad9b2b87adcaebb07c0e6a718db99fe8aa93ca2eb7cca198d5fbef09e7f751f81d379983e3798d2445f6f7e7c7aac65ab2a9f)
(pk 8 29 0xbad95b27e0aa790495c44656e0766d24742ecf984ff8c88b7c051e379f86f77318289525174bb110566c2fd6fe1bcfe7712a4a6b0fce5c5f6eb02a6d9fbec42be3de1763c126171a56ed1747f5987d9b7a6c8de0f98d0e720a25497c93308e3783e92278b9859b04bd4aa2ebadde50f2cb301078ae9ef68eb4307c7596aae303d4c27add2a353a02cacd8288b69e8eb3f9f83e35bb0773be867e03b275cd68bacb56336027df51bc9ff90b81f0b809f8289444b3aa93370f52aac048f9ce0b66cfe0a3abb12bac0fa716fbe2ef8c7768eff93fecf8ca494c2e22eb552669f054783eeaa7fd))
(br 116
(br 60
(pk 9 29 0x6ca78a4853cac1200c7fa7eb95c238ff8f759177e5befdd966e4ee2baccee4a2799110ee9e725207192b0ff640871d753196f94aece8a4035ba7c1e9a812b5b88ca9641b6034f00f5bf822d76dcf2b3f9b62fc5ccc9ac02ff0fcbb5fa922dfe5b491a8bf7fab96664e29f1fee45205e806547f9d299bfc659acd50b701bbd9e425f585edcf7bc22a4bb8f2edfe99ed08f7fdd9c93e13b64b28ba3251d9e5cf7bdaefb61958a5a184d6328ab6d97b58cc27909cadcf7bde954f217b0495c5204ff3de06e0081ff63fc0f7bd4c7fbd3eea9b4a52e220373c5621115f0db5f2997dfb17b04e61e1766b9879e94b2726d8895cee256da18f5fca1e35d4714bd09d97de29b19aa84a87112b02661fcf2541e6b84becafbe2b2c9fc2b01bd2b9937d95065651c6f80ca3eb964123d8036d9ae44ae00d7c07fd9f66dd0f4d89aea8654b6405afcc4f79b6bf0c51916bfc4db9ebf1951c0f2b2c97d96679a1c667ae2587632f60f2973c6a6fd997d926d0737ca6045777553deb23fd7caa9f19fd)
(br 204
(pk 8 27 0x3296f07ae6b911fcf6aafa36c2b1e128eb8c9f69bf554b222a46daaca8fe2f9fc7ebb27d1e52d9b76cdb9aeb25f41b9529eedec45c7b52a1fd7de8146529e3fd51feae4a95848d773909c67cebe08fe5b8701c73bd6bb64a3afd2a5652047f006f4a5b56622d73fcad9f2867e71ca12ac87e4d87efd738766c801ed5903cd90222ee3fc7e271edfe6ef94e0c8d627bd397a384741bad6018ff71c78030e1db1f3bb05facfef906ebe2bad6ad07366546fbd10b3e95b7598a64581562b55add48d9534912b2d065b0bd9d1138ca656cfb2c2f6074a8ad4e99a68ba51ca52aaa9f73cb26a6d0067fbd4de9c6f9bd817a4f9645956571116475f29bd3b4cfefd32010ef022113d47718db5b5259c18a77c3b6e096b95cfea761)
(pk 9 29 0x32c03112b2081e92e3a6b5109652e776c80fb5663a1496caeca3a591101826aa4e9b50f0ae21d37bd8ff20f87afd95e8e9e70f3269a3c01d5531d6b32bbd03cdfd761006224f15a96981eef11651cb6cc3f878ca87824cba3d9fe220403cafc3d274dccba00e3ccf2c21675787aed4824fffb10464c2fe49dc3e9c0e7136116d3c9643b1fa8e2584e032240f2b935810ed9249bd363200dd8409a44913fd8fcb3d669b47d0f87afcee7fe695452612a9f6a6ecaef4e3090e95bf6cdd714ab3ec895d5b9cef6c7b023ef5cc34e53aab35987b290563350c6423b64adc3c05ff9886a439b787964127d2b29475f9ce92e62523253d36aa5f0cbf95c07f409ea455a665d28a37eaff4d80657bf6df6cac33bcfedb1f6c549d5ae3196faa95706375f8d5b209f34a6ca23f656ae306659197b6946fb2b40ef4be939c674e47e08ff0e70f531e8f611c6a323a5304b6d565a18a70ff350efb12d87c3c0346ecb4f27387abeef1e86dbdb3287aebf39de8e0183c8de48e7c6ecabf4a3197da79ed91bb6c083bf5ceef9439077c7fcfb045f9749349cb8c6a6b96d0e573fd1653029bad66ced33eb2aa4f8f733fb33)))
(br 111
(br 118
(pk 7 19 0x747f6041f699ee1737d594e747ae07e1d24029e27cc2d36f8246404adfc17352fea822d8f556b9fe5245d7f0b8257e023dbd1fde5f85c6a03701552ca4a1ce79988300ce4eeabd47f563fa7da6591ab5e0605eecbf7f3194a48da1771f7aec826d81fd00a9e544ce96d753)
(br 112
(pk 8 25 0x14747baedff4edb3663493f6b4d7aebed7ce44f533efa9066a4fad63f95aada6c0f20ad60735cd45c0cdd40948beea29aeed2fa5f950bef7b8c0f02e13bedfabf5f834f94ad6355f5255ada53aa6b96ebe6ce53b63f9fb1f3975599c743cb3527ecb817b33dff36fb1fcace58fa2dc6d75d8b9a6f79aad6aa266be9f2aca9ef1031f8ad3c83ef6c87bb78b37b57255db290ba3df6077ceb3377e6d55eb4e15f552cbe7f017c93ebf37f36953ee9ca5feaa99)
(pk 8 28 0x65fceba1d25271298c0ead10bf8d7d31fcaeaeefba9bf4bbb35d5ad66fbf769c8a3a937e54b2aa3fa7c64f7b360a0447ce749ce51ed761177a6cb4abe8c4d9dd2ec500c9f651975552c9a8c2a62791e173df54a1adea5bfad636d59c96ea62783e6ada10f432bdf022f8a69ea4df292ce989f2b32d935cacd75f6501b8066107c2e2781fd704ad659396d016de24b60069eaf60f965b7ec7385cb32ddfca5582ec235299b4c8b60403c652fed54212ab08ca7c153faba5338e3c1202fb7df6402b3d405686fbf50559be4b2fb6bc9cfc5bbf524c606bf8d42e596d29bec73e074f272194fe869259719dc6a536c943fb20f500686176192c033f41e50d9e346325971958d4051f11fcb005647f546dbf939fa9f30cccbb05a7)))
(br 106
(br 181
(pk 8 25 0xb621d3f55b2027a5f03fb549ce09398fd82bd6938056dc675a7cbed5ea39c67adfc8a7a652cf9523d02250ab2b3cb3ee36cb4cd35f3dcea025b4fbfccf9e8335a9ce7ba1dbe417196c5c3fc0ca825da174a91166f5f2254f0f548f54b35011127d2aac0f85ed43ca3b2b9e092093e5f41bde0a69609d56d4b699588bf81507dbd9dd3375bd7d82b3e2210d520824a3a860293b4df2b202e9fe0fb3ea5f6aa0932a8e227bcff0259d0c7bc09ce9adcc764567aa2d3b69272cfaa835a0d6eeb2fa660f806fb05115b143d97f3ed5566ca4f25cd)
(br 191
(pk 9 30 0x2ec2f76ca9e3dcd5c56b3bbd1ea7c258167ce713f2a0a564dd77ae6b8519ca9602db8887b021733e4f80d539d2aef03eb27bc0352cff73c1f0bed2a84fd552c03bbf916e9fa612c9f286ebb70552cb2ca1d9dda6393bfe41ad5b369b07c9b16f0d751ddefb67cad2a7a8f01c098fa7edc2e4a9ff04146875b1fc07646927a55b265d05d69b47a1c424fbecc2e307c0ed30b805ea93680a3c12059e9dd66d901d6caebad3110ff7bcc22e5b36559b242b33498b4b05eecd87849b20445fc7adb94775b9a8ff5dd505c42cf9ddf6357196cbb02071152d23b9ed32b8704ee33d4b808f6d930b1f03b4c423543a917d3e016559ea2abd3f815a1943d7418fd297c14e700d94a1a8eb587aad4ecbac2b3fb5d1edbb28359ba5d45b6ba3c55f74ccedbec031152dd64f05728a3af82a4aff02bef1487da6d336910e9539d9f5510303bdadc42b32ca0c47defb3097c034cc4e164ffcbcfcd)
(pk 8 25 0x34b6453012d9a7a86a920e9700f18f71add842a4530117084036fb481b6c4f07e54da4409014f8bb7a970547b8ca53311aa3d01590db4f07cfff765bd703e136d2d904e0481d8cf346db29a426f6576075f45706fb1ec56a5c6591f256cfbec0e7fdb6e4f9b75cb74f4a87fa7d1e72eb00cb3546ab6ded3733c7b00c428b3dd8fa49974a1a7bed667cacea8a38a3a668f1a9b74300c81806eb07f2dd967b23eecda4fb2cf2e680ba59953734a2c81cd6d92a57c89f8b665b1834b778f7772cca6d5807ea27dbe9b5214d9b5cad65e9feeca53307d7d1295484614cd6b07d5a296d95bd15ba83eff16755c8feee599a8439f11718f46abb5ae960bdaeca3ebbde5de9b2aad95d67f64aaa595ba5afb45d7c6bdb8d47bd3)))
(pk 9 33 0x348ffca758de96f477dc12538543a2c3b36f10254d2a6dbb6b894fbcdceab3d923d6c53d9b65ae5317067f553a06cd7f812cc8f7fd51fe739de3fe9e54bf90ff1a82d9b52de83365a2d959a5b1dfae1db647f8f61d4b7549c1994b2929f32a0a5fef92daef6e7cd95322d66f9e3430f6cdaed949014f8d202b2cd6d5acc60b4cde85f563afec0a86cfac8d3c6010a34feb9e6100df8ae6e7b85da6571166c177f49d4b2dceb049a4aeb301618be0ffda4ef97ad30b8f768228f71bf4a404c6c5ea2be7b0df6e9053bcb293cdc4794bd3ad980b362252fedfad305734e235b6a2c6a07bec32041416eb50dc6fd3dda6172b88b367f52f7ca59f479afb7eb04156d2a3d048640a6ebf50dd6d30b82b2a5cf72bb362234bf9ce9571bf54be2396f928bf24ea7f59b7c4ae34a959ca4efd73dc5f29f21df67b8055c57f20ab315b6f53aa7805fcea2e4ae98be6a4f9b564cd92fdd977)))))
(br 106
(br 136
(pk 6 18 0x72d94aa862200ecd9aab3eb7557fafadf71958d422caa7c1687050fb4f01497fa1c576dd55ca4e0a0553d2aa4024b1dfb6ecda5e00a3dfc0354a6da74a8f0c1f)
(br 170
(pk 6 23 0xfb7f9049f7da2cada6dfe11d7f6e03716ff7030f6431ff5d7317bc4f151fe2e22176f49f47ad7be6959b0cb2935414aa1aef6a41ab052acf88445b56b39115377fb6c27914967b6e7)
(br 176
(pk 5 19 0x24e46f248ac56f9dc15763f4b036184b685d956b4ddc3ca41f)
(br 68
(pk 6 21 0x1b6063fc5d28d63320912530481fe1e2fe980dc5417c332ea377a38be092b36d2c82951aa3729bd1cffef0bf03018f78db5f6f8aaaaccfed732ebd1d958665ef35cd33)
(pk 9 32 0x446b89e3fc4637e6f79fc08f33fc6e4f61bee776794e0625ec7f9ec3fd8af4fe5305d699dd1efa311a1943cd092fd485d943d8cf34845d363db30f00c7f84f7ecbcc8ff472fd43c2f6dacfb6ce6b207d432f1aebef4ad90063fefd24cba00c0dde8e65ed359036de686f91734db46e3d94da7ef143dfc01f35f9e95ef299d0452fa97cc437bc9e976c8f635493207abe7fe69dd6e9215e69917b17eec446a3ad3525dbe5c3def6bb7c01e68b99a7a3fecdcea8f471936d1b9dca69e11798f791734245401afc4413d1653818edfdd2739df2730a12e1e456694b292ce71fa6db3519e95e8e9ac7b29115dfd28c5a091514a939a95942e5d1c0b547bdfe970018aaf8bc5288a3adb34d87ceeb56cba36186d84f31054c8e62bc3c3fd660919151d4a8bb6c93e00dee9b5af980ddef05f0cb20bdd52919ea66a0257e5f67f9bde49cbf15df13d4b8782a3ae63a304bfdc3c8a3991fa312799a89ee794a60494992a329696cdb8e6327259b2e7034716fa37f84bdb4a312c22dfb2a865303094872f0ed24fa3a5ad48bd905653de0f8bd8f4aa528ded9ce746e6265ed0361e6e79)))))
(br 124
(pk 7 28 0x7f8ae2a3df2b8ad9efd72ff4a3136f6ca58a9761401e502a957cb174da519643e00dfb866baed9f051103d86136031145e0fd39f20fb3ee708f7fe6dfa0fd0efc22d8aff39efdf2a7252662f62bfd9c64e69e617f594bde9209)
(br 210
(pk 7 25 0x2373a39b88a0ceda3d54be457f9ce7784599815e66a526c779381ea18ff027d294e2e1de4e1de6eff1fa5299f4a3fc08efa6dd1461727a9ce704aff3b94c7ffc8bd4b2cb4da9d2774607a87f646f03069fb279de3553b7ce7b7eb13ce8c2a3dbde0a2fa109b3afd)
(br 118
(pk 7 18 0x975bc95db4f9b145bf3e21d32037516826f98ebf54eee3dad4154cdcdde16fd729657188506b5628c93e6b97ca54b53aab99d296f5fe1ff51fd9ce0529d22b87804c90317b46e26d94e7eb088e8d43b71c3)
(br 94
(pk 8 29 0x142775bad59b2dfde99a3ddd1ba0c9e527cfd82b42113d4f8ffa617099d0bf9e811e9ddbe1701fb8177b4e73fd054e34354a1531ea854bda66c9f52d54a19529f19f2e67ab3397d85d4b5f1be02d1acf5dfe3bac8574213dfe939b7dce5ae0a4915d929dce058ef66a16c97f9b23e93bac19aa85452d9066532de0685d6afb7e8c5aeb5392c6ff153b3d0e4f9644d8293f14d9c308a1ffcd9f19b7f8a82a4529254096e430b98b54a6e5efbb)
(pk 9 32 0xa1cb49eddf71971054ee7a0f896176b84fbb9aa4a79ef01fb7cdbbc5e2f9dff41750f1d6d9ef1d99be62baa9485cdb7ea4f3115736337ae228f9bf4e42718b787892ab9b15d9fe6322bd089e2e2f7eccc3a02c7ad59f39e66be52c800dffcd6b2c93e44e6645d9daa1d925dfc8777f8e9794c6b82a96e56b49136ca6b8ff34dc7f3291fea94db4e9c4a59ebfddc34dc59d129c9c6962265bb497c89b056dcb052c07cc45ff662a389c729d2994bdecf50692774f16e57c4422533dfecab523ef7886710f9c74f5d6b1fc1c4f8332e7c44737faa33e547fb30df15f367dfc0e357fbb9cc2c0ef995ad6075559b90dfe6d762b8c4b557f99ef969bde0fed1be8f7fbe58a777a52cc8d33b273602bfb9efc5db360f964c66feb9d058894a4bf70c7f80acd9b6062f713a114577d51bdb39c440847dedafb6bf554b27a7382d6b19010529136c317d38b7cd93c3a3cda5799b7f63377ea7279ce9269b0bf76fd7f551c815adb42e531fe640d7138b9ce997f63da149c55bf2f70feb))))))))))
(br 114
(br 153
(br 135
(br 166
(pk 8 29 0xb517c8ac4ff40d1eeebf7a5aa091aedb127185843c1a5611b708d980bb7018ee9e2dd7e1a5b851e93c04fc095b11ebf3fe228247d3b76e74225602ddf93e444035f40d050067ed35f9a6be3a972f2dd3717e1abf27dd8bb2dadd863f3b82a1a819146a764f7df293b1e992b8ae454ba5abb2dfe7ec8189dc0c09c323c79fb2dc1e1a8f6ae6116ff60a7d23ea3569668f565d88b5705d2781ebb5996d8f824c2f40802f6c40282052d7f63e9596fe45bfd80c1e47d04afccc0fa44fff2627ecbe679f31e0bdf)
(pk 8 25 0x3df6e195f1ab0d6b2a54d62f115d89b57c37ed371ff4c7d748be7aef3ed3348e078faf78065308e41ca7de7c34fdb282e806f790d34f7b5f12c6977a3c12e920ee83bf757c4b7c8247b61ab5d29b8fc7d16e3eba6ea76fb4dd1ec22bbef2babf668fcff759b6f4f7b090d413ec255a1ddf79ac6bb748138c3f04b2acd16bf7aad2b4b9a5a6533ec7e7d8fd2e11774161a6eb37947d086eefde7c0bb1e01aa3999f6c2f7a6e413fa79f26688bbbacb60a2f298f63e8863f099c355c0b4c3362f69914c9b6cde91fe6e0856e659e5950402ac9f6209308b9a049e219b68356a5a1fadd582c6699217d8d5977c7bcd3bbdd178faad5acb7536f8f7ef8137ec4c221b0664034147db747be406ba5d80b19d))
(br 139
(br 166
(pk 8 20 0x360afacf8be225f80c28478c6a0509013a7769acc215b4c89859f45d5fcec22ae0278c1e1de970ab112e76dc5fe32de5aadaa0fc0607b3e320b05d2088a7abe8d5c6b199807a5f28165661554cc6abe80e88a376aea2d2d2da6b209e8cac55abe9ec3291f7c9d8fa01827ec079a68220e7c6f7c7331f4c26982c89774728e8bafb03e3c2249883be24703c2a765de98f60ccfe2ddf4e8ca3371cb882193dab81)
(pk 8 35 0x19b47a4e69713096dc637c66ba22a3c14d22b01577581e3ac0b0c34b79986186dd804f60490c3d8757d623e81e4de89845f985f2be1d71811167d5c022256b7338aaf50f56a1d9f4b51a939847ea29b8f6b117876f94ccb607d085b9b97e1a00d7a662f0ec0215a4a25dab90c02b133d1e5f02d0a89143fdd83fbb67d6286afabc3b2d82e51126faa014aee30354456e56091f55e01e19457621aab47365b0501112a99d31c604be01226174b28219ed9424edc5fa100c4526f3303c6f1a74eab6c758776ed31ec6412cfad69696f2ebe88b7c14db71fd86d97ebd86f43fab190b6055edd60791eae3d9fffec4386805be7a01b295c4347a84bedb2c7a47f0921aa3a6161dc5f561f4867a5715fd8c5bb66ce954268b8cd3552dabae38f191135))
(br 123
(pk 8 24 0x6ffd9fecfb283366b752eae9f79b5ba882b99047f014dca1add04b101e92bf2883862b904049e146f85e6434845773998865bfd9ba02019059f41ab4d4c8fe3fd33ba851a37886cd7d9123f208247d6fdba8ab5cd1e7a9b8335f1be4f4bfdb4ecc3fc65d3bf67f67c42cd5750ead017deec5b91f8f3d01647fb1071e1233c66fa57b366d8d5957d410fe399b6cd7fe98f3ff65018dfb75f4863fa98bfa6087625f798c99bef13eecae737fb7c095ebb4346a7abeb04b7b321bcc668ab)
(br 163
(pk 7 29 0xd1b8c37e47d30cccff56afdd6279fabaa1bb5acb6771bc68f7ca36266caf5e21a5ea22196d62df3b8ac2d7ce32faed44161201223e7376e28e69855a02ca3793eccaf284ebfbbb1be9c2bdd9dc4449aba0b6534acf74df669a595063ea9d6e57115097dfc03c89de5dfd86a0422fe774596d63ccb157bdedd03d0d0870cfe02218f65f53b999)
(br 181
(pk 5 14 0x8277048de3a832fa8842e70d2869c3afecd947346a0b)
(br 170
(pk 6 17 0xa23a0b4b888d421fb013f669b5f4ae15bdf323fc67f06affe897e4457efbb077360b5a51710bcea4763106d61aa987e2139a0ad52e350588ef8de61)
(pk 9 25 0x65d17d43f99f718cd3721a2ffc8167f440d6bea1a3dbe5fc276afcc131608520d943ecec46fc3a2bd10fe5bd63fcbe66e675a10be416470e8479e98cf1974ea9807ccc7b85111f9decf92d213773691ca6eb1f6ba57457ca82650bf94820b117fafa3d81ea766984a7ef0e8690a1fb0dcfe4df8734e1a2f66ca754f9772083f13d54eafafe868333e47fcce72d08ae65f818be4153add9a9bafa96d7c795e6f1fd274dd94be00f99ff4235167cfec6f8defe4231241da9835ee30bf5ff7f27dfdc2f1d9b7a2c9e871087e9bb05166defbb348d6aaae8d4421da1f36ca67d12fc14882c6550a87afb548222bfd3fecbe1e4db47be41440c157c7e033eee212051ff94890798bfef39904af0d3ee6b17e8621a470e3f7cf4c1d0bfd28d7fa77951e47df2fb4d68713efd8d6b55f208250e8f3ff7d8869ace7f2cd5380cca5e05d8687fa7444355729ff87e12d30534a47d1ebeb888f591eb74b95d4eed589699ec1e647bfab535a8662e9abdf29b93d4eeb07b4b799fdd70d48e05acb44fb5363)))))))
(br 135
(br 165
(br 166
(pk 8 25 0x9ef52e54a96adc0ead00db46d568b9d14ef482ae8879eea1e9771b7cc9c567ae07a46fdae115ff1d0347e6fc399743e170110f36cfa0caddb5c64f0fb4822c341f13601df731059aea95760188e988adcffafaad1f9043e44a2e96cdb10f3d28e955ec037195cd3031e6b8fa570b809ce7b2cdf20fab28e0f2650f824c064787c7b2477fcf4fa3feae1db118ecc3edb8741ce28f32387b9893751c03434827fccb8d9e7f5a6be5b8176ff101e3008fad2d32a5038d2adf205a03bd2bb31c5e808eb18740234bd7cf11f95dd805a651c91d0ddc6970f3bd97cae8ba019909)
(br 111
(pk 8 33 0x1a4828fb72d806ca63f239ff5f52e7b8b7b4ae17039bff230f198c718869d813db9e5bab23e0c02e7d7b38f742081e62008badc4369b9e58eefbce36d2bb4dcf968e930dbba8050543dcf656e9bef9172762181dcfae96edf9698f2c24d1e7fc0d6d31aecb769027742e57575cf0f82ebb3fc6d9841ff40680ddd0314b5fe9545a4172e83e7539f94b6c6fb829d5db2b6f9fbf23f10dddcd96e04c86dea3f6fb8d0d76694a300c1ac0ed334d3ce39b3fe5613eedb636fee37f363e95efcdf6df9598d3698f2d469ae8f6ad2b1fbe482e91f4c8ca647b0b912d3fd5f09331f71dbb6b9e9681cb663d7)
(pk 9 27 0x7bf9035f726ffa07eba2282ced96d0e47abc2dcdd041626ec7c56acd16d5c77abb6e5bbf47b22802b622df2bb078661bb626ec6f7a8b63d97c1f419de222bcb51efd1f263619dfd6bd6afbbae9ccdbf18c291eb53bc63574096eed93b7bd4b57e618861f00e695e03ba3d844c61691fbed22bbbaad30904ed83cfeabcacf5f76fe515aa7435bd907f22fb75f2af39cd18934dedcc96aed8d19bb6ecf8930b809eead03a5ac238fe77cb639e5716cf66166bf40141b1e19131104af6e655e449faf90127ade6ecf8677c199ba353b2bc785fab2c11b717ff41f4b4f771ab40e196103eff813867ee536c339a013d912177a0b8bf1e7acfb748d6addd773701c7a2e8189fe0f9b79db3d75b989a5a675a5e1a21bee3d9f256cdc3ebd43aa33fc69eb0204f6e825babb620523ce757a76aed0c031d28f6c373f343eb37a59469a08a1e693e3dd40141c3009db6bb48126187c861147dd96e627a8f624ceaff9ae9eb35dcdd977c089d3b736c49913fe3d6b90d9a6127cb45b111cfeda2eb4c0358ba422b6d9430f4311ebfccddf3df7643736114f6d737cf59f136f798466dd7c5606be4b3daae985cf01173f)))
(br 186
(br 155
(pk 7 24 0x1de99a093edcd2226d074340b2ec108b5b67e571a4bcfb03a6ecb67cffacc0b35175f8b72d9ff60acdf74385cfc6a92cb17aff28db20becd1ba4bf71b70395c2e353a36fbd5d0381a0a920b3ddd1377c9a516bfb7497f91f4efd103df056281ab505ab4dd8687d9bb8c3f0bf8bf489037a40dff0793523ed67103d5c26ca38480f6dcf24bacd6b3fe936ed3e625edda7cf)
(br 111
(pk 5 19 0x75b1bab2c97b725f7cdf177c9f766109797e738bbbdad3278d5facd824ae83)
(br 143
(pk 7 27 0x447e0741bf5beb71091269111aa9de8f7775759f3feb11900d1efd6fd7822b484b8c21478cab73df2578d2a382774078795acad1740701b7c2f26cff7c8247aee3f47f3046bcd222b9b2a09be3f6875f37045e8ca0d968b03ead7e3bf331b9e7d368da45062132e7e28837117b9bb8c92dae8648a24d374b8067fc42e7b8c7d67dbe3bab1157)
(pk 9 33 0xa38a38247e5be65701f296653838b91f0d1a807d59f5d6d22db9df4af3dadc51d5e2295c7d0780e43108697890d2f5d933cd348cf07cfc0fd0f0427e22ea51e48a3bfc22c7fd8c64f599dc4d886f7a6ebf3ee3f14bf59b8a6640e1a8f109d60ae27e58fc8cb0d0545acd7eb166be6bcc7cbb0b45e29d6fba1af4ad2c61b4e32edb822817a41765dec67d69f8424596bb3181d1e07e6f6843cf337a67fce5d91d93122cafb8d55d435e8ec7d17421e456d5f451c1c820acf882e75a0971a0cae3db9e216980611cdadcc86331faea1b9db26f9314edf94459e4ca65ec7b32eb4d88cc1ad4375afc0f0f9b6611aabd887bde44ad68f0bab56e214188a21b8d5ffa077e5d322b914193c5fbbd985cbf57b495f1e19218c55f58d8f915b5eb9ed30f47904abd9b2095d9f419ffe301f3681f0d32b720bf5cf69fbc076d5b95dd3f6732bafa9767def749ff34b2e857349058d2ed37e93d1e4228e5757c9dd))))
(br 183
(br 101
(pk 6 21 0x7dfd81e27d992b9d39b0ccdc3efbcfbca337ba1f398860ffe8a381f2bf38f013ccae3503ac4c21d1d620f56bde4457af01f3fff6ad308bbd0541867e5a63adf)
(br 111
(pk 7 27 0xdabb5b916c2e7ad66d6792ff631ac82d86a8fc5ffdbdbaced9659b490569b9e7fffb35d9e96a0c4206984bc28ff6dadf5314cd373cc202832f0bfe92e5fa99a81154dbdaba8f126c158eea5a8310bf5be29bed6ab773d3309db3197f7602ad2ca790d66dcc7d3b6fb14eddfa83325d8395d6d06b2b9db3fe3eb7d1efb58ae941993c0433a6e6831781fa8db1a8cab)
(pk 9 29 0x751705de9c4f4c37575be54e0aa1e6317b37ec2ebb2282e0e195602fc477e553ba98666bf50f3532ed7bcdb3747994eb9b5714d043fc64c2c52b8db8b1e47fe81e66d3111471105078d879fec7d2e57c4fb32fd4787c229fa4d808881ecd5da9d2d3ee6319c5179a349608480587b869fef72096f956b4b96b0b58236f7dc440fbd2f2d60449f15692f1fafccbf6d7311ec9e096ebabd5ad2d4b945a659f13d4cfb8335f4d4e6e839c558f489f7012f00fbc14e7b499dfc3407a3e61abf28fa37be682208245ee6c2d2655ac5af8add4e8f2be6f973d5a633efb4b796805066419e2cf8d5f78a65f786584ff03ac96b191264cf6bde19214b506bb0ca9ef8d25310dd3029f25fcc534f1af135f36ea96aecd7832c8dfd341965035df59ae022e6bf3ce24414fe7888ed36839cf6103cfd85d06cf8faf7885cf29e514d589d98666eb0bdcc3ef7bd3ad1eb72c8e3b7e40b5b8567cfb5341993f)))
(pk 9 30 0x7c6961be5629381a349f94f37da4dd2d1ff503f5ec2fe921ab7ca6fdd96ed3091a4d73f3fcc6b15d8cba5949efdfb8d427b3c6423be8df715ff6831f9feaf6924f8f74a6ebf7e88bd15ef55cca7fc0f3fc645eea1f8b886617ea6eee1f1903f06af6decff88bd1c239ffabafd00dd4ae928e02219b61f9f6d2cfa5d6b094dcfb5703f988421ec4ffb58bd016bee8457edd04aedbd8f6fd5f4a39bb334bad6f95bb4c3db33bfd9b4c806df0c81e60173108066faddcdd4fd76cdbf421b585d24ff88a0dba353ba09f2008f62100cef059b8793244ba5cf04886831ab75fa2217653b95dafef1ff39ed560c642d77caecbbb7da5bf516d593dfacd8d4ae093a36f503eae929bbde0aae806413fee79d4086795fafc804848f563bfeb3e3d22d700d69dd36fdcea771e990cfc95beefd11e6369dedcf75adf2d7419d59e7477735f88b280843cba599fbeecfb5cd47d994193daec7d9f59a2ccb77df59))))
(br 177
(br 117
(pk 8 26 0x10e11ec4c35edd85c05f766da657f67a02cb00d06561d977ae5d82c04acbcbb65f583b5782f3643c593cffa21878d895acf7658880a86a84b7e687687aa3d4bbf97f12d86be59bbf0d2228b279fe5693afd2f77cc5715eacf75ac8930b37e5f6e6c303cffbb806fcaeecc0aeffd5e8bdcdf602cdacce3dab7322b057877dcbf5cde0f7fb6f6eed710be55a22868c90477750cb3c0356aa7e8119fcc9bbfdf762564775d9fc96ebbde9b85)
(br 90
(br 198
(pk 9 27 0x7e1fa1b7663658b7c48b77f869d49287e42b7f69a3dba65a13182a49be04b61df50176bb8836f7764b4af6afa83b21076ed97d3dab4c615f567f8c7567fcb06886daeaf8fe5fb706888b750b741fd92fbac7b66c442ff5a269611ef0edbb4db42e8fea63006a9765fcd29ba4acd8222b596ff445acc3b1dbcd44f3f019ddfa02b5876519b8d250d2b8d47556b33ddffe88a3d4ef963fd891eb6757dd8cd98760858ac166f23d9b2b82d4419a1d9f0b8b67b608d4c851c0403a200ccdef434a1afb8cb3df3082dbb360f8074ce36d889d404159b112b699b79f7e96d3e1bc027ee9652bb9ecd806fd111ab74bf9a15dd8fda174b36172bf902cfc4fc39273e6ee1a11573e6c4f9da1fec82b2c02bb3a33a5d8fd42b11bc16b2d6b4f668029f5bd7365facf83e8f6e807a8eb7b6d0515ab996ee27cde069b6cc4f97cac1f2ba3dbacdd71159)
(br 216
(pk 8 30 0x1b68f9baecb2f4ad4201afd9f6fbdefd1f70d755b9dcb6af6353fd42043b81e913e7473eb8ff1a5eaf81e50cff6d434af76e6ddf1aa84b6890081ea1e18acde2f9ae0fa27285743620159b099aea7f8eaed426167c035703ac28f02078decafb66c3aae59afd52849b95ed2fb346aabcf117422bf51ea6f76939f6e94483275fe4347b83009263fc45abf0187fa49cea13b9475708f94554fe08ea1f3fc429d8f6b347e69424fb36c5fa0e9362b771dc0afd940f2f9fed23e66f9ba21ec3b9eff59b7c95825cf4ec0f58a87ba752efecb60a3a325192cd806026ddf17dbea2ac7a6a2f8dbfb1dd715cdb1fbde356e80b9edf2fd517)
(br 234
(pk 8 23 0xe950a25d4c2868964182df8fc03da63fa2d22bcdc30bde6902fb49cf4869fb6912eb03d86bf73dbaa394204b4f52852b989122b9fffb7e947ca3f95dbb6e95b4c035adb4db6b8b8f48bbf6d33ec5ca38e7025fd09ec00b9fef599dd1efb2ccdcf5b4892b9bc51fde00c3f459b309b6da8f7db74440b28ddbec8f8de3bae03564eb2be687fea9f15de9d342aa0bfe8a12d8296566bbfd3bb69a43c95c45b372fdafa6b15f)
(pk 9 30 0x10adcc205765d964d2836fabad937b02b3a28f17d59b6627362247fe8af74562e27cdb4b4ad9a45ed6e85d6b2db7f5c6f806fb4fa84beaea98946dd065ba0c76f4b56b6e85ea81ab4fd83cc790d7a938a3987de513d87ffbc4f23783784d0ce71fe1ee76ea546ac4032b8027ebbf7813be435a474a01611169fa6f9b89f2b3d5503c57a1d08c3b43efac24740353c9fedf14a738dea161b6a86891ef44b98f48b757bf2879e3ddd11394f787ef5b5cf172dc4f80df62bbd21b1e435a46d8b9b7a9457617fd3ab2ee8f6a8882f9b5fbe8e90f83eea0aaa2f6d2ae9fcac3c9f6ee220bfea6ecdafde8e51cdecf75adb444080544c91740555843087c0f96689d1afca380c309ecf774f7b6c3f0061f8f01f17e787aee0f2aa6f420137800cfd0d0faa9a465cc4f4c207b74ddfb66c9f1bca3e546b))))
(br 189
(pk 7 22 0x3f576127bec498c09fb2ef649f1ae413aad1276e2b5db656f9a611913eb2770ee07a804b2ae1d8275d6ec37d9aeb2ad19016cb3656dd9dc9ecd15dcabb3a334884ef41f50c777890bd101274ee8693c5e2bea6d85c44b7a66c9bda7cb6220ab3e62b93f5a6911508141a5a379d7ed6b28db8862660798463c0905d315dce5daf9bf66dd0ba4d5)
(br 198
(br 63
(pk 7 19 0x11e4fa2ea172da3d0673bb36d9a71eeab1e56e7185dbd82967b205591598f340b5b1bc086ab77e9b376eae6176696c1424a2ea00724f70163f6e0a5b0bb8db2a62ae01225b96f423f1d26f621bf35b5b20a4f2feb9823f598cb64ee3a7f8bd9b9b)
(pk 9 28 0x1ffe8c1b346a6db3e22df30bd1c033fd621ffd0e3ca1eeba5cf03fcd4267ccf251cffc26e2c2f444407cea846f7a38f6b16f93ee6286f3571cd3edd6bbaac96226c1f50806e7b9e183526c03736bb0f4db405eec3da7c0a74acb25102bbf5c461acb2ccde05c923e668761a571ec6a576893737b9fd611e916c4f9dfae923abb7488d0810c6ef3e44f82cfc761a47d963fbfcbb92b596e64a25e1fe6e6c13f761227f3692b171b6927289ff917744ded3fcdfa2eceee9d147b20489f92cdb74ee4fb30513eb76ca48035766d8227d99455908ad9b598b9d4cb7602da27f36b13aecc3b062badd8c2e0a6966e5889248b2b02f188a3eecd96315b480a74c6379dd456782323658c642c9bba9ff7dc7b1bdf273cfbac3f025dc35660a43704b76d88a7d9b02d779afe1d32d4243688065e7efc816c65bb2a663f2b921ee753c3f0a178df9bae28a7c9366cd2cd97b5d5bed7599d8c4ddb69dcd70a27ec9b26466fe402b6cae68b3e6cd76d9493f82a7c4fbe58c5665a7c4527a90d493bb2d06df1bcdb66d759f6f))
(br 207
(br 54
(pk 8 35 0x399cc0b2b98b3c88b0dd2cd803450d2db98b5e6e39d12c913f22c9ae5e5f49d9a3251568f2d96f660a2cf2b9bfc2f3aeb5713fb20c60aaec97cb8db2a1cccafa9d7740b895d9891719bd71840b9b0cb2e32bdaaa7f1fe571b67da1ab15dababf573d8be174bb3ff57ebade9e965254566cb31828e959a7fbad57edd4a73a4ecf2e7a0639dae2ebb05ce91e86bf927616e9f64305cb3a2be39f3b7ee18eb6961984be8900617479fe10dfcc2ae01e90064959e9fc57bb2f847e608b48f0337a11fcadae6f09)
(pk 9 28 0x1fbffa4a38866d17619d7432ba64c28f15ecc4fd139ddbcef3a6843f690bb3bd7c3c4fb191a2948bbf1fbadce2482bad433485cef3fc7e739d1848afc3f1ac0066d93e07912e6ef9dbcae6313794a3b20115f991b45fadaab37398b65d6bb7afcde0bb6b28035755e79cf329466e5f6fab80937aa8d15fa5fa6581b74b3173287969f78ac0457224042fae5de6977d492b2aa2bbd730e814095d45663f02f51bd3700c93d89b9ec0354617cd976e673f9598bc75d47b559aff02dae6be7d67b3332887b8688b54367c75ba4787b5d9fee6050373c00e4aedd45eb10a5f90f4f6cdcd82875feaf3303199bc6d6bccdd2ea557b67940c4da0c45ba4dfedcf3f2dc86abb9a247faedcf6d7bcc3d72b555988b367f6ee51870d1973493fc7b1fbad9424c6a01a06f7baceb495edd4a7bcfc99ab9ef44aede2bbfc027b11e626c9eb5c5c868c85efba2eadf1633775027f9d764acb23daa5da6efe22d3e45c171ff3c3f0a4dfa4a2ea2f4b5f202173a434af42dd1ea88895d0d052cf3398bc04de133b))
(pk 9 32 0x5d891b366162f27cb36b93f95d407d5f355334d2171fa1dae4f8bdb2eaf47eeb82ead9aeb765161cdc50dce5d93f943aff1453f42d9165dc4faec931f37589cc2ab87576592b309de2cd89ddb2d73fcda5fddb5e846f365ae593f0239c4fcddb2aa3d77655d829445ca27417dd2df6e6cca0f7cc037d958f5dd5cbb691eac9d42c511ec9bd71ff3704dd9b9b7c5caa5526c29bdd27783e0a7d2a9e42714a22d0f2693ba2e8af7e3f158b93d1a2dd5cefca9bc936c57f7851c3780cffd5cd2c22feed373bf3c751d05d16b8cb30d10f7cf1fdd9ddb208649a566d7126aebd03ecfba4426936cf55b7dfa0b867da3dcf1a75f687a56e35bb2aff985f742b67dbed73aaaa7cf55c922e77924f4c82e05c3fcecc0babfbca25b80e3c5fc7b4c0c213dd5d67d82ad3bc498e8e3bd65ef719590d5bebac4448514dd50f69bf3c3f17049efed1174ff51dbd912e923e24dcf5895e3c21568d4ee2cec95d8461508bd5ae3191edd2770b8c217dae78dffa04145855dae5ed9286ecee55c3051d7491741f1edeb6b743517669f62b87cc397373b))))))
(br 198
(br 139
(pk 8 36 0xbe991060956a5c3e9179e7fe7fc421e53749cef579ddb3cf7a391adede0961885d203759841f09357ba443a65f63c6dff73a95f2c39f97a9da27ff6990c41a3ede1a3df6e8fcfb8ce3508fd9f3e4e82a1bae0cf3c6f22170a1ea3ea2ceaee628571dbbee3f4386f3a5b9905fde51981288af7bd1a51cd82f3eddcc43c87501f3c6f7310f2d7ad7194244f70eaff0105b771b5cf73ea1a7a53085d1e21bac1fae8e92f8b1a1ffe0acfacc9350f3095d2eca9683e1710c036d84994486c18ebacaea171054971dbbeea1e32acae80b1f2b83e3d8ca0da7821c3c0664be5748dbb788acc122e3db3e49f4c4519a4cfeb844af1e113b8fafb96fd55d36d0e7fdae36eb4f767c7b37b970b93b74632570218dd78788a3309b669ca2ba3d9f69b2f1f3)
(br 181
(pk 6 22 0x6f736182d5ea246b23dccf7bab4c081747b3ff7b6f9ded302a2d00d9523db91e578315d7c4f15fad10e2ea01ba30566b2db97c3bc68760e6ce6cd91ad5ec8ef4e9222fd)
(br 155
(pk 7 20 0xd23acd492bb891f7647a98771f22cbe16a1db28307c6f9d56849ee97c3db48859b479474194f8c5daf817be5dd696db4a7a66f87e69ddafaede9b8854297669ff2b83f2d36b14888617df36e4f05a6e3f56a1df750f4b4a6bb3fea7e78af3f6573c750d5754ef960d1)
(pk 9 28 0x609cfca08a7544062d76f008b8173bccc1690e95dcc2943018f2b5239115e0ca25102a39823feae219b9b4b702e67e115bea6cd10da26d8cdfcb340b80d867fe24d9a22b2f56e8428b3b82cffa1e89f9a400eedbe22b0d6e6951e659b8beeaf3495d25ba770a735b3984dadd1fd417ae8a7c6f90af6eb600f0ccb7543736512133cb3622b6c73c8a9695285d83062b822db80f74e91ebb66d5e2195c1f1f4be0eba8872f7d9f653ef4ea21de742acdd2c4e9bc1d025f0ee99be50b8ede3ce3bb791e2175ae942ae508fc330e95f43865be5802ae9d228fdd354a1d0ff4e5a2b80485c6c21df6808e9bc5b81a25da3c574285c0f317ce38f186bb57b3bedca332d8100ca2aea39423fcf73b9b0fc02ae96da6735f66e3c2c43024e8be415425b1bc023f1f59fe36ecd4dc1fe79be3a47e095c42a2fd0afc4deca21b9eaed99c6029d00cb6cfa0d2d7510e854c50ddb9e37984a6ff8eb6e74428f45a1af93ff453705b05c414b67767c3b4216e3c033fe2160b295cbfbe59b6c36c42be2e2fb4ca743c3f0be684500c26e3f9945663a6f0afb73fe5360face8eeabd9))))
(br 186
(br 117
(pk 6 24 0x1eadde9900c499ff10a060cd45f709d8ae9730587cf3e32b39f5f762feed5d7ce693773b362bb33e75ceaff15e846f)
(br 189
(pk 8 32 0x8bba868e8e54acf9ff108fa19ea9bb34db737ea3c2e1d093aa2101721018de096da3c8f0ba5b05c8795435a1ad30fbcc3ad3b7566fadeb400c5c4b4eb882a847e575477d465b992dd5f0d2df98ae471627fd7e7ce71e569126ee669d309b31a4b89de9b8fc6f0fb44174f710d5a34d80c1257e795b999b86b3e614788b4c9667d54ad519d556dd0d69b9ba34f8df6d8f61ef9aba635bed177b56fae71aacd88617115ae9f3fecfa3dfa86acc7e4f3b82a475698cf7113a669732ccc865549efd73746550527bad0d7369ddb34b6df6dc5)
(pk 9 34 0x2dc3c8da1fa8c8936d5acf8fabf6e9471ec9f6ba3cd27a9bb16bc1767d1ed77ced2d48945dea102dddcdfe13d5f59c673ebf34f7b15cec4611af6e7d67cdb0bb74451ed5cb721851eedf25bd9bde54a213d2a3d9f389ecd4aea7a4f8c50b63541bd45cd6757f41a6febf4c7556f47716eb3e6da3c7b27c45d6a8daeaad35888b9b0f5c7ae21b9eaa7fccb5a93cd20a719d75152e6adc03bb0eb9cae3db32a956cc168f569551fc671d302e597644e60ae37caed96abd4b7031d738dea7c15d3abf563eab41f1bdbacf926daf915877de3d8ffd973d9f1bd3751c45ae6cd99aef410f653dcad0e0ae90b817836501d532e7c6f76fb20f67de33d434c20f9548b5d3e07d9aff803d37e8ad7e227a59f73da6d77ec7d78c20f952b747d15c18af7d9f11568860bf1954f6575ff316cdaed3479d48adb9b83719)))
(br 210
(br 117
(pk 6 22 0x159852e21a3d6e8b659dd9b3482d6601893a25b0b6f934ae366bd5689300d86a2e6cdaccc8b614e7427f8ded7)
(br 189
(pk 7 19 0xfaadc443093aa6c81419cedc03665deb8de6c909bf1e15ef88aa645dd330f9e2beedcf01612ec426fbdd5b44434f6536a8c19ba4ae57e69cfb773366cd1e716334a499aaeae7d745dae222bf310f1f51e3490d42187ff8c3cc08117afff73b12ab6c613ad5868036f6cd88b8d2dd30deacea5732308c90754ac32ffdcf69b36518f1c6a9dc067fb4a9f)
(br 207
(pk 8 21 0x11f5e0a7505286bc087fcf13f96579d66bf463e67cc91a95cc4530a1dcf6edd8c22bcfded52bcde07d5e5b10d06dd4b51ee7eb91eac4f8650650f5af6fb8c8356cd7eb9aa90dc482e887a04ad420bf323c1fd739fe8de5d9139d505f75cf2a809cc5d84cd7566cc6b3a23ab9c8ba61e61f40805b673bb78f559431e43686197359b49cfa53f3b21ae6247b4b9865fa2187cfd26c4ff3c6f08aac57ba2edfcf5c731219cf2dd087de68f11190273d124781fe6ae1d3148195d9f3ff8c3ed57ef30fa05bae78b90c75ae233668e942e0195cdb7a3b74331e0fa5ae795bf46f7fe3af9e8f6195c573dacdcd16565a98e496fae0ba24b)
(pk 9 27 0x7d4785cae21a8a5a7f83e517ea878fc4530bdedd10c7d10a3d5542cd94f8c6f4181f15c4322a3f5c17e789f3495b474c05f8f99cff56eaaf44fb9accc6cb7cb9c9ba88fcd7719ce27da49e5be6553a6bb88e3c6a18334b55aea75d6cf2b475529c6ab0613f44c3ef2efe4e687557a399edda0d455ab32ef5f7c719d2b2ba3dba77f19477bd06cfab4d28747eb93e7cd138d99466e1dea510b28bb8e6bb79d3fe229584eeab315bba3c29d6c3552b39dd9ddd5f27330852ac1b74fcb74df3638c2badf277223ad127add579e27dccb702e7d0cec87658e3e2e7a86aa22cecad1e6ba79c4e9c54cb6f937c1b8c8518f30b48e3611711137739912c58cdd1f0d39885e8634bf70c3e9b61f5ce7b1d6c2f7a3c7b3fce761a862256e7a24df51e928cb40cbfe11c19a5a018fa8367dfa222ea28f2b6fd2a8787c5bd1006e79ef4c86bde6f0d23f2bb73fc1f69bf4f5c6e7a5a2217af63ff9cc49f49dae3ea8e0fcde8433ba1b6ad6e0f8f67fb9ea157af))))
(br 192
(pk 9 27 0xac8934a0c7b69b9e34c793e6cf3368bbf444e7eb944bea7d1e3ea1a2292f42da2cc7beb915fa01a3f99cfa1e6187ddaaeb368300c42b722737a73c8673d3043b5a657be3d7317de69f7e992588fe32bb36e78e62e644f85e8b7432e65bee9a5586d8fe313fa6dd00dcf28ab9cf175996e4f94cc958649bb4e888b7cff47a8445376ddaecdcd8939a533f9711e22f19cf4dba174b4c2479a63c9d23d5b36e79371da208a0d963c9585ce75b985863f3bb48755c3f50bac14db1128ab69a1a0bb0a7cd751b38379d9ae2ead15d3e27f0cd2535bb341e7f5ef50f6e9cc463f8cd3113e976c22135cc3b4d3a27566a879e0573eccdf69e6caf6da27d5d96b366de9be4316c22ae671401912dd0b9b66eed47b344408edd3d9923da432f43f6fa87a1ad34b5ba9b8cab1855c15abdbd08e317fdaf1e85c4505b98c5e776cd828b3e7ae757f9cfa1a7)
(pk 9 36 0x2895c28a26bc1779e171ed622196645116d308430bb5ff41702d31bb4595fea197f3b2d82d0ac5e8e869ff8ad1ea38aedf229078a0bada4b4fc7b7e889d313e05ae6fb5d9f1713e44b7219841fadd94ae4ff4bd83737457a2177eb8b6b4c44432df7ce7b08ac8a30e29ebb821909e88a8421dbb75a68f7a52bcacf4558f0b80b4dbe21b8daf44db7e8452bd08c5a2433715edc53e33eac05a62127c431fec98caf657f918b377a5389d49379bed72b71b75a4643f668cba94210d42752997b43653e6c4af576eb9e0a5b91f429f15d840233fa748f6031fb5e6f12de780eb92d562dd5aa85cc6327562be5d23a9f13e059a617ed1159c60444e7dbaaa3c457d19bb76cf87fbe1fbd2df5c2296e3dab986845737875a6777d19bc650db96fae5337f696ffa6d889d30ed508acd36caeb72252d5671b08023e9df8cd356d26cadcaecd497e9a4c87b2b97eea0b54431f80600c2eb8c44ac9bd08c86728a23abfe7b8cac7d2262af661b732f5da68f348873bc16af49a6577fca16da7e5c21b5ff2f4709dd222b2cc20b2beedaeb33fc173d771bceb420a69a7))))))))
(br 186
(br 96
(br 135
(br 169
(br 111
(pk 8 23 0x1bd8fb8551c96e529b1fbab89966b81879ae926565e14b7cbd4702f7aed26335dc8fdd464547e690bd81ed71565a9c1f75714d71e206d2eab635cbd16566da661165d4e2e114a3826d4747ee8f74783fbe420be5aeb0b83e52ff4a3f30b8ba4d2c519071c8b71147156796fdb8211728ec7cc6bf3f88aa747b1ca781dd96228e2acf2b574b7b63e981e5a38dbb5fb05d4e4b5fdf637eba21659d62a6590f2cb5da6d25afdc71c5f129d8ed296bb13acfe5b3f29eeebc05150b98d96a73471febfe43f4a22ed72845cf272e91bb43af0508bf6c701f9acb5e5716f96c63fb18f1da3814fcddb126bd338d4e7ff923)
(pk 9 32 0xc9d5a3a9ce56a750a632bbd48d94a7af60bad6a75e3b482368e3c8d1d96723951cbc73936752dbad1e2a055a56f518d21ed47cd3ded76591647a6178d22bc4118f411f763bb3a8b8aea5a7ad2651e51eaf0f51e64159a2fa741bb8dbecb02dbaecac7ab741bb7d9621ebb07a90d1cbc3cb2b8bdb50d96862b74598d5ebbe93ee2de5b112f4e3d88416e2b57dca4a772599b88f7dd6ce4e71082d37179283cabc2a6312df868ebb5b06549a3d39c7375f8465e1514e6b2dc7e4229a3b6c6532251ec4571178859a73afc2ebbcd816852b67a290f9a9535835518a4b664ef5aa76f34ec52e19a1badf650da38f6b723d5e424ddce1ec5ceb2950def47afcf798442d712dcc40b74d35b8b5f6a3945a17af11b484211b48cccc0aeba3dedbff9b7adcfa512ba82fd20688d9b7ca668df89f88f6903e32398f6e9d58c7eca2523c1ad6c8f9acddb732ebac454458f34e47b754e575c8fc5e257c8d1f5c7b5bb98ac48c07e6c40d9a8f4d62a1e5628dc4db2b37c418e5a976291393bc07e6c97dd2bbb0d22acd99743cb88f64787d63be653481754753be45c5beead69bac41f9991e3f1928e5b2930b36075f56ecd34e3f3))
(br 165
(pk 8 25 0x15c7bac2e03eaf1c3478f91d9f31caf4c30ddd38f61d6ebac2ec617bbca7388a219a3ba4ebe4b68f48eb101deeb5fd046edc4d2c50bcddae6ebf59b67d2a772bb705dbe21eb7308760cbf349a3e388ab54dc7ee22bcd9fa434ab5d9f1165d16cb756161d63b3e22a706b7cb5d82631d1d067fd1e7bd747705dd41de80769cd096ddbfe3d9e82e8fc766dae7edb91e69df4b95a440fab5898b2a26efdbb2b66c756eb16b8ff4f99d40bc63db7463a73abb81f5b23f347b2d03f5acd9372dfe8cb06fd3a3dc7c5b71253340d7e9a38e9cd6fe461628c23dc199eeb66cf58e3f66be53753db9599)
(br 163
(pk 8 32 0x347fb0abeeb6776781a2955195b9ba45b3be558ad42de29f8849e25194641e5e0364afcbbeb394dcbb171760e5644866dd1bac4457e296f6229985d1bafdf67e923097b8c42b5ea7de3e4a9372fe24b58f92d9570f0bb885f35a49ced363d8fc12c557e685e293741e2d926b598e520e03e66d738d8f1e63a9b02c5f9884e6124950f1196c0927a2dd617f614859bdc5d78fb234d696855371790c3ac54bd3773295616cef070f75b753925b9a612319daee85e231fbaa3f1c8763bee5b347af07b0af347f101c25d625a1f5665a411213d4ae2dda5fa4f34a17af392b3dceab71148c23773af31cf48f79b85b23579262bad20394cdd16724f611084677a371930884ae177598c18aa31a734afb11d589cdbf1ce40da4160722fec469b9789ebfbba7)
(pk 8 26 0x11fcdfa2107b14b75b399263f48ead01c4442e3c7dbeb5bad4e2d67bf36ff19796cb0f31fac3a424b54d886dd2d7f6639a82baf796978fc1d8a076d21d7dd38d1f89cd6edcd3ad2d79f0bdf72fae3edcedcb6b5b1443d2d108791788b8c74adf66a9d480f94efab39a5c455a9695b4d3731a4a9c0eee392dbe5c5a63f5686a429203cedab495b77cbf47e213a21ea775959905fcc5c0937735c442fb1788f5))))
(br 153
(pk 9 31 0x4fb8c3208ceb89f79b8eef9c12df2c690b185c4fcc7c7764aaae11d0a7d9aa72d80fb1f9bd3efd6df7f32888537548f7ec2ba7ceeead6cfb1d1e52eb6589fd307e77ec4fb97dc3a1407efab44fb7d55fd7e2f1105ac4425b66b8d4f9b03f211151e3556df449aba109ee3d22b74dd7e3f56a5a570a383d3b7b3e3db1d6e5fd2f302bcd5f425f9ef573a50c1f7fe3147ef64113a5710fda5ffd7e07828eb36a2c7d97a6438fe03d9f1148f1b1cb6ffe11831fdcf4d0dc41b4ea9d20f1f2863deae97059841e0fa3e89ba57cd87429a75a6521afa348426f50f4ba6ed3fb4f8aad2beab55d054798c8210fdb3657ebbb364e2235211554653a51c1687639ff7cbf95281f351ec8e2a552c12b8761fe68f56c0fb49c874bd2fbe32a947a5df27fbb08f4c5da8a0b2867e6da615228de221fcde26ea9e8fb3aae3fb471a52e1dcdb91ed0f0ae4d9a3fcad7d607c8f3faaa5c82b72b947dfe629d6eaa2f2d8e918fce941dd95c51ebc41cd9ffc8d096e0f9fd4ef95dabc57ca3a569bac2ab)
(br 177
(br 117
(pk 7 31 0xeb06ecd2b73939cc73d066e647bfbada677b9748fbb3fe14d9d52a28b5b8d1e0c16ac7eb1d7d7da5eed9a72c671928f4d1d7d1a3ab2b947221edd83c56521576fbb4d6e4f536577182958da76fa611167dfa069e82c3a4af90e978af451b9b6fc23b14dc9bb69bcd1f5caf6be6c66bf8940c5518bc46daad395b82b36a264cd59)
(br 99
(pk 7 26 0x176f441727e610a33dd4594d1d3731a4c582cf497d91bd7612672220b4a6dfad34dcf4b65fae7d9eab9dc7a2354bb1ef1e770588a5aad3d7f2a32bcdd3fe54deec7f0623fd085fd5f2113f3ac90ea3f365dad87ef47f51d94f8a40fcd19afe3f1dfe52ebe82b68e9c8bca4c93759)
(br 90
(pk 9 33 0x6d327fc12449ee68ee9052c93ed75096274c292bb651ae7a3249ba49f2c97783fa2b5b98595ae449a3ba33916cd9177d9e95ab8ae17224d1c1e4dc3477f2328bed5c7fc115dc8c230f29e5ce561f1435b0ec593d2414e5767e5695c185d62c482c9f7f1ab1cae75e5056089f8b3f6dc876cad9ae0f23f69b47eb732035d4ad9596c4a18b5cc4c59ffd3e3515ab90c5c93ce8eaac57b5dc7f43912c847ddbf93e5277059ba6a153f55c9bb91fa46cadecee3ab1a211e8ccb2eb37a08571a5cbfa0b32ad91268e6d8afd656aa591f9d7b4fd7a35e660f5898fa62b226d5237a5d0a6cfdb27222da2b17553094e6cdd2c9e95aecb05d28ed37594bec442ed207cd23d9e95f6aacdbaca444b39a5d9a57e4f1bc37fca66cd6c93efb95c5dab8df444ffe8a2af6e0a2b5905faca39b15ed3f4f5620a3f3470b8b735eb87e6931fda56eb05aeabb36bb9d18fcdc44891d3ada74ebd9b562612efadf61d3d8de7d91977ba0acd34b364f965244f83ca4a1fd192dd5cdbd5a622775597014da8b05aa275b3ae75c901fd405d0dd67aea0a3acbbb36ac84b69668656e7bab18feb9f3f6df67c651e1747b9d68a916f45bbfaaa237d)
(pk 8 24 0x1b7e5b2cd5dbada6e6176d3b89f320573ab4e3a26bb489fdff6f0ae4fb97b514139d5ec12be88f513f0e2bd507ef6fd7593d12e6928e55f46542eae62273b685cf7dbd1741f29563a02ed6eb4d54652544d747ab3075cc646920a0b047b2659a6bb4a092e9aeec2c72a3c1f4cc8d3e6bc0c51d7090eab85de54102addd74faa82467f4cabf639482dd55a99b8ca395d84d7592a9139afd94a7367a23a196dbd99759f5db7df6c70b8283baeebdacd9aec77d93e7b26eb1571eb1d1ffa347348fdd577ba2b2bf32baa445544f9ae1566fa4b))))
(br 117
(pk 6 15 0x1d7c95da446719d313d62bbdbb0932d875a57ee70e88c947b9a7cabd9a1983bc6690a2b0b017b424eecafae751a569b5df37657633a958f4931ee68855ae369adc16659b)
(br 189
(pk 7 19 0x8a7ba48baed5adc8fd363b74e64506d3639d2b2dc85331130a3d9f1bea96fb4d90933def9d6c71131a0dbecf824c8e99433db48bbd92eedd94c222835b094e2743dddadf5cda579afd)
(br 99
(pk 8 31 0x1ed796bb5f7193d24d0e69d8cd9692e7c49bb1b3c8d2c0d9b0587e9bc9323053b837f1f91c5b4dea20a77054fd466a105fa8d3711bebcab957e4c66e7760f6aa6f5dccc7b9a1b22e2ae73a96ead5db7c7b50dead8e3760ae25d4b6633a2de86bb20a4ac66f91d5fb28e276c4321f08d9b6385f981f99a7caad31dc3f0b8a82ed288a14618787729a3b98719de6ad3d6dae8d2aa33797663c78d34f9bce79b9b4f734b706e0b7fd99d557)
(pk 9 26 0xfb91e4fa1c15d5c42e21afcc199dd95f943786f99bd04737d73285d581748370aa3dfab11ff485dae74564f9b63d1ee660fa4b3e228867fc455cae9123db1caeb77eec8d98f6bb1c44f582bf4dd331bc63c7a677622ed15addae7ab623c3bb4ff82e0dcf5821dd7057c95c4443557eaa375a48a8c46175d66f68e27c6f2ef8b4d62772d9a3b6be57fcc4cc7f5f9a1bda6d71ec42da7734c17bb1587c426bdb96ce98c177a554f8e63fe3698de770f6d31dbe6cb579a53182a7dd6dacd2de2b48af3daddba8f1a53ea8dfa6424723cc6665ed5ad36bb36c656d2363b76dc0baa3875a629b05756f919ecb1a8c51facb73263f334f3605d2d933df5698f6e58c79a40f22a5b1efac77cf8a3b1ca1b376e8f749aed3a675e530888b6b7335e35dffdb35ec73a305110b9a396d95cff456ae57aef3473bb5bad4e9dc7b69887b2db414930ee24dd2335c24cec19aec623d5f51851eb6225d8dffa5731cc875d47e6f95adc9e777cf12dcc98c6db99bcfff762df8d461d5b2c584aefdd9163b39a15a856a745b66f5e6fdbc26f77a669668c9d76e29cd5ec13ae3e2ba10b98444d3cd88632a8cae9f41)))))))
(br 84
(br 153
(pk 9 31 0xa23ea0d2ec11794d8e94e72d48f76fbb1f109ce73a1569dc167205b3142ebbb7f5ac7f32df0d229df29b4b99eb5db8a8e946a6ff339e39d1fd6c3b539be47f17719ed972712f31d47360b1a4b60b10afd4e2f7c8539e6874eddd9f244ebfb1c85f94e748ebe82994a6d44e4e82c46cc5222b35396c828dd629b9fe83109c88ad975b36fb57d0ab0d1feca355cc44ee72635adbef919251979958ae841d17d1df67ce76288ae32888cd2615695886ded23afc141f7f2ee3ce2e4df772dc69b53250aa9b6aeb28ef07b2dbe3262ad9ce568f393bac445579fe445da3c896e11714cf397303eaee8acaafe420fb77f65f8e72e6d3e16d58a69cbbe323df299a376caec56d1cc3cc68e174bb078ad3d6e658f99badd5a5be9c273082e81e4f129f2ffb317d3938d7abb11ff9a5dabfac2f1eeb3bb65bf3ecbfbbdd09f236c8859a137b55f93dc56e47426463f348eb750bf84fb33f9777ee27fb4bd)
(br 177
(br 136
(pk 7 24 0x1fc4bc6e2d29e86df393fc6fb3dae7a2e6103fcfaf08c4e3f907aca47ff486798e6c43f95889fef5af3726eb62f2cd762f5395b9b8f6924bb68ef93bad6b31905d59ceb1391ffd5f652e611f48bce89bd9d50cf7a4ddfd3e0eb4728ec7752b3d6d58a863d6d52971ff9a6f7e01f7f9b)
(br 111
(pk 8 29 0x23cd207da3949b69c7f0b5662bd4e51a7ac12611a546666fbadf9b5d6fa652fb5ffa1b66902ddab17249d74ee4a72f7d86cbff52074e7baccc67717be56f2ba5bdd29c5395ffb763fc5df21fa5417f608657e777c9eeb7824db335f5ffc6a2fe30d2ae5cea75dd6fa7c232dd3e4a28eaf01e7fe51676e3a56f99ee7bec4303c8c68edd4108f2c47fac23ea1ddbad8ec4b49ce34b929d5ad634afcbc562e3908e9c144a2f2eefd943c8576ac75ca256fd3fca798d23de8f63a9dbefe92aeb2dcca96eea89f6256272eab20bd3e539b)
(pk 8 30 0x5d8beb91cb2d9c39672d110cf72891108a7c975f2e7d9aba219857624fa9445d6b01a5ca49fe257cd9aec9ff6f4f7ad35f7c513decf64141cb35258e12f49f2db6482bb3ddbb6e3de32cc44f4a2d2b25fe6c5db363dafa4131b65f2929f2ca8f3099e536d768baa766afc72174d1c1773d12cc866975b360f8ca32ed988e883ea734a96388882698f4b95eb2ac04fae658f2eb309a562eaaeb9da38eedd6bf2ed6f2ee1c2b5bb77289df76bb993e57b64adb32aa7dfe0a2505a3cb6f953b69ebf9667f9c85c159b2d9d5f273b2a7668acc2922b528f63bd15acb6991659a15bd6e85dcdb4fe412ffe4ff2bf340c42a97ea920b129ee0a39d903c66f53fcf77cb9e9720b7c1488bd9b77)))
(br 136
(pk 7 24 0x6d2bd5fc77e21b6ddb9e32564f85caf4118c947eddd4662896373b82c3daa9241196d38f99cc4bae12bbcac8b579184e777f9c5249747f8e9dc1416696bfac237eec847620cb9e49b8afc891fe82eb0cfe8ff13876c445ea33cee231da718c9f6cbacdc6cba95995b)
(br 111
(pk 8 23 0xa89f2dc81e2a5c54ebbf66ea905b43b7d51e0a5fd54b9d45d9b5607f1c81817454977fb36c7e634b2997ab1d7eaf07c8efcfaac460a0bbfecdb751ec70560ccdef82a1f73db4c7964d63082de35bd38e7db996e7b4694fb1c43d71557e252085c43bb625d5d3fa6d0db37f2bfc7b06b1ffd20f8abf4fdc773dcf64e3622df6947ab7cc2c7732dce7d58a6163a9f8d5a73d3e2df6b488650c697fd505ec4419edd42749309a57658f19c61f1a3f3d518556691efce7fa5b854cfff3899576ff35da59b49759064627ea89fcb58e08b5d758bf5d65647f55b)
(pk 8 39 0x719ba0ced93d169762bbad5890359b059b79b246f6df74382a9c49884cf31895ae4deecbb13a4937eb04df656bf2eee75f9d5a59a05bda78d54b756d93bf339d5e2575acc4233947fbaaaaece733e8f6957a7ca199e777ffeadf71a37109d6a98dd268eff2de8712bee5dcdc4f884f7719b67fd9f5592c1758f6fd5881fbf367351e75b489f47f3058b727c1f75ab582872b73668972991553e0fbf469e6b17ff058cb35d6775facd82dfc513ec55ffc8d22373891eee9cb334b7cf77ceb94f9ba2047c6ff6d7cbaa1d24e75999734424fb648fbb05576df496910ca7561a77ea82f5ef4323acdd259668e87776caed55aef95b)))))
(br 135
(br 111
(pk 8 35 0xea5bb7c8781a4b90b8cc2c739d96df57444e523cc9662a53ad80f6fd45aa26fca7694cb47913166fafd164afb8524762538501bf3b4232cc68ee9a7da355ad6a1afe93dc7ae01a3df5d8973c42358b6540dc6324f7ebaaff88bfa7751fff6e36fdd852467bab17d3e6cc42cafb63e7baedafb5c46a7e7133e54690b4b1773a99e4f7e82d3b8aecc5c712d9ee679dbb72deecdb15db7c766dd6d34b8cbe4ff959d6b759a5a6357435ab4bb539591fd4ae19ca73d1e9f0650cfa7493f7d62715d9feeae95b904ae50cd1d77ef575be7bceac6612bba55d1907fd104d206add94fc639fba8b824f8a87a9cc6077e9c48cb773ed5c63fd77f3ac9)
(br 115
(pk 5 18 0x9e67a55826d7f0db7f569773c52936e7e3fe996f5d1ab751647e5b354efd)
(pk 9 34 0x75f4addc6635fbd1ee6905cf69866f55bd395bf9a3a54163b8225281b87b8c4b50cafd4ef65876256305377e5ae4f1c832ead766e48d8ad33fdae8dc44c7bee6685279b7e4d1cb34e11bdc732a4bae7bafec1ffb4cba7fc7fee985cf7295574d1c16bee1550c9efd75afc4ad7193fe50fe465be5b4d8fae952ac56fbac4ab659da87fa37057595df3f6cd73c8268eca25a6e4f58bf4e73fba8cf116c5ceacd3b9ceb573c2ef92d8cc90e3d5956afb63b8d982d10a6eff01bd639779fd820bda195fee339d8aebdbf71a476874914f2d3b36081c3b0a7736ad8d50619e1fe2ac48f6c5b363e073a322734cdfb1defb94da6e68e3d9b63547b1e6b2da1c16eb00e641603e6443d614a5d03bdb478a8efa5ec63ab2dbfd37ea1ecb6b733e8601c54ff3474dd434396dee713ff040d6758f3fc7b3477ddfc77bbbd054b7f2337433d1edcf40da65b3fb35333fee235b10455bec3b67c15a68f6f96e543dea217dd333fea1be45cea7a351168969b9a382b29de1759adc94056960acdd2ca7467f4dc2ee7b4db9883ef93ff5c087ed8a99bde74663f2a8f0ec15a59f4b8a4b2c4b3e7fd1ecd829db073af5c7f176f8eb7aac6ab150c71d7d33b895cf4f3f)))
(br 153
(br 163
(pk 7 18 0x5675aed3cb6327f95cfba72ff344a6391e6f7f19b6abb3d9be2b226a2b5db7b2962b1f6f8c88b8cfe7e0dea47e328f388fd471ab347bb12fc46b36f9847b66895c63347ed9a692da9c6f3b8932de212baed5d51568c87de3b716b6622b1dd)
(pk 9 31 0x1a7c6571163e07afa975ad9b3b8cd530b2cff9b6cfbac1f58b354e01b1c1686e91d9b47be55d3bab5be71325991e16e86019fe731ebaa693ad30eaecde3b6e8cb391c3f0a37fa5c62175a0c7d4dd94d1cae1f1feeb53ac46f0583e9b8fcab1f4227b7d8fb241993283ecd7701abb109dc6f47c0d588bf9c6aa524a70f5081e5759828ead681fd814dbe987904ee9f6f722e9a8fa615ac3522cfa840f5f55a574baba6d99b0eabaae22ca2bc396e0f10a6b67c3b7cbec6f1f96c9ada47fcdc156234e994d516c1474577f03c7b33d54829ba84c8d2adbe9f16e74bbbeb9077ec0b459c1bee74e5165576ccbdf3bd623b69e5f59676c9fb20366eac57239075a01af2c7e61449de631ed62ad53baf3659add4e421d8addc7b8fce54e68d0c4fe5367794f762148e61f929c2c6799129f63fbe4692b9d66d9f29aa32cb3376ebe846accf2a8eafaad588c843a60f0e8e93a694dea81ead2bafbbe9f0ef97340b29ceac59a24c579582dd6281f7f0eceecfab516ded9b196ff1d1))
(br 177
(br 192
(pk 8 25 0x322efe07b69eed77c8feff184e97ffa11cdcb24f89ea4459b2db9ecdcb455b8ceead5ac03f76dc9f1fef5372de85a6cfbed9b112b87e2e526eb287aadbaa401a6efee78f6572cc5fa8032a536f68bb0fe95ea896d6ed923cd2acfe7395f34b73fb34f7ab889485cb2ddfdaf60ff28617798e5b9195a3dedb2eed12393a5ddf8f7e47fea5b0247b9b8cbf65600deab9761efa8b944dfe7959ee7ddb8a6d12516db3417753f0fe6e8f7f9371c6ff96e755c2ffa1ebf95b4ccc03cb2e967add3769b69a385c2cbba8b48296639c49b6f5051956cd8af5c775b15f3c517b7634fdcff196fee305a612c9d36985cf5b9efbba1a7)
(br 204
(br 161
(pk 8 22 0x1120af2bfc5607b3d4f6e32b659e233bd3e6f996dcde044b2ea0dfe3545d6be5e785bd3b3daf371ee1db768e53b08f5c66b8076edf569583bae56b77b9be2b7337bb32e6976cd5228e019a6ddcf736cfc3dd59fc5d4e4665059fd4ee539bc237b935b4a11a87f273b4d6211b2bbc5becaee6e5da90deb16132aa87958a3f9e5db470e95be5d6fcca1df4d80cdb3f057b3d45c579b665b9b6e36bafc6ab108e9d9b9b)
(pk 9 31 0x14edaf48c0f5bb7c4a0a5934c5268f4eddea15babd6fb489bab222c8cf74a6e07addb5e82b65c8b3590b26e2e34c933446b767d6c4f668efd5c60a7557b8372ebd1dbe2f6998822ec72fac757b0ecf751d2e7fcd87b1ccab1e9a9432336db847743491aa2b1e47ab12af54f9c65dbd2aa7cee0af92df64b66cd88a38b9a59afe29b11d33f0d2b173c7eeeb767cff69b75b24faedbeaa347250b848f55ca70b93f9b6b8937e28e8228e7f9777ed228f6635f2f2935b4708db7648ba9f374fc68ecbd44fbaac8c7566da91fc2b53b5cfb113f54d7cd94eae50c69da2e7437eed4ec741a3d66cf81a73ac4c2e920ab465b20b7f4dca4127a221766fe81da77c9659f36cffda2bc735d97747e2bcd34e49af762b1e4564469ebfe8d2496693c4607a92b6b8d289539afb5e8d356dd1168e6b8485766ae27c1211a5abb5d2b7b699171b7ea8576b9d0d1f1f55668455f8d5d3f6b4b74b77cac3a5a715ed0dbd3697f378fe05d5d1ccf2821ff3cbfc51ec4db1a3fe803c7185c66dadc175fa927f87e9f2b04c5566ee788f51f683fb123e738b817fd1139192b03d5d9ba1))
(br 216
(pk 9 29 0x83d251cf6b146e8ba126d1cb1c16380dc7dbd5751096032339c2e2949f2dc7a51d93e45c15c3c4b623dbed54b22b4f94fd1986f5b15dda4cdc234ba20a6e68ec72862ec1287549e553a05b943da19bc03336e7309f8b377905d187f6b85cae864fb29d18b1a7a147c50c5ceeaf67ac11ead8a3abb1d4e1287bbb378069247e0665bf1eb8c9f2cb3edf6d6b904abba7dd39b692cd806175f83cd200cb68367d940195f7cbbd760ad6378c8338ef56e12e6cfbfd9d6a8ae71314f8ac2ee4b2599b27a637c8aecfa8f69c67eb80f7b82eeafb895f29ba06a74f165c67b542dfae515a7daea74dc4af97f1d426223318949f568cbe524f76b9d15882e8d2e82f9b29f06898edf67cebb253eb8deb718faeb247bddf653e6dc6c1daff0ff5734b2e6868f45c6df2cdbf6eb583ad1e84eead197504aa9e9b2d70fff5b73d01bb7c64df30a5acd20ad6aa032cddcbbcf96c1542ae2cedc96a49ee0a08ceeb8aedfe325b825bbb2cde8c857bbcd2dfa5fcbb3f8262725995e8cdc6f9cd15ad9aea56ad64f9eecdd915cf6329b9dd1e0950f3cbb25bd474e7193bb9e2e3d59fd)
(br 228
(pk 9 29 0xea7fbb31b654e53443b1296df20988ca3e9b88f9fcf59e5d9db1ff661734bafb6612fdce53ed158afe5b292cda5c4aee11fdd0b82e8ff9b8c82e7f80c0f39ca7da61a114a846a07b4c07b5ca48a88c9436eaa294fab4a3430d3d7ec65d2ba852e8af6977fa3674f8c8ce97c89b6242739cd2a18de23147aa7e6b9ee3f2b8de22c77e8243ff6d64eaa11046f3ad3dd8c8cf9b8aefc4105a5d69943b4b3fb0513747cb6ee5891f3a23e23e746f6914ecd84eeb4498ccd9773d149d26e3ca85b48c11bb8de3afb9462b8deb111ffd296d66d84ea58f5847db3f2cdaedac72928d3888fd62566b8bbf5565c0dc7f01b95cffcd02e84628f44da6f2911415502eac675ec50d7b2bfd82e37fe80bb5ec82fd3eeeda73734c6f5085cb23c87fa7c37f1895b4f50e5915edffae0a73ee81aebd7b599fc45f6d21bf3450bfc4446aacd759a6df7139d222d0bd887950cebfb39cfc4fb5d9b2b85cae5c75a8efd66b1d624fa5d9b296d61e1e01e7ed7bd702e755aaac468e3b8bbd191f62ee95fd38d1d659a0075ecc76db746f692bdb75540f057d9647545c6a47fe6c113dd6e4a9f2bdab80f6ea8accaefb69bf44554694f94b372f03)
(br 240
(br 48
(pk 7 21 0x4656229babea46f9699d5ca8554d2dd113675ceab6b1159d678f4b7293d479a66aac443b4b8793f1c8c8b84937b3c7b9d5085cf417f4d71d68d995867d9bd0fd4d9677d35f4dd27205e59465c4f966f446a8aea795beda63a862cb136634dcfd920a65b937b576ac58ffbec5eec27d15be6cd77d9528fdbdac42ead1930879293dd9b47ed2eceb69cd)
(pk 9 25 0x1101e566dd7b652b84a2ecd8b1af7aee795b5d667e47ce7059c935b3dcf119a4ff35f3c85ee882e3e955c7a0347827f41fbd27e5a2bdb96fb59a1a6cc144a3abb28abb352d6eb6925643f2eff75d9b1ed511be801b47d32488acdbe51d76e85e5cdd22e89445ced96c6415b4a468e6f7d9dcbb2211d09ae3b66dcf66d395476de966555f5aefd2aef9beecb225cdeac595996cb3576e112bf566c56df01fae22c159e51e9ee2e2ecdfb47fe69facd6d3215cd2bf45b36ca68f45b5ce39d8427eed375b81e410b985b68439d9406aa591fe654347b4cb6cd6d05d288491217e78ebf22b948cffd2240f7aa1b4dbe410b99bb52e755919e59693e736e7895dc36c5566691ec780605ca4559e50e6947b296d762582fa82a36d3c12b7818db612b7681688e99cecd119fba3))
(pk 9 31 0x2bdbd1a9cb34d252349c743ba5de985d6b6d13fb24b6cc141161ad007fa0fd37119a474747b34d1b120b6d03c15c6f7be9676e2bafe0780672fd323f91fc74422ad0de0ffb154033fec77f4372093e54a078d56b1feb4a55d4b9cbed7d3a6d6cef8697a4972a2b25127b3198885ed42b150c2e3ffa64de3ca250a78fc4596d30b9a88dcdea165347fd2ba05dc7da1bcd217fbd73a3f191bcff73d9ada72b5adc14b77ed9baab5be47f18cbdb6c68fd21ee03ca00cd76db48d769591a74cd7fb02472d23c8e9a10067e446959a7c222c5a5395f4d28f11a1cb6eaf5be3aa606348eba8d2feee224da7a536c7018c9dc8f7f66a9d2eaf61710329bb1988b1d2ea71e4af6227d282f451e52db00b9a54e9ad47b1980dd18031a5b612638243c8c85d31d474ccbaac2845ec665fa5479974a4db2dca54ecd579b))))))
(br 139
(pk 8 27 0x84cb75fe12b28a95d7691d7e234dc50d5c756ea08758aae51d77f882466ccdedc01bfe6c946dd420ad70be7c1ef9e9ad373796e41cdd9b6ea06bf07f4cd36923719e91fe3a44aecc2b71bd5ae334acfe38321d01e3ab00624d337fd7e694633224175a60f8846f56a102ea14f7ba5a7a2bad4b9856ee362bab6c3244e623f5897e94db0a87f987a8598cc98cc8905d5fa667490744ace262aebe43af96388b8c43cf4f7128b994b7e93f3a44b1ec8911a10933a3bfc0b9fa84ef05759b8caff40c7b0bd0cfbaed0e3d3d8cfa16282d983a3d9841753322582b33faf6184ac5de94eafbe7c718f6ae999174222b1639de6f0cf3ba60ee9b4d5)
(br 155
(pk 7 26 0x38bf415253731b1f10accb668ffa779a42ecf8765a4ddd38a9995ca6c7e97bb0ed8aba28cf1c4dec7687a5fd73c8fd69b584444f7eb7cff9a4458ee2e3ca4dcaf422d4cf31b64b6cfed035372782cf97160b64defd1173df743e58d21df6ec13f7a62acc2ef9054dcd2ad08ccb624d5bb5fa22069ed38d3126df3495ca6cc2e30ed3ddd1)
(br 163
(pk 8 24 0x1dc5b00640f1c4988cfcd268eca579984f3370f07c9ecabb41b1524d26d9add6ef23c1f3febd85beb06e2bcb0fd5ec88acde0fe3f341ee660967b34737933a186faf6cd2da3cd354253487f6621b70963204b5666af6ae8f56ba5d42e68ed9fd11fd4758fda213fd556a5a92add774e551fe75a73d2a0dceeaf62e0befb644cd5ed4e679dc5d59563d165391247ad3f78c3dadf691e89a1)
(br 123
(pk 8 26 0x160fb882f2dea8f463310f5638abcd00362624248ee3c603ea296a4750faaedc668e74706b67c7b07b17da1078d9a6447b6f4c47f56ddd09eac3ad29bf9a3796f1c2b4df88de57511c66f1f6227b1cd1d2d2bb28c841abc707c5d42a2e78a296b7d43566da3c1f10bee07f6b4c67a82e7b6ea9b369b636e6ec207558fada8f3476d8ef9acf95d170ed888ca27b6e906dfc70ef3caed0e587a51131df7fb89d775d251b14d61f43e2b9ec51f4cdd68ecd14dcdce3c63df06aea84d1d373200c8401b09679f37f6994af1edc23fd)
(pk 9 27 0x93832106b67ca382907a63f7dd2daa731616f9ff11479c43e410b9d79ec76d2ae68769c2bbdd95ef25aa19998d9f329bc458e8f05a47569339b9ff2085d0dc1ffd08523d100307cdbf79559eb1639ff4789afaa3c42bf27a2ceee2db964d620e6bcb3481b8131998bfb515f8b68ffa469818ff108b9c6483fa20b83ee1e76d0315347119a53b9d63c3a3fdc0fb4834018cbab6eb63df965b1bdf727afcef4e0eadc9b36d3720cde29ba77d187401b476fe39de38f4e6d6675da36bfc5ce2c138d559b69deea9b9a38de7e5bf91bef93f1bd425a9dc8cd27b8d2be59e0b0878b361ceb69a9cb692b558a6eea770b80d3f0a2dc8411306e973b553707c00eaccc3eb4946ccff829c637aac796c3a51b76fa8e1a53b8e2aabd82c7fb6ccf154848c277de89dec734a3c14b69bf514da4707ca3994eae8d16eb7c83edfb7608296d1e29bc73f3aed13dd209224ef4b4b692e2c747904d39a0502a9ba72a803573be84c74924a8c8e0baf7a860af94dccbaa0d63a3b89a40b4e2f76ac3aaeb299))))))))))
(br 96
(br 173
(pk 0 0 0x0)
(br 192
(br 153
(br 175
(pk 8 26 0x7d8454b22a76388cc16263372971a874bf77674977879a5dbb6178834ba622def8e3bb4f97e68e229db69035233bb619774edf2d9dd48159577b3ccfbaf66def1082932b67cfdbac432bab4cda7dcc9e7c919cf34ee11cabf043a594b48a4aff9a1399ee279add845f65fddd3bd15a68e46cb6c8461594ffc455f8d36df5acd25199ff835fde198776410a79ad854ae29aebde8366d5e74508cdef82b05373f2d99a64f58e0f3cc334b8f27d76ca692b886fe1fffd95cbb2284511c411163dbe114a7cdb6c3b94b73dd5ecba7de699b66abcffcdb1a84732eb974d1cafef14d95290c7bb2f35742f30fed4d1)
(pk 9 31 0x6a514fb7cc8d34fb8feca2e4a6e621669f65b0a88c7b57449ab5c6dd5fb2b9bd3755ccd96c89a63a5e065fd3ed21a79bee9c25a4447917f05029d39d3996dc7b639ebdfc6af418d59b1087b6ecfa5c14b72266c259b9a4a63f1de3fb25d1fb250fa12888d74d3adbb1fda6431dd9b38eecbba141943ffd5a0a3adf521965e6693ecfcee6e9d7168333eccf198622453eedcfbcdb3ec739c785e3deed49764b5bd994ebecf57e69e33eeddd6cfd7b176b767d8e53c6823d0cdbb36bc0cc33f62336dbd8e98d9f4b94aed6c47e9b832dcf9cd1f864ea9866b44307b136ade68f66d5e6d9ffa0d9f1158eddd30cf22d337b66c459a655ead10d06cfb1dfcb58ee64fb5ad8e41b74dd5d0ca967c43699ceb4b75b0825b32ad7fc7c2f0dddecc949d669efbc6ebeda42fbb210b60be6ad3487b72413eeddef10b36af29887bf4b))
(br 165
(br 181
(pk 8 29 0xdeccbdd7ed3d0358ac310c7b2b8ea7e2e5792ad9b23f0f20cc46ef23fa463365ee6c3f2b9095e147cb9c14ac198864846dee88414cd2e0bbe05e310c199d31e25b9bf4c6be95c4a745b2ba8db9f39a0663a7fd9a0bc3e533489b22b3abe82ba947b112dbf56fba15eb6578b95deab59b0566d380be77e2ba170312095dcdbe8f63ec96da387a5199a4a1c747568188f6fbd4dbc2bea0d058ae9c460d67b76e972082b491e5b638fcd1c129ec7d7b28f4a874b52ed257df9fbc64babc82c77eaff7dc468ee6d34b4432bb8b29d1a73421ec3caca1e228254e5b2bdd38b1cb72295cf5bee67b16c8f41cdd2cdd0fd7d34ab55e2eb169e9051eb75f88b04158e9f)
(pk 9 33 0x7934d6d062296e471ec7367f407172ec887e1277df3d0896c8fda0bb17097ea660e414b80f8e22b3e8f69b484734e3b25d9be2ebea5d6ae2da74632971e2292df1d12b5c0ba4c3d1bec3c249617b1193c6de38887908c78c6c14bb7f3e1f9b68f4cd8f0e0b9b74b6682acb7f765da5a99ed05446a7208f668ed73bc2e09369df938b37678cf96082ec73acd2dab5b4470f996a753b9b1761dd7e31139d06cfafd5c37b0e8bf19dd160a05c458a5365f7ffb12e91527afc828b1d0569e65fab98bf2cda0c17d93983b1d3e5f874a4dd258e9988db2a74b9dd6c6968e4cd8e1425c0c519f4845831b6448492f9b37efe3d2d10b293e5756106da743aa6d7edec9be982c79d45c3fbb287eb91fc6beb3407ca613d1c77ff417224f95ebc073ff66c12175744508a42972b93fba10a3c45209a4ef4580a9d2be54ead0dd2d4cc7b20ab4c3065bef62a5e6172b8e6cb76ff99a1766f7dae5d82aaf4ccd2b859a6834f8d2cdc1a22bbbda66e217b50f114158e225b2b0eb090c7de48e841e3daaeb129b8882dc4aeea71f32ee9c22174f96eb64dc82af34a41b4727c5bc172eb295d599b492da994e43a1))
(br 177
(br 161
(pk 7 15 0x3bb2168a367ebc5f76df2bd58747bc1a3d047db7bbb25085bdd383583590eaec412f03d4e3db4d1ecd2bbef5cdf20cbd6f2e0bd055a56e34b9b6aea9d7ecd7d96eaf9b53bd609ce7729b569ee3f178c9a475b21a5ec917)
(pk 9 36 0x2ed49a3fdb991eff94b923d31cb609035c7b3e7df1aba17e53ec23afc7941b7ba594b2247ef9052ed21134bb8c2ca6dbf5bda0c29a5efb99d32984db5f85596fd208796e94ba5ccee14e3a10bb7bec4669bafc7e77a5bf51e217a0adf1d50db9c7a657ec8422f39c9bedcd8453e16e3cf58e6d4782a0c822277d48849f04b36351110da6ac57fcbf57e4fab887af3fef5bdbec43cafcd98c42a4155adf5bb8ccdec87b218ad4b7bcc2fba1cffdd4a0ae35baff743d928ea660782423de8a6ba1e4adbd824cbf74b3974eb7ceed23f4e940f56addc6bf1d04b2b7b67dbefb056cf31ff7dab84a9f1b3f24ff49a3a5da667d04c82a096bdc49fbdd9cf31d2ab49e99b7b1a8a5418859f347a58fcee976914ba7af297becd99bd92b94eea64745c5ba8445bd8d4ffb759504c221afce71085ed1c6f9d17305ea9d9a6338fec9f2beb8ea56e904a5ceee3668c2f56e647b25be0567dbd8c9dd823a0798d9a21fcc4a34ed076961dba4d1cf524c3f23bc82dd3472977e8ddd23d2bafa727c20f32219d913ed365d759))
(pk 8 34 0x114f43afdbd690e9f9973668e414dce6ae2183dda5ec79f6eb4e118bff59f25ab59dc888be6c7c42eb0598ca64f7a3f1d6966caeaf4bb7b67ceefd63a9c5d0653c92874d87f16eafd5e1729b1537d70fb7fc4995904455eda475bd9dd062547a90754fe4fbd3158746799cf8ac82288cd06cf889ee6dabd8f6a71a5e9dc890b9ff47eeb5ca47ed3f787adee6691def63e3f10afc829b95c437e94ab4499ff114ba5a8f7369dd9d5cf7c6534d91423be8dcd367e65228c2368ebf6191e3cb1f98f6192108e98751edf5d88a91a4422e1156cded))))
(br 153
(pk 9 29 0xf1ac4d1ce4c2df07bcd5bb4c6a21995ac5e692bb28880a0544b6078895d62b59c8cb7f9949b2a62de9eba2f4ba9c49a5a323fa991f8e999b6353a51219f2b629a9669a4ae1a68b1ca4a67c8105d3028b67798c3e6218176e75c795f42f795ca4a7760dff2d3512119b37e3dfcc3773dc76cc9cc044728df43515ec5a38a21768432a432a7b214b6d3341816433fb34a65b6395dd60acde52ec8ab15c04ffba5b8d59b5ac7eca1a90d5d30b8c64cbcc14322195911a6ad6c56a1c732ab96f5e5dee8af7c531b11167dc6579bcc4a66d211079c7d671a8e98f72ba666422c2053e7bcb6df23edd334dd5d36cb72dab3e4e5bee3cc1dd3732f2879a570083c459413dce981e0acb575372db8c45a41102c2190c9d3080798852d41adec45b6f9ff0ce395d9f10a5a8334adcc27b0db128163a92dcb65676d9b2b81eca222141abca6cfbaca6ec324334d6fbb4b)
(br 165
(br 152
(pk 8 27 0xea1710d25a7b2c346e7fd4437850128cd5ab741839c6458e058f10ca3a6da14aca17618add804dd37a1da621f10794ccafccdad87f49a7f2516d755b854e3cd24eea19b84dd5eedce9c0753b47077ef64ef288a51d30542b1c44e302c52b77d2dbb05977b4eed20eeba856c3a735695d23886a11147ddabca15b4dcdbc41648f24da8f1df93ba8e083a04d28f6cb1da6830bb14d1d3710d954c64e630d5e23119bba5823acab53219e2579c58409d3be1d050ba0d2e21a6ea668f4b)
(br 172
(pk 8 21 0x71cac2b3fd90fcad6f7d9f5b98ce392bb30cde06b5b9ffbac793e296b71bdc7be3da3d24ee4f95b491f4e0c9ed6ebb109ff41b3e4f8663c3d9154fbd8d2d90c71f4b1a75c69e31ffa7c696f8566f9819b773751bd8e6329ec80132ffe966cf19b2e7aea72ddae32d22b71a7cc70d3bec304be8c453ee4a7ff98fd8a83bb31dcd4bcb9b99b28665f26360a9c6f34b694c4da373e94ffcdfc767d764fcb5ba6f90632418a3e592692eb34b376edec7e9424d96db0decd85ac17307736a3353d1)
(br 222
(pk 8 31 0x4df8c64cc66750eeb421e58e1de32a57bce34b5f5966c80fb5ae530edb8b737df3dec1920e99f90cd387f9a50dd9166f0ca7cb16a96e226616b89f8477310f2beb7d97cc321dc15dd114c754b196f94b8765b988793fe21e4fcb812bc6f604a3f1b34a66fdba5d8e324f8fe6b03b6e07755d8849f334c99615cc0a8b3e835701d8450dbb6b3e7fcf708f5df24f95eae1d96a878058376cd2d8de616388bba15c3c96c6f0ba5a22b7d4b50f4b985b7d6718cb48c2b752c574fb75c58e43)
(br 190
(pk 4 6 0xb5dd21753906ac43)
(br 232
(pk 9 28 0x1be37a8446eaf9193e46f77816536c18773601a265631b2eacfa49863c6f50ad80537a8c44d36eeb16ed2cda0db2e305a4e536ca5bcdc461c6dc0b2d0a5a22a3ae58b4c2d705a22968859f50a8d380aa596d06236e36f8d454ecb7610eea0a5b9d4bbd1ca6dd67bb8c9302329f2890c2675ee934728cd4b052dc78a36e427fd9f6093e6db28cab05ba19fb5d4b53aed24ee998de50da4fa5309761fecb5c0a5acb9a29b364eac36faa3e229d2cc81ca5bff65afaca2269218dd93e5beb8448696e38027464ad454e2e13e48e8fd160cc9dcdd9611c31dfb2092b0d724e862e6fa4e387e160a60d883bb2b602c7e691ed7150d204ee96a1dbe561536c7ebeb0cd754b4b0bead9931b893ecd1d6bb8d254f9b19b998791bd8e11f289d9a5be499ee1560b2b6aec66cec1cb6a5b0f3)
(pk 8 30 0x130f56a10fe96610bb5d8eca00e76dcdfe3753ba5a669923c3a71b5f68754c098e64a5a2daea9468ec62dcdc5b3796e3bd463a70df9b626c8b7d7299d12b9a6e3292eaa7a1014ea5a37b9b6676a2cacd891c09ff2971e44347b7657551ddc33ab6a1e927fd2d1a3eca6ee6cf8dee2caa2e5d3a353a76c7668938938f7166884c8b6d2a59b6cdab1cf8c1de3dd63b3471b166b3e44a5d2d2d959877c449999171420403bea376f4a0e8fd826db3ec7539a5f217713098ed932bb0cd2c44bbd77a51bc86032747ef4aafc175494dcd26105f65769f))))))
(br 157
(pk 3 2 0x6667b41761)
(br 177
(br 143
(pk 7 28 0x8b15e9261733a7dc2da4d1ccb9b95fb477f512861df13f45ede2573753bc167e1db3e565bbb96333f05afd63b2c6b1657ab30b9b5db51b88c9e633becbe43b4e1fe68c70ed4ed77cab73378acd7df1aa9e0c250953e3b941cb09d66b0428c769053bbe40a754e2bcd1bd06ca64616f8d8790993dc4ad767db5f2561fe69cf7492db166eb9e51a9bb074b39976f3791)
(br 155
(pk 8 27 0x142b734a7cd1c68e5e45cb917cc43f34727cd3ba4b4d4168e7054e7594cacf86afb8c2e4ed9a381379be5b1872dd80299984ffd1e37aedbecaa73a49ddecfed07925f7c5b96b75cba6966a9c6a37b3eac971ba762dede0b12a9d9f0d48c68eda5e3f2b6fc1846693dc7e63538d40d05ad74b0db187f54e7594ac295f9b0ac7e6a079137401a199b293e691a9bac139749a56b4dff51f8e2b13e2b5b8592d2f0eed67f7cfdc70ecf753e98c268ea11795889cba58e0ed09fa6eeb218ac6ac7c4aa71f874498db57524d2d356af51c24d84422bbeb3669b1fdf4b94fcba10f7b0760cf75f5be0bb722d6e4faec099fe3a213ecd9d0ead95b2ab942567bbac17423a5a016fb6c3a6a5b01eae21a9d9ad317)
(pk 8 28 0x19af03c4621479856e5bef6ad4187736e1e2526b1cdf69c718ed3dd94ebb3bb495e32f720dc6f92f0aeacd2b70b1ce096ead633e47ee5d458de2b835b9a4cbd4b7dec75e501922ba49580aec64e821abfea7c023a2d91eb7afcbdf66a0c5e0a0b5d8fcffd820b5957d3e5be96908a5a5580584a7e3298ef6718f4aac0fe638eed8c5b05320150abdee5394abac707e06988651aca1e6b2802a1b7b728b2db8cf70cb1b498e21bb1a7984246b4b597a637b3a634cc5c3a8f56731953884755db72dd5d29dda5ed11)))
(pk 6 25 0xd3169706b03c16ef9cc8a5a12b09436be539e389bf303e3d065710ce6cbba6ff5bf43f3dd48e652c7114b76d396e6a6fb774cbb56cf8dad2cafd66d4e833277)))))))
(br 153
(pk 7 22 0x56beb2dbe7acd71b3e07b1c64a58d48fd34161888677419dd52da4cb53b471a7299aae0c89f44a6ad76a58f6e3523fa96c23d71b295b2cff0ff7a3d354f2b96c3fcd67ca5be5dca5e989e56a59d3363c39574e52da386a210d4429e97191b2ac76dd9a27cf6c7e8fd9be56a7126ad71aba6db1d7e3a2b41347a1)
(br 165
(pk 9 30 0x104fc6400d9b44b34cb415fa372dca5a090fb2654f1e191168e07eded123225c78889fc746ee72dc7ecdd714d905972d16fae7b0efe875fbba0e994dc27cf44996cee655ec12448b664199fe23359aec9f4ba667e7712dbacf9ed7deafd0cb49336d87e4596a717017599a4ce3912bb36db445aecb7eabdb356ea1e57941737cc925a57e9b87a2f5d65a9c44bfe03ebb34459f26ffac20c8e94eab82e4f9879e6e8fd7d1d4db56d76f8adeebeb7b44a9c579a65e320da4999ec4fb09973715b475689f325bab8d9322e4cc5f6cd06ad2ead71b3e7fc659b3082cbbd71773750d7ec12ba7c3f1747f3c29b519abde99768ffda201e3d45be223a309b8f4161a6e16a6596873679e9bb5c835d39d762e02f6030757b4badc824fa87b8cad7edb3654c4f2ff2da39cf4dda504fbfc5db2df6b9a3afd6e6d9ec7fe094eb727cff82a6ecf888e9b6ae1b27e2eef0ea58f0719fda1)
(br 177
(br 161
(pk 8 26 0x42acca93ffcba4fb2d6e73b3e99bf5f2a714e4376df37c52e794dadd9f538ca66ac2b99ab80c68e73a6e6541831590652f46a536dedfb1e38f9e4f9defd539eba4d1d37a11775ac2d33e4adbb538d2f1967ec0b1eabbed4e738d45c87021fb7a6c3db6355bb7cfb4fb7b2ec5cfb091efe87e776546e20fc98617998d57625d90efb2d1fa9ee0f4e77d80fab05be0bcd02efd7da2d943faea3dba756dbd6fa1cf71a86aadbd9a3b07ee08f64a42efb30b7ce94221128333b61d82d45b2ceec17dd0e3b4f666533401b9f954299904e5d61136a18037dfb674d3a24fb573a977b007fa47df994e8e7dcdc00d060ca7c12ec74ada3eb89e3f3bdf2b30bb354f9b)
(pk 9 28 0x6ea27ef5ccd6134dba0866e44b1d97ed1e527d9491acdb53ba53771b64790775defb49be6c42b33f638935ad5a5bcb49ecdbeecb0487fa6a75742d0f7fb0f2615d94887b649e92095755ab75366d77068fb4fca49e99b3ecb567d9139ffa1fe1ddd0ff354f4b3b8b3faaeb8db234756094966cc8ddfb2cb1cadcf34a6e52ad3bba8c9a83bae9f01e76bf4efbe3235718b8418f3470b997f6ad0f20966d5d43a4b8c574e3f111a93dd49fa12b87b04948854b3fc52c100cc78f3d29bb3357b3a9424db14b09f8d26abb6ba0c455a59b65faa72dbacd275968d5ae52cda962e3483c22892b819ba4b32c8122175f5693262ff1cf3708f5cc74f819d0c4ad92daec77872787246b713e6ff27515c27ee2ed1224a7b49d59a01a9024b3bae2d297827e3b8fc5c7f8f7423ba3df3c67c9a4e746e172ce9cb6ca5725fdbd))
(pk 5 21 0x1b6c70bafaca5299b9edd30abac10cdbb34adf67dd5d12aec2a22177afd53965ae77)))))))))),
(br 156
(br 115
(br 114
(br 161
(pk 8 21 0x35cf436998b94c365769b38699d4f09c369a5bc5f13cec919c9e1dbf258374304739c2c553a0a32999f8a13efc7ed71d87003418fafb0d9ff50d8a4d01e7e035e2bcccd46bc926b18f516a1b658a73897553adf67cb0eaa978aeaeb6b4c87aa553b660b7b9efe9c7b85fa77a22857a76fdb8844fd929a5cfe699d34c9adf1b29d5bb4df2792e759c93f603c5fdf49cfe977dab56e3a67aa3a31a54d171314eaeda6fa686cc23d699a957d5183e01a5c1b532a926171d6c80f5)
(br 105
(pk 7 25 0x7dddee602d3609f71b24eb795ab74f57401e4c1b350e876d76a57927ae24f2e2e22fb25c5eae82c6ae60e2101898d6b5b83349c6a5bcbfc9b0424cbd5ece1d7b92e57d698cfe5bd5d3462f126218702f7ff50f2fd1f0d89f42ce5bce80daf36dc50ed3aa0ffd6938bd9f2c975375)
(br 98
(pk 8 27 0xc1229aa72d6ce10f47f37bc1f13412fbd690674ad9689af723f7c67572aaf98e422688e4c71aac9934ae75a763e7b8f58f9eee2f78eb528d6dcab2e0f2ab2d7d6f91eabf4639d9d0e3a39edd2fd65ba9c0633baa9d2fb456ab9ebf95e4d33e98e716f26b38cff71d08bfb2c8e12ce7a64d419cc24cfe732d4cc715c67e3a6ba83b23ed64ccb6102ea999c26dd6d365aa09807cc6cc339c1d8b2f88a0a22fbaa303c126987cea511d9364c55d4d4cd7d4b8fe4f676d06a0f64c4444b69b691ecfcc819034382cb783323e9a098ba42779ce7eb22c4b3384c4506df05a734c1f63e86eeb1b1a6fbade9dbc8d621ec7cd19ff053dcfe0fafa07655abce3ab586c4b5799c93d7)
(pk 9 30 0x671c7ceb71d29aa8081f1b06dfdae6706fe4d4a3462656d0e340f9f8d2833b4bae0f1cf51a4c3c42df58cc8b24c138d17cd2f11c53e86439a9428d0990f5be7029a5c494c0f8d9b7acb8b707a879ff91207114be350b8c2054e1b553f80f677ca3e0cf936b9fd420fa3d43cbe6dcb80ce2d6248f8778875e7126a1e3e852344d67055bc673f18b4a6cf28180be413d619ecb27986272ea7751edf2ae7596f5510bff8fd82cb298cf87712f3ac1655227f5fd6df1f4368f0fc2eb9b0a8675a87c5272863c89ad4a49df7f918b4f39849b6791cf032b95e4d25d136cf246cd6a18489a8b7c93c12b509cef74b04e764d271f95ea37b61848de2a8c1e4d67e9386caf860bc5d0ebdf79f8b26e625a9cce571f9eca1867d7b3083fa9c4bde84df3b99fdb40f06d9d9328a306db6b70b80aa97dd62fd3))))
(br 116
(pk 9 28 0x1e70745f7f01f164a4bb94dedc3f6794d82634396e293bc49701d4979978657f5997f2195de939a94755e5f6bb89fdd76f241cbbcc6ad2f86c0f6e05eb98fbd71608bdf74392fe737dc23e95cf710d1351fcb5b4cbe256240e7f976c821f4b6719d48af8b7a21cbe213fa261b27be49d5ec645cdc709f9e8098fce49f6ce493825790f8672c499ec1639d0ef12bcfe73f29e0a7271d86529b8874953624d2addd67f4b94b49e44ada67af1a57cb6a48257c673e5cb6e095e5f01a27593cbe9d80b7dc3cef278e57c6af40d0383e7f6d4edd6df36ebce110d122e3c1297609939210f12d9c397aa3a67e1fc6db4a4ce7456ad6e1676d1d12cbea2297a51eb33cbc293d2fd7f1aa32b91295c1f6986d432fb0d3b25ce92fd270ba49b47be4a43f9398c04e19bb8f3)
(br 106
(br 54
(pk 8 27 0x261277b0f541549034f0c51353cd518d1b9c0b3b02f59549481afb2934a4ab8fbd2a914d579b696b4c1d0dcff90405b4a67f051d0bf5c4d6721ccc3fce2257c3729b6904fe4202d799edc5273b0f990f3b02d1e7af7aa2d7ff33b5cfe73929ae014d5b948efd33841c77ed20dfc49884a6672daacbc58f94398b273bcb60a3a2543153d4269c5ae70f3b09aaa7a230e73ca216d753fe5332a782d670338b44e2bdced27654d60929130f5b4fe22b733bcf16b37cbaad42656888505e18e6d38764c9b206be33f5df87b94dd566f416cad7016d05339fdd7b220c840dbbd7c41ea73b6497871fd8a498ffb3cea75afb30bfa64d51c0da6f08876121d5ee17a51c1354af2c5bd60475a683e81aff2d1)
(br 60
(br 103
(pk 6 24 0x15a50ecd8d6211aa3df72792945ceaf2ce6b62bd06e18a5caff392e51b33a051ed2bd0e0a3c31e9450c6bd9e3d1ed7a98f54594e729baf8459adf4269c9)
(pk 9 36 0x694b7895c3c16b056a0b1cbd02e4b64251cebbce258b3386c0ef6f4b8c5a7586365cb7dedf6a0b43b94b5a19ee0317f298e42ceb4ba516197f8785316d958b56ac52de0b65619fca6221385029244ae5860b5a313b72c4a0cfe062921d2fc11e885e70d84b2e8322dd78a0ea6ecb0c5f0b6607d8273c9b4dd691d0621519384ddf149d051943fbb682bcec752d835e3907b3a07674932d128653276185e93d63960a2c5ef4be12d9944a6bc5256c18dd5778a555bec7117dc0e0cc2705b052595677e4935c247582aa530e3d8f22d7e7ae7054ad64e1dbe0ae0accbf550a9d0498c5f5b262252f784edf1ab9b059c1670b9a5ccedf347944dd919cf4163561b2b87b99a360a8e298a41c382cf73f94e9635ce9a3b705ee4727594274960adc176a7394b5bbe4b615458476190ea414639c101cfea2df5b99c2e9a5173d7b3c17f35a3ceb155ece69eb867d37fe00faf16c360e244d6976725f5dc8e72adfb7b6c3c0348ed35982cf72fa1c0f931b0f64d9d48b3720b54c32d57083cffc6a4d4397ca6889a7f37e5c0ea2fb2962aa94f1f0bf16c9d085372fb8b552258b087ab688f759f9c5fa5917827390f7e28d7dbbd4f))
(br 90
(pk 8 19 0xcef38d78b13de96c4d5bd4b1df557c43cd3c34ec69a7a4f261949a35ba97d4758e83bae9e3d6256f7c87b47a8e8cba3b46be9d86dd15baaba8b7baf5a76e702e77b4dcf87358f3a9c104fd364c6a0775552686dd6bf244f12fae3be4afaab26da7aeaa26749e84efa1adc2761ad42a5b635954cf79e2d820b4794d28d274ed25c9f6c306d6f4b987ae28a7d16a4e26c311eb162ca21669a98f69670bf8a11552cd1a51bac4293943d648c5aae429ea7be787)
(pk 9 29 0x31acf3c58cfa2a1624b782d518cf72eb0549cc370826dec59869a7330ba322fcea5916a4137204d36fc7a8b395f8933f89b4473e7153864f0e70f5469396f0582e793059c72c1137add5de29a89ce0aeb60a2ce4fe67d95b8ef752782d16298f546e1e9b8dbd1606b8786d5184d27b317edbdce43d1054a5ffc9ebf037286ea779d64e62899a94e7e12516fd6a599c4fe1e0197d51b4d7e5ae0a3e49c211091d5bb26d96b9a60705ac9adc4aab2e6719e4b6966923a599fca6f7bdbd6e0b63ed903b87b060c110620cc498a684fc2491b642e1ef780fc32e338894db5be1b06e5d0455b321e104e9b36607a260a5d3770f3043cb7c2e605a7548e524095ab4c82dafb0d9d1e93549977c7b44b6e1e64e4732e09789739a9720705a0cdf51d456e5bd371377839fc45f2c33dd43346a5b7d2eb52d5c82c073fb270ec1385e816a4e75984ba682f5c8252a599cef5b89b15b27325f166e4943d12998a923d0dab582e6677243df9ce11472eb33267546a8c533d53168afc7525b20b20fbd9f3b))))
(br 104
(br 90
(pk 8 27 0x3dbc9eae86e7a525d71999e6943d5bca5e38d5e7269a5873381d4afc45fb74223ebf611497e8fb0e6b22d8a25d0c5524e8bc58767910b0c1e09717d63a6fd472fe764b949d223f35a86fc5779daf0e5ffbce8f582a18d01e3a6bdf8f71487217d86cbff6c551ba1e14d550f4943cd7a10b89e89964789a5347ccb9bb5e1c5ffb60181ec11d0547b5c43c931694aa93cb0d9e56ee477833df9d3ff0353709cf74f2de268d9c94e48f5548f9afa6a5b68ffcdcd37daacb82439a18242ea4893aefe8d18af5540f44361cafd1f0c6d2cd6a1e9b8af8ae9314e542090784e03155377a1b04bec9a13c81ac981c9ada51d5152224d2bce090519564f5af942873a350ded8be30f391a501a9e5d4a1a3e921aced7e53ce1e5)
(br 62
(pk 6 32 0x734dc243c949de09ca5025d1a84b0f7b68b0c3c9744b28ee1e9ada6cf2ca078e7e97591f5f34a7fe3ac4e9a9d95dc2c3)
(br 98
(pk 8 19 0x5747dcc13c9e1cd1989457a745875939c99e3b43c5a79e6e0c5a758d69ba4e6dea10ee582ce70c9b8ecd6737390f2594da9e36d4aaaa28f25d73049d7bc47d9649266e1fd1755e1c4a0e98d5c9e716ebaa896a20ba13a3c9ad28ce4d79d8fb88aec37209e6ea6761ce7d346649888aca5f508a514a6c68d4a5f2907801e170da94cf16f19ed4a4d84dba30fbe8e65c702fb78c9e5cd604d2c4a33e765092ca14fe9)
(br 172
(pk 6 23 0x9731c126f4be1b208d4ce13ca923e61bff758ff97d35cf1c2e0726b6a9de8e3a3aa9fd6e673fe39a5cb8e5cec98e59392a22728e3a57)
(pk 9 34 0x15c39a58f38625539de68cc4b30a85971da6c9d9ca689b9e49729e130d3b8d45d50f1e9d607496d294d50f73296c49e893346974915793cb91cc3bab2f08c1e14ec9643a48e172a543c5ece175a4a5d0d2b92f0877a0763594d4b2c9c3d534230a5dce3d479484f2bee17a2f439ce973f92ebecbe920dc5d112c3071fcf6a1e2f9ff5c75e3bff2983df0ed114528217733e9270539539df9e411aa5ee19ce3d9c3ae7f50f30f3c848ffb3c9a5a214bac73b0f2d422951771c294f38bcc6c16582bd1da523e72c30b825345fb714f510fc34e292ff331d27cf22fb0c52cd7c5a0ba127e6c991269462d6ba76f4ebc370a3c3c807c71b30e6b1cfda0d2e5322cbfb4c79256bfa880c4e654384ec24aac7c0e975381a5317a93bcbf8e2acd6c27dc901c8b4bd56d20ba85fac4ea25704fc3d43e6e3d55003a4e27e6a53b3f813c3d5c73a42e8e827b717e9c1f54d128c926be1e30c15c40ee94d6cb0c3d45e7531a638a2bea53b3d93bca570c39db2cc2a10c3d95c3f1c0d69446c9ccf05b892eba4748f9cea257654ec964d9c264fac126b76bb6b26272f477d181a4152d4ee1e4dafa494d441e67)))))
(br 98
(br 95
(pk 7 19 0xd303ebb7c07576988949ae5213fbcd35f3eeb79a78fd39a7d2609ae5fdf63ec7516b4c3dc79481f988b9703c38841f4d113fee909c031ec4ad357a0cce2113c1c6704e454f9c6731f2fa68840eda11dcc12feea53)
(br 77
(pk 9 24 0x269c4743ef7a5d8e7b97d9eb7aa490f6779accc7735719c033efcc6359d0885ef31f2cdece8760c736ea426b3e98e6cefe057e6ce2ab3a903aceb56a7ff574bea2d71b719c064be50a4ec18adafc74f051ce838cfef01edcf73facd8ec7cbf4e0859d5bb4aab5530e87556b5b43b4e7bd7cadb3a2552900dbda6ec330e069391e73aae4af8336f655131c3966af33a5cb54d7198f69caf7f60b6afac988596e2444d293d65b88e894e75789b238454739838749acf09af4d407f69098e97d3089ec1852f4429e01f9b392ea7e703533fdea99357a795f6e22eb12c9aad23dbda4775b1f3fe7ba5c469cc13dd2e53ccc1f38e58cfbf12b52e6da5a91d8f9ff2f95cf763a3dcce955ef3184e22677f08b9c5bcba9e5820f81ecb23594720611cb91cce2699dc5827b9ec43b4c99eabc21da73b898f2d2c18e077f4f4b907440f1ef93574c28f3a27bd0837f3d4d39d93ad1355e7aaeb1f39cc6f7b0593b52bc88d34ff38935f47f6725c07e51354725c887b5f3090dcfeced363f31844bda1fc51d07b5a64ed5f930bf0416bde746a63f5a733fc380e1dd364d83bd9b5e857076711a7d7)
(br 86
(pk 7 20 0xfe711fe1d9e33c6ca65461baa46897b4ce4cdaf9303e88bef4367f63a6ec333b26f4a2ff48e7af2be9e427206af0ba06e8a1c45b5d27f3380c7fc0e6708903c990f55829383c270d993921101f301e0f8e64984e2583ed4a25339ecc309c68c572cc708fa5d0625a5a0faa34d1f77f3395f35a4e254f31c06ae659104f4f2aa3a62ef331e6f3b)
(pk 9 26 0xc63ad981de85f82a737f682ff1479bf660732c85d4be81e61357a39a583676a83ebd1095edc0d884f51f06fbbfa483613b57cb3080f0c37d7aa4228d7d5e0de9b2673e3b7b28e34ca4e3cdea96c995e425092d2e3b545583da03dccfea8dbda5db555a6cc740de7af1f63c1f4aea59ee86e356f6d300de9fc0f4e4d8421094add2d4bb7db5d4ea36f39fda78e925539fa43ad55ba49ff1f7b5317cae2139cb7b5a20574cafc9896ded6b3272e7f20c1c39a7090deb80f6d03aab3927720be62f1281c237ffd994bd2a83c4d7c9081fd7085fdb457671cf931cbcfd67ff7b7c4fffd47382d0e169359cfa684b35092cc719f9ad646ade4cccf54aec924e47e1c17fffa591a17acf2e764186167cb4ed4bc988e5b5ae073fb93c99e9ca15792c9b23d4ec986638acc0eb560a3524c3cc2739c54871d59fe7509ce7b71abe8956ea73a8394f4b3384a5ec984b53adcce81b27b403b9d9b2667128bc6c7399ead10a1ca5f17f49fa3224f))))
(pk 8 25 0x5f29516b8a7f972e1458299d333aa08be2e2dc95ff3af9c27c3e2d78e1fb3abbcb6e95b94ee4e745b282b1b98176d659852f5e52eae1e2f90fc31ad93a94cd62be3561e45a5d384ef53b4a70884ff24235efcb2cc6f3b14198c5ae64f45b2829a5c12bd2e92615d29ce1e39ec6d3af8299ddd1d4c54516152bc5cc6dac370f62b2996274ccf9e6695c24d8e704272f436d76d20b4cce1734f998fa9139a50aa895cbc8b04b5e2e954b4a6175496b93fee45f0f469d714ab97880bb1ee27cc6a48e4f69ada6f38276123d4eb7550da928647a975b4d8c1b79c534f3fb6b64976714b736e42318be88aa49b70386c1447ad5e7dd61ee1ec5751ca3768ae734308f9cb7524bade8f081))))))
(br 136
(br 117
(pk 6 19 0x2d41d9ea3d6cdd6cce42aeb93a1d16c37a575adb474040564c40f0d4375141bad96c763ef797edd2e2f5140337)
(br 123
(pk 8 32 0xe4b6a6633ac94340366131ca6b98e4e8e2c73ab7da2db6859b77c0e5982c36332a5ad24775c1cd8b4d932f8e61a8dce716fdf3bbdb34f0cdb73b36596dd259c693c1fa9025cc9c3fea14a2c4251c7d1ab14fc65434317b6c327b05c4e749dd28d0b0fe1d95d69bbd1356e6792ae86c4b74a09a52b97c2731b2d276244a776d3d43b7c23a3727b989ab60b5884dfc0b088140c6d1452d745b3e413394db4ee722285c05375b9fd249ecb2bd1)
(br 163
(pk 5 19 0xbf870b3faaa2cb745758fd375129113b9c895d42ab3)
(br 94
(pk 3 5 0x43516056eea7f)
(br 165
(pk 6 28 0x6baff4cbe753444f7012dd2445946cb7320df315defb55509f12dc470e84954843ace6bd74836d08e252a5574ce7719df35ecce20d5698d272da1d44a60b)
(pk 9 34 0x514a2817c9672e52a22521ed6727dcfc19893052d626634abdb2f28b7e11b52dec49b7ce1d81202d165f89c6340985c31aac49e19c2d7adc04d17e4e307ae63ec498cb78d52a3d94c0f111903b26d3295551094fc545ae8a2564c0ea24f3dd6e3253559223c47a097d3516c346b4f6805be7b397037b6d60903cae524581134025ece01921fbcf6e394f3699c9a308146990c837b78814b3dbbe17dc8b82f294d2bb2d6e7b9b6c759b8e4c72dac73df9814970567c084c6139672dc4d67f396e4b810daf8b702f70b85e5b99eff4c67832ded4614b89a4245c7b7c4d671862ea1b803638d8471356686edf0b99f0641e991691d076fb75c671347faeb112abc970befceed3f38cfc339c9ee633dba0ca4651a0e05586b75aac47d0da0d5e9acf96e675a8067bab58ec98c94f3951c9bd9fb89677eeb0b84d2ab745d53a0ffcebf09a3c44f3dbb285c0ead7cb26e6aaa20bd43a39fcea2b9b2c0eaa9549c268b6d5b1452356c36299462ded02f6d86ca8b49dd6130bb4d06516fc4a951368abdcd25930b))))))
(br 109
(br 125
(br 135
(pk 9 27 0x79c057d3dc0d7c885d6fb64dc2cfb4db56b29b7c6436291344b62437ad3b65bdb74824db735ac3632739dcd2a377a3f755505413b695b55ed9cea5ec45a578681e556b8c94c4ddaf795c82e1698270f622232ab0d29bed6ada73badc2d364c3f3b0321a1fbbc9429562434fc1651def23e6de73a06772c44d96f4555fe90a697868c3b451f5de76596213d502206cf2f6d3583109c0333da61ff591f39d622543886cbbbe372c5035bc2558b4a399ed8b68eaa3035d625ea1df03cae41fd56d64da6748986c4aeb2def6e4e2472331af238d423e3e24dd47fc28c97b5836ae11326dc98952af79e845b1e1ae97af7a92d4752a51ea82906b4d7a39aa74ca84b936f82954ebe421d70914b26a63042591d2786a8b474a68f1f30d294d63b54aef79d1b263eb0df8d291f49c3622327dd509c9)
(br 107
(pk 5 19 0xc2fb83710ad61a55bfbea66436559661514a2adeffe11c1fadeb52509bd6d1cc8eea0a87)
(br 151
(pk 7 31 0x1a6c9a3507def2097ca442df4788cdf7110525ce57d208876ad413435ef09fa8e6b7c39898b299162e06cbed3759c9d63e87d7052bdbe1ac26584a55f639588fd1bbadafc231f72df10f197162436772deeb021da2994a2cbbde8dc277497c8211c64a6d33b60a69a930a4e090a9de177080bedd6ea87633989a0da904a4e7fdef5f5f67bb6bdbc4b86bacb7a8a99bd)
(pk 9 33 0xb17d90372f44481d508ceded98f7d07df6030d1e81b916bf6dee33749281c3ee09e1af5965ae5a7ddee7dcd2aff7b0541ced92844cbed271aaaa948e55131876886ad554051bbac9416df49cee9ad7e131267d96b55d6bf09b8cc0c449b92096b2ac48d688e555a325b2e8751524dac61f8e96b72871c8e812d64bc3649a321b6a1d132d7be1d07cf700cf46c3d4d03d128a4d14b583e7b8859f09a5c36071dbf2d6077149c499ee7adfd321a5fdace41689351569ea8bb4679cad4c233c4a614d6309772627698d452f896cbc59d7dc67c921bb6d687bcb8133b07e1d6a5ab26f493a7cf5c7a72c4b2ccf5aa4eda2c6ba07b1d2746e39f78276782aa5ede26a899e3dc9693dfbec61da030d186661320a5d0e93d41cc8deabd039bf44fc6dec23dea91dd64acb60b6ba43f1331a5d254543ade5305))))
(br 116
(pk 8 30 0x39a90a4881c08c94cb1677db4fcedaa2589d19e9d0d3262b726022a8f0d947698f74ab855b44b146ea28f0169c8e21ae433027db3dbdeca217ae1638fc2f458808245476abe4968b786cef3dd6a968947bc22133b26cb5260c3473e940d9e4a4d2884fa33395dbe7591b137c94098f1832dcb3af97b04de0c3486bd07668f6b93ad620964e9c9b90379cd19830d21b3749c7ecae47792b69910d4dc2719ddd492a4a68d4c49befb6b26eb194ba384278be1e36d52c50d725bcee1b3b4b2ca768b05a1cfd27479a574b898cae5f2069deb99ec718e5aeb38c3474d7022ca1a2708bdc3a6467071650da23bd4d450ee5c9)
(br 117
(pk 8 27 0x6d4d0a09c14c63a6948922e4ecb04e6d63c5ab4939eedadf0a3391276263388c8e3af685993d3bf1c82cdccb25c2d175c0265544d8f11197ded6980aaa370499c8933d6a93bde87162e448fb473a4e15613defc676d5889dc3c0b1386873992bbde9384c2a87435c3e6e17d276bdfbdf93a584d09c05be156733d6a449eea43a016b59d452f82f5df6aa7bca860eda5ade296730d4dc640b65df813b9d6f2d67643787a061505426a4a5e4cc6a2a55e813d7191d4ad111626cb52c87725293855f740c0fe1)
(br 135
(pk 8 30 0x72328d99d6aeb546212d6a806323ed22cbe25109b7b1dd6c2f7df9542579d2d4a8cb6b8795d0c5ed989d7b14786cf3b5ce607a06f3b38368bda733dd5c25d6159bf09b622efb868bf7209b3a2ceee20df5ade434e9bf923398fc0c0f703bfdad333cef207553b277ef2fc8425a77d645f0f4974b4a4ba49ce5240dc8100cbab5a65902ad4e449b386db417aaf38945493ffd0c5f6c71a31cacb8905f60a254ab8cc1681ab5ca1313bcb7e0ae24e710360a1ae44206b12fb97d0a5ff109b1b3892b2906c4c4989b11df25847de1a9df0f3882b2a5dd64b3f041950109b684b2eb50597d1e9dc5829a549d0eb68dc018b08edf0edb66e4a89a2a9b82c39e2d961558c3b2a5d6a68c143b64d271f84c644e4357e5fe5346597594cf52733dc2e1e1da1d1b84e9ba4f5)
(br 163
(pk 2 2 0x722551)
(br 94
(pk 4 8 0x7082f9cc6aa06a5df225)
(br 113
(pk 5 16 0xe70570be51ba476d3ce136131b2a4eaaea2565a5d45)
(br 85
(pk 1 0 0x49)
(br 107
(pk 2 1 0x12a4d)
(br 103
(pk 4 7 0xc981c64a65be4bcf45)
(br 201
(pk 2 1 0xef67)
(br 173
(pk 6 23 0x18f3be13f624e709b2c158b2dee958a8a96afc4b6d4a9d5a9941361b252d8b0ed1290bbec26b1135f6e43b49d9cca4a22df)
(br 82
(pk 7 23 0x9509bbe4341db433838cf19f0d2d7bee1e874d01f1f5cf3b84cb4c25d2bae9a4ac5ad67bab5bed32de172c8cc8e19e1a8b69806c73841d4a769733b2965a67fd0e25435d2413bc037080baf5cbf3f1b00faf44e259a29d11)
(pk 9 33 0x35f04652adf39d7ef389debbdb2de12ccfbf25fa4655a05df19d64ee8f438ef76cdac98cf67eb7d87ea544e81575876ce0d32677a4b4f1c34b2479c2a4dfb19ae513a73ba5e73b9489276fc6c4bcec608cf25452a7e1ec1e33f1cc66bc3a68499da685df6a2eb11684bde26af9cd5dd2e40701f5d44e77bdd2eb25029c662543876633ddc4b324840a8159c0edaa267a1cfce7aed375abd96534e93b6da6b0fc961b28b8e773191f39c931b84ee9025a8ceb267bce44932717e87490a05e91304d2535b7d4554673a54360a5bf0284c2e019b6f6cbe8f876b5049ce7277a3709ca2a4739caa8c2a61d721e4ea26b912980e597e09a05f66daba536b4b49264367bb1cbe956d79ce624a6b386c02be7bb265aedd700e5961e45b9ded839157481ce745ebbdb299ad94ca4b2b80baecab53965ab4e624d5c640be739ca467591349467210ddf8b295a2a29d1850e977139c048a4f0d04b8af3650a592738ef41519d81e719ac8faa375b2c4be1))))))))))))))
(br 106
(br 123
(pk 8 25 0xadeeafb9db1d54bd6513be13943a1b16173eff60143908b706d39dfb7a680b2b8a0d937d8a70472a6d313477b1671b6717316011d86ba850f548393b1c96d86a46c1383707b4e2b2a226806dcbed3038e564f5be1b04f45c3c0e9a725be4d825b8db88e8c8d4becfb7cdf02d300a9964b76751520145a8c3454d303b858ead0164c074d7305a2dc4442c62c953582dc595d649ddc5bfa85fc737d2a22e97b5a84a69b604f304e1b613ee0d097ab9084f7f50db7e8bd3ac189d8d93b0368828e77f68c77a20f553b316b110386dbec37cbd00edd70ebf814055305bbcad7f0d81d4440f87ab4c53b339e09d4ce7433995aca6eb0d19eb2076dccad6252f9cbaf16bc9)
(br 125
(pk 8 32 0x624ca5f35f4d5a7b92f8a25208d85c64c48aa2c42e58d69d916b7beec3514719c5854b7e08c214bff9da6bf08caafda4f207c267b7fec21bb5c66062ad2dee58f9ee32eaa5b9e4cda27cb811f6e5e7068723986bef6be5be06895d6d402120bfd46d6a6bc35efa2308c345f2fbb149ec98256afb4bd502d3ff52d62d1cf3015ad7d30b26df555275070046dcd455655244ba47dafe7416e2533d)
(br 116
(pk 8 26 0x760b73608e789efaefb459481d8e24a1d3b7bcbee40d5a9eed3626a94db464422cbf84ad77a3d06f5dbe7743d1084fed7b1095ae7f2586a5253fa5c3b5aa4a78b11a9f69e9733903e7c3e70aff3b89058a11876097dc8966793d25930daaa5d44080201525903d7a8a25b99ffe47ff1d97c68c01aedbe8dcad5defb9c3ccab821b922ac93d8710f55aef6f47b1306c530c2211aabe9632a5f03453931dbe68f6bb97ff70f14dbb6fc9f23bd79242d95e7394f24866ab15895889c7799c451b4db1f7bd1e211909dc3d437ff4a94c9e27f9d632e5b92c79d6ecac9adeaa8f4a8966db12969eeb59fdb4f52e67ad9434ecee32924b4b)
(br 163
(pk 5 22 0x40f850fd4e7758884a0cef3b854be25b993dc50d1296f61a8afcfed7)
(br 113
(pk 7 21 0x7505a1ca6a5db99d82c70516f4d7db84a5f303f9d0d52217c9e775608856b3dd950e869d4b95fb41b6d028375ac1d6721af05837beb50350ef39560c8699cd19de9755438e8484212af3ba1da6614bb681556f86ccf2205b14cf70b2a0cc2d364d2eabd4e1e60a034b18f552e8ea6e4e693829dc3b45a5d23a1a53927f)
(br 85
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 107
(pk 6 13 0x132ab9d2d634b2970d2be76d7725533c18e428e72a871081d8267524a99d0eda7381cfe0bc2155634b0db905a739fc1a74d7b575)
(br 151
(pk 7 19 0x734d25c1da6fb10f2e152a03bdece07dd636c1123e183615c13842e7c726432d348eda83390ce0b9d2c19a58b7e99c8f6bf45a1cff81ce21548d370c5b690e9a0686d4b7b87ba902a2889dc3b)
(pk 9 35 0x5b965893f88b4a86c0341b26df977d948335303e104b9a76f655316ba2c7d26bec97036e212dc28b7c96f6f6f3dc8b1c8e59e46b10f0d8e6bd45afba5a8762894e18b2dfdbcf710974b7e56c9aab255d305bd64cf0d80a98b4cd1db8fa54a4d5ad239ff6f68310a49ee0a0d09f56d45face7c92169fc30f992bf6247d702a1ed39739df8ff54a524b75794b7c360aa5b1f3fac9c3d7898f8274d72219ee4ab7e554d5317d82d1c866027bb04444206e96fe4f75094e52eb21fce853ba499038ea043622d65c97c1f69b7c9a7f6bd10b5a5d7efbac71f346c5715a9eed3d70466b59b6bf1f51eeb07da624d0362cbb3dc23083bec4b9198935bad7bead2ff3e3203ec3548b55210cf97ea52c285fd703ab5be2163efea28ad3a0d0bfc5224befb5557b84048275d46c4598997516ab48b72412ff3e210bbec64b57f034e96fbeaaeb061362cbedf0105aaa6781b443b3bed029a58084d8a657e4f12b8442a2974580fae67dcd0d56a55455e34ac110835a3ea8cf9245ed2a9972742dfb5fc3f9d27bdbcb2ad295b851a8767767))))))))))
(br 97
(br 94
(pk 4 9 0x1bd0d27aaabd2e8b750986f70a9)
(br 114
(pk 8 29 0x36c69d730b89be75ad2383f68068f4376f8d4465cf3c39cc6f5c1b3205fb21d2b9330f4d54a643bd14c2c4d5bec8fff2698c9fcf4235aec72edfda11db2f90494d56cdd47f59036ca8fb31d18d3303cf757a3c42c9a54a67b0e4f2c9f2143de475bad4e734d0fe739ac90674fe278539cb8ae1878e97c3e0ec5f589ae613ae20c45e966abadf9b20da1c9eb1f3b7cae3d0df33af26ea3a8b5b9658429db9e7df0daa95d2e79fabe4b70db6eba863db4cb2044d1fd6a5baca3ecb02adefb3dcb7aafba1c6bdbe98c9a37529c9)
(pk 8 28 0x2d72e956d326c23275d7810771b52c9b2efecaa8c5b81749c8cb2db25900c361917255fc4d6bc1d8916a8c8372be7be96fec343b0516722164da65b98aaf7a67397d735d647f051ff2a3cf71093d93699912fafe716efe9552c375e2f8548fb4c65bd8064d0523d8594b7833a6c42a5cab5935d6fa31b18f62af2f90edbf008ef054580caa9106ff55c217e36cfad76e172c94bec04d19c9eec1166a8826433b2a5c93a35cf38075f0d167444c6257caab64b2387ce1b2fb65beb75263859c2024388d592312c560a1cbed706d6f3af95a84704b64b2fe20f5c04167f6c97f69bca61bca5e83a051b85d9349dd61d82da622aae12dd64a67bd4d770898eb1a52533b8296fb3)))
(br 114
(pk 5 14 0x155441f69a5a832a8c633464b687381f3815477c63531842df2d93d)
(pk 9 36 0x32df97e2623e1cd9d890d2c4c6b547830f13b375df962eec7f691eae50f872c467e18117fb4128369becaf036e33c5f1331efd6486fbc5746de709839540e55b16de11a6fb5a854bfe75f9e7e602c9aaa9081c342a8dd948f86786343ae126b934e0ca580ed5518e5ca5e5ad9c236d0f5e0cc2a4685a372fbd1970d390a1cd5f9384e757a5a8712bee2defd51ac47b2bf1f2c54b1489207275ab0c5fe333dc243c985c3d432256e0ccae93b0c6a0344cbfe650fecc6f797f932cd86bf64c54f6d4b24f7f5f0d04d7f0e2924e666e0990e44aec9adc6503e17a290202efda624c64fbad1ed51eafc2624d2d52fbb7d375bb841c9698e5c868504b2fdcd2c9a0a81b0c4781e069ed2c4409de94bb70b84d2761296bfdf2dc932ffe4df0ac9c35061f35a4349a6def562c28195d971de17632fb06c3b37081f68db86f78332fb26526dbf368995dc287039da70af7d84e4d5a9cb845a8a8d4e6abd1ecdc7202575b9921b2e3b4e7b88461bf6d652cd7e37444dc086cdbd0325d035960af97b6834ba983b664f0aa376d2fb29c8082c530aeb4df6419f7eb222a58760b1970a4e8dc2759a6e536cc9)))))))
(br 114
(br 153
(br 135
(br 112
(pk 8 27 0x194c67d77fd80667adc7fd71ec59948a5d5a56df19f1af3f33cf270ffac3fbc84d6613ac47a3778f9b3e3f19e5b95dfd20a3c12cfda991ee4c22ac31a5f977ec7be718ccf027186b6f9fa3631c19d6630db7c17627efcbb9bb6ac32b7cbe8d6eee0df9d93088137fec77c502cc6125bb3c67926eb12cef624265349ddb194fd82dd0cbce93b179833cd8cb78b38898b7e602f1311fb3c2759ac41a3bbf4ad033bde70174ac5be5abb693af25bd06210d99ef92f551163dfc4fd26f2bec67ceceddba060cdf2c5019dbdf98cb7b15acb1f3994fcbfbc873f9e2635a812dd17ae2697aa84c8b6b95b8f59d)
(br 118
(pk 7 19 0x3ede764c17ab02aa7f3ed4dba13657cc27bdbf13cbf06836ebd237ecad931f9fd7d0100d9f55b5276ae9fccf5aca64342ce71faab7d676e7de5c8695adc121321b1a834bb0d6b27bb601376ddf6bf0a22e5f5c711ff5d93b719326b5e1aa9f6ad45a062732f0c834dd1b75809d)
(pk 9 27 0xc99fa93a76c98660efc050321ae6adeb7c4dfb377ce68c14dd3a49e5d540a8b2102c6c7a5693ac414756f16aac1a4357ff27d88f9a545a6904bedf4b8e829fbc6fb434ae01b7d84336eb105f33eebc7ae7937c82fe7ae268d84d32dd2f886c995cf5cdfca6316b3c8220a45d8b091bf630a98131c77d8b2622fb4186c9a4f116ff6e2de7f019e7535612c122fbad9346fe993939fbba26a7845ce4589b0b17f8b44faf08ab0f48f9ca77fc456b149c86f59bc5f5f6df0221a0d2e8f7588a29a0b265f3f934fb26a3c169393d0c4be06f30efb164c9b2380484b7bc882c9bec9a367304abd061b019f83f4d4d0902d75ba8611cb7fb67e2e96e433edce2b0ba04da9ce2c0baa626858e7653181a0bb1a4bee8047ec2bf31d7e610184f733091f7484d7fc7263984c9c5f99fd04de2326df31ebe409c46cbf0b49ce7fa718320fec21dd0254c6f55078e3f61b3bc6f39d0d5acb7d70c815692ea6738b034b1b53cecb2705916f5fa81aa9ec3184799eafc7773fd37485be1b3efe409d7037881b9702ab33c3)))
(br 125
(pk 8 33 0x3f5dcef367adf7109ea37608639d7480677563fcbc2ffb6eb9fc8f6fd2e39f9cef7c9e75f979e7eb6cabd0d6318c77f98d0336090d6397a0cedabd2e8dd715e0173346e94bac47ea2d568d4c2fb2f28bfa34ff0bfacc6dd7ff3b161dc51c67e79cff3a263fce626cfde7939f62f5fb14c67cbfd4c630ff56ddb7299ea4ed94f5396b015f8ecfb51016c858e6f949ceef3a0d6ebe94cfead7e63468539b482f56df75b2a5c36b10664d86eb93d5e0696f46b0df61d84d7e17f9c14f390b1215b49cec35aa4eb13dd5aaea9dfb0663553f94df2d987)
(br 112
(pk 5 26 0xb784d620b09d95030375cf58a63550ec19ab4a6a717984be32fb513b99de7)
(br 155
(pk 8 27 0xfed41d56e38b4391f126dec16f36fb3ec12d6be833d12e4d3af95f5ccf70d98cc3e362bee61c380bff125c76a70fe09b8b6f7cd8250fbc7fca00c588886cac1dd31b178851ec0c58b7b3881327bfe624d5a2194e05065e327863ea3c825f40c5e026f024cbd036c3efd1a631bce76c8e8fd8a4f67c3b4b4cf61b39b344c333a85bd8dec5068ac5e6fad65f0a7f1ec18171453aba2539bce76e630b0ac2c33)
(br 161
(pk 5 19 0x67cbb2bcafc421b3b99ead3d0ef9cd9a1557ea4ea70ecc62f73)
(pk 9 38 0x1d19112de09439ee5710a06ad73066537dd6a671fa5c0d98e3bf1ec54e5b74bed864f39c8f8138837e49a7cdb95ee3c9dab96ebe26b38063d5a80a3c9aa7c998958c380364cbf420baf091ce99cee4d53ade13806b710d0e8b3ff58b575ac54e76ebd890cc9dc9d797356632d6213398653119716f4349a1ea69f6be7dc78cbb9333888be9bd931099cbec5d6f97df6e905d022680d7b117534bf435e714f1df9ab0adfe4e0be56873d7f19e058a73b2b74afc303d0de243a98af999e341fadc2dfa06b987f579fbba1ac4b14c6eb1593d8bf2fb8ea5e060fc755943f219ec80b1d0ec9e7ab53398c9a07ce7cdf864dfcbe5bc06c681e0915bb985e719c977746817e9d0ec26215f94dcbd9b7818b99eb482a358f33f7c94ceef3884e6ce3679d08ef1645c354eac22f8cb82df2672c55af2eb4d11e03b2212999e35063999e2d8aca22712b8d017f2f22b01759b2fe06f156bce7df18ee43ce306628d1bf27173a131916ce7422162afce05a4f3df85bbf8a56256a3e88a4ebeac55a5bc4267d934ad7fa79d6fba1418eeb53ade1558d50d26a1ca66341bcefd4b535aab752e210dbdb134a663bf3d2f))))))
(br 165
(br 115
(br 136
(pk 9 28 0x4b8afe3ffcf6d5caffb92f1b8af94412f80d1e47c9c13134a7ac12dc6c77b2d6a4f63510e3aa214786e0ce787d9497e691c6bf3090595eca9e6d8839d9bf455474be6547c368f4d38c9a44630a052360c1211d44a8c8fc5b2a4ffb7e25ae3cbf763ec49c6f5ff28e833890996aa9d96ffeb71ffdf22e348b629d0842ce29eb522d959c28e74175aff047cbedd836573c4f0b7e7fab1d2f50ed95aab4755e672bc985f78ce30b6bcd37fc4373d5a87730ffabf8f2885960b22cbed35693b2609b16b7af6715e9afd735b82621dd7609935b9ef540b71f05a4e9e34b052727ab4ac75ed82c4daf39c68ae8f906be7191bf01f05e57173109fe9382ea3c037eadc74446c96946b4f743b2c749eb763922bd5a48fa024104a89feca0b0d81b0fb4d51bdb511ecff4d028ffd347a4896e8cab0e2775e8f0187d04c9cfcd328b0f879c3fecce0918aa27fe22b2641d334e9ccaff29b04bd1fde67933c80f9e64defd367312595eef36c7faa350d937467dc68cb7fa8b26df2b47b1ac16c509c150eaf20d45fff4cef30e343a369a09e9ac98ce75beff17d4efb62a89a951e3d80c7f85d0528e9f313)
(br 111
(br 166
(pk 7 17 0x924cef2a76655730f4c1233dce09f492635fa9e656995db2c487c873fd8db41345b128d0a19e9f43c0a8d6911ac57f8c4d0fca26d256e495734a46b4829ced3e245e1b129ee22b607d2b5318ac561f4ba8ced28c56e70035752dc57d34849860fc388184a5c295a81837fb1a08e96a3c36d34d0f6ad478241bc997d1ad313bf)
(br 161
(pk 7 23 0x39f2b2c42e35b96eaa26e904f0c034f2bdde5b9eed87c902624991f134aa4fbf57da80b44d8c695249b1a34a0f989aa930e11faa2fd5f2d6bd602d5364d13d24e7b4b6e7e5b8d85fb3b66ddf76fa1d5aaa1b3bc83ffc43ab5a6be690b95b5ffa6987f5a57c5)
(pk 9 27 0x2762689eaf244101a963bce33fe216d3dc82020189f4b6591f32f3c9cec9cec77937c44d1f91f00f64625346c93ffc09e0b644f5700c96d2c7e0b4e39304f2c8f1b678131b6313d861464c4df6a1e26c693fce2d191fca2942739d6a3f6767a388a9a9752efcf6d1a13af1fe13c5235890a5ff587fabfdb3f103bf1371c7e020f997260ab7c3df09f7e739fb1a09235ef4d13551b4dde46a0951afd1aaa01cb8f7e5209dee940c2706e35fe46e28ff15c47f8b3c678c3c1245b488fc6f59164d52c129739c9ee36309fd6f781a738ffcf23fd9e5d273a977e2681b8afc3cbfaf4689b1334c8f89abffd1df890a39d5e8719367f58296e4d9f80c55e26d54b8364f0b543d8ead3483e55d32bff4c627abcd2bf78c4dc192be579babf4f12c0d5f59611dcf15a9e96885fea1994fb4d0f82e8c68d4d6293c17412a1e3d9a59e26e5ad4e7eb174b5aef0d29ff5a7e4187b574784c8f97c9300caa1eefc8671e98094991d06c50bd8bfa6ea508e4134dde17fd3f768fdeb6e9de8d08a9eaf247ca555f011fdb8c4fe824aee92ff044f2581ac362bacc377852b4aa036ecf806d348edb2e20dd6e946b657db532fdc4f0a26df89b9e44f2597f960189332eeab67)))
(br 106
(pk 8 21 0x51c52bc4d871355b3c1650dfe22cce7a9a739a582f6cd19589b45de1fe5fad36c2763b05edb0cacf73c955d6ca871151bc9146d64e458d1da9eb136e23d57afe42b514929806f9af46ff627627cc8b30ceb60ad461eea504b294dde159ea5b8cf705182cac33b4aa3892be8794bf6c57abca22c3e4df79d19e8c35124f4c3a3d31cfb7ad15f336c6dd0f018a35e139e8061310d2d79a3924962469f6d178263a987ad18caaf04c5e309b12ff4f)
(pk 9 29 0xdd2d1bb044be2673bcc152e2ce3977dc9e690584bb16b4e74b7136f26ade69771a5a64d0ddb637d7d52d8ed18991f29bfe2b72651e8784ed5f8d5ac11344ecc86ef4134b9cd5c3c83ea194723ec993525035f3f5ba223e95d9f46a5d8ab791c64d2fcdffd57ec50da325e9606b1477a378828da4625fb4b8337c8413f9a69b683639cc5cef5bb7525555e5193bf49d6609b53260f99e07329ecbe65e946e11cef2d6487b138ac0634c69a549df73d7eb4c130e27b98faa8c0350da6fb0480b9d661b4b904ffb172893539de01b2c165f909953c637fa86346e715ccb02d29d5e1d95ce412689eff49468ac2c87c532e1867a6b140347cbf21f98d87ff3c132707b876ba9b1309a26631a418d9e26d8784f2afc6438d9cf7ec5a09b4a13482d3ffc34dfda97ff7a2517bc1f20bf447f26090bb1c040fafb1467df276264ede993a1b8b4ebc92719584d13873fe8a87897b39dc4a66954b5aaffac2be533a4704885f6130a4b86c1673a1d0dcae93a071e37f886ca33f9))))
(br 136
(pk 8 28 0x5bf163ec122c1a0182b99ce8687f86ad8a36fbf31a357900d8b5c423bc0c4e7c60182d4bb0789d1a61c2baf237896c261d65853883442ca634bc9029c7f54c55af196247ed72d958d892828d73cff84caeaeade4e20f694c26af63e162befde8530afd5e4e736cee4f2696e71bff91a9da2c296ea72e1b2c5a0bbe86a1f8876d44d60de4cfd9579659dcb64f5641a1cee4f069e89e47a685887e28be625f8ebeca8857244d81a7709ac4931adaff)
(br 118
(pk 9 29 0x12445b5ce8570d5738c1681a9ecb60d79fe1593ed4ce24d1668d8ada237e6d63098c356c54b95c64269214da0698d9e437ffaccb577368da9c15af8179850f25a76b10bab1370675a348a5fb12af10a2d55d667e5b7ce6ca3619c32bd9414cffb3a8702d771f6eb1151affec110dcce8cc346ded7dac531f122f882bbc351ab156c499e139cec50998cad3a18c2b8df923ebaa81fe67b67e2b9753a89fe7192b201aee3f4394f6a7fbd16aaae60aad8a8d2d61c26b6050b19d4c569da0d547fc68ad3d6ec333c4b79cb8570d870b74682f12be664e2564fb138a3fa40bbe45d7bac32dfe8dc168d23e8740d0de64fbf00dfb1301ace139ce0af130d21a16b6618cb7b6fa1899ccf62bac14fcfb7346906b73386db558af7c575a5b9936b3cb7972d89ad6a0975df8473bda6b161a0d8c26ce371560d06cce8b4181b8a2b3f19ce9cb33d5a636ba797e33cb853a25d0e06c356b4f4b)
(br 161
(pk 5 25 0xedd796bb2e647c65f75556ffebf5e4aead36f31a4a1ccf49d961b2ca9c42d7)
(br 112
(br 157
(pk 2 1 0xb7f9)
(br 111
(pk 8 21 0x52ceec5733af2c1b0374b06aa91a9dfc8af96d362f12cd4b55ad1b4bb4d8a56fd10ac5967741ed3881a1b38fc8fd62cbc48cbc506aa56778fc2eb175ef9b4e636c665b982d63ed310aa95dbe3f624c6034e3f265cb56aa98e97f620cef2bb5625f6aacb67296266f9c46cce636d58aade46599dc6ad06ec54b82d011098dbee29e1975884ce3f4584d795698d62ca57555f93d642f95df7e26568d43da64f62b1f2c98d6267d7)
(pk 8 33 0x6287baba637affefb86ff48941b9ecb02d59940c59e65943aedb8fdf34b16aca633362df035dccbda75a978939c9cc565afa3f08fe5846b32b73ede95b261b06d7cc9c798a07981b276fbd982dca67afdbe1ffca2dd662bb8cf8d189e7960dbfb01e6c69a732fb2651c3c865356e77a0c4d8f427f696abc4421c534ef555bb681b4b131c47e0b5fac6b7abf346b15b83333dd6da1b691d8fa3416fb80611d27049eed37199e8f07d2eb7e6df41bac26b156d2f5c235e98c8973d6ecfb7c26c55fbee56ef4e53995169a1b49db467f17dca7fb09896b16f9ded762556f2190259947a2f8b5df281f349d7975996c47713550cd383310ac832f4acb54d38edcb2aa8b0663adf693afe974e131dd4fb58910b39f29e7cc9)))
(br 85
(pk 6 27 0x34db2ee7fdbe537db6b3e22be94b3d832fdcedc0638a5f9922fee7dcfc426c9b2f5beca3f2ffee3781a362b61c381bbfc7f882d624fb9dd6cbf0a46eb8eec6a749)
(br 105
(pk 6 18 0x325b87dab88fd523799d39ac9f61b658ded19cccf1565e5541582ce5316e76b45993a0dcc49b7bb7319650e3f578be0953112691d7d4ed864503452bee9399d5bae77)
(br 155
(pk 6 27 0x64cd19cec3017bc125fab8fcc67bc423b4d0d48e93ac42dd9e975d2e51ff10c3c52cec6dc69ce0ba86a4e7a07ff4be276f5fa8d49c1750e8683e0a123d11c0369ac798de535681a67)
(br 97
(br 175
(pk 8 28 0x3ee0a68d3582595cf2092eaa349c7d458fc320f8157c456f95c871b2477abcb4d34fb6f9bc3f86b3c8150d69bdb26c1078f5ff622806d312621b655d6e8379373f0c0bd7b0ec41f83787b2772797c68e2df7749f70e7dc682d99ba4d0c8ff12624de7aba523e68d62b27ca5add6cdb8d3624e9a6be1b5bafaca47c451bd0e7a59aa7dded9cec34348b49c6f2c91f3d0df542686fd88b9632c14e96594649a7b7e137db458e9650e86b2d1a7de186d54f57d33c6fe6609896dee374a2c8d659279f3f743ad486963edbef961d0689331c9af486b9c3abf5f11ad06435ee51f6f6f1d934794dac42ee781f5f69a189f93bb70aef4b2df478cba9680cbf5f23c3e4b6d56ed3e74b)
(pk 8 27 0x1bacf9b663b70e86f64630cbb93c6302c699e76d56dcf6ebd0d30f2ccbdf62bee2119332372e8713564228661aa1ff28b0e84d34ac573ee94b2da7755738d52d7ca5bd03d92dfbcf9b6b4dcf71ade1ba1ccb7ff6fabd64a5afaa93ccf13dce45825544247da6df193a0be76dcf4660c239cd9667beeda3bf461306dfa215b8e88a1d54cf6fe532b98763c44c61927beecab214127c5a5a3723edab739c9e8733d96d33bf3b314b1b658376f2f7e36d2db234ac31e9066534830928743dcf0cf35e63557ec4bfda980a19afd952d43def3f37c366f))
(pk 7 26 0x167128b03ed917dba4f1f58716cedf7d9d4382621dbc86cc51fc9f382626a8c9c5f30762d0e1314a68d7949df2e6b67717d1efb6f9cf05543677b3057b4b16862294657927818aab8dd6759e106bc1437627c99d6ea6ac04fc8efb2e6f433fe56e327ab509b14ee020a53a584f03f6a9d8c4a7d2d94ee276175e9893d5ad8962af3badab3e47b8ea6299efdb))))))))))
(br 135
(br 112
(br 151
(pk 8 31 0xe27635d5be567131e55f8d1a0677a3728ebe0f8d18481bca441b5986b3a9dc879941a06ddeb4774b826dcb30b6982a5ca365e17d88ee7e049f1756dab416296ecb702ecd7604eb271ddfacfccc50cdfac47e0b75b8cd6efb2ce4ec6b5e4f709c5f01ebf5e55ae69a73fb65e517c65bdb8f041b31d34c7b504a0c7bfd96a453b18ec4114dcb09bfbef39bfe31e98c6eb02719d78e0c5dc65bb839ef26a060765beed30132d882caef59f7212f17e9a8d49c6ab73498d9c7bddbd2fc5f18f9bf4ce12bc8ce059774b318d6ac53dc0932a6b9e47ecf9ab59f49da6224bb8978bfd6b11cecd2775888bcf767af22474dda73d87ba1d7bda3788bc085ece07d7133c7108d562f79aec72f9aeea36da13a699e9773cacce3abb6f89809dd53)
(br 157
(pk 5 14 0x1272b80ba5d6f93e5d527c546994268f6b859f362975fb2cc6fd)
(br 155
(pk 7 31 0x1c40d437719b1add2c3fb9db1d38adecb49e63f41e56980275f7eb569d76a45c69c58df256e283162c5e1b05bdd8fad68de6214181de89dbd05b6ad66363ecf8852eb5038bdd727588744ccb7936b98d5facea7)
(pk 9 35 0x8d0b7574928e06ac72ba81c128d7c85ae9b31af28f748796728e0919e3436e79ee0715f577dd1f42bb3c9d031df15b5a6e271020b759347e46b15f6c9a697dd20de2e5896dab59c523e532f12653259d88840e710597997de652689b34519970d160a313621fd17d7f1b997aceb327951ac310b69a5f6ce739396754277c72a2dde59933b165a3d7ea2d418bd23a3775b12fb49c4269139facb7902c4c328c3eba024fb50d9535edbe8c0b5fe26589a062f1dc4e215e51b9de4d8651fef6258aaa25a4fd448e32612b037c5b4455f10b1c3c95d275564dba0b46a76fb7bc27941a0b5331add7333a2c0ec997d7eef4e3882f2dd8225f4d7d8b7bb8ee4d0b2c80a3c035d7281c6a8f58c6e64ef240facce05ddaa993939f9946433d4cb8a833f597d273fb46ac431ed7cc189d6b5167105a6f794c58b2cddec11de498ee30f0c83563c65889af258b387bad6ef4e2106de1ac66672fbdefd7707759954f276d1ef76c6f42fdf))))
(br 105
(pk 8 27 0x2f23abf4784d1aeb5798c9eb7035862d7558668c60a7a99de578343591c4fad2fc4e6547c040698d6a9a75e9ddb3995271264f2fb4c6ac30356fae17af206abca6641634a4eaf13cb38dd2d608846a97533ed5efbdd81cbe49f986c06ad48dd375d0e6b85976d19fb263a4d75824428f0509c0d4693cc6af5bb4daecec32ed4c166dfe8be4b9d0d8883f65e7c661fe9a339e9ba950dc23a0ce7ba05849f37c98c5ebb3dd6b117dc379307fcc5cc2325664fef8875c58f97ced86d1a877c98d9356934c2fb4b9ee075baa9593d6401b931173cd1b9959f80a5a214686c9a072f98dfadd1dea1a75ea660978e98cde77)
(br 175
(pk 9 35 0x441df6738b025bcbc0d6251ac37cb3a4e625e7126ce01596185f2f0d46884b6a6d0e33a7abcdb1160fb393d7e217cf185f933cfd41673bb186670fed21a3b790ca5c86ac94d9dd97c7747e1b6392eb35f19f4c0eedd9d85d7bc4347987265f539d6f2b13761a45d63f194fd63dd6bfb339f63bc780db3d31ccfd96bca1ac757b0d4e6f7a599dd763a01da4ecfdd56b64dbe5f1bedc7a327fc42eb5e45f8f7bd9333b683edf2cb3e9a0dfa686b9b8d6e976d07dbe323b54e6268d5790993d9c67a70bde82c4d6d75b7c037b806b7ad2227fd06eabb7cdf42f5f55e133097c037ca0d96cc67c98a94e366674184d1a877573d6a615f5f601b7df2ee4b8e79a97d931fb3934e9b4349a934bc42bb4382dc5d4db63e7cea339782d5e50eed1a26f119da45bceebe67c1a5e48567e705e8b6736d4ec73d59885f6e7a62fd5170b3f389310b26f9e3191f9ef170bcdedf0113c83bb675553)
(br 98
(br 118
(pk 8 25 0x73c735f268f1b4e88ac348f173b0982888473097c0d836cec54d206b273a3d55be3a9a2248f16aadf46e0739c91d16be26e4c99e38442404ebb2cc6c53085e6338ea1af7a3d961b9d5c45e32c9addef2caab6cb8f4470793331d1bb273b30a35ef0ba21af5e705d8321ae648e1e6a3dd1a6c576543b6afeea66f7b0c8f84cd4a9da3c0e0330cae2bf76069db1d1e5f2686c3e33f591ea6435ba43)
(pk 9 31 0x7ea6b2dae8b6251e9773def2c9ce0fb2645b8c12c9b757dbe059cfb44d6282806079ce8d4792fe7112dfff965b412d351f1649f937c8094d49db5f467391fcb73c654d1b266c99851ee78fbfa37d37127e8e8ea33183ecf2bfcc7afd3b8f7ce644d137ce5704b747ae2be59039cee78f72679c066eed3ce15be03c22ca81a1a07319cef47bfa0f8060adbcc53a1ae739a3e6ebbb1d030a30eef7de73aa0d92f95ef6fa3d93552c9d09f53889e2a3eaaf39c0e8b7774a1ac9bd10b5c741f4b9d78cc1fd49dbeab0636f527be54cce5a89664446aa77e9cf8a06f49390c1f6fa5dcf6d388d9f77ff2cb74454ed19e75bc5fea0a2682d276ee587b660e437e459c36a8f3c34842769ac9b8274917cbaccb3cb9efd53b5cd1b2d9cda3dc25fa137ba97308fae78035710d4ec17775cdce68dc63c7eb3a98ee65346ce0aeb09c13931fa23faf95ed9a541aa9ce65dd32d9cd786a8b40c439d960ed467eb109cf1ce979fa5b85f23b681cf44304b9e03fce0eb9cc2f904afee8f71c7fd347a27235b4094cfce8193799e7df19e3c2f17f9b26eaa75532b3a3c89e7133f4f5e753bb))
(br 189
(pk 8 34 0x1ae8bab5b1f5f880a0cffadd1efd308f382f53ce3cf1bcc055efbf141f1b122184245be1d79f9dba57419db6b838eae29a3625bcc42dd36d43c365701fb38c9cc4af869f3a1c0e1b0175a4e47d5a5709ddb4cdb9304df32f0e3dbbafd3271b5c0564dabbaa329c5a26d2786b697ad6b75d93c2632f3b38bbf3ba8ca1da602c98ce5ea611f01ea2cc5bb9d66f1f87dc9fc78c1576ea71fb0d88602a7458c879ddfc6ea26df6228b03e077b7e56241774ddc99e7d33ce636250ecb45993fb533edb564db546b9d6eb396c1cea6ce264cccb43ebab40e7d9d5d8842669012d82a9d1632595569a68b37483343887cecaad624b60755338c94ff46f0363ffc79b26025977c3)
(br 106
(pk 0 0 0x0)
(br 155
(pk 2 1 0x19dcf)
(br 157
(pk 5 14 0x7d9e9b5cf4795f75a62f8f5da35fab779d62635e5f20a696764c6f)
(br 152
(pk 6 21 0x79d1e32c221bad797a352f89993436f78c7adb12d0ecfb0905cf10c1f1357f889a5edf551825ebcac52388b7b53b14eef3add6b67c4232af61b3b4d93)
(pk 9 38 0x7df54783c49824e76e8f3a6b1c646c68cc8a64c5bb031abdecf9c45c6f7e72157a4edf1d2083ee78af0fb43bbbee46c3788ef7d8cb48969aeb10dba93bd162f4055d6d652f00908e2697aeb2de2149c432bb9e2f99847de416f91a743b9156a0cb2af7bcc6e78847a0ebe6d0f87726758bfb45c07ac4275b81c6ab521c2cd2739c49b1901f682e0c40ba687c19a4e4167d5eddf384d9bd84da11e0fe226de5ef2fb6bade8ebe47bd4eb4e3d1b67c4d3263b9838f5ccbd9e4e6ae73c99b5646f06c2f06d301e30cf3b6cb86a1d4e5b5784c152703ab5062107c7438a1d35ba0f6f80fe373c4d023a7139cf3cccffa9cb29381f989ae3b4dd6317d4da19f61f1ecee34e3931bda7863d1b4e70df363ecfba951f9c26c279fac7b932fbe45f766d279f6e6f4fb2f7591b797c9d4db39c2eb36eabdef10caec4ac49e2f2fc196f49d7637d515df38c8c2b57ae7b99dc03eca76cd5965b0352388936eb58833016261aaa657732d6bdbd86da68c26c54690d6327827763daf612d77b36855bc585e0a5b93be43b7967))))))))))
(br 171
(br 115
(br 98
(pk 9 27 0x277cf6faa37cb745eb52d62c36aaeb73bf5932682827cc61dab260a3749fac65722cc6b7b3cbcedf2b1ce93bdb46a7993496098c844b26b54626cb1a6e5ca6ff35c9efd5129aab75279d8d22f0b94819bad379dcf5e8f2ddce5d5c26da6bc8e65b4a355a73c491f5a9ba1467f9cd705c12a34d1ff51ce905652f32e0c4f05dedd607958cc3b78bd6fba41b3c4345d1f42775b9936a8d186d8b47d519b7acbc275b87daa55679b7265121fd3a65458ab956a0a25a3cbcff75be54e4497734783e218847d73d06df0d807cbeb935fa27e0857ddc49bb54ab44a8d820a738eda982cb7f9facbda27b18c7f218d35cd2755052f2d5ed096b1f5443ae33f799bb821bca5564d47376fa374e90b7ce7b9a3ce764cae3526d68a39647144a95d67f825f2c1aaf4652fda28eaceb13582cf49d5e1b7ff1a93f5c49ff4280d9cecb3e95cbd8256031ceaf27f9d4ff7)
(br 95
(pk 6 21 0x117272fe6a7278fc26023d8934cc0f31f326bef86c530635bd9cc8bc5278eabdd647e5c3a38bb730f287ea646a2e0c2b17f323eebf385ef9fd)
(pk 9 32 0xefe653556249755c5659577cdfa734dce562104fe5f70a7a228cde85ca217971337f7b5524719f242efd26b5ce9960665347f719f8a55b51ea98d31b9958a531095bef2704fe47a33e8b5c8b5609d4d8261899895aa3d6e097f87a269a3ef8671e0c6e09e4e40dae4be53d29fb6569a649f8cf89b7d8209d5539e94c56136fa9d893d29fff0eda8d3f70ba377cab8ff14f15424d249d4ecae053c6305cc2dd3d5153bf53d1b9af94df533ee13655626a4ee2d1371609fc96f5ac6830d7596578bdd1150c26830db7c2f2edac57dc0d0fd27056a7a25d7c40cae744544120261326fb5f4c20f825d3175893d71b177527056c90687cf45c7a2603dcf54970375cdd27fe9171b982c62dd59ced365bf54cc5a716bba637eb15f701f5524036f6136b94c2ff35e134ff46b12fbb2cf70574afd05a67873134f97f38c6c996b9544bc51130d83e8f6d2d54dae2d54d2fa604c40888357ada634d0e7ad4c74457d87a680a3d9339c445bd85b5d29700c36532f28935952e561d6983e819ceae018b85bca52f86d97f47ff9cc4c6847c17779d37bd718f3e2224f57280d97e5fd5b9954e49e74592daa7a535ae58e1eaf5bfe42fa7eb)))
(br 163
(pk 5 13 0x3267d172fa18beeb52bb125b65a9d59a4f946afd2759)
(br 155
(pk 8 34 0x1277ea0c28d57958a8b65f21d057cae956b1ed5ac56f67e5ae482d3fccf459273fc268b46a8b2b2d06bcafc0d34a1a0af3a99cc67c347ee7b6bf516051da4a4f2e0fc3b512fcebe49ec5569fe920b73e8b4d39b2c0c55a692b04dad9f1ec174498894dd205b503406f3658ae7eb1c9e4b6ac5ed9963b24e6f14db2e1a2d5b61a45e58930d9a525a65ed04b7b2b11fca869d0eb3d79137aefc7eb1b2cd271b9af2747f2e3f5275e79e4d6d569a31bc0d1fac43b434936b5d2fc71cec2f9ceb268c6570eca6df2b5ae588bfce718ce71655fc9b6897871852fa7)
(pk 9 39 0x1783fb51d0eb49dc3be72f8ae79d86c4dbad5b5a6116e98386b5e6b104cc4acad62c6e9dd6b0d3bcb7990a2c593e65e41ad6b53b93c0bb2cb2d9275bc5c3a29db8c9e777f6c2d5ed8337dabd9ff09884b3f2976c9fa2cee69350bd434eac09e6416b2cee8699eded6b2d65e75f21d8b86765551e1b11319656ea16d017b69a3484d735b0664f625f77d86d96593180bad6e5333dbd87697098d5793bf9e34a7059ae93559e7e61da2d8a3adf5e54e16fc01fe74781ad958b0c8b3bb51bfa159da27f8654eed5347d01328d14a9709a2c422beb50f6595d457eaf0bf4ceb91d2d0bcac4d2be782e945a7ebf57d685f518c68f9d1ff86b75087f812b8bd23b4d42af10afc3bdd3287fbba06750c48f99e6346ebf09a355e1db48e78bb9a341a46fc8ff17fe8883237b0427651feea8ab426210bc9c1de7e5e693ba849e06bf5f2143fd5e77bf57e039309a9c9))))
(br 174
(br 155
(pk 9 26 0x53b726af2e2537fa878760ac316f67ca668ebcb3df3d569b65967d7d574155c18b7c58ef26c0ac163e5d97ecce9ce0d8354f5f5e4a65749d872e0a6cf7fe28169730c75f29ebc8766f1a4f43b0595c05693ac5034a70d02c4faf18e5c5f22afa4148e9d86fe25326c934c9b7e1fa2cbc9234ab3fc8fb4cd196f27b140d269161d82db82cf4a79604fea9c05afc3ab74d0bd9ec8e1795ae784db5cc51e9a6d97d8e40c886b7d5618ead47179b617b7b9a4655f73e227a7bab82f2483e4700dfb3304ceab5cc423b75f756c336cae8ba7381ee90bd5a6d81e6f2770d1ecf73d0bdc5867382d765befc6dfe8483a14268f15f1c3522df6f65dd6b6cb90d6d5da4f4e5695aaed323eb5058933dc533e71126c7eecc6048936797f6ada7a027c6ad631dc50342df7e161d81b2ccffc994bcb55d82cfc2be51fc9c93d398a3b7ff3)
(pk 9 32 0x3d209649aa167d852717a0df2df0d8c9a4140eea374f9ea64046f1153b16f0b6593d1e2fa9da3cc2c7af3e7ade9f214a1b700fa9a76ebaf1bcdbc9e0b6388b06e59d38b795cc2bf0dbe594f46f5b8bc4541b905965f5929f7c329aacac64530a9988a3527b1765bd9dc0efb17934fb1bc9b965f6fa0d7eb39704135dd7dd8adf3bb7b114be8f5bafd67a657d515ed110ffa2f64f741ba669da1ac520a9d2e53066b310857b3ed9b4298df613f678c44772794fe4329aaa2e24ef5ba220cd95965350bfc8b0bf164d7d9f71fa4eff758bc2b3fea5095b0dc4c28739d8a2f65df3aabd1eb317bdbc0ee91b7a5729a5d7f7648e4786d6e5b00c12ac5acb5e50fe76e940d7e67dd876a73bbfc6eab958b3bb3dc6d4e2b4dc334e1db22b59a9c0e87098ff4d0ed0d5faa9de2c44152e53acf30ac5dd46a4f04aa8aeecff59b4cf75f95c9a1b733a06abb53058bd5a66beb4c15d5f77db9aa9dc7566559703888c9342f24d91dfd))
(br 157
(pk 0 0 0x0)
(br 180
(br 155
(br 136
(pk 8 34 0x1c56268c0d43ad58aad10f10b8d6e0798fe71d1cbe25e2cff79c0f2ff9e1783ac5f2870993da51a55bb8d9e411a59271843b7046dc1419fe97ea508443c0f5f4be414903859252e075adbd97c08b5e084b7c45e3ef931923e982de735123808f248e3b78041eaf2ff2a3d6e7fc44452f9040e3671ab92ecfab3ceaf4b8ec223fcb7971796e96dd97e750de251d624bed19f5a713fc1ab51a30b0eab0cf05a1c1e5ae4758b4cacff6913b0a97118f38cda5ec7cc41bc83509b8ac661b28cca6cd1b642c7ebca1a56f920d3de90e349169e458999e92563497ddac50d5e58217e585e425decd1)
(br 151
(pk 8 36 0x9e1f36384e59119738c185c05e1ecd581a2bb5635a060cdd658d792e71b375a78cf2b098883e06b3eda32f35985a47d5eeb1d20a0c8d17bb1cdb5a61a5de3e0a104ada46adf7186c239b6470495c9eb3398b846c70420ed588e9c79f3c0e5faede96e56436342c73c339df81ab563828475781c2e0b1d8aef2369cd94a94133bbf4a3059e9648277ac50e1dbac2ebc978be7a22876bc8d4ae4f08e870590562070badcb24273058bc425f2fe0cbf179d0ef4ce369b99cf0c440e5d877b4f4fc0465b3058858afa358836823f3b6779660b1f8982fb38690dc321f2c41af25d3d6e590ed79a265897ca74978d5898a26099a3bb12fc59f1b12e77acb33f63e2fd8c4e5d859663509c761956ae7968defc45035882dd65e65acaf2ff)
(br 161
(pk 7 21 0x2feb5e4b798ccbdaaf62b0c5997af27e1d68cb3b763e4f538764b564260b3d19f132b0d87761e91db4caf4130b25bf75a96e9695967c6df19f23b4c973a1dffe68c0b1b3f1a4caaefb87fbd97875cf67d4e2f0bde84effeda33f9827a6651b02d694177f762bb4d6259bdd9)
(pk 9 30 0x19f4b99eb55985d62276bcefa47049a562973f0a6dff114b25f43f7fe47d96bcab57c4519eda8ebb7a3d4eac3ff9f4baedee35de51ded925ceed37b04834bc89702d33fd9f6500b1a473afd53b2d1ba76f6c4558a6622bf0765d956a0b209643b0d9467b4bc6d5622cbf881ac3868d373d2d2bdd82c095fc51ed966ff5f7a055df13adedf7538766333cb58cb87332b73db43b37b3974e83e5d5a08fb8df9d0760f2f7167b69ff56addf75d9a53193df21dd983a5e270be3c2ceecaf2876138981a32d9da96b0d3d035bb07b7c44a336c3cf40d6d13be323ba956ad26c3c43c441497dab515979ed89c74cbb34c97b1e22f11c437880a765c692f03486da88b9e44ab4f424bb2472b0a160bd62135bad4d274d296f2d0e8d888e3c1dec2fdf1b25bec4d4b134ac10d8d41e5d91babd33d3f19ebf6dc5072ee50bdda3cd2e788cbb14cbbdb2c65e36665c7c0d6d22deac4bb3f7ca9c1b2f0585e270bd643b7ff3))))
(br 143
(pk 6 30 0xe65e56179080ab56eb58ca5c3bcabf09abc7d58af2e78e996aa1adf479e74902c71124e588794f07d42fda51777cb640d0d8ad16bf7a3d2be205c5)
(br 163
(br 125
(pk 7 27 0x11ab117bac272b578be577d7181895d6257c5820681c43c2765179f37ee60b34bb84ceb579f8ef454e5fa79e7346779d1bed1aaf3cec651137dcf3f12797e13695ffcf3e095be427bfc5e5bc16758995fffcfeecbf515468d34c347b7cc0e86a354764af435458aeb65afc3f73e26317b04a338b)
(pk 9 28 0x165bc79c5650b719cfee5768947ac7e09bacc62717dd89b2ee06327d9fe13a76eba72ed5f6a5b1feee2f88455a37621e8858d22702d52944c963c51e3ee88983347db32bffa88d2bd42267de528f5dd9544e8696c5e46bbe58031132ee895298fecea274a32da9d0d147abb8ee670c21eaddb9a2e8bc650d1ffc86528df63489dccbb8f562ee88ee32ac710b2b7c9ddfe5db19c4bdff04e01e2605f53985afb827ca34daa2e93e85e734d8cc72f04a313a179eef8a9c64947f226d8a869defc1f85a9d0d3bbe4b1af1766a573dc36bc9dc668996fedc3ed58840faf2bedd1e75a21f899d777b21ff774681e8f319440a9cd20b1dfa8f71b2b8eeb6755d9dc4c2f84e8e28af2977e75e4635d896caf92b7f8ef7ed1877565fbf45f0fcd6bd331a47e0f2bd7e9743f746fa32be863dda321c567ee7828f0be7fd630e293b7f98c3661d9e17e6acf7d9fe68eb4ad8ac14ec4c34f5979cd545e5f7ff2be2552b5f5c6ad3fdc42ec747abdd8ad6d7915e170d8b))
(br 173
(pk 6 24 0x32c360961b8c0fa2eae785c656a67ad6ad4b5c456ae097ff3dcd29b48b45a6a16fb9ec72fbec2ee241b684cae071b60ab56bbb0e834e3f901)
(br 151
(pk 9 28 0x8a343889bef7633d6794271f9669e5b6097605621d8bc637718edd0d12e635dc695c28ff5985f3192f2612108c19620bac4eec706b192ba1adfb31a81c0bd6beaf27de58d21f0ce9977b436b761ab08362eb318f60fb4ebc0df15a98c0f21389b051a4f37dff760934c476f60b5b829472bbf03a17dd8f2dec0d1176a34bb1382c68cd0566106cc270edd46abc9a37f8828ba0e11c12b7fd0e93b1cc744b71b7b03c3b3e26412ffadd40baedd95eeaedad4214f1cba5d8db7d5d136262ceef28afbd83cc1826b37dd8a3f7583cd7ac651bec432ed2ea1304fac67bdd964f346c33fd239c79f7b7ad4130b02e8482b14358c633231e0af217dfe0db48cbb8c63b045b32de76d3303c779db625620b04c19dd6a68c77e5d2ce1cbf51cbf26ceb108b8c816ac3b0d21bf63f5e43b752f08443cee043fd9f635f8fc0bea32bcdbd1)
(pk 9 34 0x4197ec2b111465b27fa9d2ec52d876bc9dc17abd6675b442636599ea12fc1cff1d73ca9207bec47c4c837c48fc572b6929e341d4baba7b68e32f1f84dcc9e45df95d961d27b0cff2ba4afed4c627c6b4a1fe28265627b4d08ac0eae93c840748eb76258f9eee7be1ffff166678981c076d837d8d8fb612cd5b3ea706f6d787e59a3efbb7d86294d18753c13a629767c3fa15aecdd9b2668856262f5ad25f72d85dbd81e6319026ad6b318cabd42d97a38169fb996d8e173aad718767711d307f76bca4b6810343ac025ff567ebf494cc0f10d17e87f0e02c105ac7db3761adaa3d8a635f50d3bad6ad190b0a1aeddf107badcf4b2e56652795b492f7eda62c8ec7cbbcfac68a1a1d8bcee320d9dc65b2c36d5d99e74bb6cb981ead6f6c7111971e98e33563888cab5be041bbc8366550b150d7d909ff2a528b188809a356a3dc465790b2df50bd23fc8364e88a1bc6c232f9755e4ee972d85))))))
(br 155
(pk 8 27 0x2db03d5ebe0f886c753173c3a3fd3289788dd8ffd5c02a21def8b73f050b0bcafdd36f283f4bdd8b9fa3fda05a8d88bf3a355be595d1d02cfc6aaf5bc34576c8bc7ebebd1ebe8cff069821fa8dd82d32cc65e5d858d2bb2765e1463051d9a6f7ce27adcde7eb8c0b09f5f76ca23ba4b41af39cf3e976f4a38673f1c353d098fa2f6383e5f1d5631c82acbba22f0ecaf92c33ff4cd35709f76f38bc0d087ff767a8d7dd0d2ed1eac2e027b81abcbe415b4ffa7)
(br 125
(pk 7 31 0x1b2f49d6e4cefc7e41659ff886dd69d153afa47c0bdf2665e8f11017d87f5e6db1c14562e57fe93eec7deed4e6329f8caf56be8bd2d19659dd0d7a1d65ee6eff20557a3576924f53bf41a5fbed6e6543f35893c36cb0ed24640d3ba1ad2179ed5)
(br 152
(pk 5 17 0x17f1f9b4dba4cf6df8b7f52febc0945a0c2be42f9245d38f6a88b7ae646edb29719)
(pk 9 32 0x1f617557c96d7971f507a2149e883edf05af67c0d0dfb4af8f02ef4c8bea2747ad26ccb94564d3c3562be61b19744d22fb19f6c293b692d97730d9ef9c0bab29de8761b6ca2d54b244a2a1bf0c74648daadcdc699a9d54367aa25ef465063d8256e8d5f9841f6f90434def5a257eea66a703d1e21b9efb6d6098c75a205cc362f3482858363a0b9788b6a9df27aff19e7dc683d4300d3b1783e8f10d867fafd8eaa3ff9a4d0b4c4f6eb4d24fdcf3ee2e5702ebe7fc429db3e5707c8f0956414b83f17968af173a1d021ddf1a60f6eb7cac2e026cb8d8fa0836b73195ade6f6286175e13bee738e98ce8fa80f37b5bd3b00cd4a0f8ebdbd164ee49fe09f580ccc13e615c36af6fa0c4221cccaf7a6e7df81641cf8823a5e3750ee70fa168d6f97eac07c9c73bfe5f84ebc4389a78d3739097ff77580d38969ee617db7c7442362f97a23983b7b9abb9e22511734d592eff6792f3b63ecfb6809e9bf7d0cf13579a7f625a761385827d67551439f8eb447397bf117b7b0dd6beb1f67db4f4047e56d2266be8585c84972b2deeb6994757885947ebeb7b63eda02a25fe7ce8a216d311016d75a09cc2944e7965fe7bb)))))))))))
(br 174
(br 102
(br 112
(pk 9 30 0x2b07272b782763327745a5e497c418abfb381d2a5beb86c1b6b9cf15f9d1aecebf0ed2a5e27b5ccf1086c15e2956258abf258b77f6d89bb4c7d4c4fa7059e81a9bd6f3bdc47f1140c2ee3be4d1fd9df66f990fddd8afba84a73a71e3054bc5bdc89a364a0dad43b5fa85945e33c9116d71a54a754d7328a8add75f46e697f415bec5b25f097ce47b945fdf6e86d9f33d2e1d9fbf444ae5373d7ee350f522c8b33e97b3196dc5f70bf28cf4ba1f8a82cca3f05b897cc611e4833c93f6f87621178941663f6f08557147136f49d1b8a7ece59f1ee362252f604e1927e39dadd6f98fa8c65f758f15ace5fd71c397f4e10ab8b144bd27edf8159ad7ee27bdb5b7ba472cf318429a70a55be32637dc0c65b574beccf01712fc9753a1d0f464ffa838818564a5404fe7a65aadf03db4b612ce98c166f1d2fe02953d37d7ddc391c8ce7973c62d68dfada7f7092e8e66b49dede071b4ded749c261645df9f69a46e2a73d7e9ac8f84efb7497ddcbf3b4f4b)
(br 98
(pk 6 19 0xc6e3ba557f1fa5edbae5bd78ddcbd4e8a597ade54eaa943b8a533d19d2a1b7594cf50d0bf5dc995dc260b49cd722f9)
(br 105
(pk 8 36 0xe1296596cd692eb05c43bd3b0ab8bdbedc44ca3c0e5f1cb5f74acdb3f23e573b87f0d1afc4e5d6747b837c2d72b2f0862d786825c2af25d73cdb346745c390bd5bac051b9faa30514ab708417d903d6ea5992b91f0ed1e5beb964f73ba696e1b0cb3805e25664af5323ee7ecba5ae63ebeeb31a1d55fc00b84c9d05459fca6872ca78be67fd1fa68abee758fa5cf729719dc3b09bac8f88594ae0afd0dba4fde2635ac572f438de22075529d094b0ca1a225f7e93f642cb7552995d0d0543a966323efd5b00adb9f9c95daee7bf5c7664e33fc814bb28dd1e4d3f48e76cdb6e95d0d23e72fb85c45c6a17e98c0eaa2f2ff5)
(br 91
(pk 8 27 0x9723ed92cc58bf823786ce876aa533d46e7705cd92fb5ebc42220a1283bd722daec519e9e7467b6f384adbe2217f7b646cc5a68d7c7cb7d90a6ca98dad70ede6d8d444361d9ea68caa8df82ef3f1959cad2ada6d216b979544c9d93d82216b8884c57b851bd526b1f43b05de0ae923ff2051dea19e05eaffea5b5d3b179f858e99c12216d0ed5445d4b25350c36d73d7162a767ef917a371be1a09cbe0b29be4ceea86827f5273a847b5c271d74a4f1645c6eeb0597d2d2a0ac1a714ef5b4af172982c0f748bc6fa1)
(pk 8 33 0xef1564d5461dab555b58a6312965aefb3b94cf4198a50a82cb66709be4da9e1b6e889846a5f3de652ada7756252ca5c0ed74382ca6055ae0a9a0b43b13b20d96fba35110386aadc6876f97fa802ca2ad70feaebde94b1de767629b122699eb0ed52a9f34b0a9ddb29771059fdae6f3f0a65b26815fc2efb11128de7eaae342158ab8b5e4e7cba97bf40eca9cfd73fb282f8b14ee86aa94ce2f4b6294ce2be54670ebf8d5f703a1c42595677128e2ef7a1e929643b3ba1dba7f37b68ce1fde8a9343b33ea867af43aaad94c5616158759c427a2aaae32cb043b1abecc2530d06dead7782eac16fbec8515b6a475b94f5cfc6df4b098ca74184fe1a5f6543818894f454a5bb997ec1663509782f5ffd3664f1621a2aa1055782c6f75a7)))))
(br 96
(br 105
(pk 9 39 0x16acf017dbee75c3dd68b10b0436e6bf0ecf746e7e3886ce965fc44e3660b6595cc60ee1a375ad43cc2fb7303cbee337a4e0a0d95864def74ae7f135c3d238c9dd2e02ad7e22ce520b6917c9a09108c82d95d207b1d96bf0d95c6f12d1b8b205cdc445667ba4e5e19251a7f4722d5a55e4f7581a61b905d7149d5b9f33ccfef667c2d45891d5cb98c9739b724f8f86f1d8d21619e76cce2fe256ceb8d271978383f17b0c432b07d1e2b52fb82884365711737e934fe93b3837c44a0705d080436571bca95cd66220ba24d5a7ba4efd12b89fea8320a76d8e97552856a6a5783433f7397d86c8b49d9d827e570e764decb319a437ced7ea619e756c3fe196b2703b997daead552c8a55f99cb7f22855b0df6b349d9663650bafd1b8895c0e5f26aa8eb98bc4a5b7ef5)
(br 98
(pk 8 28 0xe4e6392b92b74e72f1359d8a22a73481cb2cb0d99e0b1cc174f4b20b53a4ef9564ece6733f9ac44e749d4e24d5180f6101ea8c14174c256be59b2fe4f949c753b671a7acbc30c160a23ccfdbaf7bad27b7d7195ed50a39fc5bd4d39d2ec72f05a370be9cd7612f8cb7d5444c6c5099ddf213a4e53b412bd04d860ba74b934c7e60fbad8a2259ea0473a3d59aab1445f2c3ea1349ebc93badb4ffadc4ac326fe8cea6165dd6e11d9445ae7e851a44d66f91294d277f)
(br 91
(br 125
(pk 8 41 0x9516a5f5d1c5a86df327913625f9cecbe351298f2a6d83759d56eb86cfcdbd21d98c571b86d3fb57a095b42e7ff71107eac3b5ad4356a0c45b42e7a6346eaf719fc83f7ac51904361fab0bf6add1b95d86c51157e79276df73291360b110db2df2c512ad6953d2b8762646ef9938e333fe25a824aec35788adfec1fbd12a370bb0c829762abdfaad09adcacc92b422b872760a934c7cc09136195c045faf20a1da4950a5bd38f4ac4d2fea3d7d95d868dd5ea734a4eb7736eb144426a9dd602c54377bf2977ea550f5432957d9858a0aa63eca60a7e06d59e81efb2b97e544465be06cfc0bf47a2e57f114e371476397c64369995c12e3cc3bb4739546e0a36fbf43b318cb8cb917f7279c527251e84faba50ec5d9)
(pk 9 35 0x1b216c099eb549d1b916fb62b7d6afb92e147b67cfc7ffb426ce1f9422ff20fd5ca861174d36477abe62b1b7e87662a1c22ebc6a217dd0efb0da37049fec9a54c56d9cb22ea9f629d97a1f9287788212b2bb0ce8766915ed01aa6e90fd3d1bb88b64afd733d150295fb2440226b9a3df6520780b3ba5b4440c4aefd49ca65b46e5e2b148076d398db21315cbaab2cd2013ac51eaaa6888762f12bf5cfa85baf0094db56e295d4aee6636195ecba4d2c12784c5e161a5d40b0555b58a9db2c4ae2339d26b9a3709be44564f9255a4b2da5349d518a56cb98945e6f05e2ae6b76389b09bac150eb53f1df863525c6df8925e556a211a87f87164bd2f609f8cc12e838b2ced279ff1086dbe353f4ae3e4a91692bd20bd2acf5f442350506201cf84de09d49caff931876ad058c25fa73d0569fb9a2ea9c0326d96e92f30ce82a271d1a9edcbe2570e6b07e2bc49d899519ce765f56276da7fd613b9748e870ab7dc59f53829daf2dff4c7db5e95e6f6916a5e0310aaf61b8c6e0553d7))
(br 77
(pk 9 34 0x95b37bc6a02cb3d03ad68dd860b29319dd85f6af5b8ffe151efae8717c8405e95d0607099df6461a72bd6ce26f49c6d3a6309ad6b72d9dc6f7db48257a5b65a4e0734a9dcc5e576da15536b385e691ee744217abbedccd7075ad2750b15661405616e81c2fa749db237aaac83f1299c626dcea4e1da7628d75d4237b644996e5cad6d227350805c76a1d273b96dfc3778cb697339ce9395cfe130ec42d7d91bd4c05d71afb23fa0dd6b1129b56d3b6fb82f3f5946e3fa687e9ece17c3a4e6b85b88d46d6749dcd5f4e2cb3c697719f2c593794f66029f852867173b6eb05a6d9ee4d35d852a7e6ef30fd4808a82a034be84d7cb6383f4b8aa86bc6b97e08d4af2fab8ce0abac6bae0fb6b04dbc4206b9b2c8f7f02a0d6b95c2b48309f8a8d55ea147baca404e62f953f8858257b33a17b65aee6a71bd42b37a0ce2edd1aa5542e621654394b2ceadab)
(br 196
(pk 7 30 0x63a4e8dcae51c121bb5e125a96e77ad0e0a3d89b00cf464d2ac3b26acca79f913617b0255eb50b9371c7b62a1cb67e00cd22717d4ba9d54cb7db5ba138ef507c37a9013660f0acfd65f607e4e1a56eadaee6a77d8de5b62a4e17861fd0f15ba8aeddba7a2b590581549c66b66c8e8b8a61e3af58296c4e4112bec082f6be00a92f)
(pk 9 25 0x5796c57a9805ea96ba767710ff25e71591c45d958eaf26b75d4ea9c6f0654b382757a87175ccae37ca41622a878fcbfef479b611db5d44359b48a54eaf622b1c5e8ba378a5732b886a8e4e0fceb99dd95f222a72d82c5e41ababcd21f3e7e4149e87b339c16133b96cd94d00b39fc7fe2e6fb2b8174e938ee6f02b48c4eceb81b1fe549a8185ebd0e73b8c4d89e7e1399c1566eab50bdbe5ae74d705b89eac8ebfb689b46eb31a94c453d0996c270500b74a67a7c9905711aa1c7f57bac0d46e151ff896c1764e2b70b3f1befeb71142635690c865a5643b4e578ddaf7c99538d4a65b1368dc0445059bc0945d5381cae0f95db7389bc075c1db535d3d427f14db2151b8dea702ad99e776715fc64e0f774537d00d3991d149363d4d1e91415b7a8b307c91dbead0d854e934fc6f53a879abc3))))))
(br 72
(br 112
(br 135
(pk 8 29 0x73f043fe159be5f76eb8795b0c2595b772a2c16cf92df37cde397bf14dbc472dbc2f211c84d16c33184eca746bb926e52dae95160b70f9224b905b696c7618a7ec16bb97b6e2d31a4fc92bbe493789a558dcbc9233c43f3a09c08fe02c155490484e3798c5e1d9a4543f09c4dde0f52a7f3f7784e924a076049744a34a377798d860b49dc426cbd20176e6254cf42a7ee92b9a58665139a546e32631dffe5a8edf837c9d7e6307094819d710981f2c67013d7704e1d8f5177e0b09d387b0dd8ee917efe6ebd090ec8fd71ff685ec91d34c574ade549ae5c72adc212c22bec24b6cb539ffb28fe3731c4e0333f4795cdb5d9eeb58cbec0e5622aa33eec91c3258adf6d48edde7f3)
(pk 9 24 0x85fcfc0b9392827c509ba4d288b0c393fb35fb9e054dbc0be90392b7cee4f61acc083a784548de9d8ee61381dcf2561afd66d19fff8c3b285bb25942501732527b0c2737b9e0adf84df22de0b59b89a33f37c1ccbca2deb64825fbe283fdf5f81b061bc39818dee22f29849cd9def5fda86f49d7e132df28854ecb6281c4ac66f85e255b8e4deda68c42c3ad03cb85e7aa733b294d67c7ae13c5e97599a50584d8613b1c64fe03257ec10388542a73bab3fdd1524f161be44aa7319dc9e1365ba45e5a8d2b90bb7d86e256040e0fc37c2fb09b2cab1c3f5517d99c3b427b8bfdf9278ce2212dd7e352b10b97bc0e45827a492ce5b928270237eb9d26b0444bbd273fb3efee2b9bc24a1294ae373a70dcf2372377237e53a5a51cd384aa173c45737db84e8ac724a271be697a4f5c50326b984ee12ba871c2df25f6cb33ad4724ac553c9c5bb9f4896c56593cc5e24d50fc8d28ce7ad371b7c0ec313899cc73167f08a6bf34cc9af29d0840e7f552c3ca95f741ee9cc894df37e24b92b3d0943add6b94dbe7a2572ef0389673bf1cb5d8acf3fbb))
(br 118
(br 135
(pk 8 27 0x13caf730341725c5f6656785392644b2bf2c49e70e7dc6e493bcbc34b245288ae62fe939b9c7a2fa717f24765fe296c43b91303a2f65dfb85cd9d1b8766de1362a06e903a1dc58f5ec920402bfeb0aa4faf2b2939010ed4d8adf2db6b2dcd2a7f3d3789a1562937deaf4383edf1119c5c42d703ea6dad3306470e95ecfb7328ec8797726543e190fffc87e61c965cc64bd5a7badd76e30db4c198ef53058e75cfb6d9ce1c779bc53e25b921eefc92e673bf3bc164b17f0ee60e731a80925344b43ab3f)
(pk 9 30 0xb72b4a96ceec517f35adb42e65e11950bec1637a372542e0bc27cdb43b50f3dc825fe38de4905dbeb8770cfc26e535efd8d54a61f8175502eefe12b9d6fbee4f727f31b154e3797f1b9dc3b09ba59c13651fd9875ef026599d7ec51bcee0ab5dfc198cb2a84168dd67d61bce67ef4e152116ce6255b8df7758ffc57e4f6d25f5ce8758c92729529949bc4db30ce56e56d96fb53876773daf0bc3bae06dc6676b9ae9a110250fec96fb696ce7af2bce8c529488ac563f094ef4c149135f66db1c17c2527a071ded7af0d61d866b99d891158ab56f95bf98aa61bcce4b3f0679fc38982710e09d7479ff7daab699d6ec53f83e43f09f8131ba9cc6e90395cc7dc6aa979209a78dee3ccca7f34f9906c792652261b9ce67e0739acca5964d7ead6eb0dc392e83aa398d95ad621659cefd33aa51cd35e8743afed3af20cfd4dda75a9dfdd9c23f657481c42da0b4188875fc71e152562ba700979d209e63f9bc7226134eecb2782ca7856e339fc0558df24721f97b1f438846f6f84d7f2e391d493b6dac37599e354b9349e1fabc6a97379252ecea7d759))
(br 106
(br 166
(pk 7 21 0x12812d707dc4fe738fe096bc95ab68e7e481b6e29afa6750e7a493f9bce6dc15893dcdb6eb8c7b7eb5935f6aa7f52cce62e0dd8ce31f07e06c50ecbb871bf5d54056b5a37f2d7c4e1dad39724ad8fe7a0e28e1bc0fc940ddb05425c3c92770560836742f60970be467ad9a6f7f0c0b02ce9561e61a4927ffd3103725340480ddd1c9b9e4220e70854db04935beef6d59ab)
(pk 9 25 0x1169376e37da96f91a8fe16b58c85cee41b92ed6b3461b50bed7e8760978ff660b9586fde1ede9772e1d9c260bd5b37c7b37fdea45bda2d8fee17da96c5193ad79509453bae163e12bd4ab892fae3d5b2bfadef2544bbe6f896cc4925325916fe47f50b7c95c7c425903b6b5ce85337b7dae3b0c874179209e785165dbf876ceb34b8e768ced7566b83e572a19698d41203ef0aeede982b32b5798b77f26d7d958d4ce1ef854875c27ab69a3f9275df219a59643275823949fb292b6dbbc77b0c8a4d3dbdedd012914bf7caa85be877192a6f71176ef53297b40f8b92e677f0535ab5a3d6edf03dd8bc0152c42ef25713fb0d0ef47f43b74f6fc37895c50e7f2deaf5ffc8137207718137e7dcba84a587661c2af3a520fad5be7ada227f77ac8a5b17dedd0bb6b2b89fd661d52d6ebf5db8b2a4e1d39ebc3b24f652c7633a99f6a1711788a3dcf49d0dc36530e297f2b749113f9bc8b19e48de53eb06cdfa587cbf0714b7db4f57eb224dd87565c52ada079767d5))
(br 116
(pk 8 31 0x69dd9261ce7628aaa52589f974e18555191f3a492ab5f4245925f35ee4f9a1942529d71b89e16493e6be4e6b8ec57e5ad92712ed789fc49427e1a859629527ca5b809362499d167ada53bb2d876270a1cb197f6389ea6a5b6b5f9e39f762edf276d3db4e44ac4d78543bffe3ad426b8192f6ca59496284a3d0f2b65add5ecffd358968dc9384b5d430d79ecae90a80994a577859e2ee4b9eb9edd29659cfca5e376967cd79fe9c6fb1f4b81d4212dd479b6d31ec1f74518c5a7fe81ba5ed9ce15638d701e1f3)
(pk 9 32 0xeee797e194ab912a2cd7590a9d0ecd7df4cc3ad19528884efdc2630a830fa58fb2c3676fd0fccf43b12f10a589add86410bb5da674d452c2a4f29599d0511b5085cf2943712bdeb50ed9c338c7f9a6b59a6658784e6731df93cec90da36b9f7ee2ffe5fe597ffa527904ef3a73c4e29587943bf66be29975e11f578170d5184df7113bbf4e75399efc52fc8575f9d39d66c4b156ac3579dfac085cbf4cf7dc06ec1493b97c9ccab60b21c2689d5ee92ae1b38ff8e338490ec7fb1bfae6a7dbd15a9813f0ba4f9c3e66bb4c57b9c2700ba7beae69e19fe946c4d9d1fcaeb736c2413e39ae447f3f59c45ca1ed9552843ebba4120195281d59a335c3657c76d37e3c09226be55af98a94123df2391998a9423ae0fb1c03478840ed36d1d9707422ceff5463e699d31a0c8f95294ef7b3eb86d2eb58bc0eaa6a6b9ae57cfe4e64584a0d23bd0775cf4fe91d063a557a87b9efbee8d19ca9df87b7eaf1d7eb7548fb6fb5cf44ee626f16ec5da1b824cf7c81d4fcc2725d49caef6df7197157a4c6e02a1)))))
(br 90
(br 118
(br 152
(pk 6 20 0x2ff5dcc9cab539dbec50ff1674833250f48c6b9225a54e75b0ed39c32ece5da90e8d92bc4a187758767775)
(br 92
(pk 7 19 0xeab0f5a58b15bfb8477ade7ee9bb65a5403ee62fee13adaaa4d609ef15387627bb80fabea52cce7ac7d4c65ab1bdc2eab237cbe1550f3f0ec14e70ee565a9dc263338dfae22d033aea5319bf)
(br 42
(pk 8 29 0x2ecabba172d785667f2edf606d527b286fc333e7ece00f840e7f5ac92968b951fc6cbb1de75f7196f8d50c4d1b6ad4e5586f01b165f0b9fcbbca33d0b12956d0db178785354fe56f4e1e23cdf6fae0ff87872e36fbed2e611dbbaa6dc38ab164f2ac9592a83a9e8b166ab2a371fc764beca587dde2a9f8ca2dd2f6d6ac5e1e492597742e63c4928f955ce034765d9cacc3b7112c448fa4df928c8f9cec5655097f55c3d665b0ef2ce92dd64f75698d031933b69ebb976770ecb6a123f4e3d3ed4c7722d57b1d70817777da3e00bda1ea3ec1e953f85caca1d36fb29761f195f9dcfb594d)
(pk 9 29 0x53478470c3cae33bff2abab922eb0823bf97d8e3fa68b72dac66e624d3d439649e298c9e81c6a5f2ca5454fc3be558e0a4d553afb126ecb23a1d9bc81bb8769c3bb4e6275d36862aaa73a3269cc7ef84c55aba5966327b988d5be617da1c76cc7dbeda3aef3797cbb31acde96b2a392c93414d2ba49eee05a75d1c49152782876777526a9dedba5f618cc778bf25823bda53b93f88f7afbd6d0dea6e1bb2b14e96495959877a7b68517fec3b3178967ed8cfc3c1fdaad8ef4d53b2cef16a58633dfb5ce703fdd6bb8a3c1f5f97e0f9aef72b5fb71e83d6330ff1474a3f9eba86e8467299e8b74b22dc8cafc7b9d3510e75c5d444b67aae3fbb8390a0fbdb749fce8f5dc0b42b561877a9422f4e3bcb572e3966e9fca6356bb6c1a9ae536e7ba3dc43724b2da533d0b79de8b4f3f112db2cf7b90eccb773786fbd1a86aa7ef73140dd4e63b477eb9be742e971ed08e7110db685dae520377486335f83f8e1c99cfcc7a1194bb0ca57e9ba601e5f013a340d7e22ee5b5aaeccee21d92aa3d956194d1f))))
(br 106
(br 103
(pk 8 26 0x3ed4cace12d559eec3718241988809b687524d0397dbe5b5502ca7761923cf752b6ac5693add6f1a881a9e17310062eaa1efa1abdf2867319af0c5f834cc354d30e9617d0eb61716f1527bdb599cec70237548e787ec2fab2914d9e990314aaaf854e749d33698d4c3dfbb1d19debb15adb0ce77b693b0865bfd6f4eb7143aee49d6f90982bec0436298ab12076f6776fbee86272c55d9352e22ab4205d5a96749272356f97da60759)
(br 89
(pk 8 28 0x2dd9f3a213d564b8eb6c1f564d4cdbec51ab4d822563e7f0ecceadd70348b52d48ff661d6bc916efe090105608840d03cc2b34975d091616159d3252d4c7b9599d541f0ceefd334e5cdf2aafbf9a61d570605a697ac7799d2ecf9b60fb7c9a07639db05098d4d356e1520a28d862d3307d2e699aa98f5a7c3ccf9a33dd6b4780b84d2b2aaab4a4a6eb1a31719fecc3241af5987ba69497a18ac3f4250ce121bbd2ab38adfe2c87a5b7d8389bb1587a77b4cd1c0c26eb5be19cee3f259)
(br 173
(pk 8 28 0x22c93b3bd4aa950b89cef6c526709c6adf50e197724a14bf58a41f326eb04449a834bb7c2e0f8092f894b7d0d2e50ca52e7383f1776386972a7f1ce3a5bda1d88b679245a98778b91d7bc1f3dc442e072f935be02dadd0edc4f56e7f129a32efeff250f19b45beeecc532b65fadde1cc0d0edf2fb68083edd3fa5d64569cb159cb2e11678949ee9529b692add0b990e47bb086d86df5b9feede8767bca4a67a1b6f9cbdd2d6cbbc103e339ea90139cfeebf916f761d3fc5b87bad270edc4b74314838f4ff66cf)
(pk 8 23 0x14d436d4a9fcb68b3d15f1339c5640e0ab31c97cc7f5c56420703e53b4e7699befe716bc93a70f59480da6cfa84db39c0e61017bc7a556dd3f8e64b84973defece37686250530a4bdf330dedd338cefe970f94eedf240ca629567adf2c80dda4a91127dedf7f15a494f0f1e9408174a1b3b6959d1b879ce6d9e9ef320198785f240da7d62f9c88b74f5be7398481c9998f74a92445fc3fb23ec9570a933b5c64d70fc0c3d53ef49103a797f0b8f4366fa919f5f4c8b3943d0c8b6b84a92fe7a69d0c04126115a914f0817b70c0cac1f951caefe47ae1206a525ae615d83dde1eb5d2a7df08d4ce327f6795b1f7bc9311b2ac77bd3fa852fa67090898b7816c5bb0aacd24873a8b731eb4d))))
(br 113
(pk 6 18 0x45bbd24e58a30fe72cc3678e53415d6ecc75f2ed1edf7b7bdb03b87b4d1f1cb4a09858c8beee3afd)
(br 116
(pk 8 27 0x26b390a7863daa7f60986977e4be7db6cdd3aa1e50d5d892dc9fb21f63a4bde03770f60a8795c0fb047a095949d2b55ed97c2bc46bc95d1c77a49283bc4a652da672bb4db74f5f2a1e5f129cbdfa640c9fd6713edfd2760b128b22dca878972caa2570fcf22de6bbe4e78bad330f6eda67f2eccf2ef6f748cad5964ac332e4e81b9c49778ec92e21639d4345855824f775392e1b69a9c93ba876fb8c12eb0eceef9058aeacc27cbd391e88b740b689eaaa62b95a1)
(pk 9 29 0x155a51707d0806bf40ca7739174f2998bf676134c4e09a064d5245fdeedc497473fd189b6bf10984ef6d4301e57a12edde6984d1f34d35331169f032869e4bb5274339cea1cd64ba92d970f7b6a7909dbe1523e39a13bf28a12858533657deece8d0339d6ae3860ecd6e21f01edb6e6777471d2a9884eea529847681f11c23be3394f4d934d75717d491b84ddbdb2ee4b0ff4a732d4ebf4cdfa819ce0fddc9ccad326742c4855be5352c3b0e23ebea1e0a2525d285a57dc5fe263dabe4bf0bba542f912b8783ec4d39cfd6508c13389b91cac3dbef6c72be5d852929b2876eb5ab89a539f14e264df12b6b2b152a530b19c7542731e13f92e2e29a7287878e64e99807f602fb4ea4f50fe75a64d6f5f61750a9e41405c2eb6c9c3b4ce920b7ebb97d42da0a357eb7417613a52953d7b62525d7cbed8a45c9ca6285ea55aeea23f4efd7245dabee1fceb694c1f7e92e99eb5ca75771ea84c9768752daed9290b4971b3)))))
(br 98
(pk 9 33 0x14aeec5467d9baca695197d1b04c7ce6d36bc0d2a2f5575ad672a3d0f1ef5ec738e322fdb9a942ffa307f9ca8f43fa94bb26c83079d1c8e6ee662ef99fa7fa667f3aa7da0479bffdb1c89cdabb0b1fa7aa3bb82b8ab508b3174d24ee9501be9b4a3e7c4fa37384cf473b9a6cd366481b2f60ffca4806e07bdb0a997b3a1309caa03d77a6c1f6bb7e6786319a37c82dc45edf09c83b31c81e01bf50ea589b3dd6ae2597cbdb0a8bf99fc670a32921fee45f4e1cc2ddbadf46e70fe03711788ab54cc2ee2cadbbcd6b37b67196fa0d1eff4a37b640dce61a9759a94a8c9b1cec725d9ace20bf2747a3acc1fef1cdfe6edd8cbacb27f3dd6644f7899866bf13396414e7299c8ee2848ff147207ce87abd9cf1c81fb640edca1ecbd85d1f98c886019b699bdef6c74ff1366a55bb1265ed5efa948fad4530785df3d37c4a1e9742673e5)
(br 112
(br 170
(pk 8 23 0x37d6e2fa87b69598fbf966394cf51b854a5c5fff0757dbf761a94de8bded8a65d083664cb170c78fae2485c46ab3942173382e3a4ba4af912ee387602c5ddc76e6b4f0544add47aecc3eb077ef1df8788d39be40c6f1d27a872cdb53fd8d9cb2c2f6df5ab8d6612b184bf250ab284bdae53d2c27a5d3ac50a57dcd65ab5d8a7203e6b1d8f4a25d23707b5e664cf4d80f72dd36fa94a11dc31cb4942139cb15d4a696198fc3d614297666fbe2ef)
(pk 9 31 0x1a6d76caaafd05d7bc393a12bd05696bb0918c4db5d63ee0622b4d9f6923bdf656498f0a554e2545f37bc1f29903394a9253e069ac1ef6c8f80f9380fc135d7def07dc3c2f92b04c6938bcd7929adb5c3d47379c2271de40c952e8be17b17f5881f30deed8964f15196aa24b466f6d1e67bde939b612a7720f83792af91f1ce062a4bae370f75f16966fb459037582d66a5b68c88a1507bdf9e4ffeaa7ca7bf54f8a012e4277dd974b59becc60b6293d4ed20e5f6bb0dbee57cf87880b5d95bda138e58dc736797eb2f083ee1e09d7c2651ca50da81b14e9ddfab55b8fd8185c5ec772234ca3c0e85f23ffdb284dc57ccbdb85a51e9fdb4531db5c2fe6c56539f0f098f5b5dce1f78ada51f47036bb7c06ee1e93b8a4b3c98ca28c52badedb2a87a8e709e94c5a70f9ac1fc71e84e0fb5da6c121d99d42e6bbc3))
(pk 8 29 0x6d917032866645a6b6d0bdb3c8a55f70f2c3c06a9cd31329138be4d91f1862725d136f6dceb5058fd07dd69ada42607e502f62a023ad24169aded88a73beca71c0fe169492773d5d88afb52f845e5d1ccbd80dd3307c6f4d6c369b04b48d2058aa70edf225727589b1a513e270c9c50c399beee48cbdfc29adc5a81b3c854a395812be1bc0bf54e1d828aa6eb5c241f69a6b659de56ca6f36c09e6fb7e97b14cb42f6dc637)))))))
(br 180
(br 102
(br 123
(pk 9 30 0xc611b95f6d5ac8fb71975288a58ab91b2a6121e1881ee78152408ae2c6951ae7ac42a2e72522f9a56fa546a21396bb9e610b94fe9f7c3c47344e94239efec12de525677a2c57bfd09a508ec4e78b8af5ca1722d94b5c2e5bd16cf3a0a1dda895a10b28a485fa8ac16f40b8dc7ea54d285e340f7080b5c155e7a5219679843b7dcb79dfe55ff677b7cbe61116563e2bb1191c3162902df0db3e326f6e59654535183bc2df0b7a902e7ced0657cb916b10a70808b8f4cfa2d5eb80618865bd9167db3dc8330edaece2b1d32b9da410b8cab45f076f83eb70d82b3e25ac49dc7ab6f6a8c8b0cdb48bb56b85bc2afb41746616fe3929ea305c877af58fe4585a376f99c221535b68cc34071904b7b63e7bb3efb4ed1b9fd1619709295faec10eb90ec025ed7bb9d7ac3b0da21d7096dc4152ad73f89652150595a5d0d23159ff07dbbed72982157d1156bee673b99294781e0a82f0876195742c427dc6d6b758acee0b05720ab881e210d87672eb05c340e33c3bea2bd7927e13)
(br 117
(pk 6 19 0x6797872642ce7f084df3b798bd4180b1416df111e80827ec7a72568b868ce2e17eb84e9601709cca8da754b7f1636aa598fb9771cd79fa7b425085)
(br 111
(br 105
(pk 8 26 0x16caf17651ef7f0bab52ca2dbc67635521bae031552b5d28efd7628d2e6bb3c67d69af6e63723fbecc3c473ccfe8d19fcceb22f91e32297b86da818b38ef212932fd9a305ea8d7e37d99e890dad35d6477bdcb5cb4e5d2cb5c6cd7e214bde56777daca51e1b70bed44747c66ffec7cb226cb780a1ae43ff8b43899affa5acbe8b2c912351147d4794a5d5a32fb011a517513dc36c621a57ae68d5423df9785e7f1182d7e81cb6e21b7daa94d08546e797afc7ec51d15af5)
(br 135
(pk 8 27 0x10d33c5f6d3691626f5e1a52e10d9dc4a5e17b5d6f329dccf397f88697fe9b5c24619435fc7f027d786dfa3486b87a8ff391fa54ffc7f565f39fb47f0270a9387f441b91e7cb2edf1f82d3f96f05d708e347f6dbf0ffa87f3f1781886a0d2ef7eb89414b7b153b0bac5c2568d39e20bd8595062294b3e5f2d6ad854c4c65b469b62379d1e67b8d5a1b752b29da6b9f9637e6d596fbec7df9cc82d553b8e2c4a35f6ff36c580ac47e5646c34f782affbf03bfb6f)
(br 103
(pk 6 23 0x635a9a343bad8a2529469cfe11fabd6e2bf6f19f0cf7b36ac96c590b4e173cacffaa57a350d3fcbe4f09cb799ef3fd8ac5cb70272bf)
(br 100
(pk 9 31 0x8762b05b5c2d2ac4d18fa091f9ff478d50c56aa1290ffec76d58ae5421aa512c55b38adfe2c6dd72b03abdede3bc2d0522e1ccab2c560b3e6715bfaaa4f23192cb5320c4f2f7cf2c3c42df3fee3339fff45f7bd0e11ed4a2121b3ff5782d292b2d6abec0f8d05ef3d122dfc64098d28cbaa81e5201f95433bc7fb61a3f9b65c2a51cac8f82d15fdbe46deef0c7c2b646c312967841c5f9c553be2df2aca479f87eca264fd5b05a2d02f6bab5f2cf99e33bd82a5ec5a47df65b3f8105768d5bee367d8bae2123e0a779b7f416bed0c52a092ca8b58252aa79f84868d8188950e4581e235db71f2b7cbac8f86cce23f9f191df551a63307284db8b3caa5f33abff5c8ef17dfae12866dec570bde77943694fd8627bf3cb17ff946dfd199d187471625073a337e91f46c0cb103c8fa34e4fe0b4a53122b2f9478ba11dff6136aa1b12b154267713fb849311517c2463589ff855cf22da502ff)
(pk 9 27 0xff717eb685d54d295e1385ecffdd4a2940e71bf33815e3ae695fcaf6b8bc08ef36f6088afb5550a541e05e0ec1508c99cee7b8aa55547fefe520901b1162af09ca3eb8aefe0277b29496df617818172f56959eefb5519206fe0db6f1ff42c10cdcf1fcf3b29958981d7aa8c5a2b678ac2fab654b86c4ad78185a6bb09b549afc456ff218a5c8458ebe08169780f1955296de7e3bc45e3ecf8cc0dc51a1331b2bf5c833b93f36f01719b657509655ab15b99f2b5097f68b1da032e7163e17fd0edf138b9327b8cf2a2fa0656fe6b839dc28e48fb051a772c9fc2a5717a857f0e17b695caf5dc545a1710a3e2c19aa350be4c61b0ffdabce02572c833546ad50b3e215bb3a18bec64a45667728d551c75df263012c86dbefb338c8334315fa8bfc3403cbd6a81abd91f43146b8becd29c8af9e054acff2963eaa8f6bba33960bac197799e1890c5037ba54ca367e6bac61ce267511dee3e72076a03990fdc9128d2b91fafe1)))))
(br 105
(pk 7 33 0x18cefa241346e4a444f70d81c4b7d8fd55fe157298c3622ce076b9ee1c97d1e11ca79c2ee2dd9ff45635dcadd9d547ebe510b06303d11171ab51efd7ff5434d7a13f4cafc39a232046717713fa1c155ef9)
(br 107
(pk 4 5 0x16aeaa5c6ab40e0aad4b3f)
(br 106
(pk 8 29 0x7ae229e1478774b1435b0b876b1553bd44ce7f818cf771db3b9294b3f81619a589e0554257f1ef62777a19fa302ce14f17f8ac7ce12fdc55fe059c4cb9fc2678764f3f9959cee3f929c22e46f1eff0f42d4b020a96d4a8ade70c581627c0dc83652f8eb87f8d19ff12bd36c67844f0205f113e3c81b9339c75d164202d624afb206ef33d54acb5ca5b1fe3b17ccfe2677de54b187609d6bc872f1b7857588d0d)
(br 95
(pk 3 6 0x5ba84e1da5ceea1)
(br 104
(pk 6 19 0x329cbb965aec7c4a694ef5fb6f7f84e15b4b12b2964b612b1b8bfc9e03e890becda5517a357ef4ee567f5127af96342c157a1d0d)
(br 90
(pk 3 5 0x758df3a1c4a0b)
(br 136
(pk 6 28 0xf7acf9fcc297292de8b1fe3d2a138f40fb15f9d53d543b08769dc79e8978fea22f6d68c7bc5f70f44ac7ae11b8b91fe1a2d9e93cd196f5f9ddc4c2df7dd5544ff825687)
(br 96
(pk 4 12 0x58eda5985be177519546c12b09cfe87)
(pk 9 29 0x33e75884e1d9dcc2972b79e2ce1eee6de3bc0c0efa32c4967eb3ba96a16b3e9733c3b1ed573c721ef19b9fe70cd118c1c72124ad88c70333c8c71a5a8ab01b7ea2e8f6b5a58f7ae57da0629412610844fc2172899c4cd1e8303c2ea3e79703ebbfc39b173cbe68d55b5c42ed7510ecc61edec618f9e07f539e2145d2c2e50c2e5fd709d3b0ece1fba5436f23e27739e07b97f8a2329745a558dae31f118b5f7129dce42effc6381e55f9785e3906cb68f12df6c65209f3aab14cf27876d7c116cb1ca3d1fe0f46aad2c2e2d44afbbfd8a33c212eb9d6fc752b04afce1770f115079da55f40c65cf58bee139843897b3e1d8cb9e078c763e7553efa99e966b83b05fe255feee1702296ee73f851ed75171038579419a3711ac5036d62b3dfcea8d2d407f9c67a547f3d7563396da59fac22f8b8170344955631ac883e79e78b0d9e9495c0f14a5b0bf084f206c6572911ea7f12d2a9d9dcf3b3fec18db7f9f5dfe3af466fd67c3b1123e295cf2c3c8ce1c52ff88a2591eb945959c2a5a2caca3cf2f0b8237ffe93c7f8eca5bb945fcffdb7b8b5d7e254ae505b41b6f9dfee21b1c9195becf4fe4f6baff042c17f9d16c587))))))))))))
(br 96
(br 118
(br 143
(pk 8 34 0x67ca590762c77a515f441e4bced7e3bbaf31fd4e9773513d828e2fe7407afc3e7d8eead494402ee970595b8b1c1f7312c151a3d9fc8c15bd32c7d16c51b056a4f5fb3e973388c755ee420e9645bdc893bbaa8aa32b7a1b0c34b7ff40d3b7229e251dacf83e5e08cc18b4d6bf511af357912f7b1c363bbd09a5fce0bc0afc0ecb3386cad8e13ab56b7129922f83c23624f6771a6b56a863539c5a76c765abc3630a861ec1e5f4d611f69b543eb2c44cdb860715ac2056e79de917c4610b0ebae340217f9cdb9622b0def4393cf38386c26356fcb9d6ac03dd6c1012fa203cbf6709d8e565f03c925dfc9695845ed380f23d7)
(br 135
(br 105
(pk 4 14 0x1783d6e44b8b1cbeea7b8cbecad54a41f)
(br 98
(pk 7 27 0x114ce22af68367d1e731b39afb1c095279c1dd6323909611edc36c743bd00f079e67b84adc52b1ceb5fa791eab0f6dd2ef3959e752c7da625bdf31098d0673a2d0395b1ca8f6add4b0c260a9f82dd4534ecf98e3653c38a77dae271e97ea87b2d4e95a9dfcda4b47efe1f)
(pk 9 32 0x15bf9e812a5e72b85c0e89d4bac1f8d07ef41e1d5384c5e413d4199c27d701fcc97438bfef99de70fe6b0f2af632dab7732b8fe046bdb83c718d223fe29e761a915ba28d06c4be04d4a54091ffb381e56aa81d88ff97c5cb1b52243dfd82726c2f7d811cd480b1f68acbe0b53b12b52799edcb1e20f2b719c4ec719554a96204d7079d1633d73ff1159f47ba8a53bc7b09d8e5f7d95948ca0d041f11832f49e7fd8e4397867ed8917e5c3cb7c17bbc15e2fba3df6c119e63a58acc29ae5f17fadf60452e6ac3282018eb9ebec9ec4b3864cf9f0644efb58bac82163d05f535c763d7dd52bd8277fe025f173f72733cfc6957154677b29ff196c4ea86e63ae05ec362f5e94da6713aaa0cae3dc7478895a761360907ffcde76d715b903e62f47fd072b62c720a91e7b11d208f779e6b2245283caa1473ff62be81c8910de955ed3b638b83b62fe36a90bd80fd89748f127911695bf6f4821791278f6ab5c2e7f13896e2ca07af852e40d19ec44c3d6779d1e415b98c95d70862655c76d4ed2e7f2f95f583e238b)))
(br 151
(pk 9 26 0xea2cdec09cba8762f09d122c2a5cce07c8f07f300fd92e720ac7da138e4a3b4f75a21eb72bf0cc64496f2e214b436072be8a0ca3f6c72ba2722d580fda11c7a9046632fbbb1f17d84af32eb5109c5ef4a208d048961ed03ff408e4605958d398e48b2d1ab1195b95c0e56af33d861b3b9ea8badf96f94271b3adde75a2d00dabee3209d6e44b75156c715a8c58042826777b7a3c9f9604c18863d5af6f25d27b043c896c5650a5c8e6c4ef12d940f130790ab2978e72c60b90862d2d0ab149749eb165bf1c919dde873d4ebcd8c232540a08417375ac7ab8a2d067521399f842264b857b7958832b0c4a2e68b03c422305da3b95ef517fa3d106121fa6b2d6262f117a3bd732080b92bfd87bd4ef6563876da8b20bec3dea724113a555a87052788e36cc7e7fef474783d06587a86076d639b7ac824ba8d794558ceda9747365b93195d94cec39ac3adc9fbd23457c3132a328e565709951dfb1c77cec9b288c2741204971e9797f47f4e63f138cf5b98dc445b1c76f37f4acf9d58cc091381e4109d888f5c59b2c8b22e4b1562bcf81c3df331c0815d65f6b80c699f9715d17d9f61f17)
(br 103
(pk 7 30 0x284360cdf73badc442aca172b8e79a865883cef152afd55336d03dc4651e4ba77af8efd612ebc139fd988de8beaf733bb2b8fecaf7d84e0b0aafc4de183e3dfd04e5ad79de599f9662e71984e2f0eccf7bb68357a15393b651c376e18c4e16521301e231ffdd11e8e45eb6fb0abac16174b81d54085f2456234105)
(br 163
(pk 6 22 0x1cc2e8345bfe1b108d5cc450edaa2e413af92a22b5958f259a7adcb323658ff8998ca34e7f)
(pk 9 31 0x5dcaa86c3c9056e07afd6a52af670cf5ebf63e5f5b885c6631ec0f0d948be8895b58cb2dc6b75a8115eadee0fd597d7ec70133c0f923dff5c47eb8ebcfdb77163b980ed2bcce3085eefae77ed6c254af78519c8b8c3641c383338ecd965e54607bad3b6589836168d186896b076192385e72137bdb0f638a945de942fa18833b4694f86bf561ec0f33873165e0b5f876971044e45f32fb440ba7da63369580bacc7c42d414046a678761b10b93f71b8a9edc09c7eaf2b72119ac3f1792490bdb5ca1dc56ffa0efb52b720afd2320cb585edb06e51e8d6192ab5dfa5c57b208ede5fc725cce8d2f8102a5fc441df19f8c67c048211cffb8defaf76e2de5d4ecf9a95c2f1b0bcb5c58382fda6dcf86c2fbf4b8d5be5704fe85476b4edc4be48b5b0a5c5c1141eb70f2df3fe020b46a1b0395e882ecabf1b48b1677808a392c28f51af96e3c8e47fc5c4e1c85a7e63ff7bdd6bf5ba497c0eaceeb8a45f56c7012883fec5141824c6aafb193dece3d9bf8e2b4545caf055fb1223492daf867f491c37ae02741b2f9599d5aae6d0b7f))))))
(br 117
(pk 8 26 0x159441e56af6872f9454beb31efcee5998f99662651033b15aafc2df658d08a36a7b0332b75afc06bc576bc2b334b3b855cc4226f0c5f2cf9a8bed8602778840d30ebd4bd05462944e57b36d57bd61fe83b8556afbd15677a87654ce39750ad72c5a562c75c13b917e165585f6170e51675d5f2fb46ecf3d2c63cbf52cc9af430ca55ee051335cd73afd47a37608661d4ada92afd449bdd104c1732fd35e542d425e7f)
(br 111
(br 106
(br 53
(pk 7 18 0x5088e2d43191ff1c2e132869e57c386caf5b5466b81f50d55596cbe020786ca454af59f58b3a2e61561f52d47f714f75758ca18d2c8b9231f5d2ecfb7d5544a54b0d8ce922112a1c5df6132f)
(pk 9 31 0x22eebb7b28e22abc656a8f41bedd6da21d052689f604be5b36e3883a3d4c315d9a48b94baa047b3524ada85582bf6c96d5ece8703dc675c94baa9ee3de8806dc01d78b03beceb0bb5c7ff9f63a55587239fb6f7456b56a905e04b93279b1314744ef2c41fccd70b966e54533579c3cf6589901c48d757dab125aac40f7356a96fb29728bda6258d6177d946a301730347bd561a1d4b33fab0877966edb0455f25ba191670f5aa2d04dbd8d6e6094389628d3cd787cb505c54bff90542a862557aaa1cb61b7f3ce955faa32fa862087cbfeb6cb8c21eac9e5204c8b0bae06bab65e72a34f2da96b5e66b839cc6d0e1fff5c37890340e52f3bad792bf639625e77d8b8157ebe8e62d5ece39b933becb6462f804bef7beca5842e67f6c56f392d0b93cb6c481a07beccf85c152ca52a1b19c09cdee43b3dd5f38645c9551895f5597d5193dd6f6d6aff62d25db5bee333fe3feac46af52c4a33edcf715bf8562ea59935e3c2b7f951ae2fcc3645bcff63fbed0c52a0798405cc2ff20bd5156554f1))
(br 109
(pk 9 35 0x4e2bd4608e73e76d7340d1effd0c5c6074bafcdaa4f3d99af8e1b117e76bafd5aa90312c099670f17138a4afdb15cad8962564d86bbffb10dbed2aaae60a97ca117ae1729136fb2b84c1244a0afe880648bff394b7b555135c4cd7837d8ad45f62e2a50057f5ec6a1b05ec26c5d6c20aa0c6786f5f68c2f3a2db729ae028b297d8c804295cc4ab41146a301449aef38ac4e59294abed54071c13afdb69633e4963c7146083e745bdb3ce45eb848fff6b89c787d8d0c339875c297681408498c0cf6fb5504f9a4b1c1e20bf5946bdfb6b8a1d96b57d8fd2959d126ea31582bee542eaae602be02adac7d7294955bf7301a107ffb6c4ae448d4f779c8b563fe5fbf01f2ee3196f86cda0e1e940fd7b317e1763ee3192b03b6d8bcfccbf6d71225432f95fb6730f948be071076fe807ebb6d0906fd3dde71971b7c36c7953981e4bed565a22402a59e5ae3da84aee6097107dfbd198f3d8807db2240f516b9b8b4128623d83efd4ba4830f5f230e652805434497d42096b8f6271181eef)
(pk 9 27 0xfe02728d7eb995fae5239a5ab192d79f79cb2dec7f8347bf43661e514b5621c725dcf695f5ed54e60f22d2e7bb6aa9fc080548d7062e6c4579992328afdb145062c8b023d8cb090173050d96c4b8d107f44bc69594e3d89120f804ce81b98f69763b8b4ef07a49c8031632922dab3ef1c81b929e5e7658498e7109f6ca2a4daaa67193945d3fa4fed784b0b6fe735e02af65783cce925224c7995e7cd894848e8cf2d12c49b2c4124b49652a20b41f656a51dbe2dc3233f4f3b8aaad66dab5b52f958901679286e4f384984acfd52177375af84ebf31d2e090e6c409124957290fff6abd17524124495ff4271cb8f32c5cc1e6c993ce0eaa03e547f7305a61552bab07be6ab7e6bbceda32b73fb39cd5ebf420b519f0c4dbed91846a4a206c4a2ae449842e82012582d3bd867eafb12bf09ca50133bc2f5e5f7d8be07a5db7296aee1913827a8d45a58b9a251028d15dfbdbdc54b082a2510362a1546237d83e5207846b3e650d1682aa37e512ffe82e77badf60ad7bf5cf9c3ac4eaf5088fcefd678b156fd52c4b54a2b209c2ea239af5fe185fa211d7afc042ef6f33dc64f5)))
(br 123
(pk 8 33 0xfff66733d0d9075cb3f96d33836fec53e4ca5cb34bc38653cc6fb8760a17c05eb99fcce4a1ab0c65b4ce0697cfeaf0565899c41bb37ddd62356967f2458a9ae2e1d82b6986d7a10133d7b21d6aaf61d8cc69c586ee1fc8d5c068c3afc4ad85b8b08b7f3d3f7593d1adaac3f0ad7054942cc4b6b7c26563344191f67daba2fbef6fb191106b546a1b7df723777bd0d94bdf58f454fbed3ff898c2562ec511d99f826a2db2e09c399d9f288ec236d0b7e8adbe231933b685725081f84b1c06d5fdf703ece63352aa32fbac0f297e9c8ef70f46e0b5d6fbd10584c135b923fac8a4073d6d0d9ca3ca58eeb117d9891343d99bfedec51ef11d7440876236587f86772ce343d51b3393bb2d1ac3e60b2a392fd05ea11e5)
(br 143
(pk 0 0 0x0)
(br 105
(pk 5 25 0x297ced6351165b61e5e1b03b0d4244bf4f77dabcc6320aaa677cadc16ea7f)
(br 113
(pk 8 29 0x567c9d5e88cfdca370c83c4baf4392eb8780635b41f7e895cc56fe95254287af3ab5081efb99f822c5e88dcdfa7f4a817570e752515affb62b255eb6b980f8f0b97c06960febd2a05d9f33d8add42fb556d4aab731edfa60d2d84ea721185b18572a12cfbaa774314abe582f456ce8d128777a02eb4b1eed297fa39118525684214ab1a93132e296871083e6756cb553fe11fcba985b4822503d2efd0b80829791b9e7094833ff04a67e74b91bef62af0584a1395d464ac3b0c7e08deb995b93041742173fc587d8fc16acbef401e5ead3bd7d6f8f6cfb0b14652ac4b3adc5267f3a5c8bda8d319d5c894fee6a113)
(br 135
(pk 8 32 0x8dc2ab53e57e96b2d45a0d611c4677a3722f59523b5ccb97056de66d02f3fb9041c9fbd07c0f48e7fc82cfec3c45bdfb0d813fdab52e020e2f8f65558f4be562e63edaeac4917c68345d07971ca8859f6b9af2e1b2b25cac5c027bf675b5d046d7246e46ecf7a1b6bb3e832b1e8b904610252841b1f7916da47e7094eae4adf2b5a0c0e6a3e79bb856b9952b6ba0c82e303ef87e22dfaa47b99ccf60291d9f03bec61daf97583e414b99163e7fd)
(pk 8 28 0x2bd75f483da07718894bf54555f6327dc8deb4979b6aa81cdbc4239be8791c99719dc57494614185ed42744b139295fab96b821cda828df7f93e465587ff6f435e8df54396511c813b97cdab284c441aca5f6f4ae3d5609c2ac146fffc6b88a3c1ac26f40ea2cb7e3de3df1a8e46cb1517daa9cdcc38192a3a24a0a89c13b3c5884e8dd89a3c66658946c2ba4b5195c3123709f6827546e5f6f483d41e9ffb6f6f25d479058f86dae2a51ed104bde520413f1a5c46459ed8844bd10f4b86d9f71f322c2d39f0f22f1251ca43a0c1f67dd6fbbed947ec721c5d580797b0744e6e436f6f3a37df500f7372b100fb6e33dbcafb1e9fed0e68916f5ccf6dd4884d95637fe7043e765887b12974b506b58cb6b2bf5c6071285)))))))))
(br 90
(br 118
(br 111
(pk 9 23 0x22d6b2d98cee594a8d356ffe591ecc607bd28ebb5319de8b1275df824bb521dd4f9c0ae331faef58c5997acf79fcfc3f338342c6776157f2e5b19117e70b43f2fb2c8c5f29655917ea86cbf1af167ecf08c9e679fc67d8bb8385231d128ab6d2c83aab8fa8a77546d17202d7466bf3b81eea175f57c1f4ec9d9e75b7ff517ddd62bb50d96a2a6198b48b7ff0a51ea33c1a1dfae56cf85464cf727e09c52151f0fdd18ef03c697af298e13933bf2904fe8fd0a3380b905a562b7775a18185f69bf905f652a25db0997f4e37b9776a3fa88b96be1109dcd79575276b51192a7e0f9454b8baac4eeac67ac8bb560788404a4e5c261ad2ed969525c5c366792a040f63ecf98762d308ff4e1d735d96169a77e73e7871ffbfa3f5c365b8feae8883f62b671871c67aa2b5f2ec5cd34eccfad25ed6027ebed8e5bb0f08d3bb078a3f6a43ff6710b1c040f323b6b26bb928f53bc9)
(br 151
(pk 9 34 0x5414be05c17b7bac0ec32788b2b1203e6b313a60f81473b118ef0ae49e077196f3b6678b1cda92ab671873f0292cf705abf09eef4a343b1225a18b3e0c665bd8613cfd28e6b7123e51ca8d46e39154eccb7e5f83c439fafcc2ca1beb3ac298faddd982b37581c1698542fb84e0a25c8deec611acf2c45df94a8a856e9739fd194fc155a977bc46c3038e705d6fd05a8d5f991ee234b81c8269eb80e1f011efdac45bfd4ab842e65eb01b82676d5bad4659e0fdcafcc63b2c82a99985941f1edc3cce39cb67903ca18191f19ec668cc93c8f544876d73fa43df958e56e8303ca5f602da561447a082e4cddb81a2cc26195a88f6617b7961ecb23f8207b110306af99517d62fb29177e414b9fb44adc202d375a663f2308b67b46bf53141b9582928cbf96b205fec7b95f75b99c587b1afd3ddc071e8bf6677b14e8c6a970ed35b8a975944a6dc5bfeab945581564c770d883e59a8876325711e98835fa8912c703a1cb2f41e084bef4b204fd0f2eb079d307c5c070db4d9f47947052d8894887bdec7014117cf41f6cc1ec7012b85fec13a06072c847476f5)
(br 143
(pk 6 26 0x62beddd8ec35bb8afc2a2292a59429e15aced330f72ba2a771a7926b3265eb588fbb70f8f77da60a2b3d715aa9dfc5229a20470b9671dcc1e151da39d7)
(br 101
(pk 6 26 0x13bd439a56518d9ec336c9ecb4bb3e23f7e206f558f4547bd67db1f84871707c43bdb121ff51692c14ed2a7f)
(br 115
(pk 9 29 0xbf01dc6655745be65671c99de945db1a72488ae17d9c0ebe8252ed3079197e33c7b96895f52895b8d55d4f44e24e9a2c4604d349c701e1b3397c052e13b1cac1ffb0fd3ffcaae7a5f6f809581f2363bf84671b7ccf4714bf30baa4a959a2c8d55e8e11ca3a3dfad73fa352efb984120222c734a155ff59a60f8b8feb62b6517d8b13b8b8712de9960617de95b1d1e229d90407adc645e08721659c5eb9478b43dd7d4436e36b9b6259ec1b6bcb9a62252fb3dcb6e2d1ef3e3de2bc71080b7c9ad7dd6c10dbd7181b54aace49249ed44adfc567f67d8e675536c4b3ec1e1f1deeb184553583e5b757d8b9f87e670fdfc28c77a15f8dfc14bebeaba0246f507dd65256176288f88e4413f2906f2b1dc7846b9faa99dc27f515380ffd08543c6608fc6c8b395b2878947aed)
(pk 7 33 0x5a6567bc93933b69852e228f0103dd6ffd5ae319db6ede0103cbe4fb702ba6e8cda367b9f90f7e0f948cffa3d2ca8af84d719d7c426363e0727b8c2e7ba1e8aa815fd4ec5197d96c59b6b0cb3469ff5fb6b1acb3a79adef2b70822e548e4c944fffe80f621ff1e7afa91bc47fd6e3bc2fd9f198cbde237258ad81d0e9d935a91cd57d9fcfc2b3fc133bd))))))
(br 106
(br 123
(br 103
(pk 7 29 0xf41e2b44827b8760b4bbffbed9f619ddf25632d9b1f108c8767bb3e9703898271e3b910e42a0be12ede8ced0aeba1f148752e077dd11167c6c5746fac771ed103e98dae456378e0a3902759ef438841999e1dd13a337f4c1f4b8b8ac172904f4c05f6e12df7b759ed1129a8b506c9)
(br 61
(pk 8 25 0x2ddeb6bec614a849160eb10e6d70e3ae161a0c723670cb8c3ae2904f2970f2d795df0a5ef183e4be99ae2e5a8eef7718774445a9b671c94660b5999cc9c232a2fe05916e2fea234e2ed419a772452a258949bef4c2a153617256b4a2a332841ca10ba477b9475c74531eda3ddf7c270cb8e5be872db88e82d8e973b87c5bd9ca2df2bdb687d6e672fbf8357c9a30359312db886c43d06e5272ffb8c16673d19ddcfe97d30ffcc22edf2fb1df68f07ccab)
(pk 9 25 0xe8f54468f8ce27548a7a9453b412abe676f8554bd6530fdcd392295645d1ea9c7052893b5692fe63a4eb9b467569249a2d317ebdf58cba6bc9290f8c781f08362fbd7d8f548a7699ca39f19cf54654d70a9240f8444f183c6712aa4cef52d41b695bae617087274f76da256b84c272538e5b9e99286393a5bfb3eda69700d107c0e7f6bef9f717eb475259f3384bae7ddfc7f023624c44b07cc244abd81ecac767c19f19ecb71176f44ce33993a978b6875c543625bedafe6b836fe31343a2ac7da4c785048b15d1095ea5c1633c95dbc7b333080b57c23de20f8a21e5599c1f67c6a645c33ab55a0c43c7b03cdb04a3c044b06687184f40f119533fae39af6199702f66743bb3c58774595bd25f6a0cd7d3a102eac2a7a0957b5080beed711158dbf966671ca319add2e0745b6811d528b29720a33b6fbb7b05ae3346c7cf743a5cfeeb129dc3b1c9dc3bda6f76a28ccc8393aac5cb52562c0d1b1)))
(br 115
(br 103
(pk 7 19 0x4f0aaaa97a02e11ab3e8622b59f9c7a4f7ff26b1513c89aa130e8db8d9fa27aac0544db112cc54ef6530b859f0341ff6c5bd8ae31d4b5be35ad34c87f3a470170bdb71ab65c09d128a1deb4669c90170e7bd580a486d8e5fa1)
(br 89
(pk 8 19 0x625e7108a5a307d66a16983f03116947879de2fb4af90acff3584c30f8701f9afdb709debe34b441695a5a55677d976fe107d48d29eb12f90988d31747824820bfb652e8c29bc4b4c43e25a6b599d9f10b0d8e8f7ffd75ecffe709fc0b65c7f560a2a23057aca20ab6d9f69bbb7b2b0ec6656f5c63aad508f59c82c76fbec040febb84f6c5d86c25d29442a11b4a0b3fb84a5d66150d7b9205a03eba0a35adf6d72ab09465c03ed9a724c7d496b0f99c7ae63c26a2f9583e6167cce1734f5c67927fc1)
(pk 8 27 0x1879487ba2503eb517d86fee7fd4828e842ad7c0dd1295503f4c5f9714bef8251e331f17c0efba2972cd5f9ca2263353b4b59436d45a8afeb8ad21053ff3b0162dd61eafa903d3b021ececa7a95de510775c96fb5f55a72225b65346b53de482ba1b8cc3ef4907dd6b58b84b6734cc5a21b313ae0b1594e081724b60a9dad73e12a4f247c385f2b19e86eb2da761b3d30666ef47bf807259e94a2739f149082b24db24c493ca1c0f731e11ea1d2e96984f725f8c36e117d0ec4b05c27afe71d100b71467cc1bc3a5a7f4bb8d2476a8fe59d1708a6aa3ca21f0f4e6cd475ceb1756016b7ab17dc83e09c3954eb8c87525b61ef8ad169722dfd24c23d3524d10bf8f032d94408c3c24b2496b5f055585c0ececf)))
(pk 9 31 0x777a862c4ad47095fcb1252ce259efaa698642169ab7a3d0a37cafbd47257b42981812061403e06b78e5627a6112c7bf267ca9fc213db0bd12933c7fe05ab7b285c67eb0daf819ed56f81fc81685f0b4cf3bdf70512a0cd2b681a297ff03754311086e8b4be82e14c0e8b4ecccf70b93dbc16e18a7894584e8b369afeb874708cb67e73af9116bc0d3593cfe613dc7cda7a3d1093dbecf9ff5bb6a89fcceac5bf936d9b5c1c05a7d8f7cfd4be175b02d84e15bc4b7588d2ae20699e0a33dfc67fc93c4ad751872abee87c10257ba93cfae5b5ad7d5a8f2970bec2e957bd9444951d9ddf77251e35a82ccf33a1c7ba7b89fd5428bb634b06aabe8d545acae22907d6267b93a2fb3a6b43b5ceeacb17ac18b00b4556625ac4b66ba0c03d7d290abbc16beec33b6587897891db4f2de5b818d1e5309d218f19e7875500b7ce59b93dcc27f3a071b1cb6b2876776788847c4e10d96745d6e3550501eae334d72e5ab8becc2e133a1c67aa078c3669add63399291cd134d3ca10aea0b12c9)))
(br 82
(pk 6 26 0x7fe12f742e1236f8c8d4f5a61db3c71eb4a156095c0f3082c2e139c9c2236981e670ba2d6c20f50bd38e1195b8fa3d95c1626a13d6084f299bf40f0db69ffd121d48754204b3eb)
(br 100
(br 115
(pk 8 29 0x39e86d174239db09a3cb691d06aeda3a56f824ca3a5c72b20bd1ca5a61086db433e8e5085c9d5ff196cd4732d506cf66599947f47b1e34a97445d74e41ebe2917e8b0c082f88582f59f72beba8a78dbef38ac3e3dad7f643b7dfc5f57d9f6fb5ccafef395b38be656d5759f553fa4d118d9cac34b4333dfb164cdfb8e206e396fcd7130bf4516fd5ff5944677ec59a8a3ede981ba256e36fa0d8e67522fbec0f0274fb21d660f14367a4f239fd6090edf1d91c7f923f9ec1b3ff413292c3a7292694aebe2be7c87b5bce3f9059cea01f2da3547f3ff970855b68bffd67d540fc7286068443b9511d12cadfaf47575aeeb65e1)
(pk 8 30 0x11b067b6d3099edfdab1457dc6212d41ef79fa0e2bf9c07d756ad66719e8a2d2e595fb5c45a0f3ec3ea157b79cfe07da5b9fcce6ced410697f76e39d4f3839c99d8ead5adef57b0906d2ae28b339fea8f6ce68c383a57f566d2cb7ca3e733d5506c77133a90ded127b3f92e84f2a219ff60f63812d566b59a579ceec530c1a67b8a2d7fd665174753c2287edbf58ee22bd738bf9eddf8c81fa6748d43ad58a538203efd3aa1d1744e4048b6704f4ce9dc1724365dd6ac34ce86f93841e8b1de4a397c9d1b856a99d3c8bee13a2bca41bf96ada1f2ae99e7293399769fceffa286eeb56d1d70bd1c198963be7c72166daa56d3014ba4f55b))
(br 85
(pk 6 23 0x26ed254e0943ed80fc5174757149fd28e1c0b5a53db99986ec4a79d6d94696764ba26321d826ba3a864bafd0bb2a0776fb9c96dc202da187a4b3cf532f12cbaceed9)
(br 98
(pk 8 35 0x167ae36e582d5571bf8b0f35c2a3d5c0f79c0ecb26b1b554681367d1a13ac27331fc891756e7e97dfc30f56ad6f383e57945aabfb60501f4203da57b6ea5cf206ea84d84d322d967681bf5f77b622ebc31a51395ec71a1d3c715a3d963a695c8c1fd3f9fa0f22769420a2272aa612f84ec70904d4dd8c96434eed1746a075ad3583e52eb10985e75703c3b28d5196721ddc1d32c383e9ae889b32b4e8415d622c7712cf51fcee7126c17e40547ded89b63a767b63faf984a4eb45fa725dc0ce8a376d333b6f19642fbf985ae597b626d47ee327762d39f32a15ca128fe84d1a4d68f907a691c1e50f528cf8609d121879339d8966988984d184c0f45e38cea5d623e2c5213d9f9eecbbf9187425f09196288fbbbd)
(pk 8 31 0x439d60efd83d8e7dab69bde1d5f59a8415f3d4d2a4b0461f5d93ecb0f06336791d6b836aab3a1a3cc6cb4b807d1f4767c89724d78a3a3570b9fc18cd7c52c57fe999e750f0cfbc701efb2c3d330f34f24ba639ea885c825f13865da1abdb87b1d4f2562592eb1247c27ca28b5c6772a79079a183deda4a665613ae8e17c07b0a3e56928d458158b74a46b4a00fa2c545e5c490e7fe1712f9cc4aa9fd258b8fd614af98a0f0dba94aea796797b61763e99a64194323e73449accfd328c69459cbe0f6189663ab19fd7478f6977fe2bbf8d2eda1bb04e33e5145bc3f6a33b0fb9ac1ec4949e72cf512d2a569dbad0e5f09)))))))
(br 118
(br 136
(pk 8 35 0x17675b75fd9ad5e8bff63d77951f16512c397ad29d6861cbd562fd38bf036197f9622efd95433934bcc2fdda8c6e09c2c397ab62d8b71b810e5ed88762b9229952ecbfb4e67ace3a0a5f97cce2fac66b09e416228765fc950d8e25904272b6d011637e775c7a950596d1b876d763cec1ea97d876da67715f6ba48a6fd3b1d209d71cb340ec47ab66b853d8b15febbf834ab146ea77a1571beeb575b31eab0ec1d81555128c0c0ee6c133b0c74e602c775920b3fbfc8dce7d58e1f)
(br 170
(pk 7 24 0x1e705bd14a956ba883c8bb91d3a30e646d2a9126376118cce923bf634b0e46e3b089f6e634abe6b9fe4a66ffe217e5429f6870382a4a663b863cfd45f3a67eb1c5ff8e719d8ff904b2fb494ec7417ee1eb97dca5ae05e66721c8ccf7bc0e999af258e3a0f237258ea7ab596cff197df1f1d281ccf4ed333a92d826710bdea241b1)
(br 111
(pk 8 30 0x24c79b5cfec492a0f5123055a9cbdc38cfa7902d465474e5da79debe9db4a03cff346617b3ff61618464b0c2a4be95553f88cca7793dfe174ec0fc73ce1241183e731eece5895aa869db289c296248c2d0276d53bee87c75db996c2acb11a881e2b5fea12c3e0ef69453afa3ecb0bd6730fe0bbbc8b314559ef79cbdc9295f7085fcc3c961fd2a76b1694870920f1047fcfcdbda0cce953feea7356735902f169879e7cf9c561e74632df0a507dfd5436731198e882d0fff478e29731390311b8b5beb53faab1d96ea0fe5bf)
(br 151
(pk 8 26 0x1edc2e2d33a885dcc829ac278a1b92345965a514d462cdc83c2346eb6b516c2af8e424ff7a070359f2b0f6f7f0b699c2e29e625bdbc1586395b40c2a8dc4e34bd609c7659addcce10a5903d0320876ebb17dc33de81d76fb67cadcd4b0791717fde0a7bf85ede5213c7b7d86db6cc2ee1735882d139b5cce6b107bde3b06d623dc36f5d60788c1f65e3f5069798f5feda597d8272a095f13ce71c822f8b98fc217dfe0f81e8767d2e56e10bb9896dbce1eab1e20b367bd737112c9f7609e9656c72edd76b2ce6156ab12ed17f72cf143d91976ce59bf)
(pk 9 29 0x3ac46e292e629cd74988f7ab971737f9f7f75fafa760f9ccbb33e8f348e43cb81d5407987bba259903cbd45bfb8caf88dd45eb5d16b5da51735a9ecd711b3b8c06f9ddaa9aef4aaceda337e390a23e418ff7afb199ae961cd2c16545f8ce267fa6b5f757dd4be2d35c15a2820f0f67fa488a8dce5ec7fafa54adedefba9e6b32a0965069d80f67709451807dff37fe3ada53fc5cbb04dea912c17fab8bd17c82b2a582a547feb8b2ce05f7bac243ff9a07627dbd72156256a95208c85c1996dcc3b339fd599d6adf7186d6331a96db5f757b3ff6b9fd03bb05b84b2c352c6ba06bb3bdd4a44b5f52c2f253b2076258855f89c0f6f44e9d815641209e49040f07f1c7a673af309afdef0b3cdf621ca70d108c63a22913a76eb053fb86ec233d296d2ac45f595fe0982e223c7c5)))))
(br 112
(br 82
(pk 9 25 0x588ce1f904e9605d081bcb3a026068f0d8f4a5ab3bcd65205b7a0fa1951d207446770a09cfaa04bf80a6609874cea27f771289c1382d4b118f684ff83ef12c4179c27045dd161dfe8c743b434589c19846b3a108c9b2858a4b33fc3cf39ddf2cb03ca5818f44c698789b40c52fbc4b7320f19826c1265a4c5a952a1df91043309c590bc12bd94b13a84a5fc997c666de0cdae25e18e64af92cddc25f509c81e18fe13895c34b1e7c1599af1f0ea272c907cea739136a24f5089e6de14a26eb0b06670e59b44151f3d99b4762ce87e42292aeb423a463a8a7cf4222a9652d9c75169983c1b0ea84965b391ecd79ac1313f1981db909cf9a151077e77df047232c97ce6defb8e7e427059647561e4263e5f9cad4eaada70f5759d70c2ea2c4833027770b2c8f385811ebf93c3b1e713d71ed99cc748c3a252d9dc130b59b043ba10e83b73da77f907)
(br 66
(pk 8 25 0x7256ea33ddc8244833384767dc92ecf5fccea2e64bb98e68b7cb222aadac7d89039ceb4bb7f289928476fd3deea3ff4232da09908e5c20b46f24e1c70ca867feb4b199fe3f3e11bc92b7219f3c5d8667206baa37033920b0a92b058669542f474ac2f61b45d225547759491eeb904ceda7f51730a6851ee647d76f0daddbe22912416d33a8bff21e0cb96b8a7320b5ad764adaf399fea066f41e8317710aef040804a44201e72a73c26bb35c941623e7324e79904f124cc16b209a4710acc723c85464a528bf467a96609dd8735bb48fbabf544955de082d2512255c989bb3f82c5ecbb0ec04fe0b79c130592bad082ad75d85ec157759babd5f)
(br 210
(pk 7 26 0x6284481f9c8f3d71cbd2b18fabee2c99553faf9e74ec8aeb7c88a3385169db8be444affd98b871b9d19827aee751fddcf41ce677922f92a4abb7a3dd6921db8426017767008c2b0ff784a928bef391b88becf1a3077dce7d6372cc961349a13e4f3bb9d09b3b81e3a11cf6c7)
(br 74
(pk 8 27 0xadd41c3d6bdddb5e6b3850423325952ca22339fc27a95f38e7d0e09ef2ee878807ea4b2ed6bfb066cfbf52a8b385a307b5dbe03daee139f3959d69625964ff9080f55671cfebd650acd826dff257b7dd4b5db89cf1147c27f12c9463104e785667f719265097ce2e30a84f39c7ecb6f96fa66a5964840e12fdd4e31b15c58fa0651a1ea6791699fbc4192040738846e4d199ccf12a06a11cc97ddd48f6301f86bd897cc91cf472b78f788c995582d7dce7d4bb191ef5a22df062ce8a84ebc44a67611cf58c61180d61b322c94b60129e5e95f131799c423259511f67f71caedf74198707ce75924924e5595f)
(br 60
(pk 4 7 0x28742fb4a8a51ec9ac7d352a553302eb)
(br 170
(pk 5 8 0x613ecf67b51fed174611739cacd64d7243d98292c73e89ba1161f33)
(br 62
(pk 7 26 0x3f5c2a28228e8ba74a6d210b912130f7315baf9d96ad7326c361739fae6d96af4cb7f2c8d1dd8e7ad7c177fe3887f9acb646c323fcf3466a8d61e4d61fca3a8abce59112fe7b16ae5823d83f333ab2fec7ea8b5f9ef7d081dbb3f4f65bdd6b53f789657d3b1cf5f13176bee8c0aaf8b8cf7e94a1184d51fda85f225716b4a52037)
(pk 9 31 0xe8cc4ce5c5a61e633bcf3919987f0f7eaf8f6155dbd1ee2d1a94498b69fa775dbfe59a2977bd5bcf712b5ff29cfaa587947ecc3a11ff1fc8ae2d1ec8232ce16794646a6979e68cf87987d4a70f29576f47cd63f99dc3e5445dcbc208c4ca3bd2847236e5393aa1084f4653b2bf3893162a8a369879867fe1e3fd547b9ed29fa8265e1c71c3cd2b84c319c720e50a9ebec528b9249e5b3b985d6e2b53955568e1e46fe77965fae2d1ed76f47b842e892938b0c1733cc7461b545a57dc39677fd6abe7e8a874b8607716947a8cf4bca6d146f423951e768cfec0dafd538ccd1f31ebef1c9af8436d2628b194badd54a28d45c5ae11146a13d8945f5da083c12c0fe6fb14a3f8474441e12bda252a3decbe7eba9e58651e60fbcf079fa421e7af7cf1766331ec529e8726375625ae4633c6dfd6ccc498c1cfd8b3cff73ef358478208ecc3335ccf24e63215259d5cd244b33e47659642371197f5fca1e7caad1155733fbe5afcf34a3a319cbaa54fe3b5ee849b))))))))
(br 74
(pk 7 20 0xc3c15e9c867abce75b12576482654beb942fe6bc903b7203e5c73244b2c958cbcfc23ad0b8bce954b8cfe80f70d101bb33d94a2d1b854b2efabce0b465629366460ad464789df753a76eb)
(br 104
(pk 8 27 0x1c223625c4d298f4214377ea0de25f272673aad8b61773fce7fe078dbf203d6c74fed7a11b54566a763d0ac3c2c3c1f33028a5448c33f27f6b9ca9f9baf1c279905359caa99c7d3fa84509dd70ed987561e07b98a8a9c2e7b1eb178d89c407f3f28747b5f0adf652daf7a84be3ae96f7aa8b99a50660ac13fb5c4e1d9252de75985875d40c4e7e734aa7954613b159445f29ad253b3d71bf30c7b19c69542a25081a89393ff3ec25cc4e09ce8098bd2361a930f9e4399c7259bd33b3e2505b2fcec51deb0735189ceb9ac13cecd19b62fbd60afd4223ca2a31d67c5f6753ca96cb24c5b6fdc3d86046bf45518cfd753a96ea65bf716cd634a5f3d97e12778d2f326be1629041e1a332962b04cbabe03c13b9e7827e2d4ed863da9743bb)
(br 82
(pk 7 24 0x55fb8acc8c76cb6f39de8b0536f6b99f422dccc1639baf08b66535b04d1b8acddd2ea250942d763bf79e50e3ad7b441952903c97020ce3f096d58cb8a96c103a553301092336f508e88525b2b45a891f32851f0b9d1dccb3aa193d1602bf4b8474423e69982ca538825854e75fbbac2739)
(br 170
(pk 5 12 0x2dcd64aeca5c973a210765e664d74229525455ec4b)
(br 92
(pk 5 18 0x153fa3e0f09cbfaea586d8e0b7562464c7de80fa29560be4eee2c5)
(br 62
(pk 6 21 0x20f68d29ed4b2ce53b9044b7dad416fe2fd5750e9784eaf4195f7579c1f47bef981ebe609d38cc9b45d7b60fac66f474cdcc9e25bed427775a259ab7c80f0929)
(pk 9 37 0xe9ddd4e1e078edda66e61535286333d4e05b3bb712b552ef9815fd6aa295191289b629dc716d460f87b7f1a59d94821bb30b3e155a81e3d94bde874a92ebffa02f36ba55fa12119fc6de79760f295bfe8852af38cb39b58e61aa106c5c5184ec18b2b36c13119031346b5a274136f4b3a2e2f973ea2b7328446fd7f38fb613bee5221510eb18cbab1ceeb3923fbce075556835a103a2d0e257ab51199d1e95493b91bf176f5827f730bbed45d5c3cd1bee329570a7626ceed9490b14335b931c0f2dff5cd6cda3aed569d5c5edd95977541d5f73dfc5df1e62515a2ae76a3faab3a5464ee5f935d1114652afb1a94a5cd6e14b9c2ce95190789b3b97cea96e3116fb3ead3fe213683ce4365dd52ff8b1cf46959eb5a54aace3271773cf2e136fe34bc3fa51111f41d07df97f98be6728b84ce7fbb3ba081f20ccb2dbefb36b39c20f3fb9ad98e3f8879eac59dd966aa5903f9e5b6d3d6cf5230632ce8cd69767cadc4a8f699cfe9987b2597fccf6d06ed2b4209313ad4a0f83fdd919856bfd61944ff359764271a139b3c5fc70b9cfe131adc87764fd4108cc8ad6ca2e16c96fa84767249989c159de5))))))))))))
(br 102
(br 186
(br 135
(pk 9 35 0xc6153dd9e0b41dbf75cf0c3c1246ad8b09cd28fce9164a1d9dc366e8396e047ea1a4661672b31256fe1fb69fea9bad7f9064ec92a9fcae8b17254461099ce55bcefd296ea78fe163bd16db371f6eef4261ec5a48472af398c6afd0584d6c63faead03dbe350bad6221b1935e494965f66d9bbb497950e76a488a6ef90da18d52544c7e9d5bc3aaae7ab255e97893ba72630bbe4acf47fd4098bbf4a5bafba18b121546e9b8760b3d197c8fb7a9bbf7a8756f3f8de77a701b75aebde920a076ba54d2a4733eeb7dd6da23efe22130595949ebe6fc7484ea87f779d12afdae770ec16630c9ae3b7badf62b905afcc53d3741e567fe2cb6197f111cfd87613a73de51c053333c6ad700c7e22fb09b87b741f8f00afc7e0faddb6318573a151f4af2877d434aef009f84cc6fb9df888f287b9eda6535a06025b5f8642c3bead72b0999fce2a8dfba032a33cddf3adc63d770f5a9037f0c84da2ca5afc4e98a32ce227a865c903e7874ff55bffaff)
(br 153
(pk 7 25 0x36463a8b10985ba458055f11fec84cb67f8bc2d9e81f39f64a0dd52a9dff255671b2db0a010740c352d10a0c260b049e8056cff5fab87246f9e1aaf3fc6f222dfe8169d6e6c86d441638bfc6f1f886f5f61fab55234afe5fc7f0dfc47fbd0504a0cf728b385f4e01b58f56e9ed92bd7)
(pk 9 31 0x14461f385cff0296a0df22b8d8756492146cd1563fe9c1bfd166a81e228f0a55bd1e89857895466780b75b5421da3c150d1fa485df29b8d4166d378af64378bde8e7978281eda7a9bbdbc16afc10bc4c434be9f5c14a5a76a88b7d37569e96a3aad6f8842eb61d7f9256417d973c036e5bb642a7b44b70ada0661af947b6d755e7a0aacafa714e5e6ced099c90656460aad73d6b57eb88b08f5c5e77579d113ffce00711cb4bdc6c51179d2e0a9bbe4421deba9c735e91dbead19510badcb6d93dfd67712dc0545bae79a33b996252e8bd96fa1c388becbed581b6ff17585d426333aa314b1a5b8e2ad827750a6e719268f6444c61426495b5f96eff21a16c51fe4a0c895be2181898d3771a1c455a5b1b33fe826e7eb8436d4cf23117eaffe486ac8c7edea9fa0942eff5bb6d168d5560a1d0d09abdf25b6c8ceade8b20ab505b65f2c50121a6bbfedd7fb4285e9ff10dbaad3286ea2970317dc8933dcf2b09965aedaf905a77f)))
(br 204
(br 165
(pk 7 22 0x8ae56888129c3497df1b742229f25099d452705c345c3f5b5faa82ef425557f9478457f1fd086868de11d4203cab36c23a5c89624e95cc6256ba0d0eea3441a20fb7d7f6e3884eddbdb12877c9654b33a8ab41996a92770b93df20aa5ab04d4c17cf02c2abf49c42af6b9ea1af905a7)
(br 171
(pk 9 27 0x2b8e93c3608d6d6b1c292567f6ec50ed08648a394f0255f740d83c865bf3c92a596caeaf1716d16dec5e7253604e12b3bd10fccab565ad192fe11f4aeb127a6e1da105a49be8b604a43bc5e1372b239a22355ae004c847e72094da5aa223cfcae1f97ab0273f1708c849709edd9423b106ab7b111d2c03cbf5cd7bf3a0151630e89c34560aa63750db51f246a622d7146d5376b94cd42306211d885bdd434433bdcf6ba1896f3b81fe7308b16fa8ab01113e704fcde19236a8de532cbe4b79f2e49ebf3bbd2c424c0b9e0a3bf842e1123c0201575e3b6203eeb9e2dbe589056546e0fa3d82e780918661a4345cfc8f43542dd295bbd08f5c230b8ea7ec82e2fceb5dc25ffa08b727b4b2f09948c9af451abf5b989afa70aedc56185658a6303a3cae15e146e9e70a4904a4ae8dc265b3203dcf2c9590436df479ff94d2ce1a75f8c2590209910cbcfe1015f9794e08f84b60426f43f73c591d024a0bccf50889185b61208f408fdcf5b88d2c27620eb8461b73054d883e58f3c774ff3817d2f9e29b0241293ff5f4f56ea61d39490e97eb8c3faff)
(pk 8 34 0x3fedd62569383e8f20abca436023deea1a07aba6d9dd7e926b9fe694451e8dc0f5faba772f7c8fcb7197a3da76f886fd2c84ca14347e32ea08fce61110db286aac22eaca56570dd745b6d9ae7fcb89eee8349e11c25f4ef92bc3a056477526bec8dd0b4dc7e52326f35ff5be3ce74119d08c7e5e0be10d46173ceadf5c3faf0be48dec09bd063fc4c029279ebcca9cd753add589e86ba82e1c02d3f2973cae02cbd517b344578fd44ea46a58f8d56e2922fd01fae79cafc229a17a0e059a275bea17e83b84a2f46f5a9cb8958cd5015dd7faaa9833cd7ce22b7c57b213435274dd4217eba4bf51af9113082d4e5b298ade80f55c41f3917)))
(br 192
(pk 9 33 0x2b7d81e21bf4091d6bc5e3252efc1ce4233f11456afba6ef9c03b123799ea13fd6a73ae565b7d81e2153f3c50ed43543c126e83d5e92be88afb298f29754dd55531afc644dad717047ba07e74c7ba37a4f0d3fc8dd6dcf556d24a983a7e22b6bce8f0481ff61194d1e21949ec3e4c8eb12f39857ea157b716e75b214322bd579c8873e49a8245e0a5b110bea8b846d95af3c3ca49ca2ea878f67fe21434c2090aabd1bab56b29a4e9bb7445d72dfe85f4e05cab6b6250c4b7a34ae8b3a2194a4e8f4dcac656edd29877d7919435b39f4ebf3fc23630e9250d46e5ffa1feda5b38fddde215e89454a96670521bbab721a444fd753bf46eebdf8454b36cff3750d33d56793bd454e0f950a6ad3f1bcb65139e66dd43dbe1da11473d976faf365b65b9589fba3d88aa1e5b10d5dfa5ba4be443bf15d52d7ec7fafdcfa77f)
(br 153
(pk 8 18 0xafed1e2229530ce11c78afecd43fb70ad3d4f08fe21a58ff0d11ecea2220f538af5c2f290dfe9fa3f6bbff0deba89fe1788784a2160a6d85f4b0d4cea4d7fd279fa12e3296d9338f7f67dbfa9f741b21ae5ae0b339d190d99c16224a0d77b21a4407fd94f643b4b0a7b2143f1086cc2d715f115ec94eba4582bceaf3930c68ac37b9f91f27e2312a960b3719ce4673531979e702d0e868a48d2e6a4590ad9bd96cc2fb338847e254d6ff5381)
(br 171
(pk 9 28 0x1c897232b88a37490122cfc719d56138689402e1f925d6c168b63b04c45ab86ec82ed71db58ff396cbb805931109bbb2fe38559fe09a786d42e794a96647c9a854142692ca8d2d9fea61ca8b6a3ce1017f46a850d2925ce49e257ca4ad43b3f877cfba461d99ee56a7f73ca47fc9890da2a590d926c9ecd98f3b83b253c56b62b070764203887ce08c9327e1924f096c42e9435e752e4e0af651a771deb7c3370fdc272f979d949ea5b7c02a54c9279c76327767c3764daf0f50b7ce9dac4876896afe52d4cf383bfedc0fd580a3d275adb4a651d70ef9c355922dc88be61a328dcff318ff47f0825cf0eb8486d2df292d7074371097803f3ce7c93b6ebe1516c94b536d0a88de7eb961e249da1133a589d0d39eb1610b90d218a6a51e50bfa6e0eeea3c4621bff11286bff48d3a4c69ad8903a6f4b1cc3486dabf47ff3d448dc13f828ff42afa7)
(pk 9 29 0x4fd1d5fe1f9843fc8a776e521879333096db630fe91bd7e77cb650679d583b6fafc2df23dfe2305b29ae7fc232b77195b7df2d90d9dd06fb353f6843f8694b75a704a215bef6018076432775670abf2846fd0ed43ae70c190d094427eebbdbd42465e0dfe7fb098ff7517bf5ae162ba70dd1197a82ca5fa8731b5d5afb0d96c15f2a5a1b2409e4a87496cd153baa5c440a3caca5641cd706f2ba2138470d3b9d47444b67f94785827e5128f53549c0b75a115dac50b85cf3aa59b6350da4ba96f3fcee5b7c97942a582c6f0547a4e0788cffda0e7273c2f03e710df3f11647bfbdd3ce28b855a8d7da2ceeca132795d43b2637c8bc454b0705e02df494683eb94b6bd38ad8456b679dc2ff28775fa2e04a98233eebdcf513a93a6e21b6e7e712500e756f098e7d083665f6630549d3792497db9ff2312463f45a1c42257da4a5d6c8d0b0dedab228775c4e29ee11ec0486816dc43325aa1a3fad00ed0093c2ca1fd2895ef8123f57fdec942df366c5f64f52dc54c3f0ea8a842652f85fa2131dbbfca59594bb7a77f))))))
(br 186
(br 96
(br 135
(br 105
(pk 6 23 0xb74d7cdc4268dd665e219ae366a505bec0e0217f596f54a4070bd9c452382c2e9bad6abfa7b823079919fe407ea5b2b)
(br 77
(pk 9 31 0x739c86d527195576ba4756bf6bd54dacef6ce861e57848887729897f01ef4da7aac76c75dc068b794bd8a460268652270b347bd035aeb7e6671ccbf698c4a775ab155f37012175b6ead4dae4d4afb7ebae371ce5639e3e9c28e6709d554eda562879374f22944b09b9b96d0365018ab97b120a5818f351873fd5461392ab67755338273a4dd4a662d83d9e54e8f11e270912dd61e4bd5ec2295b9584eeb6096474ce6eed04e0933a6e57a8c3b6a2bb09fcde12fb5c47412f3acd1b97470c3d35ad4c2254ef5895e6a4bcee256a3379d6ceb7023683c037b79e9592e82e8db3587d661d8282c0c45e57b14747732b3fe07acc56469541884e76ea42feb14352d4a00acd4a0ce4e703dd6234484d74f2ca17b0a904a40f758a53bce8bed436d785dde9b9ce1503c166a53680f580357055262e6295945ec225d30b6bed6ad75bd461ea9419846f0bc1c52b66710df6af3f83b5fb437b6ab138b76b9c9b795fedb9a867551b2a6ef6f32ecc162331f1692bc4c2f3391fae0739d5444ac3b53852d2c495de9fc1d7bc8f91cbdfe94446a1d9fd554e12deeb73196337bba2472f218cffa0c3c94253d2b41addaef798c43039fd4f66133bbac16c5bf)
(pk 9 31 0x61139b675fb7bdebceb728e2185e041f2c92dda672b81f7f7c954e8afeb4e7d8b87781a2a03d6fd3a49b32e6b733a41a7d85a1c1501e529ed3877b744e7fcb2fba19660a597350fee5e50d3c0ad0c13d47890297ac0a06a790abf40f7ddf6e70ec1d7597b15897d93c94419f9cf1b98cfb731b637a71d1fbde5229dd31877f7a8db66615b98d034a8efc8a72902538a9b5f29532259b81de975be5f68dcbd8931876c1e20a54dc4afb40d51b89841474bd5c3f13143713a527af93184dbafdaf3989f430560b8b452879209baf381455ae56676d1394710c3f1708cd6fb077f199054b75ae51d8e177d9ce630240d61e103d74a9e8139fac09cef4a6e29faa1ced9359d71af3ec4c9ad5da5c823d4690a57136253b8e99cebe7369e8f69c1395dbecef38e9796a0cc276256e0b63ca9cf5c4ab5c289b557bcce7c9d41a3710cf4fc3f7f29e1c2f5399c455eb73f82d8af9fd0d2f6f3dea1d9dc5eaf6082f28d226ebbf029e6e94dc828f110572d258792eba98c4d9dd1b8bcaf5b1ced438afe4724333bf42debd8f9ceba567cd2aa150571609ddd25f5cfb7f2311bb68e89b720239692bd84692b0141894ee5b10e6e6fa5d6509cfe6f)))
(br 153
(br 155
(pk 7 24 0xb5eeb0b1c365696b720689305ad5be67437027350b8bd1cc36c3fa7f4688c26f9009bc718069710cbc3617b8da4fe67318e84e886397b71eec85e0253661c756b2d986def4dd82730b11006263787689cefa00de99cd221a5dd6ac309599cbd3757ade9cfd83)
(pk 9 29 0x1c9dcf74befbe5427acb05a2cd9af75ab208945229564112f9c23212bc6c3dbdf56a75b99cffa5d57ec56ae02985d6ae3714abc4e218df4ba89a44617430f308f5be56378bd4e691d28f9c3550f5754ee674aa479d48502c7e349d3bbe44ae3d605fa57402d4bd28ed90d8ed91026cc1828659c534207a5d6fba1f24db64420a836ea8a1d94f907bf48c2709a9c02d31a0d99cf9478aff6eb2dab235e86f2d95c04c632b709bff9a54efb859f215fc34bfb76fc3a04dcd5d45b1c455a965837ba73b5886fd3dca3f62bdf6dd3a6e9f9dd3705886dc1d1aab0db98a48843c677023a4bfe45656f3b506c5623ce5a51396315bcf063ce697da0cae6dbf5caba4f5ba34eee33195bd1cce4bc46fd28e91d44ae9683588683108f7ed5e3d020b7ca5d1a135b9291604e7a8dd8a7e6375b96ea1c9e01250a95c0a9d232371b7c8f4054416ad8d3b8f44f64e331594bec04ed50e6af6442e35bafd5a6912bf9f212bda7b3))
(br 165
(pk 8 32 0x35c360257c487f2ee37dcc62aca25b151babf89b6fc2be3d68722c3f57b29b8744c3f0a208595ed93bd11280f9d2bb9a6ed714aad6599cc625052c9a6481b3b660c87dd64d7457eda7dabb51a5e8ee3487dd66f057d932e6676fa1c14b2c4a8afc1daf4b99c15967b95dcd587ff6d73b84ce3b46f365e82c062b33b69ce2957e493bf237499f11120c96255a6ed16fa5d0efb054598ee607555bab059cf5c87022b7a460c9175e77f4b7368af662cc4c6bf41692255b00fab693d2c806fd12a6ef9a7)
(pk 9 34 0x5785e39d370fcbc1decd981a6782c6fa20fdec5946663656e6956820bbf551b98955c6105d581144a408f45c17e70ade910ea691b33c6f6fab68cb81ba3548bda118e9a4f4ad2e11ec84c2759c68da2a1d5687117dd891780895beab4e2bf91e7177eb7428568baf0500c686d06d909be46f113d590c60b17d3b7516970521ccf053ac48865979dfb7e05e768b64172475abcd22356833095c4302e48698b17be44a5779c06013d83e0792774566abf2cde88b027b443a97b7289efe8f709be5b537a7289e959bf5ce67fc4539c7eaea6e7ad96fafc06f78791183eac239f2ca3caf6d521957a0cae5745d1ecff9cda421b12493f234f9d7e45e8ea7dd10df63d2cd51ec69b705c5725895512b6d11588fdd45a94b9842379d4f8aa292eb24b64acf5e7352a6b1ed37732dbedef538b942eb493d4dce7a8c09cdb55e7397278a3852c3dc3d1a256fb1497126b5d0a6e73230244c2f1cc6b8c4a24d37170ec1db581a5712724719965c60f81a256f624c0e5f0601fceb544349ff11e6832cab38faca297391290c79caeba05f2731780a0cde1842abcc6252bf134e73d9d7011f9c0ea2775d6ea7fd6771))))
(br 84
(br 153
(pk 8 33 0x159e77ef307c0f7d86d06dd32917cabd6d545bcb10b8add2e4f3468723513644691d2ea2cafe136bacc6255b29cf8b75fa08d5ebaccc273f39cc081e139d077f90a99fd2013a46cca55fb565ab3847033a43309995c9d1cbe5fb6639fcbd2d477b99b8f9731b8263e808e71b9a518d3c8fce79c4e5a9978a713a01f3aa9c876139dc9409f99affa4f0985bfc35ff55566ffeb19d370feff5f4a55e3fc176a5607a8a1de818b5e9c0daadb9594a884ccef38856625113d4defce233c0beccebf03ce7e775948896b660b4dc23132fc7639f9d6c3b4e59bd69)
(br 165
(pk 9 29 0xdb279c6e7808848d24ef65942ca8373d24ce0fdbbe4bfe255fb63dd977cdb40fab478c9dcaa2539ccec56e9cd2fccadaf6f62174dd854ad73a1b7405f646107f5cd2e528ce71bfe7867bfb5142cf51b047e91a5d6617053bc9ee36c904ce64bfda5bab3a39df8fba1837a2d4e84742dac73b9de07f9a5d51ad8a1bb0b0158b60b14ee9bbe6fce38e32b33b60a7785c05b2cbd63aceacc1416d72c9e89543034656a5b7c976e73bd38469ad1b93cb6e305abd7e92560a2b736596c1de6ce1db72a8da1c3e1ef5c3dbd00f581fa70eacb48237112fccf7433d624af0b14a139a5257e9ac0b170ef589809730970dd2ea233d8d4e92d184db2ade0b16fda5dda84a2702cc867ee771dce21692b24932dda8ab08d2566bbf91a5389ceed8b9419be5666333a4bacda275384c1525278a39827d75c0cc1710938ad4c68b2d797b22596f6f31fedcf3f5044ac52332c5bf891f7d811a500f149693aff)
(br 97
(pk 0 0 0x0)
(br 171
(pk 9 25 0x1a426f92bd73ce131f5cf56be43bae07d591875ae4d64a325909dfe2b6b9dd7f4e34d1578b6f39fe63625d66156b2cee0abf399d53fe8f9b573ce6731979b088abc26e53750badcf036d62127b2cad4649b22dfebd1a5cdfa1393d4e250edac7d65a89f2af7a57e24cf2c885cfaa10b74e6ff73c1f517e81eeb6db74b99e131147827b2e34b4b651ca6d6be6af33e0422eb43cbec9e833e98523ad6536dd3d9cc1797decd92100f8bb722c0689e83df783cd210fa23df6b0201e467f8ebed456ec5dd2d7f773cb58faeb09cb4509d210eb9985961dbc452d1f65dc61baa0988cc15bee7b3ed937bb594747afa0f88817f47e8579ab5b273dec25c624d4507ae28ab54307df61775bf4ea84dd6b851104c9404e56a7309b5c4582ff02cdc47bd6e85daee6c48a503c2673fc95e9b9a7169c5fbd6bb2bceb70babbb)
(pk 9 26 0x4a7d03b7eebab98adae2e253a9ba4aa8b33aa73499e9bb5c4629cadcef595fa87b32b53cad9706f98ca1b635d9897a8d234d789ce335edce8f72dceacdf73dba538ce3d7f6f266d709152acdc7548727ab67c7a3eb7c74fdd720c2ead74a39fee15a7bba2364eb9991a5646d0a5b33c3b128bba2461d759ffd51b84e1ee6e04440a95bedbbd4ff0d88a1dcf159d731282be404b292ee09a9d764105492db642c7f8fafb3ec4c41231fffa5b35fe49b991d35f6b649bab3f6fcb7e7864bbbe959054a49ae6911813eea7aa21bd3894265d8bbecac82aabe80b9edf22292b3fe323afd36dba020fa489798744a4f7e8caabacbd08143a1de646bf4dc562619ea1d8ff771fe4456b6190b35de9cf73fd18ef49b8ef327bdbd6b1366328d784549ce5cfd3d0bb3cc7fb02616a2e7f5208d22329735605b9ed046f76599eea0409c102dcf3f77e7)))))
(br 135
(br 118
(pk 8 27 0x3d0cf511b305876c1439f72ae4db1ee3b8ce2363d071492a7a610ed375980dbc58b30dfa6fb6eb94b8ea661d83e5baa1d3d31b29ce3788d547b769e0fdc81d2e8b05590dd4b918feab387419dea98b2de91cdb63a6e1d985c5e71cf54cc521f1fed07eaaf5946f1d79cce0fb6b7d58498d35b6d7156fe13f74041237eb8d78beb2edaec7598cbab895c91d5c9fcce0fa6e8b2d828cf258e2e753d6bd3935948762d0e458ed38c8960daab1d97aa4b5cfeebbf)
(pk 9 30 0x1c566555bc5b1284d66f52e673acc5529727b8accc203161bdc9c7e457b5e706f552ddb8964f3096fdd1435b3b965e71298dc40d07dd6234bbe4e567d429dd07efc39196fbaa6e46ad5ac777a0b30accb7be5d60cf19f1fd1cc90e60cb71b6d27be4c2094dc3a04f4cfae249efeacb45bf4e8b8b7bfa71f68b0aa6e617355eb8c36ffe25b740e0b9d7527bf4167eb77ce79efc1ec5b75fac6b31beef972df56b4d23bad7edace69b757edaaa3f7b955f6a1e6d895e7711a96f63ba948a6fdd6448fd3731d9f2e4b82e8faa0b561c959f81029237b55be91d8fb1c12973bc9e1b1f96f07dd656cfbe43daadaeb1f9de56cfbe59d826f0b7dd3d670bbabec274e0b847167fdd62dd5ade22ce8947e6f4cdfa673f4cef91109912c7efcbfa762bf80f7ec9bb))
(br 153
(pk 6 19 0xf9775981e0f967e7159d367747dabaa5b1905338ad8e32fe2b220db8eb81bde99ceef3835b1d9f4f59a89a4e43b541952b604aa4feb0ed387f51339e8db6537fd)
(br 165
(br 161
(pk 6 21 0x5bb12aaa756eb6f89533aa7fe3da4729b4bab5ae671de833b6e328eca10d518ecedc562e1b2aee9c656afc6db2926f86edc822533847a69bfe8d2bf62d3dd9b2646959)
(pk 9 30 0x5b9436ef47bf110bd82db4a6cb6322ee5d9c6f4dc7e4dcf47831bcab1e77209ffab4ff9655809fb7554e2375829ff3ff45b3edd7786911b2efd371bc7eaa7bd30679acb269ed6f8c86e5cac1f4ccf4a032fcbb5b82c6f7c9669e4703f5d364ce5902076deedb22aa8ead238069dd60fd0c23c446f01d38b2b5550a66db046df1d5b8067feb31662dae2b11ec8b2f491c3aaefcc14b9660c56cb5bd30b3a74e1bc72dc1f09050db7766753bdb26f966956aacf9b4f60f8b976aa389e9f964159426d93b96d4e691e94decb15ed574d6f4dc831ee1f208fb3585c837097a3956866d89ae9c063feceacaa7b0f733fb0366f95ad32bd081c363a563b1f1060f9a556a2e849b2661376107767729337ac54bdf8c82df27711fa759b64b69bfe8cf159d34dae1b38ab65b76f670f00cb7553ffd3287643657b6e87d95f62afdab09e745eec1674ea8d184a47fb805bafb11653b69b8e955d5685d9c56b70b3b8d3010bec991422b9ff2347ddbe4160a13beeb32da5d373b8cfec9))
(br 97
(pk 0 0 0x0)
(br 175
(pk 8 26 0x1a8469eb2b976f51e448c98417675bafcd267a2b32ca3c058f667b8881af929b65a4eb945af3735c2dc69719d32843e31eef29d54806bd0596516a2925b278e83e695bbb83344de3d0b9dc65c8a14907cce5b07293b82dd5b4e4652e463e69ed41474596f7aa2b775afa598100d9ac5c7a69773aac97d322ccb9d7699c1c670f9f94e7bf6117ae0e7517609ffc2ce5b523afa7563e582eee19355b8678c1f7d94accb7e755)
(br 151
(pk 7 23 0xd30722cfd3daedadd63e51fd08217d6ece4fd69bedbada3f222ef4cf5b4a426ea3f059c91876327710adcd735f4c2e11b3917ede21193bba9d3699c2945d6ea610269bedaeb70148e616ea0c075272d2b3)
(pk 9 28 0x1a54ecb557593d8ef56b43bf57e3a976fbe4f9d70af7a6f5beaebe5bad704a5dfb6e5916e1fecf57c86d8e5b555ac087a7e2e0a30bab4c076869b3058f765f2596f96c146f7ea9075b3d52d2dad6f90bb5e483f697c96c6f6c8085dae445fb09eee9a743ae221b65ba8de5fd556a86eb08a901e7d14ed1e94849af2e5714faed3021fe56f88b97172afd88b7a4153b3e9730b75ae26b3e95edc7a1dd7d320d0df2cddaadf0b3fbb71b0faa4d771813ec7449837ba17758f4ba6020f863b7d70951755ef4408dbdabd11147ad6eb699ea6e170494fedd83f5b5b892171fd53a6e8053dd6d34b9bdb2ad2de8828f6e85257ead2ba6b512d6b73d3d9858a6e887956dc261e86291d5a57279bb2ebf49309ba3748fbd033ef4dcd64d63f4b524c269174370d83ca1018aeb7575be3ea5aad48ec129110f82fd610e9dd917b4458e330ae3dd1f4f5bea1badf67780b16ec26098b9dcdda11bc775084e6e4ded464b34e458e69c158a9685cd323491d33eb581c2e23ad0e69c77e47b6e1da5cee32114dc2eb6d9fd144120f9852edd116593efd37034a24ac509b28deb5490ed423f5acb523d767)))))))))
(br 178
(pk 0 0 0x0)
(br 96
(br 192
(br 106
(pk 9 29 0x2b0ac28ce22e56cf3dfad4b3aa1550632fb209786c439561d2c3ded439672ee33741d24053ec2d5bfa880fae7352c94b5e252c5cafea5915979aab23c1eded5ab76739ac8ac86df2de8b1c70f2f52ea26bd77b86c313aee7ba0e209939d53997dd7da2b3941abc8221b1c0eaa1b06d4b6d9812f9ab03fd9ae420bcc3ae2e73055cbad5e416d25c5c1b7dc95f8865279daf7d086ffe9604f56a5be79b4c3c8914a4c5d64157aaca85c36dbc4e21f7f28fe6a267567ded2be878468245d173ff14a218cfbaa17f3a3752e0a6dab6d5515caadc122555a48f63384a1d8a7ba760be633a9856ce42c72dd8e33f37f03c2e5b82ee5ccace6572a0715bfbac25826fc539221d2c561d5b7d8791b28b9f514b7db747244c26efde55d4436d0b81cff66d249249973038f6ce88559ce3c7f218fff66bb694e88dd73c482dc62c32fb73b319c3b4595ea67fd2e7bb8acd49ae497f5ba3e84af618ae2c23dd15bf8336b44b582ebca814a33588b199556f34ba3c4319f758e5915ed710ba4b9d9)
(br 98
(pk 8 27 0xa4244b27735b4a1cee6332d9e255161f303967d4f3859652753946bdf29214a4975178d20fa58ac1c57a20b28c9db5f20bf8ecc5757b749cc555e6753be6577433eeb6bab8d2ac728e69218ce3b4238b4e55525f26712d5eb705a4f4bfd0d34b4abe54c1d50f36eb682421838748422c74199e075ab2e3ce6dd9217fc98216af319cd4bb361eb8adcd4b59a9dae257ca4ec77f)
(br 184
(pk 0 0 0x0)
(br 90
(pk 9 27 0x720f12f6e4650f533756eb55ad174c21293b3856ce415930c253496d8aeb675b81efbf38b767da34d994b046e5c65333be54ed9dd2b951a42c953904f9d1b94d544524b293b646fdd6d59f10acd2cea5a9d66233715d6e55fb7f255f6da9b948b7565367a22899c8f5c5ab3a55ae696ca4e0b4dca6e27f53852ce9751dbfa79cadf2aad76d070b2d95d2839a5c56a9ba4e8f7ebcef950f2996c44e5b7a8ce36abace250eeaf6e0b1a56775fa1db302f5c6e91ade546722e9cdb22416951582cd5fa7756ad62dd4e5b0489417ba65d4b7d76fd2c11aba87bf9f2ea5a9be4e287ee81e44b7cfeeb1e16f7440d43f748cb2250af740d115ab1f6d8b148594b079bb1e93b5dfaebe722cffc4a3377fe0771b56d9299895b7ca6ead15997f29296538f1c4536a607fdc939751a88bced77e81f1d4219df60b209dc0eda33b8b69b677059c83e9632717f38ec88acc4a6dea6cfca4e52e9cab8ed717)
(pk 7 19 0x364cf9d2a46b53ab1b694b535114f5c1bc8e4bf566513f445be615551e309b33970f02917af2a2b52d6cbc56596ba569cd747cdcf39665e2e6cd08b6c129acdfcfb1ab7cd9e66146bf42e721b552ca85e715ebb6baf1)))))
(br 153
(pk 8 24 0x15e1e55a610067e1352a1e0af9478fbaf5346ead4b117e83f561e506fe712d6309e722211b05726bd122eba7ba967da99ff746125cc2a1ee5fae315a36fba27f192b570141e676b95c69f78ed9af5b52ce332372e3469dc57f2d716ce822f91d1972144a7f0455c586f14f67ec390ffceb68b2987fd854722f88ad5a441b11c7df66a6f697075a56ca382bec1e79cf39d3deae8966d70d8296c44a5cb94cfb11052d8e4eb5d1eac2b225b69b431458d5499cbc36cfcce973cf443f51c14f61794b5b16d5b64a671f10462daee314d586cb6d279cdf566f0fcc32e3d85e5746ba1c6723997d8e65cc6253faba02eab12efab421f7d15f1b64e236cf9c4f6222bd7c70cef93a7f719ee21066151282d3754630ebd381)
(br 165
(pk 8 28 0x5ca62181fd76854b349662d5a477cbdb1bc8ba1e00c247b0daad6f5d9701237882c3f53dd6383a04c8575e4ed4fec6ccdc3c88a15508ad5c5603759bb621f90c02efdabc75b80b6c34ab01a7067977fffa0ae776a1b14da9b1c437d81d3f9d996586494ae1d233189df1f90ef5aa30efea4e0b02d6ce26f2bda4530a0edbeb8ad6648aeb7074c12334ab7dda8087e16fd6bd1)
(br 171
(pk 9 28 0x49d44ac974ee8ba52b553853b40f694ef75d639126246a3fa9b8c9b2a649c5ebd1a2f10c6a8d3bbe4b6610534a89ca9f756b56adc0a82517582938756cd3ba47ab94e42ac390e918769ba4ead5af5c21b494fe84c3db29dd564b918addcae298f35ff537af3f4378078a9d33c84bf43b5b8ad6cc60efb75e3169ddf29382b3a531679d8df2c123dd1ffc684e963215a8a34aed2a60740f16ae22f957bdb397e96cc68d6ca6e322f6208ebcaf17920a3b7b3a1d6b8a12f30c191e126d59ae92e0f11dd12be497d9098765b2ba1874dcbad62e3214eca99bad92125ca76e3da967e05d4b3f5129bcea1ff60ed25e705d24ad8bd4efd4dca632171fc6e5b859b75785fe72dcac8cb72903d0ded47bdd7d9e7b582ab5ae17959845c5663d9034dd52de7c48c65b119a5e77bc36a60bf126f72ecf87677490eb185dc633e7764d9f922cacde3cfef14d856c692b235d1a45e1706600ec2b78ba52ad5aa22bd73bd383961468ba3cc81)
(pk 9 32 0x1b55ead1195c12830d55b1c45490db7cb2d7190bc2d6e3decffb6c6f616c889ae0b8d1a90f455a0135cdb3fef7a0c446a54aeb6fa6ec26bd15600d1591594ec2a42f327bc56db94d1056d65112df9c012f2cc92bca52753be4dd597b611bbdacbcea62b37cb6436ad2b025b6d11ea6e864be37007ed022bf39e7d749c5c2b68a862eb7c65d4b61703d2746e2201824515b8cc5d03c6f0dba80622094b9ef565bf3ab8d2ea6da146e5779c6adf198f17d05a4eb725da594ffc454e83d7c70706ed1051152db4d7515988b6c58cbce51172b83a87b1ec5248615e0fe72c82d6a536519753b88895fb4ad43c3a3d8bb1fec5605a2a14b47b4185d5e069d6c8754461512f56ad376dca13502b642cb228abdf3642e645f40e383bbb1e0281ac22181e1b1182c3b756c8cb7f6bec44a22b177d8886fce28acf65e70da0cb2c711526da583be4dd5b3f0a3bbae5217711150f03d8e3229dbfa6d237dd5339)))))
(br 153
(pk 6 18 0x1bc744ff3b64aaa41482fd3ee895559f2ce52d556e37a6eb67d99cadfd4e1d2ecafac5299571f5b81e1bfb5988ab54ea179dfb8ed7)
(br 165
(pk 7 23 0x187a692770d9ffc91fb24b48457b3a3fbb189ab7dfb75ab20cd2d3db8e2b575114759ee8ffda6df1171126215547b1edc2b2ca79915d7491c82bb45a3d54b720ab51224cbdb295d3304b6caad3670ed394ed32b033b7a113580edbbb6d299ffb1c645ccb34e8b7cce8f53df82e195703777456e8ffd)
(pk 9 27 0x297bd241260ab0d8c94e82593dc6a07ee825427fc7d56b7de71c6b372e9eef3d152fb4780bbb53a48c8d4f3b6c5c51b31b00fdd494195afcee351bc134b1114da9c9eb20e053453d5ab53303d43dbea1308894c0717ae85cdb1ed7e8f3dd5d4ba9cc29e01db60af95a9a55fa8781ea7dd65ab542725371110db6eb8d700fd72b5986e8ab4657edf11509afa6699f4eb1ef3b68394c136e50b8df672e2b5adc52362232bf34f5d43c33ba515679d4d5cd350babed9617c7fb29afd377cad54e8f6291e6f6f80e2ed35ac6444fb56c48b32ee229da2b81f74e4e3a12dd50ca893717fd1b5486eabddb64fd92eb611854c11f6c24538f15cee4784fd830fea93a50d5bb3317669dd6c96c7d61a2e94cfff29f7a66e98413ae2794c12fd55a1093cb483ad20b76daf3a4ed733ff27e92dbaeb65129dc5c08d77ba533bda61ae5a8537431035893949c12ffc5355b4de2d6211747b742320955a4e594442e6a5b79db5aed93f37453ab8feba7fc7d116faabf412fbb70cb72611bc9e287906e7bab76da52c84b58494f34e3f2eddef3b4f74d30baed4ca7d714b6bee9bb77fa0f67))))))))))),
(br 143
(br 161
(pk 8 28 0x30d5e4924f3a6896b12933bf51262fd39db5521cbd585749ed10f249d1358c127259cad438e7ce036c44b36b199c774f18e9e3129310f33812bc96b1b6bdc7715eea353b56886a706a4c3dffd8a9dbd0dc26bca98afa0beac4a2c741adbda488789ecefe7508dd4c62baf51ce64d90e56aacfa7626c120794f2e9cbab5419dd5c7f76c9710f0cea16579a877ca557f08c1c7b2f88f97c6a9dab515342321ceb75c8fe072689989dec2791f8b0257a8a034623bcf779ccf2f06df31ee9e0ba2b24ce44b63f6a29b653f02fa87f7d1785af57f2a560934e5bd8bceeaeb3c654dc301c9aea0babe9ee6a7520f4e5c9765299680f67929f)
(br 151
(br 175
(pk 9 29 0x1bf49ba834d53369b74870fb69ff31ed627f4996cfd38eb49ab949b0dd68b3fe13c98ac4af2bbab8ace8a034a499e3851dc4b72d269a2a503549b3e50f53a6c1aa78ea0dc76faf9bbc6717559bb7062d706df0aa3127946654a7fd95ba09cb8d427abf1c26973fedd462df65b35e4da976fba40e8c446e6eb6e83365949a5ee9582bcc698e1486e10fa4def3fe63a6949a24264f5e51add5316de263a0dd2e357321bd9e7c3563b2e2dc87706ba4d358108d66a444d6082d06625b8996ea0d3de6a4b9bc7e52762f6f04749fb65f19586c1352bb952accff8d4e5d53c028e93c7119b795ec3cb00c2a76d95ba2591f75f498e411bdd49a5988fcc0cc89667738f481aea262789e5fb3735fb0549ad6527bbeee98d293bc9498eb964d7773a2886f0e5f8c46c22fa71c43d988b8db4f70ab4da935e5454b79bdbd4e8c4bc28a1f71d3b995c0e5f3923549b488d497e1462ce099968710f5fb0ca95a6c23e9718544db15e44da287fecb8e14ce5f02f331c0bb98e5e3b9978d0dcca4f0a65736609962cb1d2824bf8f2e39979a9160e9f)
(br 189
(pk 8 25 0x268d91b1c4d2fc1aba570499f049ee6307771cd89fb791bc7eea2359e444d0d9789ada222f15c2847072d0165a74b58e89a15bdba55a0704b4d3e4f023d76b4d846310f20910f5adc636f2fb2a695c9e3aa7afd6b39478e7a4c5f6c5d2bbade749789a451a367bc4da4d45fdb31c8e9a8366db1d5d1aee918b38448d196cdc99e2f20de5a570bdee0185e724473fa3606f288acc8281e185f160bc2385ef67a7)
(br 182
(pk 8 24 0x2f3ef65ad6a745afa836f86c8d53bdedf0d9ee83653d8370ea4c6a3bb2b7c1c44f7bd4d0da9f0a46b119ebaa9c6a1b02013f19f2fc1b85f1b7b94700d5d5ace644cb8b6180828ff84e6225ef2317837c2c753a930157384de269957d43c4405cc5e6547cb1f6d86398293f1db4e622e30d9ee2fffe11c04db224fce65fbf1167e47c07144d8d1ed3847afc693d6236c6e54d69d88d7e2357e931a95c0586658773538ffad98cac7dbba0167)
(pk 9 32 0x2263ccc1c11ad2251e3d80a68de2f59b94b4078b7bcbf31f4c9980c628d6f9cd343ff7805ce87bd33e9f2cc8b0be137d452b28dabcf41209e9808de3f516cc7473b32f36d26328d95c124f77bf539a71f2389e7e808497d9c67e11dc33eeee54c549888db7ccb11dad3af1bd1e237e8274d6f91bb422f48f5f758f5b58a57ca136355e9e279f84f73d22d78e57136cb8626d145ff6ecc72199c274d35e4744b39cdb7e93ead7b783331cdb3bb4f6c5846b33d7b9d2c704b4c6af6f2f06c2ff0a693d5e06d351e5f27b7c5f47ba5edbd03d6b1368b759ce378feccee65ade46e1b4caeb17e8a96ba73859c118ca9a35137b681836be3f5e419855cbf516d333a8aa78c47221ed35150e093ddc2572f99c9ea70a5f549997cc48d65bc6a07b1f05d3287cc7ded3b56824b59d7b659b9c1b5731cfc1b5ad7c4d0a1eebfa66395dfadf054f89a7b5d31cde462cf7e33eec187304a355e3eb6887ad6cd620223efd4f83718923b3a0c6fbf5381a4de3))))
(br 141
(br 163
(br 105
(pk 8 28 0x4f43a3ce151c124f5d28469a8f03cd45e0b33d8f9337f1eed190f2d0169f0dc83be8f73fd689a122be4cff8bec99d2ad5ac7d2d5f6d78e0d5c56b63ebe9ff3f98d2d33d1eadc791c4d2b57d0df4c41c7ab4ffb2686ea41a8d8a42fabc77b81ebe8bf6b698249a00dff06f261ce3a1ccf0a88c0f63e7fcfebe95c9a1f14b1d163548f1e3deb7993309e72ac0f5ad1e6a7fd7d50f26810a949ab348e833fab15df949cc54ef10d93698ad5d79390131b1f3febea3fa8892988135d06bb58124988a303f8f98f8d97caea91c90eca68f89b7a2c097bed49e5372d31f46b135c35a02ea3c9e6bd41346f04c44983f8f0e4486cbee6ad21ed77daa67)
(pk 9 29 0x1474f56c9b7b09ab4e56b03a0dcdc221cfd5e09b846a71234b4be3f5fabc9db853df731804c3560f81dc8ffcddc37cbf96ad6556e9319bc7711e28ae344cd581cc745c71fcef1e3267bccb514d4f7c71ef86ac3eaf31a2b151df9906ae57fdcbf3d98c6c3f00ccf62bee8d2bb2b2c6f15de4562647f0afb54af18fc2c5059f8de5731a357ebcb9808330af1f2d48cbcac356da862b57dce8c0694aeb31a3cca21b932d8b144fbf329184c126388b4bb95bdb696b7eb10989cc9f37732c688fe345014d37d7e57b26139466af67fee13965e50120cbe2255956bd8e784731a57b54a6332c8370aaaff899e6b8e3900ab5227f2e80591c6870b0fffd7b7f1302cae738a291fe35cbae60715d57b67241f0a3c045441e5a47a291f79013be5f0384c46be8fa079ff5683e218ad5d1ec56d01f511a9e71cb7dc1996f0270656093853c49b88335fb91a9704ea4636f06a2c728b3f1bfd6d4431aaca8b7dd23e298c6f1ceea7277bee09087ab31ad426ee459ddc40940ce71bd6f5f596eb4684fa414e3f486d931cab47baaff9845a7e3aab6bac2667935238fcc745b31cb9baa6b1a934095e5c562e66309c6a8abf2f))
(br 175
(pk 9 30 0x388724ccbec1cb10f775f8de25837d797cb79eebf4b50ec31fb2f146933924976d45c7624725e0581a3861d8603635241462580d76c23135147277cb38dfe380da1e11980d6debc82d2596bf028fdb56a1b81c43d48e55abfd4098c974a35c9a306b05b12968ef2e231cf1579fce30e2def700d830388d5e7ba1c068b099454cc99f0e5a78c77222408cf1cefe16d1d2e51f4e1f473dc7bab57c65599fd45a062ee922332b9048fbc60d43d3405ef1fa42675087898272d26f09fc22da46bca8a74c93df98cff09db7592fb57ebca2dc7ee328559306b45bad7ee50e231157a3545179ce492d4d75036d42cc8789fd47eaf0aba57908d0f2596e6a9166da8793c6a8d11087f53b604af4586a572241f10ddc9a4f0989351551ef854aee92e335512c9eba57dd967b9340b4480c4ef3993dc81643c5bd52828c0b11e586a0684d27db0e44c9313d8f451cde413653f3db119bce932fdb5152597efc4379667f8908d548d515d38e65c1889db28bf726ab769b5c4bc6cdf1167)
(pk 9 34 0x1c9a8d126224f17dee968470ae0ea46797077b58333b6e52daf3f64892136a3a5ac136705183360a2d8a9dbd0e0626de4f2d6740d19d2e0cd8a4f459466ea5639195ac74b94db61e8c663a3c3715b2e1ac8d6a62117b7b141993c8784765d52ccf733e25be0432324bc070bd9c23810b59fb90b25a76c4364c055445befe19dcd957e57fd67d5d698cf17912c54591ad0e97229693c6ac7296f82d5a21f2387e59d541ba9882d06226701568473f9ee365f5ef224bed3730148ec98867ebfe55ae9541a63235a98934fe492f1fc471ab7cb58da0f89d28d0c77db3c5634ed86a2b12af574878a42c0fd4ea7bb4659c197d55e2599ee83771d5cbddf582c48331bd95d6c50982d06236cf93cbb6391cf32f0ea43f86b4974181d5a9a70fdc736a1185196f00a89c8ced98d622f46b9b975af27771750862368cf75fa473a03307d6b72b33dc445e8d0313b6fbb9887aaad69884408066e65cb3830d64b87ee6aa0cdd58213268555a22dd291c8ceb1579724186b20c2cbcdf863ea3f1d76c5e02dbc46ccc2662b9d8611dfb894e58477c1360ecc04445e3659a47713ba2c1ad795aafaad3b69686dfce24bf0b3ed)))
(br 166
(br 175
(pk 9 28 0xa295cffbd3fda9359336c82ad36f67dc2da36f7dddea8c827f92e965a8abf6d2b88c6d8d60a131de1507c49139d90dfba392417b2f8d118e957e08f791246d6b2b83e21f4c4135f14a6967d4c9c582c46f4b3e1511b27b5c9c56a45bafdc96df93c7a467df2c1426f70bf9423eabc99745df1c9eeda9f2494b68935397d453fb39957e13327247bc394e9b28a40d4575b517dee7781884c92463eb9c4d494a367c5f1364cb3a28164c3c4fed118131be104dc8262327f7cdf5174d98fc66777087390db61e46e1661efb97ce7731178978e775fb290347da6d3b2486f2608f791df69bc770e71d1b5188cc44ce0e64c4381af26e436738335f8a5d9c91ca797fd41f5eb26ea09772ccfe920e0bceee41993dd472160d12596cd3e1decc0ea62ea0dee48afd94791d2e42e399c4efa44c49b575279edd2c260b450dbdca49c61d4327b29199455793f)
(br 182
(pk 8 25 0x15d5ab58faf649786cdb478faa71d67c1be16f82e35c6469dc1c0be971ab33bed1be3e9dc12f7628e8d59f7197e8ddab78e2ab24ea5fda33c8c164f0d81dc8b57a6da5acdc2731602b954b3e9635794382c031bc92eeb34ba3f04b786372b1416b31f8de43a36c48d4f3b94bbf31f49232347e0e1c33bcaaf8e1181db47ebc80e7554e53e19f3fc73b86d1a38e3e77269ff2346d9f71c9038238e072690f11bb4ea9c70c6978ae9f36b8b157e871dd3ecb0aa9c3f3bb8c9f03c90fd2e8becc0dc7086fe9279de8d11a9cef8e47d1e4d27e5182f21e91ceec55ad664d478e8e7fc8f89a9f11a0b27e06773dc2f6331f4d13e8fb12268399fcb59ed02bb78c289f6d67)
(pk 9 26 0xf443c9f3fead05628498e81b8473385579037bfd2c2a5ac598a87b321f28282aa584f82673267b839ce0244e477e2aca3af6156cc1447c44c81abab5854ce2f5f00e43c9f28ea187e22f57933f49c47d47c31c970323e1364d67b41fdc64f53d2cae67b2f1414ef4517ec12f84d4ea28fde93e8b3ddd2dbed851412fe23635dfb8b5540e4147ad63451c1b46b7b1d391a99dc652cf47d2f0bf3fc56a1ef10d81ea623f9f9a6498bc6a8d67dc78e0e5ee3d5247ad08aa9fdbdabaad055aa35f71d71a5af72fc6df94c60a72b5ea3f86c0367c143fca3523e1364ccf39698ff669f3a9c81e134693e0e1ee36e307c168f64da622fb8bcee3781b76ea9c95b6a0daa83ec99f87e7b93f33319cc0d9e4ff84e1b0f209c8f9f412d313c9623e2ac997ec9b4c3e0ac784cab1af447923dc39df09388da6871c73fb2ce649ff10f2de8b1120934bec9b6ad624b39fe47e1)))
(br 171
(pk 8 35 0x5140fd270dd62356026243f2b732e3db046fb8d58247d014786d2ec505d4929b33c75fdb0f0d51fc29e22cf8cb4b295fb842a5e49097e924dc4be6d84afd175861e4368c55ec74a9983e076eb87bac7b00cbea284d431f4fcf7f0947377292e6fb5927a94a6a8029e63468adde52cbd965f038464948861146afc0eab627f7ada1192e4191b58867a369bcdaeefe0707d93188c481b95074501d7e749f1359e94e71d0592398c5d4abf04979863bcba8a07021bc054fe89777a7)
(br 186
(br 117
(pk 5 20 0x56eab57589f7967c0e6787745ab56b67dfbee76d2e3bb1b15c622c482c5e8d55)
(br 116
(pk 7 27 0xafb37dcd29def6ce765c76e912e4e8c1f7bdc3cc613b148b2666d562b1f4c65366872cefce1c5c70a95ddc74d991f2242a567b95d16c565d515bf8e4e8443f7a566305b855a76c5f24924b2bfac5aea9624a341d9886bf3a34d6f5c3da6573f8963a57c4b16e89779)
(br 111
(pk 7 20 0x25c6c92a4934b3685369fce8e638f74f2694cb44d02ede117fb4878d491f8c05dabe81ea5a4b4d9657aa5f4ddca7e26ac5ba4f5e4ae0292ad0386cbc8fd3eea52d9ee463cbb7d2d3f9cb85c61b0d60383426a9692028b035c6a7895a364fb7516f7051f81edf718865752dc40d291aad673065536b7404aa43dbee33dc0ac6a5240d2b93e832f)
(br 84
(pk 0 0 0x0)
(br 106
(pk 8 23 0x9e724183a0dc41e3d74c702f5c66d88b71c71b3b93e0b2a50504ce97ae4df9ad3c3bd16b558c7d3c2d1e85983bd6987970966071cdb71b3c71565e05ba6c0701beb3e149f5c2028f69a66440a7acfb7b3dceda3c26a28dbddc1ac9fda1590e369e229adfc8736c637e6388a5a833f93c56372e0f64a91253dc81a3df8f85d316fdba5990f1c83b7b4781ed32ff685eb5b2cb85e9f3896bbe85aa49248ef0abdaf4780dcaa0d24cb806ee5ba130ac0dafa289236aa029f25f1415bc877c956b6b858a72a481b2dff5)
(pk 8 26 0x975f96f03406b720b6fafd6ae221eae8559f035079659c900b5153d5d4be5ac471b5b927c4fad31f84cbdaac97462af4927b3cdae1290fa53961549462573d9b4360eb303a5cf74b5255a068c4aedd33c041ac43d16dec1751e635693e2f351ee29069fd7ef4714f0b4cae034089e86e21ee103ac55963b43e809581db48601cf7698080ee1578edbf461f4040e8f7d1afd16218a8bf2973110ca393ce7c749515d615462ca573dbd063a97ba49c9ef57b63f091e6a70ef6f4834fb3e0a05655fed37dc233c6c86a28f44c8f70b150edf494193c36cb971e9bf6ab1035c2fe4794f10b782ce4269ad3cf47c77b7be8c3dd6b4f13e7f4a7f4310689f7e290a8b5881c97daad34af38559ca3dd61301cf78762f5))))))
(pk 9 28 0xe972bcb159f16f2c6bd6aee3d8543557af2bff78ef0e57b6ce246e31de4f838a7684f2b40d3b75afecd9426a29ee87aa3bad631166e47354bc07206e943b90b31f1ed52c55a8a830388c8836aafe3963896c6b32a7b12bf628e78d2c03859933d13ddb5140e61a7ebd7e01c52e96f25e49e8f03bff5158968b17ecb3b62b3daa1b293dc0ddde73b28978e1509c9748f96643231d38e76ec47a56fe166f4cb56e3c74b912cf96a7e0715bf76855dc7eb27d243d52f1d2af11b14f7c7a59c6f21ef3db232b88615776564c45eeb21cfd79495682558cf0c1e2e57e39946161f25e8bce9b1c724a5d6524a3e2bee92e4b1255b1fcb1c84d50bc362b7b9315b3e972910d63062964d5a7765feb8c57d98a5b3e4839a9bd1a17e97da02e35ad541ac02e94f94b96846363bc8e526d2fdf2ac931784aa0d053a4963)))))))
(br 139
(br 165
(br 161
(pk 9 23 0x3f1584dc18259d9d87428cc69abb32df883bb3b6ca43ab88fde426c8da617aa5f91a74ef65279ffaf2d303886326305ef6550feb4c6672de4d135dd9e21ea8fc67e793bc9a8c419b0c4654a67574b7898ad5db31062374afc18b8cd2d33abaad19ed416c7c4f5bc7e02d3d8fa5d2d33bdb56abb943f3bc642d9241df404dee63922303eabd68272e96a3ced95a43c131bbb04c46ef23eb30ebb877cadeed798eeaf2aee89a4305a8a8d09a3159d895d3b85576b1759dec509926b4bf5da7e6862623632af9917d1bad23583f3da9b0cf2e95a3e9955d7904ccc153eaf91b1e410ca8e3f5a86775796db3e2fa372e191f424e66ef07c5728e1b4d0ed89b1fc19de7fe24d2d04eb55d4b8269acf83f9a574094d1710ee1ec7cbe0783478ae37543e95c085d8daae5478c83e4d19f7d04cfd6acde600bff06f293486419ffe9f5)
(br 136
(pk 8 25 0xbb137ab14cf46b2d6a51c435899c6ec94b597ab752d7b81f0ba75bb24d15626e9fbacad198d830473ff46b8f98571f72df9761f59e6773086239472b1f899d596410a41c5b7b19dd49ab50202a7848368326cb82f9d4875b24ad56cf9a6c7d9724ab92f62cb1700ed12effc998107f0c4195af719345c1b3cedb4ce95b9ac4834f3bcf44fca278983f970a2be58aeccc48475d9eed34cdcfad5)
(br 166
(pk 8 33 0x31db52e1523e5fa5e8abc8ae322667b143ea5d9307c759f752c63350f1472ee8ace4ec0d58a313b6e9278fc2636076fd2f1ebc98f8a238249721c4ea81392ef25cce495de392666cf9dcbb3a5dbff6d5a93414a3e506d24eabf3f31f3474cedab507ca3824159744ed8e7524cb7733ab2ec479d04a8f1a1f42a779e940d92415e426b34622328ccca9aea52b1b054261743df1da623f6c8c4cf8d12d2b14a3649811e679a1d71e470a98ccf3ff08e8d2b9ef0dcbf11b8c9a41da2bbb07d6a51d162b09053ffcba1defd24edb123df158faa96ab7a34bfbb65598277b)
(pk 9 27 0x32aec0e1d3f0ee7bce8eef426631b698afbab5922be59671605da38e4e69947eb5057523cea6a5cad1731d9aa190e3a36b31ea6ab6dabc75d6a288d7ed878bf77b13186eabbdd5a0f8ef8fd4123bcbacc260a3bb34265be3c92cd59aba2e0bb1d9a9a36c1f0db262183cabc6ce2628ba2f6c9ad4156623462577771c1b64eb483414b98f1e1b60fa5a23759dc275d7bcc9b1d86137bd3d2e9a093f02a0d837ba9e771ffd6b04ae8508e0d8343fb33189f6a3bc784f836382b04ee08fc6748f979207c242e8eb1e5fe386f69918e56e5668293df4613bf38e2c630917fd47576a1e635bc2e4dc52bc152ebcba56a3a3f29b36c669f467e3a0b258ab11ddc6924fbf324b9eb8c23825341524d792e7eb175b14f45c09623f33cbfbcacdd42609a7829ed50569ecfb61edb09356cbb68ee579a1b0b7a2d3d8a0abeab5b586973b9ec8e63670138a8bf94045f176f68b58b2dd27bea82bac4f673a7acd8d))))
(br 125
(br 151
(pk 9 25 0x31cbf575f41f2097c8b02f78f70cade1397e3665af22fa5865ac0a9008506caf5d22c2697658d0c77b8daba02f783c52e4e6976f82a69bfa6328d96b4d831ae3b4cae0fafa41e3e8763f358b0c1f6f72ed362d6370dc73ef2fe8a0d8522663e611ca382b7b5af3e48fbe298d47935fa1745809f4af1f48f774370561b2dd61311a3146aed45162becd4375788d06a2df826e5d0bb4da0dd8e9db2d5e724126a0d7ec3ea1357d8e0445bdcb788d1a73d3b4698bbf424877583b1321e1ba2cc72685119b1ac1dda8be4f7221c5c36df0107d16062c4b1c169ffbbc43a79878eee049798e4da285f4f4620f8051ac1286ee912dbaa2e9b06db46bcc092ef9cb823e9fa6cbe86ee63563f18be4dbe88181a131d8a3d7bad7e74d1447c2849f346aef35583f8b02f9a47bb6ee66dd9948777e6737782f58c3876069ff3b8987edd439128d1790e26e4bb65230d49bfa23c4edd69904235723dff0134c2465139473ffcfad1)
(br 161
(pk 8 20 0x36449de2f8be0e6d8f208fa68c0701c4d5c0f95db777a8081f20f68251e24c9b6a2bd51a82641f5d31d56a49935b46486fb839f8582e88d893aed4eaeee3332b8cd6a3b01cbd8201e900f97ee3fe83a28b7c58da264d012ba2df717b6f104f70481caf76098aecbd46a02ab0df7cbb3ff6d04ce77c7e6fd14bfb54a308f899db57b3ff258279a2df160984b7be65787f6a05dd9cd5f0effe12c8ce6235a84dde3356f20cd48d60f88cc1690e3b92390efee7dd250dcbe9abbab)
(pk 9 28 0x3901cdb16807264d33cc7ca0ec2c1df305a7e39130db8d965aabe84a11f49aa2c19c6648323318034565ac4fbb92088cbf86ec350a0c655e61f49c6a1fd26bb943763dce405864d41affa88705bf62b9958cbee1d85641b6f536e5ec141686d94fc23e331955b4673e3514565e394ba0fa96a56c6b625f74b8bdd4395717545628e57fcc13cb71ef8263f653a9584caea2a1e1be1d520d2ec103b9750e24da6c6aaea5ae37eb2cc57eef848aa3e89ba9ffafa4145c69ff4931c563b677b97730c5c778331d6f3a58c5ad79ca5a1e446077ec93a7ac77ca4905ac4ffb8ceed184332e3c6266aadf9c629dfc50cafe8a1f898c18c524bc9396328fb241f64c46a298e7e63c79c636392f2bb54ef0981f98e7027a8c139fc9346cb32abd1edaaa7213bfea01c0d2b62afa8a5bc93cc5f168d2bcc61fb909bbf24e52a3b580f865ae096b96eb065357f1a2689827d25a912fb8fea80e4996b1646ed62d0bd)))
(br 120
(pk 9 29 0x13bb17eeeee5c23ad656df437aaa282c9aebd23a0c9b94c533850ed51a498fb919d26f232ad79bd19e3dc7bc9b50126991ce2d034ed7e0b5799e731d9cdb797f825fd14a296ef23dcca0f68cb570c7b84cbc892a959ee9739c381cca7d2f3452a8128ace04d45cabe21c9ebf19aa1683d85d364a80fcefa4a309de8ce05aa3b06a0686d760b51ec156a7a1c3b5f829b606f1ca79a2dbb242deef73588764133f69f82327afcc65633e4ddafa731db57a79352ebeafc23fd25f156211bbd830e06332f24de4871d95e7e93efc5efa3136b131b14ef0efee0592a5ee6fd24b3c2f6fd6bee1db937f6d10e51a5ec1618a5515ed9ce25b156a15657dc155e0273231452f57fe9637e3f42815346a5366dec561a8afa2f39bc8d1a1d8eca32b1418337b7abaaf5fb3c0ed1a5ebf6eabc46677e80b6a8b964383b727e3f61d5e67826afcb0348218f29baf736f14af6c4b232bdce4be296c7e730b77e7)
(br 170
(br 77
(pk 9 29 0x5111f0295fa6ccf75a8abc8bca57b67b7930ecb6225c94d9ed517f1c169211b0dddb4a544cee363e076f6468712c8fa761575a3543cb6bc8e8bc4f0be7076ab6207252b87afa8abcbcec343bb82dd19bad1ac52daaa76bbcd26693fa0550f37666152ab757c0ae477e1e0b387d1588fd64cf48fb14c60a9267775aa1d56061d5b21cefd64ecbc819183b5e4b10f24b63b1a28e6d15ce17df3aaab57c3b2e950f27fcf4238242968b8d3474bd1dc77bee681c0a30a9d92b9302c2d254bc95998e8ffb30f4cc123a1e59371a683b5f540b6893c25a8dd89acdf38eebe8e8291944ae489705aa55536ce7e0500dd3b469d312b503e1cef196d3aa819de5e4b9f93c05c72fff7ce7a13c5f7e4110cc67febe9de3fa251924b82a69d255af720fe48eca2da164ba8949a56082d1aeb03b1f0ed7f625fabde72665f5fa5f1d24aea2ee495ba1)
(br 55
(pk 8 31 0x1dd5d798ca419ba42a3bccd0a9d854cf05aaa872dbce33ade7e055f3cf9661f5178eb87762856f3b858a4aaac8c3f3b99e4f3ff7ea18af20b457822f65ba88d0ebb3a11cd6cb4bd7b0dbd82dd419aa333c3b0aad4ceaa4f6295eb6579d17954afc715bd438f42c464f3f1ff218f3d7ee83abe9f8bfa4b12bc1ada9703a1d9673bab151e4f7b79a13cfd331d58b4f5e72bbcb91def3bac68c10a7ede47e0b3fe1dea052f2bddc46437054b8feeefc338ff34db3b607b1f1782ccf5ad7e5ad3d33038ea843644aed96ea4d3dc7be3c90be898657b90aaa8ee7473d42bbe9e9344315e4cfd44afa2816345f39cb178cda2f396d822fbb0fd450e8d1358c9ee35ac7bbd2dc92898fed0b17)
(br 44
(pk 9 28 0x7a556398e30f5db35582eea5c36f67529df2e2b17b28bedafc4d5233416bbc9eaa7e1f84b4caacda2051f96c77d16388e7b6cd51586e975afd773585ebf1f9ddba4f63a4afaa27a3d0b3aff684950f767c0eebc7196d2bc8d79338bc2361adab0ff7b6e8159aa4cd9707f9b24278f274c7a1267fa09e6354504e716dbd99b25edafc2e1e75f75b0cf74bbb8ce38bc57e69f89e92462f8583bf1cc96de8cd17a21963b3e2f4b9d13d1b420b94a8a696a073d79ca7f5ff312c13355562f39ff8ae66beb2d45624aab643b9c299e66bb8149fed81634aac4cb954748c4cc252ffa1d1fdf8657edf236542c7715fbd9b61708ebfcd08ff43697038934682cf7438ec91ce4917a25f8fd1a7702a782e84bf7eb36ecfd58b6b7d9367de775aab12b511d793c741558bf9640d6f2befc5f1fd1481bde3b2e1c9fcec1dcb67782916d7a8a7bc8dce2fc9ecd3f33c12f6ce70b0edd8e416847b8fe4e3c37)
(pk 9 33 0x9e3dd9a155d04817db3cf8e33cbbac9db92c7f4ae95ed15dd99b1a7e918a153d458d79974b6ad0effe26cf7515ddede0cc2a678b60b56f278f78f4fd8f847cd63a1e4841c73a2f01736f23bd9b1a66df89f76233345b52bb4bb6f50e79250a0afdedfed3c8219b6976f65f92f38b8f53405db6af608fc5e775fac44dd3c88c9b4554279f815053b318cb722094e199ace1b772bfacafbc832531735f2a589795e2a21fce3a3f3391aec0a66d781c46a1970fc7768471a3dc36bb69b8c2ec76dea4cc4173fa79efc9a5794b7b2dec7d1acb17a85e8ffba88e88ce3f2de410140aeece4bd1cd438ce7436ea4d63c9550db268a6f1fce2b073ce122bc317efd2e75a27aaa29670f5dcae498e5f0ba052ba0908ee3f3a8aabf5121dd7de7758be14b1bcafc5b58cd60bd108f9a1d0e85bb2fa5b17daf0ccf75dafd24158a33f024c729b56527a0dc92daec3b552e26a3e26d1a11e78cc4f6d3ba4bf51aa1510b))))
(br 175
(br 115
(pk 7 20 0x71cd6e6aeb7d8edac9afa5b09ebe5b0982827277170e56b7c2d14da1d43efaa27c3709f5435269efaa27cf9574c4682f343ba5d65e051184c132f4122d4453cc168bd8eebc6b3689f442c738b970750ecb55d6410e86e5d9f0588f82cbcaacf8bf74b6172858d62617b3a4e597e27c92099d8297cd)
(br 109
(pk 5 18 0x4dc68fd0626ef9bf51afc7472f8ca93394d8d452f43673a2dd0fea825c90b)
(br 105
(pk 8 22 0xffbdd4dade57a26e8f7a2e3325141e7c71a796d46ba668be2ea3ffc0ed3e1c67c839a145173935424b0e85a02e6df8cf9f8c95da2a406b7b81af3effe8757414741f71ad64999a3dcee39cd176996f0c9488e106ee9f0ebf05a258937a0eda92d9d1dcbabf568f7ae99dc607047325773ec982f3049e7ca2f760b74871da240ba783588cd7d0389ef745e387ac51ad70e837126c10587672cfb346ca5ec3a09ccc1b3e1db1c36ffe0aa941abdcc31b58b4dbc16a3414b50b391dd5281c3b67dba3b9697)
(br 95
(pk 8 21 0x1a6e2f69d106f28726786cd098433f14bff14df4aa1d098fd7d05afb936bb8eeaa642ba2a719a7bdd8e469908e26d7e437cf90f2e2277fce7367d9c8707d428d0aafd033ff5f5b4cfba19d8ecd52174bafc9ae7931049545b2c643f7767d4b26bead629da79f352e4384dcfe0a5c87a12f8bafcda1fe569baa375b624db59fde0ed52c57c9acd19346773dbcfb98bfe71fafac9b299cff9068a197ce1d97cc132a4161f4f7da9707)
(pk 9 34 0x772f8ee3ced87bb97dca8d891f61b6ad48717ddce4e996475e6de1fb95164c8f912f6c46c48262cb126dac35ad78ee092e870708c9aa28b4ec0e589f8d464ffe525189a0ee5b9233385c64ebcfc648fb7544fbb2c3ae545860723eb5b11382a4b01fac296d4ec4d91267393c9fa8b2bbbac4615e90ea8f30b7ce3436ddc49806357496c3f03574a36eb624fbdad147591b75426d90f3b12d1aa299d44647e830ab9df843d689b23e76ddd9f14835ede0cdb5e7758e9596f474cc2739c5b1b51515d2074bad7341d3f1cb296b1affebf4591b0c1192e1c87eb09687e6b13df9a5fd16a8b67721cce295428d4b8af779d8b75afc4d6690ef59f4b89a2e0746ba58975b921eab9de44ab0cb17aee8b65126448b6e971b2a55ee076d5a88d430aafc4b2872c8de66dcf8582d91afac48fbac2a3567933e7e2de6b4db2a35baa1338122ec988eebf45d14af0712c5bbcaa95e16a243f31d8eb0b4af15e0df6c131225d69d9342a062a8d9a32abe1f0d6aee5bd7e14b168d11a750ebfbc81c16729e1262e586075faa896a28d13)))))
(br 209
(pk 7 25 0x30c768f505abb1c1da29e038ec57350351619071d574b876068375a8b31ade5324ee19e4d0efad0ad5c6df06e5431d1ef47d0f5ee36971eeea0e3d720d9d9295e65f437bafb89b960a5093414bed87b8dcd9695196f82ee9bce67)
(br 180
(pk 9 32 0xee8772c74cc12ad69f9cf750a5a351d08f985d449709c69b60c1f8281d5ac1238622f1a70755c6469e7eae63f19f458f9861691a5f7621e5cab1a43bb87672a17336e58e5556ca22e2f9ac0b42a5b1d6d05279b547aaf2721dade79c155d6d3ce41ed055140f2e6d8372ba1ac520a5f63a3c2ea37d05f46a9b451f9f183dc1d23a5d07e7ad2b40d63ea1ebeb9b8d3379c124f20e881e862c0dbce46d3735ac14292de8d1dbf8c5f839502bce39aa79e885cc94436da161d69afb248f17c8c8f1198be47164941a840ee47b9a84739997dc8bfd24bf7a877322e1b5517cbde8140a3f5241d101d9a64be19be857cbcca1e30058d072de725368b029783bbe9dd43d5d528371aa474a87be363e11d12d607b8dfaa1ee6a28f976985c0a998fe0c83a291e67ce1a97c31ddc6a0ce485d1e5b7bb34926451ca79beec519ae725caa8bde8f2df)
(br 95
(pk 7 24 0x33a497d735762a2c3b67176fd6710fad20955cd1add20e3e775adbe7fecb522f95d9f6f905ba7747bcf066d21b4c67c985f73bb1f8760b07007f388ff57d64d8acb3b8fd428d0920e5412eaac596cd7ea565cbcb919)
(br 115
(pk 9 31 0x32a946a5cbe56898d55ec71facf4260e2b8dd6870253ce67eea5f858758fc198ed373629d70d1e4f439cd987ef6998372d32f19d462ced1a819cfabf6b4c52357b6ad6a48ba1e4b5c19a836e35f0eb156b6f84d5013dfa355e15a111bac13e72a25c0767806365b62a34a6d8fa3dbd836f7399792fb51609c5c120bd4a2ff40394fea55d6c5ad15b8fa6469077c1b48ec517d4b39fb0633c5e5f09a378c11e7d3fce41b28930a80357b5f07c2341c795a33d1f6d522089994d4d321994bf8b734967c2e131abce9e670e8e1d650862736d5ea3525f99ccbcaa9e36656f86c13c19d6433b6c527abc219124617fda20da2e77cd6a74681dfa878d6a916ce99bdb39c8b09a78673a460daf96cc60b6f97e5e739222efc37d633b1e4702ece5b1ab1c2695730922c7714bf50f512fcd5d65b3ec7d452fabc2e3dff5be7e8db74976717917d6d375f3864f8ca62c6acd75494376986e0c97413a51e03a792e8f97d5d41886cd1046dbad32b59cd3cf82629af74b1446ea6531f2309a1da3aa00de1c74163520bffafcbc8b225bacfa482c41038d8bc2ee621fe9beca17b284ea8d59a09b38861ba2d157)
(pk 7 32 0x6e8f95428348e972fbde0fc5d12686e36d36f68b1ab3e6decb71ad40d9e876f41ad4438743714f18d59f69bbad60f264cddd06f26195174586cd7b96d8edec6a6decb1971839ccb6a11ebb8542f62365724a3098e6b542ca8b671ee68d6a74e927bf47be56eb350409d166b7413655099504b61e506c71b3362d6acb64dc689))))))))))
(br 135
(br 175
(br 151
(pk 9 26 0x4ebf3feca3a2267fde71ffe2903bdf8e09a7e58a95ef33e2fb445c18e83133f4c42fe0c53dfcb21e27bb63f1bc2ffb8cb06930f09c6f3b6228d9317df750dc041ac6514c1b74177fd79f7995d6dbd2bf20c834f5f1cdfffb837fbca6c7ddf33488ed8fadfa6217f1dd2059f0399a02d326ba49ee64107d8e67f7474d168a3376d6b41acd1644dd437533de024f09ef86b20c9ec518e8ea62324d6d730ed9f7df8b9145835acb58b88cdc686e073fe015f17d499a44a7da668274e3b1176ab653f36705e87bf04e2641651f88d5ee24f0e8bd8922f2d9f1fbdc223dc47e631cbc0ba97e296d71bae2c4d808e45c522673d39c643e24b6957b782d5ad9f7503a8a4663aa0c6a8220ab89f28d16cd087efb8c529a4389d4eec3e97e37a1bb283b3fb321b978742d3aaa52ccf7a2977c42f7bd45cb05fcf0407e5a8370ec6b9f2d614a3b3fe65ca96e76f167c4e7d49ec3514be46e0bac463ad9fb6625ee5b77882a29198168898ebea2af23a832db357ec15dd796243b8d7991b)
(br 116
(pk 8 22 0x4ab2aec5f62875da4af2f47bffcdf7b96c969ec198e4b179b10bde8d87e1d916d2fc4653602a8d82721db3e4fcb0d7744fe957cfeccb61d88c75795310a5eb14f0837be2fa6644ed2fc74c8f64b76a9064f013a5794956b69253ea8761ae58e9b65addb531dbab5192ed3c3b7efe27665a4a77d20eec49e6f97efcdf0765c723ebcb27ccdd37fdece08876139ce02233306bc0e1b058e4333f75a2d960eefc1dafe1c43df9d2e5ceec9e2ab95694cbe57a7bff8760b06b5d86dcd7e679208f79cd)
(br 106
(pk 8 23 0x3286c1b7f5f87f1b04ba562413e995c995de0db6f13de732d155c911072621bb91d57ca8dae52d3f9374d8230dc87bb138eb2d7fc7fd2a7bdfe0cb30713ce16d4cc6d2a02cd306a8762f13dc8cd720727d992d29bf166af5ab9b58fe171f4a49aaab5889c835242cd3fee1dbc41a781dc89fd47246390b269c5fd5af42f1ccaaed5a3a6abe25a1d036546d6a75bf59b3e4ede870253490d548a6eb50c16afafb8880a76f76c735401ba76f32d784e07c731f26969ef00d4b8c0709d7d43c297fc867f07de96a9a64fb8f57e95119967271c2399a5aeaa7846b62fc88a81b9dad5fc7fc9f30be69db4b47d10d7907d062314c8cdd6ca131b6729ebf1d05eed892d89e3b0fbcccd7f67)
(pk 9 35 0xe1d9788d2426c4a5a837516c95e6eb9489709ee0137c8934f745bab1dba0b09eec568ba98e94681d252de6a453afdcc64459d6652be5dd50d8e465df7dc650715550ef99db25a1d8d9666719c8cdc21b11af99befda7506e8a8b05847279d6cdd2233aad94775b1ad6aaf03bdecf85d06dd09bf96b0bb8c1f6394a1b86c9aeaaa539c7a4f78da5a5d8b9972a5fb38e70bb983807da6771a8c0c4e2558bc33df7cfb8344acb4c8ca4ddf539d354dfe66081c5dba32e4eb1193c2eaf7576c675b19cea2e1b14caaac18364d7d46a4d5aa9d55b45e09efcab162fe51b90b7f092ce9022199c2e290d8e45ef2be71756e9d56b55f75acbf10d864d7bb3e4cd765e951fd4c1ba6214efc359b487836051afcb4533517ddb2541a321a9de3e8cbac5e5f01671fc369696db49bcceb0bde68a19d4e49d00b341f00d5a138e8e96949c576bef103b8c6a8b05ad64f5f8bc2a63bfe57552901a1f338ed926ad04719ed6ece5d4d3964f296675bb2331f357918e3eb2794ca0ed36b111af20306d6f997e3fec9f36186c89738ce5997aab8596c339df80e9a5b7584dd42e466298357bd))))
(br 182
(br 116
(pk 8 31 0x5d8f57edfcb79ca60b438236f9cdda7854535bd6232b313d627e63bb6552f008bca6c9aa8ec8b7789d97aec4611c2a7793c77983478e2182310c3caa377ca364c029ee43b09c55238b047b47423acc9eb17b65bf2c37d22548dcd6ce61b3dbc8c7b329afa46b0dab4162f1d6f65532631e88e8331dcd5a1b678aaf784c7eedffcaa6b24f7af90516cf8f61c079698dbdafe4b12cb0ed62494f7187fcd5a21e1b6282c6af3b6b7c6d3f004fde8d5061b0594d96bf2f116dfafbb31fbce695464a6da732f4967)
(br 166
(pk 8 25 0x46bf138a534a5bded8e9773b04ee629d96c0dc45879b16d8060f897b06dde13e51f497f25947a1fc96fa9db43b79c7493d25b31a2c150365917769740753b2efa0added1378c1dcede657236cc824f4ea7aff8ffe3c4b4f41c7d0587676d23887a3c647907d7a441f1e9d46c0ae51e09c7c8b1f4b8fe2845767562bd71d515be72dbab7e1cf388b8dbf2a5fab4368f931a1cb2837e731fc71ec6b1a46ca8fc03af61d18e9c64ed87903422ff8bca717fcef4237932d50470278d2de77f2e876bc8d8c6678cc921e551f314576b635bece4b4c51faf2aea51a3ced93df77aaa191782d540e946e177828659c45d33b47b4df398b3cf7600d7e8d1bcd)
(br 106
(pk 8 27 0xe92d0d9b48d681893c6df559318fb926c195bc606a1d240e3939889e4abbc26be2fa3c1f1586e555f89d94155fbfe5b3341399099caffa8be0f93dbda5a5b64e87935e822cac981d04360627ba0f7c01f11aabe5b7a31de9ec0486f9310c33d46d5fcd2bdff36cda9a1e4823ae308efbb627827aa4d0f23ac9a5188696dd8c9bd2d75443c9ee326aed2d6d530660d9315e646dc66bb6f8fa9681cd413388538a7aec3b3b65b0ce50b993aad3619225d9ff7a0d6b4bc67ebbb59def757181d7940d2d01bad6db30cd5a6c4456b3b95f44ba04fa519ebd836239120d987c71d760d827eaf496baed1c8bc173413a1d3bbf0db8215139de4ba077bd031c9d5e59a9be7)
(br 163
(pk 7 24 0xb19ad58a7799e746af14a5b119cb3528d791953a499a5ac44e97bb28cac426e25b17f9c59e3912329468c4b67b495f11fea26afe9cc61b752d8e4bd5e8d0be1cce54adec645f7509757f1f2f9ca1e8d629dd7ce53e384729acd28c64362f2db26219ed8fa489cadaa17fcec7fb9ff)
(pk 9 28 0x1798e6df78d57d07c9a02dd71a0d7c65dadf36f1278d8dbd4d24374771387a8d94c5ebf6ea2c65b4074d3df6a419b6ff1ad6204fd4b5b28c91f0558df8b7bfe195db19d594150426cb43728cdf6d8b384af53998325a651be1e25bb7a4eb9a269cc49a46e1588c9def6c3b70f7bd944c8b2bc466968dde57c070db0426b1269978d786066ba1e4db1f5c2ad6fa557c21f7607235b9f38dbcf9040e1388ccb6e31ec133e8e56f41b83fb51a8b29c796199bbe66b7c270bb0d1ac9d6a499f4f29886572358d59c39a70e48c23b7d2aaf4ecdbe9234bc1305b131734da9a66f17dcb6bc827746ea1ff8dafad36230e3899c6adf4317b67b19589ca551622d3675dd2989bb593ca33a9c6a834b4eb762f20d164607d1223e3623e9a34df9cda9a263dc66556b5f0be4670f1588bc659308cd5a6cda9a0f8747d22308e8daf3a6762fde5d4e8a7258fd0f0e4c8a1f5b764af086d9a449eeeab58676d5)))))
(br 105
(br 103
(pk 6 23 0xff9939d51a351c042e7309419556c279f80b52896652f05d1ead7bcb602aac7711782d7c5de5bf0cb1bd1d1b3188c9e5767c2e8f6e80b4c0d03aed54d197dd4a7209418e8f241)
(pk 9 33 0xc9bcd1a2ce3bb08c779db5f3de2ee164d1e21b8c1f4f7199a331fee51c238c8895408ef5b3f08c79319f477e1345811ebc4eeab91ab8c4364cb38f0586c32c655a628731fee08e4f76c08e6b2390302ef25745923a788d579846af4185f76d3c1e6398f9a88813783fe6bf0993d1e8b0b84bd065cc6f7a1fa780d630539da824cd2781dcaec721b17a2da66db8c15c57706cfb765a110b8fff986d169a0de13c9a238c8888d6a0b1cbdbbf8f313e2de9560ce6c67fc27c6b90bbffb77286f3a410fc177461f83c74723955e8bcf7da95474a1f190fe188e5ff8e417ab0dc17ca1b22c0939470dea88b74aa3c8861b1ff9d192a89cff9060c48e9fc21de74436e86dc6830b97c0e7fc4597ba3b8872c98baf2437af74a343b1a334f1867e47a9f74702ddbc3f0b84805553b0fd3c1274a61af2260eccfc316333e8d7493e97b08b43e1b5fe68643b05aee8eca8b1794c4b3bd54de391bc435fa5a0a77993aadd0d9047d3ff1d65a621f9175482cfa1b91f0356a0a2f7dc65c4aa4b66d143ea8a115507ab594018df367))
(br 203
(br 98
(pk 8 32 0x1fd560b2de82c6a950567d2d07d5ae2bb5acf7ad6e237b28d95cc675193a1bcc75f7209c864ad14634ec6a21b1f36fe33de0aaa3ab58372a1e534323fc990e7f17cfd86320e0175b7623348ee3714b4cd320781c435af7c13b26a64b4ea076694d54cee88f56bfa5a076e81e218d4f58a1bd76e4aaa716393769c6f58b159407aa1b717bcb53514d4e64eaac443df1bf4e4f7119299fd1a0a03de49697e68aec988887861769f95c41754ecda28149e7ece178a943a5e8766acc872ff521ec46c2f8bc6cc8645e9688cc1f03f74c527abd6223307c7d1ab39ba3e9340a3cd39d54cc7e2dbfe7)
(pk 9 34 0x1771e7a2ba1e59623699bd954eb580e3274f1e0fc5686eb36c6a20a8e6ec594ebe0509a2d1a2197e2e84328ead3e94eef2ed16c9a787b7feca1d53d891e32cffbc6f670fbbe6eca87fdea6b901e41dce38ad64c7a9ecec7599eedd10da6ea4d718b8746c11c364133a2e84dd2f7b3b8acdd50e4d6b6c7c8babe0a413dc4413a68136726e3c3d80c46a0a8e209b6b58c95cbf948fcf9ff8f5664110dde9929b5f596723f1bcff97f1c63e3657c30fba61cfbcf713512cf9ff07d8e2e4ecce8fe36f864eb1ec707caeaf90407a78e5de67f4cf7328d8669dc69688cf74876995cbe17574892bb8f9b6decff93d8e7ba9dbee38bf38ce3decfab4f465bb1ee5958ec9b346f5885d4c2edc84c1466ba2f08eb317cfc17cf9470379967c9e2394f1c5703b2d4ebb2d93c14ce15cd48d7964c1f71916bf1745dc58ff7c3f1bd965b27aeebc63b939f0c0de462f1fb3e5b35719343d991e423c57519d8e5f458de270277394369dbc37a35163967575964f5acf70dba9daa17d8f59b35be657647f08882d96533d7f))
(br 210
(pk 8 22 0xcfacc8b2c435f48784c9ad364cdbc21eaa55c75338c392b769683f09abaeb32577a3bce67e0e03ef63cf78b8e719399a3443e9315ed8af7e8ee76ffbc3df1ee7573de571703bcd5e473c59bc748792084e3eb6f4cc44d48f01fef3fead2662e0e64f9b380ec701fdb5aa87ba473fbc7e0fb7da65adbead5e40afa3d09b7cc867883ca3dbef7a68dee64587d234557d6f99cbc1566268f4bf0467dd82a37a1d6b6faed9fc6b2250f1bc7ed32255a4d6fb99efce2557601f38266414fc3ff6d967390dd5463d5719ffc7c7be643b1abc3fc39cbcee310d7919179bcaa749d8438f67074706b17f9df767d4c56b08d9ce6c7aa5d9bcea7407ad60467323ffbe2eeb5fc1c33ab4fe0e32c71fcf71f1edbf2d0e74edd49a2184eeccdad0cf627e33bd46af3efbf)
(pk 9 25 0x43f105e4df5368bdc9333cebe15b0f3ce1bbb2ba57393fbde262fee9766f3048fda74098d88ef814fc79fa9e7ca06db7b6a547fccdace027579c28cee46728be7392211639bcea63c37df33e34d91e6393f0522ebcfbe09af8862fb3bde02179bcc13fb3eea953ddbeb58fd8e1b3a111d67c430105ad647ccf450373e844633cf3bda3f7bc66afb391e4314de7e364c319132536a7753f95dc6bb1f65aad79eba3d0299fb916131f9eccd26b1f32e8c8f6e33ab8d473cf8e534a9ff3e338bf5d2b9fd76f19c8bdfba26b3eb59ee533fb75932331c71744363b267ff7c7560b0f14133f09d895d8bc9e36730999c8d0a79f1f7bcc99fb9ccb5d9bc1b1c99299eecf8367d36ef816d695757bce8be068b42fb195a7185675dbc6a79de8c8678b3d8177463f9cff94c64435acc73a953f9ecb48f00afb922f1f0becfef2066f10de3cbb2334b52bbe09c6c7e50dcc743b39462cb6f9ff45e53cebb39b3a8ac5756f8ce64bc9bcfef78fc894a7104db96240523b4174e8762a8a4cf1c874f656f9fd93328d9164f40c4b1366f0534f8b65053a1c93633851d323ce4db2f5af))))))
(br 151
(br 77
(br 115
(br 189
(pk 8 24 0x44291512c1dbc889a2e0e6592626e9846b1d1d4b843f8f72eb7da6db36a9a0dc6392782b84db5627d111f96a26a6995ee8c58f0b84e9db3abb85660f9eec771b7596eb056fa888da65622da2f137d26282dc7c574d4747056fb4d9481c2382663e9ac712c4d076d2b387b38af4411f7da521d96e427a965888af313426ed048beada5338fa135a51f4e91fc20bb74a55ccb439ba3b8cc16b149eaf730b828a823cb734e5f8441dcba8ba5fa901c0620ef97f8e5fd101c4de8e23c1c9341b84ac2eddcd)
(br 90
(pk 7 28 0x5f699ee0f9db269194d964f6e80eac235f4edd78e8c4dda2c7cc6b8d7dc23896cd206c1054ecc6c4b29ce71a799cc73a56cd6608895a51ee903625869da859475d70e18f82872b8de5328c8c66e26341525df8c7f078876c8fa40b40156538e4d29ecc2a8625ad3d1a0afbb35fbef2b40ee17199cfcfd5b)
(br 57
(pk 7 27 0x7231f72b3624cf3dc0e29946578ea253ca3e65a988fa794e44b1c45971a4653979d79a7588e2245372cd6d63c6b358fa8644979cbd8a96f6259639fb91892c25e1baca747cfbfa384d8da128bf49ee72bdb387b5143ee89ee73b2066f3f5b4037c74ed28c1f4d6dd3b7e234c54f3a71c3dd0f237d1cdf092313637bf45ecd4efde735b3989e2589e07bd29935d683c73f)
(br 46
(pk 7 23 0x3ffb29a37dd44c62596fcb13f1b289b7dc8d4f04b8d6de126b794eceeb206e33478adf94ca7f7b1f11a8f9d703110a17c6240d8ee4c113e34e5d6c314bdc6cd61509f1447c46af918280b1a11ab07759b789b31dc9c6a6753b02a9d967372c7d45d6536693c5fd211ad867e93f)
(br 200
(pk 9 29 0x1d37e7222d70ba44638f28c23b87b147bd4a3133b698dbe17132996c744e09bde3ae99d8751f0a8bc5f19e45d26decb4d6c550c6813c6a519c896c73ff0988850ea87884604fffd1e53134ba5ff582384e882313868cc4f334680a246389def26c47c46a198db40d33ce5d65b0ab99ef2f71749bc27e38880a884729b0db5ef0a912eb053f16b56709472b52b32dafa05e312c57067197b1f15a986ace45ddf04e5ad4c79c6447bb885f7eb31ab1fe6538964d27d102aa5458fa0c15d7b440c391381be38bd35b87b8a7640c474624baa25b0abdeebfd09eae82a0dbe4d010be3b69127edd1c22e9284be31bd39a5a3d8066d912747522583593d5d6fa0c4488ab48e4b40af71583dacce2f81f6887fdc7cbf0dbebd847ef0b8064a372275089e23f0e25b87a3146b144c8fe64d7d74e31f469184e8966beb1f02bdcfc6753a2d)
(pk 8 22 0x48e46ed4d04ea5be26d169942125736b9cfd379c67e01aa547980fc25314d9dbb4e0afd7329b39d6623f4518b1f4ec4b112526d47c455b7e7eeeb89032f29ce7734389629d4677e0ae31a26a991a155397dfbbad3b62e6826afb989d33298969db8586eb2b986e770f0444f1a6184f4263ea78c44c4f3f04e4f04edecdfe626e399c15daddbf46217f49d6cf70852a3d2638d2f36999d440d1d3b6da2729e348c634628d61a0625ba4fd1536f712bbacfde8cd9a142309c8d4ff6c53b991b1f08c9bc506961c4ef6ccf30d3c0d21c8cae0ae229a9dcd9b8a09e76eb1302d338967e06f2d))))))
(br 163
(pk 8 29 0x63d748fbd1cce09ae92e846f700fbd6aca47ddc538a39bc9962600a95b1c88e1835ee9771abac26a4ce58c65823bdc08a91e530626abd5c57506e52a87e13dfa58c8ce90211a3e54a7331ef643e3e9d896cd08eb11bc4d0271c0d39d624492e8d4039a3b9bc4baf21d7f6a43f59c27e3b899c2091ab988ef231f4d7e8d60c88946efede3dc23a70cc235e53c2331c68464ede1317f1d7ee51af6f0a897c467088a9791a48e474c452daa4d624adf43f41f48071f75b294f7e57cecff9ee2239c5251f1399bc525e5bdc675c6b2c22264fb3)
(br 171
(pk 7 23 0x158eeefbcd385f78963ea34eb02c6e588f5fb7b41ad69d4d84c13c3376312f2a75f55a8c55c0bcba9c540717ab56a9709bdbcd4971a81d18919ef22a4c7b148e913223da93e63925f744b5ffe811e61756ad4622bdd1bc23fa1d023547c8c47709b8876444b57bde2feeb18973b6831abde51d5a7feaec78de2b02fde1)
(pk 9 35 0x5e14656e3bde6da3c22ae0e536e97d95a6da91d6b726d28b9b30eec70e2ccbcb3e2075169df8c029adefdf7ff16d66183c7665b636de03325b66c6a7393cd748bbbefff4c5ede3b80ed2a35bab163e2f6d60b352a531bc2ab327a9c23bf9602f8c5d211879729515d2a18818835b93cbb8cfa2d0a8c766df27a9dee5bc6ed1fb84b851b1a34dbca4b7b8d82874ab7c7346d443af2c7c6a1527a9d6a65c632d516a55edee30668d6f94cbe815121ce6cddb1c92380ea58c07849709ac631ed6e91a8b8deded303302749543121b84476df0380f49b125b1194c749a598b93d4ea253eeb2b92315997b8ab1dc56a763e3556a3d1a5351393c910ecf70d6b329db7b896f65beeb51efc60d1cc3bb4ff88cc5edf6981885e0e7ea315f97e8f50952a69fae60e5fe0b34a647f097f66c6c7e5a0256143dd2e3e88d8fd9b7518a9cdbc6a304a3ed6503c3c9eec7d49b7d344d5f136550e4f2ccb37344870934c1a5734d4c5fbb8472d8189b794e46b306bef3e8bf8e295bd2d1199db0bd4e4f59c38145d45ba8c5589a1ef695f19c6251b94a828bcf771ab4bbf545ba74661e9a3f4cde8e378d47d29b7bc2392dc7e183))))
(br 66
(br 175
(br 115
(pk 8 25 0x8d3ae38a46a952cc6d0e9e29a705eed61f414a52d4d17836cb9705f4c7247de26e6b990e0d81ac112c96f374b355f665b029cd49792e2f3a29a26382abdb4cee35ac894bd38974f638baf85e0bd3849cb446675e16d05e5ca7a254a0e351b5f41246b20bde1c8db0c8d5e4be5aba5367b94d8d6112f2d844fc8dcd0ea1cb7d4ea54acd1734e9ce62f33a9c28bf44ca27b1fa84674dbcc6f00e7d226fc27d99f9cc5ef3965111309304d52e596cffecb2f0d54d4c37)
(br 91
(pk 8 20 0x77f5eb0ebca34eff78dbce8ddcb621d5f09e5a518e996bedd338d51b827bc2436f8d4f006a9235fd3813524cf7487cba6c0aa7e92ccb34393c4c741343a3452ba48cb3dd619bb18cd604c3b59e506f2d7d51e61354b68642b1d4c4c7172252e050d64a3af708385fb36eb1c2ae6afcd2cf34be73877739d3165ba41477462b68620cce92f60a5cce609a8e92fdd28eec15ac27cceb0e0cceba620ee8d86a52876988e4312bb8e134b8a6d12c10722290dafc0e2f1d74af263d7bee5b2251a1532cc71b2316f70a783eaa54d1058ef7e699e93)
(pk 8 30 0xec00d4989353d58966b99efd32695fba0bccc99893220511c3a545f0e151a88d5d3ac6815962f91d3b74b65988ecf8de3f17af267c46748d2d8e8bc6f76c4491994e8726af28d1d862237de23119a51af25b1d278decfb7c2f5e20a9c893dda69984767dba233c98996f7e9b6183cb1efc7bd528cb1c7693830eb0c6f11ba45261559af23789a15484717c1806913060a3a394d8de11d7d43703bde21ee6fba5e1d4c41af8544771b78eabc7473baf208d1f1f9dd795f0760c42f8ef2fa95ff721b910137d72d991a26a237abd791fafd86709d2fc47e35864621bbb9108d66f783117f2e1c32c314cee08ee3a334991a279d7dd9bd20ed6ce6e946978d806c38e15ad93187e60969b03c620a4285e9dc28c4b7b0da65f91669ef3567)))
(br 125
(br 161
(pk 6 22 0x5203e1cbe367d5f48283469125304f4c1e5345fe5d21f7b06fa41be300d7b99007ba0d8be7d31ed34c722663c112fa61217)
(br 91
(pk 8 27 0x3a4ef1189b7b6a198d35b2d8ac48331a97f764f0a8281b8bc8624bb68efa4e3412e7d4f7e98a51ee612782437daaeb1f0fabe27a24db4983b2208e0f39bfe7088991340311d323dcf7c23be89a52f4e11f4c54f26bbc32f78f74c244c46a6b4c5c7a8da708ff409055355e0eec41b87033f6cef1dfa41323136ec5e3fe09dd282576e94d67a2f31ac42a74854fc094d0517f2388efbf32c4ef1785416344d4f2fc52474e6dfd9460884dd23608e973ff4d17a8611bf384229bcdbe268b845d28745d4373bdbe7fc6acf81e414b84bf734d3dd)
(pk 9 34 0x5d89f94443b538bc448831ef1e32ef53ba5c0c4bf0e7aa4c6efcc489fd41a1ef5323adfc31076bbdafb97f6a6d0a32a358b7ef6f0355e156593ce64d9de3796f234bc830a3463b58ba58c8ba0f7875263297135a82a0c45b6fc83befd17c5c4b8dee8018463efdfa1770fb608236e1975fbf5c66391c3c4a35d2c57098d5e53bd136172eddb6598ea6fb8360d111bd62b508c7646979ddb47e3131a0afb781a4f53a761d91f00cdb498d4a6e165b988fe6df7bc830fd4e17bc47db43834e1ea6ded36a7110a9128d6d7dd62af419d7de3bbd06e9317f2c0abdb51dd8c6f3997827d2753f0bd4d6f312fbb2d6b1fb98bcdbd82b5526e962c3117eeb76837081a1421f8403eab57e82889d5ea9cc8329f46ec66e111748ff0c35538298f75481ed36fd1a17418c94ded905861211207cc5eb15788c43f311dd9e9ce8331ce94c75f7b6172ff747e639bdefd3)))
(br 160
(pk 8 28 0x7aca1d8884c3cff94df703828543db997c7622536be9b7ba549b04ea5e535382e38ec683de39e990893603a08de3dc7bbd8f1d52d5ac4c3d3332f6479d299748932a664488e39324153823f3a198e31c1f72a5a7ba3f98d80f972e7a0d95f079a2f8c81d6f31fded4e0b1740f7959310552686f8f8625c0ee4060cb9fd11e0ee61239746d76cb00ce98325b8e9516f7a1182ac48f5f7ea9ddd1d43dedd68b79e87473d7ba5714639ed4c5fb5826bd44ad6831f4ff806416391046134d3b6fd75721198930d97d5ec06e47c03638eebb5bd1e95026d7ccc708e64e673bb4b5499dc82e941abcf4be3a47e5195e0a155d9f81bc704e370cbb37a91762fbd4b506a5fa3a550f4cca632f78393dd5abea45fbb178bfcc03111f51e36091bdff8bef7b34ffc12c320a9c8ffd67)
(br 120
(pk 8 24 0xc729efc150f27786dddb5ede2f83618965fd3a6b4d8370dc20efeecdb4e325b3b84739d43ff4bf53ee89a26d3e98bb679df1a1fb4c24ce2366644896b19b1f719045f8be668f193df1c7ed3071c8e71ec409c8ec70097723e8d09dfaec886f98bfcc0341abcedb3d961763e779890b40a13a704f74231b5a9944d8d2f376f213bcb32e1d35a9c2ecadd72ee5e6c40a73fa0b9f83a5588fc1d0ea74d7872e2fd8ce473942edd00cdd8320c6ce7fa7353c0c6339c132d8d1)
(br 115
(pk 9 29 0x12ebf1cd9e0a17208563496e0846eb5e60e180cd8b2e2f7485a3ab3e0ce696a916bcffe88d9765952b0474132f53b14137247a78262371b2cb78bccfdfa7604d5283a1d491e7e5fd78542f5b11aa4b63abb7a6b1f9c8bddb38c5c8d393f4a51b7e22e61405b2e2fca2661244a5f0c1b699ea9dc72a7314d388ae95ede973b67bba8f42d08b3c67c1854b2f94b66699ea765979945ce67e3ca68be2fed47818b7cca0fa21a945a9a1706c0e755f17d3db56b5695a9a46fb7cb8c163f326b909ee7df7f2e2606a76fb8de4f39c2a837b780676c2e5bd972c5bce7a49dbde8d391bf1f1352f5e5b09f2e679db0bb7b3a26afdd226cc6bc740cbc236296f4ed5e3796d86157bce4872f3f398bc2811c6b4d9e5bc2ecb57b0c0d67c7527a66cf63ecfdf85e9a3f052dbdc6091f4182d654eefff4b59fa8fda07736f923e385d44525f71c1b4c15059720c0ec714dfbf42e971aa8a697e13018157ee69cfa6d09affd06eda7b3def7134e8e03e6b64c4f7e3e536be89a99e59d5b7b4c13d36e9437048d59a6753)
(pk 8 27 0x87bf134caa45abd0db149f1a13ded398a1360d937a84dd38fd95be37c39d71aca76de32e59d04d3efc751b1d806706231ab66588852332b9b2623d835bde0f31adac661fb68625bc946830abe8c86cf57e11b46df08c3310e1ac23b2d4c4369758917dc77b1b75971c1e477946c56e89a7d048fd43c11830a637ebee4188c9e1b3d01bde5d2cbef2c6a31bb8fed9d5fae700a22a1918bdd595fbef154ec1d80a456dba173bd62a717abe340ac560844760568c2377a763b836ea9a0b9611e1af2b127a2e9ff1366b91c8263744e68d67))))))
(br 55
(br 220
(br 115
(pk 7 26 0x14e14a7727396e6c132f0c15f6c4d828b36949755e76d3d4efd23045fbcc253302d0bee23429db11ccaa733d965e0194eb78cf27b354f4519ae594de4b98df46c7c67d99ccbc946e4ca51f2c21f2dc623c726cca8f806dd1c8df9a650a08e353cc13041d4563e0b45ffa639354c0a5fa7bf328f788b96c4f619f89a46f347b3ed301038bdba3f06fff806fd136a766d1)
(pk 9 29 0x38dc446186ef961dd2039978918f357b120d91df836acb35bd9a06e1d3c6359c6966658737847dd396e66793c1ac0c5fa7423bc8eeaf3f2ffee5157e38d9c68fd791d2f10eac57965204635b0cbc4c32917bb8d8de4698ef25e56cca1ac8c4fc13c2146bdfae9462b3111b668fca29e1d0d627b35c55e3b00c68364fa2918ad8c6120d388bd5eb5b84acc49db51b7b142a9c3aa6cd03da65707d6b038765f47923bb8bc5644cdbf0a1b4b99ecb1edcce6467bd45fd1fb456e82631028154a3104abacb235962e57a725def2fa3cedf0b39c42321cfbdfa56bd668c596eee918ef2a746bd18c2252972b1d6585dbb5eca7bed6054f13c8c8de6377f69c04727bf409343fb3c750f2e948639aa1e66afe51912bf7411cb96c1cafbc9798d38567940f80c6c731f8db2b74a691c131885f29b575cdd245a64d0883966accd2dcd6111b08ca99a22e77d15ee8a7576b29a3594358874638ecd27855ef1bd8a66de5d231c255b4e63ace9346b2bd06d968b9))
(br 180
(pk 0 0 0x0)
(br 231
(br 115
(pk 8 27 0xbf17f66c14f1bcc7af7b788c5d2e36d01c715f2f132c26677bd8a125bcb374b90a98274c321dc4f71c2d13d820dd982d232db1d4afd335740356b7b7b78254c5b41692e4f11d8f90f665fbdcb65fd17980e31b14edf3a2099efcaa6298089f8e070a1bc264ab92d8558d60a5e5749e8f06b34ddb11f0ada3df75c20502051504c5e9c73abc7253c393cc62fbf7bc74cbc566a2a8fe8137240efd5e0237a8a4f51cd054e53b5f5c222cf25bdffc5e1dbf513f)
(pk 9 29 0x3900b3423a310a01285c63f7a8c52dc7092fd9cc7c6c2a5fe68e58edb2782bb9c6343b81a4ca600e0424f709a34bee319c2d381ad6c5e012e6fc05862f5f4f74b5c62273a293dd211d1a0a1187b319f847bb9a3ce78e2bb1c8a34b3b1669189f48f0397d958fc246211e3301dc42a37a18b12e6bf298bc019decf2c46b9f0b3cc718ff6ba57acf346c729e33d3cb92e06b2bc6211dc25ac0accdbd96397a1eef61ed4e209d99ee7086ddd6add17e45ba2f479b61bda7e9ef220429b3e36b62fb39c201670a0bc6cce96a34720f9e8899c2bc4f7055e4b7ccb3099c6153c6f6069d48c752a727b4db5c609056183581aefce84c664b8467499d0996f2938766949ada3136f2990e5e2d696b6fb31b21fff895771d2a53dcdbca62f0d67ff126c4d310e96ed487a714c2b8c4f16f52f6e33650a223788cca6dcd5d62416b3ab21cf758ad49eb373538e95d1))
(br 242
(br 115
(pk 8 27 0x294b453c5a6da2626a4a388c2a39e914c68a6bd91888e76d45e601bc8e33b1c24d363d94723e077bc7d0498eedc78a70c5297dec032d8a42b745f14f1d6657a8aae33850e8ed365363a091f82bdcf5ba63e982bcccae476dcd67c29e2b8b8e409a632b3f980acc5e171fbffd128aaffd04d42058f2babf5bd8639ff4bf723901b4c67dd1bf0eb3a21d1701a712ee46f515793cafbfcd)
(pk 9 27 0x15e12a755e399eb5a3dc20715f339ed718bf63fd1795ffa158c4a58a7ef08efcd1a3f0ef5ee931a357e9ebc9c270b982b96757efb98ccb8c45fc63fbc4cae133c52ba4463f27abd79468ece11de31131b7918e5978a56c6caf6598c091aafcd19f29952beeac3582e8c69c1415c0ee9d4b75c42b9ab41bb2cc62fc786c71290adeccf0da3129b31b2c08f601fd15a3f84619cefd1f8507f359c578566a3c46c7438ad42c7c87a28dbf42b0b4e14a5b5e2381631318343df6b8cac63e61ef8e3b84c6deac8dcb1df345ea1870bd9a1d9dd4945098347e3631848121adf736da82bf54f662fdee63f0acde8ef0061371bee571b03b1b59fe8e9cc24049eaf2b5ab354f4415acc6caf0d79abf6512f67cdba73e93a48ce71a09a9303afcee634f08ef27e8ce04281365b296cac6c0544120d68d226313f57911a357e2dcd74e25f2dcda6ad28e5753105748ae3dc628f1cc9ecd1bbf237280784a6dfa2ba903afa462138e0d99c0549966a5c25741deb9))
(pk 9 27 0x1676b6981e968d9eefb8e95dc2730e95d2bc35b907dc38e1d96aa3398a98fbaac560d76a3865a7322c63765b2388c798031ba271918a88dfe8b3439deb55155abd23a352dcd31d2d2252e1231c238d8ef662f668257970a87bf5bd8088a917d18b2b4c3652e11c91af2e6b615b90a469cd384671b74ffd6b013de442a5c97e11bc23632379b29c3fa8c40a7fecb31b7b1f436fd11a294984b3846a5ba031aa70ee387bc332e8423a6663e12e1e25a31231fd2de53d11bc11f9a76052f38d14c33f2db36ec4bfe88b1c12cd2d8bc9ea708ccee5313604e311c50815231b9d980e67e114d6b3a1b7f2e8931d1ced94db357d11575cc46a625b6f92b8eac0bab01113dca65770847599db0d638c5bd3d667b94d9a5b2b88b1d58345fc62522246f081afbb34055e5b2b1b2ba598d8254e4f012ba228b7ef4093385f8c65c5e0a5327817340a0c409462238e2ce1b17b1f84675231b7d6ab5d996b719835ab14995d7b14a6b60d88ca8df5bd978f8f7d78f66de48f1881c53d28d526f4fd0d93e88ad45974ee5ff)))))
(br 44
(br 231
(br 115
(pk 8 24 0x5f84dd215054f4fa2a1d18888555e0ae704dc8e7232d8c6bf053a1d7584e87982b30b96c14a517e46137c4ad5d116f65b749bc59f49f92e52439ca8b6614d9ef6057b8e739679d2c109206531e5be632d0f660b42a5b05c7ce6a28fc462e44cb639c291f3a455d65e05d9f4472eb27747f40b4131b7185c35971bd4c73b0c2abf1cd780904a5cdeda8b9a2344ce77080a8a8f391d579331d1b9efc738e765b909a0d43c8c7485e3a7)
(br 95
(pk 7 29 0x1fa45189cb7422ae25f2d7e8d1d36f1f5c606cb43bccfd0d611730932dcc452d07043c1d2de114eb312646b2db3ee558cbb5a35a6d7932793ff53b6bf4878c7f2c1cfd3a3b12a62953196dc843f34b324d5a53235b8d62d23e220453b9266a777009158b5c473fa53179d2f7a378439a78c4034516c26722fa1005591f9ae1462bf3f67)
(pk 9 33 0x76c3f16d0effe3bbbc775bd791a94ebdc84c1687e5eb508834a2d67b12e2e68d07e6244dca0ce78c41bc89ddd6356f6832d91b044dbf46a837ff3b6e245428f50dd206b0dcd45eda8aeb09afd1a2fb12bd3cc70bd390611d16abd4ebf7b82e11b0c16f16de5788c574e57d89b7b9742ededfa745b7d189626c2ea2bacef4684dcdc475c2bf5136c5ecd63284527c2c6b2b80afd1894d3b74abc6f72151ed808895eef1a5132b2bf3562e4aed3bb82d0cf39c2acd58b85d2ee136318eef6a118b9dd6e5894315fb98c7c4a42aa126c8776c9e385ca0ced8de5e39dfd1456832d65bc6f0b4fa3c49c3cba073858c9e3bbbc5e15299d23117cb2fc46eb27b8a98835a3443c2602561de84e711ae9589431468e72f1b3d2368ae631d263bfb673b518cdea71f877221b27a312b7375afcaf0879e8de837eb13d2a70fe3dcc01fd23292077e7ec62716327e397d65a1c2abf1aa31737ecec8353bad0e238e93f1bd7ea7cd0a436dbd2719b1855ffccf65afd189785d1a2fbdb698cb516cef993d9a26e431b6c1d1b32ccb38d5e43a4667012d8db5eac73bd51462a7f6f)))
(br 209
(pk 9 33 0x1cd9d582d7595d499ce770d99e136d95fc2222318ecc63cd1ce5e8c5359ce342bcbc706fe2f6d426a297a3382a3446021ef2e5bca41221f8e835884c0a9e5155df8156c53fa1ded69c297719f88de0dde47e7a5b59fdc01770289bf4cf02a9462155a94ecb27bad8f91a937dc0ab6378a4fc1a7bc2291d4c5825371178cb097a97c775b84e18d5e47a3277a86111b6185ca44c1b0533b6c231cbc7bf0888e4630633c152f65bee6a608a7969e06722157dcb79cf5ea4d968363a76ee4f624262f74e68468c5c2b633906169c29c87b8aff2c49a6b099ef8311a469e4ad3129c3586c953517f84e393108d6c3522cd14f329d960e01f9c62ac1de9e8de20de584d4988812f4ddfd699971894984f989e5677cd08d6ef4f66e47715b7b0981d5d73447bdc97929dc4823e8255d0ace2be1e6791ac4f5361953c18f6339ab7b29d6c024612f960207560d6e3c71060b96ae298f15bdd445385068cec62b1b737e9d)
(br 76
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 198
(pk 9 28 0x5246dd9420445666686d767e1d1f9bc9d8763407ac41c6d141bbc8a45f97232ba31397483526d9c70deda797d1a2f7dc3b5a8be3f87546b153a84523f0a29dd03e395d791ba034ece17d2eb55147932ea372ea842a0733b75766a02d89102ab7814fc5f9a5d8e82f356419cded852c4ce754e0947bf4c6b66e98f81048fa4bf099776f0fc1f833b1057b687af337a54375b89fa8fbcaec4644af6e88e2d61403fa7ecbfbc3f3f6f29e3db560950d6c379360db755abb2d93b026ae629b02d3aed66be88b9c68bf189332664cf2fa54e70fe6211dd9d25287ee386731e61195fc3d9bed8ef7463ba937eb8bdb066bb2bd6c75962f7327cec23ba2bddcb6068bcdbd0e9d8fe3124c4af3bd964d803706b5652974186dcc6c4e9a8c1e49de18472faa3eb016c4b1e209462bb7b6beabcb71a61ac6871dc8363bc4717f74fa5012946d1)
(br 91
(pk 8 25 0x2fa6b7b5276dd6830ba86735b1a5778ac8bb93b3abb2d8bc71e93bcfc7795ebe8750a693b61abd8931df83b658be34e637b1463f74e7905ec6a06b91c1221e835db3c017775843c2a5d7f4e6593447166367b1cd5f3b2769adec65cc4be635385d1fa78e16c8d86b365cd653ab4198deb33bafc3ddd8fd794f0f42e3871c1561e17d9ba477e3e9acb607afa76833a57975289b7b73315acd8f4257af26f15ea43b43a86e92d9f4a175f5c23e8efb3115d9ffbc3a971c5e175f06c2fed91bcd43c7e11d790aa8c621bc528eaf20a8358cc09a1e8c586971d2bd1d5ec9991b9a85d6a215fd149d26f4cd428f3f61cbebe8f7fe91159fb1fdd2cc37bb8295ddfa7af6dcc4d8762aa1903bf2ce9c2e2f17fac77bc844286f40f2cafbbcd)
(pk 8 23 0x2b77462235158671233528c78e9dbb99d06f6c51677cc9f7e319794517c68c7f73ae84736693d077ec30351a31d0ef62917077cb560ae1942c62f32ccf1a0688d7e14871193c3ba25140b862f5e5457f4e46bdb33cf446c331ad81422ce970db9afcfc568f16f5263da8a8d3ff618d8ac359c59c2bcb3755ae34f17196ac120d6673bc2a11c69a9974e27ef653ad8c7268db74c66715e985cf71f5c6ad4b81e8f83731485f5211e35ed9ef02c3e1028026f29197181dffcc667e3935cd5caffd08e89d25a5f82b754f4250a689e81ba5ef3797f9a14b1efd1437ea426ca6879451791285d62e27a348ca2f32d94546b0cb7f70a6d3cfcbf1bc7e4f11d1bb)))))))
(br 33
(br 220
(br 161
(pk 6 13 0x7497b3076ac73ba02f6f3dc65ea8f119cb1f039965c5eadbb1aab391d3755c7d14a68ae4da28033ff31876e9232eff44d1f59747726c62cd1b)
(br 175
(pk 8 27 0x5ac2ebe876f00c8f91ade8eaeb752e2f5a94d96c6acd538cb0a5369767da6cffd7d00cea0708ecfa98e5087808ef5d0ed2ebe8d4b6bca9c9acffbc6393cee9de567dc45ccb2fe68b595d0243e937219870764660bacc33ba0a1ac1aafa073dcffad643c466cf98e1acc7a624d02a5d23e97e10cea6cb7afa9571a5c67323906ad6871deccaee59eee2352263b76313890e3b38bb8bc6f05ca6e92359d38fdc0acee34acb48721b8dbd035f97e354226df70451f7debcc7233ea73c13bc863d239919bccdbc8e56603526755f8065e43d14f6cc51c6ba5796e8548fa8a742366abd6c86ebca8a238c46c651dbdd0da7be8c4d82d15290dd4771afa356e8e806a2f514dd72cb30275298b9664429aba9f827ff2f2d817fbe684f66bddc52e91c5e140e05a7bb)
(br 182
(pk 8 26 0x26b99dd4e0eb671b940cce96cefc2598e8a39ede388f5af237a44d08ecdbc91b7e19dd25f2b1c452d34a1db8c69945b5f59d7a9c533dceaf2e93de12469f472ae462b53423b2d667bc8810b92d0125b9695110a11abc05c2bc9bc751b01a10372d74a9314acd39196e887809eacf0cdd3f008bf42ce4ec9706ecca1fdc2e5b32a9a9c140a5e7227afdc5c2c6b696341b0a8081cb322090b96ccf5e23ee26f14c36a73dcaf47ce966dd538bd2e6766cd6579f98e8de9197054e3fc3bb)
(pk 8 24 0x28af76654d33822a1af0208c8bb93bd30e6846f03723446ef5f59a041f2bb980e5f6fca77650f198f2d2859c37e995ac71ecffdef11a3d3433e69f91a2e4ba12286354534c09f4631c80d6e48af2d318cc8284abae1ef79e88e6390edd050a828c8fad51ab35da9efc7f188dd462111bbf3db21e110dc6ab4dd110cdede06fabdb10f56a188fc23cb17a9dee2fade6e9dc7e7ba9d2d779fa230180380d5a8d27833ca3fc3335d447f28bf4506f1ba2d0fb4c5f73b6dd7e8b7915f41b65a9dd265874abee2f968371b6659ef61131bde01ff5c8523102d159c4d38854bb7f52379bdee91b2ff4d1e379a6e42fe523538c60e1166b396622143b6365e47848feee5c3f4b836e9193dc725d18ee60cd76b5b7b208299e344ba9b943997fd0bf951fe1))))
(br 198
(pk 9 33 0x6b2b71c7d70ad67fe26d2e21ee619b32fbde5307dcb8da659ed25c4545670ce04cd07cce17d694c7f765de3af2e1520097c454508c6ed00a991207835b4ccfba001cbb9835b1f2f96cfaad4687d7bdda9892e4be3847736d752912d350f03c654c4f7b3111b34c7d14714cfa29a133a476f825ce34d37ba01cb43addaf237b3e5bdc2b1599f4b2ea766b9837fa4bc8edf4796c055c050373dca60195d51af2150071da66750c2a125dee89647cfda2a9e313a823c71b00c5fb370a312a350b2c2add1480c6f70c38a5c2a39ba142329298d586cd46b39d4edad815eda3596041d1b4ed7928ea72db745e1dbeedf5aa1c3580e43b2c6c885f57f5538bd791fb856a0a51c01f196d6f036a652a1ee90392ebe99a847b69e7e3dbdcbb95ee3799429d48b34b3e64694f04535b17a9eec59e6baa937765ad4a6c107dd54e3ae22f31ac8d4c5890ed51b771d766386663c626efdce94f469cd9a63f10a2be9303ad85baf9ac0b793746f5e51880cdd54608c68a9de27f48de8c4b64988fc4da76e6b1cae559d5628c48c406006aecd6a630187e576ca3af2beab803514fa0923159ef6652b00dc80d1)
(pk 8 28 0x14819fcb8d075ad2394cedcb4cfc2bf1d0fab58d54ee6659dc75820694d4e9596ab3a88cc68f2db1f4a94dc632e15707d08a97bd9ccd56352369da611d8eea04d3b30b6ac5205894ab1f3ddbe577559ade08b396aac35813e13a94d98260d2bd5bee179dd6c2204233a37facb1184c7e738555eb13b63546b1cdbc0e0696c5ea719d5b041ac43c12c7e310031b46344eab37a713aa5dcc8d1b06d5f2dfadd04c16fc29f0a90098c4a71d1a1319e5c1413e122052bca52ee9239aa719a7a6de3daba65bec165a311f48d22e61b06e5c8c44d7ea700afb4ecc058d6e8359db0b99ce63be3b04894f8931d9a3ffa75b16c1c1d4f1ab98bd6281a312da54ce9d81f28db63f1560b8ac061303967968b9)))
(br 70
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 198
(br 22
(pk 9 32 0x59c3b859ae953ad45e1d98c9dd899c141570a8423064d6740452b6051d8da7d3a8aba412e1b313c3300d8c693b771dcde4698d2e775dbf5c2a706d2d4194c0f4bb6b75a6a4fad78068a5732acd4e0acd0e8a6fa9cd9a25c3bee14ce88ba8502d8977359d41c875b0671a438ec1b771bc0abb468fa26e8a01b9968ac1af10f49a1e0ebc4b01b4532c680df6c1276c0ee92bc76599bdf713d9cebcd4e5b1789e0a1536f73753a3ad986605062293b7c2057ab74dbc3b6f9db010676a514f7ace342a37b354f76b7ab234ea0446f20290ec7e6ad06a77ec6209ac7923ec10ae51d57a3c0453dd63ba44b11fa78d3bdfa4627bab9b3caa30ef8d5dd0c0e03769b7168a54387791af2bff46efe9bc1bff676498a312846f734ec9b3f5d2037900ac693148def6dcdba2327af29daed189f87d58abdd39446ab598fcca460ce6b23549ba5cdfa1550ce735848235ab08a66970756d795c5ea1ba51abc95e122f85735de6b93f40361d1add1fd988d1b515581dd9da90674b3dec57f512d4bdbe8c4d857d48f98e8a7491bf54e0717dd994832b8d2f825c80d1)
(pk 9 31 0x3605489b5d4fa0ad0a3d791d8d06c9b12e441c468aee8479b4cbb020d61f4c77bab5790660e3523a98ad52d6eb9b4c748780424fb8231aa59c47cb80dc9688b1d06a78473cb1895ccb5a9f70a2f91b041f0a996cb3b36f313d21da4d188ea14ea2add29b1d4754918dbfeea285214bd9aeb14d812d9cefa730bfa918d1d46cbb3a3f0cbd6341adab57dc53cb167d618876c4178df31bc3b499cd9f8876f27732a8a36a4fab04dbdd2668565b89c73ea717af2053a2be0f749736f6738b2c374bd88967be6f8878bd4e51cdbd66040e0e8bc6c331c6ced40ab63b665a9e128b18adeac46306029708d59d29e5f75043c64051881b8365b1d7588d4eea4f06dbb9601bc6201bdf55865badf0567d1e4f7eab5b5c306437ca7491c7054cb5791a31bb08c23a70055f0accb60ea7dda317517d4f5e75c7c3e9ec2358c39820a8f6de71a06c16341c1b113b94d8f8ca3c04cf1ab4c3b2be9303a9dfa1ac06b7565b881bbf54339cd6d36a4da683090520406ab60876b30fc6fb1af546f6d4ea1bac3fe90fc29629ae3487526e7795de6b91edacdd22f831bc76c4df5af243c621db7b391fa34eb3bceeeabcd0cf6d1a463bd480d1))
(pk 9 25 0x1c90374a7b354e8369b99ff8505e8a5785d7c23ee2ea576385023907329942ad9c77d5866ab722de1488ac64458fb059f52646b1edfa971b1db0365f81b9b1f04a5d9f2ba6b03818f55f4dbd8fc205706be0f8250dc7b7bc0ea4fa84c156af73abd3286d06573ab845ee2e94edcded85d423b8aa951426c60528b4ce33855381305c86c1fbf29c516a871ae30114d598d77ea7ea53e08eaac153cafe22b53b1415cce91bd2bc9cc73d426e1778e4e9a2dfd231beacbec55a8f6c7d2d514c7442fb181a7e97cef04b1f6081bc45ea25b06cbf010ad8bf5c8b172e296a0c36a2ab53c625262b328457cad8f84c6c1b02d35f8069373ea2f2ff042b830a3ba8f4997aa9305ac6b29b6debe96f3d66beeb57eb9b04ee378ffdb629ccee63625fa3b9bccf655f994ba57162bb6c499e11851d79d2154f028fa8cf716288e349d89b905c57074e4ec1bc15f9588cee2597ec6a77ec621141abadf051afafb88780959e86d1b45b3)))))))))
(br 115
(br 163
(br 136
(pk 8 24 0x59abd8245a79d5a31a3a713fa44589d664d133a70c8b755b2ab3dd2637dc2a3dad55e27059be877dcadce2cb6cb7ea9dcbac69b1339cc611c6b7dc7b5a95454049a5b1bd0375a768d94609f1186274510f1a41d7b154574badbd99d866568ce5163c80d913d634c591c436c3dcdbd99cb58b61b8dfc14a6de872bcdf1645b469d90e018bd30d8af8b220aa1c2720ebf291aea873289e6b27699b9b5295e25a7647c9b13dd49dc3b880651916ac02830b37c262746117eaae086adf1b3474521cc31b556582703706e8b51a277e3dcfd31f9bdec986e1b9f701b596b6de27ab3f80fbff5330f4d5501c441291c871b3195a0cab8f817d4bf7ed8b47b38e081ad4d9a85ffbe359ef1abf59c43b3c2656af43771635bf5cc9)
(br 116
(pk 8 23 0x235f97e1c16155ac198ce347f12be47024efebd3cd193b097503af5f52438aefc4e01ebce7cd3de07670e1f06cf1db2b4f059f88b67896b5385db114383301994c3ad48c166375b37a4e1ec9876d493fa79801fd12efcfe73a472b04f9a670a8a58ce596e95bcaa3f7365ad9060fe0c4d8476509ca44b877365afdc4bcc99160e1b48eb59499abe83569f7565f82cbcc7d4c575494653722f94b46737f20d9d0f2455735221bf4277dcb78a72625b34fe35c5)
(pk 9 30 0x418135468c5fa0e2c27aaa771b388c59f14327162f5394d9dd5c67a562a1dce1fb8d466550d88e45c68f79fb8b4dbaa1d8f82f25496a5222091e40db2653bf238cebf0bf350e523504fd4a78d4986e10c11f07bec70ddfa1bbaa8ae957b15239fbf94ecd06fa98733a86fbb8c0f9ac5a1b84f037720edeb7bac490b59f521bbf809c4e1efc134592c8ba43145b07453f2471e57c753f8fe4b3f39114903b2d9a45da7661e437339a86a3b794e3c8b59ee9e2254a077522ecc5ecb66a9ccd1e43f7f5f565f98c11f7c32e9f55dc715d987e9e1a90f7e98f1edec1337b2342b6b94c7946cd522666a523629672491794cb7ff713bbf118540dc132d637144ee8a346e73396cc62f09dd2522301ba518961566994ca9e2f058fe57d4fbb7d340f47c681e7290f294152b12625a519a333825f701bf120ddf727ae9566bf538fd16ba50aafc1ad2ad32b89310f1aaba587b8788e76c11d5b7c9ac515b55485fbd98eaeab49e27c9c7ccb62d9916bfa73eb35c85b43b8cedb7d66ea7b91b8ae2672b806a528c7e56d144b3d85747dae4c4f13c4e9da860fb8e11c9ad30f2565733b2cc6a1bee8dbf0a9ce0798f1e49fd3fe35f3)))
(br 175
(br 165
(pk 8 27 0x1b7afcabbe26cbf8b2369cb60b57ba562d758280f86c82be847a29f46a97988ca1edf5f2778e7bc367e7386e05183f6dfef7d184dc45c5f568facf95d9ace0af43ef0706f841b2ac1c922dd26724b6f6d28efa33799f0fa557a11bd0dc460710c36c753ee80b7aabc0d13f8b1c4625b2d7e6563abd2e5bd6a870342f259f4ec514e9f7d50b88c7bea85f2f7cba5e121d424d8c74f09c0d2dea2d05aa1857989fd6748aabf24e3cce926dc2db1617eab7def0a28e0b4e2aefa85b4a39bc575f94dee9ef67d4511a48e8e37b9b39d1250ddbe8909f07ba10777d1cadea02387c8344e9baa15c49b7ead146d8388795507a61b75abe515ffc27ccad36cffd1a6710f1f8b924861f43ec19265a1348e3f6fb3ea110f4d3a916bf27c90993734ea86ee90760d0e9e5bc16cd73098dd1)
(br 66
(pk 8 29 0x2fcd53333a7853d34e17a15793cedb690543c43749577d1a6f9ca664110d2e8d5305538234ece172d84fe91365fc39ca3446e113f79ef4a8285d8e7e2aafc474ed34394f4d80adf1f94c461345fbd34058736d3b2624f6f99c9aabcc352580ada999d5986c43178896c392d86c8f984da1130ef084bede621acf2903119bcda526de67e296729c5d7c736396d9352999ce73ca0ede9a3512c16378fd0e4f110718f7e8d37e1f345329cef50894c908fef844c58ed9ab7e0c47c4dc641a09be21a06af490b421e7c21936112a49b94598fabe1310c6c219345c5f1f769c65221d6d1)
(br 77
(pk 8 27 0x5e4f4d6221540dd34202c493c747671182d2dee37b60bea76a85ba1706b3b4e3769cd4c753d14b67b7c425abe26d3b6790539c4b3a50d15c35452555f0396d343383b4db2673aa82abea293f989e72a2898327cefd2e4150dd6137133937693d679474f30a9c8eabc9e357bc9a7e2d62a5ab965b058bc44b7ad47e073a798d49e6f2bf350e508b7d74e53b268fc6f7311991b896520d3c2f9a945dfaa1a6eaa66cd36d23a3e4132a9c76f1af194ee36729c5e4f66b741e88ba54682d71d110d930bb1c26ca554f43bde5b1148eb5b8b2c032e0b926e90686e557160f1a78a734a2ed10d7d64cce016ecb89f8e721d6f9050dcce8375f4b7ef07905af79c96cb7a698e35cb53)
(pk 9 24 0x28e05a9e53a2e34a996b6670ceb79a4ad989e670aa70d45b7244cb17b0dd25b2548d6ae211a7a4874287495bf46a4fdc7ecb8e02b8e66a164c43291da7672d92f2a3392c6f3a453ed748d61b84d45c71ce69430e0b9f895334daa18d52378e97ea11fc3c3736bb65fd14b6df0df313e492acd63a9934955155e5fc688dd6e23f49aa56b7c0e3eb8dba21d194601e8a9c5335ea13ecc44b60a72977167ca3cce61bda3a6d4be58f6e88fd4ceb2460eea0cb622daeb14d4a8a359c22cb1fbaca66751492f234c4b9737551a708d451db3f710293ce96f75088473e7bacf9a4994a6cf767c75249e35a2713ffb9052f0fce4ce20d3e896d4c6fa791ca76150474ece509d7dc7e1aa98747f8e713796c0a1503f306a6f50c38cf245389bee378fe8ca302d3ad128d98de59d094798eaa7247244975b14f04e614e65e670ce46a2fbba814ed3f199cc26af2766fcd41))))
(br 171
(br 165
(pk 8 27 0x5389b2a35c44d88bacb7ad4970a23e937efcdf5a80dd6a7af8a39f94f7f35906df2dedbd032bccb1b82196fc158a134f1b7a63f2fe8d14c1514a10a156562badc503fd20f84837e84c1698e48233acad310c44265bdbe10ff72cca38efd9f479055acb91c3bd4a5fc371bd8aeb1184c7e5f748765f696c135fb8e68cfcb525be999475f81f0964c0456dab7c7443dbb4444a31e4bafafa45f09452e091ec26cb11712fc6d52aa5a5b2b8a38486f982e3a631f96f53)
(br 160
(pk 6 16 0xc53a4088f0f0ffac372e131c8ec187215b799ab79077d3a6d4c57584f1a7353bf768461304f6b28ff041b04f99ff886cd015f49)
(br 170
(pk 7 19 0x16b55059737c1545a71ce127bd45170fc141d961cd3a8e05c169e1b81fa85c46f395fb475648365fd140ffa3de47eb5251a5f02d0886a40a350241c7ecf95d96822f9f7922f5b3de974901edfaaa6391cade694ee3126cd11faa4ba9d10af6b628fc6aaa71cb91)
(br 185
(pk 6 18 0x2f258fddd1ca52d25a8baeda9e2637d050be470bc28c6ae330ba586e077339d5d0ae3515be1362d392d12de7c6df29e47051b3cfa35a96f2c91d065ae9fff90696a5d4c4a6cf7d74a6a9b56f)
(br 200
(pk 8 27 0x5a36e2ca6170383ef7cb95cd3662d0ce3862651eeb5ef74c588795b42c51f82d145ace72957cb28a17b0f9987ad64b0dba14781ecb8d37c4c04e86bb7d689c57532fd511a5f4b82783516a86fb469ec498ce43b7ad6832decb132d9046a365159f7bf4c05b5a1e4ffd7d6f97d0dce31e09a920a5bcc8d17c4cb5a998def41ab6471468a230481c8f9ef52414973fd0d48d9712c451b87b2628c5035140e5f4b48bad2065e4322c17df94854e518b0d8aaf1184ffa9729ed17ef7c5829ff825862185d0dc261d5f8d4aea48d3ff10dcb980e6f899c8874421bdea10b83ee7fa236fd4345a7)
(pk 8 25 0x508ca0a8f17cb5bed1ab4c9bdf54dd0b72e67f76aa6651d1e3c82eaaa633e036696c147b28edd1cc79d25e5391ccadf47a08740ae69c721e482bf6297d954f062779417a1ecd526699368cde20cdd96d505f3482a714e4f55e31313d4e88a7dd03b7d1ecd0996def29553523d959304c6d2fccdd25eba0a5bcb66314c1b26ffecb5ac37c785c0ea2beab5be2f3de47cad24c233a512f0be77889fba37a3cf7ab59e72c1536e2e319fba5d29ede26229e3307dffeba1338853dfbee604a3f2629b5adbea61a8de661f5a99a3c12c9b7c965780dae997b119b268f29824a42797545211e29bee56a179d1c85a78b))))))
(br 183
(br 161
(pk 8 34 0x8ba626262b5cad87bdb21ff5063ac50bc26af0bf2d083c9bc9794611f8320f28edeae21e5234625f294d28d2a99ab82d66cd418d46cc7dfb0dc272a89e47e87f6876dfa36e96f6cf8d40f5693d042ac5806b34370f221e412947c7e1b8f0fd1b2242e51c0f53cb416dad375d1976a0d7c24c3aa3ee8cbb58f90c830caae8b2aa3e8f10f6798c835a2197c16fe1f447c2628b5f94c6df1aab87d21eded1edd2b4860fb5b0675291715eba0e2b5fe4702756838487f20d5f28188a51f8fe272a9470788fbf76a69bd8bf4b88d5d1b5adbcc5fd681)
(pk 8 23 0xad20c03116384703c6da6b581b3a02232ec99495d31ad68b608dee963e53b407f6fe91b4e4d0db7f17423a87a66ad0f28d494bd50098f54243a4cd9afd5f53b5316c3dbdacc451886bb7a3c4995c23b6bf839be52c76e8af9320934d497049354eb5279db0982b15d2a28beae87920a5d28e0cb5a961ca8a4ab0e8f7174896914ab356b37c4d0dca4e9db2e437295547e3823b6fe87eca4d47e4c62a904b28defbe3e4b57c3ae5d9225dfc447f7bad6018d87b31e483f306fbf1b63eef6df05aa517f4be4ce0dfc973563923b1d345f49afe231a25d348625d2a2386d33e60474b64b9aede5f6f839fa0221b4d5d1ab9b1c2433e5ed64ba0d43d2d2097c1e20d2e4b73da22f6e4c64e5e9c2fca8f633ea86c75931fb1f4903baa9a1))
(br 161
(pk 8 18 0x9f5145a267ffbe6fcedefb95c0934b9f5db3a2b9dbe5d15c3d95c1f5372eb6c373f6ba09a683af77f04110c9b83462e64f552b89b07cfa8c5bee5d2b806af2f949b63527b9c387d0b6b40f95a7b8f7df59a1b82ebc7d14c16354117cae07c5f294a960dfa4d6ebf8f71272e16f56b747130eab48613c4c5be5c43c9a14a7413877ef301dbd5ca942763e2f62622ba8a96b7d4db44baba1b84ec7db6ba757b8d4dfe607dff88f82ff44301e5)
(pk 8 29 0x17e3f84c9a8d63874be859a3f286a97f2e0fc757d55a31b60c7f43c6a055d65b65877493c264377268c8d2b8896cca4309af8be7e1d394688e3161c19a47ad09aad10fa15be54a117d7f2ff70161fd7d3b48e63d0c3dfb14825b74874bc0e50ed07fbf87e20f3f71fcfcde4b47798e673bf418cfa12d92d65c57f6181c1dbf3f58b5f46357dfa94c24c02119a3c8923db6fed397569d768ff8f8fe827229adad60755df02fe61382d56b58fb50dd06eae80644c5b624c433364759ad6af4a32096b709aa3139a68095cc57b94c37935cc0e41df1ccbe7da117ca72e3efb42faa5478077e8c5be074184dd50eb32695e5a1e548398bfd58263e5d33c179424fba39cd974ea3b545f3f63e3a9d31c193b33d6f13655378cb5b4263be8c8816968996dfca5f7391ac9))))))
(br 111
(br 175
(br 171
(pk 7 23 0x193a73bb88fce22d4c82d29af2c36dbd1ccbae81d4e9e5b14529b3e02db6197f4a8c664c6623303b61e6eed7a385395dbca6233625b676db0f126f476581d86776d1781b823ad7defe106d8b8d53ce46f5fb3edd2bf6a8b0d8239075367bc7e57d1586532d81ad87b6b85fc8de60933950f7375d389635653b6df14af917c2a23f712309e49835abacfb05c2727738d4d0c40d17b8c9)
(br 179
(pk 9 25 0x1499894d1eea21f57caefeb59c4f729aa2921e13e93579a8f7d7b0e54ea29714d231123eb26b5886aa3545d29e13aed249eecb7bca52a236d3fa0924c494ebce4466587076ebd0e92722f77b2f886fe5f13799665abe777e1df9482734aa957b396183374bef1a1b6e961c3a34964ed247eaf66a560ae9419b1257e59dd7e729e2bd5788ffc243f529b26271a28e74f17f58e93bd78ffd545609b79c8bd7eca0cc7f622784f61f5625fd4995c5e52637f13bbad7e7221e956fd4638d7b995eb17208cd7f84ee2f5176e3b91fa6644afc9e7eaa1523e2f60abdccbd89b12c7793ea3149f1546cf89b3dc2add1e477390f2eb74abaae1f89ce227d26a2776de515258277758570c9229f554625b0d451bdd60d1dd4539dd683755fb284e952bf0f2c1a3e27355d48c777508c27abb415759ee0cce4275e476cfceec3036c491c4677e614cc8d43cf085154ebdcd25ff0180b46acb24e44d735e5974988cbce24393f5f21c655e4d1bc460357c6a29e24e7847f29d152ac13a996ffb4e1775b)
(br 91
(pk 8 26 0x14997e2704e0a956d6f843d05430573e20c193e348d7fc27abd438d68c3792b07167bccf94307b465d11c2f81e0c6443ebc2358d2641bdfc243702016d5b08ea167f2c57e5dfb9abaa4d1a41bbcb63f3b6b101c293f1caac73890f539462783a3a9d5dd3dee1012185328b693023a39b77d2a4d7341d310274b76a0d35b3ea193c6a3287173aaaa349ae9dcd624f01a21487ec71e56ae268d0dc83499471048601b74ffa9893b7d112617011bd6b2d82c92935f93dc2dd05c99c216e34235796f1e933ff00cd60189f94a4d4c53df113445321957744ef2a937080a2dcd965e016f851ef5352793234a6c7659122e70d386b)
(pk 8 31 0x503549b1ac19b84e3d452a188feeb89538de951be954ef89fd51b0d0eeb7081d950c62c05df531d71a169b5dcc4979b4e214525e02dafb52bfa9ff4adf8270176a921ddb08630f156bcde465267f922696abf0defec75f65e2a2a4876f6186f350f2127423274996fec709e9315e896b5b54ff904a20a075ae9c9ad5549afca277526bf7bb26f7b7dc58e4fea526554a364c54fc8bda6fad67baba24d9f5aa9d547e92c32934d6d508c8eeffa91b4be2a3bd15e47e3f8567c9e2e33fb4ee25ac4ed8d5d56aa4cbccb1349e3f7747525f6d14caf0c186f290a4bedb069550b9bee20ef9f70b967fca7a26fa985d0dc87996a25268963afdf7056d20f7c43d6b1bdcdc2e34c404834bb8d9f5acaea7555e40fd108cd126de659bc6ae23f19dd))))
(br 171
(pk 8 27 0x2955e25338851fa8aa62328cdd4a5f0387e19ab24e2ae775314b87e0b84b4d9ef6d81cbf6b049c34f4ba9817888e4738ff54e04119ae978cb425d2bc91044102124952516988a65b6a0d49207c31180f545314cfd4a9dfa04a791eb4ab062deca9acef053bafcc65464192fc42e41e4c7d016d97c6d90c24e2cb5bf249f92eae9e47e997e8b48ed87a36b40d659c79a9d55fc5f0fc5ad52bf131b2c953b99786426dfa02f7b28372d07933f24072e64cbe928f8362986970db2bad554cc9b0c435ac5ea62a77375a340efd09e115cd1d138579286dd28fd25fd151a51798af7085e5c36be3f4865f0761a894ed)
(pk 8 23 0xe4025b1909ed6638938f2edf25d352384e7fc330dc9202a152a6298aa5349a690728a65ac9a472a278a168eababf5ccbe7fc06830389a24806a677193a97bde8804aead806a2ca13a0f6861996fb997efc3194541f5352be8de2637fb4daef36bb65fd4665b465b186665c7b9dba275513f0c987bea4d51b6a980fccf41b75db7bb3e218cfc35687edbd7e65ad84db194fac92494ccb831fb120d0c86416b0648070dd21bd4c33be219977e2320f69241bc5fc36b1d7d9f5ad2d306aa7637a51b264d521dbc3ca5c2f350a76a1b991d60dc5fc9753738d5f638fd06e231199a317aaaf29d886018e3cbacf94e5c0e0253d56b1ac914c3caba24f57f6dc3e1)))
(br 198
(pk 0 0 0x0)
(br 77
(pk 0 0 0x0)
(br 44
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 103
(br 165
(pk 8 20 0x2a7b82446c36503b34893148967be27e3836ff9499947b6b843f13c76d4259a7afb3c3ea84331b788e3de06e0dc78e8f3f08e573231cc84807cacbd8784fa1b1680f9fad90632c663b88474695cc6cd11af25b5082798833b60b5931517eb4658e0518cfaa9e5b31808b71f49c93b9330a511fa13bc192799ce41d144362b88db0c65936f846ad6c3ea82bcc199ef947ec195ec26d4e25f2bb0d6a11c43048cb99109b57a4e68838f08f936df08eb577da493f29310dcc9a26caec30fb454b464198fd3b293231328445cc26c77e09318d546cba4cee3f2663f28ea4e1c0e3b8b97e1460dd155e2fb4986e487e1989a5f7bcf75f4ae0fa9373326faa359b2c3cb8c124d07dedb9a4949d5a12fa33c23bd3ab)
(br 55
(pk 8 26 0xee04f3f56a419b0ce545af63e9224afd52b93bb3096a288e8d0b5995d968727ac426bca34e4739a4d53b7cee15e6058e7af65a9d547b0397f24268d0917f14a650d4e9da484409b39992eb88bf92058a59bb89206bc3b85acd5925c7990e2ff19685b1192495324b95387d1562b7cef51d08f787e16ace58fafd7926a49ff21bf31cd99672d5394d1a3be2c8e1facf697ee68d495e4ac174975b48c9229b560b31f0925a0e91cc72bc1cada1e49e657c384caef7248b88c7b814795e2b02b326ef967b4ffd266295b0dc63a92d9cd263f2b40673131c0757499f45f11f7b0ca4e4949c787e4b2b8f711c524f4781ea8040e124b7d1c5f08c8aaccc199ffe1)
(br 66
(pk 9 27 0x13693508fa0b2765b39ce59a170548846fcfc2aa6d26a1058f210c9aad5263eec3c47242ac9a4f0ca4d8c26c5656f9dc31c396c4d23f94e7156840d479ce7fe34334994991843911193e49defbb9b36f2df53949e284c87777bcb47e5317942f7038faa765a1d95cbd83cfd198df72b6282fd53dc16a947d0bd268ba293a17fd936f8beee89054b49ab391489a2ac512ead84ba642ab16b1428c6a527be25dc99dce5867e7398ea4cef9a2fa3e259868f8d29355678b14ba5567d09498fd1311de9c72475e4cf69cba0f75bd5a34e57c0349048471590c2362a494afa093264d8f540e5dccaf2ad6555178d98c128d3531d064f8f31c3ff775f1f51e8d492253898aceeffbf784969ca4d262582d7e53c731f3477ed4d629e37e8a77ca8c6d62c98153996b7d62098bff94c3677b35875e639195ecd1ce9e7e7197f4ca4c55a4ddb8f08c4c5ad7b2a06df2203a9322622fa9772932bdce587772bf0595f1b4e6532bdc7eb109f3b3)
(pk 8 23 0x18f2457867845fe2a766ab528f24f192488e223353662b34d7d3344924cd1aab1143b90a4c8d96a198af0c5f98df75ab0ce5c63fb31b78d889ef02644357b47934e33a4ca79573956c91269e5483fb35e4ae8d1f4a6df19bc66df5157d1f4aee31ad7ab558d4a12c52ace4cf0994bca1c57fcb300eac26dfa4c5f9615d66598fc5169e49acb46e57fd0e3fe5e1fb91ffa4c72a4eb43f8f06f26ab249219f32495b85b58abf32a9419182c5bcaf12e91f5672cd3fe6339d6a13e333528bd7e6dec543a8a0b77))))
(pk 0 0 0x0)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1.result
