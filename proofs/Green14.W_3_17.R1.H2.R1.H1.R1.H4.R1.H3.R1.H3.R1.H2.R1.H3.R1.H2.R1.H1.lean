import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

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

private def cellTable : Nat := 0x1000af8006cc00128fbbec7e1f58006dc003c8f9be5000783e2f8400244f7bdc7d1ed8003440036a0018c7a9e93d6f440014200090799e53cef21ec78e000e3000b23c2f0400166000ec779dd3beee1e276e000d900108800139d875e001ca759d58000dc0000a00227000043a2e81d273ce9b9d000ff800099cc72ce6b9500102800829c871ce4b8c751c53b2e2400214e1b850007c382e04000de000686f9bd800479bc6ee001806e9b937edc40015e001a5000d336ada1b66ce0013b000c480067c00104d7b5c6c1ad362d61b26acdbb54769a980053c001e8d3b4d00086800259a468e0017b00046342d01a267cd2b3d0009880079c000960001c66999336cc400388cbb2d0009732aca400188c9b246719180056c002c4c7b1c6418d33ac6400196001f5000ef312c44000c8c3b0d000e130ac2400100c1b04629818002640018cbfafc6017d8002a400222000525e979800731785de001aa5d9752f6ba4002de000a65c9712e6b817c5bcc5adc6a16d8003fc0037e00139001108008596859e0003b0000b2cab216658e00208589618001696057cb4abc5a95d8006f15c56cb5ab5000cd8001ec00320abaac561558004c95454cacaa5000b68006895053e001565394d80059c003ba0020f0000a80088c00014a3a8c521458008694450e0022850941292a0400426000204f93d8008193c4ec9fa75000182729c14a4de001d04d9352969a40013899a64531312a2984001ee001724b92d800504002f895a544b1298001cc000fc93a4d0007724a9240033891a45000612429012847c97a3d000898006491c46e0009f000318007e4000848ba2c4611580015c00066001eb000122228811243e0005e4390d2268611442c8ca15000368005210841c84a0c469058005dc0016a000b640901206801043fe000bd0003a8000f0fc3ee001343e8f91fa7c4001747b9ed000671ea7a4002ea0015c3c8f18005e0f03bc799dc3f8ed23a7616c3ae001170005c1d27440026e00142398e5800238e438c739c5000cb8001dc001a86f9bc380dd8006e4003aa0002b000f71b26c4003e200018358d51ae6a0da34e00066348d11b6684002b06799c370cd1c2664002d60014b000248001a8c831e00070318c51926240015461984328c18006b4003905f97d0005617a5e40014a0013e2e8b91765c0c02dc6596d0002a8000d4000220022d0000d16258400026000062b8ad15e560b22ae0022b0010e152544000445394c2a8a5800100a428c5994500026142500b427e001842789d8003009c26e00153000f68001709825e001ae258951324a09a24e000e70003e8006389023c4891c2488d8005fc0012445915000c58001140005e00202218858008008420c4390500030102404000f03f8fc2207d1123e40019a000e5000700f23c07a1dc3d8ec2307516a3a4001ba001db000ec0e2384003ee0000d000010da3640003e0021e1a8698000386819c358cd000fd0ca3206e18e001f2188610de304002782f8bd000580ba2e07216e0008b0004d0b22c400376001e81585580060c000b0298a4150518005305013c2b89c1684d8002240034025895000748003204811c2488d000c380071c0007e00028108418000b0400fc2187d000e707a1e40010c1d875000420721c0440dc2286c1303580066400352001d7000f0800140300bc1885c0c82d0661640032a000d20a829056144002c2001c1000d804a1202608e000ea0882104e104001b6000bf000b803a0e01e06e000a3000e98007f40008c0b82c060158000e40044a00218048118008501003e0020c0380d026064003c40581405009032044002d00380c0680503e0203400c398043a801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40020008500000000000000000000000000000000, 0x20459642a00810000000000000000000000000000) ∧
    ClosedState 279 (0x101020008500000000000000000000000000000000, 0x40059640a00000000000000000000000000000000) ∧
    ClosedState 279 (0x100020008501000000000000000000000000000000, 0x41059640a00000000000000000000000000000000) ∧
    ClosedState 279 (0x100020008500040000000000000000000000000000, 0x41059640a01000000000000000000000000000000) ∧
    ClosedState 279 (0x100020008500001000000000000000000000000000, 0x41059640a01040000000000000000000000000000) ∧
    ClosedState 279 (0x40100020008500000000001000000000000000000000, 0x41059640a01041000000000000000000000000000) :=
⟨(br 105
(br 217
(br 156
(br 171
(br 172
(pk 7 20 0x16aa6d9b6eaaa55c94ad2d05ba865aec886be28e5f72a94ac135ab0858549a7f88f7717554ce6dd625e529a4e6933eac54f68e62f55cd9b4950b3ca9750dbaeb36e6c2cd91f0ffc26d69460bf362ec9651d4aea0bde34aa7854b925b7b728ab62d6c22b6f37d5426193e8bb3a9b7e5158ce3fdb4756ffd)
(br 166
(pk 8 29 0xea54ecdb95bb349cd249601d4a9d4cff1ca29b73c75d45258e6bc217e4bf2160322032f9443fc2fd4cf4dd9adbae5d70b01da8548cb5cda5496ee06a0f4e8bf4f31c5d17e8aa919d25eeda56639a5ce631ea9c5d69d1cef82c07854ee931ea0bcb7d48c59a91ca547ca676766c53ecc152eb36cebc9b653d36eca9c219ff6a26ce483e2c7f8ac72a79767288cf3fb9b12c671c8acfa00f2efae540644eb11366d27a177087a3e0945d97d2e2fccd199a887d4fa94314e6b53dfa2b7286acf2597e9251dbcda7320c566b2f9a4bc2a40f06c20f8c9472d90380e079762899d4b1cde4cd136dda48a2a787d0cc26bafcde105bbb7)
(br 157
(pk 7 20 0x5f3d2d5d41aafb9951dab13af2b364443fba0d45d8a8a08333c03f66a4cf9514abfe4691766ddd430bb114babfe915044cbab4d854a3b0a5475a904f690c51caca8f4b3e483e970eeb29307ca15ad526950825f679514bb3f745d6ed254ada54794ce19e4497c20f6e3294bb562c2fd6f)
(pk 9 26 0x3bde8c7727892dbf4ca9d79e9b6ea94b38d32e25bc54aa88a94e49cd724b6f9d9c0e4628ac5bacd8aca74b9d1eaeb9544bc9c48ca64456c2d758bcd9b0606a5efa6dd52bcc2a5f859f08549e72a98bf13606099bbc27a5293c0ef33720aec99b1ea541c41662fc96a880f17433eb94e2eba81f228621d485dcf172df541b9d6c70ef75778b7b0986badfa88bf5237d50a3af8ee5fb9917550552df0dbc5875c16dec356ed5239550f9ccd62febf153e4660cc2e9e2a34ad74b99a289bdee19abb389d2fa17f620cde4ac1aa29e2561f19c3358831aec754a6912d9378b3143ef252958565e224ee8619dae33257acaee1461787ca8a1edf68bb01522dec89538380f6108d48b2c6a666dcb2a77c071f8ebd675be8fa5d0581cdf03ecc07995e4e919c52ba533ea4c867f99aecc1f2233887d219bb87293174a384107c6663059b6ea96f9b40faa3b88995854cd6198bc2ef954b782c6c859dcbac79515aab33a89bb70e58e6513615175e49a75a93c47c26ac9f7086719a3b53c8965cad736a6b11be544695550b5384dce590617607ae79db8cdd5758a80af5beac486da2ebc84d8ecf0bc21d6991bcb36df1ffd))))
(br 181
(br 195
(pk 9 33 0x5483f931294e89cdea5f57337d6db918c6ae64a3b9c3bf5f28bfbe1a7c9d85bb7530df5f6919589ca561a6a27358b6ee6810353bb88df3d5fcaf8f6a651d7117fac1676c32bf544dfd505e2f5728ededb94bae574ad6202e64fde7ce82d22456f2eb52994cde10b317ca9b066e2e70d54c4f112e5bf7410ceba8ead39b589bd86db86d4c06a8e6a6d732aa86a2b6dc36e65711da9e19dec35d8628b369c57c04b5be1f790ff160ff770cee245faa0657d4b8ea82db9a6fc57158bf45f2bdd0ab72e50b776f994dfd9eaaa82dedeaed0552db917f74d7e77886d4f732afd716dcbf1e32a3fd14729366d0c06b8eb1398eede5ef21a8b353cf3babe195c40352dbbc63c67e6c0464a196eb0a9e6ef9a9b7b6b1aeee6f1a41344b75bee67c8ef26c2aa1f30c5ff22f3c810adbea4548f57f4d8d046a6fd2d3294158df93baa43ee6b4d9d81ab754bcd13b1ca38e47b0fd7e5297e9e33)
(br 157
(pk 5 20 0xadcaeb78965fa4352866f2ceac4e56f1445e372a79ac04c4967)
(br 153
(pk 6 16 0xbf2bf1512f1ae6cc366f74040d620b3d44bd9be512f4c742f530179a521e199a6b958579d33a5481a513c02866245105102d259c693576749c4afc4a9a78df620d5ca5e0633)
(br 237
(pk 8 24 0xc2acebabf4dae94e8061ab5dcd57e2b5f73015465c3537b350c80a9e2b732dd9799d53cbf1cf7b19b15835455fa5cdb92fc860266cbdbdb58a62fd7ce6e709aaa9ee65b7266b7b10402462b21a5552d76dc1d2f17d435e5395e24f35c0ce617f4f0d44f7354735ec49717f9486f5767420b49cad7358adcc99a3d8d2042fdd9c2fea43a731ad47082db8975fe694e6bcd94cd6aa15e6dca87ba6efe8a79d66fdcf117f9a54a19891448c56b3a279675c5eeb12254f2a3ca539729b48357329b5abf1523e8aeb067325e33)
(pk 9 31 0xd2a6ee27e190d4a1aaa08099d5355a5c4f0128e1aaf99a2fdbdb5ca523218ee052ec33282777cd86bafb3627bb8386cd7aae733a5f9f7741055fd3dccdb5882fe9a710d54a13e189ed05bdac52fee2a0af958d21aa97f4dda9e544bf15ac794430d554c323011390dd6ee53a958baf06cb393c5639a25cc9e69e52f28cc58aa2e6b7b0eb980e05e26eeeca75639fea9ed04dd1ab9936c73afcafcb3e6ca7b702fddc4f34bddcd5d617e8e6ee8ac6639a9e74465f6ebf4579b337b7c3f5702787d151b3dce7d5880a5dcc32665d7aa2fd7bb95b717e0ca7bd5c5ab991e75fa3936c336f6a61917ee640cbccd8d261b99d797dc49a55db9cbdac4eb2a6c266bd3171a5a8217f95bf8bece9cd86e6a8e34b3434f32eb198ebe94dee6b993e94fe55a86c3274e180ac4db0cc275f94aa7eaf5fae2dc4abadb975b9928e130d4a7f280995a6c51735ce4bbc776aa6d94a19b9ac4cd9c4196dc66408a3eec5f1ab5c3345061799dcd83e3374fe94f17e9b3a2f2fc2f07bf106430cce66dac45fa95b897ab9649e235325c0ef675b3d559b145bd89eb1729cd2fc0fdd890a6c4986be6f545e5b7f10aee203f3167430c99b2f010ea9ef6f6dd8bf3ad9a97189e536d62dd6b)))))
(br 169
(br 71
(pk 8 25 0x1129c5d6ee2ec0edf548bc07aa8f07d5203d51394f7dccdf2b0ef0986ca3a80b6c73dd8ee2785aa9945e02de2e557992a45e61af8091ec4b9901b6dbb3792c646f1948e11ea972dd97c5f3785baf138ee48fa511dc7c3b1a8ace64e65dc08ee16db8ce8a0c77531762269d522b25b08c81af88ac322edbb2f9bebb9b11207615290cdb335621a94bbeded1eeb222f808163fd24fb7aa4446629b122fb98bf97126167d176a526b7d4c3e1954b6f86c237d50bb5502b115b7b1d4190d2fee09d7d3e1d619cb6f8ecdf1de6c334b8885e4b55d337d9b7b949aa52c7924cd9d89c9e4519c4ec2a73ea986777ebe5)
(pk 9 25 0x27038ef9b617323b89c8c0f546353f91dd123bef8897d3f629bc3670723224c72707f9a35edc3a3bb7ba925bda9556e643ecda9aa8b28ca58f1111cfb7ea4448eedec23783b7c9a761d8ce7723eb248ec3325ea886ca6244ad5731d7ddb216460efe8eae58efb31df7c2ec50e5757b88e3b6dea9cb35a952a168a19231f1279514efe417e6244f11c769c584bedd80d5358e72534732242cfa46447701aa4726b1f23553999f1977c59163b92793839d31da7d522399407b0953a27a25e2454f7538889a166436faac5d7ef5ee246245f918b19715866192f855e25670bb2f2af360d694df92138540c9a548c9d85d2311378541c2ec77ab3590fac7519c0e2d491fe276387e2680e9f1f1dcd502cd19f4890a995dc1f03c396f19b23520a995641983b4b1495551d69cfa5d0b23e03c16628384ab1e0ffeb9866753bbb975b66390ddd243378ea7fa29124fd39f41b93211ccab226ca8892191d4825554fa3c2ceb8a5d0bd9b0724a3c351ec863b17e15a5278396ee3bef81e7c96a5367d2038b7b95606cee6c2e8ea4cb280ede3bc50ef3e332ad484f8fe649d))
(br 157
(pk 7 24 0x4bfb911dcd3122f37bc4d518c0994e5f2bac020e191af74e52b13c53957c4b742e91c9fab37bc823f89c208e3206a78bc9e07f0d4938e79e253e06ded89e52ae95e26b75af832aa0fca2f32ac5b22ec356dc5606c201a953a4c31d5bc8bb5289d1977426d985b972c536f575ef064b3b647c2af175c912420b9aab67a71dd732625bd9a47a730380aa97d0c1ffd)
(br 167
(pk 6 19 0x14ca9193ab7eab9a6953d8eeea506419bbe4a62c191f15994331e456040d56378c8579e1ffd2ac9e0c97e55e12940d0c6fb1)
(br 173
(pk 8 29 0x5a29e99af947a53f39cc55062f5324d514e23e73c77347f9bc3306be24271f7355d7a38aa2a7a9a18cd8328e2fcde397b90d56729facd639811e466e69bf0f945af12325d3ddbcb0d585e6262708f5e59d9d3c5ac058678b9a5e28e5f9cccac494dbb2cef57017898927137f017abbc4e60cd7bd9ca399ad0c07b0f757c1f21edc85e5f17d9b3c4a245f8f808a844627c5863a3983c48fb7c7a153e9bea84db73aa6cd69c469a7f2987ce02eb1cc1d882bb221b6e5badb01d770a968efd6df790fb59b08df54895886676530ebc4aae66773602430cf990373e8a770eba4db189dd8b4e73b39c642a3b92e9caa078114d3186c7c5d638ff549f44f84e5544cd1ec625cedd97e59cdb589cc5da19ca3b01ea7dd00f2ae10229e2645c277555880b784d6e808ba393ed565ab)
(br 164
(pk 2 1 0x4f79)
(br 195
(pk 6 22 0x1cee50badfae5d6154b0d7cfafd01aa0af321f79395fa8a1f16ba5b3612b044d55f3ebcdd4fd7393a67854be321797c5849af9d43f545d90c05d22b0c9ee6c5f9ac4f)
(pk 9 27 0x172190b50cc49120bb1d312e73d7285477674ce176e51f299defa50fb9afb0dcc8be4f01395670673a164b00ddcddaf8a84eb282ce62ec96cf3d08e0bcf2b1dc3d39b7dd60b7734ccb566e9521ccc74dba23bbd582c7ccc9673285d462b1d1bc865c81f38ee0902a750fd32d73fb907ac7732275caeea96f8ee16eb1cb6627b799456f2d7033b00f0329944045d8adce05699d97e6c1ef28c6a93e888bc5f1f790f458be86453ea31de6c3b0f85aac9c653ef5e13942a4494c0bbcf9fe444ef9cc8a751d0bcdb7126fa189ea5610ffe816a4c1c47227a94b797381859f5ae750fbac4c6f2a45c8192a8616a968e219e84d751f1d47b10cba10417da753a1aaeae162fa8fb0cfaee3b818567fbce0e9dd8672516e69d9fa2e4765d1440d86db859dc099d04b9a1515a9b0b0d9ee70b796db90c727d2267a4c440fe7c7c43037d24f6e3910cbb562e45f6395aa5b7d706c376dcb936f52df9b33c4ea886075501b4737abf01082c34987c4e6645ef167a95bb7b929e07fc4624541b3515956e42787bc209997b91894325b3dbb52af972f576b)))))))))
(br 116
(br 174
(br 171
(pk 8 25 0xf14e573c84c77d42a9c360bfc2578e8c6ca09dc3ba3919b2f6eed0bd72930cd17cbc66b594fdccadd6dcf2e45d898be6346e76fa84262f1e8769995b21b538ba93062318f3317d5d2ebca103c19f2a7611b746fa1c93a5cac8c63adf49da8fadb2e03238979ac3a8f7b410bcfa8bf0b724f399dd9721971cf4c21a6ef742658cb9108db48472e64362f1f4752e52d8d51f41b2ea4d8e39112cd332daaa5415f748a24a745eda5f53cd7e2971fbcc63399e7ba13528bfe5a09632e032eb760cb96e9550bf6834b98f3683b4d2e33)
(br 166
(pk 8 21 0xda7d6f9ce492c4f8980c78af3e8566be4e577cc5ae6a44e5271da0e8bbdf3c1301ef130113d6a738f63394c22226d9a5c4e1381edf1d826af37ed42714a7d4333d4e8db5d6cc0c07a5c2e2795eb532b65a9d463584db52e5789ee57b89f9cc239646ddcf3df663b09c5e6b06b507ba9d57a5dacbe5792c7203d42a70daac3a748fc0d3e9773898d4ed748d32999e4eda1b0fde401cfdd2bc56227d3589e97cd885cf3963930975be65138b227b579826fa5a911651ec3330ed84ca1f2d2d4c727a329e6c9d063c242a3cf5a82fb5652d49e2fa99cf6a353116c87d6a59174f27f80f6f9cb14a9ff500e4c79b4d7330bcec8f1b0bb1f8cb2e89)
(pk 9 32 0x2faa0e97e98be0ca605bb0be5c172b0065c0e3ca5176424a80c3a022e8842ebe7d1f6a8bf2bda9d159865d18df31c93b3b6e5e25e50789e2fc96464fd52bd2f6a17c081fb8af0be979e57a66c28e2a886b9c35178bf17f360e8333698079a65076c411b6c34cd036dca4b7b53b9f76026bf865c638bf9e1a0fc745e17efa930337d579b17e5c974cdbe104a3f98b23f542ed2e562857d561b0f95eaadf4cccd2103a024b0d7913a13110523a8dbb159b6216f62bd9a074a052042ebe01970f89e669ab8bd622b198a6be2fd4259c8d4f73a0f6dc9f5e6f1292278bdac5929e785c0fdc25d996dea8e65dbdc4f29a309ebe0b8fc27f25592e9248bc8da867a5d35a9df2833ac9123950a95a0ad45ae932a3c0d5cabf24d049edf299db996e8e663c4c02b53ce11697c1a13270351e2e74948e906b7ba60b3682016ec91384ecadf3949754422f008667484b6e435499894e2aa7655999bb1e396dd6bcf394e6b149159ac3f1783bba55cb99736793a4126650a1fbcad6540fea09cbcd9b1743fc745f1717e21254bc27d931c7d18d60d29f2eab73beed)))
(br 84
(br 201
(pk 8 20 0x25d8c2604d50d89d16771bcccaf34e29eaef8caab2231be9562e58dd2dc6df04b6943e5125394f554d6a1fbccfbee97b555b36f367864c2be347dc63910a9956b5df013e938420c8336adf566cbe1fa3c261ba75791e22457541255bab8547d578dc72f84a5e91bc97e71330e780da7224266ceac13022242cde4fa5c9e6c58e54448e5b335c9aca5c854952d25db3db8444e4c3d16c4f2d53f54214492ec659ef79babac9576b3655a66fa98fcc1f89b7c7c2cf7b66194a995643f748bee944a85acc7d9e6e9410989d3e88a3)
(br 171
(pk 8 24 0x5fb5b215e5f4bb7082c2a70dfeaf6a17a8e77bcf617e9eb52fc31c95c9b245991e06464e3b56ae91f0bc3e22539475f1768f2b01b0908e91f147934785f3517c2ec191c654bfb954cadac247ae2c9afb4666d588d94e528666c83068fb2e1fbcf6b6e1bcc6e9b59311cb9035e47cb12d4ae3c2ff5caf668be1f0d7a72ed517987cbc2fd3a01acb9dae227d679b7ddb242176965388f6b0aa285164b6a7d164bb247d3de10fba9f9d19)
(br 166
(pk 8 24 0xe713adf2be98acd61f3289e92392abfdca65e0cefac2659730e6cc24e678bd1ee7da09da6169c91e1d9cc91d49dee7babd9bae9ce8fc599a9d04cecea616513af7358cb2e498f6f195199b67b9c8947ecc49015c54f7b6f294f279ac0ca7bfdc65271794e5c72978b34db4ea22cfdd2ba3291f3616ef99e3946be478042e3b920fe6dee329391e6a0afa74aacabad909e767b9499c43f0117fdc2a538edef4c6522ab29e3d9bb5)
(pk 9 31 0x1579b0ae54af099ad2e0cd9453e5d2b8415cf98488bf7ba66f21ba705d078bf55b7cfb6a066ab17668b52fcc2b9792f3c9085faa1f89edd4913a9442a15745a757917f0b360d166ac263e4b81833f724bb34972f25f76114bda8330f99c156f36ecd6ac063c035f066428c975374b5cde0d36e04ee66ddb5de5d2f715361b7abb3c20abf36edeae85caa7605da0d52785f24a797e179e46667e6daebe20f9733cedd21ceb92ebe0fe834c063572f0b8af7b33c99ebef82baa1f6dccc9bdd22fc9767a84b22fc332f32b642e8c2337fab8bf1bf99b56e80c97119cb3a2546b33499ca1a330cf84cc80e9c15d56f1d9545fe5f3164bf01b4c4f2f18565bdabf328ed62dd7498c7e17996483e3dbca4e6ca779254e5426f230deb85f596bad5ac18e66b219f38e5638f12b84db9dbefb901b74d635ea8cd9eafd6a3b6f62f210bfae2f1d419acab1e3979885ee6b8cc4c33ca0bcb06bdca38bf3323b10a4ea9e78b31af0a3c260cc7c239983792b9c8fe953856ded71794c4eaef9154d6462f2b0bf4d0fdab346f02cf6e924d29e5fba5bea0df999f333e94f8f335ae1f10d5ed))))
(br 93
(pk 9 28 0xb10de653fdacdd2cda7e4c4279cf0c99ed78df5e519c470c819bcea9f0aafb661bdcd35825b77d478efae127df4f11d1bec69cdd0247ae41b0e8a084a0f709bd427d6df68b5274cb116fcc041a2dbe972c366f64136ca303f6fa8f63c7c3689a943302b166c4f4b9727d3b0b7b4324ab6426c23b44bcf5c02637ca321d048bb58a5daecd89ea74991efb561b2fa065f69db40476f2ab448899527e99b476cd87d56d79b28db30ccafb51330cd4f66ebca73964cb55c80aac764b9d5b23b558254c7bb45b1f0246ceead5ae535e7d46892bd9ee76eac85f44b3c1a49ad489493d17d9b656c8ab5f67c799fba55ecce65a38193b47a4db2265a83226d623c7c224ca0c3ee979d96153ce91306a9b5c3367ad8b21f462df384499a955587dacc3f5091daa3d4f17bf747dc2df168ec2635ee71c8ba3b334505be74f960d92eaf3c2fcbe3b2cb7c4496ebedae86ad4ebf947f8ed4e65169cb6cc0d44833df2668eb12e40ddf56f91f5d09b9c1f912e5347011586c765cb7924ba53aac765ce78cf09769949ab663fc5d16a3005b2565c85ff32abd709ae6930e44d535d7a4f95ccb9db33e0dba8153af6fdb86db89739b79f538acb626eb97246751dbed5)
(br 66
(pk 9 25 0x2bcebdf5be59134ede5263eb2866498f3cc7d4e478fc5225c1b943a1f86655023b25cca4e1f52ac444f929e85d2dfda6d07f0ba86dc2a51dedc36274332699fd22fae46f279575c4e5a36edc3358874b979175d2151762fc063e6d2113a8c0f831d7ddb2a70fc1f6dcb91764cdbd0b5c335b0a28f08a3c1b5c33d985f81a30daadedc1f8fedc512e4dbe514ac45c83f6aa78cc8fe683e8fa73dca679b1724c8b55b920230c72951101db8549abaf6114a4d4ecf0eaf872edc1a4b9ad93fc2d8a78393dba4b78594a8f8bf210d5d2a0c93b16b80b0a5837dae1aa9d8330bf665a6cde5f108caf3337b21f9658477b736e925f53e6a9c26a30cc420d1f05bb72b44bc988df5bef31d866211d52c1f1fa9c059ed7448336410f94ed03f4e9f26f92f14eb5cd80d248f2759b17ee5610f96a42a6b6f729d5897d99396a27da13b9c72cb90f8b92b3748356b4d1eda5a734965ca4c0cf08f8fb560eb940db72f1227a963d12589b36ed576a8f578b26ce54722e889f44f789d464a9343a6fa8f87edaa70d93f6a65194c2cf19c4ebea954e3ea6a99b78fd76e1d0db7c08674aa31741f51f756bd573)
(pk 8 21 0x3961d15e5647cbc985629dc61cb66dc69a1fe578946dae472fc92653abcb9035a84b24d92ec92e57a546492296dd5416636ede4c5b4d2e447897c8b95516c1a4ccc4ce4d5eca3365b532fa3e5de497192e4197332554e655e4926d3e2b47e07e32f2aa0d224a72e3e728895b4483da2d3937bc22d97e53f90b72fb31124f2c8b665274972b330e6cdd8567b49c09e79134c2256c7ca74a87db43f1f49d139644f47a9da8de7380df5941b545aeccfa031358833ae6bd525e3d5ee6369b4bc197255178e91fcaab2bae532af93e2fcb9c214ba756809b45b8f2ccb82d550999e5c8d80ef6d71135e2b373d33940d7d2af3d5e2c9bdc796d9b23c4c92fa57a945b2be9837547e14d8bf3dc047ed94914a9dfa8af9987c669e6d4f912d732a5dd21911df)))))
(br 166
(br 106
(br 114
(pk 6 15 0xe24cea70ff3c6deb9e5a29c94f9c2b3fd75e7964e33e2ad914505ae7d1ed7445d5a23128f45d875718731e1ca3db2ab75f3e45038a6d1e1284c2c8dd2af)
(br 123
(pk 8 20 0x76cacad8dce466bd7148fa041bc33af7717e2699abb894fd0263f55b19763758c7402abd4e8fa75eee0c420b45fa9cb8c362504a1a15b3366c638e2094a24b230a745dbca19cd1f47242333ae03a71f58607a74075129ede3787f1e1450c7d1d1f4261d1284876fd10c0f6189a1b01e3b1f5dc95ab5099933867d735da4292981e68040fb66cc2fc1dbc4301e29b4b04a3b230121366a6ab108bf1d90c9609c314ebca76318c189c3eb1b79affa3b75)
(pk 9 28 0x48c7420ffdad996cd9a31aeb7fab5df284ce05b3c1f839bbfaf71db9dd2de1bf68ea9d1fe4f301bea187eb68094ef874fa6bc266b67a3cfde719c9a171495610b16aac4a3eba8c2126b35e1b30b7eba2709b648c931e279d48667feb9e7caf1198c527dd3673032d89d66a7b9cd8a763f2c37094ff01abc092ecab9f026c6ea37bdc9d5875d00dbd510fc5d95ecd0ecb8b7f346ad6f230b0ff5c4f8120daedecd9a477b2149d4fa9f232e35742635a9c5d874bf566691d70c73cf18ff536f960486813b27571e48c24ce2544a750fc9ccf2329b0de32b199a227af04b5d2d830fc651ecda7f8de523b020ff6318cf6be5584a09ed9b5a43aedd72a25f804bb18c126f1d02b56c30e8bba82004a6554fcd0187eb8c09338124f3305174a496aa2678a67f8959b028f0980f0382572bcd3825338062546012ec1d7d0fc976929ae3568627c6696bb6d98ad18dd42407cf0dc52f2c03e5429b1d2c6eaab4a85bab59e33853a5c6f2c37999d22c84547662b42a1b87e28201e0eab18c4c12a32af3c47b4cf194260e1519d3ed980d1a3cab6cc416f0b4a7b33b1bd4c9a751603b4c577)))
(br 101
(pk 9 26 0xfa3d4aa145f2922ecd4ef2c9ac72d1386cc65b110e58bdddb5d61b111de9caf318ca2263c71314e292d2198d9ec7070fa8b4d0aebf7ca73900fb5d47dd91ee676bb0c9a3931da5d221da430e89c25257ac36854f95edb88bcc4fc87d63bb90d33148772194af8209c87aea03edc75e270a2da4a0f09fcaab0ba5c043ade02751735db15b3c2e430eeea48e5d6dbed01d4e2fcd237cf877c8dd069283c22d6ab01d982eaf8f14eac425b5c45d8746f75b7cb3b0c420c5b536f88420b0cbc06c62a0d99cb268ce0f7bb886ba85a6a1038e4ca282131394dd4dbd3c19ddfac8a6df68410af9319d8da72072ca4b42838b4371d86ff3d7146febcdb4e1cb7c3aebc7692a7238554cdf34ad8df8a74b480f1da9f66272173c53c2be9aeeb3e8985dc7a7cea29fd)
(br 174
(pk 6 17 0xab03e5b73359f00976428e99fd26cca4da3e791617692d227e15189676fd2848be48dd3842942830a5e416e150aac7717ac9f796394cd2c26723798d3b7452591)
(br 96
(br 210
(pk 6 14 0x6df3acacd97c538f8d49617ad8db8f9e893718f01171c7791fee953b0874058dcd0b22dbcf2c7579cdd7)
(br 102
(pk 7 24 0x17887b66ce266ca7b8e1615ab203d3e14df487eee16fa4376d1d0f70b9a01d867a2328216c23bf6cb896f1dc56ba53e96367a10423e3607cf51e28217d7091076defa368bd723c0706daf761eb2a29f114d07c5ffa1080f9)
(br 184
(pk 7 22 0x4cd9b34bb95e276ed4ce601cf9659d05ed3dcb58afa11d2ee578e8f83b864cd6c1eb1b7a496d9b3eb0ddc09dbb5caf00f130a98e7746318b18da41cd92ffb93ec32bdaedbf900feb1ccc629010dc7f9f4def77975abb84076d7b8c62de42aa129cfb6e7b9d73ddf47dc20322eb07d6ab74f7bf4765c4d2ceb74a8812f9cb866d1d2f)
(br 118
(pk 8 25 0x20f1cbb54e4d3b8336e2cae96f666dfb60b664c353da9b75f31ca42c96cb55797c5ec2c33183148f5ca2cdc59b18e5f99bb87e08245cc17b1c0701fb73b93418776dc1944a7c25a86a03dfa28b326df3a104ed9d85f178afa414b9ad9dd3bee4c3cd4c731d65e6ededc2db8d512f9b38fa8be6b2d8bc7d5af3b8331c412a276c21f951a702fad3858a5e71dc9476cc98f9a8dbe3dc4bb0a45f17bccee5b332cee385e2da5d23671d)
(pk 8 28 0x27bb9acfa13369f56bbf43727cc66b144dd5a8f551630f769f5b8c9f4d13a461329cfabb8eed627067536239b31cc7dbae379ac8f0813776cc8c04377ea7c740215e6fb93f40d5137a7faccd88877c96c1abb62ec6d008b6ce04899948c4645b8c4e2d1c9343d0bb99935c70768429b7d063789a7b84631b80edd47a5d867c0d4967bcd36a9eb8c653bb88b5c77d6367f24ffe9783b9989d1e46eb1b32665a72c784ddc724cdaf09c591813508ad233fc0e129af4cc4e9a86e1b19963be8330d410585d9bcd5cd1cd77d77bbcabc249a5ca5e03dab36445afd6b847ad4c2dee3b14b680f085bc2c7b7016ed0aaa20cda05dc3a03806024d773d8f1c853ee1bcb27aca271dc4cb5db83b4c774604e17901abca7aefd73)))))
(br 110
(pk 7 18 0x15e7622e9c7cf0386c9aa724cf98c2ca77729d5e26268e8de1d1d81c954b42919353f1449e5cd809453b98f4e8f67a144f68929725ad4bc426df680827faf773214c36f1be9807a30b1d8df8431cdfb5a755161b764d230b137731d5e1f9afd7)
(br 86
(pk 9 29 0x25dcff058522c2cd3332b7d4453eee1b7e91e398e3f1dfac113362f1d334fbf5d7144a8a2130fc675386e772efcd08d59574f00d14e6e691a8234ef2852cca71233e86ea7bf75c2d2d91b3c3f31ce9db154ef2dfbbe1fe227214bf5b514371d23d3319c0b41c3a676c8af32e3bb9b7adfa04b1cec03cd08f1f7c339ca9ea237e2b19d6392daa5c5e1509b1db30e92a63236dc856985b3e2bf43755e16dc112384e161671d1b5681236179afcb1c838a9d3e69d7729e3cae8e6b66931e9c88e654e9673b94716198e5e4791bf5af3f58c591b0ba883118fdd2095b3748e806a735e178e3b293948d574f1f018afdec63835f31f3a6b0482be6b91abda388c0f3c37b07144f4f78c71cd1835b04a721c8acc45f435a7f3dfa6f6af0944e27b3acd33a7d1ca3cb61f00b33d20f409cb3e81b0a5dbe65f2c0613f973302c37062b176fd5aa3d9eab6196dd2335af77201c2da469c8263b5e0e2796720263eca665e4cc979f2bd56d5a1f8afc707174d391e031dc51d85)
(pk 8 27 0x36b7995848db8c3513bacc7578e5f4962822ad84c78f7d6c91bf67cc23bdba842555b0abdb2f75081c05fada3b396650e8596c5f32b78d28c2f0b3ea37e7c2861ae80f1dbac720732beca8b74f08b3a2fa30713cfa42ca6eec31d839c7a70e8f80977618587ac36f1d949b54f16dbdd6291b007c36f0a9a48c45423bcf98e3e039945a3dfa7e99c6f6d7bbf42dae5b1163e11a392b851e3903f58d2389850ce7dcf1d81fc703ba5cd215f45246eb0eabe29140ec763)))))))
(br 171
(br 106
(pk 9 25 0x1d69ef66aeda9e7a76cce947362ec2ec57e2432d447668271eeeb5498e5424d329e5be8ee8c6f3a919d72b14732337ecc6fcf118b09395468f67bcde5812eb54eb0120e956f1fe31d0bcb66dce7367fe825499d5552ebe2303b3c46ee862f92a396ca3538a4fbbe454cceb8418ee292d51b0abc466fc52a21a3bba8ab26e63ad361538ee8a2dd231f91cfc437a8e133e59b1099ddd398f637a5951f1147dd99d036bda06abcda2fca8a4ca891896947a789a52cf39b12a8ea9d24aa3297cae4f25d8a755b31f9be0d850c745f049cc72ce8a47fa9c5d8193436edac44253eb3e8edb4b4e8847fac496239bff4ed97f094d723345fa7934722ecea7310f900dcd9a99a3c7682586757d2e443575c23d737b3547a9c0683918eb64ca38911f5e032b335d5e9785)
(br 96
(pk 9 24 0x6d038d831bde65ece9186e1f8e63d6a2e45e0bb51f577172de137e9a0d501e10ace6a7ba5ce5ad77689b9d236307e6fddfac73f225c23839ea9859180db3913c9e5dcfd6d6fe3949919cc63ce8be47363b91b09cc3eaf3cb08efb4459dd707c2203c1fa5379725e53ca4222f73109b7cd86c2eb74b5f6e4b98c2a2b30ea9c26b55d6aee12c8c6ee0d9cec64c85eb931d5e78e188c898fb77d01f7366cdb4afd1d1b3d38a20ee758edbbb614f03c89352d44695841f06eaa5fcc1d08d3dbc6feb15facb18f33d109352591bb66f00f1b771672f80f3bb0894f376e9cae86da41b0c729dcf4d9d9b24915387a6dc7cb5592af987fb6f84d3bd60c6ce8c5aeddbc1f5c979260f4bce6eb595783a66c7ddb6dc7e2689930aa9e9dc8c1b6f26ac333a226f61ad76e57972fa35767420b0db36ed4f75bc8894ebfae47a9c8c216cec2fd09bad866f290900eee1babad0584262bd1a3c59df98fb477d5ace80653da6c7453b309b1cae87e0ec31c8f8079641d57437328a4f7acc2776cc6c3b9eb6b9c50542eb36efd85bcc2036fe9fb98efa01cbd6bb729eb84cdb38fb1dd2736bb9cde7dfd07413fd612cb5c72c7677cc5)
(br 101
(pk 8 24 0x3cbdade5c9f4864d0d847adb76b95e29f1cdeeb4b82442796091d6f98c360cf33df90a22977daa1dc1d2eeb118a679b46c9a6b83b6e57f906ca4089eb5c5f2ec3d211321b368483a96ee4bf92bfa4eb22b3f691488a4b27d6f9c8dbf90a3af98ed7851c86755be2965044dfb7d56fa1515e4520eb29b6e91504caaee594cc45bfb305e445d83a560eccdb5db0eede3bd53ea85d66555984c135390c367d1f6a92f26156cc890ab201d55bce4180f9e1766ddbf974c79bd8eafdd21b88e2b31855b367a3c3b14dfa65c8189b538270a593e8a46f42d5fd)
(br 86
(br 192
(pk 8 25 0x7331e2923c7ca5f3610b535ab7c8b68128c6ce4c23b76d75ed95387edff5807135aaa85b6b09410220f6edfbc5d78bf2e49c7229585e6d151e1b9dd2ededb896b33e8e45245842611a6ebc2ce5b6b7fcb1551b7ceec63368d855e14888e4cd15a1d6f98f54a566c7cedbc45dc78cef330a6dd1e2a0ebb8a7b466235786852226d850bf77d70cf1d57b5c8c976bed0258fab41d199e2ee1547f9)
(pk 8 27 0x2286949a7d230e3bad26d456a88376c9c41d424b0d4185dba03df7334a5cd6a6cd91066b0a82ccb96e8bf158bb2bd9b6ec566b134b69442884f735f2986a97c30cdb52d5cf3522ba5d7b6ea517e6b13c2089b0ab761611a6cd99a1f95f4f3a5542d8cdd86bc9e214daa9baf6d616fd0a66fc91458263f19b5422db9b4347cb16f63bd5035a85a66c67968adf42bc859d784af6cfa474cf79fd19b03e39dcda03b6615060776ffa11b501bbbc9b7eb2d407e10fc079b8aebcd66dadf5579a78eec6428b2958ea7bc4e5aba6574a142c3f611f2a2d25aa142d8e39ad69abc75cab0b1c45543efd3192dbe3346031c80dcc5f87e7d789ab8e7db618522cc2c66fa17f429490b42aa26ae6b17e637eb0f3529b0c6629feb3442af9366db117d869e3bd5d7))
(pk 9 29 0xcfa472d1554721b63994c67983b7832b7c58507d18c7456f10b09b6ba57824c6a774a9eb81b1e61eb03f1e4b4983b6e15cebc514decf618580e5d849546a6e90d80e42d70cc89b4a4071e5c98c36f638332b54e0e45ddda6ec5986566f74c1baaefcf372c06477587cc701f694895dfcb94c899a8a80d5e14a329e3ddc7960fcdbb08a54e1745090dabaa16cb3ceec36f219afd3b42cca6fce42f226d85232bdf42892c773dc676ec77f2f5cddf58df2a6eebf07fcacb94ad71b11882187afe5836cf0d466963df5f7b0bd7c178bf6f21da2bac336e16f67edc0b6f78b686dcaa10ce98422a8f2bfc9e26d58b3c2ef70cdbdb942ade23a54561685149f4b903610fa3ff425bb8181c3e74efc43cd586b11d207f5732b7b036e9af699a8abf4508fe129c454e1414c519d18091bbe8866317b75428503994580e4287c2522dfd52840fd2c07db9721b451f708494db45fe194d86aac6032a86c2df53519a5688c0e1b3194a15fade25b68d60701e2ed9fb736fbf3ac128388bcc2d9f4a45ce86746536fd855e61c2f91d)))))
(br 181
(br 106
(pk 9 25 0x6789b9c2ccd8b51d1b0dc696ea5c0935e25f09cac6fedbb8be8f04f58ee1bddddb0926830a4776fd7092e6079a79639f35db7385ff89dbd715936a80c3ad603db984e74366b2119b095567bcdaedd0b1da87088d6a3ed57eb5d5178efa586c562fddb73542214b9bc896b99fbee6452678300f22525b2eb50bf5beae8e4ca0767a94676a2210ea980fc4e6657359e6f6fe6df4134b9bcf41355e72ada859db0d9ce126da9a66544bf337e46b3f14d33d54ec791d668532a04c7e7d53a54370e818ac3c46e96288199af2253a8261d1b2d4bf3fc6da48bf149af4f9a0eb3642008d935db17e99bcb9dcddd8caa2594fe40414898694e5ddc0386b7f3cd9167d2ae3c1443aeed60ef9b729f4a38ea5c5f85c728ddb01a7a9521433a48f1bdf7cb79859e5e791eceb5c2eacd6470a1acd0a0933e5525bc722641cdd42d74479b0bf0b4c857d09e1366dd21b35a991f587795328f4ce7490afa1b53049dd9e8901cbe32a6c991e6504b3c67a11d82607f0acd838b25c13eb03995d2d71c83667e707685e747fe9d6759e9bf09fa5f6befc5)
(br 101
(pk 9 24 0x450f2dbc1c378bbddca9226dc4bb827fa1dd3076569c802f7d2765a5f0d40c365746e282ef9ea136ee58de7974c52a141ee7bc1665966c727d63374dd796f6de3c2bb4ca605ae282dd7931bbbf54239d042d2722914f2c6e7d76dbc67bdc4d4fc83b96f2dd04dbc7916663afd7e91a3a1c29e46339498a44e7d66db7168f7ac3cb13013ebbb6e03db272d0a3bee964ca767126dfa9c725a4e3ee6d423d971f40314feeba99ddb894bef8c72d456ed4d421b8e4f3d6ea06d7025bc6f2b3536e31ccfa9351580bb9af0d9b236f353e3836961d18efa3706fae3b95a4c35f512c53a63a6ba8c76f734964d5c63284db23eb7b198e31b1ddb6f0dac8c76f31ca8ea7276c4cdd71c6f4b1f5377e49874042e7725f6c81c96c324f7e129bf390d9376e06f8e736f8bcc66b0d5b724ce496fd66cd2a6e5011a5db17e1d7b80bac256fbe86fcb05eb23b6fc364d4b8defb0a3ba1d5)
(pk 9 29 0x178b508f4ca3e389178584cd9c564cc1c760b4d7705a7ab23b755bc0b4d4b3e8aa7a3707a9a04073b8e75c7480c9eee1f7b8d93326af3336774a195af9b6b1f450518b89508b5e617ace11b3f904d6cd5162647a6f50bac4d44c9947afa0dac8be0fa244487c589b54cc96bea1326a12c9e365a908be05ae2fe821fe8cfa6ffaddcd766fc8773d76c7f9ac4cb7ed7538746cfe4721bf4b196a0fbf43f616bb280bcc967d75edc1d76c633d6dcc483a5e01e685e3c6b7984c26a303938084cbf452b51b1dfc95709946ed1bf41f265644d390dcdf8995f2a86de587ac3b60d64961b1c80aabcc57d43726969cd3678f09976df41f148ee5a5f3a7084c598f1aff30747e617d31c6e53c422f14f59e827bbbddd6c22f6fc1b59499352f87e99b791e6b2f85e3e3ee6a731c84cc7f3791bd2c6f1fba46b03b72ab9285c72f717eb897d4ef21b10b3a1beb848b204d8e7ddf99b0731ca45aa259b652377027bf093752404ccc78b51faeb5c1f53049347784071df59d7b71cbf4f109b1fcc5)))
(br 84
(pk 0 0 0x0)
(br 106
(br 191
(pk 9 25 0x35c730acc2feaea8483456669ac658f2ae5ca11bd54257c6f3bda87702d5a3b8247e5c66f99918426bb9835d7267991ad402ee22533062149bf43f1291ea70b335fab517fafc8ef7849dc04740e9121f8f4cb54469f0ebf425cfbe14428bb8340d3e81d9a04b573c266512d4a5f176395aa31d877d629e991f49547e3365ca6b5f22a86a5c760457aae125c51334ab57e64ffe88c5a180c36f21fb5c1fafbddd79b679fd758edd4ebd6a154a8b462ceab4732bacedd5bacbed1c7d44a856a3dc203011cc78041cc2260dc361f809541d33108fa86e91e99c7583752acec13160b461199d1eb56fc988f77f23af21d56e27f41d7ef39561d29d7c2dba27a859e070a8ce1305f935a3dce46fd49badbd8c970f4a6891dd184e7cca13654ce09fb85b262695e433b81facab099d83bebc213a998b3ac67e71864ac52ee6b3dbb1e0551fce3b5a85d8487fb14970063d9b8ae92afb9be97a601c1da80458df9abaf1d94ff54e01558e8519312e1d8a27557e8bb6bb34265ae999167c7b0e835cd2e54eb8c07466155b3c7657bf40ced4da34385)
(pk 8 20 0x3b675016b81a5dcea6789bccd3a95604a62e97734546acbf2315884771dc24ab2a1eb18cbbe2715e3f24afb0a16d5cc5f7bf91ccdd1dcb818e81737e7fe82e2f8769bdc852bdcc6f166b4981c2b6682da6568de420ba5c1af766ddcc2f73deaf353ad18a7be9aac0fbe0e9a6c759ed4766291dcce13e4c4f3d66c7575754c96a1132de461dee244d748b27f087a57c284e8a9aed4df1bed4ab857348de2d773a5cd7db3a4cdf5fec5))
(pk 7 19 0x228e627574dd78a4d7fd17cadbb0a98c35713ea8216553fd1bcacea39af9548bfa7d2f17ff50b7af3c9dd8c5f29cd87bfe92c0bb6f175e27b762f0a8cc072e4bc57e84c44fa034dca5f6ec2f06730a88556f2c744284dd23910c536c5655d52aaf8a5d78b99b6b))))))))
(br 182
(br 166
(br 84
(br 91
(pk 8 21 0x45e69d2a4b6dcfa01ed55616f7482b3e01b7a30891d31bb53f702039e7eea74bbf5b4c66707db5ac15173ddb46b1f19c34f2538f9d8ee26911da7cde5227f999a5447e79edcca16cf73a28a79d7b8255e0ba99cd0b542239b4753d9e48205c881215f46dbaf6f1bd2c4e63ab3af13bf54d24af0894fcb76b6631daa824ea29d712a6fa8bf48c2c736d7b830f7a409d735ca4772bdaf9e14f3a29b7c88e7c7d453b21)
(br 101
(pk 6 24 0x29e5b10b366f6ca5981d4ef2cb299bcea807778f6bb3d2adf23e281bd5539123eacabfa75e2d53853f476da7ed3f9)
(br 110
(pk 5 13 0x29cea13e17baba5b3354cc2760fed1351bf4ded7)
(pk 9 30 0xa893e45543345834f8ce271f67bf5b58476cc81647cb0686e36659664cac2a887ef34567a31a3f485fbe027d08c187e162f3e80abafd4fba41b96496d953a7c7ad1d84241cd96e14aa16557d77089de6601e59835e63b3b9943750b3c7aa7616f80a66e9631a54e2bd54e6a7a88eccd258bb3eb7e9e0891b6a3c96cdb3247e7a9e694f808ed337eb7d84a455ebc45b2154781d4e26b6701f686ceee52114601162c9349c1baadd5c592d0ec07aec509a8a53e615f54ab4e29454cc429a8f74cd3edc6209354789d4ea12c91825e66374a2e111aba2d03ba404b4bb859af799350f6280f5391771b568f8d3b77513fd7807337766db76f21445d29998d4f453a9148429df37eb89661390b2cc8b36936ccc22cc0f16845995f8434bb9496c22cc8fc2dea794c459ef80f4e0d29676d4d8af4639ad8eb4f2ac34060780c8a9d3e4598a45e3e3f4bd7123e4a7113a999d10ee96dae07bc1842ee55ad6ba538a585bcdd1781e6132ad40781cf45b0bf32384e05a995ea38345a27478af46ab6faa2ba65982f6e14eba7c28e06ef3316c9663ffa3bbe9336f366078fd9fa737c452c092688e1195fa6b1b916a9a9d8489856692584074dbed74fad50afd3bc1))))
(br 134
(pk 5 25 0x7d3ec335e6cbe9a42c3f1af6ceea99b71b9d0acf55796668ced5ae9149bd2adf79)
(br 124
(pk 8 19 0x2fa5aa233a7dfa73b087e1361eba5dee6b8f4e9e77588a5cc1c2d1ab8a559879d377083f0209a9ed715bcb3743fc34c4b01b8984e240fd8c7707ebc75c5d118fc8ee425d12f4e5f11c7adc6154ccf2774f8f5d7b3c2a631f9791418db53a68f01abcf17867e73281d6a534697371fec575e593069c23834d65b0ba7d2e2672e8be95472833676ec1b9eb7bcd62b53c96cd8087e6103974078a75e422fe8ba8c3d2cf31a66e729)
(br 100
(pk 6 20 0xbcee125d6fa55d228b3d853e426bba8ef7133ba08ea694cf363070894446725b4409398ed84250b1108ca83229a59b0b1f05def81)
(br 57
(pk 7 20 0x1f413e3d9d00a5842b619d8c7d2f05efa4281136cc85e57a3f9ad23ecb8baaf539dd2a429e9afbd80d57a544c45e4859f00a5a5d9a10d7e42b5e6115e5d7582426a74babf53dbfd215e9a544bb3312d7c3e37b4fa6692cd912e78522974b6aaeb6f8257713467492d8f867093188410974b6a72680b5c218a45850b09838888892f29a4c7be83)
(pk 9 26 0x21a3a66254ab569787e1344a6e30987e0217fb983ce5f8504b2a01c28de281284e295a1f04be41af4da8b5c5d110ddd40942f1f55ecf2fc280dd43f14c695b89143484a5efa1ba543f04f9c569dc3ef2635c6a79143ae135e277ebeb3d821f62974757722ccc8b2adf15a1f792116aaa3ee175e0fb55d407f250714a80d55712c16ad6799d35e3eecbb814de14fbeb5de6953b974db330bbbe452b484043ef21f848eeeec60309138baeb75688ad0b3318eace6caa9e4d4265c666485113ba6bc8b8df43ed7a713ed70bb15331a39af1af8a9acf853196c42176e2177ac8b2a39c1ef90a7d26adc65c621aa452b4db4f09a895dc176284cfa4b2e31f8fa0abf40db4ba6c8989ae16cc2eee20a6cd2137da885e2536b5838aac56809354e121f00f9668d70f72ddce94533024d4262155c51338aeee4a7ea284d85b35587e4d093add5e54e1fe90ba0bbae097b95e134fae2462144a73be96db3175841b9a1e8bb0217c1ead3f7a4e722d1109cb2b14034f0f80e9cc601f267))))))
(br 171
(br 139
(pk 8 30 0x1138ec32fb45822ea9c3710ad51e1741b79cfd63da4c3f21458eb06d1398bdf452593c80cba21a642e1018669a2283688bdcfbe6798edfb714ab2a166c52449cd147c1f4ba8d4e19a4ea8c746d9a3de6fb1842e52cd50b17629215d7847337d38df03edc118dbf0e14978676155a785324e7651bdb3adda9e637588452936f175844f5c198582dbd260953638bb42ad442db9f45206c1097cfd3bf)
(br 157
(pk 7 17 0xea4cb442a4bda54688a34a4bf10512eca3b345465caca54bb473a089f56adf979a2de433354dd229db89a3ec21ee384cc504b7e7d07f6eea29bb98f85bc6f851bcee694b05ff8a1c4b11c546e423da9cc8859eba137e64d19d0a7d530b1304d9a494306ea3d5a80ca203f115b763b976378b0564aa8250ae906bc9a2865d)
(br 178
(pk 8 22 0xc72983f34d3c01f47a5ce938ab50a82549b364273b470417da293b85aa80f6134ad4a2cee39d5bc6f0a78b8bd261a729e49733bd31cf9ca5aa60e399bb56df10eb8e120a26f29071de22b46f773362a2e744c252b52f3366fe56096a8c92bfc42db56a09e152f5ab7e1f7be6d3436d4f10b1d51147c42d6ad72ec231d5bd8c44b8d1c58e6d4d45e26a510bbe5a2aba1ec5e2a54137b41192aba4654eaa8dc8e7b5bf4c1476b0f994cc1cf6d1585db48e66e473767332aa13f36398aad52c186db79ccecedf9af9b0a8ad6a1f87)
(pk 9 29 0x6f1ddd4d6dd8ee5db3501dcd0adf1b7d2533a8568b217910e9a444daa4286661f888473dd9ac7c75df99d358ade44d930f979e50cbcfadeceadbb0c962eb5cc66b8542ff76d058659d4a14414799234d496cdb0cbdbc04dbcfa53c350ab52fa71516b90c93353d86f2f295335d25cc69674c3dba9497ba6b83496c326ad54ebf30dba674bf52abf491ed4ce7e209885556a0fcbaa89cd9a675556adb842d73bb6efadf9cc24210a59dd76b3c45e7333b4f33adbfbb36536997295516edbdad54dba4b2b0e72ad76faa82442553d1ccf25e51cb3b5de66366a66863136f5537c7aaa6fa78474a534b2b695a8cc6f18d186e3789a14130905285466fc70ac5d7331cdb85a321119bda49304d399d09978def30b8df4f9c557d025dd1453ddcc7ebdbcebdb387db77519a2fd70629898bc42976dd9b43dad1))))
(br 176
(pk 9 27 0x492aa3eabac45e52dd45f934a9e2db7b90c53ebc4d6ad582a670b231d5947dfd27f6e4933a9976e49a9aad28a5aa094560ba48619a55e50a73eddbfb4f28552b09f53447d38f915b719c254cd2acf3e92c9aeb499848bf5be5229769083e8a49eb013e90d56855794a3cb854384aeb6f013a5fa6f17f682ae63eba9b47ac342978f1f4246ff22fef83d6f017ebcf38cebeb7c9a924b2fbddfa035475a584d690356216ade2554349987f5e4ebf7c52759f05d3e67769b5bc84431f4a40d10d5abcba4b8de9312e9d7c4f149d61f55da6d1994e3f0136f2819eda50d7b5f45f3e8aa6f13d28a76e783e85319f54a0f84aac7d22cf463e8b36aab9dd65c88e972acf8b807dadb90957dc198330674c8a5cde7d738bfb70fc5e02170e453e87c3321885542e16af154339f0a52c2e4557b7e18c9e1a4f87c522e88f284454222c010d154cf3ecd4be4b39b9d7487d275604f0da54aed10db5560d37eb3f599d751bf1f75aad9eaa85dbc78969f23fd0be95dad985a5db726d692144515cedb9a60b8f08cf94bfa33878aff4edcdb908ba7523c0f913)
(br 192
(pk 8 27 0x17de32eea1d65c1a55b75292c42550d17f5c5575069cceb97d9f9b45059499a430cc4bd5b53956a51d9e6741beae4d2a74529214953b2ec14b33355457c3709e5f162f89bb94e3a8937daa9a883f5c6e3eb5e557bad48d649316cf24f6e3eca8ea4b79b6e95678591e387e1ac7f145209aae12d705bc8f01bbed536e6f6ff0ba8ea26788fc869511314725754d0cc52c123eb00edffa6bef93332c28decd97c4edec3326a15bec2b53b9185bafced01)
(br 164
(pk 5 16 0xaaf3b59e2175b7dfa770318c858a99972217e8974f23fca1dbc0444af4fb666d29)
(br 106
(pk 9 28 0xde2fad419442a8e25aba8af877922ebb0c933784be582b10836683455e560aacccd5a80d7e9a5c7e8576a934b83086e22bfdd56666b98be691f8215f17dcc3f33496ce848e5fd304acde1665359dc080604ea5d96b1e6795e4b1bde09c5775abacca67e1550cee71eb084d8c1bddd8cb52fae27397e57c53ad9a4d498bf5433f9619d3306df39dbad70306aac2f28eb266ef146f936fd3c99933264245f33486ac2bc042b6a66da44da48ed9d176492135a9e0d01c7a5cbfe21b2c625ce7e3af540d852e3d26bdd67735687e1e9357707fd65594d80fc5bc52739f54e0d0378894c2ea3597f9a3ea66e6848dfe466d4f7d33446e60694a85d26f73b5de4d6421e89a5cbe6bc166376091216463380e4c9a0d1bcbe3f3a828b799bd2159ad48412887f47dc26744252428eede4c9ac972157f5cc2127381efc5da06aad9b259540a5c2169792bdfaa7031768f43)
(pk 9 35 0x16e38fbcd2e8a6147f5b3d4ed5c54be28b0c7ba89518f4b92c9a66467771dd158633bf59e9575b7eaa1464dbdbe4ce1455616fdbc751b99d0949b3c8c85e4a50d1d7a417e97f722b0ba9e37f2b3d86737ea15befa0bf6f9273bce6a299bc1b34d601da38be0c209ac427d3ce758412df1bd8ccdd7da22a1587b499e393426d9bf55431820afb7bdd8e3b04e5d1efd42c98cc8197d0a4d6ff28c7da6dd77d04ac70980f2bdaefd6cfa4739f11ab01d3c1d4c9aa492d86eecd4e6df9f526a767a54cd26badb709b7cd6d7018fed7e88a3ca41eaa8de3e9ddd4b8c999f52668d866688e283336aa09338a4aa55e74d4e69bfac2963965d68aab46f63a2e123c8f674247c3bb7507b0c12fd7592d2e150782956f9d7c28b5ceb3c2a17493347573144d64206e16ea46261d487a43aafaaf6e5af93361bb6e2053753250aabf1ecb3b990aca2e541e3a8bad4420c1a92ce82aa784ea63d98979b3d7d2475ce94d2f365341ee510bcf96478854826b18f5c06cd35f0f6f88d20b4de7573538b9d30a45409570e7e9765343)))))))
(br 224
(br 156
(br 181
(br 124
(pk 9 32 0x705f94f9a0d8f64f0c6f7978a217b32a729d5875dd6e31929d1e1646070fcab1b2e956b8c1c5e55a51d244c9af74a1d4a1b0cc3f538ba3729e5407a5f8cc5c753cc36906e19132c723552546a042f0c8e8951f56e361a985ff49944c98d1e67ac918baab0fe2aa08334e0be2b0c5fa8e755f06f64690f5aeb8b94bff10ba1b3dbb917ace7db85a16a767e10bacfa100f1cbe774a9926b2c331995eea50cd848c137506e3c59a1036a6f1c362663a347b09941b5b66cc7aa0d848c766cb6a5624e692f70eac5863b048bf3db7d5e39f5275ec216e97ea6b8d9cb4535f0412d92946aeb3181bd72e33326503a54d97885b0c56d38a75f332fd438b209b3c94a70d895840c86e9ce6f153d861987404dc94e538645faf94e1c76f1064bcc6073286f1c4c9506a078a8c16e7453186e479b00f5d17c7e025385cd7d41be4a5285ecb5cba016197dd29517b9c2fe9cca2f80bf5748baa54a8bc256c8b26417c53285b1b00e39af2cf9b085a3c3fdb9852a6ca36095dd66199d3cecd9cb5a9951ea12cd4f9)
(br 110
(pk 8 30 0xe779b643e6b0d8987e6bd6a8a79956e39af2686ed663b72bb964c7fd0382f89bbec84484d4e4e2c59a130cc79e6cf5ad6941397328163f9b31c86cf79e10cf137e8d51e4d3aa2bcd85d75d31c350137f33586d90710acc5eb8d77590d5d4acb315acdb644dc7461af1f0eb9c8d1427b70335aa992a2626586f16dc3fce8131b1d04d992e31e2cb0bab5c320e3aff98cc871a93f5d7ad77ce4aa7759b27723478586e86df7eb5c9a5d)
(br 96
(pk 7 20 0x31c1714071e4a63af84ed78bed9c538f32edd6a3e0c803b779e75860e2264bef1a9ce97c32077ea4c3b8a0203c3bc2162641c59917c6e1af1f7386e5fa714a6bdb91bf4bea703f58ee5d0bc4d37d49a0ca7038f97c6bf5d538e0f932c3aa07b1f2652ee552a9ec21933213dcaf30b5366d4aaa772f478eebea7e68aa53165f1f0dc7b1d)
(br 152
(pk 6 23 0x734bfbe1905e9b5217ea717865dc2fec4198dbc412a64a6933bc45f859af53bbaa45f864d452363abf2a752ac30d8389993572d85bdddd52f1178662eac64cc83b7)
(br 103
(pk 9 41 0xa92a771a714393baf31aa81af966121d17da58219c66064cea560d494f3d6404824181232128f94f3ca5fd6dd65562adaa0743939b713867af4d019962123e87574dc99a5b21a710ebaf2b5acc4b367bc69b962c9b76bd0e5b4b375ed66e4a07b362c80c87cd21d1f50cc05ee4ceb227bc536fd558ad6b37254d1fb64fd651c940cd345e1d1f0cb3d6486dba7132b659b609682c71d65566bc3f43b6e6575e5b66d37099ffa9e22754e86bc5b521ff4855a6e52a3710f7d4232aba038fc505b13e79676dc5aa10481c374d13304e61566c5696c3f0998f9e870dc0ea1448ab19c151fb718bfa921b085ff4b7c0c19c143887954492a26a10386fe62687e4c63d4935d2651956ca9f17e81db2df364bcd2c2930ddf432d54396cfaa56b31652f592a7d452c8a0b366081bb069995d27d17e07024504951ad2baf6782fe940e4ca5f325474ce254ce3f01dee45a65cd859863323219ba45e02d67c953493d97703af77ab319f4536e4a133596cd7994ce9a067774d0c9948917e0ea91f50fa8480e3b99c0bee5cf33a947e15169128732d4a5c0cd79f526099550badd20ff642cc18a13fe94bbe5d)
(pk 8 19 0x762e83ec61ba859edf3e8fa13e384d97c265174aa5f32a24e54325fdc975ba90ce1ff598e374ce7a638fbb98e2c1f174eec76fc522b3d843e165b7e98e7daa53ebcd89a63c99862a9c5d0103b9dbe1eae971349d4b0f994c9b9e7d07e2dbf52b14336f9654fd61639a268a7d4335761808fa5f8f619c263eb504cbb4cdfd9539948a2ddc6380bb8ee3b0385bf58f152a45df0a78e045f9643f0e87ea477e684ac5339749554e18b7b719e9))))))
(br 172
(br 96
(pk 6 20 0x5ca5c4f3492e0be4a691de996b8653a53b147b882ff4fd53f9cfd5f294eeb5dec6b3ed677038594e94b95ab3693549cd4f2fb95bc0d64c8ff8c78f1cdad94e1c8f78121d99)
(br 134
(pk 7 25 0x11d51384c890b0da7c35e3f528a070125eadfaa5219a4231e0fdfa1f1786d2616ebd4e1c23ce088f8c887d221e78e90ca1bf56c55d358b79842646c1039bc3761ad42c5e970ff9)
(br 92
(pk 6 20 0x48286a73e9726b0d471a464c321d0f944c88604771eef616176c4ab221d866a447a1867641d8c9385d33613196f65b72ac5568f45cf10cdd8ca296f7c5efd)
(br 124
(pk 7 30 0x5b279b7286ddd6a6b17d33296db21e8380f1e16a300dbbd38a59166194701ecf1db5e47d8895ab3580a859aabf2cac4ce03f58d1c77843b1f83b1358b0ea864f158b0d9ab36e9499747b2c57232b3ceee7f249bc87e3d4bad50e8f7397d54b673728bd635249b7f336a5fd)
(pk 9 33 0x93a609916128e691ece98ad3a5d0db3c5aebc77932c8ad0dce91f16b3f4e6524c4c87165393b6453dffd1ce3cebc229964d7cfd52d59b5391aaa3d9ec26bc5691432970c9a679563990e2da659049a45d3a46d1e86eefd1aec4ab1728644a69a1d9150d1e5ca9d5447ac8afdc2c323cf667228d21dfa52c2eb597d1ea7aaa1811721f738249619c761f8b2e0e58bba86afd2ea787cd2c337c6c9a320129a175af2ed4a5c97d716185df12592f62fd43e26526462b44d235239c6cd66538941b168aa123fccc647f3854d899836acd4c1468679b0ad6a49be48a5e0454ceecf2cbf578d385d931de2a1915347727c366775b0bc84cec118a56859bffa24e2d89264d1f17836759b377f216ab0ba134bb0d56930711785c5588b922e904c7c4a19fe50d1e339641c4f14d58aac3e4f95a2353c94637485b1b04f92689a6758aac4dfd5083f2621a4d1a9dd60ed2a670fc522ad412aaa7df0f459d2f29f0ce8d4e0747aac2dfb9e3f)))))
(br 157
(pk 9 25 0x45caa56ed9e0d4c334b853062a5d16e71168d6de018aa9811dd25a43791b1196a4147eb156789edd34d580c047d34f5e072d4596e1cebc209cd6a07fa638cef16780d955286328cef2be018ce776922f48ba6b02fcd294aea9f0899f7903c433cbc58eeece8bcea3a8326d3b3c4ff9255dcf34a2f031e8b43f0d88667198d219baf4fa9c8be65c55d3359990a8bd62656c96d0e7d4b8183886626913abcd4899d7a9a5dca4f9d44d6a2f359bd9ea917433aa219d20a8cb6e54da85d43396654387e0db78264437ab2dbac5e1654a9fc81b4b0b750e74d4a9c55d78913cb66b219d5d6067d132f314aaa509f3ffb84871eb94c1312e642fdccb394cd26edce48cb421f854266745d85493cad655539c406230e1ae9ad4d209c3f99703bc490e2f2790ea7bafd5281f8bf3126e538b04324b8646310444c4a711ac4f1c4da10ee26a117e9f367f211268ce2531c583779751d52e19f343d4fa543272839d4c7a104c55f3742744cc7a9298c9820d54b52f8bfd216130dd527a09fe86e3c79fa7431f)
(br 160
(pk 9 26 0x92728a8482b4a0643d35f1d6dd49438557d52db97321045dd74ca7d14a29f082b52df49aff2b660555385cce5650b47dcce6c1eb3613a654a199524eccf160184fe6077584b75cc8bb5294c410c81f5f236dcb9954841ae994c2767d39ef63374c2c9e174dffaf715232f729c392ebe16a1a9ccc847666cda443cdb7ccbceb5018afb92a7525ba27b0c024bbed32f9cb9b25fcc2c3dcf0f47e690b546734d08243225ac983e54f327611f71f44c65e75385f338990c90cba1d80f28ec2e689ef15887ec334a9dbea986176b5064a5295347cd3862d70f9a29dac399cde4b394a619c7c06cb86d3a51c9619ca6ce6eee28d78b30d4c9905d6f022ab4a1dcd36ccae53c4eed256a9325a19821351d313cde3122ae75394c2a2e96b66176a82aca59c156daf82aa62630cce06657341f033e936d5bdb763781f777)
(br 169
(br 118
(pk 8 29 0x26ba5fafeb5488648cd6157896f66302ce94cec17e89d7574903333a48bcc61378f4c1126dd5527eaaa757e81c4e192681afeab126e3d38a59f318fa9955209237b838ca88c4d90cbee90c8fc03915084ae90ca9a5c3f54f9619c6cd9f9087ca24c662246e90cbc9d45f8613ca72419540725671d7dc43dd854277eb66e9539e2ea0713c2a4fd50c88af886c30c8bcbb15f864ce936e353952ca6db76a10a89e23b660752b5ac8cd32aa81c47e1974954db1c58a76dd9b79c71ea7cf25fa531ba55213bc8b22c090ca31649b749954e2cef60249d574773548986c71f8aa4693caf2a152b360773273630cd99c0d1b7b6385a9cc6ee9a14f1d645e222ff35fa63550b756bc6352bf5bd854a5072bb4cd619c5)
(pk 8 17 0x13c0dcd792e5b700a192c27b5bf46b5b05ec36f2e4874e19c9b9a630cf3e32ba80e5aa129baf3aa6877d9919bfac1675aa9aae82554eaa179304b6deb14997493a946755bf3ca8930c24ebd35abea7897305e094d72609cdcbcd508ceb228e73417ca64aa7111475b52952d5ca9b10bff17d1537619dca89a6d9a84ca16711cb9aa4e81c3a835897cf1a6ddb3ab625ec7c48890cd54eca7e43beb157b96e4378cc2ca77922f713bac75aa31dd5e2588ef95f4160b22be758ed0c35be935e4bb8460a24cdad98d4a179d54a636ae1d97584c21298cea2e8b6f85ec2771ab99c332fa954ccda98b3d7ec5))
(br 166
(pk 8 26 0x2aaa5e59d53d6dae5f2f7ad85b362fda092ed603b999ba7bcb3a2a4b16db6553b378674ece6d6692fb9911cdb758102ad7b70d6a3a18105e62a6d9adb71d8090f94736754ff77346b614b9782189b5b94db7b98e0d389eece8f9576e339ba5f1af3d1879f9432684d8fbdc5edb8673250b67416de219d93881c221b1cdd1f53dee59d2d957dcdb79735b71d8bf69dd8be27e18ef947a2d682625cc809848b5deedf36c594b07f0c099df389c775ee2f3df3a6ae2ef3ce637e6c1f791609b36ee0df87dcf723ad85f86e79420b9c05862f25b9a6f36c4f2daf8dd0bf25b73464a0fc5548ba7d014310c238a264af755236dc2c3e1db5e690431e38bb4e136ea0e98059b618ce8acf30d339bc9ca2f6edeede2f89987be6d8de761ffd)
(pk 9 34 0xaa2e96de4abae011990c758a19dbc46e9454fa94db1db05cef39e175861c79268cc7cd7df0d53ef3498ef71dd8bf3f5caa74a21a5820e19bb532888c8979b0c4dec8b383938f5e07ddf364fa854f5487d4c8722d04b2f3c229883bdb3c59c5fd50416242387bccd90ce5a6c352b7b7993cf72238300d0e4826654c26d63d5e95bbb11fbbb5881dca66cbf79b3cb20f783ec4818a827c39ca264389ea63f241f55155674a81d26dfe53780b7b39699e8672c4274dfbce07cdeeabc41f2f66c962fc6244f7602d045cb583e0db20987c450c92deddcb0c13e7b848d8909ac58622dfa66f967e707be5c66f4107c417e9642615055ad9450972c2199990a8081e1c7a61e5359844f0ac907bc54d3e753d38819896d81517bff6940e52b97af29648865b904d95ba0aa9bf6a94e5c4323057f4771358eec92f33414d06036ec638990c0ceaf21b8931322542c6ea6c5e3da66646e4ca156d89aa737aaaa70adaf8e5328de01e22ca435b29c662719b4d1f1dcb27a0f81ccd89eca19a1cb2a11eb0b48c24f0fb594c4c65fd29c6b03bad50262a37e163bf554d79ebe3b7b8b)))))))
(br 166
(br 84
(br 152
(pk 8 24 0x216136af8af9713c2d6533d1813f75b1ef4c8f662b09eccd49562b5c7366d070bdb7f4c24485162f88769996cd3eab257084ea47a07329a495a7739af0486f54215579752a85bb8a752ab7d0ecabca17e6d6b25ec673b97c434c279588e538ed94a7b3153b708abee8925f042fc7b2f89ef741e239ee5e0f78ad4fdd2ad1813aa0e3354f729ac5fad8368a771660bcb97f42fcca2bcdb7876da5f66c0efd6cc2c3735e2b1b54cd627a0f28aa54f332e511cd5d84567d66d2ede6910bb9)
(br 160
(pk 8 24 0xa97d4c26b4810dce6e1571318a266e9eb521866c2b07680dbc075f884aa39739eecd8bb2ce195214be5f9829626b9ccbbe4bae20aa3c19cdb45109d4d555662799901e83c7673176afcd34f01abf2fc2103668436acd90c7cced388cde9f11d66a82c83aa2a16abc6709feae133973629b32b7c066654f6ddbea6500f299d19a0d4e9a3afcd9766df717f9e33639d506f76d6e313c5d8052ce5436fa8ecca2fd126d47b956acda99471f19f55b56a01d55972bdc5f8904ca57908ca4439ed14e55ee976e34f89888bf32f38b8bdcb8e9d25ed1e53cb999054bb77bd5660653f359515664777bcc4967095351ef1ec8626b356323c0d03cf01ecd408bf5f254db8a92bce73ed06ff533b1edf53292bb8caf17e00d3d3486fa1767317ecd90d7185a9)
(br 184
(pk 8 29 0x15f559edf3a420cabe8fa536f725398bf332cdb7b1c9ab8afa48f3cc82466cee4a395accc2ae19559329ce2a254ed5055f994cef5e2fd6bb4c2f75f0ef718aa77b3524ad598cae7537e84e283abb36da3d335535f82411d4cab360d55982416675aa3e13e265b66e55ce7522336a7b6d7ed267824b50311b7c4f6f66ae86f7378ec2ada22c1039af15257ce1c848db2cc8c76a61d8698c3b070b13953a8fa131b952af07d6b3ea3829899d8a6c39eda862ddad49ce476ca281c592f8fb3667fe9fbbe5a912bfc914ce8f9bc7515e0e2c9f2d3eb9de59ea60ddd295114fa2bc8ce7bd31377)
(br 180
(pk 8 25 0x53cdd1d47799ed332fd395fb1e03ce215e6da4f7a9374bcde29fb6992b6a54b5956611c556a652bdd4d80fba0d020edf72a7362b055a40f00780fcc73692a8b53da2892b1e01edfd29b6c076a83ce50d9662f9ccdbca6d2f0315a182c6f17754a979432e3ee2fa3ff543844303d94f5fa93bed9532bf46eede7374acaf0ada439090adce473946269886962ec56153481aabf4e68f2bc471311bf41c4d35e2c031319d84962b2bc47068bb66c95f7219a50a653dcf37b3b4cd609f3999348ade6c2650b176850391236cd6ee36fb49ca93cf9ea95553be72fe8a7ede6409d3728bb7eb7c8e192b9582f576f9dccae70d4d2e64c2dbf70bbb53b)
(br 192
(pk 9 28 0x3665c8c0b32fd4e0d9ea50fca7cbe09a3dd7a666747c8d844edf3297dca6d15039ee1bfb9a0f72ed0bfdd8e6155782bba377cf7c6765f413757ea8d6a6430339b765f60da90793c6d732585daffe8abb4be6b09887bb9f1ef3dcf36e89e5da0a0f732279b636cbf4c271048c75160737ff4cd29da827c1ed67be791c97675e48ea49bb4d209dca9e176ceb570bb664c830789b332a48e0901bcae413d23d6afd233322d3285e0952ce8822d97d6a6b530b0fd0af2107084f21b342fb6c29b5e62b5e6417704f2e6ed9ddab536b5b08078e44c396690c7cb508e133e3c5aaa6b138be979f36cf26644f437e92e8fb88ca13da4b8ab2a3e2fc9aa10396e66162dbbd386bdb4b607aa9dd52ebc65c821316b084153728e451e9c966fe5f752d406b64787d4d6abe13db63afe90c5322f29f231326c6b3765f5b17e4b13c5fdd25c8e0ab765f13dba6aec2668bf3b8312ff43abb6eea034bc1edec49cab5550b3b8fa8655da7ab8193caaa7be21e7957f4ecf75c584767bed13c43578bb1367bb321779d14f6a9ccca3d554f682be53150d)
(pk 8 25 0xb61300f67aabf5be8554b4e9b7dd9a83c7d559a15078bfe904da85176b89ddeea382fc85a74566cb9b415669d447553b0eea392e76a7b51b59a3e67e6c2d025a75b485a766b37845b691e7ca6fe6cb3b6b761dc1e11f09a4b507bd47369446f7b5ac3bb94bf1304f77dc85b238b50fb34c6b8b322f7b6cb38bb19b2e28a0f66c4d84de1349edb5ce156faaccd782586540e652a704269f34933774299b1f217f41a87dd45b2247918db53544d81384a7973947fcce501dd5ce8f255539e5532889af47ba9b2e36fa86ecfa74529e14eedee625fdc8559e6b3cf09ee59908eb3a71319a45adaef78f6be61428acd5d332312086e2e36bc23153edf0e4cadc61613112341e1bd51aba176e39d997d348be3e098495661328e697743))))))
(br 102
(br 124
(pk 8 23 0x4faad9e67e6c4f33f6964eb84b6177dd42e703b681dacc2ae9136ec8932a661059b2540e5a36d37b9acca76ee01c7e5919d423901be9d5185e2cafaacb76a039ca7d953ab3c5f1e6187ee97b84cfa4ae166c72eb6ce162fbdc8fe701cbc6fe0c3aab850061b0ee183aadce44069f4ab3ff404e59cab66166bc3f6082c6ce9b7673ae1d99c2125f4bcb097b5862fcd78d8261b60848273e0be260de12ced3cb17c959b12cf941dcdfe83b12cbf9)
(pk 9 24 0xb48d3582e757e26ca99c33f480c1c0185bab81283d9974c6a16b8bc86212ca7c0e1779c47907ac853681dd5f7cda2c4d6cc9f33f937c8574b3caf2cbc9fbce75c78137ca6c851f805fa2c853b3f44a73b3dcada2d0b10b20b048917bbb284a99d1e169a6901eeaee7226090aeb4cdd216cf7254d04be708cc8185d117912ba87212b08f8b0f8411da5d5d16b951e433a70847d39eda2b5e495338e51d8bc376ce540fd60ffe83ab81df19f4c079d17bc87cfde78510c761f0bf7cea3f1d0ba031d32858d9c7dce338673d6d609ce2eb7c87fa3ae130a58fd66c0a666fe0673b6785b88450ac1610896daefd4a886ba42a9858d45af3215fad74a8ce3f27c7d9e0ebb9aeea260ed5e26e6c3b3d5587b2a3ac4d0c4dafc5a9f394b506cfa3ddc77210d3fbbe72bf584af4655935eae03d0a44ea1af3a2f1b536143757eab113b9d77d))
(br 93
(br 96
(pk 7 22 0xa92ba3f52d9cde2e86e37d523fac6ced788496e703f6ce162ea7c05dc5935e4cc594f8b5bddd85d6a93ea3782f0f982cd9c262ea7db7610f9d5c5a86dbc37167adb37e9a45d8769cdb8586e1b35fe477610b1da9fa43ab93ede0dedceed9548374d7d08e0d79176a90f9672d8bf61a9c16592100a665ea7843d2be54a9d33d7)
(pk 9 29 0x6723008d84dd3526108636f317b644c8d6a37c789ecd81fc8374e04fcfe8257984873be3784d2aab2181ba4d23b610fc7aa76f8dc7d21ba5bec21f8f54fd601998594eee04a361de78b45d818854f5244a7cd7ba4120773b7c798ff30de548feb07edf517eab0353b3dbc2c328fc461513ce64496c376f1590c5fa7c5d93e0c998e84c75710bb855a66936c5f95e86a70dc670bba9392bb9d2de0a74eaefa3b9bc108973c279d94ed79563704a33be9330d8a7403fa162edae7d4329f50cedf219443f39cca10ed1f4cee54fca8999f569099afe4e40fc74548d8ec8695020fc6ece95e97394bf10e9cbe37f34d99c8eae0fcbb348ac1feba5974a70246c7c6bce54b853aa72d92c5629c4a33831761d6b97d4f72517803ba4b728ec5d9b7cf66c2ef5c7e61f3a903858a92f35e038366c2d4e3e0ff91b7abbe177acebc3f7707c24339448f6b85b3dcdfd4d))
(br 174
(pk 9 30 0x1f5ddb47d85258c944d9a404f905e26ee3a0ec7166e9c4d92dcd32ae269176aa5f53f9c2f2b41f79e15af1c485fb704fc291be97fea53819447da91b3866ee37d259a4ee3f3f43a048534d585b04b525e771454f19cdd021762b3bfea4b2faac0e546ce3e1af0fc56da6b25b369f1e96db8c1f8e8b456c28ceeb6f87c7d3cb1da912e9c12848d8d995e3b1b19c4da9c7d77559a552972f8bfe94cc60a24065491e0f7b082971d9a53ecd9caaf552f92c6ce25112aada2b5fa2ec6c6534f485f4f0a1b3a247c1f9132a14e5e449cc5faacc5def632cbb36129a7c87d41fd482fdb2a2b44e9a6663afc87d522f55a662ef208cd15b6ad9579cdf093914704c2b393571791d4bf41bda548e92b84be690f8022db346caf348bf144ee5f17f92137472e93ea9d2a55acd8055ef769b2fa5cd22fd563d031b87389402657d3af1bb7d2e5f74ca8ce2b54ef214d9bde2fc7301108cee9129f4460c3a5fa90fa1d6174ca97dcd17e6979df5056a3b0999558eae2b4377492c5fbca9c67099443915b36df0dd4f348845d8bf2bc07ac2d4f99e1d095f5dc7d01347bc7753b52fd6f9dc551d3b2f806ade5a5cd23f29c580eeea5c5da595e5f348ac5f8e25504727d558186f0a5d)
(br 184
(pk 8 28 0x731c8d2fdf25ff2c097cb7d04aa91c97cafe9608651b97d52aaea7963e61afc1c9d9ce12f962eb046774ca9dc09955ee2fd9b6f6bbf70cee6791d5f8ecaf1c8bfe7348264e3b88b3432bf79d712df6114f5c4975f43b81e90710315a74f90a2671fab5099fb540b3c2eb2e8ad179d272f2f711558194d9b5e5ce395581bdc444a11009d874c2ccb6b92b5de607175b203bf6aaa0986bf74bc85eee3b837501ba47c246ce2f53d5629b4a87dd2668ba14e8ce02a9008d84b33)
(br 57
(pk 8 24 0x429f41a02e70dde4bd332173c7dc319d9b2d9dc36012e9905b4d98515a0e242b5ef22e9ee670d8363eaba9267d23b8ba1225cbc1283749f467175fa3a3ea5c5f97de552c3014cc2566c392b0db790a5503a15fafadf612565dd23e8dc7d1fa6642aa5861d610fcca4b6f8b72e5d2bc7d7779018f8af0b41b08bc3f0eb7c035255cb8132a3472bde4d62f0eb66cf2da54ee1f1280ff535cc5b0e857c28ba7b81ed2ac799b971dd6de4fd1d0fb9a66d210afd6f2bcd2a7be92a670945f92d5fb7cee0bf6bed7e8bbf24281b5c25257c8baaba90f956428e8bf031b07e2eccc2f156a3cca5781c12ce2cdc28a233b7dfa0feac5fd74da7)
(br 92
(pk 8 26 0xdbe1f70bd9a279943ade5a8395dda6df9a2eba45d8a6c29b339b41b566df6477cd86b74e14fae20766d564d13dce1d6c8a6cd22ec5fd3c07270e602de36feec25e3b679345d17629b13d50db979a45f8bbabae05fcedffa1ac0cd7b3a6643ada5e29b0bff5b22fd9b348bb7344eab17467eb1af0126b60f2a3dd2dee7026a8ebfa74b34af3ddceee72ae3548a75c6d96180f28e3eb0a2165c05d6b53b8a746929b36eb88568eab5a9476ba5c373aa55522566c671bcbadef3acea36df)
(pk 9 29 0x180e664b34babf5cc04a76b87fcdbe4cdaeee08babf54f4a9a5ae128d8decd6794e378117fe4aa77508f426cf6f92d2a772f2664753bb69cfb7799659e5c6598ee5a0d9d65d70b7806664bef2ea3e3ba9bddb70f81bf4536c382738e56acd19a56889113ab5c5a3a8dc75653cacb3daf089dc6f99811bd917e81d8616614487db8d54a7f22bdb8ca71b837751bff51bc252a04dbfc94f42df21409c8a6eaee53f3a9e772a645b39bdae539eb7186e13e417515813cedf51478535edb8ad0ee3e851280a5666def08b0d0aa704f855599825eb6f96c03d852adf1d8107cdfdbeb52d9991d8bf5c67767bca69783e6f1c99c953cb5dbcba39f48de175deac0f9332824b4ab9b7d9e8e21299adbbc8a72c9948f04e5db42c56c353c7dce2edb37596cea9a428dcee04b7bc8de76cf6f978365d33ff4fd338e90a0facb20b643a65098e5ae095d5e47752791aeeeea134f8a6c4e4f99c6ce3ea6561098a6d9efd55a54b355423ba6ba40175390bbbe79db83a3e3f))))))))
(br 171
(br 172
(br 174
(pk 8 23 0x24d4c4c44daddc28718e3d6aab527d349f5fab513c96da21439a4afe673517d26a786cd2e777253b344d818f212ee36c9ba4ad3c5ab94d0a252a43f258ad60a15e5181237d2d9a1f827fa1714a50d4f139c4be47a5286bbdee53995d3bd32ae6c3bd35794cc4bc8fceb3ed09e708b9133cff12bdce46ef7a4cfaab33cf9d48a74ad385032e8a6f11342b0ad5beaa069987fbf)
(pk 9 36 0x26819c7e5d4289b14360b592bc461279df91e27622ff38b975548668bdbdd8889ace6b5233a86d5384732c9f4ee1b53aa456469988b3a399750a75aa3285db539858264ca66e75389b526fe5974834af3ac990e6fe28f4f0f6cd164acd20adbfb9b4d8cddb9173a6ddbf6faaa14ee4e6a92f0a3849bfb6ede5aabc18261ecbe674d5e1ce5732bc1a2f1cf99b106f9c6fa930baeec4b054bb15a84af1ab9d4de2f24f6e0c751477937b6bdf95ae717586a93c9d5842d0ac31755293a76ee989addf97320d5313c6e5a09a5e2a13ab7404c5264773d30f0ad59d51ce6df4299d179cc6fa7a58efa6c69aa1bd2de2cd5a6c1339ee8cc53f76a434d3c439b08b86ab4a736b37e129bc18636b0e74c19ec4b0bd0fe7cc4d11aa81895d21faa48afaf132edc52b12d368e2372b1789cdd2aa0d258f71fb4112070df98aa6593e9cd9e438b73ad4a53ab3d9b03499f5bc0b75aa45dffd))
(br 139
(pk 7 26 0x3e85d42b3ce66cdd40d5d6a98e093ee090ccd06031353b7c50ba92ccd6f97b9cc71754e5c934bfae30908bac3e93c77e6384c5d10f91be4d8ac70349b3c2d54663c4bdcc7154ec70a75152aa1d753b94cc855b57cd9d30fc2133f69748a56f102714180cfce7a287e5e09b9f056a73a2c7813f22c219303f2e98df45cefc8aea7385d56f)
(br 157
(pk 7 26 0x6f2f89b5ab7628fccb4d8589ed055f94b0e2fca7b136ef64ba581dba63bc57225d372815925d85db99288e6768550bbf1bd52cd156a4896ccd24d61159642f39b6e44220e16771bd0bbf09a4628956f2e8ee26453ccfac653f58884cb7914242fea08a39787d46e5753407db933a943ba853e3b64262ed49dcb3418fa11735308bcb7e09259f65d4a69175d20d43)
(br 169
(pk 8 18 0xdb39984b917edb8512b6df5708b1cbde772df9f5345ce098e6d9bd24864d86fa7cc86f75771947315558e9a24cadb7a931c44d49976b082b39d48be9c78a31798cdedaeedf98459caa56dcca1506a9366dcc279782f08506a085f9bfc48adabeea049ab856450c1ba475112179dcaa912b6fd4c11a93ae1088b08aa9abac9ddb484e9166a582ebd50436153b858cedf9bc862ef904d9b6eec26aeb130b65b6a4af2e41654ae7c84484de33)
(br 181
(br 137
(pk 7 24 0x35d86691081a9c361b9bbb7a96fc7b17d2d426ef3b0d4ec16f1757aaea1d40f0ce5664d6b838072fd1239cbf2249aa7771ccba0fd2e2f2b1bc962c6130cbd42db92c336823b9752ec76f2696472d78a39e2c287b6bb3644a9d86f2d2e5f1532e5e16f1683e421431bd4f3347b1c866e754bc8ad2e730d61cd7df)
(br 167
(pk 7 16 0xb39086ede06b0edd4bd4bad0adf35f0aa8eb4f1bd4f0625c1e826f069742abf36cb39a5bb0d59b01d8a3de0d7333a30baedce6771596261db98e56de17f9b34106668562cc3334ebc2ceb7e2978698a4295baf6754f7589b848932b7d555233)
(br 73
(pk 5 18 0x341160e03282a9574166448f5b704bcb2a4bac27573badbe97)
(br 101
(pk 5 13 0x636f50abae96b360b3c59d53a09f5e0b335d64ea21)
(br 247
(pk 7 24 0x36e8dd6689e92dd90ca6336b4ba1ccf2f00f75ae876f6279afbbd04dd66db3be43b7bbbacd2198de7244b413e8b3c2b7c67e6dbb52674ba11c5062337267e12a45fbb0683dd7a6378bd4dae19b5d28f106a91675f082d775374845d5de2ee8531cbc4ba71dd4c852e83218eefa2689aee6bc661eb3f08b)
(pk 9 33 0x6f10a7a7d18f3ceef2db1f685d78580f4101a30598776d942260d3a92ade2fc56f2dbaa6ba0672e966820d4675497589cd275cc1df06a2086681d089eaa774cf786ad6c74291210435678df26a9131bf6454898bf6c86fe217eec13a111d56fb7e37aa5f45f3765eb23797da46f219a5e5d7b7f4cd93b8b3c8bce6eb536ddbeaa55535086c73520bd96fcfa9a1dd1418bd7576fd261b3786f3309aab7a417a1f0c6f5f6775ca94511979cc0cdea6dfe11dc87198120c86379789b333a5127a548ef2627b7e062b0390c77f2dd42b4119e268535ec71699b7dd667f48de8553c3539a9badbe4335df6ad39522792633539a4504a7f20b438bfe90bf1b88d12c26baf9ccd7a6227ac4ddf1f55217b2eae0e2b45535082ccd7b3de285611eb4175b799edb85912159afa9badbec20f042b018ac5fb651bcbcb4390d9d2e8d266ac4dfd9b6190c340d5d60ceb2b0aeabc50e2f97e4b6bb6ef223a91bc7e0f6ded2eb4a21))))))
(pk 7 20 0xe517bd5c7b058a8db0a8336e5d8decd46a0821a219525e6a9b06c2168cddd514fc29c586a5f124aab76f12b02a0c3f1bf76d26dc0c5f9724b471538bb78aa58e4d3abc8ac8e6740d566c334cb8936f0baa9c226cee8a63d71ca218353ddca3de0d6db0c5db7e21b6e4226789525d80e9e6190db7a5c25481cb85da9e5e25ec0c541048e34e82032b5511efd3))))))
(br 116
(br 181
(br 137
(pk 8 23 0x17fa4e5af86c4f3fc8732e99a4c17c909109f4ea2feb804740c44934263310e0f31d18264f7b8fa0cbde79a3a34b80f0b5123d49b64eb9b006598ec432d0ecf5bed73cc7a6675e711e890ce1ca70be8931e9ea726b9936e0e54363d5d1e6d2417e4d2e88d849b8fe4133b6ca4dee66c19afa4cb84d5f2d135b70da6756751647ad953b7c86ebd3379e72703f4600fc75936efa2fe7bdc596f0279cdef37cf47663ec84c97931375d4e0be4cac972e98e3e049f486364cc362b2300f73750660602f77290d8fe5d5)
(br 152
(pk 7 16 0x6c66f7138715a32cb87a5a2fc1209f3926f7cf2baf2cf328bf26b0af88929e17345f9bc9a5e1125f9b33ca6393aa245d3e935568cc7224932697d50bd55ce094393456833a83330a78e6dcb98c4f1d8a6561584d1228c399a552fc13f266c579ee906f9f99)
(br 183
(pk 5 21 0xce49cd2ab8875566f6e81a5dcb1e1f1691e26e95a9189dcef7)
(br 77
(pk 9 33 0x14275c231f0a669337abf268ec660cc4e5a2fa48bf0685ec9307978891b298662d0d935b725e0f748a85fa60c5f14384fa393ad3749bdadce13e78a7af8e4a9a5741c45e44b05b8d7c3b4f95429af791c99a7331d0ceaa1a67d34736fd78282cfa7b72d974a314c9cbeab10b0c272fb7bc56f149796730bd0dce152784a93b6e4d6ca31da486cfa6f53ba5e5a4c72ebc5f3a8359ef2d25266f74855a08f436d7f7b2da50dba66172d2e27fb8a72e2cebe4d0824be82cf8f18e8c33a66650bf3a8a78081afb64a4b10e3b64fa8dee932733faf31c55ce613d29c7ee8720dcaf81a46199f5d289a63b4995dd93471eb9cdecf53b758c5f14f5f00edc19999062f0e88431894330e26ddaf15a17e55128cdd8be2fc7970e4a67a79af0f8bc56b6e3f6111b289a5a1673194e668c3e43168ad41e8f27a9c235f17e43156a69c92fee197b087336de5e4c31ccc6c19a3c3f6dcf5ce218d1d1be9b700db295db84167b0bdcca4ac9e3a9c675cd4d4f178bf619f4adbc1c831be4caed3dca498713e90c3fe5d5)
(pk 8 25 0x90e92add09f498e1a2fc76c10311b28bd34025d31c134e6391ba5563b57e3ea63335bf3c850fce4e9318254299cb817d385f95328c65f8f9e2fd2e049db67c92a0cd2a468ff2974492fb70747c31f9d9b37aac766ef4e789edec896dde5ad4ab2e2fdee0636048be4cc2d975034f4cad9491380b748926a9e731da5c2d75db9b28c1e835e26539ede54f7232b24f7c2bf2cf7cf16ad62155874cd7b8d8ea09947dbf392f1efa0117c66298e7c874025d16873d2931081b579e47ccc6df322f97e278bd54fa2fb1dca7d10866396dc5e27a337525cae768267a66e712c6ccae655668e2e51d17e6c49ba5cee653886aa566f3d562fd6aaa211789e761c8099941edb8c945edf7289c8dd2e766d26ab9743)))))
(br 201
(pk 9 31 0xc29737934ca1511cd80ec5bd9d4c304957363e0a8cc6e969bde10d3744c43278338701154dbcb809b6f711ceaded645932ecd0e550fa7dd2db8ca936f17465d9c92a9121fc210ea8e81fa74210c3b547e27ea8893c97328cece80885bda1c4750b7c3afa32a4f362c986999ca86cdcb933dec75c202f2df43938332c9f706d40cca749d51197536f6df2a8e855b5e5630750c1cfb812490863b553108f83331e5d240486f249216bbcc9cd65ac39a384dba27b3cac4cc5eb2a82104d990ac43f0cc05e59b5785a66eaf38975384cfa2ecbb943ee9739d4ad5662ecb957ea528e0cc2895c395edec28243728bb6b9201a195e0d0abd5d4a2393d9e137ba6e8e8d6394e5076b2ef313c1fefaaeae7d6792e1ab137d5033436ecd6a7854159a183728bba6551ca9818f07455596e8350ecd84c7d1843236cc96338a6e542a2fdb8d33047b77be109a68fbfaba4724b94f1e4a944a7cdbdc3db52bc6c6f095b7218bf268a2ca0aa3e14c24bb750c4f5881bdc4e2864d7b9ecaf17e6510e38cf378b5e5b7dae2ed6221116ec89cd9f50e61aa0627b9c2661f700eab9e5c141970ac7b472d52e439310c74156199a871095e1d2d5471fab)
(br 191
(pk 9 32 0x8608a694e9f13c9513436dd7c4bafa98319b0eb77cc2639531f01bc4b74054dae3ccbcc643531d6f95ecf528411089fbd82a1f6d9e611873aaa80994d60fe6e48ec1543a6be664d5c5dbc486a0f037096761818bf52b992f788e539725e492fce2cef3aa530052c57365525d0f7b3364f3363b6517cb23e218e85fc30f5655184dfe542b1d4ca06ab8534122fd7c591f01a1fb8330bf1991772ea578918c5ef12c33134c21f724f6e7bba85df9755bd85e7d0afdc884339225eab9925a1ba41fa1249bd7c44f9186c21f55cb92ebe4330f925fdc9dbe03f5564eaa619b6ee9225568c920ce5d4c2f4cc7cdb3355fbdc863f06617c93b018665f3593c4623752f89edbbcb74bcabcc259c8dcd0a87457594bc8844e187118880d7f376a35a1c15daaf8544bac9123d1f1acbe279241f99e7ba799547c4c0653d51d678cd7cccd11534392c3b56374bc330be9a1c41020a6818f)
(pk 7 24 0x10ea64f936a0d09f9b0bfcb0b36ac6438996be24e3ae15b36420bbc2762fcb84b2d7c9d8e8dbc9b125a8be5e0c2ec0c5f819958bf5f2d76e9c7dc27537b92ebe17e6d0e4bd50684c7c19b3d2fcc9b70769f390ecd9f52ea63edaa321c872fc3e4b37bbde1dab054082fb508e565ab19896e84dcecd))))
(br 181
(br 106
(br 152
(pk 6 15 0x12e07edeee8525808135434bbfb804b59e935093472756f856c2c553af8531fb7b9d2e75618700909559a217997d)
(pk 9 29 0x3a807759957c9509f3b3c958f528be97aa0d7c827e6bb83633a2b0bc92b33093941b319590813742082fbb8120ee6629cc61c57ebafdd2e4af391efa04772fc025ff27383f5f1517fc44abcbf5ce7d0dc36eb034f6f0de51cd8a7aa84eee34cb84b69e6492d67327267bc99c4204214bb7d0af134beb3686a73c91216cf3e90ca53cb7aba9986a1b97d9a90d4e7d77037773d059cd4e433ee11dd34a72e0c493dce2dca85bd26971bc259f586f16f34b3ac2534d3a9dd47eb1dd0e281b3aac4e6f167bcb0fd4ee7f24e13a9b9cfa6ff0a42ef8df431335421b08dcee8eda09dc9d43631bad55be4d42a5885866923e5c69733961cf63748cde96535f12dd56221c7166ae53ce5c439b1d0f51e6f5f78a66a73e836c6ee2fc90f61ca5d93989c5fc24d134f626d56f87b85036de4c8978637da83f17fc50aaa0ce2742b7c134d4a8e23ab88a2cd4fb9b0faeb8a8528e3da9c4ce9b109149233bb89d9e3ed54b8fbbec22fc28850cce97fdcce97c6f4b269197f561410b7ac8d2e85611f6abf5bea1678de03ce3792f163c3bccc936f0dd0a6257c4ce54ee7b1151a683))
(br 101
(pk 9 31 0x29c5f8dc6ba4f2091666636c818945604d4ede07c705f6f4b1ed3315811390c15b4e26582d932bcd4f3ba3d332c80e1319b5d821d3974ecd994e4a7215a429998d872a09994e2409ebb366706ad9db731e844fe449eb8d8098afa31c2b6298e126f336377924e9c1a92e3ddc72fde91bd154c87d704cad17d4cb28ff21505adf33850a1f2dea79711413e4df89a66061ceddee933e8f45bd6099e27b89eba9d1e393e875d6df8a0b6e977966c0dfa9a3f58e5af2d9e67c2874d7a7215f40cee6379df05adfc51dfac9a282d70ddb7750736be6c1be7456a7bc404961d2fbaa3cc6a65937f2e5c637e63638dc1bba8e42f7d1dd719b3b7899b65dd1e33b7e131ca9a5cdedef0fa6f7b1c05bc512597c5693533077cc37b707dd76f618de56dbf9625cdcb0d33267bf35d34362131ca85ec7036e8ec36978521d5)
(pk 9 31 0x5e616b7487e3e0ff7e63a688a1d5286ea15ab7ed903af9bdd784c3f3d02f1f5f8f0b4ca6ce2c0963875bf132448e442730fc9c961dbf5bf1363cfd1b13f58c71f6ff360ff99cd378add275da935eecd85bf4e6c77d6b8c74d398cbbeaa737899134f46f3ea26b189a0e1d06c7b332bf0d8f51217bcc7c09268fc4d4b0f4d9c097d3cf1ca67d499343f0a74b77f546ae3255ab95baa5618582abe2fb787e8a6fc77d609badf413cbe3feee917c08fa7bb786d6a3974f345f693090b5f6e616dc3ea709bccf3c70b66dafe4158f89dae7d23fac0c42b57bc3a981d9b319ccca462f574124d13aa81326eb3323aa70ed9bb517e2b3e8cc874094a024b734562fdaf0bc4b729a4e62f66a46cd8b4fa998eb79d38e638c71355228eefd5d7ea3ea09eca9ce937ccd266ca6926f24e0e8faf94a2f0b53436a70f9f4b3fb82a7b9411ab8ac6254f1d145470f57c13f37e20fc985ff58ee4f60cb503755bda1c4117854ddb89173a3de281230999b7b8f8a38e83acdf921266211371c26aa46f1d777)))
(pk 9 30 0x8848af3fa7566a09f9baa2dc9fa2a6375e5f3f4bc2395938b342b39bf61c3f4ac2b4c6608f4c5af7159d8de06226558aac04eae51d358272e4b81f818ebae1d0adf67b9d554dee0e81af84fd72d4080e438ebddcc1d19b634d334a384d73b51097c7787ab06c2c63cffd1bca6be870999f8403ee2f833f54f7c5f213e81d8369b3e94741bc7455ad2e2542b1d770f7ac5f3382f0bf6d6280951a9ba56a02164fe10c60e9c5fa1c104a3a18dfcbb10af9542157be88fc8dfe201108dfae61f3947791157e1c863b5a85fe92e218100d34b1d4be691761f99af1619ac0702f70ac84a743770f70215532ce6b1769722c990dd24b835f678ede27d1319aafac45f8bffa7d0abc45da5e3c3b92dce9f7eb7d4e28de4b7889987d7ac50e528ed0c33ba708865d886fa6f9086d8ce664cd4fa5c421bb7bc4861b51c614361bc69c5f6fe4f8eed3be20c06029a090418bede75f897f57bb58a9ce6976eb0aa88e8f2bc2ac353009766904a074294a860d8997753a583f09e8657efa8d64b34b0dbe6f3d83f2fa2cccdfcb142a6857ad5bdc521b752e8f35ac47bf10ee86a656119cfafa8f66915a21064f9bc8f0726b7fc9d47794bac7))))))
(br 169
(pk 0 0 0x0)
(br 210
(br 181
(br 116
(br 137
(pk 8 26 0xcf16c5d130f87acf2933f9c134d39c085f94e37542d0b3053d28905d1f938294d9983cb2e89b36362f2f8243f04d121f43f90275f2d7ea999ac4aa690d6582f23e97c094d0ba0f14174e799e8910c4c27198a43e8f6e51c330fc078f4b6cf7b90d851e218bc5f8c9bebced91bc4c02431793563c940cca908abafde22782524b6431357db7e90963236230c9bdcf330be9c5f394092cb6430ecbc9a213679cce8877637c7f93c8fe38aacf6f725304747a54e8e5d89f5b8cdb956a5d0e2b3ebc3ed57307f4e5389e874909c789c89932a87c97d975)
(br 92
(pk 7 20 0x2542e95d57b2ae398f9f2a594617e1a2a94746430cd581c433e58db86fb80d279ad5ecec5b1b1ac1c7646dc2ce3c2ef38abd7baa9cebceadc62b268f417e1a5ae7148ba8f32c985fa332b64b6c101e3b28ef11486d423387fb70bf1909832ea0ec245b9578b3c06a3855bb7936e30de386b952b6f)
(br 77
(pk 8 29 0x12f851ca8bccadc64a96833af61905986c19fb9d5342357b0dcaad884f73a9fe61069d912432aec81f99c2d750cbf56e302cc6c3a264769990d42211f113d217c32dbaac4f3941ab6c18e55f21d7b01b3ab62f134668c46ca0ce8c340d3b4780466d58ec33972a090c53a55032117fa45f75c718f54566c2a1168bc1c69c13a254cd7bdc36d96798f423b2869ca7657398b3753963fc84d950fb6e197494aea523a8e5aa1ae9609ce4c19cbe02d14d03178243a2b41c4d7bc87e5452214631d1ec8478ffa8ff07d0dcef71ab51edcc34e1b1da4ec44ba4ea8ac32319fe920e263b29af74b719274e1b119485384eaf2a16f)
(pk 8 36 0x7402e56ea9d8d75736f6272f93298684e9132bb820ead80aa32cebe998f4caf219748ff1fa68bdbe2d7389dfabcb17ef75584d3fc244243066466542dab328e95301f2ab11fe657eaf7dd134bf134244d198324733257c8bc42197cd3e394e2d7489a67588d984954621168ce1fb5e4a8306b031ea956292278e53b9c7ad4eb0eeb36091d32a8d42aa58b188c7ede5c457b6edc6541a2b2583205cd04dbc3fcbf00ccde5885ce28fee07f2ba23465534378dd58de0d4e5d3a4e963032f9483a168695edbc9a274cd62ab26258c6af6198bc52de3afe5190646a0ccacc922f0d0346737b1c081a4e10fa66610d5edfa899aff22a7594e749abd86aa76206d53bcf365829375))))
(br 134
(pk 8 31 0x69183e3206024d066b16e95e2d66ab328343603c377918e3c3f19458ec5a038e26867095ec5200848de3b0dd747fa981cca33f90683e8c4c29799981a97239307c2f8f83f1e5b347a45223c73356307d8f38acbcc2247f942f29c789ad63ea87318b1080ba8e57526efc532c8bf7881a859b6b47826b6fa1f5ee179689c677498c7a13479ac763eb790d2b85562cefc5293eb1f41a59789192f5ec96d16131cfa32023e82cc86c7dfa6754aa3f469e57d537992c5684c209cb68b655ec0e99bc8b168a8f26c16f2686cea291df380df96f2316994c31e2955b1c2dcf142922a355df)
(br 179
(pk 9 25 0xed38b3c43af65b0ca8407bf43e20fcff2796961065342d0d0ee99e5ace712d55bdcd0ba9a431bc65d673efc3ef2c2a119edf2d75bc91314076dd10877ce7994b6dffa12ddc18dc3b96b45e6271de717ebca9938a870a95d4aa193b8b05f9c4b44f0a89615a60d73de4d279dd8123bc20b41ed536a669a2cc2eb2bf41abcc96c20d530b67d5732155675f0b39dba9b0669373ca22a9dd5bcd25f86a452b0753556049edcd4a90c6f1acb6eac70fd2a2b218c955d619a61fee51af45e2295c434cf3b185d4b61953970875432d90d96cd6957b8a45d678ea77a7e706e1978b9a33a54875ec75e105bbf498eaf64ddf7d1ac753e8f60ed5bc87c574aab33482eb7e885ff3486295dd264d559b3fa452c72a8de5d75b1c6493174845c694be3139e2f34abf0f8f1afd341fc7af633c2cfaaa7517a56bf219bc42df1756d2e679bc5d24cac963a8fa299d2137f1c19d78518528bf1d734de211bc19e2b65d638bdce1fb1)
(br 188
(pk 8 23 0x3b92cc4af8bb89dbea282aa99b095424c71dfc6bdb441321228bc122b4b202af7d68c33f38bdfbf147159554c2edd97da22f14f8a9434f8a947d78d411685ef664ad342b998c74d098b77e37eef145b1acac84a822db4585cdee282e575a5cbf0374e13bf59910b6c04bb87d564a835f9e29a3bbddcbbf394991f7502be709abdcb858cc1dc51e731fc442022b46e1b025cefa13cfaea3bccce5d1149e5a66752e8266fcea2824fc2258ccbe1d5f7ac28e5d07ab6eea1038ad2cb1c7775108045b9c5ca69e7077ce0709b09d704ba4b17ec2ab39ca09cb2c81dd6e52fb458e7515aa1278eee71984ffd8a4710cc771bbc556213db785f8ba1487dbf10bce663ed7bdf)
(br 197
(br 164
(pk 6 21 0x8add80bf44edf92ce6d13db448a9657b2b2ca3dfa46eb50b78f45a37bca855ef0a6679c704ca46f0d37fcd10e4caf7be37d5)
(pk 9 31 0x74f906e2f1d5bcdb1d57fac13c7735e261cf17cf2cf2fb7b9af749d7b009678f514fa2d35b0a3dbc74ba25a18ac4b0bade042f7ee9b62f13a490c2a6b06bf6e2015af6cca997bda6ebf174a396c3ef885f92dd4371a6bd933a71a54e3b13bad4c3404750492f7e2e8e80d1db8b9a4cc7af23b6eb941d4b132e6a187a5117bcac0deb79a9f547728b44e28fd6e6808ac4f21d2d712f7717cdda69e73c863797e3f44f117b9562998ce1d074e963ae3e77e8f06a98bfcd1590cdf8a47ba23e79a2a6677225bf14ba54e232d1e8377c01cbf1d0f97bc7ae68ac1bbadbe461a9343e1d0abc55f83abe5e3ef9631974a74337f1c4b0239a7bba3baa175551e616f6fc114769ef729748602936fd544ef706bbabf17c263f5628e2b57b31d7c8694ebdde4045343af6ee7d588acbde03efb7ee6ee8bc23dfd104ce6bb93c01774482ea32703adffa23c2171c7af63e6eb44be7943158fabde3d92d331f5a2045f4659eb17ca3a68de6ef89f486792e934db1445faf6ce8add2b607c1ed7cdbf2f70e9f4375ec5153453ca58bebf1bd5ec2ea1badcd1787cec432686d8eafc761faa550d95))
(br 206
(pk 8 28 0x1a26781de64ae7e88993ce5cb62b1785d1ff9638a52675309e942f2b231fcb3cd7cede17e9bac08d627b597d29d3b95c495f141e2b0ba1d251c45153a4cb67517edfba0f65f7c791936d5fb4da1c5f85ecc8decf5f23caf948f612c935cec70677eac4b313538a45a3d61729d459ebdf88bbe72e787584b686738025fab357e5224ab0d2339e5c4e5355a0aba91e47d653730761ccf92397c4ac5f92e5e15adbb86f1b268cc9785f8e2b1748672f885e320dcd5a5d0d8ac5eeb796c7024a9af47546eb797d8e296fb94f2c714ba5bfce33)
(pk 8 32 0xe8be1b15809af19c2d38af8082cce5a3d5d6787476de2731f92bf8a4d5510bdd262fe88a4b226b1c323e230be5d6c3bc999e5ff216afc7629199541f67b04cd78912fd555b011defc21049bc56277d31c539741e35a4a98272fbaf760b945660b3196663b771bc06a99e3279fd1bdcb1bf479c5f0f69a19218a404563e9d8bceee92667f916bf39c663befc4d0cb05641744fcf5819a59f90b6663b1de9d26c7269cd1f31c136f06c0a9abf689cbe73ec39e6104e65f15ac4dec5e5fe517db672810e88473f714c656c2f8f869cd451596cbede0105e8c38321f36ebf37f9e7295ecdea3bb971174ec3bdd39c79898ac2cdb6f199e971109a5e2022736d4c148ca8e1d07a32210d792a875194c422f45d1067f4975bdf)))))))
(br 166
(br 139
(pk 7 18 0x2aefafeb8ba285d979ee3e297394c6a4b67803cb1e531d05a9b94be2b5b17cd7dd6f2a9bdee1f1bd7da086a37ad9cb1e5f8216797e7c29db80a992f46bd9775c42ab3025336f29d94af6d21d39409cf8e0fd5534d775abd809bc96f25f0eb9dd4528a0acba8aa7df2a8b0fe6cd73b)
(br 157
(pk 7 21 0x6a9a199934b945e530bd7c1a1519c282861710cd6e545d11f29f5887cd1adbc0ab58a2238fa23d32bd5f8bf5c4d21721c91ad5ec1c288bc86b6349580d4302b65dabcccb3539abf6ec96754e21b88e0d37b452e1517e022f1d0be5dae206f299dd3a54e8b9a1769a692a5f4511a6bd8692ff2810bb43ab)
(br 187
(br 109
(pk 8 23 0xbb1ac05a2094b8bf433afaf64d3a98e4aedfdea4c6c73ea7dee97108bd8b314b661b9d9247637f999d4be5d10c736bcd8863b8a16f3f5c2e247f8bb50b04fadb86e0da6e7a9c7d42f6091743f75d58d9b955edaea7cf0a2be2fc917f44e92fabde6cabdb96dbc092a56c7c6f160edf4a9431f71c9663ebabd8fa98f330dc752fa36223eac9cd4d07bb73244363fb94eea3a8b058f8f77ddbd5035ef9edb8bc0b33b734338fce4a860df95536e1c5b8ea43ed4885d25d10ca41204f5954523b7587eb2751d47c1df36299b7916af)
(pk 8 30 0x151b610d477589eed555662ec0d6b2d84beecdeaa266b92df66c15056ac5c5499e660b96c0f37474d7790154b0e8f44f3b94ba9d5fd4b5f76d9964cf8a09f5ee73b36ea910ea8f87a4333442dd66dae2ed9d6f6021d10c5db365115257a2bacdb92dcaa89e259744ccfe704f663d4b82fae4486a76ab228faf792b523edf1eb9c9a3fc36f2e90dca9d998d145d3e80abd9bd4e3b024c6756f63a25a197bc4135caa09cb9d95886a96f9bca93b3a88b331f29035713a93984166f762c8f8afdc026abe9ae9f010fc561b6f974dfcf00d58df5ec9ac719cb236ce91da7c4e6ae26d11594e5d66c214317ccf1533935ee79653521766675057bf1497218e8b2af6a91d84d823e5a0a73cb2753dc5d8af1f5b1d8fa89b5472d50fdf4632e8b))
(br 199
(pk 8 26 0x108b7b717f364b18e4a7d5d0eb4404566dcbc46d65586845a2733585c676dcfa9f068b5579e396aea45b9707cec843e9235a32a74736328e2b144db1db712132f7898a45d9d49aa74baa43a225915ee8cf130d329baaee0896924f25cbc1f07ea56c35e6c23ad8bc266f7c16077957883d5e7557b492a745e615f6c81cb64923d6e70082e7337bea52456010925cd61b82456a7af6696896c0e3eba8582cbc68ba8bd563b289ce3a2a45e926bc70db44ea1d0bb6debd8f9a2ab0e97404be9d42dbe1b2d952761a92a3e319f52ac76a92e813b71790d5)
(pk 9 29 0x5b3662d975ac6bcd8bc23abdaf82ede21b98765b0b8742ea1b5deea9a71cacaaf632ad8247c4b492bc76171f51639baf2684cbe6f57b53a0f0e90d24922f6b05d6b3b16c343348fca30859d484be46e5689a41b2e86b7d431f4de43177d78863a63a68b846938e4d2a7945ed153874863f5431c5eab74cd109187c5e5b21874ac1f21853859b139ee7ad9ea77349c41d7c4d8d5daf9435e6cbf1cf7b41e72bafdc213593c7baf9b7242ff2badb223b5e1eecdb7be5495f3592b82d90341c26ca0f72417f0dc5afcb2e10d18865fa49bd6c6b259583d2cad9cc96c4e3ea939b164b9d627f29d89a2a7507bdf1c12e68a4ea2eb65e43a7bf581cd63b09bcd8a2316af07784472e6b3dc9e28eb65f0ec74bdce35e480e422f97abdb6e3eaa5bc05b21d5f45842764b96dacf72b1ac74639095e25f1cbc5fb44af7b70e8f9522b4b92c043a3b17e691af45b743abbb)))))
(br 156
(br 167
(pk 4 11 0x2a95adb9c670cc86b174aa52e2277)
(br 157
(pk 8 32 0x475166163d7345f86ae642384c736999972de451e517cbc2591f7669ddd15844a7ca0ce650c23b74631318d64a537517d29e2733abd5c5f9896b19957edba5543cae72f7a958c7a136f61ef4bc8890cdc86bdd651a2e62f34838eaf2d1eb3441f5f08fd62f1581fe9cd11cea2b759e25cabe1a8108ea62a219cba3e65482b26f2dd6f0d726f2333a479b5b354e22b6edbae688ebee537f7322f177245f0bfb15372886333dc9cf44e5e6807d59a4045e3185fd51783066922a2f89045b9059a7129f94ebda5d2796f29dd451e542a5593f32540fae5c3377741138eeace6e90c5e3a68b6ee914496922fcd3af36c8bf1797bd52bedd1a65ca68658a9831ab8bfa3a086906b38be3a5315018bf532b5b)
(br 139
(pk 7 21 0x3484d8457aee76e9f45d8560c6fd10e85d0316199550d3e02399e432f9cf175bceaeb13dee42e8b0e94afa3e8bb4f3636de4c1ebc3bbe0eab6652fa7c5a198090d824deb59195554e751f1bf9bab)
(pk 9 24 0x1de9584ecd66643b0e913f12d8245fd3a902488263e17486090fb7b2d8db978d3688bc5727542221f48b086d62b66d845e4d0aa305487620d9ddd47755099cc8f918bf39809e3632e358575d792a6a54fa43588bba7467f93281c4f69d04b367373856f27769d52b365c825ada279022f3a96dbc6f054a7a660e172c90b53e7332b76c23ed9548d2d050c49a7ae5329f2832acc6241a9b3c3eeecf6b859a41fa6d3aa4c7289bc5d03eee4b24ea50c17e47306e4327af785a9710f0b640e164e956669e70f72e6afc7c54e51cc51156641639b77564e6c208b1462b0ce3e16c2d724ea4de1bc5aa5b247e452d30d4db328a2dd66dca27818ad550c77252ae4c6cf5525b5c551abb9573636c19549e49b78063e2c0feef7de78e639e22ee131cff66c2a076caa9bc8dd56d7c433cf36653e8894d5d32a9e5dbeeb10c96ee168ec363e16888b72d04c4a713294d7bcb3847e64208ec0ea954262e8fc1f8b14c1d68ec1098bf73529670823baa4731f2ce10795199b6f0be1d152f78e606ede43728bb3b030f841a666d1c984d5f17e77033a73c077b03b0377a65f378bf7284d242a4fab))))
(br 171
(br 139
(pk 7 17 0xeb7f55e452067e628425d11b6ce626b6ecd8ac7c1abc807b71f5521c7833e7678c62c55175e484524d53b1c33d739cf25d01c799b2f0baa8ebbf3eb05bc99b598b384c7f24b6b98e5eaeb3c4675aa23730bade75f3d303a2f31c56fc3e17df)
(br 157
(pk 8 23 0x2f035d2cf11790d82514fa2ff6e58b9dbca5c79723626952ba4dee7174ea23abf6381ca62e6c45d682bedd1ccbb333e274bcaa4450c2203b7aa5a0ba41a0fd0c2e751d05e6f1696179594a2b4b9a4130a52c319eb6e7d5549baaa45d68f88935f6f2a4096ddbc5d8aec42b31c7d4a8737a4c2c5e63a61bd2c745f955ba03b98f6a900f4b5392a751f1584734a28ac2f9e4b3c20e85e6feea3ac385d671d5523af5f4a1ab91db8db9dee98a784d32ebde3c5cde61774143062a86a690ea3fe634b78eb1aa5cc74ca65f9e6862f06b16ec2ae906bcc9)
(pk 9 26 0x691cd4a1708fbb22b7b3b389842c2e8c5f8411bb4b0e336e60659cdb0b90953ca57eabbd9e2a904d1b3209aa81dce930b4e2634385d83e6674ace5689e515bc542174a483f52dec966921843e4af17e9736d4a78e8a1dca5d8a52ec56ce81b765e6eca7a907fa27574b5c0542745bcded0e2c5d90d72788a243085cd85e6cd8076ff765e2ec560f8a81a9c5d739d42e8b29345e25ef0aa1c564363b3a6758d4edf94ec7c22e8324d1aeaef76a9b6ecf16921b7c20854105bf211cd53a04fdcb90d3ca4dee752cbac631f6f82cf467109aee36d5e238c944da1118b855bf166b8db06730a2ee4c48a388233fc42ab917e0feddce972ecdd886c73d0b0d5ee5cd51d4db6e2416d97d330856551b9721b451f45b04522eb788adeaaa553bc5b2ea2a8b630dfbff275f4826df9bb45751f0d6aacd9cdbdb41dd92d52067505b1a30d221dd9bbaa5f4710d456162206e74317d52cd90c34d12942e1c96cd962561bf176a38fb7b2f15066efc425fb44d2105a75e217e064715dd13b97323e50976033c44137d2842f12f2a776df04107dbfc2e652aa869e24b34b7b0d45f8ac555cb581a18a16f8cfbf548ad31d)))
(br 176
(br 157
(pk 8 25 0x29748f85a71f1735710e809f4a67f82f4e8cef12b104c9147cc7e24d1f4a274edc67130cc49d38d78b6f06dfa62914987eac07e28a44c14d3f121fa7104c1d8507a187a6561529d40e449643feb07e1be55d2e5010fcdfc6fab8a7353406434b3acbf0b05baa7cba3a9bc062fc86fa930cc578e9629a3a8fd53af0e89fab84f11f0ba27fa12c2db714db9655ab43a2f7e87e4d529d45d379fb3e1ff22186af26262e83604630997c19cd999941321948be1a0367d2f54f11d24d541a3e2194e3e3f057c986a5c520206974a6fa0fe95620738926292e5bcdb9bc3311ccacf26f91bb1f5575a9)
(pk 9 26 0x4b95e15e1acbba92cde46a503b366ecd3b2e278854a578325ec48a0ddacde26b7e59aacd8b82fc19547ea445579bc42470e33666d95d4758716036ad0fd639e03552e85e330bf2e5e42f8a75e700fdc4257e109179ad57ddbf36d62df0387d543a1a025d5334e22d0389c3f870373c4cea690eb7e29b37fab59e99bc4751f81fc92a4d290750e79ce26f931e61fc2076fd26aa192e79a7363a8b2a83f3a84974872ae6d8c6bc063eeb26bdd26071d458badf8a14852aaa9932c47ef20fc53845597594cc79464d498a75127d692db3cd0e0ddf8de2213162a035ee2e64c0db7a94cd0e6fc50e8dfbf228f9ee7bb6e97c26343bc84c5d557536ea90bc5137bc4bde0d1307d9e8d54890e2e995274efc5d794ccea29e75f2184217429b27b768616556f39e66d5a6ad2197e378dce7609185bc76e2940a48ca0d4cd2111343858ad0ea9cfae778a6893268133ea7aadf4cf7e5515e5d1f9ce2e8087e7d32a55d63eabd9edf81c2dbe6be28e5e9548fd58de66d4cca6f0fd501af8743f0ccf71661cf6085d348b83e2687fd))
(br 116
(br 191
(pk 8 29 0xceab0cc5e26bc8bc6715a4e9d7c7617b789b0199e1a095f3eaae10ce3f33e4c4d8ac66cb80f366b17f5dcd17bc698c24d792ac9d7c766b664a6024d1762fca60dcd6ae09c26beca35710f086666456f1438ec9e753a4cd49b8e998ba1fbc9ac5e19a32542f932e48ca42e20686be1b3574ccd63b10c07ef4cea198ac846d8010ddd49799676f6df5f3364733cec6d90813a6aadecb381884474621b58bf2e66402566543f5e1120d5291a99e49ebe6682eaf29c7e2b789ac7cab0354737f7349a5c92d62278bf176999d43f49a954ccd1d84b3b026b006ae5d4ef11586658978a94e0b8cc1984d854dbdbcceab8af8671f75e151785e2b026ebc661f78c96b1a7419acbb31c93638babf562be945f558ad4c41018f)
(pk 8 26 0xe8ac5cb9a27954ac5fbcd38f11763ac74301b5e5ca62bf72555e2f89385ef4e933083198128c065928e0d4943b041da62c94753dd95e3e535c5845f947144db491519910c3e1aae3388559b10c75ae7d0cc844cf760463af85fcf13224cf00af90c2e965fcf168905cd10b718ff332d74cc89110d99cc25d3e8de0d0bd52a93cddb28ddf98f83e13930874f9c43dc496a6b117e51c54951dab013c7a710ead334996228b280ca42889b2b02e0d4a51dcd6dd9a098fcea034f9d41a6765fc443d5a997609ae41315018272a041f8be8928e5cbc47cdd789d47455be8752a1f0ccbe0db78074ec404af06d58f))
(pk 7 27 0x22afe134ac5bc5da664d7894cec0e9329ea91e56f72adee930389dd79565f135526a1c122ec7f99cf73d9565f9aeabcd0ef4cca5f6ec0d0c53bb8b12cddc96579ad9e99ac45655a19952616aa8c0dcbe999abb4d89b37f3347b734d2b16f789712fc369315a3c54c247e42d558577c5f00a19081f95b9c2a8a1335f08a5e51e17fa2afe9d67779555f75)))))))
(br 156
(br 139
(pk 8 23 0x1ee54a59cdb75a49b7cac9b794da76f7013ceb8abb5bcda267890cba1d6a95465f4a6537d3787496155287f36174fa4d52866e92f875821fdf0ea539faa6503b666f1bfcb7c27ce0e90cfad7134666f0366deee78717cdb87f69bf0ecd8eb1e0fa7c4c6727cba792cb36a6d9f394aeb09eca2d396593ab05be29caf7479b6a543b04262e8b0de1573ed099cdd26da3c3a8ac1cf)
(br 157
(pk 9 24 0x9b0e97177788bda757c51249ccd2a19388c9cde50a9cd2b2af3c432fd310cd78b1a6c454a1b6e150c8bc2de29243f2ac59ea65d8a5b88bf34aaabf271dbb3c56690553b4f222169f1dccb859f050c923531abacd42a15f2ac45e3327cd1dcadec73a51785aa843a53988e2eaadcaaa2ec4698cd7c8bf7897c5ee56dc2d6cde788ad62e68bf2976fb4dbba9b4bea6432953e331f10db464411a41533aaad4e39af9a4a9ae8b6376ec238aa95d619a7116e1c699f58833e56d067889fa50cc470701df423626daa5895286590a98db4f723311d4b4c53690cd4bd66d37aae7e823a803f6d54909a9cd9f49a433529ca2b9f2a5bc758721db421d2a5d0ee51742b53e487295bdb41fcc6d973c4b2f255396f686035f10e945ef21bc5547403d62a503159b1255cf054a1e0b3464af575297cc4b9699b648c106a510cf6b16d2fbc5ca6f0a838352597c9a150e9bde2752abeb6e93d62c59a06336b)
(br 181
(br 115
(pk 7 19 0x20dd0d0c56e534b0cb6d931e9a3030b336ea2c887e616751df1fc453753d134efae6b87dcd264e6fb88cf3365343f52330131b6e32304b9a93a93a8586e0cbbb7986437282b2ece96c04faf753055a5afb7)
(br 103
(pk 8 29 0xcd8a9cdcd2198c5a5949a29f4674389c2f6a50cc3e2e84a6bccac3c822fdb259528587d5660fcd74d1bbf533714f3d24ab0e4cebdf5dc155b07cad07f1c2703fe55dcba5945438e4a543a4cb62b5b2356389a2a5296c4e8fe09cd0d5bb53159f4b6d763ba8ee3beb8ad0cc95c7499d4f314952a743a9a1f3e8994d4bd60254d1f05e3b7c138a2e8ff2afacea39798303226d592a0f1c651f8ba7d734560678e5698e125c4d62b432acc19c71f3a8b3b35275aba1f6f80eb2e6aad4cd217b7)
(pk 8 26 0x15201147941ebb89f5c77f7529520c1e34ddf5d5f819ccebfcdeea513cfb9b0868b5d1c8cc13ac8668a3e37b31d74546b974fa8a39529d49d3646772cf7030cdaea50716475e9eb7b95373d485ecf31982435038f44acb31acde1da4f28c63306f04b75263a6e78b7ee6bba92b14951b8d70ce9a4a5c107dc02c17335987e607771862fc86265d789d4ddc21b65e6a7777b92a35bcddc20a98ba3901c6eeafe46368e013d0bd982eb4a3f51bb101abbe381c7c777d01fac7754106260efee267d00fa93dcacbac5f060b339f36153ad6de4d6ca15aa51eb361bc4cd71acff071e20fa09ae373c856ba9396db263e6cfaee1d47c0418b2ba174ff0cdcfbe06fe42cca3d03badeedf5283eb7b7)))
(br 115
(pk 8 23 0xa626433b348f428eec23f32d7231ae5c328b4ef9c1774dcc5f66c86b60ad881ef1999b1ce98125ce78608eb6c334866026b6ec199b920ea6d265d7f76278acd6798af283ba919bdb9cab63b3a9b59548fa492a461cb48750c111fa70dc5492d0c6c43e6872de3e87dae3785f988b9aea01d316f761b2e8c8a62e87f36f333632f12650b37965bd8bf729cb2e93560578ec3533790c2d735494cec4397299746433f7)
(pk 8 29 0x66d7c1d5b271086ee3a75b6e2a28b5d5214a208544fddcf80e1d021449b00f17b0c56625ee7362d8346e645b28e22624ece1511c045f8bcde28eed86f3469c4265ef7b916b9a3266c0e87735b2c70cdcadb819d8431585ad86a27b9af17322d0301dec06db39a482ceec7c872e02643af9893b92581d2a3729cd2edf75a4995cf560d5aecd88e0a2208511307bcc4b36061d93c5dbb8f213114f91b6e2ec773c015f7305d8ec4ebae50184f9c430be641d8ecb8c3d05524352ac40c6643b6c0b3b67b9433739cc5b96b1dccf3bb5b0c2d728a88e16d72310f3617e3e061d9582d0a88e76cdf381569d972f25d7ce6323b84fcdb9939a1c0c8c461317ebe6db94033beb1760eedc151936ea966e5c26bb823bb8eef95d0ceee431faba606a26739590cd2dba9433f7)))))
(br 166
(br 84
(br 91
(pk 9 30 0xd717edb159cedb97cdefcc1ed36a1b4e9b7dcb388e923b1766adc97888d5b997236d2194eaccd3683dd8f773178bb23111a756e447279bb320d335868e6698a94cf73dc8bba66df30a87714ee4e64bf2099076495224b3730541c082a25d3348bb49218b9ee17fd00daeab530bed1633dadaa6c52e53492fe6f2fd0b74b685c1b1e176e5798189e97617e9fbae8f5536bb81cf23e293a8ea2d8caeb3fc835bc5e6b2691ed21a9c762f39f9b712f74b8a4ea67c295dfd3a47e6cc5ec0e9f2a5f49537753ce54b3e3c06a6f70a9bc8858de6b0b1be988b712857ba5c07a7f080d3ea91385bc85c7c31f5e0a911b93993e8631d313d505d142ca9f2af68e1e60ed929f3caf06231f02f5ef748395e2c156916754c7bdc54d38a50c2eb62f9bb6df32a79c7a6d2db64e63d2a65412e70d7a44d95d1e8bcbef2461a90c0e98a4ea0d55714a91f0bb7992a0ce6dc6753498ddc4af9b71994be171761f1eb5d9e1bd51ac0c8839d5e789e653b86876abee6d7b834760e2187cbe696b9dc0e2255179f3dce9a914876f761f21f57bf4633cc1caf678b21)
(br 159
(pk 6 15 0x1d2442653a89e27574c2b63b538b413d5baf5c5a09673585d24779f86a403a32d8a9bb30d4fb8d65f8f)
(br 23
(pk 8 27 0xae8b437428bf84de396ed9b3aff70b7ccde6515d49a4760f93b08b33e73b1827d489d2d27e147d1b8247a1a74866f4e3523d615935e8566c37a73b85ef729dcdd6a81f59613286e0953a14ee75178a85e276166e0f2aa3c888fae8fab78275e79d51bdad2a9f36c76d766c1c25b4e856a4b6cd8240e8a557517865bab9104ff326c59c257a0f35e8c66a54af17b0a3d54c1f71109e9d142f466366c588f750fa17f4c2657935e1b8e45a6414654b4745148240e16fdcf)
(br 74
(pk 8 24 0x453eea17e0e1b6e244e824df5447825501f4c758f155950a9f3187e7a2666cebaba9babb87a77a71d4ca4699938b4378b1e8551e1b26b09494e1673cf01d0bbe390de8fc8af74a7cd6633af2bbb51b7199edabe1393d8203db2a70b5945fc599b54ede3d2bb1e1c80f6d0ed9e57a9faf1198eba13a3b651e9b72332be8b3b23af391fd5a90525eebccd09dc2ddb6985b617a301e6c5d85e2a337352a9190925b4c3ef526d1c8a50d6caa1ce14cd5389c52f2da9adffd)
(pk 8 29 0x1b4daabda1546e9014d25b36f36b982304ca2c9ddc683d20e10dcc33e3be788ce45a7d07ea89a0baa395746daa0746619f36e6caab62d853690b545e091485b3ff41f4faac2d9e77a709e075553a7dae9766c889a26af8e5b3f20ee2cd7b45a174bb0a991b78ee1507e986e4b66c169a6f79b080e44ced5748af7d7909c5b3e5517fe9575dd4cf0850707b5b30a8ad2eaa4b9787d955b0b80e871e479bc5a7b83aadbe0dcde5925bdcb63910b367579a54ef54772905eebcb5e5fb9fce2c81f219c4d52a8a8daa9d7be7883c4f9eaa1711db335d2cdccaf218bdccb045793e982babce2c8ed4e0f8fd07b294c65cf237d394d6022f03f30e488cf065f6d0f8be276ac2e03438fa9)))))
(br 174
(pk 9 26 0x2f0be87c141393e839b7f23e9492fb48b2a14cf8a6da52ab19c3f4f9f5ddbe148e7acdf08e13becc0a425dc3e1f85a2b089d0a5a534abadb71c81a30bc1f6d5f47fe8230adbcfbeb6918ad03badd2952aa3db421a6ee1b8593e257987c42d3f9368163be46c3baadf47e4f9dc69678d4440f1415374e073bba477294b0ce23cce448c18980317c7b69486e17f91f54e1b0dc262529c2822263ec7c50879a6ccfbfa3ed58c68a726ddfbbe0d84ada2131a55330dc9f09abce353a551c98ff51f9bde1cd5873566060fca70e753bfac283fcbf2085d8183fd36b8c3e09b66a7478bfc85ecd18c1b7d3ab8def212ac5eab353b9a4b19289409f90d95a178b27fa9ccfe94f8e444a40f9cb6ccea4728e83aab32f9ca467d06257359b0b72774fbcba4a2358876a9c29bef79bb690ee252b36bf648cd4ad48e512a5eac5d85d86acd97c5149538ac7e0ab71d3aa413b8e69621493583df2b9936dece2139b3573456697914768d61a734bb025d)
(br 93
(br 42
(pk 7 18 0x759ddaeab012599b6ba071f43754dbfaeb210fca9678a436071319c213bf3b7c02df07f53e6a59ee72db65fa650397c3704bad555616dfdb86cc4af314485ae35eea4b025dd1e161f9741d016d0b0b6ea99badb20d9b0bbaedb8eb52549c85dfd0e7c82609d54796c6c7dab6f)
(pk 9 23 0x591cc07b698ecb3a494f791c1a7b9972d8dbed164bc788fcc03da6d3b2ce0392238cd5b39fceba54a9c0cfbbea2d8197cbc2c8ede6d639e6c08472e9f49a07795487ceee6e7bdee406fb959024b4a60b375397b074eb1e2c84834b3fb935e999dd4f7a5c5912b5dcc96c267ee7d748ff325c3a5f1765e1da3c26550707fb426acfeaac391f0a4eef24d951529b9e26bea9ccf3a5bd9d34b350eb5c6f1f8bb2e9526bd9e7d17442675208faeb4aa7d843e3e99c9a617ef487edf8b9043b1ac5675da5f336470a2b6694b80cb6db84f5c3e9446b2cbcc09ab9a4ea1f15b9956033b0f8dfd2958a55819d4bf02c08bf2fe6a0fdce8a0ff6e5e1d854a7fa5b009afda1f1643f67edde673538c78042e8feac67816b87cb39a81f81cb2396f8b9041f793ea2b6e6735681d832975010bb2a1f7900f480e9c75834abe9d27dab33d4e6704f6e016de704dca279652a5f41e6df9cbc4ab987ccf66b3a2f1da9ea4eae4ba3cb6cd813cee919c0e951645807687c1aa71dd362caab3c3fddccf130b0862827e61f8b2673af6e6139fc85deb3aaa9844cdbae73acb799e3ff7cf720974eb6e9a37))
(br 102
(pk 9 24 0x24b54112c9a0d561fc29b655d6afc42a6abf1084275737f338eb3ab948afdae772b885818bc7a6fe413a615cf5661f9d666084a4043f0951eab1d81547d598cfcd3ebb8d7f90a49506393e88c2e14674f911c8944be92c9fbe4763d2167dbe094bdd6ab3c909dce9afc12ccdae11290cf2a5683bd599341ae24b1eabf01e412bf1b95e951d0257e81dce268e89afa357ab1e86e6fe2edd2f30a294aa904d6eb148ceda055faa09a58622d715853a745f8fa0c063a2f1d30be495110b03bcba5a744cea77d36da261cfe9b5dc4420964137ee782636d999efd738240cee6d474c071e35f3c0f09fa527b99fce5a2544d1e850d4eefd03be8ee3bb045bc32ad9a3c8f073d0edcefd9f0b7366d7e8ecd1dd41975cd777031695a3abb0b3659163b85b36061b7585bced9a7c168c4ad30bcf051b881e183b1e03c267fe97402cd819715f3349f2fc03d6c342d5b78d633a145e771f)
(pk 9 22 0x1a7442a95c5241bee0de3c97f341e4b1761d14f6e1b72e4747b95243a0607d52dfceef30aaf919ee1a253ccc3f729def2e170a6ec420fedd240dacb89a496490623a0f176674d215035f158139a1f59bda038f6f04c6e5f6f9b74d37ff477ab00f6bb7d9e5934747934166fd2313a7ea8fdaadf4a8217d0dc670fd4e4b6bed308991e52ee1ab9a5f10b362786e7d6ba3dfa9f6f1bc424a81f21ec74ba13d1e013eb7f69c82789ddc7a4d7397c3701c7933035c54ee6a5ea964af796ddd423c1b7bc8a43a026936c8c20b0a4910b2f3db85d908ea52d361fa9c7c3b29cb81c8db713f4e97cd79fe1139738746dcbd3234789e1503819856c0324155f1f475bc556f1d5dcd2274f9545a7f91b0ccc1f7089e29f7230e854840ad5fd304efbe539bfc8ea1d9481d2af21d4d11875a74eeb8933294ba9c3f1f2f09)))))
(br 171
(br 157
(pk 8 27 0x111d4ac66d5174c17b3889476f62eb6f33089d5e28511d7c2bd0406d050c2cebfbb3997ab882032fc5cd2875f36ef940369398ba5f145530e2197ec442b9418bab125ea454c1db9d5885d8acd41ae9b0827301b48ee372c46c23b3a96334f633a0dd9c2f11c7b69d6fe17c936e7737f3b9258f5bf496d2fc69f11bfaf8bfcadda5cb96f21d526ed0cbfe5d217652aa50a1f8739aab7b1dd7c23aa8310fc487e903e7aa97521f68dec5eaa6937f6d312105e54a35729cde2de3a39b694f7b4ac5d65cba5cacd5e52e92151717c3a170d)
(br 181
(pk 8 27 0x1523e8ee04bebad85acc4d52d939d8dbc13750d4e5b7b6e3975e4d738f5521f6f9d5d62b3059e08636f452686a2ebac3edf36c2f620991555be14d742855bb45593cd565c7983ae619bc5fa885526373dee7429cf9e35b6c4c39e55b78a2ebaf17f237aabac0edf3af350f91615d2f2634bb28ced510b76c315bc9d52e675b6dec97ebfdc61f70d5d7bce1cc31bc5d2c97d54c7cd9e235a517bcb721ad7bc9e682e5ec668b8adbb018a9b667a29646e59b211345ddf00f159eaa591994bd666d9ec6059bae1d199e3cfc9ac52269773a19e4c60718f14330dbc40c65a7be1431dbf35770f837aa7d3045d66d182686613eba8b)
(pk 8 22 0x232f1f674ceb482ade294547b2597297549bd259d2933a970a7769217c2677c42ec693762a5e54ebcdeeaa6ee942e7baacb83563a7bcdd958078456292f7b98de61cec38526f03377575c59e4dbc5953a22f16fc5798176246c6d0422f22ea15e26f6b1bc4712691d862a0c1507c4776a70904ea435b765f543d2aa949a5906ea030abccb398c218bbd90e75176090af0963bb0bf7b01b5987a4590ddf82d845c61061f731d0425e2be70bcd6a5068ad36cee2a48c1a3a3d8cd2e85ed20e976232b04c66068fca9211458fbb088309fce9743)))
(br 116
(br 181
(pk 9 26 0x4aedc4d464a8d837826de4c46337909a8c7d4eb11d5cfa1515f57335419b343f1674db08b473cf2a9d953a14b96d71655d0d8663b41ed66c2e6452df16a599579ee76bd30d75648b2669eb186f0ed58f33cd7f721b973133dce619a5caea31d44a99c6dd5a9ef6edb2ebcde390aa359153b247be79cd941982e19b9dbe03c1662fdcc36e65ee1517e5ceb5442b9b9906daf5cd77b9bb1990807078bf55a4a94bec623cd9b736f9d7d1d63c1500c3fc56aaf95672e0beb885ee164be1ef1c86c9625f9bc8ccf34e0b4babd559653c404426b32c935cf4966757991e11eae1a9ccd5c5fbdd56214bf989827f335e6c373ce038f0544266dadaefbee71c2545aa7c7329398c2acd88df5ced915d6f230fa9d336bb66a8fa632cf5e34731b961d6a9e9543b1e574fae71ea3cea26def04c2e2fceceb88742d0b7cc7a132f7938338f7342a2155819f4dbf3c3849f4bc4e90246b1682e7cf2cb9a6531d7cabaa972ae3c1a8ad4a925f53a5de6e6aa8acc1c4166931980666138139e524966d2e8f09b9dac46427d43)
(pk 9 25 0xa613e1c1a59cd6975f23318223a0c6b3b3dc3e2e029266b6e1f63a7107c18660fe1ca7ae2e987cd7c06478f8e98e2a4b83b0e566b31eb1847d32f1384c0456c70b8ef3c97669bb2f80de201af81a653b104c7c03cd0185ce4d5c035f2b49430083e0693257ddbdeecd63b49158be2a421395d8f650a43a1f1afaf328acdee5c4387030aa3e50be5ef713c2a2fd3248b80986c61d1bb974329be812763190c849766d51542a217ba5c5f268570874c62353beb0c7d3b6b95e0b97c2af7cfe517c3b1e47c3d5863278bcd5d9e7d73b99cd82710e86abe2e578bc1a870fd9b1f2a83b4c952cee673613c660213c846bd66e6a18a738b6c2d298336e4c1ff71559e25ba736d7a6f729df4cd8ea5d0ee7ab35c1fc2c16531c51358661f06a86e536deee6a5ccad5c4319f84595fa6199adca33e986aa8c226c9d461f36dbd9957bd243df9c433181bdd857c0783f5783a33a60bd50fa5c4cc2d36c34b874aca521972e55c435328a4d5cd62b7899e5927cacea6f061594d7cbc2f9708e37f74b04adbdc93954f9a55791d8f73))
(br 181
(br 106
(pk 8 30 0xde076f34bcaaa3d9ef7541589b65f0fc751ba6612cd9e4f30eb1550a90859f4212fc4bab788cf12c6d621f9ac7b1d17e28e42336362dcd4ba3ccfd70e7e2ab19d9a94743b5c4be6af8a4fac66f9fa8bf0ddae2723149d5ddce7d6f79ae2119d84041b75b7831ee4fa876301d573b3d1c4e610fb80d7c6310a5c08def2b51ee699a5601118e82506f23c5df5c56a687778919d4727d0b9b6a3bddd24acb808f735a8ec2422f79b79a8e9072fc076fe234ba685fe6c47a6c03cd00bac13c4dcc86a83cd68f231d66c2e06c2963057d263903b3cd646024dd701fe933df8a7583a99b9a0ee6dca01f22fcee4e9264561a8f5dd844b0ed52963c94eb58e96b214319f14d61603b2915af1bcf4cd25e3c7f99e655387fbeaa45e72acdfaba5f4e94385)
(pk 9 29 0x10a771d3b97b85de63934a9c2866f70b8ce1ab0cee393b90481159aac1662d5525f362114818f4fa0ec13061eb2a3e28bf0f6a8fa1b84cbe02076ff6e63ccd4e033912cac43885dd4e99a3e5473fd1df3625948c71cb3d4e26d928439bf266db73e8f40d27d61b914c4e54fa9353b0cf78712085c2a99c2b788a0dcc3957747bccfa27d269b73409c50d55d675d6458f3d1dc542de74b83ad63d87b54f722af958423bc5cd9146f66c85716397e0118ea8dc1347f904f9b479ddca463e012fedc167b8d98e3e0fac82e967e9dc77146f10e11cb8e7d60efc79d50f8dc736fde6e73ea28bf1fb73413f47717ac1573c3837513545735e48cfadbb086fae39a038a0373456b0bacff1cb3a45db87b9a86e55733363e03873361f1d07c1dabbf3c4e6bbebbaaaccd0cde4cf1342a6933df))
(pk 8 25 0xf7048f2333b9398bb789f406982b2f652ad3de01cd47897b346fd2ebecda547714aacdb185fa6db81d9b491d8ac84a7065f3150b9b0e86629033aaaa7ff48a130da9db3556f8842a65336c6fd42d58631d010b1d97c2745fc2730b0673069ac2c7626de0718fc89c0b83eb3770e39a1f7c071da1cdfd84078f29b99961417cd019089f035f47fe9fa77f70e9aba63b7e80f0a18e6dd8581842be0bc78ed0ef2af05c45777e91535e4c6bfae3e83eb84975646e726b7c47cd2548407f278baf328accd838540c7692e6aacddccda2a55e26680f567d2695e271639dbf14cd67fe80d0e455f268bb12c08ad2e1d85c330c7ef34564d7330a18edee12eac2acdcb8e7af54bac7)))))))))))
(br 182
(br 91
(br 151
(br 117
(pk 8 27 0x25c99562e43c91eaa2dd19cdbe72fa4c17688f52c3345cfa19d705b1d6d827385059be854a05cb6dd17a99799b39f5b68c61c9830485f0b9379c33534f8cd1931c5bb8de1a609b393f0a3e43b180dd4f1294a5930f9d73a9faba78e392aa143a990b884d2733e93418b6f30b8c9cd2a6cd1025381809375c79b056d4c2eb20061cb9ce934ce85c367c499080ae259cd46c8346255b20c9321734ce2e4935f041688b799b2871f3041808ccf332b054aa14f9f53f1d7cae3834ee6cede526b8854c8de2e69428ee5fab16e99d44c85e92a6a670c9361a140d3e4d198c7ab19010064cb3459260632f66319d5675d463c6d85b76a65e64f8be8c50a56da7cd159c673982d9a3379a9905eb8642e68976438110f9)
(br 115
(pk 8 24 0x3f8927e56fd1e35ee81e7c1fb47682f5d05d3567a4c6b3285f99e6b200f3e03c6a4d5d4fe17cb27dca5a6f02a2eb71b22ccd17ef2c126b0c9cdae595b14ca7e5c85eb6eff0aa78190bba7705d3fbf2992702fbf09e737e9313b69bcdbdfcb639d672feb0507ac5a6549a496db43e72c0e1a13b19e20c99b8e638cc077318dbc091731f7e8523d6e0b1ff2728ab5cddfc1a5b3581d4f1d58db5265d)
(pk 9 27 0x17b347cb6098d27cb64d7e7011a252074c9cec1a827eb9c6623da38231eb35fe07bfeb18cf4347af0436fa3d6d718d356b7eac9ce209bf318fca75d06636b5a1ce5a679d8260a324c460efd2e8bc6b02ab03235147bbf6f1cba3e61bf44b4639bd4c4e5f92ab03798c99d02fd2f9cfacccbe4323ea275e65953069188bd6fbdfb6556068f9f36b9860f5ad89abe1f92d56a749b1c9f198bddc174de9feb574f26ffae287e79753964c6df2ae96e7d034527345afcd1e795cc6fc739433f9fb294f45c177391b82fd23a11f6a61777f4796c17876df29317b64c6c70fc581984f3f36be80f6ca9d568ab59e504c1dd05eba577cb1c37a35feaebcb071e844a3a13acebf2cab5f8a3285c586b6df447b3ea7ed71ac645ca1c6637ada99ee5a27b9022c6b1ac0f7b92dc5ecd7056ac2d0e92d117e7182336dd4e23c73e9bc7ae61f46e45d0dd3f0cf9c3aa7fd68f0705c9de23afd9a219bee9ce66771d42479ced61716558fce743b79568c4ecfc28bec11357965203db9167dbf1b466a65ca5b033af987e4fc283da151b0cbb21c5c3a949e3144ca14fba253162314818598f142e324f8674e61b44256dcebe4c7233eb7e8fab1f)))
(br 166
(br 124
(pk 9 27 0x1e5e3e78f4ca07225425917439e176bdcbe5b1e5f9c70b836299ed72902679d3ed928e37eb0bbd2f31f7043eb8627fac7e1138e6d7ebdfc82e52f322be8372eb0d821fd741fba90af70bbf40ea1169127d33cba1f8a4ea9f60cfc070cb9ffa44b45e60206ab530fcea0d6327e851631d0af2db713ad5a33f916965826303559123ea1fa85fa9b39f4eb4e032587eee3e9acca174f81ccf01f7fa64dda9a30a67e5334e457727f8644eb3b889f47d956787e0b633ad50477bb442f6a640e2a5c453f5383703c1767eea0de848afa54404375396efd4ab7cb36f598c8a09458ba02636bbdfc9e6f2ebd242f1c591646e0b8aa6416712ebda2f21752e14a72c9b6ac594bb985e0956f2a62ea2cf82c6bcab947b508dba73eed3695857710590a153e6bd4405acab79897b5ee1a22d58979d509ad862b11d2e55d320d72ae20a810fbbbd794c94524ea5fe8a75758a2279cde54ccf9574e45d17b8be1)
(br 72
(pk 8 27 0xfbecfaba57bf5b4b23d2f93b3cc60726a7e4b50ba41dba9563e3ecfcc64d27e75e950e1112a66b6d2d8bb0ba300e883f4e457712cba3eeb8af011d805d6fd7bb6a7e01ce87c4b67744b62e97da51a0e2335471760bdf75c928153617ef755f51a4d0dcc73722be29556c7d2e97d9900a3136186af6dd573a3ea734fcbf566769c3ea8d0117eacb74fd8e2bd18bb718500e25f53a34b7c2a16dcb70a67)
(br 180
(pk 8 22 0x31d847351e44cacf3bc50ed5e271dc75c77398d1a4d0cf7d5559187d26b4916354cfaa647b7b918942e6746f561452c0b19ef33b56725a62ecd6f7c73ddd4f2dd639a991dbdc9d0e255b3a674ec1c2c2935f62766aa7b3ce646952146e494c6093aaa9dcba0edac2e0d7ba9a3492a548c5df24699dc7e923c0d6cc294c9d9ace7f2077e9185c8530abdbdfb80cba672a0818ba57949f6c2f2d567961bbe8258e3398488fbce2dd198ee76eca4c7b7)
(br 68
(pk 7 20 0xc28a42951ebcd5d4fd7125b453e16ab08ca53f4685b5dc9557b731ceaafc2efe9fbcb2dc9afb2c84257c5119498fe4dbe88a82fa92d96dda2f22916c31f3095e9fa7f9c79dbd38ce2bd56efec353a7efb77)
(br 188
(pk 8 24 0x15416cfccde73bcf15e8d571d4e53ba8890bcfabe85828ed1ce9a49d77b1f4ba1d89c5d53217ee0565dee4bbddcc2cb8d6e235b851f437210217d13d5090594cb049b5d290bc2f2deb33aaa46dbe62a22122eb398599a55cf4fc3701e3e938fa5d61a9c5aee4d41696e7962c53c2b34f2fccf3225335d088489ac784c24d2bc1263bba7c9c21334a4c108e5b694f80f4b361a31f05ab2733354c95efb0490a4c84f9f134595d21085dc22524d412f990a7d4713b842c77531ca4750931cbcd3786923e13a9feb1d8c7ae885acc5a4d4670dcc609c18a2c87df622339f556371e3c2b66668becf2d89fcc659529c5bc298c6e26a2c752930d50fb0a1695179193579bec444e2411098d5413cfb7)
(br 160
(pk 7 25 0x574cd77f610b455c4b22768c298dd6090c70a884c6dfd1b9d5c45681bb717d198f147c5471cce738a34e675252e3ab4676998ece96f0ad5a630498f554e39cbb6586eb5784bdbeeb92c2d2ea388fa31d9aab31d8479707eab3dd6469ecc77b909efb5251c6e2a6afcf37b8afa6d73b3b9aa894c85b4a23ea692c239740ae3ae22ec3128af77)
(br 184
(pk 9 30 0x4b33e848dbae2887c07aaaa2c25323e7466bb8ee370a551353637fd5a3569f5790dcba3dcf6e26757131ea2297b8ebd675f38ce7607ca5516783e4584f3710a5f4d9c1f6168ee33c8dce73eb48237fd5a6c9f7acee35cea957d796886e5d5a9b35d250f5af1a18e2e3bce93f71318ba2935f3c7df71f4cdeb35f569ae92edc852771f4145f5bfe74c63bb9dcc7db886256d512f013afab4d74952f6c71799a1bbcb5f096e7304b64dda37581c568cee71f4a43abe974b2cf07ddcc60bb3c522d5e03551f246f77e8abe4fa762d024ba6740d53334c72745d85bdea23e13bb8f351116117412929547504aabf5318bb85ceaf9f83e75f915123c70ecbcfa4f8f86e238a39d1bfead0f5dcd7494aa773186e752ea3473b885c69f4c82fee466d30ef7617452d66305458cd5b39abda35662e2ceb9c521ea7cba76789179510d0f56dfaf7692a22cd7d5a9535d251365c57c153a8cdf713dca6d99d1f399196d5ecc8fa1f7d8bf8e31975ce23770516946824b2275d692339f48c50a5876e545b41a578d23182cbd6db73a17174d78a0bb99e4a6533547d145d7eb6b6ecd19d6dc76b8a4c27b174c6e775a29eedae697a4b6e7675b1d84442c8dfb3e25)
(pk 8 27 0xaa5f6dc2bc597c374ffcb850bfacdbe136e5db664fc7d42e73666e4eea79cd36f9d24aa75c4668e7a2ae8eff55fa05d3d442a6d92ecc9256882f9a5e5b044bf7b4553344bb0a75a6afa539e5f69f91aa8bdab43e264cddb8498ca890a1e91cded5e92dd29e7f3a6699fb3235325c59d691b69dbb4b077905e50bb76b99d6e85dca73490aa9942bcd5048d7c53b6e5e2d4f1c17aa39d4fdae69735ab4cc964cd3b918ba8a4d8175cc2e5b490958ed96f6ddebc2b9a07237d4fb6e093bbdd4efb6ad795c4ce0f3f7b73ef68b4cdc7759dcaf0b6b84cf347575aa09f49a5787f445d29))))))))
(br 171
(pk 9 28 0x22ae8cea822b42e770aa9aae3884a6f355175d65751858302a5d552482a0de2a143c299df26777679c279693bb7e6dc85148aea45792f6f1566d76f78a9c2e15e90dde0a3035fee779bacca5c9bc5c8b66adf8ba524b81fd442fdb99a3d8baa64bcebcf992fcbd864b6fc34f32dbb322b4665dc2f4663a5eccd24cba179582e142ede259499d34a4b9c8c96dda99cebf2a24b528afc4bedd31c5d19d4d5d444cbb6e4d149d68d14aab236eea463e287042e983f5d1cede46c375bb8c116730bc2831ac2edfb0bccc6730b2683742d51bfac2593314ee09149bb53148f8931f37f49ba3351aa21b93412aa72f61054d8e857b8975df26122e0868de423319d0bf3816a1ded8e4697c242b77045f4bc92af9982e6225ced663948e6aae92e824aac7afb42e9d7b460f590aff398ac333bbc9942ff3eb6c52151362b6cd94efce4293ff2d716018b8ffe84b376e60973aa83eca1fbeaede2153164511f31cd5ebe6b0b99a199f744d107d0a39597c5bf52bc99dc242b98dfbc87f459a52975b6674bf7f80f54689b6d2a62cc705f8f994c9aaba77738db856fc752e846bb550b07fcc186701a9ef335ce5b837c5d28d7911178f)
(br 164
(pk 8 24 0x36c11e3d2c7a6523e7caf7996749692cec10d3cee639d28bc934dd63b1ce2a92decdea52fe7492561d8bc18d7e735c762f94163b42ee99d0d3b9247f68b387c20a38925b661eb29c295e030e3ae3c2a6f66fdadd728acabaed60a9cd34915bce63d24ebbd9d820dda0ba501358b91e39dbf6bed8e933b87ff42b5a22bc344484ce8ecd64489b5288e57b941a87010be18bed1f7)
(br 173
(pk 9 38 0x12dd65349c266b7b4f8d71edd94773259de66917e730b994c2aa173b3becdb73251e4f885fda31d50bb7e0d6f36e5f571d13b9b497ce37a15d6aa7d6fcba29c9479ccd6669ab9f5cd24d32b89a7c4812d4c9b623a9f257cdb95dc1da791f377bf08d092a9a39a3e7cdb713ee885c762a538710e86042e30a2ea9a84a3a4dbf1327dd1749252f8887c68edc9602dec73bd59242caf8378fd155a7c6fe3e2fef6873bfe8ca03ee3785e96f15c67e1777425edc30bd8e7d359cc64a66808fb3eed47bc488bdc713ce39d766dbfc4b61b76abfd27ed253d7d0e1dd336f8a7c5dd44594794cd5808a476eb2192cd1a6f763bc9dd5e25958aaeb15739dc4e5f1e9b7dcefeabe60ab294d19b7f4f3a642e77f2b4796e9f112bd250e0c42ed214d65f614f9d9dfa730abc485df6a7e731fcba452026d0a8ba2b55bc4b741aaa17616f4395eeb11d7)
(br 176
(br 143
(pk 6 22 0xbb0a3eba954098d9eaef0a352600c2f385c4eeb17d4c35bd91bdcceb3df4a640a85549296e439393e2cbf0a46a60fabea1a4cb8974a7ee45dbba6ac5221)
(pk 9 29 0x14c835bd88fdf99a29b5ed2a9ebcc0d9f36e74da31c78f8d2a116479494e992a812a91f4cbc849b49ccf46234a0fb6bc48b94cb88bfe275b9a1a3d7326ae66b3bb485d36bfeae2f6129ee6f3733b51e06911366aee699adb23c8e69368b9b6990d34c0a58d252b68089c4dd34f8bd0c27b760252b32e72fa4c526d94fda59cdaa6de2fbc43571219af948f11738fa022e25f5803bf1749a433187ca57d49d512f697c4b05c345fa54281b55beac0a57f6995ceb88555f94caae64317c344452eb4b0b88e5c9b69901920b8d7b4a51532a997dce4236c95170e6162ae71ea7e3ff47582eb8bebedbf19d2601e71f4894a531e5c57c73945b72de0475f1bf042e6690d2db6012f39aa65ac532a513db7293318ba59dbf7dbae3ce66f29f3d5c3bdc6aeda5311be2fd04d3da4a64e26c5d8a6d39d1ac4a479ae993f649fb0e4990e28b7d5957ee73aa9086ffa5bd4e1d69c7ca71f89c8feb03fdfd516f0a2f0887c8df66fe8a27870349b1bc4dfbaf88b0ef26b3a88e0d02759d59e1633b9cdedfb718bc052653b7))
(pk 9 40 0x6947106d5a995e6b2ac3986a1deef25147152af8deea6b94b9a7b9bd712139ce609528f4ccbccee28bc95e6b555c41adf819f5cd6685d01d5b78f6c75760bf285da663e113c298c07d60927e1c485a733afa2931c852eefc2ef4986342efd951770f9ca0363985bc52eb735bf5f1bddc2aea674cc99be4750df566aecea98a8ba37f355101bed533ac70ba2a421dce6ea1a4bf39d44eb0ba99e74694fdbbcfb837d5d3db76b964c6f753b1d710df56eb557be74342aea2e6b7e77556f63a35e5dfc1aa68e2295c44324ce8bf6bda0752b0dfe9b79471b7bb1d94ab3b9979bf42fa58a2e64a385774cd10830699dd772a4ed35f8854794a8f8b9a8777f5f46ba41af31e2ecce95d8354cbd9fdc0d4ad700d717323bddf2bf4759223037324a9042a4d7899a4b2f14356aa7779358251e04211acdbe269794f9cc3f42ae21e81259751ec7538bcaf17606862227e2417bb7e3ea2b5d3ea507bef0a5d2bc3f5655f7f2acbb5c4e508e2efddba92efea65bb2bc2a0cea2f6dcc6f1c3)))))))
(br 63
(br 151
(br 113
(br 66
(pk 7 21 0x36f90399e0d1e8cc19917581ac375a66cd85d9e956de280fce043146726457707c18e7f34ed9bec345ae72361a351542060bcf9d795993fd605dcdeb61b6808bff4c73ae2a24dac66cff507c0dc722522baeb6790914533efa688ab54e7db1b9c66a899f82eb3ec085b8d2936884be19f994fb733726798307c19c6c5336fbbf)
(br 76
(pk 6 23 0x16e3b6b3c662eda22f796fd6b5d6631964c2c1982cbe1429773363e14d087e03466d6ba59bdf81917560a71db767b7ed7067d)
(br 86
(pk 8 18 0x1bf4685ed55d2773ad26227701f89482566414effc80317928ca17eb891713bf26af3551fa07c9e5a28301bbe3956696fc251f99d17d4176fc187ee97358603f11f1dd9e656cbaf14b5c5fbeb2b1c03bf3e93575e677c8bb7487e6fd9937e46169f735861f8f9dcc7293075daf235f62b328bc04fbf24395985fd78b63f0a1a52cd6a1c0e885ec1c178e29688f5fad68ab40fb336bf7af3673f044a76429933b9267c17b5e16291f04ad9a7e936383018f4d6cf834aa6dd69314b9f7e33)
(pk 8 27 0x11a67c504a19b56f49fb8e35ebeaeccf17b0b5a2370591b9eb6678c9fa966c6034d49f1f17d9e1fae8330fcfc4b2356c16330663f423f45bb9141aca2e493e5015a85de5aff2d9ee41d42630b1124d94a456652770f8345f88a994d19267d42998292b4ee03d3331e84e25d783fe44f95aebdbea14f90ad776ad12825eb0ad49e784d44ac631d4256bcc28174f81e786e1f14efcfa3f4f45f67edc374a90eaee7cca7dd1066455b6d1a4bcc67333a2e0feb48db523409a3566fdf70c9f9561f05f5b8ee96780915f5e46704dfd524c609482e15e5b355d7067bf24d9e53da6da3337564575ea6770657488657de38a408f219a6ad9428081a4dd7b7e9fba46e6185aa86ed963a7efa55a6606f2291f533c566575c5190662901d1e7))))
(br 117
(pk 8 33 0x9b0a0966f9c44ba8664fc52164a7e73b1e9d5d2c88acd064299c931a4fb1d1ade228bd98aef3e79577b1bd8c9f73d099bd929c5b8b574b9796523470b14a992cd6834605c96064f679d5bdb65e244eaba47c906a7d4f048d7345ecf6eaaa84ea292353a1f76026afcc3ea331a4915bdbdb74eaaa29732ab376a29d8f2417b3f222e6d4da206876ece560e1b5a03cca66fccb2b53998e2e7d6ca598fb0a149f58ec65b84a1782407ba5a2c33e9dc33462dc588b1ed685d6acd9144a4e8128660d01e8d0b3e9356ca368d50a48ffb55749d2fa367449a28dd4a1a72d5a20d0ba9c2cea2ed9bf23e07f747af129249a139dd41a23b53773c2df1d0a2ce70b0656f4db2db35a4fc549eb)
(br 115
(pk 8 22 0x268331f4944aff4789d15aaec2e9342fe9d5563a8311bb99b3abe9bc7a169d41aeb359adcf1e6b29acdefc03e589a3d03ec99e7d04d387d6fc2eead90cd9e75f8e466ff5a596dc7516f0ab5490cb69e91b4e6dfc9e58c7df2c8593166fdacc12b780f32baddfc5e03770bdf6ea3be6c28eb4178505e3c63a349b5c03dd586015b85b9e7bde5a9c2d7d1d53579688b0df9ecde095adc8d2eaf26ec2e3b9ef1acb3c78b29319c05b4cd31f641c9336c2f97e663e7)
(pk 9 30 0x19b29c75eb1dc5fd87e6b80e38c7e76d6f026343f145e21135af07d2507e54f3b433efc2555b64b2e736739dbcab77010b3aa30b39e76bad1e0d6fdad3bad59b541577ecde33bcdb2730713e8a7701e650b46d984a2645d8bdb755bcb2c81d4e75931fb3ed93a92d9b6bb9de665010fc2de5b3d4f420ccf416fa2d00b4debce9da4cdd44d5caacebcfa9943d5b172fa55b6a9cfc2dd2a072d6f3af646d536f33632d10ce9c026d69df8f576f3e8b743d39321d4e8a7d6899f9c17e40fc5a99bbfa936fc17da15a5e26f3de010e255a873cd1263ba8cd95995a7d188c5a9f86633abb37bcb3ea9c7af34fc686d978b6331f1b4d65b99aefeb54385cdd6bc5b67ec0acf05e63797ef22ed568dce141f3ef3d1af2c8d9f9d604ca4fc56c9f4c75933c59f79b1e8fb422325b9dbf774993e5e75b6eb98ec16f16948cd0b927863d3ab3672f6ae8654e6908f361553866172da87cc0e9223a60c0cc53bf575fa2155ba475c7035a8b47546739d70c59a16b88e34757d1f64d3306623618314bcbaf49a9d560d03bf5247a9f1287e030ccfbd1026ba06c9a66dbb7ed710aadfae93ec5118b1af64059e6f63))))
(br 101
(br 166
(br 124
(pk 8 25 0xcf3a5b6aeb378e2f0361985f4b6778a2ddd43ed5f5816eb543ee1338aa16fbd7914ea56d929c1ccf0dd4e61c73a89d03bacefee3285cead90398c2d86ebda19cc7da17e4a67574a7de518d9b0e3aa9d41b919f82cd712cd6c0e0d2edb25fcb02cb8f71be82cfa8ad9c9f8bcb453bed506e9f9b39ec8abe36fc8076d8596ee968cccdaaaf30b0b9e77f9949f96f847d9f01c56880c7c29b5ee637591b05b20735a63e92567e7d29)
(br 180
(pk 7 22 0x567db2290b39aa2efed981d541208a91d3c8edd618dcbbf8bb398adee11e4e6cdd6d9d617578dba2a14afcd83041729d9bb496b01b1c73fb53c5e6d88f94ccb6e6b1deb4cdaff630998a9db664cc59566ee7736674a4abdfc3be699d6b33adb39a6daa34f013844554e6c29ad64eff24a898f9df7266c7464297f214ed9b339f6c74c57bac3d698f)
(pk 9 24 0x1b72f0bf8b3cd75e133b54ec4d99d6933a92cc85efadf61b3d331779d1f4a5149a777916338aab6cd8edcae947853b5cd168388dbe16aa17f92a9dec826f375db51e0baa7344a69334eef2e4a33b1e9c3aedcafd106edf36e6dc74bf936d38ecd1551df3436755d5f4c7118a10bbdc40be6c4f537dfb9eeaadacd98fe4cdb68ecd6a61d8a877ae6b88edb056388fb879d09e5106e5717566410afe776bb36a23eae24fe9dee99a996c763ee8c288db3491454eeb6d10ba5f60ae16faa92561a9934bf82388a9e468abf8471edb775ef8fbb2aab886e54e148ac79fb5a42b1c5ccfc310b14bbce84ca2b7c9699bbd58d785365fc52460486f331f5dcaad784584a6fb1484b8d3985be225ba661b9bf5d3326fc93a9be2daa6c94cca6a6ec2a6b4f7e78e63a4aabae3c2ac25e5afe2fe526ce99b5afb6faab71edc460df099c120b3275451b9159a3888e9f97f61bac5a99a699b2daa889f47b4517fddb2493b0bf96a2d588a7d5b16612dd74aeb6a3185540e4d1373f0b66c283)))
(br 181
(br 115
(pk 7 21 0x164d27f1e05fcb9302f1d18deb24368a98ebe45fdbf79093182e79babacbfa4d4c0cc7f601e651d9f60e5c639ede475f153b3a6f31a98bfa5c8de4dea6a731acebf96166cd5c5a4d4fd566fd267b109e4765e5c4251eeb68bcb619aebf98cfb0b132a6937931b45d653a31dd44d53efc5b8500f8f37e2e591afcb31877d64285cb2eb61b782e86d17d)
(pk 9 24 0x5331dbc09cdb47c9951e149e8b467b7c511be8c7f3423b0a606d1cfc27d1ed560bb791594d16b50f582d34c73ed0f64c69319b31f0934253efcc2fc9d2d78a93329ae5a0663b65a26579509354e5b97285f40d7d7042cfa526fc3760a7ea114f1fcaadcf7aba8cc7be36e10f35bb536ffac495bc7dd105c79d68dae63753767962c63f955ef839560ef1c2f6d929848fac97218be5992f5da3cc7149d53fe930fdcb406cf1ec67638a4e62f0b7359a758cc0cc9dd71516fd9a736ec3717884d2b675a6a4b96c374793528212f36208b7e60b07067a2bf99e17ba6e935aace6f26f6b89b9b79cfc6f6416527fc94a75d0541c9f8b85856660b785ede6d9297c2e0b3dad9b7d102a6ec1e79c940c1d7570bd8ce1732b470b62dbaae9958459fac97f577937b64e5f2c8b4c7b398eae1768ccc2f2fbcb0cc864d398ac73977485cd6ab36fa31e29d422c0e3d32b6e9f8cecdabaeb2b436fac86172db759b79a385))
(br 184
(pk 5 13 0xc2b61b854aaeaeb49852ee25ed710ccd7ca0a7ac24d1df117d9b7ab)
(pk 9 36 0x1839fd668c285d3ec705d0b17099ed10ba314fa3be67eb8dfadf986fc26175498cbbedf85ed14ff92302e062a6ff0f5e2d838ea522c16ee232234699adcdabb2f9dc458e10f446f9982437258faebdf8bfb5ce74e66c1b1f088537b45336b70c15dd2fbddd6976505d5db1c0c3370d949e0b267846e53f374db7375a63bfc0e2182dbd3534427a9c28881ccf5605f0caf6e84179639d427a4ad85bb36a785a9eacbfb1cea5b6cc547563e124b465cd666cf1bfcbfe495edd6cdbe170ccd5dcd082c30135944bfd3f7d21804eca8b446779639d4d65ba61ef77545fc02a71571344244c9dd26279d5e2f24fb6e529fa9d8e19fd8deddab05e53a09332b8bc43303638bcbfbbf98dee4b9151448651d24d73493c27d3dbb09fad309dbdc01cd8ec037f90cdb7b9d58ef10cc0e98f6290bc0da292b66ee1cd7ca6894ed139a5dbc86a79ad25b31a7ac5d8a43ab782cc73ab78f5e22ee9dd2d1219adcb84079f0cc07219115e0bf5d590ee502fb3b8ea6968b9a1995efb16f95bb55889ac06a86b60e8a7caf117298dba7755a71e3660c758f7b85cd603df23fcde4cd2bc332b))))
(br 104
(pk 8 25 0x76ea5fb5e23788453cbc8ade264125fda5abba9e6dbec11499a19815da9d51eb6cd8b571378997e97d2c3aed348678637ed2fbad2ef3850a1f6cc5a16fb63a99a5e28fdb89a4b2ec1619ca954159ef81ca62c675098cdc7856c73f30e6b6171e0acd26772fec75b210acebca6cda4753d24cab5b77b85464a210f79e5a0fad98df0b785db6e1830096785dd69cc31e16dd60750ba956827048c2d37d536e4c885befd4a9f45266867a2749f67caedca3d02ab)
(br 96
(br 180
(pk 7 22 0x35a791eea96514c6cf32e74af39b94ccb363ed50ec38e13cbb94e844ffdad54d428d75e7755eb1d7852531de4ee523bb78c832aa737d9dd426dbae3c2fe6b37a858233b20cb36cf6134bad4c175417e4165244067d0480f749dd866db5ce6a1463b8cb6a6157afff7)
(br 166
(br 110
(pk 5 15 0x136c7c2dda7d6bb31135ee4ad10dde6426350985b3843547d94f5847569a30a538b)
(br 124
(pk 5 19 0xf79b71b685cca6d75e7983f757e25e8942425f25e2e123217653e3e8b3b81c7729)
(pk 9 33 0x4616d22b44645c76bc46371f575b9364a779984da2d412ba124d26a0c33de0e22fe0b6cda996f3f63e1856cdd667d5019f56b935039de9c1f29124899bfb1d83f8429d7038b23eb4e23eb136a8d9ddd993dcc70949117d834a74536a89ac5e57a7edc612a347c0e16117717f1bbacc7aa63e6a3ea6bdb4840a385ad2ddf6da2b4370632534bac3f1784a8d1081c8d3e03c714eddd253b5aaba26dc6ce8d0dc1249dbe163a285fc21ab845a7610a4a10ecb5c0e2a9f51601edcab8e5e118fb5e058316c2859c1a14c6aa2fa70fda2fa5524d3b740e3b0894a179a3ec0c0793444978f8b7d78f53e927d8b0bf8bdb74481bcdba44231644be917dc5b53479eff75d03ff62fab0dcd6dceef73eadc6cc896cd78387d46234daa0fe898e760847fa407eb0fa2e9cc7030186e9fa376e4cea8cc8f95458a8af9f5a47d0fb1e7c8adbd411335c437a71da358e0b8b0a099a7e69b7144db536d25a7c4c87f445a9b73b2bdf47d49446b3d5fb8c0733450545d8ac7a5ba88fa57e6ceb4fe7c0a8f9322feaa5f2ddf68adbb3c59093f3acec218d735c947d851f62899d729837c7109f45fed50b4235c2d158e857d0fb0fa40953b71bad428d6dc8d3f29c39d)))
(pk 9 28 0x7c11a747b5be28aeb2317c8ca5267d171558f231103a48b36fee46b7885466f17da21b9bcdbbea29d7ee53d30bc5b77094cd1ce8f9141c7d378bf3326a092685ea81dc2beaa824be1714eb85e5ae6d505e67333b2464aa74537aba171485e0ef16ea9e38aa4d31a9edb964de2dd63eaba3330a2cb797f6ddd68d1e7d948dbbe87d4f0ba3c965f3c75ceb1edd79f73c1bb7917ec73f72295859efe6530a8dffa94ebf575e6b38418ceb4412b8b6f8554c7e768875f5c4850d4b85ca7f72ecaa7b376e60d492cbc81ccdfd85fb737bac151733b6ad1daf12239acbea637f9f30eb8e644af3b9085fc197cee01afe3e23290fda26f5381c7a8f0dec76b4c62116d9d51bc3ea7748a5d6aa53e787b9b2583ea7db8b506735fc4d7af0fca62c14aca3c8cd65ff4709d7e44294ca60c7c2f6fc2776c96e93038c754082d26f46b64af166dcdbe16c81d4820bc9ae16de3c066cd67ada2fa2301e10b136d9abaeb148875c37d0bddd2c12c85b652607268adb33bbcad7cd6c6ae6ec97025bb25b9ad2631d979cdba0b926b0bcd60d497357f796bed13622a6d1c3)))
(br 176
(pk 6 20 0xf1852151a6b0946730be8dfa0885b73297c79cf32a7c128f37948859f4d36e6fa71906754e9930b5596ea12fc2866f10390c42d98b43e1749b76632feaaaf)
(br 184
(pk 7 17 0x17d9e638bede23ae79fd46fd92feb8914dec76c8765b7d31831b2bfedc8d112fe617d35e9f818940a9d8680497ad5b5b72927c0d7f2dcbe6f0dfac2963a2bb852c2162dbebc9262a34120d27cbc0771359dc7cfb7d2cedbe123019ec0da116f714681c2cee6f6c83fe49feba88a6faaf)
(br 166
(br 86
(pk 8 24 0x17f9022b38a3d4fb64251569314895ed775a8466418b4f2c1f8b05b320540db73a026b17a305a043433f904a57c698edf5e9054b6e917e1c2845df585e69333c8ce9fc77705aaea86bc67f2c64563afe032bcc76653f575b319c2987eae9cdcb8f5611cbc07b0d188fa47ce680b5c8a0c5365fdb21645c282cf4af75be82bf1cb6cdc29f5d61f19e9cdf33c47c73411102593f51822cc8300d991f19ff65b75e3b6d7e81c5a1f2333847ac667a4129)
(pk 9 25 0x33263e742746e459fb3d4e1645e684aa825fdd211e6948592caf77bc5d87d513b99923669b32646716edf23450dd9e0cdf1698f426300f2229b0951a5797f678993bb9aa7ab22b791edafa37f58ab11c714badbe31858a6e254496e697f8d0a75c9fcccde1b85a638fa7c523b6798fbefd01afe1717085217c68bfbe97ceb67d5852d9d331d6cf5fcc6df09508522c1f2214826e26f0df6e08d84a56ac377bc4db761ba2aa25eeb536780edee905e534e690bf2371a347a9fa7cb7c2fb234cc371afa70385f9e27ed9468d57525d6073ed082fc95d46a3cca3b7d86e3e9598991a3e12fee93f5bc2de4af03c58511edba54de0931e125bec3703bca84eedf230138eeb6791acfdba66066f293f4ee6f132c70a30a7eb329537594fd8f7b8df7d6398c190a0f14162945795781))
(pk 7 19 0x466ce31e3a4c7a33b66231f31c182ddc96742a7118cefa6bc514bacbf8b51998cfa69550fbdc3d1636a5d9a69062edb2179a42a3da5d4c96be638a4be6691a8f5ceb31dd6cd1356b895accaa4e8cb513662094c7e79d907f0a5ffddf03317e68f))))))))
(br 77
(br 151
(br 110
(pk 8 29 0x5285c2a73532db69b7dd74a9c0217e733db6b531cd3e66ff04b5398389b1542538b3ab6613fc179ed6b42d256bf603949d6aeb3a2b53619d51ee51761773bcc324b6ebb863dd067547cd139d3e33609b6a127d82d7fb29f666bb7e8ceb212afe95459bf8a0b6bba89aee23551f5f248eb55bbf7381c03aea1294a5f62dc587ceab929c2c3ed7048aa42f346ae21fc72fce705f6b7e1f9cec6a129ea8bf2d7f5bc12a7e495d22ec2ec729c5b19c945011091)
(br 102
(pk 6 25 0xd9d75826199d242ed11f0689d6ddd6490fa848d6a6b4796f3e31b79346fe7018ea923e96649442e7773ac69465f31a3dbb56da159fe81c5a609385b3dbf)
(pk 9 34 0xa12d58cea5ca349a526ccf8276b0bb0c5e122b30dca82ea4a80ca0a7e2ecd2c74b34d05f8e321eeba2fd5b4475e91d5f5e68d4e364665f1766aec3047646312b0dbf138374b446ceea031916f6e523e8fcd13d02fb2dd2ad47aba6b0ab94ca7331c333afea2b32dc4e87f3e6ee48b6da3981e1f89c2a8f35aade589d49a63a9ad6aa7f63e55a4e79bc5a2d80f74c6ddb5aa7ce3cc2e216ecdb0abcb4b3469cc5bd69bb4df6ab0fad4889d2dc1f75509cedefd1689e4c4d6fcea924496c7ad10fd1e650c8a5262c7d03f7991a8c258e04cb30dd27bf168094240d8eda7ddfbec5a9326a2b346a69ba7a49b282fce24f9dbc7ebce0d4ff9602e4e197973e6ca7e7d463e09bad5393b5dce2b3498b07c8dc73b9bc7a9f1be4d6e27ed4370c9f5ae02dd24c2cc3e894128cbfcb6d701d90b678358c06d90aa496cab5bb52834e6b567a7cc631d198c054e998353e929a46a809c101baba54e7d3c4ea275d2abc736e321fa4a4cc623aa6f1af9c041ad707027378bb698c8eab66fb07ed6efc6b8d37e9a1103c0bf3935b36d87aea13f96c1eb)))
(br 101
(br 166
(pk 9 33 0x30498c0e6bcbfd611460495dc7132d11905340ba48c074ed909268afa8f53f0947d44940db2164c8ca4409a82e931c4eefe4d6cdd2469ab44d9df4374db8353c562f0a8f69223aae75f5333671d2a421f51b5e08e0c9ab34128899ca78a76b7985f3a161298dd22125a7e6ce6681c7633a549a99f357f08b32009a7c247d77116e3b6ba7edb98cd7b64be8f6d0b7d81dfa520b35a4946ede0594ee3088a634c2a6da8f06e7d5fc9ae90fb85fa925b4aeb92c7d1681a84eafd6f0ee7e618d1bc58a7871cc6078a06ede9fba4d76dc73345ba89b4842397d17f4b8ba80858edefe44613217aaee45578a8abc57ccddfcbf8f457e3b5c0f7c531e9d711ecfa065085fdb635f4c18f4a7c179a34d635bfa2c068ca7db80e3c8f578cf068d2bc96d774a847a6f23017333dfa68f8e6e4a71f404de5f2412f12ce9cdb562faa9959e1666b491ea844eb1cde1547baf2dcabb2e919f5665798b45e6b74a31d8beab6ecdef76b7f4ce8f4db02a0f74d68d7369cfc8f6d530197fcdfa3cc18a9146e8d00d4fe617aae96ed6c2bcdc86e63dfada6f36db7d185)
(br 181
(pk 9 29 0x7f2df5bf37bc2524f64c76974927ae494c7092d935fa431db052e37f589c1501e06c655fb1871de64d50bec8cf3d931f05861ad828f508ab19a26f79e78ec63d51717dbb379a7ac2fc91a1e81bf5bdae730b8a37b3c7a8d1691b1cc6730389dae1613bcfedd47e81f1da2c35393407753e8253f1eb7e171d81a4dcd0b2d949bf14f75064beec075633a2a2e3a908d3cd21b44970b897562168b6f7116c8c423301ca57f06663d5348edcd16d157cc70a8accead8ba49ba6d8edcc5b01b997f8f16df48d6b9f55103ab0f7ee0cd0c15032f978e655925b7eb0d7f8f5eedd9705746144294384853d575e5d79db94e5fd149bdf68f2f92edb0edacb60363399e4b67335a31aea8061de7466ddaa0b9af2f114a9eab1cd7d55b735ee9825b1642a18e7ee6dc2f46982b33d0191d57977)
(pk 8 32 0x29f8847b7550b35b7875975f148db55d7493424ba99e943d2073e91f0a8f1d9f7e0c75652a83ba51a2901a323f648f93298b6ec0686036680df56c7d83c7d0aee8e66925c190d71334966f41ee68acd65e3448623c2a7e8a63f9149dc56105557f9bd57fa05c797c5ef31ecd2dd99a6ba88b6331b79725e48bc0e6b025336da2026b0ba0f55eb479d47dc39a9ad8755b69538a5d28d7923cbd7116c66226f0155f28b385cbfaff1ec56062953055551a4d40c522b73578a7172ae982e962ec0d24abf75c5e26b4662f6895e296dcd65b4be185b8a932ac8a5c27e2e97c36386679bbf97f1799a6f398b5bb067d2a3ad857d8a4eaf26b15eb90a153b0fb842d145bf27716c882a2e6f399ac765fc6fab21)))
(br 96
(br 166
(br 123
(pk 6 22 0x29c5e650269c1ba42ed10133ad1e680ee21df5e17b320326c06425b2f877ef8485f2073440e3c06076f23)
(pk 9 41 0x15e5a96f6e3e4d0dd19874d9e9f5388d6c7de4ca3ea4d5514fb92bec44d367baf539990dd1a6ddb389d5c46dc18391036496a04b5f7084ec2240e4d5347b5cd01cfd47ccaa74fa36147a0efc9876a02a76ccbf9388c0953b3ac71f0dcb42dc28187c078388ed4e292680fe459e63c23293efcbb87d4424c89f80d3f470a0e22163824ee0948a9e66110b08f6e06e4a6cef77487e4d47c4c8f40623ae74bba9da29f47be81fc75a99924ace98d9e4b16a0c1c215fdd2d10875d330101c992bc7a8f6d497b8ede53f14076f2a24287db7639a4dd216b4b72f1335ab6e09a729f660e2428556a4d75e1b9f5b7a8885b5664dded63815853b0ec841b8b10a6ded55117bcc2dc7a70b0713cdb53f6b4847c85376ab56e2fe2ffba850fd30609e9c43a242eb89a2fe42e694933116396ef72d8bf876372d54cb72fb1e141bf5e4d0b0642f34db9f42f5c7dd1097b5fdba5f75efb2bc3b8d2136e10932525385f8fe46b01c941e3b2bc2a4bb696c2bbb24d3b754cdbe88fe74b89f45fda244d31490ab6fbe936e664929a5cd33e143bebc0d1e138b1a55e2204f706e92a2b798ec82639f4854c3f74b451e1))
(pk 9 28 0x631cbd62734b5a0731bee9c85a68a47949ad1675afe0fbe91825b7f9708263fd42cbd9e8f2a08bcddb9a48a5e57cdd1735853a23dcbf715445fece674bf97f5cb8f340bf0e8b7ef2db8a5f68f4563a7e57e0c2ed7f12143e1727b40605c2c9b5cac308fe88188fac845f25cbed445dfbc885dc8f2985bd6656c8a42d8fb48cc6935a9dc0ede07f0bdc8c8839af85dbfc229054e6176fd2ea7679a4474c115ad4132b662f1e9a54f08337fd606e51b74ee6fe2b758e72e0c3d5ab29a41f179dfc768a673349ad4eb51f7b95e9352882308825fdb459d622f2f136ebfeb85e3f10b6be6108d9ca71f75f8e881f01c280f7e03eb0928360e39f709bf34b3a6650aefe1f503d3367ba5b2a413af44c729790398d26778f5b1bb734e66bda0d496ccde031513617115301976d6b5da3867d81))
(br 176
(pk 6 17 0x42a2f88899d8f5b4ccd7aad3e66b9a02198be453e934be290a7ecc2466b5336f9a6f22c78af163226a17f45fa5c11f4af213c853b733442853eed06652bed5)
(br 166
(pk 9 25 0x2931d5e13c2bf48b9e14eba32963bdc370fd0a168be42247dcd0dd9e859f8c7295b10a1f2db34be9526af30dd14198f5d33e9c9fb7a3c274524a6f3ccabf42974d393f1a031f1bc1f3b163ea6389d9e2957e12144e8f0b2bc3e2b32ad3d058a5e55d53a3c3f0710a2741a5bc70dc122fe52022716fcb3c4ca9cde3d47d08520bf21f773c9bd141f294953a3c1ac60187ca5e5eeab0dc298a026f428b7a111bb9116c2a6b1da3d4ed975e6bd6a1da242c3d579bcab4ee225b8cd9d15bd9568a47cb70398d42fa612fe8f7d889dcc647d663954fa5b60954d8ce4504a8b516e92d3f84c7466bc1fa731ddc92539d758c716d676d1d995ba0969ddefc22931aa99930c90a4078ed826345cf2a3b255eb1dd183027c7553e85d86bfb9295eeb3327731e2811171f5c7714f343adf407ee4b2fe16b5e24c204b76ad35e3ee38c2a4135d7f1eb7b4cdad789aa53cfcc79f097734f8ed6ad69ade249fec34757a3ccac767f96557586889504c2fd31e7e2f52085bdcbe8d03825eb8a3f5e254d48203178bb25b5d3f282eb2f817ab0d470a674473e290fb5dee1633f94d)
(pk 7 18 0x536d6755428ae4da561365cb999923b34623635385db32216d73a16234d419565c07d60d0a40c8da425f779d2d4ade661161988b665e3babc528a0d0adf8bb0710821fbcd9abd9d330b795f0bf0a0b452f9f70bcb6cd26291175eb9d65b8a57fb3ceb46173283e46be11b1b66d7f46106f216298f))))))
(br 186
(pk 0 0 0x0)
(br 84
(br 151
(br 113
(br 166
(pk 6 16 0x272119aced58bc042716926b4f6a39a507b367317a9a662745061481d38cafb4691e79ae6eeb54c0614696b80f9)
(br 216
(pk 8 22 0x680bf574b5b150a469f7495a06b9f6e55e413718ad692ac6e7ea297dba4acab15aca0ad0df5a01f2b827da14f1a65f8569f7ce9f069f4562932f61c4ae4dfb047caedae7a9f9a5e6520b645b7b24487e657486e167d1e3ad8a03fbeb142c1a2f2fd55351e3820d010375c2d9e772707cd9d4295739dd260f9484e1ad7a714e330665f0bb366657110ba5e7247da6a3edbb7e2b4219517602fdf2108335f0f6870677f53e6c0d690fdbf3e87947b45ad9a7d273c198359bfb33f5ab50bf06ae25f1701ad25e066b8f9e93c976496ed4ca4d9b03b3cfadbae037ca98109)
(pk 9 28 0x17ca8b947bfdd72b0f79d72a1c4d9bf5f1e89c099f199aeccb779a9b7c54c8534cfa0f79ada85217a6e6c69b88cd170cbfafb020cc18cd4bf49532ddb750ee539b7ea6d5a4d456b3602b881d58caaa27d692493bad90b17b5a2fc2fa65b4be6d692142c8c45aec146999176db0085d9e66d583355c98dafb4a81dad0bc56ccf431e41f110e337ea996eb5a2ec5f8bd566349833174e33b2424da3dbcaa266419b34690253ab0d204c1ab0fcb6d98d29cd7848bb78efc1edafb23486819c3b68564817257c2fa64d717290660cf5c05566dba2aad4e353603cd22fc4e983bf1a45d9e0ca8a2bba5884cf6b4e6d7010053571267ead336fac10499a334191b0e36c2818cc1f178bf3e999335fa0929a15ae2bda06b642824b4522ff07e990925b764d558bd07a1c22336b99b8516c2adb025ae6ded3360764156d41e2fcce97b5c5da98b5caa644e7b9cd8a676dc405561a14927ae0f868bf13aaa27451785bf5e456ab6b4fa069a8cec28880da88d77f034bf364d55b5cf3022d43b064b57)))
(br 117
(pk 8 23 0x1821496bea738b9e73e4b314144819b6d6ad52cca42fb253eaadd205cbf6b628773d8b285ceb60fb9c2e161d9eaa35a1ba3d0e4b38d36d4df6d9f38aacdec9459147d9e5c40ca7a101b3492de9fb3c3e16534c89a7d12d4e46a48f464b90b2aa6f39269a834ea4ffec291f2ae28123d4486eadcead97d9bab68de71c49121f04e08ea8bb30a73d9432d74cda25ce73adb598ebcf7aa9cedecf4fcfaab2685b184b3a64fb9244854d982b7bda4cca16523d27ec6ab3eb59aad1b62fd1a26866f36c99c19b292cf041fcd86726849b392c0906b3dbacd94889a66b62812a6fa428b1f43eea8c6b582a135f9d6a330bb3cea2ec4202c59f9)
(br 115
(pk 8 21 0x3366b8640f9cdfd399d7abba99d9266c3403d4e5a6f29cf2c0bf5fe67d2ac0c9a33ce771f45f553ba92612cf069cc752707aab539f55d271f652487cfde7f242a6a17b7935b69e7e5b5afb1dd979d9e1eb410167b6efcdf8683f334dee606fbfd9214ce52c999efa0e37e5c47e7cf306f126a936b9b39bd0a1613ba82df4cf2d37e851b3f92d9ad166be710a568cd18d9170330b4c9adf6df824e60d39d1b59817e79f885f30700f9ddd9e0c938ca3b83f93cdbf79235a834e6274d0fcb3ce96dad478bc9a7e8139c66739d7c4dbb206466f559f4463ea70b9468fa7e7d73938de4d93134ead9b5118b63)
(pk 9 34 0x39dfa36a3c10ceb6ebc7396adc8936839567a9f8d7e9b644a7e7d4989be2ce9ac93f36080f39e843379039d6ba16fdc28245b7917a7cca73069569d40ed749d39cfb312cca5dbb5a1778b65568cfa8a3e0cc3e22e0a36b808b4a402ab127ec66d73ee29f53f678b5ce4e30518249a7d0639c64d6fd07d0aa64510cb5d5621d69cefb138b82e0c17536ea99da450c8a40d3ed90b88406d48d5b6683e03b6f3a7c19832d8bc9f2da9b6692a744a3d268d0107e2bf40ffdbcc049cfaab6c8b53507cb6657ea93139f55d67b653e091f8372190ba848dbd972a526b687e15f60fbabbfa49e5d333d569cf9b33dcf14892d8668396c890366c2e8d2167d26f2c1f7d45651a67e234d44d1f8ca4e291619b53f3f90b0fc5aee42983fad680a7ce707366845a78d394f562f3e9567d798bcc485c1a213cc91e8a5bda8464e7930bdd4ee06de23788330d7966a068c9f47aa7112fb1b916b5c4202ea0fc925b3cfd6f63))))
(br 166
(br 101
(br 87
(pk 8 27 0x3af1115234e2093980f36f26b1e7bbd6bdca70ba63cf0a16ac55e6fecdf796b50a5b7b90baceba42aae3c85232143dadeb3da23308b3195eea5585b695e6e4cd825e254e57abafb4794cd58b8cd3b1e709380ea6ae88e3b6f98d1afb6ce490a03eb379fd17f6fa15d79dcaf2d0a62fd9cf3f22d01e3b0472174ef82c5cd229fb3b7c099b05b788818b4efd787b0a6b3a52c8f2f2bc07b702e14df05cb34fe111478bc8c2d9203dabf8a82bf9d39b4fd3e1bf5b150a675a4af2176e8d7dd5ee8761ebcdacd177d1a6fecddfc2764b365b36d75d798c0e0b8d9070a8d1e75ffafb3f40e1da7c848cc7e407235c476d9a280fbe2c020652450b1497f7723de66b082668591299234a8a4a64784eef2fd6f2beff)
(br 70
(pk 8 33 0x11d6db3038f4bfbec67268308242dc40475a780f6e632151a54aafa2d1e60cdca485c858d3ecddf9eb8c68501adb3205d1b0a36ac8d217cf7c1e96e15513a6ba33bedb32be28a7753ea351420bdcaec28591154bfba85cabaeab616fa2a6a55168ced74752d08f9afe55d705b32df45047ce8b82d5e421f64a7d4e105b24d110f7e6ee15d21248153d52aa6a8f78dc8ceda7561230dcfda3cfda89553f852e22ed7f27ba148be62f3a98cd791846a8fd8be4c2176caa9188ca9e5dcd9556d7d6f)
(br 257
(pk 9 32 0x3e8075415b90623459ba8fb2a498f780d18413ceaaba0cdb558845fd1bf4d4e8b28b39517f923aedd1a7b912380e031d85b0b6d1677117f0236f459b34222bbf7a9d2903dea747b549aee08ea75bc7bd166d69f4de8d117e95fb201d5d6cea74efbe6f88c5124edee8f47bc8dfadbe46e42bf53a1f6ad58089dee2e2d1f42b72465b37d16692a6c2f2dfa8aae8b42c051a3730a72bbf8b66f11c54af2afea3c6f13847df922dc2806eafd1d4edb22785c55171530bec464915bcf31e1b985a2cc6cdf754d6ef985b60873be4fb0b926f3cc516c89dfcbf82b571e232dc295365503a3d078f5ca270bb5a3b55f99413cc0206ea31d742252574bfef9bf1a26b6a9b7ddc494b42e30c9b88d92966955bc036f2bd4ca9a4a342a2d3340eaec28a66995eaeb66658a017bf9235145b854f95dfb3baafeeb3235e4935d03859fa2084ec517f3d985d4048a5a4fe1485f33cb650a5b669e5dc16f2776cd4e2de16f0d31e976b556440755b7c9eff)
(pk 8 25 0x45f6f377bd84e5aa0c295fc75db8bfbe84d06ee8d2bd14134191caea36fb6b09994aa2a36a2f20ecc94d26dd4d27768f3d9d99026c8cca9de622ebae0ce47149997b9ee7b2bd3f136a76d6b88224d52d1f6ac3721b9030a1d4469ab6becbe79bb88c8836fb5ccca34af01b5a5b7e95e7755d9794521171db8b8442d5584eea8a9985f49314d7173a9e615bc295394fbe26c02d23b05f09bf56ef7aa227422ea16c45d29f98cfbc829aa646bf82213b71dfe54758ade26a55a54475fc75d716a35716dcdf54a70ecd28ffd6d333e46d96d512a2125e5316cbf8f554cd37833f67efd407b717ae2f211b475553028d854b))))
(br 81
(br 117
(pk 7 23 0xeabf941c23ea14fa599f4ebe1444c91377d5d1356a212fa353e528a4fdeed9809f7b725b5d87c8b55b3af16208892d41fccebd561642b2b780c8b6a16ee0fbca14fab719d7732f62bbee6e8b6ca4aade4160e4c87a3b8380eb757557ad03d750950a0d56468d1dc340698426c832bb242ed7017baac0e7d09)
(pk 9 34 0x27e9fd086e6bc3f07e352ac29f462dee20bfd03e8cb72d6cc7a65059b38341b92f0a693f63058382c8d4e6bc0eea0f935d2ab6cc7aa103a7d7f07d56b51092cd66bc8b2cfccf30907cbf8892f2d99a625f4164aaf2fe14503a842e9f6dc966bde609270840c2de6523189c52f3f205b0aa179b662be297c19ac4e172d8a52412f3ae05d303bf542277998c0aba2f88c215fa893f064ff093f5fc8ac2d9d4102599085af00d1c283e456b41abaf2636500c7c9ff32a0a57cf4799fa153319cd7824c6a7db850c2835399913a2aba295c5e52c0b075303138f5247603c292cbfa86ac065fd72a2064b5098c0fd88513abb6e37eb3f4f8340d6516b649fd080fe645035b0358c3d2dc693f7d365f6a64b035aa285ca4d6a989c2ef3ae7e8a51a46ad80f5d844e5fcfa170935ab503be4fd2af2de0897d453a9fa5e6243d5b3f77444fde16cc5055d3af5b81d42509494c0889171e07d1e1a922d199d91ec2e264ea5fcfa9f9b2426f96c374cddfc76a73ea498c195e6f0b77))
(br 96
(pk 9 29 0x766f64d4be9725a9b745c48bf97c86a0842d613e48b62adb9d1f7e5af539545321513db8eab32632feda22158f97d4ed215edd4d7bde01ab318484fb4d51e1088b3a27a7c416c99949039af65aa46da15484d9ceefb11258822cc6a7683711559939466420bee7c9649026ce9f97f4d4bc67709250f806bf3677d935141f2f3efc97f538bba89e446443ea7db94e55370a30aa96c9289b0b0135ea7a822f47b6e1b8a5141984c2634cc42d93718fd533c57d55346277490a47422907e28fb4f9d97f8f89db216890f5856e0fbb9682c4d586aeb828cf9ad1f109bb1763b4b92e2a0735d44f3b727d7129004ed2c16b65c47add312afd2e735324b53b97362a39d6e92c76cded6b8ddad4250a6d91b5aa12141c44948224ca162915dc9f3b9383f319e3779b5a294f81c2ca18a776ddbc79b65198d4e77f7d3b8c6bf85d1ee659e53bce84079cb54070a397ccfa489d18f68463e5a23d72d4f40700b3a3d9f270279faab51eb95d2633b11b793301da4de68e772bde52407b6b3c5a3b8b5d)
(pk 9 28 0x1852e5edacf06bddad3af17138259b5366f7d5ee66b5a175ab76da5f3b9a4a26305e2accabf09c5e6dd3c27b6b58472b298473497c9e6ef32ae92f61055d9762bd6c1791d0a2b57ecda99a410434ae89e2a372a835105d2554cca5e7492521488a175c8a22fb3986a2472a9b7b913c0b44b7b1ea7ea12dc9f8bc8a3d9e75f3ed697c66c56f8cda896e14597ba825219ecd4285b695b910a33b344eb8914ecda899e52bf8aea15fab513c27fb094c6cd3b888a7cb057d5b3d14127d3b82c4e46664adc9d7b5eaeb359b2747db3417ad04aa95e7d31ec8463e9a984bf8a5be6d9250ddca72f68a7767a14464831512f42834d64b0b85fbacda9939b95afe61395543f62255c267a333c5b642e9266d242b9d1acce367154c82a8a69c2e523ab05f9e2925bbde46928f550634888b53bf27d664af07e674d7a59ab8f60633b6556613eaaefa8228eba0bf33f42e8417bdc281))))
(br 180
(pk 0 0 0x0)
(br 171
(pk 9 25 0x452323bc41995e42e09df24beb64bf9b48f3c1fc29dc11b320ea9143409419108d75e66167a4bc45626db30b112f058bc1abe788340e3c75e7a62cc88463c112326a0cbb11908f7228f03e74c2227cc7c5c4efde4ee3676fdb8c8d9daa552342bcead368de66c7caf6793550e101cab4af0b46dfbe9852c46e74522b5323115749a884a76abf85fc6bc7d1b7e8f79dbba82c8ccc833da3d66caf17614afa3c4fc53b47a2ed9b3572bc34dbfb9a8f16d0ccea6ddda699969b1090ada6910830a57cde23ae08b3be603179cc8aa7164be15331926ca03d685fe5bc691497653c5e3380e4d87c5bf13542b7ecf460324817a782c5419250a5edd6f18ca43db343a83f108e99cde5bace958c4b5c6e4a7837b8ac4c8f5bacdb48ead7236fcbfb3c5697469dd0b504a79aed233214df06d735b74333349285b07cf687d0bda3ae136a33c848d5d9a37d36b95e42194d6dda3794921bdde68a772fea746d744d4de953bb6e75efa9305afef3451cf7e01a9dbb6f8505e45b3ae8de93e4170937e63a71e36623b2aaa9a548c5d99a17e0b642ca7be25f8934aa0c10ef948defa6f858a4660366ddd9e67efc095e53542e1fde7)
(pk 9 25 0x2ac6f0bd563b9279cf429ca6f46a66690cf31982b5bcf44d45e1986e8aa627319f51ea787b09066dd0b4e5123e34109ecd916ab229356f1be9c4e3b855ee6b334337301aacc6469dd30bc7b55c96ae23c5eab2452669a53f1ec0cfb2e10818b85667487c4772fee91d357bf3487b4fe1452492f25fc956cd2a8debe3df888d245cab4324852f39d538ac7a954699da78cd2c3d8bc4237272f6635a84354a79ef3b9b05614675a52e524290bd7b783eb8edc2e3cc76cd8a2f670b2f337542f246f3485cc94b8b36697324a584266eab76e9545a0b7b6dd6a5f4b92fc4157bae2556fdd530375f4787c562945056a65b0a456f6dcee5fde66ae35769b456dc965f78978be2a138cc84a6a2114cb4a5cde4bfb92517e1483d8caa4ec136c4b17e2a17ed06985f8bcecaa28da8db17ce837507fed9e47542c20828baf89f4ab45467fe6735388ca4f703df9bf24bca9ee17669e666d58d34a42971244a4abaf34c95e93c8cc067a1fa68a7bb0f60e29319bbd9258544eaa17229f59b0b8a648df56213a9ce297d85442d63ab3f08d5cd6a8a4b36bf8cdf3866696ecd62142f88d6cdd717cab9d1d9f4ce9490ad255dede26f33642176081c7727530d)))))
(br 151
(br 124
(pk 8 29 0x2880bc40e0bb5acbce46f20b42f1442177ada22f79dad9538d68bd0f4fd780419cefa231f90a06198bc3f68bcc47c94894f9de4c930fde6f29a9242ea285dd71ea9cd2469f4ffad8cf3457527c2ef59df7e4f9fb9eeb0ba9e5b10f3b695a78b19b38f5ecefd5336fab653f1787e2d499d4fadfc68e76892d4e17398364dbf37eda46f37518dbf4fc2e7392498518fcb3c751fd51c95b45ec121c542e44864d22ae287ecf6539a7e15bf3181a9e84eb02f26d9f3a66aec4eb0456b650a44b3c8b1aaa42d09ce8d3f0c8191aeaa7007ba6adbd9b6cf3eb740c7d752253f50aa8a91)
(br 164
(pk 8 25 0xd749e743e773128d348949aa124d1896dfa7c34129269b5493fd412ec81a7e87d2606c16c81bbf3b894240f91b053331a7e2cfc8af3497d9bf63339bfa7235bf2319d4e9f3bbf54ff9c1dd188c7c432611bbec81a690b536ae4b37ff6d7014cd1a7b2a83e8dceb718d147e3edb5bf3cb658a6ae4d23eb36baf4abf53f0fd4e6350b442f3cfb27fce4fa6a3412909b3692bbb4929cfd26ecab04633382575efc6ffee9c8d1f135154eefe4b3b05ad7969f2dc28fd9122d5d229693fab5b26747ce76ae0b34a69adaa35a9a3f39c3f3f1fa8bf233bf74e6e834e6a19339fac5baab05144be937f2ad29d34e9350badcfbf27c5e8a9fb6b049f44a385)
(br 110
(pk 7 19 0x94674d796957eb5b0a6776e091742fd38536d2339fa6336de2a633e741ba29f8cda9f3bae0103744ee68b48253f998ea421a40aabac8cee8ddf8428a1f8ce856b827685f5c432eba701d5a37ea64cf6f6874ac2816d3776e015c8bf2f885af36e3e37e05fa51cdb6d6b87c99)
(pk 9 25 0x3abac5eda933699db7269cf0a27df50bfa17527be0fc6ae475c349cc1a4b4fcbd823387ee926bb89a99419d72319cea698ad6a3d16d6cb6fbe267bfae325259d44ff3b7d7f91b6489be3f35a17551a4d19c2fc1768889cc54d6ee8e6d2fa05fe74be692dfa53e923d9bae70a175dc53ba97f89ce75efb1ec4233a348cd6c9d537e99ddd7bf1d4faa88cee90dfd3e89ad32f482a2fe14aed35feddf1214c94251ece66ae3e0899c42fb4cdb76fddef4287e4b469710a9bde22e6999509198cee2174a2a349a4b49b7fbe1f14d925ab1ae2ebc62a84a7109b51c99167e086a8d7f385b92ba9347755df8ee2e98d9e670a2e4a461099d9d37c649f5529b2aba9563c5edfbe8aa6360974f1eb509577e4c8ebb736ef13c5350b398b7bf538f80f896adb2f11bef3a8bc49726094992bb4e164419a2df864536e4a4b3ebc5d7934e76fea9bf55eb37e577ad4acf26af12e81fb7fd68a4c8eaaa8d2355910505cf54cedb9148b5673efd545edec7b2af5a6ffac1777f6b7f4ab733f45aaa8df2c66fbfc923cd26bce66b52b36b57dc3c281))))
(br 166
(br 124
(pk 8 24 0x4fc52886b8a2567f3bf5b3eb30a7fcc890ba0e097af6ad216845e3cb53e77eb053e6f7912d6cfcfd03a336bb956049a9429f319bbd646d9679875a61d11327775eca30c2913f5842e8bdfad5aaec2e0d2335f2a077d214225257599e9fabb4e9f6b4d6f392484070806c6f72eb649f1e9f56e2dc52375092aaf3cfa9f358f4acdad68c57ea99bf4c6d5aa13bbaf116c81c2644a6716c5d224eed5aa11ce5f3f1b4568ce23f3a5dfa634fc5f21189756773091812eb6e9f33e7e7e979d43ee17950a14d79de9c7e2d5f7098db42e5c6f2c2539e4b56d39943f6b884042d67fb91a55fa7703bcd5)
(br 180
(pk 9 34 0x10a256297417945d4c82f70a39d7e81d14c6494674a916ac42f39743b3ab590aaf0ba696907a442bab9c9a0c122295f0a456f644bcc2c128f3591bf67ce7cf6ccc6071284d16e5d85aa1cf0a73d47a77c99a17bde39cdc912c12a974673f6845b94db66070482e8d7e7c2a68eb372aa44f256fa9e63664751cd34129749a97f19c7e4dce8faa853e09399af6f6df66ad366357ea78bd1ef1e9d4673324b1fa4d85049120725ae24bfa5554aff9b1a2add2f2c670aa3caf854cdee4d5b331bace95fc47c944ddfd5a42859d489227385d19d853e06ef7999069c96140612a1366af8a611faa9320ba4d666ee19d753f5c119c44a6c298c5df219c442c0e1faaa348dbecf2bc0c9a757d0657de750b08633b332e9113d68d39c59255088847ddd40e02cecc6eab5154de091bf40fe4f267214fdeb1f983beabb7)
(br 68
(pk 5 13 0xdbb7c8449dd5fcaf3499968a9cddd719cee4d7d)
(br 176
(pk 5 20 0x2dce372a13eb5a7384dc48557b9b4ea798d332fe18d5e428d26a28ce2bc99)
(br 214
(pk 6 21 0x3a914ea6b1790e75c95b42a45264ee10afea7020ebedc2f690cecc8bfd58671faff7d79b049a85)
(pk 9 27 0x10ac227e9c5a5fdeea139c870843549a16ea9f9af2333cfd6c81d3e57535199ee74fa8708db168b30571957cb07b29ff5cea9a4b5aab235fce703a856f0a29dd535060ea0d570a63509375682242bc87acec28d3e101eb9ccbdd9e226f7b698ea96ed905acadd918cfc24d444ced52af661d94dafed9e7118b05f9d2a8edad6f6bfcdb6d0b2fea6157e90aac412685e3f7d05365fc85d6077ea3de954fb65564d118d0e77d2f88a7eabc2950b5081dfa35edc70a35ff626b3360a34754714a7452fe1797f7d6ad3321f935b746ef866d7f14124a2b54eaadf5c79c9aee1f6283b7d1106b642d515fc568fb3f4716ad24a99a9d4273c287e8d264664fa85135710481d4f4f884c6d787e8d1f5dcce3af93ac54424a28f3b858518ac82fb47124a5fde69986d4cf9c2b36bcaa47ab614c6091ef0a5f75b66eaf672a27b3e87d65144ee16f34537f0cf797f210e70aaeb5a0945c20c1575d5385c2917cc1b66cf14d884c6953bbc9f44a17f8524a29b0954f452643abdc85424616c1456fa38925797d97f42882034299c1dbaaac5119d845362655668a5fcd2a7a9d51d729c7e5d))))))
(br 171
(pk 9 26 0xe7043e22080cf3a2103a67d304ba169a9942e53b98bc05efaf28b9d0a3e220818eb5d2bbce2badf06c10b74a948bae577bfa9dbf2197f39974e91e3befaa6574660cf74e697dd85f8fd2feba973985c925daf6842b9ed4396e618a616322f922415be634fd776ccf2c2f54776b116f1e39d37d862a9ce631aab0b7bc80c89cceec749126cf18d3b9e2d6114d045d4d6d9b042ace81ceecd4968e2a16fbcbc4bc44b6a4dbf031985da89a3ca173bb5ece32569b05ddbe2796bcde6bba833b519a8cd4e3387cd24d8fc6f4bb7b6cb7c85a11ccbdd2c10b0cc9a6b1bed43daced684325b311f317278a5b6fa230b5717858410fc9a43451bf7633ba4f1d13c74d897b036fc9b185bb03a85956a03f37ea29e70a428f9e7542ee91bf442cc29f92fc42ff39d0e66f01f88aaa85a980ca232beb685dd324f3151e70fd566a56f6fc06f36fdd665c2435a85aa80fc5bb2ec78855350a7eb51322ed747cdb4fd0a2f347d5ca410552cd18a05f4974510849b19db42e455ab7c4f608583f13c4075d770ef5d6bc85d707c42a607556bad5be85db9e2789445e756bd44a7df984a71f7e8a2216d10493177ccc23f5f)
(br 176
(pk 8 30 0x37f1e162adacf4998c45bea14b72bdd3319c86dba4dc4dfc0ea6a50eb54a6e56dcaa4f2a918f29fc82ed3e7918cfa7df29c8f756ff04756529c1c625f45372a842b1e8d790b67b048ccfdf03b5a1711a519fc4dba3cdfd37b9864b782ebe9bd4c84cf2e21fa159d6daa4fafef26ffd1bd242ccacf233ed582ff49a7ec3e22df556d6ad3e9af5594fbf4d0152eb963c559769ef4911eaaf2e6c135918588b7c1b4cccbddb7020faa9571e7d5786602eb78f1be1c2a03d5aba5392534bd94ea95587f4427e93e858f24bf65dad23c5c156b29aaed3c49d9d4e4bf4808058c0e7ec3abf11ca75f9536a98cc176fa16852c4bd3bc4cadafb0b34824d797f469d4ab03b71cac4aadfafa2ad2614bec2aaafe7)
(br 117
(pk 0 0 0x0)
(br 181
(br 106
(pk 8 30 0x961bf09942fd655a5a03d82071cede7506a9d0b7d6a4633c50fc73e14ba7fe61639f3dd7b049aa74992db2070b233aeb83f6f79ce16b53292d8cce99fd7f610f9012e74193f3c79ccfd76f53c28de6fcdec6f2c1fa4a6799dcd0a24210f8bb81ff8b9a4b0ba140cea09486a8ce87ee69d4ee19ee2faf24b53b7e12055baa89cc0f56a57292f25e54c2d55cd78c78dd9e74f6749a8374835e5aee6a4af89a53ba8996ad35e92cf19dd2eb03835cd1091afe1ba2b2eb55c5acf143)
(pk 9 34 0x10aeb0a694fd9e3d98ce6a78971d4bfbacc6a7d3b57998ce0c0e1f6faacee3a85ae747bacc60f7e7591bf40f82428ce2ffd859de987599b7e07608cf144bedd3529fe46fd3f464d55d42a2a9cd23d199bf0d0f53f8d096332646746666dd43db9bcaa21db58bf558bf24e7970bb9bae0cbd6449187c2cdbd36baabaa4c698aab3bb3db25533b7c4c90df4afc19cee85199af3af3b9a7965fc126306bca34b89df89ad5a9cdfbea68758ae64eeaae69ad244d258cc3aafa28674f1beeb235577f3af3a9c3e853ba9f9d218bfc41f5a5ce267081f6fdd47daadf468992d02f755553de15038f465edfaaedbf7d132bf8d7bb8ea569acdf8cce5eccef980f05e5ae0d210ea2b6154f19d4edfbc87cfa771d6ea425c6afa428b378bd5f366d8f6a5ce92dca3ef990d377fa4bee9cd4d1e5f33a33066569acb881233150439b770b83329ea8ea5ea5a78fa78eb90a332fefd4d02aa7d37e9df040abed588237ed76dd3342e11c4a99af791f8cd9ad2ec16c84a2d0b5d4b8c15931090a8f9cfa22bae122efc73aa7ebac5ca7a788dbf556f788d4b3aad582c67903776f))
(pk 7 28 0x337bf379b62fca675a4301fba7eb5ab13cea57aa802de0ff7e43429d699ade4027b11818d6de5797f0a908c2512fef23d9d49b24c6bb5f1187f421f1e68043401158f04a8e253e9af80fdbd1e5f62cc1af1c2f203fba7336664a7e255025fd70de1775b3c17dd06a7e547dd0a035f2bead546fd7735e22169))))))))))))
(br 91
(br 203
(br 117
(br 151
(pk 8 30 0x1ec9ae223018317972695385d97edb018f92782f236e4b28bf8b35766b35ef0292dc834958b7af22b3af0c8cc6b2f77f8fac31617e8a748b0f8ad526314a35b27ab6186c14fcc1a72f7b59ad9e75d524d5b63187dcfe62b196bd8ca2c64c10db01b4ad8359e19b28412586b1e4949eec2ff9b66d92b04505b2756ed0aeb232cd28f35f1eaa9bd0a0ad6e291b0dcc3971f3e06915b6174c46b3926061661d3a64457398d3f5b0cb7a1aaa54c8b8232f9aaa7d4a46f259d4c909ce36c933e7327f9d7c0d52466f8701)
(br 166
(pk 9 29 0x14e1f6149a75e13ce0be190bee53a4a73d490b65ec854b3282428382f04171a73ac98e179e428f8ca16c67340e8c69038a608e587e7f08db37f8f5f15b0df69c585b30eb042fa646e40d2116f7b17d673764301ac3728fafb7b6dc982b692d63379aaa33d4f829f456161aff23a603bb714b9c96432f3365cdbaa40d86cf2333f9ebd85fa654d86cf022185db345ca64f35268e972db0a9b6e5cedb85fdeba4b34fa2a98bf158a53f2585f9f21d383e2c4bc215b95a41f173bf810770cdb8d20402972402db0b7b72114f8eaf67575e9fa90842eaf65b17b0aafba6a5321e82a0e2df60bca50a5757ddfd9e5919a2e73452dfb8cf13fdf091eb94e9f13585365a398c9f16367a96dc754f9fe0bbdc6e18c58d80c2cb29f0b80b5d5ec372a197dca62ca4aee0985871485335a641c6b9443a02f72decdb574c6efe5903834e7035b4b8a80e8dbc4307d520fedf0b6427fb9efbd0317c727554a30394cf38074ca5ca4f78a5507c556c6dc7e7c54908b94c8354e96d7f3)
(pk 9 29 0x37b8643033995da6bfcca03218b9d4651f10fcca7c213c9fb08b54a4c86dda1c520fe08c19fa30b9cd6c05f39cce71731841616b324cfbe603ba8d7bb5b4f80a9d52a69902f521a30f9c3b8fbcd7b61970357fa952e65429d50e3180dc3460acb34ba1c7adb497b9ef4c92cb394cd57da985be71700f9d245136dbd90d7f9187d0ea6c13ab0b98939743b58cbfab6f9dd7d325935b7a0d3cbcd8cf12794ceed0e39d33eda38f7f3860bc2852cfc11bdfb203153a9e7847375e0d43b04ca296e32c9d55d42935868c43235ba90a45b935321753c866363bcb3a7527f85bd160de0787ce85255ad4f0dd8e6fe2dd45e6dbb05aea51951964ea37e1538a2181ca992161f619f186ee4985c5228f88752aa63f92942d4c91b5d3f53b6552aa21f393a49e792fd67936701231e9bd52ea2bab1deb76aaa65e60ebdaf926db790fa2a4afb54d99a976792c2f73018cc731d0deafada1b08ee4cd16a6870cbcad61bdeb69c46a0b03ba9522096724d3216d2eca161d21865a9d93bf9cc9a9ac339f1d69d9eebaf657b2283863072babeb69fc118eb61054c8619a15e49c486d917e161517c745d9a79c3d7555575cd178f)))
(br 115
(br 101
(br 124
(pk 7 19 0xddb7d93bbf5498b90c8baac769705e371dbf24e9807f598cdf92e65db80f2e47219792dd644ac98b16e35b93dc283705cb7192e5b77d16d4f66012aedf4ee323946b7e2f959b89f249d99b89d957b236a41793f7)
(br 93
(pk 4 6 0x7701e655931c0f533e51a3b)
(br 110
(pk 8 20 0x591b4a8ec1b9727e34f33b3ad649565090cbb74f9d5c9501fd49c094eae3306f5693f75a4a36e75785255dc2ce50d83ae62ec9f2f57b8f3cc0bc7bcc36f76b3038ed8b3953ce7cf37dbdc86da851908ed4eaae46a7e951d99f1c431d8e442df81d1af74796cb29f23f6fb310c673964959d1098f4e55c3ada0851b8ec821d6cce5a9ceae0eac91a7632adea40c8ba98ce2eaa4516fd0ae54790cbeaf)
(pk 9 29 0x1d5c587b5b4b9b8c19538756e2c86dc66b5323c9d19dee5c96d4e2da5d25b8cd60295ce8ee14377d0fa725128ce1b1330a1bb166d979ac8e4029f559724310a3d2bbf7d810e3cfbb8068f9f30f7e122da7d571d6fa9f0b1cd7b0b34cef26da0cc2b428ea3c5f864638ccfaac4205d259f842af2e485db9b55705d8bc643a1ecbf159f47d4b9a93cdee5ca4ebd893a925a9cb924a5b2c81c1216371a3cea5bfd98fa8577f3997c858f132af66b1c86c4e6ffec09f32ae5b6d54a4cba05ea526092dc0bc99353f2ce6b612aed66b23b798b15c86edb89c9a076182634f30b8ef642ca649ed2aec377195533e54b651aa895242e6b6e5b0dd3f26b0c64a78ecab8763210d36b3075723eeccb69f9b3fb79a7cc78d478afd9268240e1636037524d272e817dfbed3e3beb10c04194fcb94a8ba4d0d96d8655c6747be866018ba5caba9adc8fefe0b95e9f2e42e348f2f12cdd6b70b03b59995b4b8ddfcd6e4178f358bd6616bb))))
(br 109
(pk 9 24 0xaf0d87e4d10e147d272fbca3c7316cf5b710fcbbf8a0e785dd70ecdfa9d2acf098d00f0cdae6b15a3f6ada9b95b3176d6679af95e3bc71e2e66b0a8f4bcdfac872d9eb6238b35eac4b316cf00f6beb3799654d4caac76b74f9b705abc7a060b42cfd1e03d73cc26634043f751d43bd92a5d2b3e219749feb07af2ebe7e5c65b82404f34d1416dc5a85cf14dcd3ecf7584e2eb20d93f16dbb5cb2954b30bbcbadbc01e59478b38b63c290a6fcf2155e07f9e869233cec6cf36bc69e7b731c7d67c6feb1bd9e12030f8253f2bd5fa7c7a6d1b27cfaba886d7638bbe8c87625ebb0bb9892f98762cf9cf1e75d87e8f16e382767d761f8bd95db7bc19793c85f1c5dd709d0ca986e347bb3de64e8d2f29901e275bc3b578d1d9e03dcb01b494658e24a3e5cb3de43f753cc2ef9d660b8eccf755b83bc739771b0c5d5396e599fa902c758f03c5d05ad83a81e2f5d25d61b6795d3b63)
(br 106
(pk 8 24 0x23c1fe75a68fde4af63035d5caf61ddd50a1b2667c3aa167cd603d3f0ea4caf6d0316a944a025630e8fde54a8f0d8f53f521ecb76babdbac5d81a497dcaab108f52655db303b296dee13876ebd8cdfba995e46b6ba59abb32ece78108e81b3a779f47bddd6da04a3b9ed74991e3f2d85b522e679d49f5b99427848b7eb6cd5edf42e866b7baa5b4676fc1c59ed93c9fe1b9252684e3389d2a53fb26f79251b27dcdae1fabb35e4cfa0704cbb9f43f67812def00fba4dbf75f3)
(br 85
(pk 6 15 0xff6dc7d340fbbba9e7b410bab1c244d931d73c03d3eb263c689a591ee143abefd1e7d36aae63)
(br 110
(pk 8 29 0x4a85c651a138da954c4e8323e7dc906ddd6205c04650c03ee3380e20d8efeaebd4e4324a32cad4892aeaebe1cc2edda59f9ac81c1b3a84e430b8c8b36404b2caa355d95ecea2ce63d86613d495ed2cdb2b22bdba8cedba59ea74163e72c2f607da19552ce89d1369666f1ca9fea0ba7ddd1ad919db40f8e0c85aae25ebdc78abefcdf85ad91e432d95703b65aeda096354c8ec2da710dc4710a9b568a89a321b47b6e1327255caf01167563b1832cf8cee5273796e495bf0d8854a1703a3d6231aae5b7bb69d7aca729c59958e1b8504e565ed1e1fe16ea3a848334d6ccc7db895f3df9e73f05b786c272dac962d963cf10c8f196b8ce029c4e6fb2ae5985)
(pk 9 33 0x3955d84292021d16e0154cf9db3c65b4daeedf964752dcb3aae2de140859e15170ed0ab735f6a9c0c65b749957157df8660b8e82f860c957176e511d861defe2c02ff61d811086aa50cc3a772cbce7c3ecfcab7e4e0767a4d0a494ab833b5cc3293a4965ca5f0ccbc3e85dc2b66db92cb2a77582c1a48bc6417753565f3cdd61f0cf94d20ebb8851902da936fd0d3e1669597b1e8db0cb746972d7031b5d55232ab0ef657f8759f6cfd9e72cd9eeb490ccbe593b85edcb5ecda7995da148602752bc5cbde59c428b0b9d81cb26daf632065d6a4e6dfa9fb819d7468323ec61ac65cada170cce6af6a979c78651d91bb2dd9f67d8f9ccdfe4b0957576ec7d855304a551a7dbb867c32a5276e5d5cf72e549398fd7b1dfacb21c94efbe73e54b5e4ca9dadf9521db7692c3196d1e80f2fa99724fbbb7e8d0bba865a96ffdca9639f6ee1b46a4cb2c64e8f971ae1778ace8d17e0bd953c7d430d86623bad2637e2dd4b266aa55ec1217b3998cd9975b0cd63adb66a79577582526a69701f68ec197554abd9ccc6596f))))))
(br 123
(br 114
(pk 8 23 0xf74ba3dce55cc15b9d420aff4f83247a1a940dee107dc88e2dc1a4bb5e18726e4f76d9f6d737bcfa652e982974face39f0d3f0e0650c43ab43a3c5c5b90e65533ce5f6ad1672f39dacf21743065ce87d66199574940ce17b8551e67f39942eb67973aacec432bb67bc864de8de7194f40f684d2d0365695d974676fd8609534fa8de71b65e73a355e4ab58078b5d43b07143986fb3e11e3c5f55c13c5c3a3b6187e39198d66d177badc5)
(br 106
(pk 9 29 0x1af7e4d132f7450b8ecfa19e555ec32e98a26452fb1c86de4b90ed34d662652caec9693169349dfa394ab96cd6079fbf18cb70b972fd798f16eaf6091c8b4ca264b97de705426a0786a7d16b59bf4cf6fe732cfc6781e6b0bd28f209e6774a1de69bdf9cea6b1ad8cb6af18de4fbae0d4d61b75e296b300f6b357b359c51321b26a022775efde71d4b5dc931af3ccada533f68712e079dc8f6b6b86d8d757d918c06d69f9bdaea53e8383a81f9e210dba5260727ff629b3f50399c07bf0496eaeee4c82515e7fa4c05ae1b9514f2181efb171d2079695edbc096bd9570cb69a38fabee09827743a7e1b807ae403ebd807ec84e24b82d1c364fd35acd141947abc190ea3d9d26a4d5ecdedac626b29ae773476b37ba7e8f6c9941c7e0755e2bd2d4a5ba7e2290cdade767dcf05c54be8762cccf6b319561d6fc866b03c31abf0403d6c03c3f2dc7e1)
(pk 9 31 0x1acc1d95e0bdcf848ea376e3231380f0ba54a78d0d99eb74799a328721935ce73a54e7e7e71285ec1c6bb0fcb7396d99f5acd3e0e91c2af7179acec9ffd47876af01e4a92ea64338b8764203f7e76b8593b7babc57af8af4d39ff4171bf59e783b1e32a58a6302973a97651a8b3e59c1bd66239b62c92a2546a6f79a3b6eb2d6d75295ec6ebc630737836975fffa7e81e0d7dca64dbb12988427da6f1702fb403fddfb84394b94cfb8641aa635ed27e9437f3a7c5f0c6d29c9f9ce58e433039953f7babd9b759daea57d9ce4d48ade8d6cc423903a95fb3e73ec9d3fa8b2928d1cdf9e358d9f6e72904fb6c4ec789d95e8f3b835fd6d3ecb20ec2cf75f20c94e57b9f85ed8b32bcca576ee576af6124fe541be799a31c68a71a9d4e475d98ea3653b7ac7c8eafa1fe08da755295e8701f84b74f9b41e8186e4de74f9a3b6f84af5293e353081e73c7c530c9db200ff2c66d776087fbf045c22e392782e2a3070b6cc19260ec8c18f7703bdc36d2e8d0fc353e8a4de104596bc1da37eb31af764788d65956c6d918dbdfa2aff7398c042fa9e333a8a54e871762feb94f60a1c08dbedaf6d63c6bdd32fd17cb635b1b041aca23e48caae93)))
(br 127
(br 118
(pk 7 21 0x24cb2750367c2a3d26a35d2074fcee36ec729195f0e80defe93ab1d5e7bb0ea1fe1d480d0c9f03c8d26aa49c6dc65534c651d57c6e7980f4554abaaf72cd18594621468a5143afd198bec74a81cca282264af629269643ad986ec31ca9d533e7eaea0d9d5dd3ff23aa7e01e2b0d56d9656dc331debd8b30cc6aba3c75030bdf83a06dfbc49fed47a9c3385)
(br 116
(pk 9 26 0x9d9e4e2d6b374b669a72c2f6fd4239fc28524782609c90b1a09426d5a36cc3fca58c5919f5dbcd824e36236b373dee4ad986c9a5ba35ee679d8a098f1c2d31c989342af874abba49aca0641bf7108750e43d76e7bc9a4e639e68e55b3538e4ab94f0be45753f3b6ccabbdcbe46ea79c78b7118078ce3963cf1f507e2f61acee7e748dabad98078992dc720dcfc9b56f7428c72601f1e5d08c2ff32ddd203d8ebe2feec4d67d58a09e7b33cc463f26a5c761b7496e152ea3446653909d6427632ae01f1fb21ec396b31d7c521dba84e5d539576cd1e8d9f0a46763b66750cd1e7a04f2af76ca3c33f6a3d0d4fe46ca72f35993de53efa95dc399e72e901e2cb6ed9930671a46a3019ed7b85ed4d2f2cc6ccb324aa70cc5ce589e39c39fad3210f5985c725f5322ec5e6d21036b0859047292ab532fd4d903c7b8b31b3e594d9461c4bc89d25b317ef77ea3d32cfc955c91b26498ce391361b0baac42cfe9c725c93166355db5a1c36d1e2561b640f36a379b192e55d86a755b6672d7579fe7)
(pk 9 30 0x27e074cf2afd2dc094f9492bd233c9b5ec047e070b0b79f7527c35039dde6025acbecadb8ea34040924a521d875d4f746d7b27e950b771b36b574676ca9dee3657bfd270e921198a4f97dfb8e4b317ff4db79a7eb117dfb5ecb28ca6877b8cc72cae9658eaedb29735d3f5f27055e68cd71984e1717685d21a9c5f0109cbb82f12dd14da15a4ed3aa88a0d7b1adb4b3b04bed90bb7a2caebcc6c02ea19b1c1d86edf3c976cb0c6bda5936fea29d394ffad936cdad64d46a2a1c9c73f30db8f2a0ce9c5c171606484cac3538ba198479fa285fb8ca238e58b9256c8873e071cc67fd067ee63cfcb2163605ed6c8a0aa2db8dbe6a65af3f9caf6e5067b63fc92a1b2bea603dbb3b91090f86264928bbce070bad1c76160de296e01387cf3fe4ea1fefc01186f72bec10d865ac1a0cf6983ae6da7f27355c1399cd24d038e4b701ecf22e4114b7e0d262d0045d6fc0e4cb3a2d5c42d463285e1d6b8ca3dcf8388c85dc1128bfe22c90f3fda17d385d0b2df3c0b192e5bf4fe38666d55d1f0a0fc52df5232dc0eaf64d457486cea78ebb18daee751dcea66a9d8e323bf2aba06aef9e428fc8bee42efc5e1990aaba3c1a3b58a5cb22d3d)))
(br 109
(br 116
(br 72
(pk 7 34 0x1aceaba87428adbd5888e4b4b85d242ae96d366b65bbdc5caf8be0ba6719d705dcf2d8d8bc4d8fadea74f83a3672adbba53e864d436ce86f2f194931bde7e8f1723335995d9d34dae761727eb22cadc63cebdc078bc0e34e8f494fa68af53c683b6f75076ea9f2c96e5789d82ddb9adb8f8c67d27edee923c7)
(br 87
(pk 8 28 0x1e50cd66468d8e5cabaf0aa3dbb2ad673dc8fe6d1c176d1fe1990dee778e39f1d5e559beba24a75f8fb36083ad998deed7108e6de5d07108dc72bea0deb36099c6f0333fe747978ab79378d919e7a41c51a72c5ffa8fa73e3d38631df5ebab8ced66469beba730bb045d28239fcd6e0bcd9cc65b9bc7d68e5f39d76e947838a344e7a3eac81705d68e3ed74c676d7192ba2a28843860cad94cc91bdcc6bb10655d0677f0cd1917eb16b3269f42e76437bed359d3b66398e5e71f50db66db90cb2cd7bbbfabb560bf59c78a66f174ecb400866061be713a4dc7218865d0ed8d4e7d3dead1e398ecb4464ed986ff2b25bf98e61750dd28d53e0894d6657447ce7d0fff20d2da19cc494ba46969e43672d5d60b793f068b5eea70714696cbe7a7b9796f0a37abb3cfcb6e2d46972c775)
(pk 9 33 0x15d1b0ec6f558546d3f0aa679c8cd6dd88e1f158ed561d31f68bfb895742a19f98b34e09cb76cd5dacb1d5d17d53427530e97cb7428bdb8c3e463fd4e4d2750e0338e59ab109adb5e21d0cc3e2f57634e71dbdc3ea70db668713db251ea7d4dfaabae5872c2aa7136274d6870db67ceddad85f953ea0b8bd80e8ed667eea1be7e495b8dd23fd4e1b4693f2763e091a1b236ad0e2385ed831e094ba0f5b3e74f80f27c5368fce7381ef372c1b3ea10f9d4a2f67bd748d31e7e3cc747e08deb210c650aa70e9184a5e10edef9fe19e697232c8bd6c3b558755d068bdeeddb66c59b041c5e64e31c92bccb203cb947cfcb6d9babe88d17d775c7d14c81e5f74bc8ba5b1f49e8f430bdd4758716f5d1a00f299d97c671dacd5e0571e3caba8d950cc4f0353b7126f2ddb357603e62517d47d435a3ebaa6a54fcb71b06f9ef0755e2bdd42f63d63)))
(br 124
(pk 9 28 0x7f9bb5b0bb9d1a9f2c86e36daef70fc5e023d169640c3746c53df1c5ba731f04cf7d0d817ce02c13e9653ec38530cb724973cb59d9bb18cbaa62f4fbddb72c80ba86256c66451b80f0a742a2e92f8edf9f4952b0b27f0e5c618f2a971413b149922b7bf9c9f8d90a258551c5245c36b633cedeeea2d97ccf0b0979cf4577e74a1775cdf9a38b42a870b09de7db807e095fb1ed0ba5b12a45f31761964079d4c1a7da9f18b3e74fd82cf3b16cbcc75d0fbced9bdc4746a9dcd0fdbf2fb05864d50a01e1679e55bf2dd866ce5c4fa9cb2374b05b35292f3ed78a258db6e63ab11419d47d5ce7bc293f4a8b57e4927ee916967b859fec10b87a3b1f92a4574f3b054e35ba895966be46b2450b42bdc43e41b396c7538bc042e462897d267c238ece606a65faa9854b7609891fea73e8f69f9ce51d5d85618be1a258b86eac3b16d6fb70ed2aa78ac85ab22af93f3eaa70bd714d4c9247bda1edadc9cfee7b8101b6dacceda9d2d97cd6625f99adca99730556701a7f4e0e8b8db15efae0ba312d3f0b9cb23031cdf4ebe6bea2ceb377f0ee16acc70ba1b11ceb3f160b29d4cf39f4f45945c11f4b6ab7bb042cea47b7cf074f22c7a061fa5d568ad76319)
(pk 9 24 0x842f0bc74128a172fa3c646ce86a70654fe49ae6813bf09f836fa49cea9c7b2a37b518f1355e47d7e46f91952e38320e90e193f31e3fc4d997c9a7d5fe8f6ec2c72fcc7ddb8f42eb6031981773f5681b3a5b91a3a335b06c58a1b0ba7d0c43060cd6e53368e9741d0e2251760975c468d4bbdc738951bcaefe430bb1e57b3c51ab114c8386ce8ba87e7020029a2526bced5ac12189a5d6799c16238a8d26af76dcaf6b80a7cb71f9254f8b4b227bdbea69e735d6c5b1506bdc2eabc2efea3ce78d7d0d65f5b11cbc167905c091a5dafb5829f2bf1c06465ba7c7dab729568f6ba7e5d638e7c3cf3687eb62bcbfee01ffa1f731ce1bf2060d4fd38b224b3f796181f1dc5ae96e1ee38bcaf4fba9712bb3586e0c4b39f69acdef0b81008af432eccf2bf5c02b701d380d2ec9f1713def8e2f136320812291d599d2f36a3dee0d7c078e430bb6e0a976972f87ee692cb761cfcebc0a34432f07e2d307c1edb7430dc92b9c2a5b8ad9d4501a68f1763a356afad9ce170eb3c044733476a69f2dc593e39be89a9f3ec52dcba330a2db6e1b1edb58692f10fc1d52ba8b67aab058306c254d5384f47efd143363)))
(br 103
(br 118
(pk 7 17 0x13f575562ea610e1a967c3bc595165b583b7468c103199662fd48db5ec666560866a603c297e93acb65bf5760d63b190a31aca7c2e372346ddbac9dcfaab55c55e39ac259cae3afb0cc38a19b9a750ddbf4998e0d1af6e2ecea9f55fccab0642f4d5e13fc1db81d26c73babad9455fe7d2bc59655b)
(br 114
(pk 8 21 0xf574665b2bcab6fc0e7c8d4fcfc8aca186950dcde066d5b7ecfd1a754526b82e7bc176510e7cab57ac8b246a4e9f394c8965d1cd49578e19a1b0cb654b1dacc1c820325b358e756b1d0f350b8f041c5cc176f24a153a320626c2a5befe739786f175b85a6b55c19c532e78ea03d5d6c9bf73b64c31cf9c2a191705c34a9e539d6f9e1c80f6dcaa2a525c69acc7edbb5c1552b5e1c178a2c81c2f62ce788ed955b289faca29d43326ad96fdb7498baa64430cd9ac7039950f822a45d5e00f7355e71)
(pk 9 31 0x1af6b04cf6301f81e1736caf7ee081f86b185d268cefdf2392c866291e659da430695eab8a0fe7ddc9f98d14b4f23fd3e1fec93e0e03e38952ebf6c45ba7e39068d27df4075dc5adbca95e069fdf9e514c6d660763abadb95e655b09536f9fe45040ed603c2e9f032695e7e81e7e87469f79c091747892543b0c0c3315b906bd9381b45e571c5d0ff732c874b79eebcd6fd49579aac63aae990a8740d4cb6da1740fcf31f5cab21d7b11cabc3634398efa4a8d66018b98fcc474b96e5495aebaf26b8ec3438a4079f5b8c5de718c5d4bbc866e72bdd79bde7995f8e5b43adc5320796e2f358becf319add7b53a23866fd4b3e6c5995e393eb764e67aacb2293eb9c9aca1ce55c7fb59e45caf254b4cfbab866d726b8ec31f4a5b8c3fcba096955ec4e03ce759d931e7c30d9e3380f5760e219f9ca95edc6d914a7cf2b2d71ca1f0407233b27f872d2095e392d86617065650cab892e744d8b43a6f74b65cf7b1e54439f8c69a872c12cae50e21be8b3b8c19f3c2563a6a7c7e09ad1db74ba7ed92cd59572d9e672c11795e2ae333ccb388ec598352ea52ca1c0796faf0fc3a9f8da90db9edb9942e07d92e4376fdfa8aea93)))
(br 114
(pk 9 24 0x1796772a7ebb27d14ec6b6d8736caf49a9c1b0ee7e0d8cb7e930dc7d2e90e43638b53b59d314cd32ae6dadc0753ee6328727ea5b42c6d97d90bd570ce3c3e8755663814517b76fd2dd1e72cafaec0ce38b53957cf23cbfd6e95679b657aba19ad91406a9c32e58e0ea198ebe01f1e63e789acf454936c2c9643358c8666755204195b067b45c531673f71256396e9f31c645edd81d14da9f8dc2c363d21c045fb721d5e17e558cb6e8f0e8bea48f5c95705adc69b40c3a324d456b345bdc41dd5a57633538365bd486b5303d7604d663b2bd4ea901e023478b1aefe35eecaec59726d4783a696ec2e711393f7d29ae5262e56ea74316eb6478ec5419fd2bb2f5912ed1c76532da2e2f6edee7ecfccfa66d4fe1c176dc329f33e7f9040bf28a233b56a98662dc37718f06c1baec7396633a1ca71b526ed726d05e3d6c8711d57f26796ec753b59858b916e5d951730e931cc6e159b46f1a6785f9058387d2dcb96eddfc2afd4b9ac2db26da4ab23dc64b65e639b50e2e8ddacd865b3581dfa8d0b8a4acf84d5f526a9792cb29576f)
(br 90
(pk 6 19 0xda5b9b76f6ec6f155328747ba58e6c9acf6e6ddbc07c68deabd485b37bdea4a9aedd21cdb2f7a9972bdfaa6716637b6e5236f52ca2ae2ea37cc2d15bf)
(br 104
(pk 6 20 0x11654db8e6301d092dc2cbec82338e7ce19155733f6b0cab8a080f19cc66dcec2e46b6736e4ca7c5df2de3d031689caf)
(br 92
(pk 7 31 0x2ac2e32239cba6f76e3c762cd4ed99b7f357b06635bb734565b1cca9943a33c5caeb69ac52a70e9d8b734ed58faa7ea7271cb76d9bccb63653b1c07baf9f09057253678754f1e2daae79976a5d20945)
(br 116
(br 89
(pk 2 1 0xe949)
(br 124
(pk 7 32 0x7b8adb701e1531994ab8ecdba369d564979012580f6cc173d994c63d24edc95238c8ebdefe7652e27fe4f2a6464b6a65f58b668766a3d21788bf15a34078cedba5c5e00a5cb6b1788ac07cb359ef1e92c676debde391b4e65319573ceac4a63b6719564524a974b9)
(pk 9 28 0x1658c670d665daec4d9b627a5c2a5b8f21999c68f9e67edc5da6650badbe6dd8d89fcad58129398c29f3a716f662dd574381b39a1a1c5ea701ef10baae3c275745d0b9cb01e21f9bdcca26c191389b6416752e1d0a744f7a4a2f1eb7d42eadcdbbb165572fa9d0ffa836f3796debdb718d1db72afcc1b6b3cf4fc7a03db37bbf50b9568717d3b71c69c94af66b314d9cbf362cc29d0b9944e6f7b6687953929915d8d866a7f32dc8d5765c9a9d039e2ccba1c5927d91250940edadb4b672fcdeea6bab8b42e2752cc25956b33280f092e7ecd4e39e91d208b98dca325cac4422f493597bce694e9d9566d89c76b993a45c0bce2334f3c0ba9972ed3d83329d5cb96c678bfb9b61c75ea8820b5e7a4c79b407e2cc12f68551f57e629e3ccf1076608e108bf1757b192d9360ab6809b2153b2cc198f7b89c5aa62bb9662e3d2bc07caa9ce95b9b4d75117f9edc6975f0e42e9f9bde26dd2a77b80f1db1664d4b168ef31eee9cf2dd0e975ffd4f3dd88df29287010355aae65c7)))
(pk 8 30 0x393afe909d5b8de568739e19d34da527e85d3e636c94c8bb44ebf5ee16e90b9b704b5998dfaf77480f0be793ffa8374946784949b7a76f1b4c72cd3e176de7e0e6076a1cb6198840e3b0c995ee1719f166b17b8bb0cd4d2e871410b8da1911d632a078ce534b356932a72d9946a0cedd3e25b6f1afdc7066af71e4f92d3f6dd571ace7e176c995d28719c0e1b96e772e8639553b3c0e1637e424be43a132364e0d8e4520caf))))))))))))
(br 117
(br 151
(pk 8 28 0x16419bc29210a5d50eb6774fc5cd49e74224f9f3b7a17869e77faabc8db439cb348acc62d5621e4d141a7501adb678410a9cc12a50b453abaca45b36e3dbd5f2aca91feaf619c9bc87c561606de884ebbfce668c39bf9468c3bad6729ce617cbb5b158c90f3e5581093a206950829fc149abaaf6b1108522cde8a3bd580aa5cebfe986d94c1a3567aa9d5e41fb145298379af9a4426f52d320b68750e0c9885ca593ab44a1d9559ca1a06d3219014668a954cb5c7994830139687296ac549be59a7e9f32a28a79ccf16453b85b4926ea14847f11f0858ea92d80926ee51ad1349b23e0655a4fcca61a8c4d739a4ea3fc07ac06293c4379354169d398ff50824de1f3ad3aa8a7d70ff917)
(br 166
(pk 8 24 0x13e23f6ee68a46943d110c74928965e3340abdb1cd1ab299f710cea972ae3dce2b0e8096c8c5ea655ed8ef72fd48d96d9ace7512ae7e55d750d385c4263d36de99f729dacdbe898c043a04beb0842108685da24b2a4a54e5323a694ba18c717ab29ea9acd19ee3d8a54baf14b66c2ab17852c3147d07559f06c1d24be514523e3dc8ea9af63e9a55eda21d01549b6d90dc520a64abdd39839e7d8b91bad740be89a752deea8b5d5ed8e9f8b15648acca5f2d8079d5253953578e53b594c944173fca6459ce078a296f151f71dff940443562b39aff36c27eec36cf2188fc4a5c0d8fbcbd5dbd81ddfd9f54cf3dc85d4db9150dac435b18c6b6dd1bdc5fbdf3)
(br 156
(pk 6 18 0x2f8868fccca2f36c2ae57717c7ccff279630b613e9f61d751d69905d598e27f0ba80fceab0b0cf271e479d40e8d55934a7f3d6f7)
(br 171
(pk 8 29 0x170eb0b997890b72a48bb6e2146a1e998d545e5506a23d343b65bd03b586bf106b6ed963a5fcb1443307c2d5f90db76b9bfb997891e8a2924b7bb952fbb02e985ca6b96d9e5b085d2e460beb3bfc0d1d6ab29bd87442074398cb2546aff18daeba6b874a9211503a6b1a83b541bc235d751a2f1738e564939c185e52aecc1d99a22a72eec56559b983ef2ddb49a24d9d63a25c5eff10c412ffc24fcfa3494bca85ce070e8b05d543c794c8db71ea48848b2a7d468a5b20b39a34d7bb54aab0a9dbc1d0363a29bdb243499940e2929c33e7f3)
(pk 9 28 0x29c2891a4ae389e654fc5c1b4dab2ae4dee49b3cb22fdb8c7d44eb0af805263a06636798bbdca4431097c342fa1bdc42fd5bb0ef96c9caea1574c866dbdde621e72697bc5e45293044d9f5f61127560236116ae9be85f734247c63454686cfa170742552d94981dd48a331cede8a2c0ebae2bdc3306b3d946f07dd40ef72f9352754e77bbf53dc240e3a8f9b7aa588d90fca2f889a6750b9dd781ca39561f69228b1a4672648b1a21a58ad6cb3c331fe74c9a9c49f889ee5439bf81b4e947218b9338133e1f295533a6eee21d10c67e40df38a44b4d728bcbe49ae5e6a44b0f81c510d5e5529375309d42d1a54f9038c517ede3f44d125c3354a98a29666886926966ed6713ca9f34fc43c75fe7373a94eb875f39cbe2e36f564da6456451364c3375ee715972073a87c869f8ea3)))))
(br 115
(br 96
(pk 8 29 0x745f39efd474fc7db4a73e9d5d8e3d803f7e5f771fe3585d4cae4d1d664fb285ceff9a2ae04da9f4b379b4da372afe613b6a4cac1fa91f56c1fefa108e8b5cd1f40aa59e389638c8372e89f1f39a3216073786f5ec274fa9d4ca719478b526a937874429f81c6c3e8f8b91f51b8ba3fcdf87e349fa583e06d66365f23c3e54768cb5c1b8673c6bb9655a6a77697c583eaf2bdb685c7dce91bd657fb85c8855f8f95f53840b1b6306503e3fea0216018f67bdc16be012e9bf1d27ea53981f68d11bc2a931f9)
(br 90
(pk 7 28 0x299972bc5c97fd5dfd4a52d32ad03bac470db6416d49d92f1e39f7facd9e1a2af17575acc0e3b0d3ed9e5d00f5db19521c4d916d4acf14173efc0e2ef99ce2eb287f8669f8cedba358fae16cd635aaedaaef3a9bcddc651f36ea70bebfa9b256eb06a5985d4a6fcec55c7e6df3c5b5f0db78de9f8ecaf47956b443e1f8ff268b)
(br 84
(pk 9 31 0x2d46b6fbf0ccb6ae8ecaf3281c2af2cd4db2072bf9c17866065797c3f16efde72e24ed7d06b3a6fe7c9509ea22f85d5e3e8d4b76ddb2071919cf73ec46d3a58d8ceb0ae2fafb320abb271753b662f19478278bb0d8c9cb8d159cb2654e7f10ed723cb1b13bb715dac44e80fc2a77daba5c9b79f1f2bb7ea8d0d0768d264354f86c5fbece5994afd91f47e7995e0d47becca9f4d09f3ea48d138b7d932b087e1f172fa54f89267ecf2a534d907df67cf71607af605ebb2d96e8f2aeee0322ec5e024b9535baf2bc1a9f588bf1596de2d9492ae72cb932d4eb8548b8cb6e55c6b3c1aa76c86d3e652ae165c97c0e3fceede1b31a3b5741ad76ccca1f26d489d3f2a47ecf3b8581d8c03cda1df8b6e4e26e43b6243b0ccb6a89097c04d33241b3db664691f9c9572c3e3693bbf39d5e55cda0e6d7701232a903cf8ee54fb95e0765064348d739a3b5980f32b191a4af99250f9cb038deee9f32a940cf96c60babd757d9194f34b92cd2fb51a652bf9c219f2ae070f83e0c9db18334f96ddc46b6fb584ce79b79b53fbffd4f2c436c80e37cea52bc3e49a711c0785d85e71e7d8c627193dddde7ae72bdcde1a86ce5854c60d532da3cabe7f9)
(br 78
(pk 8 30 0x9f98f92d4971bec3709c429295fe4632fa81bdc4f7aac1d8f5eed96e30babb5265077ccb21df3bcb0a76bb2a4ad0ab4c6e719cbab707115db661a98c1c46715a2d2e9bd5d2cb64af1eb9c2fab40e37bb85d549321e89cb207378fc198f2f9cb3523d8d1e49db2632ad039de9cf232938f8ab4576f2c0ccbb4b70168a34af632cb644ee70fc595d2bdeee53996da2c59965e6a73cb6f049942cb7469ddce8f03be9accded9268993b8ec9fb187e2d177ac3af3b53d487de6591ce95620613c90395e1509f94725a953d586657b55cde21bb94e2c274d16e5d7968f619f)
(pk 9 32 0x5b7908e0fe9c3fcf6d1e9f4078b797c257a991d89c5764e1fcfefc796cf7d193b8eb24afa5d00b84efe7c5d55c05d6cc4ed76d72ce195309fe0d01edba9cb74fd481c2afe45bd48baca14ce78ece5b71efc5d0cc7a075762ae6503a3cde191767d53b216f7e792e8dc6fc76f72bc7e55c75be974cfa93b81d3e5c9684953f4e2f3cf99bcb62745362b45d09cde5c9ad1e5b6d497d6ad013bf38b7152cf19c5fc78edf61a133ae3ea650373bc9dcb2c63c939953e1396eeb2eb56876c6138bb5255c339f8ee169940e7d19cc616add853e3ea5d1df9c965cb6ef2199bc33cb72c87e125c6d94311daee68ce19bc5ab5b8dfa9bcc74f5ec138ec07b642fb4ab96e8f67aace72aef22fc92885905e21d3e8ab8dcb933d6f7e4fc6552198ae3467d481d1ed91525d6307eaefec5bac94fbf184c61981cb26b1ff584eaf62e956b71a3c0eab396cf7d07e2a4b71f939cb1681fcca78d18c63c2dfa9cfa2dd5a175dc33b2a7c7de7794d04fbf162bd872f89f61a9a653b8f42c7d9f048fbbf37f1a431f938853f6ad1f)))))
(br 109
(br 123
(pk 8 23 0x33c28a37056c3f05cf40fc8f45adba7c079fe6fd8c3224a4e27f95f4247d1b025a2af18e7e09fcd7b37f4ca3caf61645c0c5069cc1f733cfbbf00fa64dbf9064fb3e36d5eea27dbf7b849d837ed1bc658b301e1daddee065796c36122d02744f25befd3fce6fd4e1b1da6809282deb6d928e7dbca026de947aacfa5790cd1d3e0b8df568f35954d9b3432f87bb4dbba8beafd137e9a1f6ac1bf4807c8843aafc9a326b305c324cfe8be03ee1e8b779749fae79f258dfae2f0247e3206378cc19a6ac4ec21b68cb5cde0601f969f018bf2bf5bf52bdd624da66281eb7beb665b8afe94fc434b07ff4a689b5ece90fd3f378d9ce4487facc03f046ff23eefc977eb7ef2ea5d)
(br 124
(pk 9 28 0xbe9f825627d03ab15b17a1c2d7cdbd14fb05244f0bdb9cb1025bd13ba3141d1747e2bdf86d8e0dd7b5482d2e1719249bfe50669e9934432db874840482f9e1d77ec69f8974ca1daea95f0d94cf3919441d06eeac70cd3f538b7b75486c18335d0cf1d31a5b6eb136c51638f2c5137f4e23d1ef3c2e2b77f06b66041d9f9a5e25ca483b2e27fe54e8d6a752ec749146bd9cbae0b875b7210cc0d0e7631d9fca678f3cfe54bbc43ee785e38bf15b7e4a06725d928dfc9d6098216ea0689d493ab05a22f613dac5349e4ac136eea63ae99e9fb6e064b68ac4d23668abdaa45fdb9d4d8ca94a22557cac3d13a492ce7368e791a1c7be700cbfca03d4ca944f1707a96a881aa4663985b05e4966b6c945042e46a543ad8cf1d178cd06e990e8c85dbd8ab5d417d105e1c870bad9165c1de79d6bd874c5cf3ab1d19e617b722a1c67bd2bb43b49743849628b97c7dafdfa8ff1f45f9cedf8591bf492afb154e8d7ea0b9fe6fd14273c0d06427055ec12e332b14373e8fc8ddb8511742e360da2b1854f5f9e09036dd0e972f9f4c73fab)
(br 116
(br 96
(pk 4 9 0x1d7be95e6cfcdcd2e47c0d9e1371e5f)
(br 81
(pk 6 19 0xfa3be73c1a67eb80f1793fc753837560fd7c3347ba4b746919ae15c687d4e479fe9fb194d648f9f)
(pk 9 26 0x11a19db41d4941de4af7cf0ce4e3442eabc65b48c33509644e3f2bb74f98b72e8db9a57b762f0cc0dee49424a364e596e346cfc631f33e9c3199c0d4fcb76dc330e2874694c5d0fcaeccef2876b8d84e4ea4818c63e05d53cf13a5c5e199d81a4a34b61faf6a74d33c8d0fe9a9e3c2727e8f6781bdfcf6619dceebc2a591328f3cd9fd227508c6279f82ae917ab18d5d81e19e76ae9cb0fb71a9c36d98fde584973ccf2bc6ce5a1c8d4203c5f5da5c5bd747a35f4f316e55c6972f3ce2f06bafa65cb760badd4e15c69b53f320f5e33b765ca33cc9cb1f39e533ecb83ba7ee55e2cc338436bb12adce6bf319a4706fdc3e2f6e3aeccf2dc8d1e8ddc483eab01fb303f56469fabb1795db5a3c5ec01f4c211779ad9e4664fc0ba586621cf2e43ef76cc2a2f6bac54e5b79dec197982d195322e8758a5d1e199366794dca7496869ccb623bc55e5395e3fc73a54ef70644e2641973fea05c4f5675e4b6cc07a84a3a3caf15b5d379283279baf6413962158bdcb7cf4795e7f801f34780f13ad7c824df279a733cce5c8af1fe384df3dc60a6fcc7c33974a7595f3cdce1f86c1fd39f)))
(pk 8 30 0x1b95e79b053fa9d75793a6551a74adc578d87d4ace91723ca268ba4247d79270faaf2fa28c935643f138ed4c8ad4c1a17176df875e21924a87796950db04862f269f51b4e6fd8c8f7ba5d24561737f219dca9ca897a94b97881e38da2129475d58ea75581a54b926cfc16e966a194fc66884a213aaf01ea74192b31d35bf0f434dec9ad1173c76eb629c797cb64d7963b6090c2dc73185d7b))))
(br 97
(pk 7 24 0x1bf2196e6d8b9e03fca29a9d55c07b95dc8a272c93ff32b720624ad7a71d6bd82ff263653685c0e8735a37444ff48f94e0762e7972a10dc524977e27e28cc0de7d88f3179fec8ab6796f498338e8f0fcaf)
(br 123
(br 106
(pk 8 27 0x15d9948d5684e360d99c3715a609321f80f0993ea148683f4d0a55e01e0487f82954ffa4039fe43797423becc1f9e8d1090a499df9d2f2c1feee5b919943719c7e13a69d3bf024a4dfe7b18771f8b4c129796655086cf2cf477b23189ff91d81808f4c66881e1b8ac3265cf0b47ede16f826321bee4c6319cde50b2c50afcf00ede06fd8a15bec6f8a2b45f8de371090c3b6b301e1bba47d77f2667cfc072655ecaec651ddb25796ef732f963d6b819d35daac4ea4c6a1705da5fa3b168d89f9c2d6092a4d33b5c951f52bc9a8ada3260fe915b27a26409df838b660c92b152e6b5292bae678dc5fa7edefa528ee0786c5f53470fcdecf3e8b4fb6b00f071be2994fb9375)
(pk 9 32 0x6bb051a32e889cb752a9925d17486551332ce99a8f469dcb6a134b3e9c5643055f7e39d7c768bb4249a0b34e12495d21710e88ac6643864bb229adb352b05a23a2dc4e04ce0eddfa991d8ff29e7c3fd2cc64569353f2f1568133efd24a55c77df95ef703b9cc1689a38ecca212681d3f6df68cfc16bb647fb664d4fc1a5791295039a3b6eb6520a768abebb451a688e892ac942de360c8194bf3b78a43326ba419fd5b221e08520db7b20b6fa2042aec16cc52a1a73a5b53477e209d4c43a21d2dce580f5769f8ad1321b86c0432fd0990de096dd40cd8223d3b6437748ff179676cc5f469343715a1ba13a7f50079568d5d4c11393206bb7bfc2f9f234eca16f1bdce8ebd99e12a374cbe1b825b337835797b2528660ed635d7b2bd90f049a0745e1207379367e30745a3812ca6d533fa57b7e81e132290dd4cbc4049bbf0990dba8b6af63))
(br 127
(br 116
(pk 8 30 0x15d8dbb648f9f3c28ebe190bf9e733cb4d955c32f7561f3bfc99b42eaba727f1e358cf1cb724da387974c93c70bdf3b18796dbf3bbf8be9bcc1a1996e46d92936649a5dad6453a4d9fce46d903c73f96502fcfa223c106de5d25bb048c07974056d317623b942ef35757d4ca5d0e9f99436f72e8b43ea74963a35263f06c5a1f9d8523dd8fb4ab843e6d10ef93057cc7653cc375ec2b69cf3d73079a792f13de0efcd6e1747e63b19e69a4b8364ccf24e7e5b8661f0bd8a4f365790e20db3dcea75321f98cca9f9692a59179a3aacc6d932a32707c764d57b46a3c3f0cc87e760b6659175a2299f39ceffe586655a44abb01e2743ed92dd823b175a2652c9345a1f918a684f2a1236e31fe8d75)
(pk 9 30 0x74a7c39f1f6e6399de63b068129b34c839d1fedbb0654b27992db72709c5f3f39fc4c74fc662feb843c715a1b7e98e370e8bfceddb673e2ef9064c71ac666939835bd531eb6fb4ca594f81aad57228f3e7608a6974385c3395da9f3470641dfa138ba7663866929e655ba24fc508795daabf9032900234ece390c0e198ec2750e0990525033db9e0e2d1f26dd64979f0eaac67af61571bd55f1c69d134474cf5b8b72e8abedc09494d174c5f23d03df95ec7e024df97d59e07f246ea933947a6fe2b0dc9a064b450d836ead779b183a27dd53f72bdc5d9343531c64366dca5147ad213ae2d103c6df065993f63053a20c8aab8d10963efc8f4fd7b05212653b1f23cbe771e9140f57b6fd3f2d29b9c3a770ba1cd953dad101e4f8689d03565fa8af6d12adf29293e5924a68e9fabacf3bba8d1f2ca366dba7c9c929d5ae1be08b46b630fc0d26aba7))
(br 104
(pk 7 29 0x1ce76970dc6743b44b77ea4612cf6bcdefce55dbd19dde540e6dc3439c26554cb77b2a51bf042de7b1db223bc40ea649280f0bb6eab417c1ade2742e29b039fee72ef911831e95e0358cee3e3bba83e5a3b8fd3e1dd9e8a4d46849f433539d43f639398f4293)
(br 90
(pk 7 27 0x2bbc7749572dc3a5fe76bb3c7fb66339ce5b86c9c59a10ababba9d907c4eca2c9499e5d1958e15cba99175c94b8c7687469254fc5fa9dbc1a448f3a94927eb2293f56f1744e0d2258c9fe087e57f14ea77)
(br 95
(pk 6 19 0x54a9412654fb05e62d95ef32f90cb7328fb2824ea198cedbaade6e78af7478a463cfa2447b254f961d8d83a8fbca3591743f)
(br 103
(pk 9 42 0x368433fcddb6b050c32e4a6f3470b994c72d79b65a2be1d11e573c4af9be875b9432ed88865fa7c21f9f917d722fedc7d5b8c52d72c803c7e17532876dd36a51a33f04244fd3ee50fc241d17bc4de9f19e545d97c565c86e7d268662977135b7688bf14874372a50c1803fcf4d1f56dde45fd4812ee29daab8f2dffa793f5d22d13ade1fb1cf29a2d9767ed895edb819f487144fbbb641cc731c678ccaa35b72d0dcc74d3eabd886128a3bcf93fe2072bd8241a1903c1ba28bf63b6e19c1689647703a7e5963b2b648d3babeac54818243703ecbf5d4a54f8197d31ea5bd1696c34c7630b4faea0681b8e55db4d175f31acaf2d9dc2740f319d699b774a34373e89d64272ae4d6d4fd52a50871c03dd5fa772d8b8172fa91a7d03c099fd904e9afccaf0b9f44e5b57b3b964aec59663e549e6176dc67036e30dc07e79650e7d05eac9afd174ee07e7)
(br 99
(pk 6 15 0x379ef31b97da0dd380f1d9e65d57bf2870b76cde6650ecaa9df403cb3b8c7d9f3b8249a8d)
(br 116
(pk 9 38 0x43b5eee7be342ee4a9f91e55c330ce631d89e87aec4c96e52d9b64ca14f989b18c74dba369c55ead3e5322bb4ce588edda5d3ed9bce485683249d88d17e3356656ad0322b95e933d253cd0e980f77f13d2562dd8666b2db6655ca64995381a5d0e55c792ccad24a67efa8bc569fe4a57e55c33033a63f3a33b5d91aabfea033e72a7951d4e652dd3ebe7925faf168a76bf2c0c5fb794e435c85f6f79edc9512adb2aee4a7bfeaae92a7b479bc64177bf980cac6f558665f79bf52da1c0db74b2adee3b4f99492b9295e75717e53497ea3bf25ce41234cf55c1578da72cdb33966524a5c91a1996cb92ae7a5f3c55e2364c7b928af63255d3f53b6636671571cbe74ca71015325418079edb4696c51c66657b8339743edc711a569254fd3e15ef2878d6ccca9f4fcce7d4064a6698f623a1d2ecd42088b3036b8bdb715833904967bb37b660df98171915a4b8e72da2af72a47ae47d4caa77d0ac0ec6c5e02d9c687653ab6d47cabdc642175fe65cee30ce5ba7e3b1ebc9e477e65d)
(pk 7 26 0x71b83afd1576f25467024a768bbe4da2e8d8771a1499ede03deeab1da7d1bd26d0edbe9c9512c3395297eadc61b396f7da3ea5c86ed703539b76e8d2bcaba7f644ac5d1229b54c95774bf73cdbe6321d23b6f12e657989676de6d2fe740f8efd218ba5bbdfca7c5a1b1e818cf5ec67a571e7e79679574d0b73d7d))))))))))))))
(br 151
(br 171
(pk 9 30 0x2317f3aa1db23d8ff160d42e155ec3e3aac87e7d1f0b6797f5381c7a9203f386d8c2fe8f0410864be5967d50fa17cc5fd0bae42b7e16e7198aaea851eb66b160b5c0f0cbce1534b059b15a1db55ec42d76787ea531b787d858a2329066f33ccc757c87506dfb697f14a29cfb21f60a7e3d6bbb8dbe4f36f74b5cea1f9f416659d263d4296e1f359a951d49b2922960815a9496f45039cf0a936fc5c8b1e82f5cee0b1f6d9bf608f51e37e296b793281382b22751436854901ee60d1522957b366fa67c546177d2438cc5f6d53b7eb1177e42fc8a0f5c19818a81b06a8b3c3feeae322bdd2b5d9edf9f5bb0cd1be24cf0d1b42484264d9651b7ad6d5d5c3e2937b1a635763fc58e70b30840c1d5d74b7e06c907ebb5539bca359e60ed2161fcf7cd9235fef23c48a79c3d2eaeae94bf53e8240946a97395dd39a08decc1ff2576d66c7be6cb7f7a14aa514db738996b5e4505254ed1c1048d646d91a8bbe07baf1b20f3c9f89a1f1483fb203d150aaec7f9411639c1bca158b366dacd0e11f3a1c5adc4297c428f1754e70ca0f66735287c6cc8e872942a2a35e52442abe60f87bce6f95dece4cdf63236f4e75b85e091)
(br 178
(br 117
(pk 7 19 0x2a6fe6ce65b8954a6f459bd751cf3e175415e51b6738f00df37e2a6259660b082f3cf25982d71994cde9b529cdbd36ceac179c90bd2cc2a59cd26db3c5db5c9233015c51e1a8d4edecdb72b4154ae22125a95ae0206d691f542e990192ce48bf11d4a1058273d889a2cdb6f51fb2294db856f9260aef91d9b3995efcd2cc19c924ea41f750187)
(pk 9 26 0x336f2937ea99d4d9536b5333ab66e943a4f5981c52df86ba90cfe6318f87554b5aa51f5359214b519531e34eb90b14b2853ab9d1b7af2151488d943f6ba9db3574da5a8f31e08c11f6b9d54e8f31965525b8125b3e6781e6d37e52fd40ccaab6c9cc1a936f41980f1f39e7c5a5ba17ec6dd1b3dad217368f1685a65e716f4e2137bfa274526ce2c7df39e81abf4722ef9c42d77ea6f5d47a2741a1f8b5b2ee7982a32690101ed739b5a79ac87b169996e230bdf87b11efdca173e1edaf26048582f6b7eea4f9d432ee3679c75dfc79ce04cf96e23cf32bf44eb5a8f3af90e4ea59353a2c4eb5a9663d6d1f1575258aa73dfa9e47d26a7739d4dbf6162d63aa14f5d49a7f3673d504a8caec519bf2a53ceb8097bc0f7a30705987f8b17bdb603f290ffa0ba62f78b420f8911a294a1587728593a15bef3c296b85b9d5215a30c809f7e4f3e211d9f4cfdc1729b74f14d167ecf6fc2d7f81aa5253fbd1cd4e991cc0c6f7c8e6f734c72d828fc4ab2fc2923d909d14b6eab6cc93cd3207bd275c930e0ac2ed03f14e9738b679954ceb4cf25a49348c29e504bc80b054e7db194f4c99bdf8bfc1c66a90ddf))
(br 179
(br 115
(pk 8 22 0xe6e70b7928a9915934639517e39c9a06c4f658d38ce9d5eac559ecbf99c75210f7521ef6857260bba784da55504f6390c8a2ab46233bb9ce71d5dd4399ca9d275231f5e0c5e08f398ce7df17f46cf7d1f47a26c72ab179d7a6a9c429312ceafbf06a191131a144d46ab57b791f1d5b26527f7c67498b4aec4263033482cc3d81dfe2fcde193edd79c6549b9eeae6ca9c89e6656d1aeff11ca7d288a309)
(pk 9 26 0x125fd3f5595752da8cd9c53a8527aebc6797b6968cf6315366460e0e527be7d539353e630ab9ef1411488c1d5d3aec80e0783f9ef9cd25b4968d498991cbaf55abaa76c8b4c61529ca594ce97ba45d8f614eb650a09682da6349efaa5e4ea2d0a99fbffb10b9e32ef9ad4e2c429788f7ff4162954105f887a42f33e81c8b9e5fdbf57b379d5e5dc0a4f53fdf0a67d52853abc9b39e49a30b22230b5b8a717b01d4e250657f29c6c67233a8b38cedfe79bfb24fb7a146c872320ea4472653233b4c8143d5927697ffe859e99329b37fadc966a6698bf043e556a72ac640b35fdfa5ba4dbf3f5d4da6b3ef646a6fb68cf14f3773599684734995ee5e2d9794633db7cdbc1b08f9ea66995d797dcfd3c264a70a2fceeda391601c90dbc4de533268567bcda09a3919cb01e49b66ba53dfe79cf86fe0c8e49adc2f59ca64591e7))
(pk 8 30 0xa9073df318c19546297d92bcfb403b05cfb458853e56796253fdae5530db4e854ee0b43ebaa5f6aa6b2dd3e6f10a4830f3b79cde6253f1e7511d56a645d8bf17835ad37d276934328af24d55ec5d9d5b70716a7cc66f36d48527a1ac6617b11ce6750c66b199d5ea832d75291a7db716b7dfa2c6242b4c817be6be51be337eaae9897b32dc0654a346b05be751d45bf514520cfc9570a0544bcf145a77fad04daac103eb5b735abfa9b7c19852e515bf4958b6be8df99d23972f25b8e70a9221548cd567535ac61cdad94fb050e60b7c63876dd0a14efc1caf619608b082a654d56732dfec852af7c3409ad4389e2fc5d9b6b10fa4d1ede91))))
(br 156
(br 113
(pk 8 28 0x369199fb4db4e17b58d3dcc86c0f9cf2721c914f952c63efcf8911a6a13c98bdea6396dd271a3c4fd89d4c7c651979d829f24fecc6ee23549fe2fa7c4ea4b6e1b319dd4f2d04ebf4c9f6a65b458d2fa532daf12c18a14fc8e41ef532077d8739f5467ed04b664335e8cf33e238a6d6d87b6cb049ab7180f4fa286cb48d630b4caee34be84e7d236c8f85a7de7a996c8b151da0f897d34c8ff11c9d19d9e7cf5fe73c513a1b2a4f5e292696f6a56d367041c4a39f88c1c8b3e095b326a706c1ef7da7db2934389d1fe5a2597e99119394c8f98c53314580f7a9e9fa92367a481acbdbf50b5323949d534e88efb56748f2a67362fc391a7653cbf29fb79ca647c1287cbe3d5553a7c4e9a4513c983246a61997d3ea749fea2fe087bae46b187e0f86c9d0bdf40f78bfd)
(br 115
(br 101
(pk 8 25 0x47b681947271432e5b724a69a4051a2b0cb663d86c932388653af92a1597f64042f7b4db8b336b4710d2c5bb676ea609d5fd6632838d632218871f3e7d994322b0aa376666cec19f72491fc92602da19032f9348659fd5589f3917cce65010a8be0deece9bc33867e9048c7265da17d48e36ca8c9d20bc52634193b09651fedb4967e63b53293564faad38a54ab4e3e65f1dd9efa901d4ea64d6378b538c972d992de22ec5e92d6f9a99f71e2b3efaf05dd5c1620812195329e63dad9a8e6d03c171a032a233ee176f735a5cec17e6c5db95e51e5f2689c329f81b6fe88c8ba8320226ba9723b97e435322b58aa55634c69d209dccefd7d)
(pk 8 30 0x2bb4fc1a399d9f533e54addae0f8c9dd1a390333b0c90c72f7534ff91958907db49afa23827c9c4f3b46a48cbc4561f2f9bcc6ea3a8391ab38653948e5b1586655833ca1d48e4de358f9d5268c4379118f8ece57db36caf72da4f598c64fbafe9ad0f64e1b0f8ec5f757e8ea726bc98eafa632d33c4d679190d2ed665bf2ab7ba551afb2cbcd27b2379d41b3a89d349dc72f20f8c9a392abe4e3abebf43dd5956d987ccacf3127d4d18d6c39d911c0f1f43e757ea98ecd7393d18dacc439f8f04f90abc52a2b7b8e59a8b49a4f8f964b931bf463dab115df3389264c7a0717ddc4755a3cde5ba73947af7220c99b751d57c860647cebb5acc47fa55c98e4de8f538b))
(br 160
(pk 6 25 0x33dcfe6cf271762dcb414e2474c2a7db6c13a479f3eeff11d321f054138bdafed608ca738d88ec611df7b2337cf244623be95d8fa9137c4a9930b45)
(br 117
(pk 7 19 0x66c6b4636e3eea43539bc3ed7c1c75462c46fbf10338a7535c78a53a83866990efce0f83f5d75fd45f47859f7648a8a46a5f15398d4f7eabe3fcb27d02abe1f770ccb322934463e775b95d10d1d49f68f53277039bdef9e16e2caea353bdc455f0f8648d52f796643a601d0c66d1ff6eacf31f9)
(pk 9 34 0xf32f83366f692a8c5f32b94b76f73fece70c83865fb1731a8767fe8c146d63679b3581c333b072dd91f3854b66d964eade89e0735b047666ff76473d313a99fb13d2ad70fc331c90dad52b97f582751fbce270aa94d70e5917fcd1a0c9d9fb267c7ea3630320e796f9ca6b2c1954f994cdb3adeec8864e83247461b4918c2ff9f399b9f312872bb4c4739e496e6d270d9b2951936597ece704a8e341926c468d7505fb3f714f9dbc7752548d7ba8596cb5a993a983f69f366c475ae89d461f8f827a99339cc6fa0da197daf825a74331785496679dcab6e5c9357b83324391b065d44d8363e3acf93fb20dbcd1ac752231db788da993055f5fa5a17c6ffd46f396c1f2759e7e81d345a0fed1ec513e2ff398db45aa7fb771f6d78ac4d87ef11c98275694958a986c4e2d3b8b15d1649fcf576fba903a29ca1927c1dbcfd7527ddf9cae9685a4cfa5b88e1f8f)))))
(br 116
(br 166
(br 103
(pk 9 29 0xe66ccaa991ff9ec2677ec39f2f67d9766cbee71110f7e67511cdbbb0ce64a4d0635d336909f41a1716c9c439176f4d65b210e6145f325018ff3d8482d97d2fe4accc171c9b7a74968619c61953086a1ecc390850cbc2127e1a5782f549aab377f176d93a8b65e3e1647d909d57d1a1f8f8adbb1c92cdda99cd8725e9726cfb3082ecdb94e6d9f9e79848e6dd909ff257372abb09d95b2dc639df0dbe79e2392ce50d6cccad9590bf9f0a0ab6634da3abbaf6cea81ac23e6cc152edf466fcd8c2fe998bb6b650a4f07b0ab472347db33e799857f041779b36d96a7495733659b79a7ca3b050adba5e344f3292a06495caae995c95b34b6edf6da4692d9b3676daa4aee3e733d5f560e45c9f99b0b8bf75f562b31b653e656df3c07b326a6ce1353fdf47d1f99fe495dc6750ff0d171c2888bdbc171514d7926acd97ea64fa72976d989e13db484d6c12d97f1595e2fd7)
(br 101
(pk 8 24 0x8e174b96d3f299ccc20dca2d490b80dacb79e534316d27681b0b9ac0cea425b21b6d51f66b6c8b73caf0aaa96c867b12a0d24ac55c697e0bbdc872a426b6d1ecee4cf0655d9490479536ebf2576e18ee29a9d4445faf82e611553208f510bb0699d412085708e4ca767bf905ea9acee47dca83158d7b21ca1a499fb408abcdb7611d1acefba5c76390779f4cebf64ddad8764ff66a842ea1dc92ec55172ba4a83cf3aa363db8c1b9b8a996c569f9b726a0c5fbcc28476cdb747a4bed54bca8a5d715327291d4e2fc566b14c88f2ac1066ced249d8deb646ba8045c8d85792992f4b)
(pk 9 32 0x249d49ffb169f49f84354757b8bdb3cf0fcde99cded72c87f872f3dad46ca994dc6361ea6a4d0434c2e02dc68dce99edeecc3568bb2c90d51f7d002fae50ab69357b9a746cf723d5608a6c1a935605d8f5b47baa5bcf3ae6cab608de4d5f67c6f58d9b2d8f6650fd757012554edc7b30bb0463d74f87cb2be539d356d9964b8eb85d75760a7c5e431d96d2cbab95634ea0bb364335b05a76987e3eb78052c7d9f5397c9d0ecdeb7c20f9d4e4f2da177b90c0d5633a9cb67d16d743944ff30b88eaedb8d4e63011b676059ef9ca67ce2cac13ccb8d56957d33a2f1fe10faba33cf69c54e01e61656d60afa7c3ed9fd8e49c766df328ec1ef72a7d4cb53b565327411d7c7c53655ae3fa8ac07904ef7be8365d872e9d1f6cd9b6d2f908be5e11f5c32fdc902fbde743f02ed79c45d86d56210fdbe3d01ef71eca7109ac07d76577b34fe799d0fb3dd4d987ce6a9383b21a9d565bc2f2fb851659e6301e6b57443553ebdd9b153b9e4ed6655e09b65b0a96e1f485559d2ca9d9ed933eacc6d67b316e1472175786efddf4eafb532155346a7d4e396c96eaeb7c885f1ec1b84b61b358c60f91c9a0cead9305f686171caba85118f)))
(br 181
(pk 9 24 0xcff227b6e6faa591096dbd637da9c0d568f1ea14fa1e8757d46b181661b4cc768d79cf197cc5f03dd20599d4a087b3a83f02cdac5e50bf65559c24b3c1498cdc690ccdb7987c876ea970b40843cf797d80b0699336ca035b01c79f68f10a499584e697198593d8ec2c81f30f636048662b2dc6804844bc691a2f6f31ece23971e78be9b70646886faebd1e12807b7fedbde4a9b2512b7856ea1ca34170ccb272db7f27517e97d9abce4a90cdbbe9d419e78acd669aa66f24d1f59eca7d8f85bcf785b846528267b18aa65e7610cf2daa2f6635929919b95e76b2a85efaf01c8bacd56f453d55bdaec5a8d5740c5fe785adef73de67ea74176533faf0663e03853af9875282d9c14607601175949558a6c53f39e2feb8d6fb84dc6ea0d6ebe55b8c0d7dbb328acc6c13aa9b6e8c10d1ac9955d0fcc3e47c0cf7642739c982353a8daebe75108e42ff9e702f6330110b767555b9d9f5dfd8fa1f07f5def8e67d4ccd62b4906ccf463b2183756998125ce43b75008ba4cf11f538bfae79016bb3d26f700be9092e19c37e679e741fd36210ce5692ff619c7edf19d527)
(br 96
(pk 5 22 0x440f0b9cc6dc60fad86a393deab3c07aba2d37b651e46f3259f51a3b)
(br 157
(pk 6 17 0x8d0f5f4565cf386c7d061ca1b64063f541a2af9f3c17ae8431ff2538187d263955378340785d6c5b3995d06c244c2a739a4d57bd12e73e7532060d1160a1dbdfb39cb6ab85)
(br 178
(pk 9 28 0x5fe39615607f3e14bac92fbd9ac4e24f4c8d1c67cf0d74f5985febb0403d2eaad7495325679ef85a5ffceca30a4a65158ad1f955e67253cf97f8a67cdaf85cef2c629955f99ad82df439b62b4f995189ac98532717494ba7de66306b7d4ca4c7ca6f273deb710f5d98c8c9aa7c3e966c21fbcda9d2709dbde08c17393fb93edf3d42fd9f644cf05fefef0e79bc0db73962d4b9ef7ff985bf3e09829a39fecb939304ac2a3782ea65ee27855f60b31cf926b29540c9a2d1f0cbce6f93072ebfee7ccfde9f7be08f84dec903532c633d54f3177dbaf0f939bd263f33de61a612267984350e4b1ecb9588153380b4e8b8ace4a7db9cce6305eff1632a7b25704cf9f329c94ff3ec7d0e2b436e305ce4de8ce737a4bc987dc33498e54f0bca610bb7c0cbffcc2a6c85d188c89547dae935b)
(pk 8 25 0x69d438fa8569b79e6d517eac1069735a0d5c52ef743bef94e557ac51addaa3ced040d2e397eaa57dbaf06a4994c619d9e25f289cca93b7151728ff6826360a7db7a685432bfa64db91a68f6b10212d0d0e675ab7368d278079b4bb768d1f05ce6850d47b6ba5cde8d11d9d7ba952562dd8e70e5f80ba5814b9b66aeafdbd13d267d588bb28e1f17e2a28e6155e57bb5cdece80b9d9b21))))))
(br 166
(br 101
(br 87
(pk 8 24 0x9fa4971f76d36cfa08f9b6f37cf4f7223b11cf95e1379bd92ed5fc42f71cd7c761527e856fab799b238f34645f677138be0f7ef8c26f155b0ee483055f6105242ed21681a48f6dad6a17761b4ec182f37fa2995f1085f23d3218b724d6fb2f0fb845fd0ca7ed3aa1524df27299cd8474942baf7995e17f711ec9b41c95fb37d9b4685dee3b7da4b69b41c59e5b5dc03d3e17fa6b40d2417eedbbb0588c2f360b23072204da2edfa4353d4c2e491ed6e3c372535fd4c80f1db7679ef9e7b302cd0ae903a4a7d5dc5228b216345fd0a7dda1dfe917ecc31e3e918483b45952548edb92bd7bdde24a3a3cbe4b17ede6fbaf39ab)
(br 70
(pk 9 23 0x27e1749729512fc36617e8edad0ba717d91c15539706ad229be85c45f6690385a3e7ca897f61ab6821bc2e0f79a43949df112fe427726e6c3b0bb36ebd4e4d51e153b92fb955e2fe5b2fa594cbfb724a18f63b92bc7af73785d9b53610a88e7e2233b68f69c46e6176ed6aad4f5c49314fb75792af94d6b7a1492866b420fe9b634a5556492888769d781ceefd4a9e8bcfd6d57e76492485cea856d72dc7dc16cdbf4fde56d21bdd2a2fe773d35a5e4e30a055af66a2428ce14484dba4aa645e66f3aee41a9571aaf024282d7f115510a546e4de33b6a2872ee2a8b7ec914ce6c865f2db6b494ce11b391f250a5a17e4d55dfb13fa65b77df98b6fb7eb091c6ce8a264253cc16f347b671db6b20bdcb89534fe1412556ddf4f34b17ffb6fa925dc5bd9d929f6c2dba290a9622338d83)
(pk 9 30 0x3e8867db5be2e225a891b093505d71494ccbb2abb9025514cdbc1aaa3146fe924d497b4cc2e693b951d1a08e17be9f039488a423613e43710eea2295389b08fbb1c9bc179c4db08767e49f1ee425b23b6cfcb8807ca5cfa46f7750c6ee4aafe22c2754686cf6852a24fc528f564d0bceaf2dd97d1e1a6e2a8ed136a71c9e5bc440b9766fab2da5c0bef94edcd6a9e55977a090af26b4085d5e08a1455542ffad5fe47b72f789edd81effd7d89b84d92fb9addf06e54857bbf76421fb809ad75358869909b0a758f1ee1ef553596e48c2474924909d89a152f8bf2da54090dedf683336151a3d31a3ecc4351c21e6d8c03cdfe80eaccd8bfc2d3292138a350ad981a66b136ab0a85a49d9ed4d5585bea7378f4ee4d1ca2bca54c66904b364e2a6456c2cda28bf791ebaa4aaf68a38ec12daab378897f675e45fb64a699f8c26f55a4812f8a7c48476d17e3da4d3c6d061577f5445635a19a5cb1e6b4d65e0a81ef5f3346e44717bc9e2b3588f6b66a7b76cdbc4ad8de11cacea2243428f61b972adb4a389ea7532928f1d8bf4fcb643174b)))
(br 81
(pk 9 35 0x1785fec0db29217b7e8080e2a990d3f7e4eaf35f3e8df07d1fd84e2e753eef635afe2355c28469a094aa28dc65392290bbe92a64fa9f7e83eb3bb2ac751cb29f5153e32978a88abe5a24b5d7d0ade8f4fa3a83ed0bf93b0b7dae062d3ebf69813a3149d47c47e4bfb18473f4ab8504a487c439d795c53e17de6599497f0b746ea4b3633e8fa8adf3d1196e4e9b5e6630701c2f83fdb58df9665fc9e7e1d51a14650a5250af70b90c42d79f8b54746a293f31a67dfc4fe673e0fb593e9fafe7d1da9cdf0f96409d99f5e62d276bca71185abe3eaf2543d7d4542b7876297e87d1a9206d9039649a090950a13f94f9e5acbf9d4de5798eba0be52ddb64371c89d0a766633f49f7cea0249c3ed9b761b8e4c7e4a703afe7d368337bb80e4fd64047f83eea234d19614ded99f4ee2c3a858344eb6603d746f733a2e77367be0b7d319bde6b6493787caf428df15f6632db66293b83fe55d03c792cde64fdb715a6a669bd5d3bb5a2dc79ac9642a18520951b0a2bf52f80eea6fd74aec979832ba070a51a3c345f0ea2d6c566b79abbae531f56e6690cde1ee59cb817ae2e2dcd683a99dc091)
(br 86
(pk 9 26 0x34f2e9d66db711c67afc6df945422d67bf929977541428be156dcd20abf6c97655578a799295eee46bcac5e04a389b249512ec8cb68f7e89eafc9c45e2ecbfd0b56dec3edea5e98e6d23b38b8546244f176d601da66d0a579d0bc3e179774e55ba46bdad96dc4f2ad7cfd0724ecc02fd668ec144f6e534a99164e2568f136a74b1acfb7e8d45e226d57ecd0bb9c5ca4d55d349712a70f9476dc0d4652124bb0a92c2e7757ecd9adb73a5f82b29558bfd71540f795b9a829f9dc3e1b0d68cb7853dcff31a7c5d89e54111d6caad9854fd561f1663195196e3eba85333539a4ab532bf8fa767daa918be57c2cf86be15be5ff5c5f6d8f2a84ee12dd33348ec52fb2fe2731ac95045fa3cd2fb8a9a8a785334ea69679557f37ca76e55d458d3ef72ddb36ca9c7603cbfb20a5447be0f938ce42fd88d647a8f19051eb6dacf13a5b8f4e63b53a66634f89cff37ddcdf2937e28d467a3ae82fc5964c6cdbec8d84883)
(br 188
(pk 8 24 0x16a78506f54c6236f2a8486caa4e292ba3783bcc889f8b539ac594bc203ded9cb2853b1b38881e6ecd2decebc884354856f7d00f3d3367d04aacf955dc650b13a9c078f53eaa7d0db0a15147d842cde6ae89c121b01e294542a9cca428382cad1e9653e551f37a8a4485d919b4d514123d2d86c44be966797f118f83f330dd4e8f7d86c763d4f8a76fb250462c0e9986cde3d01e9faa220fadf544eb7a3d2c8fb9e22a77e91e1214ad135273cfec139d89aa31a88f64f31126a6fdb8f3463b31d74616f2379949dcff)
(pk 8 27 0x3ce742eda2f908596db30d8f43fdbcd9c6fcd95f84d757e212bd19e59d1f1e47c9cf25744f3ed059b0b2bcc62d0ff279fcf7df9728ac7b4787c2cc29f17e2f3ab847574bb33ea0dc4cf4666c1c3d96e14cf6f46d51b32fa285d9b69d378eaf7125ecd2cea5823b189d9b0bb68ed4e9f37bcedcdb9bfb68f4564b5fc4fb5deedc64940f554d1eda63538e45a168a5fcdeee3796db4c2420fa32fe522a33f1588468f3e39c90bd2c5f07041db8de7a6829f29541087363dfed4d9d2d91d74c3e644466cf0a35b4af6b8b89b3211edee8d2bcd78dc0e087ddcafd494bb686da6a9ae56e9309760597c28f44e5fc3e17edceefa2ae6c736b6cb992f9f60ef70fb555e358b23de57f282d25367309e8e68db403c29a5e76e31bb8e66dfdc881)))))
(br 171
(pk 9 27 0x75aa213c77e159ca4c0ecf09ec62683eb2cf460f60352b650ed24f1610ef9eaede82f0eec1f6f85de24b0379859481f06df6826fecd9a5566b10826db08bb7985de52e0d1d4845425f3b08425f818ee4b8a5c88f6ede030d5bb10bca4b7cee6f1dcd5d71d4de024eb4fe71a6bf2bf2952b6ea72597c28a9c57e267a9ee70845c127397f6d83bd57503d5d039cecf0f6c6d63a97f4ccbe5914a28eb87cc17df19a751c9bc07b7e776f86e41c352af9b98db61a7255ce5fc72dfc11ac9bae0c8602d1834b82d0c428d1c8cc2137a5c0c63d73dda36e17f15d4da66de25cab6fce429360abb82cbb6f60b5fe5ba15343e2b1869e933186e1f6dd7f936a82d84ff2ab08887dcc3ff7e0d1a0d790ae5cd9a14aa2b6de77917252cf3cf98340784dbb7af8450ccf1490cbf85dbb6d456fde52ecd8f)
(br 101
(pk 9 28 0x2a9585d14751a86c20ba51a556f3bfedc5fd0403e45f8f17d2caad925b59b79201b98be1abddf6eab146bc8ac2db237b585727364311b364337a36acdbaad3f9710c122ad0d2d1e154bbdc955f3c8f6de53218b8df2401f3e279a700f2fe1629538cc070ce4ecdb6e9a531b3cb3616066f7ea3ccaee3cb785ed2e1b3a81c2dbf468ad3bc517f457ba5cee1df3cb452538d0d86616030a8b8bf4e0cdb7f217ec1dd833920dd5643be1bf64df80a7e6b674c48acee4ee015fceaefd436f21e8bf3f19a9ca749c79e4a27523c956f138085ecc3bf1d49d144e66f9e22e28b7e276710d8bf062540be8fa423e866764b9d45f90cf275213cd7c76ab37e4896ab218b84d5a79b717b062e6b3180f1dd51d5cb1b75f1d98d079ad1e0ef711cb82c662ff3f164ea7a2717fcf25c8e6679b05b7fb14d2d0a4d44e6cf84851b0090ddc85e9097563406de55032fc170d48455428d95892be0bb480eab3f3aa9ceef7f3b25)
(pk 7 19 0x4b4b1b7db3d14bf856a69dc4d1f2a87d159eddb482ffdc8a8067b1701ae2dffb9bd3ec7d5d10e965a0fb187b6ce4cdbcee23275f791e59b2afba2e742b6b26a0215213dcbe47d21957df69fa3de76e617917c2790d545336d5cbfa9de2293beb9ae55615f97)))))))))),
(br 174
(br 157
(br 183
(pk 8 28 0xe71100a73d6119f16e4890fce7fb2ce014e5ade673888b1dc4493111cba3b698cd9c25e66585814c4774f9ace64b3d4671589b01c02ee3b88f39ea2b25a7efd582dfc9f933af44845af798623f508722c3165bc4771f39d7fe90bd22ebd1027f7adce9009c9cd1ccb872b700f59ea759178863a21cf478a24f5e973448bcdf626c3f02e11a6a2e6d067df78ac04cb0b0f7a383eb251c83f42625ba7e1e95c18b2f08cb5fc18d45ba9ba84574ff98ee65bf42dd784d879c7de373322befaec18d4583d679cb986a4970501fb98ac72a2ccc404350b08287bfe9b97f234c4b4dc3117a26c4c9577450b0fa7c13a91b05d080aeb3bb05ccf3b209d7f67d913058ed9a7d428a1f1fe5bbedff68e13ec62c2132ddd2a74fc724487ceef18ff3d447a3f9)
(br 173
(pk 8 27 0x14e1ea12248bd606aedcea932d54b4b255896e06c1554cb110b7cc634fc53883521ebfb77761fd25bad6248c47f58a0ff1375add9c6d034e35d225f7bcaa4cb1178935926aace0c4db35ed2f869dfd4f6ede5268a4b31273d101f471baefeb143d9aa716caff53ce66ee49d9cb392434b5d1c4cd106a49adea09811cd82f3f703dfbc3e7ab74b3aa53e275848992d13ac7bb47de7f0601f9d5fb)
(br 178
(pk 7 27 0x228ee75f89696e9f136279bbb4c4aa858dc9b6efe60f5b7b39808cb7789b28e452b49008296bff4c49a5189dd9b9ff18ace5322f23cf9c4f5280f508f445b4ff9cec3267cb383d927f1ecfbfad83f653d0f1f7c943fec341fde5f7bc66250fff8dc89e310acf54a3dbac356d39bf57a6b)
(br 203
(pk 8 28 0x14de2a50c7a3b3d822207dccc69a9eefed3659ca7ff5c59a83dd3b16c94c62e5eca7e239f594e94ddc92b059112b693b3bad4a2797f049cd7a2969ac54f36d9a9d9cb389ec4823bb0d3f44af3aa4ffb18ff5c54cacaef5a7c2c3e7755f22e273eca2bef1fe17e410464f3541af894d7f58ed13f240553cc40c5125ae21baa2b141e7670b694b732c4f3cb1223372717bbcc9fff888f60d75a95824dc33b7ec79532b32cf262f119bd29b9ccc4a497f2cef319a697def21ec14375599dc9dcc4a48a2b8aa23201cc5e434a6444f6b)
(br 208
(pk 9 26 0x1821ff680b76a602bbc7af471a3b2c1882d495582e8e3e4527dff111fcaea79ea3fec4f1809828acff515fc8c63e9f07e28b7169b9acc1c6ee98c45b915cf51cb2c6ce5ba853ef28a3ffef18ea41886bbc2b8571f83ff1b1d15523d4e41fcb72d9c5b865ff6d95468eae8280b15a0f91a3a4a1ed0698cbe8e307c8f9a0bad854c022cef3fcac6c164c4ef32d3e2ba287dbb624f5039b6f216d665bbb9f7d51fdf7b9da092c2c732370dd301098241417624f8fbc629ccdf784d55ee4cc34ae4fb9dd71436c567a84f6b280dda9253cac1c15e98634aef2a2a51241408307f92bd03163a603c96f6ab3713eeb3bc040e19314dcdb41ef73c41477fde8a59d55dcb454e826f631d29defd6d00b9b122783f078acf535bc4778ff620cbb16243445820882bef79312fda786ba7a8b33d496a7d6313146b3dcbae998907e6fa6ca55ee8892db41e1abdcb390f6cdcd3faa407a08416ed549bf9a95bd8c6c2f2efeaaa9da453d8c78236fac9ffd18c3422bdfb)
(pk 7 31 0x3982bc6a16ecadbdb0aa556486aa78a2624964fc1e7a82b3fc3c0559c3fafe0bf72ff17b3f14a643c027345a656e8ea88c8934ca7afed606ce72d05550faa4bff88659afa6fd5e2c2a5452f56e559b84d94a92dd98925bc5ece0a5365aa557fe530fe5af77fcbf80865dc7fcac89ff1ffe792f7fb))))))
(br 187
(br 136
(pk 9 27 0x231f51abea0b1dcfc9c4d8ad42e74a8047f529e88d430e0a390cfe312e7c21d8ce7068c49c8c56a1052ca7c2fcb0c1374a1dce06197896e3f918c67f84f3e18c504e621f8152cd4e3fc8de3f2ee37b1d82bfe9b9ddba87f70170e1377611acdd6795a93438fe0aa11cb2c3b18cbb6e542e6472f1bfe09f39cc0a3fde53f3199687918622d370830e2759e6b0691186ee46054ba7f54f101c3db53e3c4154778c4d829dc054b1dc1a7cdb4b51294ec726ec3f7f87f9b849a16ed6c9e4b31de7925430e67ee9e331c15e5719fa042869414ac7396e4663db92962a7c37ff0e4a14fbfffa1b016bb07f8a7b75ea722e16cd9e2339cfeee5680a1fc9d42128c4f51ebe3658052b49bd08b1439e1697439121c317708cb954ed3fc336602e10b21f42e6845e4ad550e9761fbef9149b9d9e45b0b1cee46ff845f1ffd4a4616a14dd8645275e77c774bd53ca846e3bb089c19c11fea178a94c7462202676ab7c9cf2a0d05fb)
(br 145
(br 173
(pk 8 21 0x1f6fbde514066245f315c77c13bca79b80c7a6584d373eddde449df4b508c5822b8283d15c620af2df21ff617b1820b14e59f015ca9660f980bbb30418b9bfc8bbe2f6930dd5db9d0f09b0baccb05ed5d7ea1f95de4bf8e7054579fba881305508cb277949ae21f97f4f8cb8b3f3041b3d09bbfc43bc3527036ecf549225b309bc6e550a7d26fbc3e7732dac693bdcd49a5435015894dc05fb1dfa0b0d3ef3d1)
(pk 9 27 0x7206ea22782526f27ff95e31ff3d4ddb5e412ee72cf80ef8da544f4da05389cd5d825a537a57fc15b56249fdef19af2c86e9f4a8ae16f3ce758b4ef2d899caffbbdea10cb02316fa7c353ff843ed29378de4ac05ddff136f2eb4fdf7a85b315c6596a6e09098e5857cdf6d39a6e1fbbe2b3d3ffe22d09b487bd61e93ca8ac56c34d2849bdce20f8ddcb14878f1ffb76b89ea6584df2bac569bac77d4a5f619107a3fcf5258974e1a8ae966134f942c6eb4e2d2f303271e3773fe457f0c489e9ba7f7d722ffdf20f6d5084d8c45bb4dd4a7abef6c375fd875a1ef2e70b6a3b44f516678feca5f5713615f321c9384f63295cdbb25b4a7c2a34a2d25b0b4bbcbf81973827d973e27a0515c6fffe9413ae9ea34a4d894a4e94aef1def11b9515b0b9bfebb2c94139c5ca2e46992e67fca384d7ca53ec451538b484893e38278a9768d22b81492a2bef509d7b57023efa5dd97f0d0ac4e6deb3bcee225fc2b065f6b0576821a9acb6310ae0d77bca6e16d2f31a5b694446262a4d2a9fd1))
(br 139
(pk 8 35 0xc16d698aff8247fa7e1b8659eb5e2b032df04c1deaff61bef1689d423fc329f18e1071498e4637586e5b86c12f2d42c11ca4c890fcd78ff4a99cef43c6e99714b72b8a56f5ba398ad9ac8628c19f044e876f87fb043d4b4a856760935897ce390231495fe0a1bfa7c6314659a5ba5c8ff1892d2a9fe92dc8fc602bafc8610567f94f97265d382c0ae7aa6f9de65872dd3574f8ce8791e09ac76bf89fb7a4ffc828ec5a4b78d4a3d2fe9febc0f5ff5fe062bc54f89cd6b13b9799245e6a9c05274277740cfeac632c0ae9791b0aec1c33089405f7551f3ca29258fbedd3afef233df9c59da2c8b2fe73829bbc1fb08933cadda50ad99677863be02d76304177aff9f6762369b16983cea17def1b44893bc0a486586374650e69576fbf72dcdd9fa9)
(br 166
(pk 9 36 0x3b9dd37f3b3cf6bc488bbf95ce66d9ec15e1edd682659df712c948cb656df28e07b27c716e99aef7a0f236f9dcd5c1a7e031dae2f573451544054b0f7f60ee389894dd3890fa8a53ad050791b7b10fa897f41e9c775e65b1a857032e27a9daa2d677f313ff3dd38c94b90f3ec514e25ff0f729cc92b60dbd89bdfe311a90fc337ee26b11bfe562ad38f4db7345fe56a1144969f610b7343e7b2e386311b6267317f60eec72eec9e72aa3be2fed6764d8dbcadd4e2730d53709b92973d4d6be1599f0f3958932c139b90f2742520f7ab7b30dccc30d13e2606b0f049c4f42b6195c9c46dca06c1586f266d44f5dd375be462742526e13cf04f051c4ef22e112f6be2f9365fd2d248a679de1311057de39309dec497f0f97f8efeccf49df02d84147249df798897ffd439c5129183de8f51cdbb35aa2fb7fc19f696fbd2e7d9d937f361951e680d7f03574b4a741ae6ee99e2b41b0bca84be920bbda9154ec02a0f030d4f6029db4ebbdea82f3ba5b7fd3739a481)
(br 175
(pk 8 23 0x1b66341edb92db991582e1c2b4ff390781e5c441230bd88989068dd94ebef22538b0844efb33ef160936c13c909b9fd0463dec7d8b13899ce8eff30bdc815bd889de2732d0e6d91d28c6874f9142c671308e121f9ce965aa89c2232e945616208c665aaa9c44341f15dde3bfdc0d0d828a5b8a2858ae9f117de0b77f23ba59a33104c2cef23117daa989678269fdb9297de6e08bc9de2b98cb2cf4f98b4dbef7b93e7a5fdf752c6c24b74a7e9f49b763978de4ebf9c34eedaccd5c72e779310b1582caac7f673bee6e467de31a90dcfb869729ebef576318b01234de28449e9d7adc8ef96232c0acf72858ff2727cac05a72fea9116b)
(br 181
(br 137
(pk 7 17 0x1e3e9555087a0aa51dc4c189eaafdec23bb7d84b2fbd553f465fc465706c9531a93466e0ef5155e915cdf46a9c31ddcca1c62a121cf40ad115f9cc778d2e02a33ba84bf8efbe3fd847a87d760db0dbd15ac5e274bba9457a7)
(pk 9 24 0xb0ba561912e769b2f9482db9734dfc27d21967235068cb75a55e21f2ff511a4b4c3e41318a84bfa7e6706b370595cf2df4630f91e7c54a4e09c3859cca324aa4b41b3c6a24f05b4a56924e65199c35f889e2b52b9950b3c8c60d2f5d760b29ebb3067e278af7cf104c5a2b1b187cd28d64f14a366218f32012b46b16a304c8e1c316d8d46b1ae5cf324474a2ad02492795257eae69b4bb9d4e1695d10a7c2362732c56633867462d7325737cdfc1399b63b00b587d4e5498bbc163599e762ba9c07a1c2f09b6730ae4e9e77c5682cb4ef7de65ef439d76c1189b67a2c5a4a8bc5ace66edde3bcc4f14bdb454a613bcae8785752810d050870b40a4b943558d4497b3d1a4b8859e86ad2e687ffdeebe91a6c465c3e940a74824eaa972a9145a6251c31dd926ef6fabb0b1381563e274afe3d4bed63774a6b2fec16faa8684fbd37a09cc46a3b6f85f90eda6cae0af82137decf0487eebc2d267de7fa1e19da5be8ddcdf0347a0a6389ddcf252c3d65ce4631ca98287b75b66f40d9d83416a4aede5bd74a85157f8f555f781b3b2d2373898f352e99b90f528bfb))
(pk 8 31 0x438137704139b0c3aa85862735fe7a3120f89c9eef377cd4a07bb03bcf47dd79cca38e5861c0f7cbfc9b18dbbf60289662350419b90e6ce6d9cd9e92bfc09ba4fe189b3bcac056b04ec95ff53e7baf2db32ca858411f35087c5a0a624ee27497d99636f7c633d0d189f7208222566115e31686b0a87cccb4fb7c2cc75d9bef30b49128270e0b6fbcf0c16ef1b6278cb3bd897b91466e09e780a2d0b7b961358ac1ef32d0e7b9a53bf04c13bc16570284c372d7cbbd0bdfbe09996779dcab722ff625824efb116e8c4fb936fc4f10f79ee4414e251c77b59266ee5973767dcb989377ba9b9cc2a23577ff1bfcfbc219c4db0bbc566be7)))))))
(br 137
(pk 8 21 0x9ba7d4f134df74aef7d4ec23d1540a31615fe2724db608dddeb58d74a2b0b0ac2d847a054de1c47ce5535af78a113cb90fe90f7c655dd2acfc7df4af189cd6c34dd0f772fe3049c26312579ea4dd4ba6e8796d0ef515c0b02b1c33ce656a49dce4dce6263bfd863f799f0782bbb85a0f2ce184fbe54a258454959ad0f3d4ece77aad14613bef612cb1d1526dec2c7287b7c0bbdda4dc6eea4e5140bbd5c76a1e2283c2c4d9b7096d2e59cbfbdf74573592cbe9f81a1e9ba5deec72ce1bb0cee5fea83138fbade84f154ec25fd0f61fd9bb0d191f78dee9405fb3ee5d37da0dc9b0301adc9688648cbf8bfe121e44bfd157136dbb41edf5297d37237892b305722f8adac1a7f)
(br 167
(pk 8 30 0x1ff6e94a7df91697f15c26055d8570f75b45cac3009ec0cddfea845a16cf1881297a5244f53b0d3f43c7bdf2bb779caf537c07bf7da5bab70d46973294b70b3d43539a4d3fe8e349be624403820d1da5c0f507bb3497faaf57759bbbfcaa550676556ead9ca72988ef51266de95c9fa54de95e6eef26e92dee82451d807bbaadeb98d21deedbaeb4dc5bbfc6a15cbfc184ec4a6ee933dcde51445a086aeb06ef66e80c578a9537f76310fcb217fe517fa033be5c1de36df1fe1f0dc5779508578427de82b0ce7613d8e7fafbcbf88d480d4ecb4c3e76f80b429b897658a73899bde080c5fd87734ef80a6e2b53c0b349dd396e26eb6c69dec5fe9befb12495fffe3201189ffd88ddf21606c332cb73bcf587)
(br 127
(br 207
(pk 8 28 0x1fcbd72919dd504aecbaab7b0b3c9e69e0fd413b9cd13b7ba549dd014a82775e94be2a2cdbb87da2f49b25a7c7eaf419ea3f7770c43b77952e3ad7a871d9d72fb5547a61b68f64c3dbd0a56924d3d0fda1a54cdc49f21b96e812dc8c696df11a424db17b0f0d041d5552d337229104e7fc38bd0d3c49fc92b9ff81374f971fccd4509552d96f6693d40d3760bf404566ff2cbaab7b53cb2566ae8e693d405a08acbfa6e6d89ebfd83259e1636c920c6dcdffe759d90fc329f7a6d0d19)
(br 212
(pk 9 27 0x87125a4be683ba87028b381e23de90e5069455b3706994177fa5c351b654dbca162b0fd4ac71c89e077fc1a115c9de54958a4b89e0a2606e09fcf272bcd292c2d5585373b0774a3fa1e84879d82724becf0be53b3b35682efedd619a4044f6f4f515835ff36c64538287da239796b33b9cb23454dda0ef925ffe706c0586557fc647f13cf53ff245661a52fe3d62b413ccdc1ed7e1c1308e82d12c9ea2c68cbbfe738d8cec212df1db7a3fe261a43bf7067c6c856079c5f6dc137cfe1fd7f118f96eaa2ff1ff94b3910568dbeaa1b27a9c3f918ecd33e6c989ff8becf9b8c3da1abd394976ef75dfd2582163fb444f159ba638ff01e7a82b0d0f06a279fd842f681afbd86941148af8726382811d87f95f7a1e3bb4b0c4f06af46eed1fc33fa1def402a5728c6bed05e2dd3ef220d21edddbff3d)
(pk 9 27 0x10ef7259cc627afb7487a1d4f02d7afd0994f7939ee4415ffba43ace3493f686d462713c56e5c143c6a2ce875b8b39fcdf36af58905f13dadd36d7f89b924397fb7f74b71fc0dea21d7cc62f56722377caa97eb0a842cc6276e8be871353ba3a48ae7c27a4868dc4c9678df26c0bb2c25fe72ef97a2f678a1e9a827f110446c6223486ffc59cdbde8a11686e63284e42f689b3d53e87bc49d8c489e6f9fc20b7b6eb0c76de97b370834a227abd9c4d9b6e692c929f1fcf50d4e287a5c350fedfc5ee19b49ed10267f529b6625d61ed7ac3e52bb237289bfd0416ecacda17bd0ffbd8db529dfc7fb77b4dfc36f95b4dfc3e35397f44f2cef1490083e3fc977f6ecb3abb2343c47fe5fe6da5c3425cbaa4dfc0a8af505ef4ff925a4447f4bcdc7706a96a8386be1fcc489626c934a6daf9ea4beeb05d1c3ffeb7ad15c897dd6f4d25ea95373d53e776219)))
(br 116
(pk 8 35 0xdd84c692fb649d8233964262d796f5fa89d576926c869670d8ec39fd0e439f2063381ad784c3ff3c7a629333cae658b3b7c0d4603845f220a7fccb1eb95fa967614984c4e9e46c45bd13cda1a06c97eef6189bd5f7fc57778b10d82bfe6245a1f61638c52692044ae0a7a86863fa5ba7de32b43676a35fe7313cb737ff405de96cef08ace9bbfe93016c431927ffc67eb7f2b11b7a5b069270e3b3bd37a17dec3a5112fd7340dfaa7cf2362784a138681b244e9bafd0829f43bc4ac373bd5d2ddbd61c1eaa19)
(br 122
(br 207
(pk 7 25 0xffb75ff77f75b74db13ef83399be8cdb54ef013d4697fdacda75d2869bb622966e6b5c82f51ed2d1d9ba06df970472ef27726b068417ab99a4bf34ef3fb779435ee711c3ce69e8ffb53e26c0d372f41a43db407febf9ba538aec19733ffe3b394346461f342d878bd46f175b6626cb70b48c7e1dbd)
(pk 9 27 0x1ba0fef537c36a918b59e163f889cf94d226d7c1ff941bff0da1ab8a9c2da08fe4f3b94936ef99a26f0c53efcdc04172bfe2dad66d878ec3f9b677bc4835be22dd970feb637d7c27b12926b36c36690b73babd25c3d374ae3ff6afe0bfa3da02bbdbfbd17c3f83dd985c93bd5db74cf27427adc77ad8b39382dcff691ffef0c47f131f793a31be04b93bc345b23ff1d802be692dde4e8e8dbd8dfc7f9dfe218ecb0dd666a49eb0e5fc47bd1257a39c3969bade90e3106bbccd2da4e08be8739a48090e464e5fc165fdf21fff049e309e4cb25fc121b7dec70fbbc1343fac69659bd0d3ef034c69c3a4c42dbd32d25d6e6b497d0f139e80418e08151b5e2f96dd6f25e97f6fa9c2dcb5d8c62387759673d45f9227b7a5a0265b253891bd5dbd97a053341aff8262c3627a1e7797f3f80a4a81c2c2b5643e8c33f49e38792be4b143ca260b489547d1ce96584e576f97a495fe071273d01e9f74e8e9c48958bad0f32cef3bdb4a19))
(br 166
(pk 0 0 0x0)
(br 207
(pk 7 31 0x3da7b4ea6e02229c5e25dfcb77ea28dfffb9a390b4f8f43503e8e2d689ead23130f72b7a6d016f4b73d40d3772a4aff7eee9723b06b0eaa5889e732372a7cd6de9de063b43958dd92e5032e4766b6f46ff0eaa7b0a587b767a9acbd1ba9c5d1dbb6f6873d9580e6e4c6060a0d78913d2476ae96edebf704dadd7281aff6cdfade9723b43aaf5b9d8697)
(br 175
(pk 7 22 0xe543cc77c461b3933c626625b8b79e6fa313a5922789386c36efd766d8ae6b2cec4a48dfcf017a38361202c508810f9184cee53fe42ce2ce393d6d7b9358291bc49de2797cb93fd29e2abce6cac57f1a77cc4bbf8a2a7ef61046977b4d89b53967557342bed13d3e4b2fe5ca1e5f0d)
(pk 9 33 0x15d83972a1dbd75a30ae625510d0dc13310b4d20431fd13f1be11be1baec1afd32d8776118b5bd2f704cb6f8c50e2caefef21c99b49e90fdd1fe669965ea9e6fe6db0e082bee815446773412d1796bceb099ded037613c9398c2d3316ed3acae4b7b3d389b37446b66d7a9e30edeb947626d0f35bbd37118303992625cca1e27ed53c04d5dece1044d9cddd8282f324b3959ace577a6e7f110502d735beaecddf3b4f5110529fe26fe23f577e9bf25140c4da7dbd61844ecebfd158692d602b7a1626c055050f3bd3f0e9b9b54f61608c40c4db7ae92dc7f3bc4f4fa49eaf845e4cf3776a6ec72da4b0ccb9f9b655d21a414089e02b7525e4ac6d7e89c169ce644ecf2864819892f4369bb0e28470e06591e86dd265c98353e21d7c769ba7cb60d13c9b01b6834fe3978fa38d2e65bd17dfa62462f16f68789edeb94358c4c489e77aff7eba3eeb94e65e9b5d1d6c6bded1b0c2786a4a6e159fe943fadc3fae4769f4bd887fe755)))))))))))
(br 158
(br 137
(pk 7 20 0x594a0e551339d4f6f1dd180987e117d4a5b139dc0e625897d2e0231dffbc5b224d552fa1e488e9b8248ceee717c2d5d91ac77cdfc25a911ad37cf25c6c4baf98f8c7deab87fdf1ddbfbb0fef5556b42a8d17954acf1cb8630e496f927c627b537f464ce75fc323b)
(br 127
(pk 8 29 0x12e492ae9fba392459ccfe971afdbb0e3fc3c161f13acf495f1e8dd87a524bd497b111d4e394c4c97bfc23a7bd1f7a1c270f3b29868871f0d8ed7f9b63d1fc1f9766bad374f24d1363d52da9580fd387b3db27abf40e160d158ca9e09a1d2e043349ac936d3f1189be47e225c57f3f49b093e32ba50666e2a592954fd56626e9e0bd6834a728e6df88a212ee23e1586992134b89c6c8cc483412f1b12983f25dc5393f78360dc7bde6a22343ca724b257b3bd5c13975281e1ca643fc615eb44b87144951f37de3625c4357c0baa0ff7d848d1afbde49a0452b6e64a66cd436dd575e257fa0f0c89055666bd0ea626dca021fd4ffc46ac49f2fedf231ea6aa4c619fef33c4f4e46ac47ffe2fd1)
(br 116
(pk 5 14 0x627f7fcaba7cc6f1a35bd41e7a8bd6a7df904b1e7)
(br 122
(pk 9 28 0x2c51acf16b7a1519378d7c4396cc4d5dbd88aa9a5628da67a83c1a9394f9c3134cbe36fc55fef90f190392e872f01c090e6b3bdbee70b013b2fe069e31cabe873d138343d2f06a326283d1a163e1783fc9b666516a34f44e165aa1c3d7fd4f43cd69b83da7710ba881d7c2d8d6a8097f55a46f20f4ffefa1c311637a37deeb058d83ed79be7f1d6abdfe2d87a48d2a6048713cd9b5796f4b127168541baaefbc6d85b7a260b77927ac1f87c257de8d7c774a14f6a0d78b6e436ebbfd4d62531acb9ad4ad69257d9e1893926370f06235d93ef0c47c64c70bc359377835439d9be872ff5f544871a8ecb2afca88684931a72fabb3189cabba391da94f5a178c98e8783eba13a1c4c2f86d3c4bd317864ab89e2f8684cd60f93a1c363b9b8a60d0484cc57fbac3249fbd5436e71da0f17a354f6b4f42949d7c55e1f75bc32691104b9c8d1ab8b7426a7bc6734dde41a876b47683ca71eb7c5a9b97838275f588b04e1a5121c08934a2f8f9aca38be6b09e6ea569d04b9d07d8862930e5292687dc404d60feeb4eb94d5c334ffe78d7f9f)
(pk 8 21 0x39ccff18647f75b7426162bf8b098f6eba6509ff165978c499fc17bd1375fde367efb53ff546f434bf867fbdd68cfbde3c207bcf62c21350b1c5ecb24de311ef85867d124ce49a627de7ea8d1ca9e2c569993417bd6f1faef4e5f96cd85b36aff986a96e2d4c56c7eb261ee9d50a66562d71d261296eab51319262cbfa6e16cc43d4ffff7cc7de87bba1ecde868c45e5fd18c7a560825b56f7c8fd70a35826b0b78d26b123791307293131eb04b14dd11f)))))
(br 154
(br 176
(br 183
(pk 8 25 0x3e12f1e68904a64dd3a254c488597f7defd41f9bc2df7c9a35246de191e5708e6191c4472fddbfe46ceb350a812d20b1f9d324224d8d120a5862f23711ffa796db69e31aafcd6928e228b0c6c3c829abbef6c863053bd3e62ceb350a91a3882f3122eb7da58e7a74466af86db566376228d11d9de6b41496df723c45eec33597f0fd411fada258ba68f7b86e048fa8e1892d1a536db7d3efb0b3de485586f500b1e59c3f2f5504d5c2c62afc45ca2f4fbddf611cd48da74f528edfc0b056f918886ef76df3)
(pk 9 35 0x3dcf20f417ff2b72528ef246fb78b9a83c14d67daf53e789ccdef31e28982443fe094682967144f5a531283da6ca38374df69f78a3cd762294ad82e528e9bbcfb856539d6de9f7b96e6242b8d1b0dc497e8da59d66225fde9980ac12f4d69b9186e8f69d160afdc8844a2f12bb48bd2a5fc2497a160a6b2374bdcb74fbec39224cfc8e6d2f8b4a545e494bf8ae3ec3498658acc6de77259d5da351e0ae92dc1dc98828ae9541eebf29f7391bbe362697888b8f4e8f262223399602b7a7dcffa82d4f0c7fc58891fd8defb51cc249110d497e4cb6f947234941232c44a386a9f2317bf73329b0f9a7da3ca2378cf3d7351e631bd96378b3b928e0aaedd25ba669f05efa3412134145725a668c6fe79314d2d1ec33586a5ea7c222f7efcfde7949378dc15fc8577346dce1b947f708e5585f7a35330dafe06f4c26c2734e55d96e83c8c2d4a9224be59a845adca232f11ccc09c37b82c9f499ad3713cb6924d31e930d26e9492dc2699996c34e1e95c2bafe79fb1f239253718837f79a4d6f7f3))
(br 171
(br 167
(pk 7 27 0x6e9a5f7d29ddca2f5454f66ad366f13c729302abf10f9fa9fe4da32925fca63eb13754cac3d85e3e0295aa97f1cf9df7a7e1e8cbc9946a39b755f8640a225fc87a72a1ec6f5313dcacd46ceb877de0d9887b2253d366e8c87c1b5fc532b2ffa7405650acce932b887b77688e15bd562656f8bca74b37)
(pk 9 32 0x1ff0f5a47b75bc5be4beb318c58e6b6f8997eaf23dbef7252304a669f88d738c5fa1656df237c91896ee48f4c7fda73511b4e1c533ded3f524565e58a4d9a9adb47e97b6c3a9edb062964e3a091a3dedab5179ab8f65eaa2998471aa6e6d9adbd8563dad49299919bbdbd412a781f4d93335a556b5f87c378b7fc8c3e1e97ee8b53774c7c0f63ecd4bdb64691ca3847b10384da6f5254acfbebf0f62a9ba9e3c657ff0f7743191dac8813e95ca4b4ddbdba55f9ac5e4656b57def1947144db2944437234ddbef1855f7d8857ba1f6d0ae1e77dfe01646074917d2f9cd56a8d78c12bfd4ee769d4a8ae3d53294a51f17ad4c59b6cddb488c1ccc85ed6a78351e9bd1aa896736cecfb47f99a6dbfc52efeea48dda51ea9bd4f643d7e21e2f545babfd4da77ca68473591bfefbec44823d54737f4dbb8447b0568cdebfc26cf5454f6e9a4cb6b554dd42e70e77d0ef169b1fa3da958277a846246df43b695bc677a649a8efbc3e671ea772a88a21f1796b0f57e691909353c128791de36287145fadaeb4928e190d87d7f))
(br 169
(br 183
(pk 9 24 0x17f7f4e22bc105e4f7aa4c3de1bccf33bb7b7e1bd5e6097de930d87d504bf8f5770bc9b0bfc497a65c90770726c953a0feb05ec3f293233d42d7bc0c3507b7df3f0b188ae496f05adcdf3d16fd6a881fb8055442bc6fbb99dc0a99bce498c18f9077dbc6aecf3d23bcfbc4078d30adc07165fca70d7ef4987c9f0665c781f3d97a79eb227892c0509c47f72784f0f790f25d38c2d046a053b12c585a9b3b104e6c1e68e43cf5da7d8a83ee6979242f7a8306cf543c7a028307bddfdf787a4f0b0abaf5a0413bdf788a7c7a2392c6a02a3c9f5d8470378d4283c4ec2fbc0a77a1e7db7b5166931b21e62daf775f327306ae680cc5f6eb319476f85b9930dcdb603733ff0620a259477333493f12efe3346a18cec4109620979e27ac26f0c3baec9f3d80c5fcc8f5017c45fb41afb95d3)
(pk 9 35 0x37df6f222dd89b26982f751f0c3228e20986d1ca5aecf76246b27abf24a58a22986a6b13d270c51b130f5a5e82748b986118997b73248d1c4209bfb992dcafc9edf6edad2f0b151c7c5136fc4c3499be5ef50d6160eab83161797d8147faff6f74d24ac2f37683de251c514b5c4db2ae15b5864bd0cb2b617dc9ff91dcada6daa272c4a102f7f18755e62f3b9962a39addf6decf72d6a94a38ad3e73e5479dfcd651c355fe6ae6fe78d450f3d5a75ccb9a735dc12f1bef0945ed692e98a20574dac8e2f4fbc39202a4fb8a7e24b2ce2b6b4514f96eaafb79a3c477ba4ce212d4cfefb08e44a7dfc955b9a088d53ec3d220e2aef727134539303f8a308814db0a88ed3a33ff093921b55050c63de315c3346464af12aed66f6353d41697a324fb9cc2f0abc473f7145e3daf36196e4f061cc1a94f1e7423c96b4fb2b729269b7b57e1582a3facfbc11e37c62b9e3f70dc7df868788eeb6398c5e4b1cbec64191f059883561f48e6fb2b1dd824b6f4f8279f8bdf7a84ddcfb1c6209fecacdb4a1370dea1891cc62bb7bf2790ae36d91894fc4a3b3ae655f91b4a772493c2bb15442a0a61833b))
(br 175
(br 188
(pk 8 20 0x78f7d330d84bf1aab4efd9f74f15c952b2c79a2ba5178c4574992cfb528bc31e6917ea0ff26923e6f87f1f678fa9354cd2a27090e5f6238c5ce367da8e0db1c1299a1e3dbe2b73c4f77f439719ac62624474913abba60d8a82816b7f71cd6e8ace5920d91c2a2f051cbeefb5315e9d19036322ba4d4f14717f8c57e33331078df34626a9373106c7f9202d2a1c37fbc7346d62310ffe27deb731e1c8f7a32bafbcd6461627b1cc7b1a6fd40fb7f1d9efbd4ee6e9d0ff4f29fe33bfaa86488aea577)
(pk 8 25 0x13e310293e3bd3df015672babde189ea3cb1f707ea62b910ef4c9f22209bcdf37ec51c5e249aad7e86ef2954fc1f9f6d49479fc11fdc572588b69dd9e9232575ca2891aa2b8934abeaf158b9a1248fe5a0ac69e67e9d29f5f825ee08ffa921babf230fb774a34c381f6cbef78da6defcc9ccc967eefd832d608e4627d308e3d2267ee844d2bfd631e272947a9515d1e6225978051b32d54bfb7b2ae2f11f722fef2a55e8cd52d4708e6faa91bc45bcfd8de15da4dee8f4a6589d1ae76e8dba46f998bdaa258c81b0b0532d5699e44ee7fb2af8c6f932ff2479162ff85e2afc572349b7c95228e26f18cf94c2bb6d1e230e495280a7324bf2473967c4bf105af4a68731097e766612ba4cabaa9965fff48f52ac4626fda36c314cd4ad22218c71f72b))
(br 206
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 181
(br 153
(pk 7 25 0x4ccade28d09a3544814df6215f352c45ba386e13d46a92a6feb0167e0ac38928570507173437576cfc243d285ecb064f577058677c1b02aa2f3618aff78b13df8c78ddcdfd2028f80c95c7b52dc4ece66b3a2f6f94aee03bd50e63cfd87e42b6fbc586bd05eafc1419557f)
(br 183
(pk 7 24 0x1e69456f10f854926f2f674935141e7959c7aef8568c4f41ff7051ebd241ee66fc3ca8a98bc8cdea831a4abc6df268357a87b2f06c2449f2cee6a232b92a46a6a823e2351cebafcfbde5bddc17b7651d9d1ec360b3f0c47b0ae5678fa584defbfcc1abc8ae79920579bc59d30c69f78159d28e2b943e5bc152f0fc7865c78acef2313deaebd0adbe1f064687bf3c3)
(pk 9 28 0xa9fc15ce7ee92b1145e2463fbaccb7de574a86c9bf920f6b0f64f256e279e74f3f111d8935be15052947b9f87ba887cf30db7cef23879e48da507d1a9e33b7d3713ddc05e0bbb9abf9cd1dcfe2b238fb9cdc30f98cf4467758af77457fee83c747aa0518b0bcbacbf95b7dca6fea885524645e0dff70ab742c641b1f026c5260a0de79ad4f0bfc4a380bf78ae7883662a537fac5753ddd8673586cf0dde2462f3bf9832c37a8efe33adee8e2560c4712f54a633dc174ae528e155447b58829df74322f6f30cf1ef94ab886a7343e6246b4d47bc1841e7b2b19285ea0a3d562c37de1f6fcdc070f29446c3d627a8ae4df1771cd0616ab3048dc87e8d5c4ee624513d5371ed4a83d87bb2fe39818a21afb9e21683c32c31589e9bbbceb47bcbd26980d82aa85abd3af0526551665959dd3f5442bd2957c675857e26254f144f55539a6ef6778c1925cdb13cbc61e02b79e23e6efdedec3fafe2f618f)))
(pk 8 22 0x87fd81b0ca57a89edece60285fe9bb758c43e7a3c63552bef028a11be687b491f37d871a06a2795f21eeec5b83a61dc6aef3ef0317b1ccb6150889474997f0882aad79e65e61b7342677996931962cbfbef399e6340a064d9f8459d4979cd41e9ed255f8159a94ab38767f20d5a5bbe69cd061f234bd9d79c787975ca8286722070b508b4cb3bdbec2cd5ca55a3d2fe56110983f840a5b9d7f7837e4ae287ef3b947738bc31f265934c244a1eb6f))))))))
(br 166
(br 169
(br 133
(pk 7 26 0x3963c7c250ddcd2f159ea4b0fc724683cde65a7ea146b0896879b67346a7e2ba0f0509c76da360ae361798fb836bf9bd0c40fde0afff2fa0fa700c473d4c56c553b28e83c2babf1f30fba853e0639c31554c14572c99602e17de46c3a9)
(br 153
(pk 8 22 0x6d5fe83c571978602bad9a952a3d44bd3e1aabf1459d12415a74d5c08576249632dea2b7b915138410adcc9601aec4b39e095116279516db94fbcc2318b8661c1e61cb8c205259476fb9ade80dfe544c5526fe5e457a8da0b569815a5c16ff8d1f78af86afdca062b87985be273dbfc314d018291596619cb0554052f35737fa38570d47ca7747a130c0a5661b0c3c8aaac702c686593cf543d8e05732dd8b1cd05a9f704e04969f8f4f54fb952e6760f18992c30bfb)
(br 173
(pk 8 27 0x1b4058780d61e2f1fa6178a94df7ff015127dadc625dfdbb0aa5b7b75896a13bf87bfd4db0d44ee6829b629f64e97177358d04bf0432caf872406ffe923ed9225d64730dcc43e0f369572f39854477fc96deeff14e4c782cc7f225bdbee49abaa20f79dd5d9ad7f854fff320aaae7379493bb189399a6471d71e60bbb99bbda7de183298180ffe44c2ce9addfd71456cbed7cdbe617bd41a85f7107d52f28d1797bcd5dca65e184fcd30ce693e24fbfbc87bc4d09ca1f8a41ef533ab71ceff2aed06a934c8786aaed520651d8edf02a2bfe92471cd27bf9b5515349ebf7)
(br 119
(pk 7 26 0x57e8b5fb99dcbe5b159ab9ac7bb9b4daa25f3580b993d8e65ee530f34059c9609ee63bb1fcb71cda6288a82feb2205fb8f777bfcc6d05cc9ab85551734d6a96ef0c6df76117814eed3af53760293e1e1ec1b051a8395b11249ccbe220a076f617f585b160702960ca6f757f1eb8a0f)
(br 178
(pk 5 21 0xddbba28143eae987ac1afdaaaa64bf42e3c45bd35b6aa2156185743fcdff)
(pk 9 30 0x1dc1ed30d8acc5be45ff857050167e0faa2dec0a9f95775bfe44732aef410ab048d42db92aff615a4b7f549f75f887bf70dbb398d51e02f98e6a109f24dfd527de8a3563815bbf70e74dff6ed07854afe4bf42fa90c46a6b02732452f1ed1ea889e7ec3c352aeddb7aeb4979b04e6967e81dee1bb1de4b2aece6a90286a6d8ef0f37f258adea49eb1ec352315c6266529d398c957fbf61e1531251cd5dcc9dcaa2776ec87b5b3a7e8157e0f944f503ad8025fe57a6619cc7c312f04a3126c7b9889e9d3f08986573929deff797f24c3c550d4a72b01a631e0b6436a10554f512fe00d3fbd6cd9a921e1561aa255dac02aa3982ccc54dcb1efb21ea9f33cdd6024bf69cc1b92735b59a3385ed937a36c4f4d2aed9c35189924933bcd5d92d8239a48dba39ec3f58e34c64a5600b6725b76d9d3a537a82b5f82a55cddf9b5835358adb2334977f9cde651df6afdcd6ec9b0e6314e3b45e2786a23863cd53110b1897a9cd92e5f73ac4f7d9b6e50b1153558f37d24f528e325732afdd6d3a8f7aa2bfceeefe59dcd2303bede6f7138b7b273878281fafd5115a99ab9879a4b2311c5109e2f7baff57e2b8a7b9152cd5d5f8ac09ca879ac8847fb12c5fa74db09e2f43ceeb64515ff83))))))
(br 127
(br 175
(pk 8 21 0x697b8db6d21e7f5ff07a994caca65e034516a79ae6e5ba7ec3c2b0799a137299a979d9c2f72c1654fed30bcff1cd2fa78efe2de244f9b82c1bfbd17dca88a227809e61ea79b25e039b937e52a7df7c451b09b647c8e7b88eb8b75b54f17cb94c1f23af80b1f91c23cdc6ffece0de5ce6b99729bfb5c4e9c497e7878575f887f2b9d15cc8bf748a4ba826bed1b6160402aacd0ac7fa9133163faa4ee8f784d85be9f0175d7fbd9c55bcd541178326e0b7391deebfe9817e54c0a8abf2423a6ea66d025f0d)
(br 196
(pk 7 25 0x99d8182603a729cec1405498d09dcf54441aa87dc7b82bac5e7b3e1e6a0314c1fdece8eddcebd340383ea29f07f92df612fa9a7d5124d0f9164593b5fc0636a3cddecedd1e92517a664d9d9d9ab4e97d86e9112fe3f2ec100eaa03cde4a0f11617b97f46a9c2a2f8f236f4921a2b0b)
(pk 9 28 0x5c45f5ff2e41ea7d486a5f0afcc2da0a7e15eb80419ea53aae1ed2ce238a889a9cb88ee97f248ac7cab84d9cac16cc4cf51bb872e1627a981fb9b53f2aec7258ff269dd143e2b5335e065e0f34f1353dbbd18cf29f2a542279fda09674ba9db3110fbdc5e262b17c1aa94ff36141f1e1189869bd808fe2b49018a9570ff1e27b7a0111e9b3c8cbe27c457de6465fdbe3b61aab7a0e2f86835032fb0c563e2fb7dca3fc4e468d553b8187d0797f7dee753b5c5ed90d88ef71637f6b99d00b4d48acd75f2fe1b87c5f6bbb8194cbcdf159860e29be1bb66e26f24e54975bd9c20fbaa98cdede64e4927a0f2ae491530434f5158238c77f81a646a76f40755019fccd6fbdccfde9079d65ed96f6bb57e0353db3ba0d19af539dbe227064826e79b8efe1bf2bddbd06a489e46e74dcdb3d6ff124be99bec11fea7b0a848db25629fbebe1146cf63d49d422ff3da179cb247c2f4dc07249237789396ab74da3fbd4eb497b39d9c4dd3c49d95f539705)))
(br 155
(pk 8 41 0xc1017a3c93992f39a9e2b46bcdb23bfdc5f12892be1a0bc330dbe2f77018d89c4eecb3bcbfcbe986a3729c5dfc4f2da9e150bc35658bfcbc9d09b7b3355fb74692b05bd4ee0a67b7986bf80a3ef26fd48ee250afb21a4bdcaafce6a787b2b7933dea372c31e86a2b84c15c7257e0ae68353cf533ea4a977b7b33da4065e776cb2fdc53dea0295106624c6df32d52778ae12bdcbf080a6b39b7b4509456a66fe187d528cdf734f50da84de772fe16050ef0f9813fbb48ef2b8694d7c1ab996180adf358be9b9469a957edd93b446778ec060afd7b91c0e41828ec476e8aceec36cc2a4b43d3e6b2f957eb03554524c49dce6462899a5fdaf73d44a97bbc1d9bfeda787786afc47196df3b88e93ba3997c4702d330dad3e8792ee2054bcee1f07d7c8a0f)
(br 120
(pk 9 26 0xe6d7230e62b9775ae3966a160f83455fe4667794ad5135dea0ed97241a459b94f9a15d3c3d4afe61928e4f765a6e6bbbd4f675e78607133b8619c19af770a2f76192c1c54f15133b324dcc948f2b6743f2bf557788a98db90d7dd514fb9a288192caba49ac1a767dd05657544dfc1a6b367145cd4f92d1ed78ef034532b0854d6da766eabfcd46e9ba7baa23a7cc62206a10b6fb094e2f9857f9073a6bddc089b43caa45d76f80c8847b37e82fdc47d6df2384447675bb25b74575f9be17e6a788c0b08aa56651161659d67715f689a7bc68aeef5b018fe152db74ef01967dae524d33de6e11468f8929b8332dacf707e9b6855cdce9370554e1e761379ca92b87b8a46ceb68dcf76dcd4db4f33abfdea2d89dd67aa9e6bc94b9710f10f4d23eb91bef453dea2e681b367175d3f7de1f231c8322bdcd6fbc8c24d3ae68ae980d24dfc8c3e8afbd1aafc87a288b65f791cfd394b08e0604062ba28a26bc930f771fbaf5211d265c1bff)
(br 113
(br 232
(pk 8 31 0x23ebc97e889145847312c941bcd53e3af2b7b89e6ed3f2fbc9bd44ee2a296312f29bdd17a3b94cd514ce460bfdea47ded90d91d37114bcc433515f793c5ee73ba6eaeb96494ea419ee41e43c9e922f1106c488a16a7b9552d992fd5f2286ffce6491f2981b530560918ff6ea6e0dca1e979ff8d3fe442fdda9e01a59587e258924e9677fcdb0d8c537230633c5259b64b3b0417ae1fb768d7701d44d9fbc178fd48658c62fe80c27c96ecdbf76756c11c568a7743d1a4d60b3ab7e63b16c0f4169c905e0cfece8a707ff5c54f0f61bf73dd147e7b9dd1634448788912aa8d01bbaa2f25469ae263a2bca5a9edd6748f5c391541418ec934daf5207f83c18bd9a87e22f28ace8cfd629c95f3762d83f39703fa6bc91cba29de55d1a0dc3)
(br 225
(pk 8 26 0x5bce6a776e8770906d3a494b978ee76afcd3b5ba7b3dd251ef548f64707f314bc51ff9fbcaa69e53cd24e86d3f97a4f59d6f75fef12afc475b01bddea0c41a48f6a7ae21fa34d2364b8be1e3dffe02c1fbed37b8a567292f6960b0a9f73113de24470506e29dde5a1e4b499b80dff9f0687707861c88d2f0c76f94dc5ac27784717d4915ea771de2cdb861cb2c6d397fc1f388ea113bc48c707bdc17d1c768d01aacba2b680dcd9ab05515c54f1ff9287bc4858ec7b3988ef760a9e9b9584e2b7a82863d7ae2da6e2d6ed07b0deec10685957f31e264927feb889e3dbef0fb941abe3dc2d87ba3f91)
(br 173
(pk 0 0 0x0)
(br 178
(pk 6 18 0x36b83f3749a6a78db26bf29fb93fea62c3b8593fc49baffaafff1ca9c0a46c17892ae23a9e87aa73505bb39b73c1ffb44f11c9687957f330fde22e5)
(br 186
(pk 5 18 0x77a2ed2a6bf0b36b2ca88fa9c473760caba7c1a9fa35f7bca1ee5)
(br 211
(pk 8 25 0x8a0debbef6c81c8eafd2c696dafffbc8ea936ffe2d4dc4e918c6621b687ad9ab9dc8c5b4d54194c517a926e2a794dcc93ca0a24766a777bae2a899677b76c13d4e66da6e062d2f0fe7336d516754f46b762f3d87b6bee8239792d82e53d5ee1a533bf98ecf32bf7b39a4dfdcd145ca83d566a2cce8f7f9ed37374fe39a0c5ec48d731ce863ff3de9e0f6373f3dc344dd1c776f216bfd9ab3a6db757134a9e3dd4416bfd4d3f72c9da6d0470506d7eb)
(pk 9 31 0x1cdbb72ed7ea6dbf4c3258255d0f5317fd36d5b067bb6cdd4f083d3763a29a9b0d83ff8afc18f6f339b95d610f25d32aefd7896ecccbcbfe56b69ba9e470e6dd989737dcafe4b048c47729577fd4f43dd9c536d2b2aef12e541e697aae201b920a597b5b06cea9e7fcad4cb8abfea6c83fc86df536da0655ce8fee02ad919ff4b3dcbd5a4c7772bfe960eb896da5e0b229efdcc90fa999bb46e4ab96d4f11d377536567743ca7ffc5e2afe42b17bb3851e93fe96fbf7411c0cdbae0a39bd42b02029787e2db5dddf7bbc24bf5377c8d8b4e78a56e9609de457a80aee55c6d9796f3500add832aeffb5dba87d441a35df7b954ffef33e9f9ee7987b67fbabf319cbd80e3de7bcdcc4a4ed2594cbc0dedd766a377642b0692a6fd020d09d25ca15e381a9bd9d5106bf5ff80c8befa92a8db4c20b7b7eaaa9e56f29f4fc3ea9259b66e374ad3ea911dcd36dcb9a9b5dcd77a81ef776a7e4b72bb38bd0f3b)))))))
(br 173
(pk 0 0 0x0)
(br 190
(br 171
(pk 8 22 0x1d7a99a75654f0530a98587cf67e97fd38a31fdd831a7b9101f99caa6cd496a7b76c126e9aff28e22767732afcf572b7655cef6c81dfaa7b7552472ffff87f957ddff13687a84c64b32d4cf702f3e9a843faa9962b988cb8aff8339ff4de0622c1a35ff4dd55ba3e29b1e1284a6626beb17fd3927b8d2dd317780a928d5081dfa31016287c8e366d0c5a51c4f5359473572580a47f2496d2f)
(br 185
(pk 6 25 0x1fb7fa0f452702aff6cbc9bccb0ecfaed20b3547837d7ba778374f0f7caffed0634c7cf3c311c445e55d37)
(br 181
(pk 9 28 0xb37aaa9abf3575c4dd83cc18f05aced73acfe53c33d4aac1379bb4dcc6eaa98b0b3fcc690b36cdebfe9e18ffc7fcc54cf78e3372a9bc72ded4e49246973dfec2eb69b01409170d0780a0de6aa1f4dd4f3b0f3eea91963105668d7cdc734dc8cb8cff1bacdeb196163e39967925329b5e1692b8b5dbb0822bdfe537be199fff0c57136e9e609ae3932a34aa7bdd0b2a4ff6145f3270e5cca6e3141ec336c3ea92f35c0ea9374ddc9a6f747ae20457315084d5d91b5453a99b9375341ee55fe4f35c57cd401aae754b78bc028d81d42ebd82bfd9e6f9992a1c828f83df9a98bd37467381305318a0b5575e2fc300bbaebd82a173956f580f08104b39ecf72e69237cdcdda66be19ba16254cc5e39f64b7fb2c0149fee2f47b04ce8b36dd79e6df4f74968f7026941eafd86608c75c313f805079d9ae2c02c1e0c669180b9a9e2f77869efe3f89e3b32cb39dfc0cf536e98db169ba3bbfccd3067183c18fb8774c77b6cf58e253618f8d26905aee6014c7ac02bfd14de59c4f3dceeffc690c7755469ff956a0f54a71682eb6169b0fc9006e2a61d8d4bc39b1cdb1df7ffb858ed24df4f2994f74a62e3caac1f33d)
(pk 9 31 0x60aaabf01e59c3537a846f311ee6f25aac9d7063248e152a6992458db8a55453b0ec19cc8c69188581862ef60971dd914ecb386a1db74259e91d0f10f92461ac7bcf553d30a8ebdca1332b1c28e37faaa89f2407859146713ccda775c8e26e83490fcf65373050b205928ae50b2588a6237f7309ced0786a4b31907aff163d0287b2c3afbfdd277d61b623ebaae041bfcbfdde32c5abf8f008e74c89ff729ffdd75854472ae34c79ccde3ba78a7938362bac737ebaa472378b01335143fef60dd56179727fe8e2eb309d8540d8772731b3b54b3ad3a0699aeab8ebbfe3c47c9ba036e92c4571a7e65311c238fe4b4f9576ba986ac136ce68f1dc9232f0c62f47925963b69749bc4f1ee62ef24ee80a4723fcc229db74a3bcd1ed3a96879974c47103524623371d2622f0b1fd3e1791231f0abbbee22a979c3))))
(pk 9 27 0x114feaa105e25717b9de4dd7c7b06b7624ffdb649a67a8ef8618e09ccffeebacc34917b5bcc762ffe50ee481b3701776495f6e9ba657306fdcdd97cef1dfb89a7828faecaa71cb3adde185ec36b00b71179bb067abac361dc50a22f6b49a672aff359abae2a7a99df07816ee98a2b0fccc33dfa39bfa6ece9377aa9e03690ecbc2de529e46659de28a6ea8a717fc1a83dca696683d83f6705c905b4d7c3b6e97d4dfa3f576855f7dd8aefd1fcef6ebd5ae5ff8692618b37f30ea23d4ec0299617eedd830ae7fb08eeef30c376a7cab8ab8064b5ffe2ff1ed85510153c1bb439c3032aeffaf82b9ea8a3b49f75fe0deb01affa4ed3cd576b36aa89e0d6e9ef374f95700ffd4f3d586a73597c8fef249de37b07ee3e0d9acd7c31ac087c0c1b524dd2c31bad558476bfdbbaeb89cc1a6b79b0e1f5f803afcbf248c967786add6ec3f85a29de0f609ac7fe4f2ae23bd07ace4de980cbc7b75834e6c3798ec9b))))))))
(br 178
(br 118
(br 157
(pk 8 26 0xb8ffed4ee73038584d0ef20968b64bd6ea6e2d27fed3350814ff889871ced4d95ea5c87e53126b4dc09d1227d8bd8ac38213f26a8a223b74bd4dc2516a950ef1aa412c59327dde6cb2c68b2c44abf61a04bf4c7bce52b3094c6ee494b495fd4d793e12a5c29d09ba4729bc504d14a68b3f0e0f698b294240a224e53d2231bfeaa03b9bf6d5e41a1e87aa7548e245a652f64cd7a54929374384814efd131)
(br 127
(pk 8 21 0x13e38fe9750a6e096293755c099f1e89b8325e683f1b11838e16977fc7fa6e09f2026e2f3e31bf37fd4bd4ce6e27048547f6f84eabbc935ff1e8f6c10d31f95ad073625bb7c1a973baaa849a46453387f27026a5e50fc318c726d0693b7c2c0b2412a6e4fa349028f42586c5016840513284ee9f2caa557f502513c304c59244626e5ffd302678c88fe7fd86efe1a889ec535ac34fbc69bb051a1e6fa7c7fd90e684c71184e57c98f527960888289f7709d4622c330ce542a91fe029f51dfcf88254dd6affa1e3931c1514d99f27a5)
(br 187
(br 117
(pk 6 13 0x6f85984347f6dca7cf4b8ffe6fcb87a626b1af0416316fc3b949bb99bd538aeaed0e0dd68aa2b84cdbdd68b0affc3)
(br 190
(pk 6 18 0x12cab98598cd6596ec9f22a31fde4d66260e192bff2dc63a107adedfe16e6e13fe7218bfe3d6c94c7ddaa0aa40f7cdf1fc2c4e9bbfee8ee518b2d54ef)
(br 206
(pk 7 20 0x1e61cc4fd7c5e5b5ade8f43d13856f470e46e13818945a145a42a4fba473bd0a2d78ee4e4b72c91b0b9295a638dc4d4b42b8944e6fc9967bfc61d5fa42d1649dbd9526c932ba262ba6e6360e88370513e316f4b2a1234989d845a63471d1544376084c555)
(pk 9 29 0x8c4a94be4c71c7f9251598ab64c570680d275cd999e5470ae1ac93c48de47d47fac418a34ab4425cd15ea499838ae27a18b7c1952274350304d7673412a50d4a3ac40c2d333924de65c0f77c37f502d6f48eff2ae51d5db758215dbdc70484c0a2ddb39ed4205ef59628fcd0f4e44f98820d442d429b9966dc392a2b894a5d101ef9cde90c406a3a90418937df028b4ce150cfbd6881a95e22b9f58a1345a8c0964caa31c71fe4ff49253066618d3b0fc4d9c3fbfe0d3d3c7e4a38f6937340a9986eaecd9e0a3099267f996f1a9d8e23a4835d2239f0340a7af24f7ea60c518e19ce7e2ce9de7b2570c46b2527d470416924c14b7798722bc6a518f662d4983da8f348de4a8a7d2e9a0373affb5a9258eea5ea093e478235b4aff9b626d568a3830f414937ea448158299b765bd3ef8128b3bdbfbd770da8a630eb10c5cd372dc7f13661a5ecaba5c87ff9adad0250c4338d5dce626cab8b212eb4ddb58ff793d9d1dbfaa54e4cca41e692a6ffa7472c3f1127ff37e28fed69ad521a6f8ef6bde8571d1d184de4b7774faa8f48bd22c95d1241))))
(pk 9 31 0x8c9a7da747b54b66d42baaec2c7146a88eefe44863e28a0509bf477dd1b7ff1ca477a5515c8dbd3fe55c8cdc359137b37028c45a2cb59249224c49b6d3a74760859ac59925e83925377f5049d1e296add2dcf552c2fd3f809565252a9f63a6825c109d8a094584c7a052709378c7fe38990dc262b49284a225ff2a46a7776f5a75fab08eec18a11052597a186ef117732dbe5ea1ec2ff88e7a39048b434aaffe882f6792686e2b47f8ae8d263d24cfabcb06724d1bfed98ad2724d8e0e63f9539e44ddc31f184d05137cb5e0893649c151b0a4a3b82cc77448f6283147d279232ae1332dad6111c56cac8870aaa08182a56a6e3d314cd5d88f5a7784863fa89a3386e2b89ab8d371fe3d53bf57480f268a25115ca1ca624e5e99d1a1de47a1ef7ccb3bdd21336f0c2689c928ff774563a4c72f1ba47a5ef09a7c5816c7469f74ef4070588d575aef447be43829be89189313997a5a957d69bbff226f847de9bdb532cef09ffe11877eadc3b8256898f9921bebd6d0701f5a55c3535bfe1888eded3735bc6dd113be8b247fddd6aa90d5eae5e9e80e56a16168bf44e7fa5))))
(br 110
(br 139
(pk 8 22 0x1be159ac4e7282662b51b6942725120acf37e7c636fd3c2a37c177a6f5befbd5458a592d6a1c27a2054094b867ffade34a7aa1ea78159e35f8e6ffde02bff4c13c3344252c27da5c4ffc563b9629552eb78bb38fcdd2f4ff1b3ff02a1f27ec7582e9ef9953e2b7fdce12aa5542ac355c21e576a872d7463ce74f9f6051615b28fe099887f23831ff89d13f7c9fdd8abb7dccff8aa3cc36faf4657db7dba5eedd7)
(br 181
(pk 8 26 0x37a0167e9b89fed4fe239858fedf53a5edeae13beddd0f29b048932a9c0ad9cf1a780ba22ae8ae8ea75532a6e5968a4aff73958c6a2b53126b1fcc1776192a1382d3c27bfcc1df6104c596a273174709282a6b4492fb37f09a2aff5c4a781619572b08e543ff58c5bed124a2ba609c15ab495c704b0e7e18e7b55de37da1d42df37b08c5ece1eeff2ffd97de160937b870f025850ea66fe625baa8b0d0f37c5d3d28058aa82c353c2dcea72b9f61fbc62b92575ebfdf7b0b9c1a3104a6ec3a90e6a5f2ca7c94380c7877a50a835375561b451472dd9ca5bfd7a1b3f7867da8585b39ccb38c477270c4e2409dbeaa4d7397bddcf615c70927bfb61fab8c37772b92b4da6e152784e49a821b393b7ddc2a6ff0e43cac631b3e08c5be124ac5d7)
(pk 8 24 0x3fe22e8e61a2b08993f2b32674e7284c14057721cc4a5d929f397a34167fd9ffdf67463ae55dbfae35e9ffe9743b7ab561037ec017adcd3c59ae5085fdb7a03a6ee5df68ccc52ad49fb235df67b128aed3c4c552768a5ccedabedbdc304fef0c4166fecc1d5d3ec4cfb27378aba8e6b3eb0a8638628260bde95768b04b8cc49ccdf5fefbc3a6537d8f6c339aff6eb94353d4d69768f3aa648318fcde7735f7c5aa4726bb7c4ab50f7bd68915bd22494954e6fbef1c26c96b8c03cd7de1b39bf888e92ffb9542a71bd0ff7b7c1aeb18b1c92bafa6511f64df9df7a7e1a8ae6352bad0ec2311f59227473c9c1576a953937d18f0621fcd1a5275ad3b1c9a3dbef7dbc6637394e2aa935e7cd78a8f09)))
(br 102
(br 139
(pk 8 29 0xdf399957124c784d855d9244ab178b0dd602b59ae3d3f87fd680abd5a87f4943fd9beff967679bbf117a562739b5a926b015bb1e01b50609924a26baf5bafb09527d230c0fedae1bbac266350964fbcf6133cae8ce70bdd7df5a9ea02da533f94ec584268f3116e4fcb749eb2bb6f82fde0af9d85e25b8e68d4aff98905b2c659fc3982d897a8f39cc405b511fdfab9ba72af54d9eb56b51e5a159cbff025fffd9cc25fdaf435374b46bbfe975f8c4e131d573ff6a75d89adad0dcb27aa3c269515e7c0ad876d35ad64ac51ecf094873117a0547b3d127abf59193ff78b5bcd70b69bec5437e79d2dd61a7ff531212ac5f7bd)
(br 97
(pk 9 29 0x99bfd1c256fd35a8256b27d5737f665e8d209b7bd1e6e2bf127e09f4739d3f747c7870a2b558810ae9bbeceed7823efccc3d6f78c4e37c2625c2747143bfe28cdeb9a0a58b2c0977cb477729a3d232ceede6ffd9ffe726fe67ea93050cbffeb859c0bff55cc31f24224ddbd13c5689405e313b098414cb37ccb920c65855ba9b815ae2d1385709f6a2b688b5ba37ef5370949d7d919afbe63af40f692562494fac465eeef4bd157d108da8cb1c93bcc27427f611e8e462d04db2c6583dfc330c93cede89c4dbedbeaec0bf7925a2270b77ceed994ee26f5bf62496f9ec9bb6cd66f70df78b70384f9c055e8cb36ef87b5e9af5cda463fbfe5e89c0be232e3c659bf0856df2ae8f238bd379df5a35bbe2bf99b4bd6089dff09b086ff79e0f5123fb687aa6056f23111944c21dbcf5dc72daf473cc183fecde32337969244d2d1531)
(br 109
(pk 0 0 0x0)
(br 122
(br 41
(pk 7 18 0x2b8cfe343989bf2632d3523d946bd63ff0c7a380edea4c4cdf9b8cb5e89333854271374735e0c13fbcde84c8bec0b6981cc5beb575b7a2746498a6630e652dda6df7b9c45bd6f2c4a54396bec2d6d9b3235aa5f7c93ff9d645bd1964e5afde15e6e13d7ad6e6a43a4bfe6dac40c3d0fdb30315ae8fbe18894936f0c44cdf466ffde439117165da97afb6f547)
(pk 9 27 0x37c43b7e4b2d2e6f6d5d66bcd232c9c35a0fbe6d2711099573d37fa390e63ef90f27ce6f996da6bc9040cfe315e494ec5c954a9501de33d87f4fb5e2414b9881572a1d2e62d7a53180b1d0ecf5744f4bb4dbc5bfb5ad2f5370989cb5f6368b4c5be11077484dbda309dbe12a6731139698e33a4dad6524c4c9503f4706ed21ec8bec19cd07b2369b43aaeffa6e02ae9cb4ba481b669f13fbcb5248f6159838e25ce49a65aa9b4ddfe72ca5241317de970f792b7a03916f1af189098ae87da36cd785a4665b4d8ae16f8c4edf7dfb40363baff80e67ed6f24c0e920c38913a1da4fbfec93d1c959b85abd55f501c3666be4132e74f5349e9262a3b5a6f3a6721cb2510b79dd1c8713295bf9d252b7b5dbaae9b7ade6db3104fef33bbd00f6a45f611fde4e6bb4d8f6469ba7cab44c97bbed6e6a39dd66721d4dbed9bfe15069896aa67f7d9bfd1c6f1301d180ed79bf3e6d4384d86cb35da459e5c5898b75377fcaba99a5ce0ffafbede9be4e6cd347a81cdfbfdd6976e89cb25a5a8cbbf3e13f477d8dff78cb139249b5d3e442709a55f7854b2fb6b4d20d47))
(pk 9 28 0x1246218a3224dfd3f09d2b9a21a13ad59612b3cd7c3197bd0f529a68306ef5904caf30344cc627496ba5c14a61332b2c7f7471965e89cc6891af4c8932ad426f57068fee924a9b2cc46febf39be1fd964be1ad4d66ab8a6a3ed0177a1c895e66f8fe1a029b77d6a6202eb4ad37a249fcc6e732b6ad596de15ccb12e6743b5c7f749bcb74d7476b5866dde9575ab9c540298b9e3c6399c068e7c608304a619b6abef4bfcca1a4dcabe89a26217a8987016d46183df01987bdf6704e5c8c9862658f58655c7f06b9d2e0f4169f58c715d2ebfc515a912309b06110513bac878f39d262d5289b4f81c90177cd3f784eeb0998de63d618fecf78dd202f3fd9ce4fc0d151ebcb01e597ea926373abb36cfbcf051bdf7d67da24378f694c42706e4da1f5c44bae3c46fbde80a316f51e4489e4c13a36b98fd61698ad5bd2dd3306134ff83d76d3c6bb7496e6df316f6a0d35cfe799688cf561a1dd2923f837ec9fb1f7bbe13f6cef374b7ac143808eae46aec06129b84da5eff8c06316f87f4d60855967dba3cf8a57892cbfed6c45630df7ba0c729efb389d2d5ad6cc7f78dbbd64dcfbe5133ec34b1d1395ad3ee6fbd439107)))))
(br 94
(br 222
(pk 9 31 0x271938e6bce58ff2ae6516eba98fe74ead1df05d69757618a32bb79daaa4f30935c35bd3cc13a9fb0f387c731fef9c397fa835bd548aee760b7855277da95bd3962770dd60d679bd0e0960cccf3550c94dffefef0636a2d1c9123fd9e9fa9ea154becabce1dcc4d9f7cdf090accae6ad1de9ea10bd912e775b3c87fd9b3a7e2baa49ca50bda9fbfbc952b09cd7aaef2a77a3ccae51d427791b050edf2f66600eb8dffec44a796797249182406d4a780bb8057a0cf3d6ec845e6d69acc72b857b5528b407bd4396a254feaa5b8356a9ffbeb35dbc7dd57760860e3a31638fcef31feb89df7c46fbcefe44fbe552437099f788f5813fbdbc248f779aef373ad5b2c335b5a2653f4aa1dd6fb2c8ae4e47b2c1d846fa98e71cbd3bc5708b3313791edf6586244dfdad2a89dbe2f7ecef749bcaacb3be19bf5d85a276faae1dfbe8f609e6b5319de871398995f67a1eb0c3d314913a7f84a66ffbc6f557d957ef6fabb3bb1c47f50b477fbe71649588aea5232f5cd6161812cb36988cb43c788f3cde32fac1eb1f5c9615aa6b80f7c9c13b7cdec167ebccc6db7c2dcaab82deb5513aa5befd7ef09dadbd3eed452b2d0e153bcab9ac4edf61b7b4dadfd)
(br 230
(br 187
(pk 7 27 0x154a88acc44d912c306aa42a6f9323d7617de13bd5c25d630caf3c6fb064dceee30c9de61537bad9d30ddcf53491ccdad2671e1dcc4152586af32361d7159ea6ddd47bad37871b644fbdbea9de897933588a3dbd6b4d2dab1758241887311365ba7ce5271aa56462aee5cf7de22151df7a69611626fb7ec090678735bfe3f9a59e6ce0b64cad33d7759fffb6b5bdfd)
(br 62
(pk 6 23 0x1623f5c4c4cf2b13c26f3224c40b3c721d64a239b46e32f0465b124dbf5c8c12619af275204fdbadbd35c8a9efbc73825d623f6933ef279ae5a11239b61c27b2dbd60ad44d4733)
(pk 9 32 0x6137d4f7da4b0bef13c7a2d13b7b625517a4412a71f89fb4b7f1ce317df633e09b5464c69a7b7a8713bf57724dea6f05bef998a215ad4eedebec8cd7b093f221fd8fbfe66f8fffa6124ec4ab7153c4493fbcb5770ae6673cfe3c113bde937727aaa2fbcd362fb4cdad47a48ac1926fbcd27a9bdbd2313b35a9033c92aeb392649189398c510aed0e5ad1e5ebfe13b9df655c2aa99b9b5269997aa9610a9684f4946ea4d5222730a95759c9289ffab3c33a678e4cd26927a8a28792f6696125c387d40fcb25c349a6ee7471df3d4d9c9afb5524a556f09bbeaa8c455247bf1cac5ff26b3de4b548ffc99d5d84e72724a61a684ecc90eb70e49efb26c19e4cd9cb25169670dd62077ea23b08687293a71e84c3130f58bb92531144b75094e2cdfe707e8c45855243f1cd253936234d493339273f59ef1cf0f19dea1ca686e6ce6f86fc9a1e484dfa6f3137c88724f5490f84d9ff50581fec349de48477a9bfba493d7f524cdc6bcf06ccf351be891687e317e965cecf0cff66f1bed9d9603229309d7)))
(br 108
(pk 7 25 0x7dcad89bc099153c9b2904389fd47f9634e58b7f6d24c5896fb34d304c37e1962b8c9a9e97e66195f0cee404512a9b548c95905f6664de8794822b9bfae2fd413a6c22c3339ea7dbf515c6e53e3cf36ce2cccc49a70987bf66f8f4584dd48c7fa43c7963b735)
(br 214
(pk 8 25 0x6e03b7ae596426a13bcde11659bf54df32c9cabd611e721dbd4bbdcb5a289cc1222ffd379a3c02a52313c4d8ac278adffcd4475cdf4bb743513c57b4dfb56f50ecb69b04bad4f6c86efb4782ffef39209b689ede926cb0d0b1aa3f37d861bdce97b12d4f54a130561e4ddc4bf9938cb6d5c613d2aa71c8fe0ca76bc2d1cfe8ee022caa1a6d5c75cd926a551e122970cd29f367037fc4d854474ba3c770ac3808ae989f771581f596a03df0684c89888c4ed7a9196b16b825f6227781e1)
(pk 9 29 0xfc44116f6c45a276b8b35d25fa46cf0b7fdbd5aa1d566aa6f488564c93d6e6a37f5dd24958e8713d6abfcd2156137d861561f312e6fffc92bf52f4d28761d76b415aaeb11cd443f5cd2c2a65a6123de94ade8dc9b37a11556fa1c2c7f0ac9b083706137ad0161935fa97b0c4c261873d16957558f05b5e03844988268d55ce1593167f584c3499ffd75516196d4c30f1e08c9aab9dbe5c66fb9ff52a8b0ff1ec2fd4bd9c485110f8e2c326dbd9bd55d6c3711b6a50c63e9e31ec5ad4dd241a4d6184c4e17a2eaaa40fed24c6c19f6f66db6a842c4e23b0cb71fcde066bcaacb137df0ad6f9fa2c63ef819cdb24f266f0c526a84e9299a87ab4ef81ccc674c542e70b2e33d40dbb0a9cc47023f4c405b37109bc3d718c9249dae55ab5a07bea79bfa3cde13a507e5b80c3fdffb2a99ff68dd636db5f67a8091987ae0784038acf39dca95bedacf4f8aec246fb03349af37f3d406a467586966f9be96ffc7bc920da6cde49a6f71269af337986e70aa405d6fb3d4d34c1611e9ede81aff05e1bac89586f64c4efb73bf50f6fb08713fad8ba4135ea749036bae21277)))))
(br 86
(br 214
(pk 9 37 0x7797b4a1aa7cbd1681b5167495c82cf2c98826c6226f3fe61a1d2e62593be990e2d8f3a69c3165a7f265c6d36d3a3a413a3a578937bbb7a44964451ed115a7f4f758315fef30aba53f9334ba384e26494b1b529d8cdb1e22d115d504853c3881a74d323a89ea289bca7f471dc8c999063c31a71ddb6d36fd1f9af7d8f6d750b09ae67fe9961692768544d834c4637ffec0c0b5a2634f4fad4ef225f618838f03f319324c8d48a7aacde58ef3eb1932581bad9e22d115b0b7c129fbec7b35ed7e7077a613689ea188ddbd37d1c989d853f1ecd7b5c3f16110682f64a1f308d324c1a8c920d7718fec53936cd28ebc47679c929750b6b040ee5530996713d4a467306eb9429239f5d42a7be2f7f54e93284bd0ab99b744ffb6f88dbe3bd3af2ffa7ad3c5f6d7494786e780e2c5181d4db28f6fed1af25ad0603a7eb14b523d012f5e68f05699b65c49a31168ca856a7b353b5c930616871be3f0392fd313ad4e678b4b844c41a06e76be105)
(br 222
(br 116
(pk 7 19 0x7e8afae9f2242d36fea36f4b737c57cf32ca79badbae4e6b8c7092a63fefdb5a11fdbcc634c273edad39a49a472976c8ae0a0c7ec38725a0609617dc782b3d97d8e4da4e0da104ecf6f542aadf6115c63b40331056b4db1ef36311)
(pk 9 25 0x6c9686e16461f996c76cd3e626f4ccd737a7e631119de62703f0767a4b5ec54c799193b3dd665bc4c68f37ed6b4128b09e9e53f1c6bd3d6aa63901c2d00f27da79da9be5445b8c22b5164d667546b8fe4e9f37b3c8c2c479c8f6d1fcdea64b23359576b5bd5aa1cd7a97f48f79a9b5f095c1f96518af2b4a593d426f94d76252997b254b26f3891105a1b1e39664a53f5c5aa355c4b889cd89061b90c6540c052ebfcd6220da621f9f6400f2b4a8c571136aaea1617536566224e41886bf5ae325036d803bea618c3a556a5aa1f6487fb29fd4db7a35a1d4ce646ab95fa9b7b9e6f4342437f1dd62b9af5d8487315aa5d4cdf246be3ad58472a61fbc4c703a34b9bcdb15c31631106f992af315f5a016b5e6c108b3c704c88e54c6292d71636419de596cdd789d2970554a68c054abd2a5d57ad1ed7957386e45942178e49356a3f11f6de837295739a49bf3ca65fe8f5a01f89cd0e51c89b7cc1b3305))
(br 122
(pk 0 0 0x0)
(br 165
(pk 5 19 0x14f9da24bcf048094bf667e6a7da8e23eb69b4bb641a0af123b3b7896db017cc51)
(br 206
(pk 9 31 0x112450ec32dd241a3fc99184a9f372276173962deb0d24552361589b9f3138b4ae0b6bc490554ca86dac404d29f094dcc7bc2bbcca222cc2b815bc056f80b52271475c29915a9b9478ae6bdae270649924140d842424c14bd78b7ab524e3c62eb09d25094dc80a57fd08709fdfb1bf24572cef139a6e52b12093ffa27296bacd19713bec6ffd35f75e65eb7a0d0270e9e0c4247a0d55136a77385b35095e62715ce4e77d8587e397ea7c4e02a337d2e029f39ad50faa58814ae6f8941aeb61aae0c44da5c2aa16f50f2353ba3c998ede9b287312f116846d52eb16f90e8c6277b260fd2fa21899e8c2446a7f58b8c1384140482bade226c25e737a2305094d7851b12c744ae58953af8635ea49cc704b5ceb46a6128589fec02b5d2a6f748363de022b57ef11444da9c2d9a8ae27094e671)
(pk 8 19 0x5086e5188829bc059ba49bd5a927b7cc06f1497e8584bf61369f2ff6da480c782c2d016ff9309bfd4924ea4d7d32a40c6f75a4de2220af324101aa5577df9efccd1ef4987e461289305313789c69d7335bfe1674954757405f324b79180d52ff22c21b949d4815e67fa068f7f587350f29d32493372873a2f7acdeebde66ba79ff6d74b04ef235335a6e8711c45f651dbeabeb90f1af249bc3))))))
(br 122
(pk 0 0 0x0)
(br 190
(br 127
(pk 5 22 0xfd029b519b6b514dbaf31c9cb70959efd554c76317bd6a788a7e5586e9610b)
(br 46
(pk 5 18 0x1d7aea7c7529bc26f3111af86922223a9e4cd798d82a92ba85bec227)
(br 109
(pk 0 0 0x0)
(br 113
(pk 3 4 0x1ae16e8ee701)
(br 62
(pk 9 28 0x4f98aa4ab8624d89c64a6347103d79304deba4f1de263b7f5c43116466c88746a7eb8557143912a574753930e67ad15a87ee69bfb19894c581e83a99664dfad3a131ec3f0b3672387b37b2c6bd49b51996499e862473909ebb0f6d3bce1ecb8c087bf105196738284cc63dbc5bd0ff17fab0c6f065abae3fba43f03b3cc7247f91a7de2c399849eb87e3d96e6f23a91294fa709d4e071bcc7ac01c7f98b0c2aab26deb7b04d1ba4cb31a9d3e29c1f3957226380b9c4cea8b11dd63f87e0f60cc422de55b8a9c73fd16e4ea508b2c228db4eb0fd4e0736c2d1e4cc8828aadb739e3b5fa55c263152ba3853b2653798ff2412a4c05a3521ec470cc336b28143f39e3c1aec9b7058ecf01f98fe9f2aaf463239269f318049ccb11c92b058e14e988e6b71389eb7987d69b971a6556b015269c5861f85c3918623d8e43f19cc6c7016da93fe8723ae57)
(pk 8 23 0x3d03d17ae3fc444e12b0c0e47266bcb77487e6faf38e53e6b99ee6da19c09adffd74900f9ad4d7a649160b226b9cd5124bd35bcf5c2c4c828fd110b056bc227f84eeb52ad47f2dd3ea68f37ae212957c1039c1508298326c709586eb55463bc2c4405c113a3932dd1c7e32cc71ebf51dee8f9f541605e74388e7474632f0492b8f2524a231f9bcad2b9cedf55378bf51f509cffa7))))))
(pk 7 19 0x63549e60afd5c7edca875553d19fb4a02d32ac9b9a438b554c4933eff40ea71fe3cdebecfb53d3e06deecbccd7a9d710908c153e8f3ec1b9facfd7de10154f16499e354c6eb35ec2fbcd1a7814ae0147ba5cd16f520d496f412cb01455c0792cffb3ce4c1882bfe55e95d658a32bf06438b0dbc70bc257fcd55d7))))))))
(br 186
(br 169
(br 133
(pk 6 24 0xb10332b68093854f5548c4ed049f975288e5fccb6f8fe020f8eccb498095e994ccb6fa948928f4e0a91838310fb945eb157651c069b7d1a65fb88f7a13fdeee15f0aa4564b)
(br 161
(pk 6 16 0x20f790fc92c85407f603eb31a345a46eefd0f8ac2a4ba502a0ca3ae21aabf41e44fbea4eb8755)
(br 119
(pk 8 27 0x5281f2b912de81dd6439e98a5d822b8ce99f8c0412aec51dbcbf8626f6313bb8e4969f82c34d85a49fcfdbfcbfce43fb129c48f4ca88a9940e3a44e11f042e98f889da4fd2fee1366776c387f28efd15b687ebf34d93ff71e9dc509bef8497011e858c4182255dd36f40e2777611cf4739ac23f92c722728e2ba71ca0e1b9f19bfbd37b2616f122b43910579761188ac969f8f4776faaa9)
(br 105
(pk 9 22 0xce2a4bf286a877e89d244f05833c51f0a965541f1791a6fbca622de0d4d6926f0a8fe112f0d98e9c529355f818bcdf1769e436471f1b5708fcda626da6de2b8ac5ee00f3418dea38de7a01ed871476ae53f21d28d55ee35319ad4e22f23e5294a93cd357675627f2287cca0219f666aea77de6f7909770ac77035882fdd121f05694c62303da0dca94f5773b1dc3729f87032d0c1dae65389ab9476fa7ddcf7072e6d490389c56fd57e3b8a9fe1e13a0300faf7703f285a2abf1ce4bf41ad30a56254ddf9907b79535577279ca6f269d877230b2269ed06a4d79f70f6ee936f1979a2b15c2baadf14823e11ec43bc93f8776f2f24cf94f949624cf831be5ca644f1fde7b7f822113516ccf37f90f9715dde98a3fe8ee0d841e91c766579509b3fd1169b57e871685818f85a163915d141c4e3bd5e8ea9)
(pk 8 25 0x2ae04fb65fec45fa0749865ee854a117df84c2fbcf4221f46799dfc8b0a4bdc4f3d4180c9f5fc59f7d7e379f7911265c445e0dee4b6d2ff8d4d3cc6c1fa73de99ab59a1117544d25d7e0f88c536bdfac568708957f2192b5b820bc8a37472b83f2680ae9f034d9737c3ea80e2a9c13935d1c2d8257748f847ef01fc83f0edf770eb31bef0f69c4564b17a9dbc3f01e9981d56ff6095d26a57d8c28b7fb05510b5764b0352bef75bec9de53e27dd67b52b04a3b9afb4579776f9d83ef3a9)))))
(br 181
(br 153
(pk 8 25 0xa7a1eb113fb49819f7f7bad428a09f39cb6f8624efba874941ebd610b55426392c8ac2c05e2fd2f5e5b2c2271781ac4c4cb0ef1a2f0b1cb350178a9456f25714a2bbb8acbd4fccb556f09de473523799e7b1be99def8d29eb253efd36552b4dc2bcd4f533a7df3408dea395227468af04fb2ca6e2b6f44f14a5dff3196f341e8d3282dcf8c5b9c2a7784d4cdf5fe3f2a257275c45b933c599e2bd357e5ffe283c065a6f0ad537f04624cf6fd3c27eb0ac8cb090c4de95094f18fc9a65857aaa735704a35dc3909d967753610aa1e290e13aa959e31cabfdf09825141c54e55e8e4d930e4c23bc36629a5295de335737a4d5fa1ea45e8dea9328e5904c5078553706cad0efd4577b39abf909c2713557471ca1edffbd7)
(br 173
(pk 8 26 0x15c8da084c62df0332bc754cb60a84721fd1b08c4f2f7c27ae7364c55cef5929be772f37d53a6ba2449bbd30bfcac515737f9b4e7ab8577754a497f1f1bea7acfee13a297f509bbbef1bef118c4ae926f6153f98351ea2f6d8131ab99dfd6702bc1eee3beeba3b5f767343de77cca6f72ce3936d51eb3410c7cc72ddb764c39aef110e26ee72ce6acaa54f45f22a7752472aa7ded77477898c0c8c2359f30f04db68a1f439675fec2dffb)
(br 183
(pk 8 29 0x620f89c5ddcd9d0d6a27a9483cd28f4c920f6a3cd1edbc6ecaf93de7e06a9375bb2b8271a0580fa53961a82c8cc53f6ec0c57878626ec6a392f21e65c1e3ce75cc81855078bcb257476f5bb3d51adb3091846e9773177865c5298d50f2b0ef61e6a2abae8e24bcb7988ad0f59c79313bd5d8ac0d522f01a346ef9d618b7af4c11f7a35efd831b8bc9dea50a9ea3d8bc0cf1b35ece08356659d4598bf8ac0de2afc37bb1cea215fa3a4934793132cee793d9d24c42ce61042ae761f1893e315c9b264e2bf9be55d19bf5fb770f0bfeec5d70ee1633b514662378aed787abb468deddfde72ca9449577db097ff3)
(br 137
(pk 7 20 0xe69aeaecced20a342b2bbef452ae18992858abecbc62681dbf74379891c3c3255fd8404a732561b2baba26bbbef17f17f33b9fc62c4ae9de221e26d7fbdd06dbea84f5352b047aafd52f72248f7d9d)
(br 220
(pk 3 4 0x7d1a2b95777)
(br 203
(br 152
(pk 8 25 0x529893b389ce59652be3297c9a4114fbe6279e8e3bd079cc36317928e930f21f54f26bf11bb28ef14913ef9cb46964e4f2df492a93fd9543177133c678f7d24bf8635426f1659e5bc0999c8cbf855e278a6672f19cd7aa35e6a43124f9308c7673132d4e95544f3d54e79e8e796ae137895d5f8cb24ef8b433899573797f798a6fb99497ab9a6c08578d0b06d7f77bc64a0c4b12ba6e7377f026aee6abf28eee427fb00a30c9638ae241e466f95760b3c2665f7f54a6ef1779bc3139ef65c537c2deaef115de3235513aa427fdf92b)
(pk 9 26 0x1be1f07d96f173515a6dbd138d59aac40c43e4efbc595fdcede8d51b7c2c83d7f81d1426fbc2c62df58a8e52819b65eb042d7fa6fbb772951a736f69c188ceaadf32ddfa384d474f0e6bbd2bd4376eea7d28adbd4fd522bf9304622d3a3bcd50b2ff7a9de312737ab85d3235e77ab1f703f0944ff2a73bdbb55739966eccefbcbfa29d683ec5ac41fe6484f03db12f2a74a83ddc46f89ace6dda4c3ca553e8e0b3c68d7f1c9f7a9c2c3eef79b65febf0ad27159fc5e826e713ecbdd7f9b6aa7a95116a63965c57a6dbd5d4c87b9e4e0925f7aab18abaa66e04c9c7cfbf7ca666b716fa9d547aa92b0ae287f09aff452f5d61cd4a9d55bf62e8ff6124acf6772a62f5d1d5362152c69e067a839b174715d4f7df715440c94cff63939ba3996315315f34e6bb8108c625963975d29341bfbdce52f9797b2f5553f5481c47b8e251ddef6f))
(pk 7 21 0x37c3dfb89caba0f23011dc6b1a86d8a9e3eb2c7f4727f05dfe0d6294a045fd4ea57339bee7a8306ee23ec1979524e633f77c95461b1df84269b996552b8bf93d2678c2d3749967f72bf3117f32e283d720f0f91959bfbd497953)))))))
(pk 9 35 0x35a65959ee6592dbb038ae31e8eeb54bef3df09471ba267626d261f3791aa82bfb8ec2605cd4afb7329f25b77ba239ae767357137af4ee4f7ce8cbd68aef11365608fef626fef7f4d6a4b3a4f04c27e8e318794e1f0fbcdf1f8a78988b726da1e7f4684c3fd3a1c1f747fba62fe8cfbaaf79701f65cb8aeb153c0fa4cfe65b3c570b15c3cbc874989b0fbc476b169b28e7b95a1e9ba5c3fa5bbc1324c3ff8bc9b623919261d5115dad1ea96985bac4ede81c4f04fdc1ffb059daabb872fdc3ef12bfdbb3de5c8c3ffd9475575b7a36c1c890ed6b7a0d2f44f6ec764b0fa6e17a064d7e6b8314de2fbcbfb0bec8e5c57e61d1e9bececef2fe060d15023a6ee767b41a6156c81dfaa7a942cbd3fbed0fa279b5841ef336dcd6ef65baefe0d14e625cddca2cc988ddea72ce58f8abf1ae940607df0b13c062ade8b203ad20f8721f44df68aff43de36f50ed363db5a034c23f913ff6d12fe116d81ccd11c4f57e79dd23608677309dddbd1ce1d4adf0a859de6b1f37a563cf464bf557)))
(br 190
(br 183
(br 161
(pk 7 25 0xf2fb224cb5c63d1a736f6061513649f129f36c8c0732c87c79b610552dedce46fb169251fb413153693f5c02f6fd839b6e7789010a99707924476f23c0c880c76737c56e36a4b9d15be22f12b8811366f4f9b647d647bbc11062d54bd5cbde1a9bcb76fa348dbda4d710b36db4631fb535f5a5b)
(br 175
(pk 8 24 0x1e246d9de1f0829bb6bec2c5e4613d481f89b42097f78c2f641048ef82f4137c09263d3e7dda8a65bbc4b740e2f4f8b0f596455fc8a3e3382fed52029bd4ea90fb645ec72cfe44d463c84f12a4ebaa415b4cf4d72f2bbd937be7089e65b66b9cffaef39d4c4ffb09ebde5bdf20f37996072c9405f65b2f7b5c8816db7350f016f62f32cb3a7c4129a49971e39012ddb2efef207e648de2444ece55c5e6f43c2af130b6cbde936a4735c46aba3daca92ba6f0387e0ae978c8ccb1784da65b0391ef99a1f1b64402f336a39db73705ed0e40aa6105d1c056a1f74889a63c6eb6db56a4e7eb6a3c2a1f2db4e8bdbe22b5f21b96b31)
(br 180
(pk 7 23 0xc5b5529f0ab3a8d4569da611cf68a18969ccb6ebd319a3355263ee4795a6df4f97f03ef782dfa2a35cdbda5b083b239b5c1b6fed8d1bcb8d3ebdd06fcb2243df891fada36d9759ce0f491bffa3b494fb097f75fd847222f1ae4e465b22584bff98f28bbe6f54badbda489df622abad4f78f)
(br 213
(pk 6 18 0xfb2d45efbfd1e92c15fa6585bee49f73e47831f76b9d2d48845572987ccbd696be653ded376b9b6dd)
(pk 9 34 0x1e66ba342af13d5e6e6e5233bd9a8ecb386a151ebbf9670b08253e65bb1130785f3357e18af7996e8e498f054f82c4e9f7325ffec0547f291ef524b991e31060f910151a2f4987cbf82e6665b7c47dc8d03115b0f693e76a5ab58aefbcdcdb1ce2331050b47bcc056f06fecbfb7c2d7992335c2cb662dea6677b9507835f7051cface575c79bdf378c17f60d42b828f83deb8335d25d26f78dce7ac983f18a4bc5d7be6baff0f0df4cfd490b4784c54d89e0d69802e0c3fcbd9dec3ae6687d966b9bd47149324fc6a76879d7234f8ae6b4de1e225b79a2844db132fe6d77aa55716a577897ab9a54dee3d112aea94fb5de68bad266028ede69bb7c62cd7d9be1ef298f8a71ecb00515b4dee83d1e3d74edc9bc1b8d77bcf11a80d337ab95746eb8460f640301b350f790f88d7f3d8cd0ff88570706a332cd8a55f991fa5a1347a299ab35ca1f658366bc1e8f035305a3630ae07504f332f7a7937f58053154179bedce16eb271df36cd7e523b8ed07f8ece7b2ae310fed17bc4a3dde0dced06b712a755d136f1231c792c5e069f926f907bdc2089b532afae36829ccd6316ff9118f94d6e0dace4b0a88f47058c56cf7531d9ac969f6b88bcde3addd)))))
(br 181
(br 153
(br 152
(pk 8 23 0x4dcc50784ce5907bbc9aa17d8285741e78d3aa05d360bec89df1be4cea9cd07eeb9d4fc66f9cb3dac555e66a9b9ba0fdd66a1317bc5279e7ec51cd45dd375cd3717a0f1a9b6a9b50b9dd21efc63cbdd3df3c7fa5a017c4bfcb4dd32dbb0278fd9ebca78b7d3772a286ccb5fc39c5b2c31ae84fe7f31af8dd2c743ea887b7cb2a1725f1fea32c6c4d19662ca555fcdfd53622628622655150513bea12d0c54c5ecdffb0afe1e0d741c12bfebd55cadecbfc9e60fab872fb0b6f6abba0a06b4ce661edda717dcde486241ecb0b3bc6ff37398bc098dac8b54dbc1b2697a448e5d1c7aa709bf550a34570164cde83cc6f19fe0778fff12fe02374d54cb179d9c2d29dff07e105ecdf7384c02938b6102e4b96029fe18b78d9abf9)
(pk 8 26 0x99f74ceb9503758d89906e38b1d26a56eabf50a9e7b49a2ccc3e73c943d079f6ebf200a4aadcf054dc52bcaab0b9cbfcbd37057307d93ca8bcef4997f32d854235f10b51b29e275a8fff2d94984e939982bad621f03529965fcae21ff6f50a63652ef4ae32fade36173b79e405efcad49ae8f4a0adf7881988878c697a47defb09967a45004c4ef15ccb796338b51a79df0553d55ce9bbc57a0aebf92537f09bed268a15dbc8d5883714150f29e62aed5d0360ba54adff3))
(br 203
(br 152
(pk 9 27 0x2a4bff7c1ed24d3aa6de2168cb313958abf2981196a72cdbd9fab8a1e2d735b3bb1cebb0c7cc310fef5792ef7a35e6b8b780458d9ee527541b83cf39b8299fc9de63617f631c6df6ab9bb530b7daff34a2a31dfc737f88a3d85edc9691b76fb6fbcc7f87b5502399929ee79a3986c26ab8e8f17bde1dfc082b7ca3ec8053da3895778c8bbe58d583c2ca34549a38afe0c199ef7a67be4bc8728d147f87b1fe4bec57230fce4bfbc83f4ceaabb11bc62d8e2ac99666ff7f01634b15fe83cd2568ccc982e2938d79bf55bb5766ffd0b4c7df55c2d6d83d92188b1691b7d5f9990147124b1b047fbcbd957ce82d279b9bb18d3e6439ac4d2b8989faaa1fe608c538bb38587eaa4e6f2fe41fbe1304dccf61ff9a907a317fa95d9c20b7b6829c5ee49282783c6cc18f79be7a18b9a66b8ca99b8bfaff9304e7ff88ddefaaeef)
(br 112
(pk 9 26 0x72021b6cef84c4e6b2e3ce23166da3de67b119e707bf50d8d46fc717ba3de6ce9b6a7bd4c701f882c6d7f97ffeb4cf336cbd9b83667d76d947b180d4a2b89e4c166fa379ad9fa93238a0f707bbfb7a5b4ddee5ebcdbc0db589c46bd576dfeb3c41ac68efa53046dfa9fa0514db2948dbddef7bbad1ee8ee615cd9463e7da3c4e8a6bc2e49529309a9c4f2306e6ee640e6b13b1c2f60dbbde2e76f92a0ca69a5b3bdf24bd0f988e6e6a608aee720f02723120fe52941b7601a6e8e7da30c44e46a68be61eec41c8d87b15b4c94eef62deecdd8f60ca71c5fa99def7a1e99b5eb8866eee9e5294bd1d26b8b1cc6d94dde2130e4196cca2bb9c594dceeb31b79ca188360695de7f182633589ecd54ee57475504d256e32ac68d9557a0dfd94a27230aee7b884ff6c117b06c572f5f733072f7535761f7d8d836bd52ba3fea5c628de16d928a75bd6ff9)
(pk 8 29 0x1e754aa2b9b683d38abb2fe8d13d88f5df0f87f5c63cb146eb17f5554fd9cc2bf88bfa3c1954313df71b2be781c4e555939ebb33f1cabeaede9dedf3ce940c1c93a350f3f98c13807dc9af13ea50f78fdbaccb749be13825a9589bdf653cc5bfe6eb2da337c62f3163cdb273aafb6f91afe2311d4bdca48ae312d9cc7cb15341e533f87f65bacbfa941f2feeb55738f3d846eb739fcd6651898c738d8c46bfac3f39aac7865e718bc68d15ff529458570d462f1290792b7adff21fdd6e915dbd2306f7cde398ad07c3df4cebf26ffd8f2e92337ca8ae2b47a9226399187c19bfe71460a29b68ffb3ed4f6ef9d710fa4c570b3184d24ddd4aa9e66e7dd89de6f26e62bd)))
(br 188
(pk 8 26 0x23b13f57a7b2ff0f78b729c5ee4351b9015ad261f83c83fdc47bb11ad86dcf7f2d8105ea33dc1ec2d5f57b8d742931828e288e9d281eeff026ef4da1ef50b60a626d818c9a2964db056afa8a9b11d3c36ef7bddcc3d8779ec2db33353dff2fe60c5f12a40a5fd42d90d96c474ff3304bd8f2ce52805e68e5054997f231cc3e0f20f6f8c40526b1a6471779573c51fff00b4dcc87ad963e67f0a6631bbfdf65e9673c77d0f398029eeff589de5e996afdfac1e4672d5094052b9542baff6ffe85b4e662ce009eeff00b99beeff7062367f8f1bfe4c6f63fcef737c51ef01ff8e63da38bc43de38aeaa12e1014624af88098c93a100d3266577980e2cdec2cc7f61324d183d8284aa7843de77f398cb3c77c4f0b15a7361bfe28aae53d97f95d15e2ab8878aa57734ce7b11c5499cd7fd7)
(br 208
(br 78
(pk 9 20 0x21e13d0f5b0160f07d960a6f74b05e416ab562f1957925880a496e9988fec109a9a1e59cab9961f21ee6ef23c313f9b6bfc4c9de798a8d1a94d17c4a56ff9a6e2c5961ed4eaa38bc5ce7b9891e18d33f95729d8205f21fc16f76fe4a2349c6216c777887aff6f7bf5831aac3e69995c1fe1f3d551328a6fdfe49ffa6ff60f83f6278c09fbd79e4c402a53c7f6f7d929f8200bfa7b6cbc5de3dc154a65a354f60bc6a161496f0146f31f3a91d1d1a43e3e491a03fa279de49aa725b891f4f589d6de0fffa27ac4ef555fee651be26da6ebd3f4eff5d188ab9ecb19b94f1c5ee7be09eee63996877bdec49e78d329bc4a7eeff8ff2afd1c3bfbfa0f2aebfd4f94055389c316f6fb92ba3863e3196573ff14f57a62f6598de0ea917bd9abcd07a84ab51ef11edf62773b7ec4ff95077d573d5c0a87b945c9d7)
(pk 9 27 0x14d9882d286a2bbdcf7aaf132dd602996eb18c79634cf1a3cbd0d5b8de23ea55b5dba46f4b74a3eaeb2aed95553462e24892bbd6310622f7d6e4a38fff255f31e69ef1bddbc37aaa6bed1ea6f37257b9471719cd49be6f15d5265bceb9bd3cde77d840e6cedc63fd1af13c7d613539e5bc65aa95cab817f51477ea5eb5d3592aa02a537be48caaf2076cdfea618fb820c78b4fd5570ad3674d6e33f53fcde996570b12f4eb2b9edd6e5c94f553fc66b969570c4e5b8c7fae309a3f6bd483fd3c93af4e538e25631a1166fd4587b7b8f9e33ca3ff526aa5351718ff11325b21672c5a1f5383f1a2e3a7b719faa6a52f582e383ec7188ae2ff22cceb8f0f9bc44f95379b7afb3d9aea6027317bfeef3f5659cf3712817ffccbd743c7b2315dbd3c47c6f6945773c92ffeb0fe6d8d41f9b83e2b9bfe48d4ee75e9eaea828e2568d705778eb17bf7e95e2e723552f51a3d8af4f35ca3a3582468e2f17a9b279a3013d6a41f07d1b92b5ebf9981f449825fe892bbc2338297f87289310d4df02bed7a5ffe5d67354ff444aae6bbf54dbc9253d139b2c6bf961ed2bfe6bf8bac35608355eb479916d1c4bd9bc5))
(pk 6 18 0x1fe39cf18b5c025ffdcf6461317f02c9b043d87febd494ad709b9c5836f7a79aef74d46c8c415629a6bbde6626faee58351bfada0f7b9787b55c051f)))))
(br 175
(br 213
(br 152
(pk 8 21 0x795333c8aa94fd30b02889ae4c933108fbded6bbf80fd5d38b7ce50837f8db55c07cef20e3741f64166d97be2476701d2d7f9cc83decb12c6995778979298d93a7281aa4bd05aae890bcf10603dd278cf78dd1dd23331596188179c9a059967f2c94abbc60e5fd3e028504d9c1d5d20f5346a4d145697fe64aea6a0b0eaf757e729f4701d377c59fb0720efb72aba73c529fa395737a9f915715ea649bee7df21e7f32b648ab26b0b051fe9f0164c639869a29377fc613628ff1f82d1557184a099655d7f19fe34a8ff0fc9a93a939dbc0bd829960de12b85764f387ea72ae2b859bd526b78fc8db6e81c2c93ca5937e9ba4ef2692f602274d62f31fd)
(br 127
(pk 7 24 0xf47fb9d0f03029e39f072dcb2a65fd5db094aebd07b94e7052c97f394080abd0173ff461fd274e767913a4220fd1ca6f1899cecf01ea54f95d2254f4f88b35df1f50fc4e94f096e12d380a02813489ee978d4a595a96e9f39c8ec87f2f56aa53c7be24e78b0ff1311f20b0322f8cbfa327c2da244aba1343db2275e48a448c9aa71f06cdffda9)
(pk 9 27 0x3d0fecb2dd5d8cb131b6136f197fa4d46b9c8c2589ecf29044bdcf8c5d2a820f8c744b8a8e7a78f9c9bbe6f8339fc88a7f04d6c4f3670792dedfa52c82ebb2bbc71133330c6947167f432d9917eb40215dbfbde1880b0b6c31010652a3133a51f1191b158e3173ac946786cf44f57649e8e4d058982f9c8c8acf274a53105b0a95be4b18fe99ea55ae9d5481d315d778627f6fa355d86746657479314bbe1509bf457167c2074a919bf6ae712cbfc8283ee76cd7f1a4528a507f7268b59656c7a59c071ff745fd6e224c4dd6d8066f622df88bfc1e6e9788d1f589718bd712c43eb8c987a258f9ac56c504a4fe7d28bf8354d301ac43e26441f7ead449d04db6f86d9eba45b93bdbe1053e492784f5fd6a974c2f36cd683dba446feb39261fa92f40c2abde031ba7f01c8c1ed953c621e97a6e1795703021fd3e8d224ebc1e4837e493a916e3d3992f29d4a940d24a7cd0394c4c31f25e862ef2ae1e996f207b51f30964631f038415a9576825ea9552778c60adb8f)))
(br 105
(pk 9 33 0x1aea5549344f2d918f7925fe7bb6c262799aa6e648fe50147c6c572e377f528bcd6d3a738aef184d5213a3f370891b951c524a3ad86f0154927ddfa01b12ceaaefe6b3f6995337739af1e36d3ae913489a75d2b62f0e47db38aa367bd487cb62f1283d78db3bf5ce6f4f9180f0f88c4c9ae6ba4372d71422d7179ad0f059b972a38a4bde9e1bedb69b6c9dec265aa8ff15d526b7375c1b8f1ad1888bfc5a4d7931554c6c1fc0532f5d4eba279b7244e47b34d07bf9afbe2b86dd37352f622779276a115b1e3268cf136f4ea9e038b3b6c0f0dcad5ac276ba2d28d9fdca636ec54a153f58a6b99b240831525209472682f5e2ba2996aaf19ca5e953ccbc678ea9967a7b9d3a1eef80c9e0277eb9cd01a57484f3e43d2f64600939bd9a36e9e099b666b9a6f7ae246e753dd3dfcf10b7ba9472130f91072a38b731e1e8413343ee93788b7d4f52bdddfcbd2c5eedb03c6d971d31624e5e08efad8d7372d7ba0d044cf7e7ae8b20e36535b2baf79b8ddbfcdb4ddcc859abbc604f773b7c4efead3a2f1a40b1b664d6bfcaec7a1ee77966cf1cdb5c45e234f14e480e88131b4554b7dacda74e8fdfc1bf10113a2f449baa9536f8bd3e4e15235af9)
(br 195
(br 169
(pk 2 2 0x7727f53)
(br 208
(pk 8 22 0x1794e56fbc627551b3599e6ab1daedd8f02b5c6d3ee978c2d879c6db77ec8f7bec5ef6db7e355f806ded0f55333cb4f35cde1f529bf54cb6133c15f6b2517a53f5e0f1cfbe9f395521f6c8597be671395bfee6fd30d7e7df7933cfe02af4fb9f2ae15ea9ee074fc787fa397f978aadf530b74a7de354a0f29fd8d87671b36ee22906666f60cb8939a0fb8965e041b0175c3e2f4f9fb525fff655c636f0147fc22afce7dd50ae2539c4f72fb859d5fbbfaff13dbdbf515d575dbeaa60fcfe383e2cf563ec46feb84cdfe72ae6f68ac40bdfa673f904fec164f3ef093e3f8f9cf1e367be6da3df6596173bf427d3269849d67bdc63feaa54dcb387e4d0316e682c5)
(pk 8 21 0x1ce2f54a7f54b0a99afbe35f7da0ce26cda092c2dcc795777f55528107fa537c73b18dcbec2cfee558dfe5b1575d7a37c6c571fda092dfa8bd62a545022f4a9b37c3eaba1fba17a06babb4103d72f780bcefd7406b2f70b0195cddfb3647e1f376ab0b45b61fd1ef78b9a6b8c65ef2c4ffba79d995755748d97f395bf261573fb341b21ea3d7e796bc69e67d87754a8f1792dcd7ba4cdfccb58abf0fba44f2fec31567003dfd757f7f80d675487d55712f785efdda51787ff2b16174ef61e97fb2dbd37)))
(pk 9 24 0x33f7742f5147a55c180cc65eabf3495746f3938fe8dbe8f078db0bf709850794afcd2951df1ef74a2bc64505414ef06d3a0402835b3dcbc36da66e0b1cbfd1b6ab89e154dc55dace8e7f3bc55c5929dedb28fca4b1cbfa4ba67d8974c6dc98ff0a9df0782e3c36dca6b2d4dba3b4a55a6c2bf95c4e8e964df7b1f24c3ea6456a37f4611fb96f6a622efe5bbfdaddd0a89e9b8412ce6b6785964a5e1107e991bedbe0ff051155d75fe55d3e3bea6c4fd374bc4f376985437246d6225ff620fbbdca6fe4b12d631e6baf56adefd5c053f42f751e4b37f6692a089e84c4f0dc50ab7fa2b64367a3fc97ae07a4628f8fe39a4be715c3eaa224ac99ba6b8dccc231414e7779540a3939d719dee50b69b258ff5aa7c3e4e67a3d4cef02e100a4e8ce7499af177c739fd3edf610b551153c83c4f8bf63ec6c4e8f7a3d9e4cc8a7da6c8d4fa913433f384f397d826c4a4d17bf9c7f232822e2425aec8e212e4154a9ebf83f1))))
(br 176
(pk 8 34 0x53117596e07b577f13c2a2deec23ef5ad35abf54807fdec665a649fafe8296708ee61ad2b9c8d544f69d3591ad6a535728e1a9199ae648bd5c2a9997f0d9a4b3aa89eddbf56c9307847afd7afb799caa71e3482b85d8ad8bdbd6b69e0abcc8c2c4f495c5078bdbd6b5caa6b59316d572491e457dc9179ac0faafbd91c8c066e6b455e6e6b532f52462b57eb6ca901fa6e55c507a6ed96f51e477e918280a5e47d7e4942505ccc4e5fdde3994feb494dd6bee0db8f23847a78475ebac5ec926fe6f77ec71)
(br 185
(pk 7 34 0x1f886681bd5ed48affb12cee577f13c1a9974c5eef67abeecf507b22d3627b767ad7e2ffa5d6811ec6ffde8b381c3cb543c4f0b098c557cc58d3031fde622d2b6134a7acd9aaae736cb3bbc5eb9963ba46ac69e555355cb19b847b8a0f1572f6b80e3c4e3b)
(br 180
(br 139
(pk 8 26 0x7f1d74c159a63969d9d7135aeb4b0eec774b1153d5cbd3e6b69e39a985d288a5a73d3c2a23eb99e72b9fddde39a947f2991d6c6e82fd9ee39ee899572994f794715545e58f305eea50156c7f3dc4cdd6d9cc3fa9c78364e6232e48476cc9fa63108ee95b015bd5f8dfba7b916a7c591ebfb5cab9ceef0efe51789c5a2652d8bec316bbacd367b1afd657d5e57133e34068da7b67dceb07ba607ce659cc5a53f1a9e778f5245efb5884cde5fceeff07acb29aff053c48ed5fbbfa341ef41e55dbbc17bbeed463d4ae2466f1eb7c3173aa91b7c7a7305397adba1896862ebf1b659e1cdd9ebb4d8ad469bfbd84d3ef1837522d37e94cb7586354a946da9d7b7c92d5d7d899d75eb6235fceb7960b9add6c97f4567fd907bef5abd)
(br 153
(pk 6 18 0x1ccd726ff68ac2d918f472d74d8bc8adeeb3bca72a06f70c75db2927537370f763d1cef29e9b758297f3dd96f353cbd)
(pk 9 33 0x112f41da9cc85562a5bfd5f9eaef792cd22a6dba0d5404eff22df55dbb3cc0e4bcad96b7105c1e37b07ae7324979aed91ae7f2d91cd27317aa89dbacb1275f94e5fb16cdb90a96ba6cbfa85ba0cabd31d6e792aa55da0855626834d4a105e6735aaff8f058bc5ba50a89dd1de69e35c3f8b47b0b7c5ef37d856489d62a603a7b74e6db23cdb18b9953c2adedbb370582d6dde17aeb0601a35ce69052fe6584c0d83f3da282bc66f267bd7f3f8545e47e9b799ee7ed554324bffbf98201a2da97f37b95bb226917bcd556c4e2d5cafb8f13f902b3926585582a58f2f60f11f6ae5778b52d63dd1d5fb5de6df557d80d82b7de6f19fd55153883927789ddfdbd85562db2d5f6ded625b79b7d5705eb68f36c4ef34f11e7f9b8a5179577986cfee52fe119b845b675fd854cb55015de492da0f67996aa157df4713bcee839ca11c02b9c4ef315cbf9ec99a32ffc2fb113f87ba9759ae112baae15e29f665a9da807d752bed8f4f066b9bb4abd794df5a1965757e3d8897f6fa9e15cc41efa3abf53cb74a188d4ebea4e8f24161ee9b74bf9dea17983299cfac9bb955fa4bd5dd6dedbeddd3647fd8efb5f7)))
(pk 9 30 0xf647bd2e487fe57327a83509f89475898edfcf6a821555192bbf9d9ca394b5f86a4b2ce8f787b2a54ecf63d321fcf2a461f52b7c628a4b7897f224a8994d6aeb18aaa2abb1178a943debc16ff0ae1118d3232ae5bf7bc0297f1ede2a523620290f23d1c230ee695d9ca5151fdca5bbc6d50f2ceaa1b2fe9227af4a57a8302db369b0470c6ff227aa7115376243d7fbbfabf3d694260c3e926f2ce27b76aacb0fe221f6fb9c8c5fd5752cdc050571f03539d1c1555d7ac5420fcdef1b1e1ea907cce1eaaf4cb390f8d0587f06a905e155f30fe0ed932cbd6f5a4f311c71a79621afb8238b8ce92b5d6528a8d2ee6ff05e0953a8d23589157fa36d402f3ad42adf0fc8cb78788d230adfe930fa4ac56b548abfd353cbdfd2c5e61b7470b453acdfe723497884c7f1889ee8e720511eb555efba08ed47a7ef39cefd03a4d7fa9f626f6cbdc14b137a94d246cf15de353dd23931296bf6ea6e55dde452f)))))))
(br 110
(pk 9 29 0x7b89fba3e6a9769b68bedce83dee2b899050890db49ecf7125b7a528abc5bb8a459f3a3b5e66a5e69bb511745b73a03bb92e66a0ab82d2a3cdfcfb37c506dddee52ad99a97b4aa4c16ae7dcb99ab7b0fb46ae870247a59836ace8e74b84db8e7e264574a74726ad78c0d9f8ae4d3675599bf8f769c169d3b8f7c11b1571aa53a3f2d52fc9477fbc974b4fc3cd369bad425110b17a1d1e9fd1664f70a5052950f52278d91bf787b129dc4fd71317681ba7989398f697095144755a4b4fb5a43affb52d40837a3cd1b426cc9d83669d69a63dd14efb468e7bcfe1e239eebfcaed690f5b1dc5f4f06a92a96ecdcdad66d022973515d14dbcd3b21e7c3fa5897a243beed4a205c4fea379ab571ab9388ad5a22412bb4e89914423d3d5d9345a828ff26f4707f9d29fcd35e10e6b5aa9b4d94a046d9d0511a90a33f37ab56fbec45f7a7ed3ad143b1e3421da741638b356f6dd41e2ae057f8a28f68a5d2cb5735b5332f29eda764cc36c7789abbba4a3f496152afa27bb12bfdba6e8561d0f74721dfb6a6f5acb5971d83634a3d6a9721f0e0d78b35050ff732e6a5cbc2f3b0d20a9bc514f9f9ef69dd47)
(br 102
(br 217
(pk 8 25 0x3d26eab9cdcd0a8e676fb72abb20f4b0b0f623d2b9d9a812c64dba7881cb8abb5a316824f02ed698b6b88fa3b7a017a38389a4e67fd99d3b57678e17597f32cdde92c5bcd7679bb244f758a2189576f36c5e69bf153749e9ae3b74bc53f37b35e724ace18dc492f726f1db097f8d009bc8dcd1dfde039706ed1277c4e9b85a0f11de232c351e6b528fe4dcf146c9729ac4741e23d1deed692da48f03d9d859381c1a6d8ae2d37a34eefbd1ee911ef463b4fd1d85a7fec452e1513)
(pk 9 27 0x162f77347bece036684f69147a63d834fd35f68d67f0989c01d36cc7fdf6952b4596196fb5352dab94d2e76741a130aa58b4fd13dce6d0d01b5b454d5702678bf41a0ae6b9ec4b5e8e6db95ee2d496d9300d2e5d0e58b7dcafd3f698fd01c4c053da539a0c02856955778962a39b6674ae7bcfce69bb0579a0e55dd1c0d268dd7248c4abb3a279b6b178b49e203d713f4d80287052aec7fb0fe31589e21efa7b40296d6a5f746bed0116c04539f854e6eb8c43dad9e30e52810c74db7a6ed0e0c6f32dcb1966f2b957dad6bf774036a18b5b44a617daa58b496f9ddece51cbfa345afbd62f36385a6249d36eb7da98bf6b5a4b1ded487c26ecb9aceca615cdfd7032afb46f2d2991dad063b4094f44d60303c395f9b6c64cd7033596d0efb68a9a7f9cde9a6f7d3e02fb529ad0e23d1ca658ada5a5c55ae8e873b9b94a050d996cd525ca7313c7b1963d9b6b169b0b50eeefbdf62f21e6e07b49fd126e962966e042be13590f2eb58f))
(br 94
(br 222
(pk 8 30 0x7ccb5a132ff7f8139d2e0d0d5ad099ccef1fdbb0ab2cb62d8b2d7f477a5d576ebed9a9676f477b749ee51dea70e6ee9e2ae2aedf7de8d613bdcab69774766afd5fe43fba3e1e032d48a9e5ac3d1e4baae5aef55247c380ff403aed625ce640dab7d4f6e99677b9d521367bcc1ff476b9acec52bbaa5bfb26da9a3ca62f75bd3bc4f5a967398624ef03ee4951c1a0db7a27ad56d7125e1e6c978dd6aefbdd61fb1c55e1e658ccc9870ee3bf5df6f346bf5df377ef00d5179bf838624d955c939aaff4e2372f72731cc9e6756f74a217f296499baef334d93d6a46ef46661ccea8e3bd33352f2bbf794fec87879d94af70147147b355c45e6f2ce87a5e9e4fc939d09faf330659df4a28eb938c3d6afb13d0e999bfa99ba7f4b8b3f7bd1c45bd3601e6a9ede98e5efbdd1c1ed)
(pk 9 24 0x54e741b66a4eea1cdfd904a25598a30fda83c1a2fe1b5b39ad23b8ffad0ff371ad5b4dd24db0efbc188f93f739a43d63272e43d0e1eb2daeb8a5c3f3366612ed50e5e0dda55d9d117d9b77af1283deed6a6e9736afe6de50a9b5675c45f4f6f52e8737f0bca28788e83c969f54f35fa81a7f25ec5aeb508fa7a5d3ea95c4c4bef9abfc2a55d62d77bc921f5a5bcd4d6034380e1e79962491a49f9a97f6123d74b9ba0c34acfee58ad9ef4f0779a979630f35e7106a930fb4873ef9b859ac631e24d6c920dced471932dbad337de230e1ff5a7efd9ac8e32eb117d307f4b96e067a77bec45e3bbbc879f2ae17a3c2c47048c9aa9b53693e0f7aa382653d711793d9d6b49655c7376a9e0683c5ece92c8f8788ed695759c27b580ddbbd10f5b73698e68d92c0ed74d9ba3b369cdb57d8d9ae6706dbcb1e8e99a9e2952f76ce81))
(br 86
(br 222
(pk 9 29 0x78b5c154c510a747136202533aa95db8ddc568beaa79b61e45982b73ad5a2fa84b3317864b1ae907135e468a3ccce41dccf62cc9afa6c1132d9d66a389236175b4d9dd0f15ad5a9995d7180522cd3369b0ceb558a1e0cb8d0e28999e8e19b33e69ba7753c6b6b5e25b6f4ae15e5c9718fb8d6ddfd0ef62766d3de5cb6d374c22ce1d330ae6baae6b7b8b53357e978792fcd1f8dd21d575fe3b11c28b580d6c054b21f961e970112086b811ff6a3d0f788edcaa602830ee5c2bfb80d6ec40b7ae0c14ef0c48e6c55d6f56a77bbde2706ed7288e3b7b89fb57d8e65c05871af6143838b7c4acc8afc0bc4b10687b5a1b762b615fdc02a1e579774e9b1b0d9b099935bd7b646cb12b857075088828a25c6460d9dc4a61ceb9d55bc871d814bfc096cd709c7e0d1afcf46bec63050948c310ae4e4645983689171e7769b38e7eaae33ff5b287779cda784f33a90d7778ef3b038e49c2c17acce91b509cb01b2c631b82c8aa49f21f5f9c0604da02b1535a84f81bdcd9f208e54ea95635ab5335c665a1c7f05910d95d7f)
(pk 8 32 0x8f0206d1734a3b1df6f7536d1928388ce6943cb5348c61687033440c08735db9f9a5881ad93ff721e1e6b2a5b21a16778a1df66fd99763829e64b74afe9fb36488ad79a498711d1e0d41ee503747797b7b8669ba74787494782b979a83c0e38bbde1df69444bcd5ad4dc8e2b6747f1358dac4ac7464ce70da7f1b52bac1aa9530524d18ebc15af0fda2279988f3bd88eeded366bdf6f71caa5335c625d0e311fea91991f84a998c4b7aff2e3e69dc8a20643d7ec715de29bb7472d36692f127a28790f5ff4e8bfbc6343dd894936cba34de771397f1a6953fcd41e066d72b755f9478f08e267e6e742f6d57e1aa94d2ab34f97f46e88ae43f5a9b94ab66ba780100d296749828a5da77967a937bc46c87c3a9e0176b3543e66d3a259de93508ce870dd7f36fb8ae6bd7))
(pk 9 26 0x2b87e43d7f0363953f7a99a3fad70581bef051d8c1973456a6227a959e165aada1d1a26fa3ce46fbdbd3457f11ebc9805a34f24a1c6edd1443f34ed4fcdadec3dad7bb4da7cfbc0a5c668a2d37523ef6936dee027de511a6388f623a7d3f06a5d0f6b69e04cc94a7b4830ddda18811ba1f6254b5e0dc04aba1ea7b5a9f859dc0d875c8fd125da34a62c699abb7de277395691aef5890f2e37d3f690fad2a54b6a34127619f8d6c3b445892a5305a7696711d0f375de27a0f68b5ab53f827a7a94ef3992558abf6b507b74470d2d4a9937e81c2d0fca3651c6a4496bf0690fa2ebc2755df781c2c08b50224992cb830ebc9d4bba966b89a51e4959cdbf66d06278550f53d079f7ca23b5aa7ae0a138307cc1409ab8c6d54f4ddca016d449e8926b63d9fe98056bf65ac3962ef01a1de23dbbde28a0f5c57f80b454f6efe9620573bc45125c1b74b58734c7806974797f5c638a1c97fb87855c7f5b2fe6f3bc4e0d47b9bae3b4b1b21c051ad70309472def47)))))))))))),
(br 116
(br 158
(pk 8 30 0x7794cf73788658b854e72e273c518fe55c3210f9432f51371debc19d939434f175eb6922b6b50e2130408e6513443914a18756a68d593755c43ff83a435b22086ac3a4d852ef4ddf7a18250e6f63c72d36d12d89ee68a226d8e153ef3fad442d92ae2b3764864bc16dff225b8fe2d936fb64119bc908a248627b7a24c7f7fc8aac2fbaaa461b9de276d8ffa18bc42d6834050e923d95768fd8a1498e8e47f0a8645626d9d7d8fce53b)
(br 166
(br 153
(pk 7 23 0x2d2b87e4d4fd6a138d89ccaa697296d030121e10dcbd30e39de0ab69aec3f75465c284fbe14f38ab243665b083405bee7631c9ce654f87ec1224b72a938370aa7f0aff31d83f615c6cc6574346bf7c2bc6984a44af391c070be63ccd6070f7d8853731b7dceda429adbb3190e99fb1aaa1b9de5e8e8c68d6f9de9f7386e4695fef)
(br 213
(pk 8 23 0x4dc57f73ff9ed72f4071e15dde26b3dcff63bdeea3a146fe786ec13bf0bef3092fce7b9128e77b7d1e0beb9971c2bc6a7c2b8a6842b98ed7678755da7d421714132b0f3f2536673bec4e138a70b45fff70b80a4a7db192e8c5726a845d6a4d42b86eb50dcf943eefbcb5d984e8dc226bbc29df30ffc8791aef0dc46bd1d3088e35cc7b9ec0857927de46b6392848f3ca18ffd234361bb9c4eab353c973d9845cd7844179b9864f73a15b3460bbdce67a89df61a237661395fcc3189bc29a1de7b23519c94f42c788d9babf537386ee5258f6c77fcc6d9a49ea1bd7ab)
(br 173
(pk 8 25 0xc22d2973acb653e6318ea98615be6b9387efbc8c3712a8d549f138b9b60f3ddccab24367dd09f6c63efdf9ce7235b4796acb2b80bff48e1e213476c86e2e853d456f2f78e7e82e57236d05f9c4d1d42a7ddeff82eab3710f15cab99452394dc9fcc36f0c1986440a0fd9257295c2ea132c4edf1f78e65b7eff609ce8d3f366448f3908fb94fda61f998ec14f86e462b50b44efc20fcd7b0cce4790ffb29366150ce56ebf5dfce692a6d3a66b45b40cf5ab)
(br 203
(pk 9 34 0xf735e15f3caa36ffb69e63a0ea69547e0e87e441b545e6df7389d337fc0d3f7de02394917b18571146558d37f5c3f88f2b0aff64b3291982e77b838e1194a50cbd0ae421fc8d6dff1470bd0c5c05f9ff797af34a7456a7b045a06863a6087f65c684e13d5613969a0f75429c3018e86c5470f7a928f2ded24a6e26f51c30f604422ba820e40885861dafc1d0bc5f5e5446c7851cf24bd26ff6217fc431d1f62eff9546e021df719601aa63da850d9cfc75182f0eadcfbae912a8b444c6469f42c690a61edd7d906dd74d4ff0c96d3a3b943490330cae02fbd250c3376567cefb479deaa73e12682f0a608e986138bfde0ffcee58b7be558d1ebfff74f98c8c9b04e15d18f49a86e1b2cb6613fb834954d42bfff613ed32dbe3cc9d1b84fbfbcf36d6315f8143cbd3d442ff8ae85e7087f9ca85d86851ca189ba181c78469f32dee3dbedbec2925eb67861b6398c969bbfe7aebd582e7b879ea2b03638bc9a95dbd2ae8d3f268da8dde391497a7305d0df789a90b66cf09b87ddff0b59ef713b0a7e397ded990ea99e2921e4e3a35caecb308ae367fc2f179235e377c0fd0e3c2733d181fd)
(pk 7 33 0x67918a894a6666455ccf43497e8beae52f5def1845f1f4c4aa1fb9ecf7c32326e43d0fecbd6f5bea113bdde61a9192ccc9b67b1486df7b3a4d7fdb63899eb62baa61ef7a5b5ab66542f4d220f52d1b57ecea7d4214a689a4e1ec6e467fd2c74d9230d8ad6745f509472c785108731d5316cbd3747885ff26c1834e71735e1f8c33deb88f7983ab)))))
(br 174
(br 172
(pk 8 22 0x17f96c6b67e1e0badde64e287b660f7bd9cd947ff255ccbfc5bee3585db2fb6f537224f91befab295e205f7487b989ec1159ac07e6b34d1a7df6da1b3ff85e278cb6cfe73c7ee25e08f3592d0fcfbdcef1bdd339fa4c6e2dbede6737286937068ff4fd2673556fb09d8fb2abef3da3068ec457a4f88c78a7ff870354d8261228f3597a3b658b22942a98b4a7ce2cb18b21a0dc363f39d4e4c4689132f7508ed0eef16c4f13a9b05b3556143bdc76af)
(pk 9 29 0x55d8ef6ac5e8cb26b016cfed2456d696ce60d1b6f324d5b9cab17972142b6d7ea8487d33c784532e17869b3031e4b9ba2e8f17cdc9bb7533579626b6597a2caabbc8902ed9ee82fdd8fcf23fdc2c45c56dadf0135ee96cbd729de2dfdcdfffe16d1e105bd3ff4ce65eb0dcddd558b7bb37f225f644273fff70e36fd9faa15549a153755d301069cccb2f4ef73bdcec3936c8f73065764b815769bb763eab7a739382eb70b7f36f4044e2bd881aaedaf508a4c2893cbdf31c574286e5b85c72935089c7e7382edb2e15dac273b13d82a12dc27cdc930ff64ba9947738ff1f763573e06a5f0caef948798fb429bc14f8bd19b51ebd14e3cdd0d0139d1b94bdcf2980831f67ded878e5b30dd8602732f487ab25d6e2961e46a115c2b93b9915877b4e56b37477820be19ce99f68907ec3548fcf6ffe9f629610e77417b16ccb74b8091b0dca5922533980a5caeea96e850895dfa7a89d963ce3c1a17016ffb839d532d42565eb3d56656f4893d4041adf612dc8db5de7b))
(br 190
(br 188
(pk 6 14 0x1331188bcc4f39a9e3fd0a779ec6cf9b761d4a927b0e40a4cd69100a1fdc0f70e2b7ee9f2a00cab08fe9f6d13d55fb1e33c8c75e6b601b1)
(br 139
(pk 7 30 0xffb7c896cc5a5bb9913da265bbd6a3f9cdad63a4d421fbfe87aa89fdcbd493ddff0f61ef0dccbc44f398bcb743e167a4aa87e78c9c4be10fd430f04ea799f1c017b8a5cd9678e4cbdd70a4537bd50d97aafd4223bffaed68fe5705229acf8f0de2cf26a736b533460d7f189dc3956ca353e0975a4d0d9bb845a91d7a02cf0af42fffd8cb37fdd6c02a100e18f)
(pk 9 32 0x32dff6f68736c7b6b95757677b68b64c9361b5cd7b67ce0ff229f13c7b6b95ea14480bec14bec9a7df9ed1cb6643dff2256a1f997b2c72708ac49d01ccdbbff0d4caccd6b508927f33ce6e798ded2d89daa4988bccc72f79f7c61ca8a5332d89478fee147d938ef79d532d24b784f33bdb3ab2a9b8bc2a295342b64d6df50b9d24abbfe9f31d37272dcb67fc8b44f323926afcf1261c45852e2f6ac781b2d95a1ff4f1d25f5a39619677e1c11fedf1ca4ccfc74dcdf297fc3f996571df544a9fc23257fa1e9b90f1eff9decfe70096f0a7fc1a95d3746889ffc217ef6dff30952de13cc59bfc9cff94804ff0ef3fc2ee84e879250413e19af82c7497fcef110db7c27c28535b4d3709de70e1fce6aadf3ff0ab737c36523bc2b9fd6e5c77b7db3422ffc2fb1132d0adf6f6ffda84bf39fc3f42b3d1eb557fb9ba4a883e55372f70f5cdda783f8709e66732da3)))
(br 194
(br 94
(br 222
(pk 8 28 0x4e6538d285c5c8958b95ccace2ce19be4bcf4df5c8d1a062fda617eb696e55617eeb80d12468d7b92c742723197faa572b9a4df766b638aeb13bc9b36cba1cafc9623a1ed6a6e6b3053edec471db5a9b9ad640d0e4f3dd0ecd3f4d7da7f112f77e8fec223818bd0ea79ad2f24f71d8fe7b8b9de426f9d7aac29dff70b9ac0c571448da51dac6982b9d9b62385d0edd7e90f282d9857f70766e1b7f4ae7f3671fecdaaa23bf55606d6a5c428d5355c9bb0b7c0dc754db6a9b71cab63909867f1332706b3d3e634695cdaabf98fb1d10a1ccb01490bb645739956ab8574491)
(pk 8 27 0x30f6bfed995710a5d56b5438bc8d0246bee9e296ae66067d80bcec48d9301ac5ae44133aeab08cbb650e1742a34aba79578666809aeab43ad769ba229f99a02c353c36494190e761db7538fd8b6877de17611649ff42bbfeb1010bbec0c370e27fd86ab58b65fa3b5a8e83afb87a5bdc9b96743b9496177bed878fe66487ce9dc9af1c40c1dd326cda5e669b6c59a85e42109136b0eac2f4dd570bed46e826e1edad377fbbde2f6770cb609ecb2bd2c6ebdf0c355668e2dec47234d786c4766aab34712da67b30dc7f884763a07537559576d5926edb37f1d9d7c38abfd83b0f3cc1afb43b1cab938993dd5f4f16c2e2acd64a3367172a154f17ed1fe55c42b558bbd47))
(pk 9 28 0x7d8f75673ed03499579e498fc44abf791b4255ebb7ca1c2498ed9653778fb49d535ed731893e7290fc9f0e9d8c71a77837658b706fce23becc68d14e79ce5915c254fc3f7da7c726bd1ac72263d083623be6bbce141b8b7ef18f09ae8c8d1d80b3513da2b56b445862863472d7b69f78e9135696149962b837e75b01971b84db1b2dbfe87d72bfcf6cd3e15d184a338ff4fc1b9c87e23fbd260ed53ee66dffd13bdc16d5daab609ecabb33ed8c7f5abfe15ce487aadffc24fbbc0f7d6e4af1a060ae725e0dd884e3a2d4778ff6cc7f16a49ef09496a4944f261ed9e1eddf421df84c2c7735a2871c93a856a618ed5d6b50ed66175a99543f672c3751c3f4b7cf553db2c1eca492911dec3be13c281295db8c6bffc5a9ba7eb1178e5861f9373b15c9c36856fb599cb49a84ef32c444922df617d9493e374b4d))
(br 94
(br 222
(pk 8 29 0x79784c693aef715ed69ae2eab659ba1afbc17466de736dbe36c3dad3e6d023df755fb5e6e55011b75ff4abafd37728bcd6debbc1d7b9fc7b91c842bc5c8ce58b72e74fb7a27a94db6f8fe77d31189b1ca4bd9d9d3577eb9ad366db12369e2f1080699ac7f669faaa77b7ccb796e716a947f268852692bd234dbae573743a2f6ac89372f444ef32c571fc19b251115d4c421d30b7cc6a14fb665e9187635cd873f47f234dcef6edb5262721e7784da4c775c96072e15c6b7e8ffb4a3818d63a6d9bb64395e8bd15c8e1ff6639caedd870feda43f653559575c4585eae636f884db2e8505c8e873667ff3)
(pk 9 28 0xf34b35cd72bb7c5e87da6d79a1f9db31cde76f8bcfe1fc1956441c8b33743c0d0fb7ec8797fedb50af9a9b4da4f35743c52d99ac7f58a5c897783f9df4d9aa9e87aade5ad42becd9ffa29a1e33feb3d3708edd43b6d59ac42b5036cd96120f38e5cd6750e215aa7e9f2245e8d67a84f327114b43c241afdbe149b47f14aab663967442b567a5b2c7d5beb261f54680e24dca8bc369fb663af7024ab24ff460b2fdc8d3feea48cb5b5a96a32c747f4f8bc189365a347f068bf68b223d757e395503117d9b7de6e165eedf60ad4747f7e88fb310f21e4dec76eeb6c06b0f1cead27aef736c0d6aaf0b3ed05fdc964495e6b91dcab117b7a5b2bf0d4f9ae7f3581a42b5037782965a48843a72cdb35ad48ddf6cc4efbd4f4fbec8e1d471575c4d95efd0748e870324d6d2492cfab0ff4abd))
(pk 8 31 0x614b5a80a7c7287b653742aab7c0a708539e87fd01e636f8ce929ba153e23aeab12c936d65b0b66ab3675543f9c935e85754227b669f550babf878bde725f350afd43a8715bf67db9cab5622571ceaaab2b888750adf61f300ac51bf7bdc5feb5169396adac119c36072e579953e4b49a34726326fb50f6cd5f91257d50fc726514bcb03498bd6a79fbb046519c472bdee29cf1fcae609affad99af569bb652e2d7b8fe390349ad5de2bcabdd11d2e063bdb3fd0aff6f74dd27accf7a12d5848955faab7bb053e1d508fee587f0523a039e6b1160aad6ae689d9661850b1293d92d3e932243f6bef852bd4d)))))))
(br 151
(br 71
(br 186
(pk 8 28 0x552c4e64e197389e93e65752b7aa60d6b4aab6e5609aec11fd4ce6042befc5b37a572387f55eb37f1402aa59d82d6a483fd73998c1a195e914b63e0b73c28077c93530f912a56f5242b5b0b0cf562decc89be4b918717ba21488e1f8f51141e1fae2b11b73422325915ce79516f3c4eeb16c8429438fbef35ea81aeccbdd17db7e7188d9711ab1224b1fd6ff7ccae714f7c59e37e8da5f6884df5b0ca54576898c3e857deef)
(br 159
(pk 6 21 0x374062839487de66d96ecf78c2393a17fe55ac8b427eb508ee11192b9aea61f42bbc7acb8c7f66bed6fcbd)
(pk 9 35 0x9215aa6f13bc3cad4a1ef1209b61b4528ee697253d2c9ab044e9cca7b1c6739ead3ccf62175de7b421091bf8edfa685fa20b7de5737d4f5445a3da1e03d82736fc571b857eb3c4e6bd31c4bff9447fe1524a386cf51101e2115da0bef2f50f1722b7706f45bf3fe3e73759c636bb89c476fd0ad14ba3dde0b3777e0b22f342bef6f82b77de311df7b7e13c2b9a289e7a20905c7b41ff9ae2b8dcdf39cad1e22731fdb31ec372cbac1314d93645bcdd6fb039cc64dfaab7407aedf3ae95ff36fe885dfd2493f7856457a0e7f3b882c8ffdf6b9036f5778114706f5c32972dc29c10178a54c61f8531a779641cb1f7f3cc7a112cae73858a43212b3c88eff781b110648e6315da287ff8f5f113acf75965f7c53c45ea7efc468b49a7e024d4550bad2e39639de2b6fe142f37de20760a850b15547c148b73bc6aaeb4281df78f5cf6fd2e7780ae41f08c92e57fac52e15df791c85f103fff15f1cff8cf9ad9cecf2d844a42b4372c82f239c63d8ae2116eb04fe21b294f65b1c621aa0ae465c2f851e35b777defd6fcff99e8578a58f6212f5d714bfd2ff6110917ba3ad)))
(br 101
(br 158
(pk 5 14 0xb71e970e6d91a5c7f358974c97535b588b671871fdca9de77)
(br 186
(pk 8 23 0xaec77dfbcd4c72e93d53f1975dafe319c969f84adc60932b3c728c7f118c89906fef26e4657ad185a996d9e12a7e1c8c9e3021b7de53fb25833e66c96eab2d9125c97225b55b6b669a5737e35f8df6c11fcdf8b35e396fa1628423b38aa07750ae949da6d3f88b5a26c32bd17a532be88563dae2eb49138465da2a6f37dc386d967870d5ca6b735a25eb68f6bfd7102d6f3cb1dd7db7e7192e5b6d2575c93f1857bf7ea4b0dbef4297aef)
(pk 9 23 0xa6b615a5eff9ac042da5e9b21f5af1369ec029b91c1ee1effd7e3b88cb93743c5edd1369758872ee43e668a313ff1abe9b3ac364f788312f9a7fcee6f80a1d37d71ffd7aa141dd0595cabf63ffaeabf300d8a28ffebc2a6917447743ca7d8808b60143c18dbe95c5150a2f3fe2da1c8bed1e9736d2c5b039980cf63ec181cefad9523de6e9237d9327fd26aaf18f6eb17806480ec4d66ccbb688a2eb8cad766a79ee9bab69735cdc02269ec5e11b14b8b7b46b4f65b4bd52ac9452b9ad5336c4ca0f43de62f47e8959ae1b25a3dde79830b119788456dd0105f99e74cef5b16fac5b33954f62710f170ad902e6e77c7b455697192a84f0caaeba1e214511083d0eff8a5b40b7e0e3da2775e80787033aeb13afc67715ad8dd228592ab6fc2b8b7afb4bd214973f68bece3)))
(br 66
(pk 8 35 0x35e1eb546d1508b5e6111865e0c4e8afd5581c14adeb8c847872e110fb640e2d2689daf62df807b5dbfd6365563949b6b5aa7b7d630f06986da6b17ac5e737137fe1b52b7eee3c7fa9574ed536cd26ab0aa6ee513cb388e0d3ba5c42d10de196df7a7e1f42b7eef35e1c92fd1b9ae8778c55c514ed7fc77eb10bef68b7ebd4798edf88fd85efbc0e178f89dbf3feee8f7dae42210fb45e857fda6c7bf187c23da885a219466cae53f75bef3b91a192ca7ecf6193845aedd67b5bf63befce3)
(br 86
(pk 9 28 0x6774787c3f58a352e0716bccc6113bf0b13fd84e1754abae6bc3a84ffa1e3325e1eca4235f8e5e6276ff7c53956fa85ff8537c0e29b2a131b569cc3e275d62d8cf3d85b7e051a039212d51565c9cdfc52b8052c07fe67eb4dff13ff0f3fe3715409ec1fcb88e0b178b652ebf1c2915c29ffc39be2b8682dbf42037feaa4e1117d51a27788f82923f624d8f542b8b590889de357e92238595419bbb54207057aaa62386c7d0f3733a274dd422bcfcff9bfb32ddf6a113aba9bc51dc2bfda2f58abba238ac3ec17d8e5422d75a5d142b55b0af51ccc6a10e77d4c7b6f5ca8f00da9566e6b00feaacfd8ad12a8685e3e0b850093a5c645b7fd0a4a8b75816ab6aa844edf37c7e9fae441edf6fcdfd7020b6898d5488357a0310e7b4beb96da25c98c574dc3e8f6fdde31bac7726fe6cf03b74ca282d7f3f3973ed8c364bbb9b2ca79da9d63f3cd1b4a3bd7e31a259e0d2bd51fd8206ad52e4446b7ed72b8b5082b912dbf5a2da97798b40e27759494315be6b8536ada26f55d683cae8adfb457a6f857230e1488a2f480bdd6f55fa8768ef2e9b88e6b2daba9515cc6d10fbbcd75585c3)
(br 186
(pk 8 33 0x2840e31ac8539e394fc3f4aac4ee160ae564b53016b84e80735c9d2276ad4f613ab613ada83d4aefe7f01d7a1fdfbb24a8fe5bcf0e3278bd93f1857b36885ed98c827eb8a4ee128645e0ca72e8c0399eb28c443e16a1588bd4db38a159642b77678184aa10af3f0e32925a287c9d0f15daeaece5aba4496eebc07a4b6606ee234a9caac2a651698d2638dd2071492d3f0df5844b3f646ba5261b50a28ac3e9717bac4e1c7f70a25cda27039b6e52f7c6de807c39e35b14d89e2dc9b44771925f660393549efa3257a4dac623a11659ea6d9abaf2c57290f86d0aef0ef003e54dd438852e566ce7b3c61fc692a6701668df18ce1fb5e20fdabd21e0c5915d6c25135e917a528d15df7e19e45bf0ff3)
(pk 8 29 0x1b2072dbad2a1b86cbd31a7e5915cdf9750b56b3c5e90f2b17bb2f1127b75c75f8ec5cd06ef1a58b6b91dc372e65c67c991466ce89b21b1f07f91508af24d907af8f5d4dd699b44b94612f5ca408a12399fe21f37bb21b68a489c58eb5b0f8bd5692163da0f2f5b2271937d4287f982b172b6289d7e31fd2eee43c197aa11196c5a4b7c96d101df82c7a8bc7b7963fa9fe35aa5c3202921b0f972d115b7eeb851ddd71e4390b422bfd835c2b93879899546998a2853647199a28b74b6a685f1809e3221b0f97a5afdb475a21d7a67fdc5))))))
(br 101
(br 166
(br 153
(pk 8 23 0x3aaf09af0f0e9af15c3775e157deb2428750f35e5c88471a7e2bb1c584f0b62b1c572f5dfd6e0bfb8611716096d57652396f6218d62bb305c2ddaee32eba2d50c50ab6abf6098d3e2dca4178bb0e395f84a9a13ae58e4920bbba2ef817f79c6490bb1dfa90c4e573082a57249c6c76b98db4dff31b06d24ac275ae27a6e38c3713c2d33dd143ef2d13c563b5c718acc7df50b04c74d10e1699159426968afb47229eb0e59ec3dbb62bb66a62a6cb1cc71725d34d1ce5899a6adddc959fbcb27e9f639354cb716631e72a36531d02a2fae1ce9fb9ae7b63ba4e5bb6d7cd5ee2b47bda754c4ea794eba02630db0c91e6391c62e6b4bae472c43fb78f0b54a67df8ea10ea7177f575ae532b9964d076aa140eef)
(br 174
(pk 9 25 0x733bb22a6f705ec16cd578e2329fb2a95d298f6f83784f523df6f76fb08dc95129d2bb6ddef534f8b5bea520aa087b16e404e65b4b3d7ef298e92a4e3b3b7fccd99f71e2acae5a55e11c85fff2f628cb0e5543d94ca8749a9d7333ae28722e339ea11bec3a76795c317a552ba29693e5771c670efdeee1c8a4772b9f646f711bdfad3f27f8675919687b5eca9863a2ca5708fefb36d1e49437bfc0e5e971aa8572d3ace4f51b1ea33bef8a6eaffd91a3ffceb1368f1ed2c19d0ffbc56f71487f47a99ec2f390732b827a92a094e4b8c52e685f333d5dc3dbef8a7340c90627eb246ef7bcd9e0e2ab04fa6d78d7a8e53778d7b6c6bfa48adfc4f0a451af4aa7c4e33aff457b95ccb6f98f84a65946559f8b2eb2923d54e44f9195ccb1ce18fbfef6415c2b9cca87b338572571e664a8b55714f57715dfb232dcb67db775514cb226cc2cb91efb4dd4fd1)
(br 171
(pk 9 25 0x6da3550fe464d14b3cc73921e3a6eed3bc23541cc3a6eb3745ccb33f09b4db57cc470a03a9bac2e8511d37367ff8b55513771c3573def307bc1b61834cdbd99a43e154f01196f30e263bba287439031c6a6c72f0bd4f144474b22b5f69720e596e470f77f098572d6622da0315f74c354aaded9ea16ed4db408d78ce83c70712e61485462342888f5ae148d89acd3ba28390f4dc5703c33f542818c946e55f99ad7094b999b6c6e9d9cee472ce32529e19dea10d4d660c772dfcdd3b7cc86a2bdfe6784bae4fc253d11c704bc9fae403d7111b0aec3f30eecc58167f1c88a6e8a4e39ea7a99badb07f92dfdbdb761ea7f0a2165f5cdd17758d7c28553c71871b340e9b985de2b8573398277d74725335f08e3454dcef7de2becc2b818e4ef3b817591c856e8120daeebda2c9f7a14e316e4c7ce9dd4cdb4bbcc858a391a9258e53f5c45e6159cd5f7)
(br 177
(pk 9 32 0xda2ddee87b4175e2d0e8ce9f2f5f6460916e5708c170a5138c145ca2ca47219f6a4ee9722f404cc935157fb7c8c374cd4d8775cd071ee8bd424d7fcb977abab74e2fb19c72da92db25457116ba2bccb2274674f934cb7d8f45aa14e2396515fed7bef611bfe150e9341652aede6c17377538bedbdb68e764d79727d3f038ce4def164d0ab087485f329fd9b7dc13bca494ae1c60a95c8ee82a855b8720a95d3ed157e229c5ae1d461645aeeef3ee5ea81a9de6bcdb1ceea4a5d0f42b6457ee595aa6fe4beba7cb96f9398e3ab835f0afbc58a417b2e68f4674fb08db4b79addbdaba394e2274b91c0d453afc0b1c573d4424b0519510f6c3bb50feb02c544e23a60df58a6473929fbdbcc5a924282a2d4df62dc7b462353393ff2477938733887fc2a9a4ac50b534b136c3228d43621c3ba00a6b7b37f6e313699964a12b351ed389846c727d80b5e4685aa4535e68eded545a93ae43cfb3daff61539707a4ad7ee568227b0c8a5736ceb5eee9874d9a96768b5f683639734eda693710a5b44eeb9ab)
(br 180
(pk 9 28 0x376926b6e9ee4e7b942b77fe1edde1387add609cc2ac313aa8b3a9bf6c7b75a0f3591c7b835b9d6bd31dbe730dc36224d7b97a8f3bea857f315d4c8ae60741ed94dd0aed92f74476ec2aff95423ffca098c282dd927b8d49b8ae23f9806a797fca75bd885bb3da152497b4edc780e84ac7671bb23fb8f60aed3b6ef42a7cd68f2f29a7c8f4b5c83939aaa7b6f6eb0af242bbdcb9bfc5fba75b59bfb4137b5e9f7bbddb0aa3dff09e7f350277fed048e275320fdf398dcbac352f50aaaf33bcd68f6dd13dc8bbe15cfe14af4060e6ea6e9f25f981266bb28a27436f34dd54f739ff8edfb8fe6373554bd0194aacb93bc472373358eb2411379541eab1449692216ecf677bffb492a8a3d4d56ed98203df798727f30db7ee039b9baf71ff7610b584255f777a7cdd2dd7a5c87f2389229cfffbb8a65baaee81a7dff2594e28f707456d536cc9359db5e92514531e2ebf)
(pk 8 20 0x3a4bc92b81d85bb2f40614d77db118e8bdae6ed517aab247360d32af98eea646efda0e9de9717bcd4eba2aa6b09af1fcef23534fe1475874719b66bcd63910af52794972395623b953749053510d6981c72539715df66e84dc977f679849c720772b69fc03efbbcdf1361472aeb94cb3beafb83513ad715ccb6c967494b341eaa9b81cedaf4076b1c9850a94ebcb2cfb49f93472fbc18b))))))
(br 161
(br 154
(pk 7 17 0xf11517db29fca6b4dc5756edbbf89e6d88c961b758b8acf6374ee4210bc63ad1158d4239b6e69ac7f0386ddb2230f7e0beefd9862324231e1b692efe2d56ff8acd61d758b5575c6b8bed084b735d6dff15a3d25b5a30e6796d5e3b)
(br 174
(pk 7 29 0x679ad1d1cd5b9ae5358ac3aae9942ceedd8b4ef11d53d87b9da8c5a5b7fd7bc09fb537550b11465b96cc49862e9f2bdad1aa48771d73450570781dd76c26eb7dd8f229fcf116bece65ef3b973586393bc7b19d5514734dc4413cfe7b3970cd63a39944aa2d1724eec0ec3cac278feab1e77bc08305c17b5db3ae3ce6ab2d95f0e43a3f449f3b)
(pk 9 26 0x76edcb156d0683cd786acf3bc74afc5d0e23fb2bc4655da6c8b7350e231701c5446ef74b3f75a255bac6c75ed5c4086ca36d170e809082a55d5145a287223ec2a46b8839fcab244b3bc447f5b16db4055d8fe4fb7ff71461838dd2821a80f236ec0bad389b49e0e5af1685bfeee61adc07d69b6a84f7787f031d074ec2216b62e386427de89582bbd9b6b643fc4511ed370b8b605cd2d8b01eba2a7c5b292301e78b6450780c5ffe0fe22b616427feac0615059ad456dc996e5398248e7f4dc3f9ec9e619ca2deae6b7fd07aac2e6d808f6d77782c449204e62dbbfbf9dfcb40227fdb686bf2ce27335b458b315885ad05ad9adffa4bec06a81de56d012df582a7335fed24570e556d43c156fef72174f9de4d3126d8250e83dd6213b964e67601cfeafed827bac19d673176886a5577955d68757bef116e8747f8f)))
(br 171
(br 145
(pk 9 29 0x3bc58f72bd35ff03b7c8c16f1c98e43d2233e3884a395342bc4195871cfc3730f5c2e1ea2123bc445a202532b08979643a57a5c0e5bd4581d2bff06536b89e392bc5e13c74dbc32c59ef198c5133f66ef24de30ea5dba637de291c9345607da05c5efd2c490617359b6d7688249a9f8970ff30ad3c6d98d4514bbfe090dcf5269e306d7770bcee3d0f42b22072a17cfcaf0b825e6d7c729bddf786e176bb0c4df195c2b0b15e2aa0b3f7c9296a617318885687a992fcc23b72304f6144e9e342c9853a2397be537eba0f61e749454f10fb8df2b77e258567ee12d862dee77b10399fbf31bbc5e1ea7e339e3073c726c76fc42cd1e62d5d1b60ed108ecd36e7662f0048fbf37fbde823bed1b303b7c4ca17cc7a226d9de777b8960e2879b67aa145ee816966cf953bb5d1826ffe1374da6d6253d273ac30a26715877e1b663a6e8a261930f02428c9a9ec378910245121063699de325991bc6d9a9e395c3672bae45c2afed8571e6fbc5e3914a9f2a4711d33c4a428d8ae227713cd672e19719b336c961ab993d54f69b35b0e484d84dd3f103b0f2b067bd88578addb680caf4fc7a4b3ef2bcb8afd143)
(br 154
(pk 8 26 0x5c177b8bd548f8cc23d50a998bc952b8bed8b12236111d33dcdb4af06d8abdc0e7726b0d92c3adcef8ba6a789e47047289ebff318bd5465dbae3b7262157ed13748844e69992cdac1c0be7f5e6eef81d0ba5a662b9e3eda15a20beb8b01c9e8cc376cd72f43d4c6e4574b53da20f7896edb0da2396d9db668d7911678dac6d8bcedffc72d986a6b3bdd9c851d2e3089dfee25909ce1c9576ddc7b3a59ab845dc82dead10eae430eff2ceda73b16890bdb2fff73d4af2b0743729ae456f72bcefbf)
(br 158
(pk 5 13 0x86e6a7a5aa22b497499a10c3bff3bfc42251059965e0215aee97)
(pk 9 27 0xc334136643f8add3300d50ade31c40603f31289bade142b460db28eeef35a4ffc7a8ffbd41a4aff0d5862e733cd2436656ecd662562148b911dcb1f18502921583994570a84bdbff9674fc2e7721a9cc16f51df0de64721e00f6db3491ea6aedb2bbdf8d5ddb15a19e2d6038bd45c5ef8735b0fff8f51a824178673dd0aca3fb823ffc2286d04b76ece61a86ecf0ae54177780de30dddc178ac221e29590dd261b6b4450a11d1268b30cf535a54e677aab0b2c9ff6c3b96ed0c5e032b109ea09689359d57e2399a22c3a630c8561d349b3e54ee40e4d1eefc227784fa7ee3a0590cd7ff27ef503b7e7fcaca8f9857ee1ab0fa41d33c5d5e0741ac42e23a1edd90e11c2a35f0f358ce11e1cc2520199cd77f877fe0eeefb60351c1ad66a90fd6b77861ab8a22923018a5d628c3b0f6cf1e186ebf30e288545161da65fe4b920eabcc3f7d70af2e1868c7a566d8250f10e7adde9259145c7751cc31d0d74fb63b94102dea737ba1d15873f067dd6c950ec30395c03e60ea1c5776c5e43bbd250c8aaf2a91cb8b3bb6afdff01f89e3c31676b26effbc6c34a741314dedaf019798605bb04b8786deb0e9258cbebed))))
(br 181
(br 123
(pk 7 27 0x21eb238d27e31c824771b9cb05cb443ed92c2dbfd0ec74fd19db435589d50964c62b1e36396777af5fe2199dbf30dadb215e1d1a6e63cbfd82a6082e5a07777325fcb0ee5697f71df7cc3148a531776c8df6f2ebb0b477e94b9d85946ca12e0c86ee3d7965792d3f618e315ce5964ca1d23aa12d51e976c564285cef8202658f)
(br 115
(pk 8 24 0x196062da66fa9c87a61acf8c0236998053437771cdd217f713261cfc619b286ee571e27b57e8781a588cbc6e958050fecaf1cc3bb1014295d91a98ae59f0dbef76892e5c576869b95e178f02d186ce313f034b9cce5a37d8e8ee132107e185da0eeb445e07168d25ee8f2bdf7db1350f76c570acad74a7e1d796e57ba487a59a64b7d857976895ef5374dde978dff3d45776d3f03f3394878ec8dca83ca27fd35e626f88c7cd3c6c46259d43c569de487b2b018ec08a70f2f1c631bdc7a6bc7189d3f49ba52456a786492590f0b986574981d8ee6d905d26d9ed8bc04c32b578152b986eeff86edf9725c37fbd7)
(pk 9 27 0xd70f4e9dd17ab358ad86e94643d44c39f8b0bdbcb7b9cc78f5c124d2ca4b7e1abba3cd79779a290ff678abf1670f3c4b30c87ba04778a2f10af7419ba4bed8c33bd2dca559de0cd7278bd0ed135d0f0f0dc01afc87c380c9ee500ac775f7b45ea1675fa46bbbcf43181313ff187ae7183728d4fed862775db1c623778bdbf3f9ba4b2175e498642a33bc72923fcfc2c9ece6d1799ea3d76cee3fa183895dd33de30711eca4a5dee3d4532cae6147a6e3914cfe1b39b093405ff7b9675fe03cdb4e2291ce79840f14caaf18e76c1d373c5675c259838b0485c089e6bbb7d78afc23b607d721995baa7a2abb13c04f48538c571af0bac45e68e213961d6bbbd2e659d89a2b526dc6653ef1967f35f145743baf6382d856c8f4676f90dd7a1d370115df7f9a5c718658bff7d83d5ced64abc37bbffae02874921baf1c6f37de115786ef35caf35d14b73c170bd9c9be6bc25734719652a4d1df2e02cf6c824577de45397727)))
(br 186
(br 145
(pk 8 29 0x6c6e8ebc69c50f7353e47cf7871f6c5bcdaeb7574934d1c9af2e5790f061c9382ddb8a0ef7f21f24bfcac776d88785404e591bbf95e2bb7621689455d36f5a532495d4f2bc3a2732ddb6c8589e86077741c6bd3158934fc36397db968a2b4bb5cf43add22bcdf64e6fbef6b839b2431689d2ef1b66fbcae32d0f78c849710cae35215bed76885c52fbc72878ae2b38c21fde43c9b855e0f6986a431595e972ce0603eea0f0b8aed9bbfdc17496b)
(pk 9 25 0x1ee7b95b766b9ea0dba76d192c77bde1c07a080d3f6b50df65553221ee476ef5c865b8e72edd37741115936e4bffddf6d90b53438d4f7116bf98ab624313d0ed60329bbd54d73e53579ae1626eb265d526e4f26f4d15f62e1e8aeef77959bbcd13cdfd374a7df7ca86d3f2bc96cf613de1efb110ae53f18ac035143dad55168a74bdc576590845ad19755a228ac54c0590bbc5c5715808aa483c62ba33c40ee8897bc47057dda687170588b960eb57493cced8ae130877764382e5723fb0f64b61213ed8c3a69b5c5d1525b36ed5d9ea2216cb0eeb70db5c9a57a6ee504f17273d53e0777803f1d5533c6af24e15f7ba472613bce5a9a4bb69a8a76feccb2295c47dc2d3282ed72a81c2872bc0dcd1962a6319642530ac3ce695ca6152bc476fd0a87619f2a93c1509f4d0e57b74363a1375fec4431f6de347adab02f569329b5a071b75442966d715d6e8ca7be65119c86fc655edbec5c28fe376ec40d83f7f16732c5ac1d0b059e3aaedbec5c8a4811edd313c11f1fdfb87a835a62dde0b05dbbdb35884463af749cf1dbcf57836d70b2bc57e68edc395ef7d10db8742b7ee96f91a7da08544db76bfd714dc96b111cd6d6884ace3))
(pk 9 31 0x1f70e5915843f6c1cb913aaffced909ff6b00fdb38c3a439db27c448fff3d1ea2bd324d882e61cdb35aa91808fe7aa1eed8553799ef1ea21238b90e8627d55d733de5bc7897bea6c3fb2c870aa4a6e2127eaccb0eb7f2e0b0eaabbcf442b89674553c3aaeb65bb29d58ae8794d0d3715854173b39fc3b387fa61514812dcb3b769ba4d5dff9ff43eb459ef8a2b85964b253b3b2ceb460f6996e433ff55ad22141439729b94743c421d0bc7fd69cd62431c677ba41c4397bd4ab11974b1d202851b1ca289d27426fd0f49588571704a28572e61873bc5c89f1e76c743fa19640b95d15f78a4b3f7ca76d1457ee1f70f55a7c465c1fe985da6c4f6ec2ce6964d014dc2a66884f557e15c530e77877a59c643a5dee3a11f5a3505d5613fded6956d6e10b61c75e12ce652dc2e931489d0cdf838e463aa46af))))))
(br 86
(br 161
(br 166
(pk 7 24 0xb85f6c2f0d8e26c7b4dd54391f86c29d7df039643afdf179e8f133aa559bb44476c8a21b1375a88d5c32b861ef948e84fd5dd6d19db283c471dfd96ac11cf59fa170e45bad9efb1d80ecb689b7143947964ed8edaf55ff0eb458cda6324c50d06c523e23ea9962b304b4472734f83a02d12c996c16188e2e779a3be6faddd60d85)
(pk 9 31 0x8a2ed43ad92d67c5a8796b54b5fd3bdd643ed024041d8ad73bc17b2d135d564705cf99d8783ae6559136c387739675b5bb31277b94160da36bbe2a85aeed6d28a3a29fdfa7eeb9547455b55968852aa9bb45b624816bed0aeef2bc83dff872ab7cecac4991558f2ac8f221d6b89e3b7eba47f758a7ec0bab6ad675bb49a7c724b493bc6e8b0bed5a954accb1fcd712aba61adc2b1ab1d1e7375c28576f8751e3f8f83a9b955e3490398c3e1b8b5566596d6a1fd54b22d5ac6a1dcd8e5fe1702558fdf83a1a576ffefa2965a22c3d89ecb0dcc3153fe3a2dda82e348a5716db60384e810bd593e22b705aad1b0e1fcb43d81c7c931eda0947b15c3e07fa01d5d94f582d14edf60330d3eaea3c056af126581c932d2babb05c6ba49322d1aa6f86986d71488e872d8edde5abfe554ddbeda93159a3f5c16b6c101cfaba5b8fe779cdd60d8507fcf438373d85204171e1f0581c13f60e80d52a8feef0f6761fcef0ddf9555fdb))
(br 166
(br 109
(br 133
(pk 6 20 0x4fb5aea13945a14b94b1705e5d8e2f0325d56d1c68eb63473b068b8fdc8d1f09cd1d2e1b048344a6785cf83ac30fb458e0d63)
(br 119
(pk 7 22 0xebb60d4ba3e9ee82d645052444736bb0079af7698bd6a01ab298b06c51c48e63f9562e2216566f72ac8ad9ca96e53163377c29591a38fe148b3d04ac7630765c19561d17ae42c874eb68f14ec04d967c38b2e1705c58367e534fd1fd784f78773fa1173a22d)
(pk 9 32 0x1bb2909d6afd6cd4f0cf773729fa2ec730fec7be185ca65c1ad7e3f65f4187b4404f7cf07b97ab07b1dc3c36cf21ffa288ada213812da582ecd164f711b0f29fb3ee7e7bc798e3f11927ea48b9c725bafd661db189ef3dc27d755bf47a1f96e5a61a4a3c459e5b011798c180d01c713de2d61b467c03b46529f8edad12e47617011631d6c1af7016885d1a1d1698f0a37451d23b4b09d5686e63c9156b34b613d3d3f29e4598471625eb8180e15868a0958e293475a82e3fb0c68e1a5bdd75e2ba55aa79d6129633b5cb7796d9b1c52762ab4767b343bf707696bfccd2d88eebc376cccacf63cfc4b335b3638529a8bc7f2af58304a2d64453b5aaada26685cf8d1d7212e28254f42b0db721de82a8b5c536f2dacd3ed996a5245651fc59eb2e5bee92d2149ef2ad6afd29e043bda5b030b4561b1f6cfd06b66ab0b0dd0843e852a128762c378e270ea35863e2c88bbb56f71784fb4f71783377598071caeca4dadf5b09c290e8f56ccaaad1428b2146e2af1dba12b18e66ac3402b918c7d2fff)))
(br 102
(pk 8 28 0xfd05b3cca291bfb3f705e0b68441cc6a106ff5cb574172701ce4c3f71383972f6831e86c074cdab51a92dff394751e5ab6874bc32f28bb449501838a098e6e7e85994a636630bad8c61ec520d718c61acb39287f65a3fac175abac4e6dbcd3ea69b859d98627f87ee1718e54b65af5bcc45374fcb89539622cb7e8cec825c63662cf4504ab5ae7e859122763679379f75ac93ff64f8e43a06a68f2cbac4efb0b0e756c28677ac29d2e244d8ce0653ab0380e52952cabbdb6cc2c257d8e5a2174b98c4e5a37472318951e4482c1b45960b9f6cc76277dbac5a57)
(br 93
(pk 7 25 0x2c371b70c973d95d33b547874372e59e61811c82daeffef9865c93ea96c0ec04ae3968875be5cd50d2bb3bc9a8099916875ff06aff7963fbcdf6b8c5a85938f8cbe906fd61c9119cdf0bc704a36a1)
(br 100
(pk 7 23 0x6cdb2129995dcfef874f125be1a55ae7b95c6feca662c0b172731f4e87a224b4780c58b4b94ab2cd7033967631c5d863b0d45732e9e15998e456c396fb446c02172dbdf3c92c3fb16c5b161f6f44a0dbdd422d1db681c4e1a26a2d4dc3f93f6a2d68b97d65a8fef759)
(br 95
(pk 5 15 0x10a3eef7ea3c676cc728d6412e37dbad2e67a35d28f658ae2d)
(br 171
(pk 7 26 0xab4f12c2f6d5f87e9517816db0fccb0e2c8233874c4a983f3905bb8578d0db6ceaf9868fbe448518e1b4aa355f8ae2ea8f82e8557eaaef0af823b70ab91eea62c3e2b3574b7609be0e53778752a7746bf4673123975e5923824b8d2eeb)
(pk 9 29 0x2143d81b83850b86c08db878745e03c31cb031f1c82eef688c7855c82777c3aa78a2879be2089e2f6cbf43ec31c94da2e640eef4dc8e531e82769ef87cef3b31ddb7fd86250f3ddaa06d759608d7df1db05866f92c05f7e375c9a81c5e063b796ef167666dc711bae76701ef76cd8ecf25a4894b5f3009fcf3fb0df2e45d860768e778b3ec2c7c0267bbc7643c3ec30258daa3f9de1facc2815aee5afbbb64b0f85819b3d71dd50390f61fd8ce5a37ddc0ce49c6d1775e3d1d81db26b5fec11fd6ad98e4d9eff580b874ee6b7fdb37bb1d37728b54774550b1693b04360ec2b66c706169995aca97201bbcb8ef0b3b47b2c72e19127e7db2ee7672afec3e8f7b8250753c13a4be6448092cd9921b9e6e51ec5ed77d9ee43c9eafcca1bb647b5a8b9bb24891253b013713372d248b5e672364b5cb110b1afe6e52c9949bcf86e924cc58fcd9d9872c9dc715101c36386e4b6f79e1c83713b45b375e5687ec7eb1873e1f11169cb24a9fa3ded963bac18251b2b85a778fee94a8cec76cb6b66641777b9becb479bf9eeb0dcca06ee56f875decfaa1dae4fb1f110d)))))))
(br 158
(pk 6 13 0xde11195293bca78e9b3932931a84340d8533d6e0733d4f7e24d4c3e3a1622353ff3f4b8e581)
(br 186
(pk 8 31 0x8d6ba5da0a8e16f2c7f6cf944b0ab56d0f85de5bf53f60990555b3c25b8ce0d6fc0423b095f4fb678facaa567b911664c6fa9a7e578cee5a1e2b7588a5e6e6fd8c723448da6579d61295e0705996e6359236d41bdb4b8ac72231446abbdfa110a2fa43bb5d14f506bcc65c2cfed8ac443e1fe6e390b0ae5d0e52236aa5cb71fcabfa55225709b28e347497bf6cbdeddac4ed81d8758c50babf4b3dc085a8b35723abf0a8f741366871495c92fd1a8cea98e55f8b7b911b322ed89efd06533a7b70f096d10e91cd6afd0f228d4b1222f7b95aa8ee0b8dda58a1e4fc77741a01b6c50b9ad565c1d57b2ced815fc79042516633c606b0ed03cf3580dcf6682c722b8a4c63e25f48ac2967985e3162b819fc0d14bb9865d6aef)
(br 182
(br 228
(pk 7 17 0x194629e22cdf228bce82d2c8a6ccaf264565037c619c244d467c2a130a2ae309b8d0dfd5aa623bade2a16126c388e4b8e3384a8ddf87f5378a8515bf617586712abb06a34057124549aa9e22fa41d1f)
(pk 9 26 0x1de0de9f9d7fc1c4670a277949b474534baad69ff0212cef034cc527a8bf104ac60ec5110895c2bf588a094b011119cb38342aa781a6b0bffd0f2bc3acb00bfe5e589ea33b15ee0525e300c7bdd62b4cc5e85117093611f350dc65a34573192e1e1d228cacb15c37f11ee517798489bf6bb0d535c4429df935c7870ffcb735e9e6750f3f8ac57bd41a61a629a58100cffbf00da8678a1e852169657b2cd732dee163fa669335b0a5b81d6457195858c44ad40e93225a995b4773ff58471cc1bbdb5d62063a6d7fdad19d0f0ed50feef33a94e9904ff94ba41a5157ecd4a65c7e20e278ee9ba851fcac0734def98cce6bace159abed08ef18d00e4db61e67b0abce644db6d3c6dd739aa88818fea66ddd1d1dc2ddf7f9ccb69def670ba48530f35af674926cf52f68e32c022cb73d41ad779a1e73267959852121ff5a1ee880c7b4c23d0a1cdb6a097f4d9cff7c3d059fd2a5ba7e73069eaef0c83bed5a5916d6baf7e825d65b9de954fc1be305b195e674ae07776a99e8d069deebdfb96149262dfa613fa34e9093d9cbc3af71f))
(pk 9 26 0x126c249ef9cb21da228a48fe0311e99a6ed40d96c272d5fb45cacd50fff1972f140b4b0222ad5a6d3366a653570ea53a0e2cb24fff9040b2961c719687a10dde307462596d126e26daf9d4bd3c0e81a5a85ee7758b74b8d2e28c3c1286c1d291f11a2d6228bdde31798d2e777782e1f579146775e1f32bc6f77eb6677bac7f2b8e91ca5a4cef7e896575aa5ea84ddba960223a1c582e8acb12fc6b53bccf3f82f0478c7a2c47f3759d213de7f43e11cbf74b8ff3c63e397430a0ea4955bec22b91444eedd9d9cb749588bdbacb1a08de395fe21b365b7447c65c393f8eee9eb072ce95c33e38ad1975152bdc12bc4388759a5a8fe2ad8aa163c288711caf178aedb4d8eaa0b452299b7e6efdd0af3020e88e972bd4b3707496733b99a3bf8ba52eef0741d65888bdeea13cdee2f6ee4847e6452b4709de388670ed52c77c0ed585758f11fc74458ef74943dd79d308755f4f2b))))))
(br 166
(br 114
(pk 8 30 0x6da31eb6b7b016caba433bc0c72cf6f4b91da481d2e2d05d96df02b476b31a05c5965ee7a6bef90ccf03c778fc0cf79f8cb2d0393e3d1f2709a8e59e1f4fbb68c5a3b32d5d495ebac23933165ca5c0ccb0fdb2eb03d09ba650390c765e80f5753f168e47a9f75b7f1c05e3a336c6bdd3f6fbcd2eeb5b0d796c58895911d1e3fa7ce9460707c0e8f0bdd05fec431d99616bd4bc529a288acb1fc5055ddd678188e9f9de972e53eeb6f8d82d9f9647a0ad8aaecef75f3ec70b0de1)
(br 102
(pk 9 29 0x7bfeee86eddfead40da2432dd4dbd47cf96b2444d6672ce44639073193f421616a7e9fc203d2b3ed8dc2c52aea98e542760e51a855d0b7b8165678476075905ca7865b5751ede861ddedfe987cb1dfec86073dcfea10bcf06fb32348d9ef2c7f7b81c764e2ac53655aafd6a5b26a0ddb53ffa6eecccf55b66076e96c5602dbdb33c1a37b84c8e4040d862c9f5e8ed24ae0bbf65c4ffeb0bec6c3a70abb1ad8c0e1cb2b7b3d9253472241b82e13e1877fa7b6ec079e2b6105d86cfe91646da26ed31637708487609cec891767b0c68f7df6150ce21d9b7dcd36eda6af2cdbd22b4e25eda91ac261da96e68e27972842d9e46e1b44571c94ed40f661381cd6e4869c584ab59e093fb2c15117c695a15daf26a6cfdb0d5ab7229b1452a06377db0b9f8a4dfe909d5b1c82ebd0d8e58ae767e8ae8623971f)
(br 119
(pk 4 10 0x774964bd4abb61d6ba842d3f)
(br 100
(pk 8 24 0xd70ed36f8bad54f18eee4f94425198e1e2cd090f9729e6b57ed16fa5d99fd1bdd9072bd0bad54ffd17ed186122f77c18eb5c498dd7ad93e59432668d2b9f6df15d250e5a4ccc1c1715cbd1f11a718d858b67bd44dfdae4b24a6e8b075b306a79ba046395d0cc72ceb5970fe16bd224f87b478ace35c9fa160921b7f080bbba1fbea7ad45e9c66d073184a1b0e964c7f750bccc7fb0b15c3e765443bd911812ee33b3c471a6dc30ef0a8e5b258087a92bdc2c44df13d8ebd024764cd6bbea108ac98e25610b060731cfd465711b1d9ec3610ce469e6e9bbb40d6a61d34917184b8e67adb0888d922c3eea781c2ca208b66125b7bba4f2f7d1e163b3671f0ed73db)
(pk 9 35 0x21017ba1e171c6ee9990c96f306bdf7863d9ccae025c8a6cfb1b8197180e660dca093506e86d996c677482e49764aed3adf749718ce9f6cc0e04ed94f95c17592d57a722d0ae3f1dfa7654b926a43c6e61eb9b30bad82e718863d81a5406661ea3f7b38b44207db770e40c89fab54b96c0d56dad7c70fe87b599ba9ffb6c8ce13e2edaa6ed956b4e8f65927d5b7d42cf3980b665b1642515a1f84703d3e87b66de883db54cdbc3376ac3f0859a5c49cb3902e5797043fa5e5b27f4eb7ddc591c7d21ef1c4634fd0b8e32d81b1db4243a8c11a57796282d665bcf86a5e9de2d1eba4b2a1172dbdd861d79a3c723e3ec5c3ea139857227ded03a55a74c70953c3a4379a3d9e5b7bcfc08e72d9a334776c3af347b5df6275092503b18732463c20131c10b74ae1accc862d1737b860bf487b0b33668455bb3194735f81cdd2ad2f5d2076c90c7d84c321830e73c392702f1c8b9dcb61f8751c5db03b668d72922c31f7c0e779653f6b9398df612b654216761b)))))
(br 154
(pk 8 25 0x35d866b0d5b47f5ab5a11ced92c5c8903ad5a2e51dd6cf1e192c5dba3fccd0afe20775957ad2da9e6bd7734568c3bb5cc6394291d96133edb5db2476e88e142dac81dfaf2c7f678f4576fc5be308fdfc362916618fa3c6e86a2e12a151a2b36d56d15ab5fecb503f868d1ecb757ededcd78b4442eda3478ad56df221176c7b6babf13dbb328b5fada8f32d0b242dcb6eb10f8c36edbec3d8f8a524cb3748a153ed1398ee5b0d525b6d51e0bbb7bf8733d5e3b)
(br 174
(pk 7 41 0x1adca2b4b396ddb940c569357483bbdaadecffa15cff076940b86a2b5bb559ee598572743f76cedb987f9fc06ab15b5a5a4ce28f55d22406e975838ebf740e3e0efba2d0fd1efcdbbe72b756e1fd6d2405c171aa315b7edfdd319dc7f499f3ec56ed8108cc6c35754a732dcb7ba3fbbc071e1fd96230eb75f64443fec03b48b1f0e478b68a8d5e45113bd1fa20ba1efb3b)
(pk 9 23 0x227c5c07b615b186ab56ea3c2df632cfe3b707a4c7f0d483d2c2aab2bd4ab50ea30061769d31c3dbe3bad10f6b02eda1531a14af4644997db279faa7a7df602054423ff6f943a57ad5bab709e23b50d405ba2147c3914886d289dc92ff4c61f42a1c2d3e2276e3c0e47da8527f9276df6028f37d2c3a3b6b86cdfc2f59d62b3b6af0eb5afd3bf448a24ff5d687b74dff882a0d0e6d8a2023b98a1f4676d8c11ff451032dd961fd6a39225a8ae9447ae175b3f4072714f63f99aafc43fa922d6596a165ef6c9141d5fa59baf576448bba879bfb4fd0393e891fc2ca423f67d8feb58535fac8d1de7cfd8bbf2bcb57dbacb70e7eb7c17297782e26add8e9b6b5237b65af580ff67dc38abf1bbc43ee9e307da19bb4ac5a08adb69cd0e83df6ed85c7cdd3c62e41fb42b78fec8bd21f375cc153fb76e505ce52b020bbbda235b97b62cda817dd41ee50fad4183ab63695859b47417ab2da1faffa57a3c3)))))))),
(br 151
(br 186
(br 173
(pk 4 9 0x3e870d67feca122934fcfbd741ef3)
(pk 9 32 0x4382b50eb617b3986487a6eb2244404ab5cbbe43fd9f73735a7de59bb29a5e88e76aa883f979569b3b047f0d8b2203c4e2d7d8163f8bfef6a7e59c1b5089dcfaef2dca6d9b9b5ccca9f07ff243eb9124622113d02e1cddb1f572949b328b3cf94a17bd21f94e61b7baa52247fa6be73a7c4711bfcde8c8dd1fd1acf0d4db39b5d3f0d8666e462f7296db54a1a3cb7e4552a1c5915bbb54ff6aa4613f3864b6736f45ed626e446b5f17a9e882a43d3589cd0f0cb6f6c4ca5087f12d68b0cbd5fed6a2d01cfb5ba7c5a0939aba2755fa4d0ea5dd6f86b72b76c5b43272d5f59b4170f0791b9c13ed856878559eafc5a196d6fd0781dbb243cf8ce6eb5f17e2b7609a36b413dae721e4865dbd70adaedfa4b686c075884de5abf5587db54e66fdbb7557a43b9cf18da7cbd02c8f6a79df0e571937fb3477e53926fc240e112d9189da23e0591729af3c1fc3528ee76ec2a4711494f9bc25c3d353d3735b77cc0b87d72983e5fe583ee61bbd708eeaff559ae2dbd69a23db3a1ef5a2f334d609b879211236f398fe43ebac7b6299bce7dbab374e713ebbef6fcd7162f0f656d366f8f90fe426edaabaf6856de97a733356a76e48c9c6344bd0eef))
(br 180
(br 160
(pk 7 22 0xb0566ea7bfee70adfe055f57ef19dec117e1cd5c168705939dfdb027871603d8215329dc8b5f6b93fe33a7b312e65caffbcb3741cf2c9fb6377b67726ae39d7759e37fd7cefdf2bf0914e1cef6e94bad2e5cc9f6fb7683dff3d59e8afb589de050c15517dba5d11ccfbdfa9294bdef1674d5d7f9dfec5a2ffa0f75b94e6dd86d257a17ba2df19)
(br 181
(pk 7 19 0x7d95688a2c0fa086a6514f5f6b11b9ad5be0b4dc13a5bfc5f17c5fddc7f33ede7520251774f42b557ab917ac2f6551b7de9246e75e89b8b237389c365eeb8d78753cb6e513a5dbaabff79aab9c8cf55f17b990b8d45bfce98917d3cee415b53321eda44e3bfa9ee8ebf6243b576886c14ef)
(br 116
(pk 0 0 0x0)
(br 104
(pk 8 25 0x27e1da25b35a9956aff11cd2b5638d68f3b911c0d4b12e5cb6b5b109dbfff3b63b6b6b54b824e7627a35b469e1689dd1caffec87133ccac8953d7147af94d371ac4c6a778fb5f76d7a6fb9dad6a779dbdf1f516eb139cc5e1e90f3ee95289e2824fb8f1a237aa09a318e375aa9e1539ae2b117b3de6ab48a353452a091feceb3234ba3f93fef2726757a796bca2259dbb121df7d1cd5c6afa268ad50ecc97a0a493cda4722ffd851ce9deb927c2baa2f77d62b55082582e7232d89c891722677bfed046b138e7be3d12cace4bad1ad3d5509ba3b76bfc44c5ff8576a75af7b615858d4e77dc79f69f33b4f6b4e60914582e733aa573b045b413ee3c8d7f7b)
(pk 8 23 0x24c6912c775ba3bec3f1c9d1de6e737f3a79b7a6e32ca97a76fac8dd78a2f7ef3c6fbc4ceb8f39c14f19a3cf54fb09b7e84df462c75c0ac1799381a5e89d3ef302ad497b01ed69680aef3b623ff4b4ddd1dba0501f94fb130ad7a26e0fce60f7f3ec9c1ad531ddb5b0acbc2b3d4b97722f96c56b522b05dfd7aff86bc778fb63dcaff96138713cad472a6ffadcab1e7796a5f622f5ee54f348145bf6dab87b2f51efb190d6b55297b62191dea791cb933b0fa239ef35efb2b41355a8f0fac3bc60389f05e432294e6d4a69a90fcece85ce743f138c949b9c97a77b7d5dbf13ec2a133bcbd178ff17a725ce890e6eb5a3d6a1b2f7a39a21bfbca2d68b)))))
(br 159
(pk 9 27 0x6dcd7b629b3581d24478ed25b29744edd0bc66ff93b6929ff4b43c277788e7dcb956792acfb6df49fb1ff277debbcd52a109d182726a722829e48924922ae5d100e6bed9ccd21543cfbeb3b77faa994efda3c7f71ebe6ea49ac8d370712df88e9702a69ab89b68a9fecdf68f288abfe31b71e1e055a696c476c9356f3a2b16ea5d9a13927ed72346ad0f539ac03c5fb0297aff96de6321db2db477c7cb904e3ff67dd38b9953ef931a6c4ffb95371cb5aa66bdd3b6277defc692d163a32e76c7f39b45629b8145bb468d2aa4355892cb97de1978d3e1377979be46a17fd4e2d2d94b563d49823f7f7b443d191b447132709d7249a847c2e4bea7ef89fcc53d8ef23d0fb954c3df72be5cb688e2f2dbfe77b077e17e98645ae639bcb78db5ff50c794427457fc23a2df50bef1b)
(br 165
(pk 9 31 0x872ddd6aacd4defb68888b7dd8acbd13f6cded2cddb888e878147b1e89dce4b5c5bfe8e2b2f786a1543cde9128e6eef6556ffec7f31e4d7c9b93f4b7f92623a1dea76dba3eead8ed3079f66db74366f349ead65b0b65c55a94d17a889b7db0fe0a6ea8e1bff8f507f7b6f89c470f70eafd4f4680ba25b5a9adca26e0a05b6c9f1f16cfefbd667307c0a8749bef9290ea5b5ed80a27bcbde1505fdc1e6fddbb887a5acfb7ea7ae24b54a8e76c1f9f41e5636c27cddbb0aa0f729aca39bf876eaf4271ebf757e20668fb4f6ce30e3071a58140b462273878db930e3f5754455a3e6aea7947ed85426ed4470f7fed1378465c6dbd46fa33ff273f0b3964af5775ef6876ecd6931691a6e51d51379ccf5115aa5d9f3e1aaa4bc4d1bf147cf105399acdf5b7dbb74c8a0b10fca55ffd3721c5bbaafde27ad3c17b87befb6f18bc874b1ea2a4391cd6a697d7)
(br 183
(br 216
(pk 9 25 0xfc4c7b41e1579936fb5c4c7b56dd76fa95e444f387ae29279d3cd69f27dd1c4e9b94f9cd6da6fa354ffc17079cf1e22d75cfa26750f79b7cb90daa53f35aac3e8a2705f8fd9e5ffb57aaa26f423e6a8b7c4e43c44d28ffb0551234d3cf2e750a6e275467e47ffcb89e91956697d84e2de304a4d8f51549b6eb9e6d76da912dff3984d3726f3ea91ec2d51a6be6884dffdb4d5d5143d6a5e16c59f69667769beba21edaf3988dbc2f2bf4bd735d4712fc41ef7fcad4e317c7b120a9e4b7fd07a95e20ae8a486cdebd17dde04c69d15374716f19cc936f04c71bcde32d1a317ac9f688f83d133cd3b1d261f78c88e60fcfa322918e327025e44e16dfb05e34fcf543dd1df78d34ff60bd0f6ecd6d1e4ab6399ade4f537ba3da88c2611738b4dcd627347ed6a5e96ae67da95ea537dc793f6f13fbefb1387e3d4fcdf14ff89c2d27ae2d97c3dda9ea1347bedae6ff18f504d7c8dbf31c8da69e5694ea65b27c2644167b49b05bf7989c4f08a3399add68f168976a68fd9d1c2d130fb455d09dade6a8a3c082dbfb5aafa241638c3eebddfdb)
(br 204
(pk 9 34 0x1a3e6054796e2d088991f3e44b7a39d7bd6735a8b7bedc48264e3900fcea7499a42613f58b922f28b3f3bca713fd8f574bca5bb6a712d6e5f3597a4d6887b3fce1e84a3913a57d41b6ce2df7125c4b56a03ef92455bd224e7a13b6ef13bec58137cc14ef6fb067e3e117384c4e2d37a1f6fa0f1ede769e47e2b4697a2275d149ab45529f3bc2d184fc7c7b6b89d35a25e8e353d589fe7531e89df669529cf7e4b93e538b92f329f39f75d844f492d25399ab4b6cd139d58dfe3c229536de6930dcd2b8b5724ea4220a3ed2f6fde36a2f381c0aaec372dd4e9f3bc89791c9b5197a2864c0a26a347bca2abb2217bce26496b36f5837b42921b228be6df479dea7358f93e0775bef6ffd9e64e112f5ae8f13d5d74ed9f6a9d41e5b2486e996e5a9b2341dba0b73c98be5ef53df94f69cc232e8f24b6eb9e4dadf4489dea4537c5b686c05a16fc7c450b44a30f65f45ab119bf05def47)
(pk 9 26 0xac2ba78f1f057db75370afcc47db15987bebd2c4b24121f330e56cded26942defd31e6ffa5ed1a424da23ae2dda1ea5d104c3f3f05456db0f6d615a7cef43df64673c913d48ed94dd70f448144f3326d2414fd4adecb66f49136f672f7d44231f04dbb2e9209936b936eb9bee713858de2b53da7ff5cdb24d611f99672f7abb72b7c3e6bd12485cf88cdf9fdf94fec6fb538c5288927ecfb1627a3de649155c4dfc3d7cdfc69f6ede887b6ae0f79abb6d26b97bc4f0ab45bf349ccded1b768f43ccd46f473b6732346aa4cd41e6f34a3cacd138c136db7a8d1927a9a44b6d9789ba959d1c62f6d8fbc891eec4f43cd22b5b37ef39733515bc9ab94ed266bef12ee27dbcc2ae747a6ebe47e88565e52927cdbcef41e798acf32f38c2b7daf769ced135fa39ea0faaced2df9189f696bc68f52f8f6a386ce8fe3549a2b93b6d5c5f051be6f3d4e6d7ed8a844d3f676f745cc3c7ab765cb8ed369c7574f)))
(pk 8 25 0x3656464c3edaa578ca63291528b2941c4b6ea97b668849cca7f2df9e6dfbb619179b387e29de73b07ad3f231eada6ea7e6ea308f8de7b676ea263ae4daed8b1eba263958227a8a2883f3f0ba64537f1af191a4cf1e785b44f35cb9608f6cc1f355a5442f1591688238f4d4f04b6a7e7181af38c882526991cdfcb9a2efdf1f78dbb62f0502c14ef144ab4263d11cb968864561791de8f3df0496ed10d9cb50bef2691215898e4e7f1b7a77a95e48ea41bb0f17ed1e5a4b1794d01c24e60b8a04f8fb624a37b6320a9ce4d4c8791f7d3735a5f5c17911ecf5051a50cf6db4e68a05b5))))))
(br 136
(br 174
(br 127
(br 67
(pk 7 13 0xc15585cd6df90f3b0304c6e497ff7c1b97c97ab41edf835833e4550b7ed6964208edb40e7a4572b689c5ac12c9c9ea1ea73fe8f391828de5898edb4df82bb6f19b22b4b8c6e6fdee53f424f27dff13d5)
(br 210
(pk 7 17 0x11837c64f3c7747d47f864f18d9e3920241d8f140307a14dcf1a2d744603f8c5e8da2a845bd4f924918281fe8c24f52cbc61ba9c2da2538ff0df954899829f03a1e16ffbc8ab77e4fd38ab7090fa976de3270077e577e455a0a22c27ad5)
(br 41
(pk 7 24 0x26e2cbd4f8982d7a956b4d7aba220fc9d9f14120bf19e313c3cf1ffcdbdb06d3fd213d49e432ddd38b3841bd506e7f84e0a03a2d545a37068244e793fc8b2fbf04a5f5450f15a6bc0a0960bb68a02f4a3)
(br 197
(pk 7 19 0x3b74c0aefe3fc5a9b856af5ff4f80e9b819ff9f920d01c8856aac96c3dd046291a3cbd792c971b7e6bca62c20cb30583fc59c99f154ef1845719acddba11719e93e47bf06c14f72d1ac344c76f6e1014f226459f0b565e3610ff16df938135f43d2cc3d27bfedadf170a62c17e4df93b64ecb20b071108cb337e0cdf829e70d5)
(br 223
(pk 8 22 0x6b069505a36e9d22e0e20bf90d84eb3864dd039101a5ea9baa61a21e265766e9735b9197b6a7492c49bfe530e0a2bb66fea9149c0e8f9f0644b1b0bed375421693b0d48aa2d155d3c8641d1eed954ede305e1c8783c1abd79128b41ada3d74827154278f7c4e82e1e536ee12293f8e8ca706052985efc13a926e1378c0a4e09e7c0c0a397bf1ed537ef2f19832cc1ada8757507b7d7b67bc6cefc0a9668aa160845bf14cad164bce2a90e41865422611efd143233de09b9299515d2ebdbe09a98b50b5a83c9e4f85c17a08149b8d54c0c65ed52df6d60a0f9253e10186472c2a9796393a5086cebd25bb7152af20e1c8189ef27298fa834078f6df1e41)
(pk 8 30 0x7e059c8983ff254fea7b38e826bd03abddf95169b55aa4d2f18e59a1ec6e1c873e57c2f4edaf37f2e2f7a7cbd78f1c494180e2f45c51ef37532336715a2b6880aa26bd2a07298acecd197228c8f51d7abbc4f1066123550cffc178717a26ffcfa56286ea778c5ba6a5974bdcdcb69ea922a09b972b6bdc1c5ec1e27c4cb79b8c49573e8e2071d20f53060ebcd508cab3da3e7c9fc2f1e389b8742ef19fc32c6a4f2324dc9f7449171564aefde39f3d82ebd0f6be697250ea1c0c568d4dc3f2082e6ecf804ecbd3d7b603b7e0a3d))))))
(br 113
(pk 8 22 0x308eb1cdadd6ded8ff4de998e9f2750e1b33fdc55a3d5b13825065e83a0e2c2dd7ac746284767e233131c748ef8ffe0bb1dff232f4e4f70fe2c62ae9b41cb49f985b4d2374f8644c8ad3dffe2b057d4757a7baf9b41bffc5c547fe9f4dcbd0ed587f0e9885a2dcffbf0feed899c73fe15bee721428c5be1138f97c371c92537160df7e25e193e762bbdb0623619706c72634e287723f997acc5bee97a1891ffc2f51d7473ffc729f509dcbc6ab070feb391)
(br 99
(pk 7 22 0x3af21978c7f0fe6d177b9fd5ee5536ea1cab47f81c53317b964d795fe4ed813cadc599f161ff9c161cf8d1862e77886ffe5386287b350313659ddb490b9bb4ad10b231fc339e1299e56bff840944c1f8d1f0bfef75378d644d79c3e6bc72dfc5154cb03aad4fc283ba4fd188f7e6ad930273f264193d24c5a878c55405a21a8ed5d87d5bf8991fea886a9c3d5767f05)
(br 85
(pk 7 29 0x35b4bbb3740ed950a9e83cd29bdfe8cf5297694a7f0ff240476193948bad2b1170a6ea513ccb0acfeedfb9dbd103a8b4add0d4b9861c7ad553c4f0dd0f6ed37031586d877478a35289ec2be448edee59db2a168a48761a611912419fc544665c27c395dba54e9f8990c83829ee928a194fb166496bc2e1b89b1caac2c0e02edb69bb376f6a53c5121feaee1c2784f44dd0d8f)
(br 103
(pk 0 0 0x0)
(br 71
(pk 8 23 0xdd110b819ba3a1f2281d542d2c4b2ad3576900e2cec167f97f9dd36b4a7ff0e598adb687fa52bb5c673bb39ce4a9bf9fe4863e18ad7813a6f1cb82d963924def544d463c9caa2914582ce43a441d0e62888f8443a7f9583fca838e8a1939dbf95a9e279a4a387fbd47d4c74b00832954edfc9a7e228de787f97fa6b42170502326396ee1e65b68582eaf1a5869e5ee894db5bf53f6cdd85a5c4f08913059bc6dd608a5a1166583bb4222e0b3b1fe1c84f7f4cbd152e723ff87)
(pk 9 31 0x6fc3f678ff1cac4b22f4af2de29e5948fdecedd52afb832e72f414936594d1e0d4997a4422059725caf43e121e454b12ec4070524af4059519a696ce21eddace196f6a663815472540a0754aa743e3904add39c0f2aa7aa09a628a72a3678bff17aee4e91ff6962f71c9b45d518f5115a87b74d23da9e0515f6367bc071953ab917c62be84ac9f862a7037fc1c5d21663d8cabc6171f52580c17080a3a0bd0b312b21fce8a73cdc39ff82ea84ac5a687d441d163967aa5ab404ac1d220d551f51d5c5f50bbdc92a7e2652084d8dd5662aa84ac9f16bfc9655578ed3fa7f914c45ffdd01ee96c912f19ba2c0ea13085b7683dee054bace0b32d140fb429f387e9607011caa439148317c9ba391f512b6805e703bc6cb6e322d08dfdb3a4c278e9b8d142e54ae91213318f870c4a89644c0ae904e7e09d083eb60643913083f2bd3f13dd4f90e7fd5e2bc34a66113dd2740d3b1e63c1a9302a54891369f3cffdbdaad5dbc60e530996c0a070c47fa16594c0af73c912c53502c9ef130fa7e796ce6ee137f032bead282bdd02b04261d54b44bd05f94b81a7e553930c38fe937fcff1b)))))))
(br 210
(br 115
(pk 8 24 0x188f52f88e381835ff76d860baddbf05a5ba5b1ddb4d008046cd6923b61a7cac2dcae6626a336815ae4e76c2796e4e322dcbfa20a22fc9ce7e7ab6815caed85b459ea749abf6fc0c0e619582e7a3b6398f4bee0e82f458ba6e9fa7c2793ee98e16d76916e928193fc32ad3fe0e3b05c93086fd82b060b5f0d854db059c6ff82b1be71ceca6bcf858e3272bb464fdbf7b9682daec70dddb3b09993f6d0f0a9dbfb689dbc71c757ad1b447c97a65964f2262d2379ced8e84e0aafc4b937fc050649af834468b2cb20b56bc5ae932349d5e1fe4ff91e88a4c370dcfc13f90bc224c6cc4f115e38045ff28d249d95e35829eee61d06effcb)
(br 160
(pk 9 29 0x36918faf8c05aefb66a998279b83fda922b5ca28bfec736c38181ef0243b5e13752f50b84d83535b4afd7a57f9a95fd417eadc65c6011bb7ec728e7b1453372b0c7d57c0d6fe3fe4f31fed9a9ea47c95fe13db51278c4c91bec1c612d7388bfe16468afb1303f6bd9a82fc64e05a376dc729b04d8ed0f8e511bec713d7f904a507bc0804e7bf75f509d1e923d09fec45336d6ff568e64913bfed6cfd3f6c268b8d7ed9360d75f543c0d86d5a76cfa9ff47f8cdfc06c41d9ea08fd26df9175686af675483407441375fb34c707ec7afcff045b4f60692d113ce6c24626dab5711b4f6f528efd426af8e81c64c4db124adf81fbd70d1a2654fe21f51b09aa39c6638be3d85ae2d739a3dbb33507936cd51a8a1b35cfa9a204dfc8a9bb6bed3f05f1c0e2fc9ed80524ec0d7fdea7bef4fb4533436025f6f4f5c319)
(br 97
(br 84
(pk 6 19 0x8a2eed93222f74f88f5a87ac4df4d27fec015377bd791a5eac8de9ebb7c66f63cfb52a3c6c2b0ac0a9a718171943a3c5b9686c71eb832af)
(br 166
(pk 7 17 0x270e8c5079db44c98a4e1b6888e34abc2a13ee8b89d3b60e3ef75dfc5102345b62b5b8a7172dc76fb8d14fe41f8de19371def476c9a7adf6f47fad9db619245c053706f75ab4f2f7a5be9)
(br 102
(pk 8 25 0x5a376f49993e0716a848dbe389189be37264577334d125133e45b81ccaf27a8a22d26efa8fc92275ad6e80856b6de89daf7ea0f5cf7b6bc69f268fcdec799a5685619045cb6f77dbb5363b47bb605688747e9af18eaefd6c4bd098c451fb62fc3a3cd7b44765b1f8ad033d45133453676c082692bc67d4f21589de4b76d6bc56efc6bda31a35e051b063b5a2f67136afc1f8e8eae7abc668f6c56df54cd1b861420af18c4bd098fc563ab9e376cca6bd9e01f3fc949fdf57ea2d84dbd1bb7e99ead)
(pk 8 21 0x11fae9687b7647959bb3d3ced071ed8d1251d3cdc4071256ba68281fa6a38853ad5a930d9ecfb028777e2f51be335c3a0622fb158f5ab4929ea26c7bc6a7ed91a748bda7f2c23fa4c1719a3be30b63cf2e91b0510fc9b43857ee3ea5b0d8a6c0daf5b91a76fc9a4566d38cec8f1ea8d132b17935b7bd8609daf5887ec35f027db7a87aff6113ae52d8b67191216db67d8e8a9f64e2bdee3d7280a2e5fe06b615196893f9ee7b95b0dae4f3b677ad38db5db0e8d27acf96ef71104f5990e55a132f9320b9e6963c589ec457a11066d79578f2b3a375c8f1c647eb80c8b695a78cd7b0d0ef76b875ab526227a6b829b51ac3617d97cd789c0803f6690bb7a063d00cfbdc0a788e95fbf0be4e0295a3c3ada8d169ffcb))))
(br 205
(pk 9 25 0x3a2283a1a26bedc6da7d80b7476870d968bf864b3f216f8d4e8d1c62f8e7e4b4e8ac31c6025bc23ed7f5c5f35c3404b68d0dbc7ff09c96f53ddbfed8651e7fc2d8a2dbc54f840a8d2361cdf61d72481dff150d9aef71d8c83adf52ef42d6fc62f1b5c26cb344e30c63c50814fa9cf3e3616f471b5c7a86fd9bf53a4c0cbe0d09b5a7f1b8defd9d835bdc2c73597a0ce08dfdb1a06ffa3c7f32c44279f73943b23fe4e7b8e88a3df74e1384e0a627fc7fdf88d495bf0103169aea1c2228f455b9854e8d5b6bc6bc26b5fbf37fd26d1f9db6ff25638d7c680b26499101de75c071493f18d78ca3118b5ae8ae73c4ffc273f8050fbe0ee11ad07a6e9fde8c2deed6b9d9d26fefdad369db1d1a7255e90ebde0539594db82333b24fffcede11c6a7fb3750ed6912ff58ada3ebb)
(pk 9 23 0xec03ed49df49a6e0390f1fce03b2cdf1effc9f1314e27841de10350ef47be15b125ee15eda3c3206933f91e719e24f20defe4393cd75b23584b72492db0f54b930e818afb11ea066b494f814a3ac42e766ddf8f7da1d259f91fc0f0ca56d7d8db0ed780bbf47875e2063b2b8783ed4d169e54757e3fd373cd3a1d260610fb4752cc3df89a0a6195bb602b7e43b0c1e2b1cd910edefdefccac3396c5ee24a0bdff84da0cc2bde79a749984448c9befcbdeefe2b7ab867fe6e9fc6f7dc05da6f64c5aa7356efc7bd38c9638e1a6e4c2ffa1dae038b53ee90dd8edf1150fd854c3113fc90dd8a4b6397bd7f897e247254d2b613dcfe6e47d44d99854326ffc89bb204125da1d176182fca1ffdc27ff97a7ff5c470e1ffa235d14b40a44bfea709914fe2a02a2bddae1a05c177a1fc880c469f13efdee43d088f0c9f0dfb1145c620227c33888c5a9f13dff03709869c0645266fcffad5f)))))
(br 216
(br 102
(br 182
(pk 8 29 0x30824371dbdcb755ef9945a6db3a57cfcc832a67f937cb716048385a9a6f8cbab4880384efaf40b47d2a16e5a330f39e26bd6a622db740e03f96b261133c81cc8213f6099377e1f6069a48897d84cecbe39f92c39ba2e09912da5b91abf1c1fa7e641576b50b2d167719719af1ea4bf50f938dfdd439634d371132427adaba21cb41c9662d4616bdcad47c875289927ec87a89ae195a9d88726c72e7eb1c316761b586157f9044f7a49994d5a87db8c9c7de38256a272cfea25)
(pk 8 28 0x23f72876d55eeb58e5845f7abe4481cdb247f2bf1c8713137438b8305e3c2f92f61b6ed1ea6a83bbee4f92c3e763d6bf3d9d6d6a138ab5536f578dfa81f78ff54bffaacc1509b9be9b04dc5fc57c36f757e6bcb68752a3d6a2fb4dffd50408875f0f9adff2d889022f9bf4d2c5f530613e3c036ad361b310c5ba132db4dbfeefe3b0e6beafd4a1b02ab3336c4ded44a503f1c86cc76b7afb110f65ff70b8a898c38cdb5c31f66e47f6d0a9ad6ad70561d7a6bb6a0f5c5628f374f73ff13623279373f93fbf17ce41ff689edffea0998ae23d454318f1721ed59d0a38bd5aacc4d25e9b1ae2e4b69b50aad710a9bf95ea5bfc6d9b9d90ebd5473516c2efb3769aa2128b76a1c84b866b2c89c9bef4fb1337d86c75a8c57cb892c098b87debff2f44fda97a9b8119))
(br 183
(pk 8 28 0x1ff3417ff5dce969b9b5bf93706dd96d6a0fdaf55ae21b2f5510f9ababf43d2a9c419bd8abed37748e42097bc4f6ed56ce9af33269120ad46bbfe93129ee5af1208e5e363ba49b57e5b35743ce3011ff4b0c45938ee9ff5e957d4cb12085d0f7536bef707cf2a8855bb9c41f83cdfdccbc6ce94c442a921f7a9bb1e55af5372a09b4f1ce8ece35f22d25aadbb34abf1209c66e811ead76d061c68fde86b8970c6cf605bfe8fd7167f20b07015309f64a4623c5aafc65585a2cf5ba07a8916aba70976a76227dc44ad4884496fd956fb3763c2d6a46a6e74ddbbe6417111f07a2c253996716f5c4f7fc0e224134d3109e2e083e5ce468f2bbf69bf251ae2d01114d50bc611a72373bdd37061a458b42e5b0fbdcbeffa49cf7fdb)
(br 186
(pk 6 14 0x1538caf6eabf1fc3e02659efb425621fd6c190276ed496016690fb89bdf2d4c26d7cf757f7f)
(br 201
(pk 6 17 0x3d55fa96adb5db05e975d3717a8f7b8540864d759c1724f6cee4b3abf3d5376fc9e03b5892b5c7f5b00da8f51ea0c32ed9acb3aa913c55f9acb38c24e4f5aaf9ae0338c6c1735d7c35bd)
(pk 9 28 0x2f74edd31ebfe6f76afb377dc44b601f74d6772ffb7e471e59ec967184db34366e91e16a173b56bd4361512c0802cd53dededc46466ac47b43c12010bf6d24719db6d3d56c37ae0fa7d0792de25302ffa3c5a669ad2471871fda1e150db7b5f88f7499a3d464b76fed525371eb5d5e2ad7ea392ad9bea62fae0a8c8f4d7f711478878bfd9adff41e530c810659ade86da4879372dbd4452ad747bc556dea9466b6a582eedd88e33dc86ffe4de0f1ea87b5a4e6b8e1360c22fb137da46cf0ec5819675373bc4a7ee5b89b13cdd5b27ffe0fed402dd23db003f6dee39beb6f52d47aaad4c36da044d854b61f3b737afc63efbed245a275abcc3c31e9812db3c3e222dfb8feff86dbdb12991aac357fc44cd13b7a83c5a06f292fb38cfb8fefe11a49ac7b09a6ff6192d80a844ba50fbc8c436091386962d72c417ba1b99bad5ff2f47aa749aaa68c5ce2d175598c4dc5ee220bb7c0e06debdc641757fae17a8781fec34dfed96adea841259168f89fdc807c9bd78c95f)))))
(br 186
(br 165
(pk 8 32 0x4727e8e30f8d6bc87f390ff671ca7c8c8ddfb4d97180877e25ff566e9bab23fad4b4bff3aafd26558547f5a9e5ae71a980f8cfb78cb6deb7dbf68abf015a86c2a463fa99e35c65683a43cecac23b7628abbfd5e16c38a62ecd3c82cd336cefb62780b452676e1c361711450a947158fe964fd7c138fec3db39d1b7e2cf8d147b334be020c592ff3c7bb06578e538cec063bf71fe6e09cfe8d2f846d407554c27f7059580f7ecb165a2fb45973c6658e96591a28b27f16c2df111f)
(br 102
(pk 8 22 0x2d370cb6bc864582d653e3473b8d04e543e4fef8b212118b0709bf6713fdb7d9b66150bb6766e9fcdea30c987699077cfb071f816a7db3ed42462226f760832361fd5a3b6b2df04f4c4fc60b50bcaff6d03af81f8d6bc271877deefb4a8b44fdb2f81e7e030a389f88e24364d451f9281ff6f3a76e34f1438f6f51f7db07320aaccc83ab4c83a6cc835104f8d2b4712448b3b6270db0b7c7c023df8cce8a3f8a3436f1ac5252c5afab072f0f964ffdc0a91cff6a392fd8b5aef71ea7edf0388903ad489c81b78c58e4d7aaddb2f80e5a01d1efa5c12b7c7c130b1696707e7a760394f7d42edb0c3b44a62f83da956076d2f8b435ce6204ce463bf)
(pk 9 25 0x943a25fd82e326ebefdcf53cf8aa5bb012bc1dafcfb972c4adbe298bef46df48961fd129da80c1572dab74fbf71fcaf738b62676c163e38cb8cd78092c4e3faa91d30559a5f1beb7370e3de90f0d04e5cab238c3d4dbd5aa5caf2f8a39c9e42636538c93f06535a8e3f729caf03df862b56f4362d2c9256fc4e3e13dfc2dceffae7f6d5535ad444d7310b6584e0d83f93f8dbb0aaaeb9e3f73c6b727e321f2af90929fd9fce1689cada2de807f1ef86bae02976f97d24b70b8e3158e85d2e3b5549012fa9ddb6ffb9ee1276c7b1c65ba7ea70cd58c4f2f1cab443f841db38c9293c055fbc6a6dd9ba7f0fe477893a852e4be8b7adf8d2ada96a59d2e7bd5469e3ba73ef91027ee0ef6f7e6d25b7e0d4aa4c3e2b35b7a9746e60d94c96629f845bab57d82f56f8c061ef5e1edf9e37d874ac22df6fc7c1d17c3f4fdc1f25c690f0e89c96f15abcba4e678d31105db60625c93479c62189ce469c22fbf714ae7a673dff6c4b3057c62c49768199a137889636125163e0bdf844ad96530ba7ea8a94b6d7688b4e64e2ddbc4f30fda46227b38f6db3b7566b83077e48d4a66a35169cf3a43fdcf754112092cace387)))
(br 180
(br 166
(pk 7 21 0xbfcd3ad2ddb6a0f3585469ed9aba6e18fe5ef92a2a59c9774db25ad7442db4bd69b1da6ebfdba5f0f4beed97a772f670495eece6b357664b522a59a4f64522b6da9b38ff048334ea9b697d376e957db7323de357ab1bda5ad5ece6aecce7402c7971237fa6d907fee0f63de8bdb3b6d5c056d6c87ee9639ed712b)
(br 182
(pk 8 25 0x16a11276e64cb00a776a6daba5b9bf271b67f3c5e30639d8d337dbf4613bc6265aec844c38541dff1626de8c79844b7890f9d3125b4fac698ddbc799efe53730b9be0d37376ff819fc062a8f923a4b74525ede5b947b036ad4dde22b5896aa9d4b35e3052f75ee8f55fd80be96ec2ef10eed5240d6296462725ed333ffe4b71a9b753615559aea925ba277fd0ed1615501fecd6152ada954ec3fad7dc2e2e326acffaac19a2270acdcefefb5ac7bb394ca51e8b029cc4e56209993d5253eae9ffb17b9ae5ed585c2a8f37e3b7b856d405094370652cdca64f819592cb61507f6a8ff1299d2ffa3d2dca06b149fb35dfe77f23e1d2417371d85cbd7bb5a27059fc7a1ea1ed40adad52d)
(br 94
(pk 8 24 0x6fefb4dc58bd4a838fee5e9acc896b1e56ab315e6ce3fe561cc7bed6b145b5b8567a1eeb557a6c35a668e2d4916fee7aaad1e22120a2eb8a6773e45075f82457e6658e153575c5fab56e9b1b8fa83f36e381aacdae3d4d0ac1be3d498e1a19756d371a26abf0afc72413d4d5c76ab315a57ed2d5a6ce1b99946f48b12b4aba7c831c99b154ba5336ce3603169ea957dad42c4ad2b5abb90aea41fcac0d521b0b9e971e91f506a34374b)
(br 190
(pk 8 21 0x1ed3eb8a493edff4ca8540d626ce7a84e7f9d236353613918bdcf16bee57a51e6b4d4d80bbf06fadc82506e4a7dd8962b739a69d205f4b6d248846e95c58ed7a66731c49cbca293337e3d1b3bcabce4a838e52bd42b57a4d48a735a8ff9535bd792c0c2a3537fa8a63b8a0722ed07763faba417d79f7ad43b640b226dfb2fad54c778e77f8f27cfd49bc97cbd914fb4397d6a5b01f68b27f719d2ca03a3014479c9f2d36c7837e654e7168f5ff32c0e395089ce4b52f2f7ee7d9f72a8f3ed7a224148a468f151d78b472478f3e02f49be7f889f7df8b13907a0a8f3981cb77b864b2ab14d015bfb568992c44a26efc46a15ab7e5e96e978a4cd2bfa83f720cb1fc6c4427bab17964ae390ea7146feea1cdd222716a5cc41fe957a2f42aa6c2a11384c0bf66d2f6d4b58fc1)
(pk 8 29 0x732fb2f628549b8b628ed8fb4afd7bee48f1355186293820f2929d05bb4bd9c4126feaa83e9ef1e3e7a4105c2aece17b15ccda8beafdee155b962e54bd9175a5b349ab914f5dae65bb47a6eb5589b4e662c935737d6d4c273fdca15f131c24dfdd2097fa53aa68e2b11eb5669afc25eddfd4f789cb75ff21ff5a7b334e6044ce29ffb0307bfbebea055c42e0378adcfb6b4c94f13c4accb472bff4a97b37dcd7c036fc3f5f2747893e2dacea0f0aa99abda9bff26394c26278a0d2bfe907ed23fccd6b40c0316afcd26fcf6e96e32e3638be3737f334e672ebc1bec9abead1d84d7febf6b85d1ea666d8a580827a95a73dd17ffe6ade5674b66aee640c3d9a4d5d6a8f2240dff120f897b0e1d95681ae20bb12dc07e2151fdf6ab47ad4d5dca455b6ce67563a21b)))))
(br 165
(pk 9 31 0x27e98b5bd298a96e538d29d28f3dbb52bc175f86a0fb48a7bd9fc5ebcc38ed96b4c0e271f7397b14658fe9bc988c5b2e76dacb60fad45c0b3b53fb07c1fedffc6f8b220fa9a3de5a969dc9acedad857079d9ccd69d1fefb3570a9cf2e5fe77296f671a6bf2d6942e0c2d9fda74d5c7b3b69602da8ff394b55fa6e8735a5c367ffec2ede97adb68926ffa9814d1c152d09f3e1b9bf3f88c74c32e5323224a8142a2d111f1bfdec44db873efc9a09a28cdb5a8f43a03fb07fc48fef29707e993e683bfbf13c522b7b1b68de77abe1db9f1f6f4af0dae2b5334473596c2afb7b38ff4b9ff05663fdb7b38309e4c5c65d2cb53b68a8e3ed2c351134877baf673b3b7add99a2d0ee1c2a79b501b5847fe5b38c16bfc719db0615377fe25c980c6c17f28a5b1fe97d713757e8a27a1d4d1ad753a6b45cc86dca879ab947ab)
(br 153
(pk 7 26 0x4385d0ef53693cd7efe9c487ace63a6f248ddeae2154a8f5b54b4ccd605588aef69cc4e873cbb524b5f6c87067df900516e756ada87aa89c9a7aaff2cfdb21f761a85d3eb16f474878d813f6c26c166a050e8b1f03f69b7ab341d4fbedb58e5637e567dd08c42e8d97)
(br 177
(pk 9 24 0x30b3bba27a26484f0a89969ff2f7b0d305f2d9227a9f960747db382d395366925bb4a6d47a8e4945b118f56268b28e051346ed93354e0df7ff649934be2787ed40f937dc8740ea90f2f9b6289eb15a854d6e537489872f4af537316324f52f4dfc8dce9b8bfbaa61b69b566ce755ddf26fa22f90f16e2e3cfbff9ccebf7da249dab533ad1aa7db5f6c3d405c25b89e6b72a48193e55a313dd46915cc5fb117d4e6e6ddf82d97bd07314b728e06931fea746a990e02b9da82d569fe135d84c4abb10159a4e456f916d56c366f88d1176e4c39cc876dd13345bbb74e76da48791da6cdedcc9aecd3b96f4d69c4bde39a8e59d7fb69a5a6c1aacedd89c6b21f9dbb505efb7a3475b91ef390e8e61d0d4af6f6c51a1b1fe2fcfd0f6c9247fa7e8d24a5c3b449ba7caf75e9f9cdea22c682dea9f58a7e1b39932a93b74e970f65bac46dac4b7ed9c666f9)
(pk 9 25 0x15e060fa2bffbe1b229af3506c728dbfebfc73a8b7edf49a65e9bfdb08f3249d496b9ab74ac453da6e3d416942f6c436a93d56a3a6f87f44311dfcac8a2b222dc75263e68ed136e6a369fdcb1fe9211973d14244e33b61eb240e28e31fe9739a4f5c87d343ed5243dff8272e6fa308a0f0516817bffb29d292e228785bedbdc794c078f2585ee9ba39da844f4b6718e4a73ede8aac1b87fa951a5d1eaff684b66bb526d3aafcd5cd6974536c4b6d45541348f65b07ae0abca7e6f637f1b2b1d127ecdfa65bad45abe52829dedaa5260bda6daacd5e346b6eb6a6ef51bf37fbfdb169e4dfc53126a6fffe7fe5d2623051cc899621eed916fd566fffdb44e279e9b63c3dd709ffece9cc4f54e96ef2fb0d4d63da3c878fdaeeda4aaccb7a8ed9ffdf5a9b47bd26da53efe348d4991a7ada6dd71ec5a791135bec72ed89e9387aace344c3a7c45a6075ab705844ef2c14a70783b62b567a4bca7d1efb21d97bd)))))))))
(br 116
(br 137
(pk 8 30 0x46689b49dad2dcb6a64953c73d4a65b2b135f63a0ddb41c3c7d87eda1d21b3da30f110d8ac73ee05c8ce59ea5b1e88b7e1ee778cfe09f6b04364d5766f0dcca3973a7c7fd901df190d5de173bc54a874f86c376f5be393b2327a7c7a1b15b4486282fd5acc569cb0dc2a39116fb7ad92db6887ce023209fec278bd1a03ce5b3ceced10aa1dee93b5bd13a23df113996dcf3707be32193456156789d379339e3c2730f0bef14437b510f432f86d1a27887e79224f3a6f9e27473f8d4a875aadb44024644ad5a232494d1c8de6ff8e4ffe4f89da213a4315934b4d1c3fd743a13ed738d7bef379e82d3fee91f9e6fffcdd89a4f47855ff5313a72db4890f71f085a277de8ce75b31)
(br 127
(pk 9 27 0xfbcf1a84922e7de04fdc0fc6274d6ebd823d5f220bc3d7dc94d1c4e9ac76a747875b708a113f08ec7f77f04c88471668901b8e23bd6f87f041222df7d1aa79b83b929bb5e508edbb5d82ea161ab06446d478f0cf942137b8ece4cf0987a9f6165358e47f5ab7ffe0b685859e03cd6b50ec57692d0ad4a1ab35c3d1a31f0d398f2a3f832ab732e5438197deeb56e9f79fdbea12243cc7c38278cf1a1ffcffcf94e734c15d9f4d60a59bc6266bd6ac24babb6d3c676019d8ada243664d604cf88e0ec865ad6bddb22f36cd6ab4132ad259d384b8253ffcd16515d9d82cc252dd8384c3b5591942f2189935e3169c9382c89bcfdebd31c056ade8650e6cb1c9be189a5aebd4c5fc22d61cac09de8b2f50cb7f68ffed6f4bca61ad69b2c715a5c9aa54953fc03fc617fc6d7887ffcbc1fbef191bfe31d4317c2dd7a2f76b1c371fe28a5c5cc3cf56c9ec1d430f68d3d52e43195ad5a3)
(br 117
(pk 9 29 0xad4e9f2ce6398abb056c7c3d789b2a6e9c887261880d7eab1a4fa8351a1ca85ff32c257b8cb265e96e2cf8d1b6a4b327de36b55dbaf29c797e1ccbf7886c730fc6039e10deedd5a8d97c098746d5dbfe5f17a861de3f230d0e12898bea690769d620babb8d29d5b5c3fb5e43d979c3747236c30e53c6ac4e71622726aec7fc4c3be489508bc188da1ce4b5c25617832ff88470a737fbca66265bc61ff74ab870757a78ffe532b33feb611ed46cbf4a796226497a23fc4bbfa98361a39135f247aae540d152f47fbfe267eaab35a9cb32cb712836b62e5ee93224722b5ac68cb650bd4c250a8251a5b97aff90f5b49e7d10e587e43a887526876e337899311cb9f5585c87a5134fc931a0bdd5c5287129af2cd1de2432cbaf1301ec104a7e9fc230c3a5dbd9cb7eaebd1a49f390ccbd135e0ffcf5d98eff9ea5f2e4712a129a6adc61975ef2c0783b3e7fe357ffde04cfe09b7a7c2e435fec2ca1bcc6d4727a00f39ceca4d21bc6c12f59fbe5fe17a0339d9df5584a0d26a55a28d09a3118e59372fa9ff79188cece66d588eff299e898274279496185c934215d9073f1e0fb94326df5a997bd)
(br 152
(pk 8 30 0xc70e6ab2db65471d9a425334878f78e3d61c731fb4d809447278cbc28f88b20fcf72617cf13b3dd890e498efc4be3978cf1c22736812317a584f0514b8752ac43b2a10ede1fd7c3b26024613d58ec5eb1a787678c987eafd622f52b0bdd5602a18d3c61df26ea2436392ad335254c9d3e18d088e654b92ca676ab57e26c9a3443dad2dcd78bd67c621ef216a24c54f55855e315b0e6d617972c3d862f1ed1ca35183f93855b5e66e2c8905332db761553c7f39647ce2373af4138fe2f43b763d071010e8e7c6128543f46a66cb0967625edf10c44d4bdfc30462e2d4d1c839234d6d46bc99aefe128bf0cb6c719)
(br 157
(pk 8 29 0xc26d312ce090b9e43659dff97334e58ff268e41c537224f39e2604fcb2ce627964d8361a77f1dd130f8c1f8e5f7b082637420d8c59629e8a9403e3224172f06825431a611368d789b79c042f242b18e8626afde29bbef1ac341265ee9841377bc489e4487f0989e2cb964d3111324ca68ef64f8623ff8827743cb7b89b99ea2749a2b609cb04c69ce936dca7178913dba73a19343f65a94ae86857e336684b4a10e97c5e2d365d7a661b934e5aac898d0b413e304db394ee70ebfeb93ef173ce7797c632a49a185ef96cb8721d420277aff2f4cb7df6a05f0865269b90d43bd)
(pk 9 28 0x4e6f168ad1c4cb0af9c86deb7c27c29284edf16f8d3ea114adee1141739deffb5e10cd797f94681693e173cfc18899bdce094fb5684f3f50bca34a6c9f89c1ad28286ab3db677a26de4276ff8d5f88656d126eab2d1bff3a35183253ae443a5793f5065254b6ad14b85cf3f308713c68c1bd7e4fcf66111bbf7bf79f784e317ded1f29f50814ea1b7d371793519b5251689a5c8ad431a468ac86651889d3f27e2065e4569fb1cb72c89813f237a3465779585687ce169de7279271cfc615935e5e33c93d28779593c3bc77821726bef0ec382b1780ca98f8215efa8dfc9e51c371cbcb1fe193d49af27f04f7af26bcc425609cb04b5a5b1fcca09ac96ec77de2d13cc70b44cf505f3d3fe716e0addf1be3304570e13ef4c73bc22379d843be3486c2b76f47f9bd4d188e5ff13ef81d1de14984c7f13c5f43ee17b1c4ff0a7c6ceef05b2b93789af049e49c8d3e1fe72625bbc63bf7d8e53a4e373d4209b2c2d594483d75e277b83b825e8373132862362183a2d4969d1a7beb4b763836721891ef847a9d6b45a65268e51ac7d909e7cf299a7cde5b8f629b1410aabb1ca3537a137d84ec069bcc64f3c27658fc2f3bdbd0ddff0c8e5f7a4ccbb5))))))
(br 101
(br 113
(br 152
(pk 8 23 0x3b680767a34bcfc4645e93f9d25a78d597ca12d80f498b5861b6b4718b05ead1185a7ed5a2d6bccf1fd0e2b5e6937968d21d9e2c62ff99650a30ff5d17d31e31a0a3262d6e1c619349782fcdcf78f51a239321edded7bada5c7a85c9059b51a4dee973f8097cdb562db208082fdd1a46ab1d8655da6008669969ee588187ff32351ada5cbe3d16adf1c7fc5bdca6ff97ca78cbcb5b8e9f9d3865338d5d34775eabc20e3c2c7eb3c678ffe4e30f6c372f5ff1fc8cedd89db38c275f3b6d79fff2c16c53d8b716806358e454d16167c31b16c4df6854a26251a023faff61854d96fb643af783763969cc62c2f51b42fb61d2ff914d6c719781a39c62c3a3f9963d7ba5d6d253f574e6eb2225)
(br 161
(pk 7 21 0x638b9cb26b3c688b5b6ecedbbde5b680e27b55a1ea7398641cdd1ebb6589fdd79db46430f63526ab222c48c1e24a16b6d7a7eab1d88d0df789be272cca77b69b4e5994765b4ddff0ca0f1107498e91b5d059cb110146b1c2e0b396d7b05079dfe30be4571807438ec04151716f19353f39aba8a5a06459ff5b92eb)
(br 188
(pk 8 23 0x7dedf54ce4dbf038083a366bca14d496390fb40ed38c8b14d6d86998f5823104c50338eaedd78244ea160a4d4eca33cace7e27f159ed685ca67f016fc9a5a9706e43530c96d18cb7b82c74cafbd261704957868783b4e35e8c990b78e8a9ff8c5b0385515ff0ac65e33afa71e837f783ff8e7e096ba440cd33dc5ba98c772e85ad16610f4ff9ec15b114b5f7d7419c30645b5b8e33983a48333f05abbe31127e67ed4661270f5e331f3)
(pk 8 21 0x613bc74681db2ebc2531d5f8769df7a4cfbe6629d871fc6496d0ca2ffccf1b5321bef34808e27b62d03b0c323971493f186ccb16499ff8a440cada9875724686c935c635e3715af184a14129bfeb713a725ed94cb438e348d0735e5365887e3166785a258a2da2e394e06e345a2b9284ac122f8c5be3bafc2168edadc681c4e9749b1f7e960ffee25e1a5cf3daff85cc3a0bcb55883da0e143bc649f99d6a627a1d565fda974dccb1d00eaba89969b92c7714abaec0721e26fdc3ff99725f4bb292e3fa34abeb2d18e7f233f032f70b5bb6b45dfcdaf713a87219a9d16638bb7e4d5a2975b16c2f413dc2fcb14c5b44cb141396e54dd861c4a353f258a0b95e4e69bd449e67858382c748b5b89d059bcb039b38ac8da8bc93255d743d277785b22f36d43a3))))
(br 99
(br 133
(pk 5 15 0xcb6f6c9f8c8ec0e68a192a5a0a13df866bde49fcb91b0e9f2dde3)
(br 166
(pk 7 25 0x165561b61c33595e9bbaf6d309d825179c66b89b765f35eac0f3f3209867ff5c4af33677581d34c32e3236492cd9c0e6bc365687653c5572e197fbb3527e5f2bf6a6e28bff4e79fbc79e1958eda664f0527e4b36779431575da343a2d2bba66bc0a2f0ecac2d071255f1fe2843a761e7817da28a2aade66b2f8b417a69bbffa202aadf781)
(pk 9 26 0x3dc2a6d8628c24f37ef76b89fbfeacab65d30fff79574e310274c76ab729ad0f15bdd254e311c6d1cf0fec3bbc31ee3fa7c96064327a6e2b6fd565f6edd78c5159ed78469c78459136527e5397d5785ab5bb1fd5d80f8c3f8be1c6760bb2a4a6ed693d0ed14e2dec38faf6ed3fe646ecd359793d47a4d09abf1cd5e02ab576f1a7cabd73ce9c6bde60c8d97c317facafb7b3cf775487ff9540e57aacbe43050cb159efbc0dae6bde6aa9f853237747f7bbef173c7b2503a5da22b29b0aabef038d8dd38c5ecd6eef0d646bc6b3cd7b2c38c14b43b1e9952e8a6fc189701aec7ac599af2f8292ccf1ab9f856f180a54dcccab7b8bdbb5785be657617ff8dd1743a5c36f190de41afb93ff32bc0e1e1e72b5f8bc86694b8e378dff35e0d7dcaf05c140d3f186a7ee93c1759c1302f8b3cfe066abd5179fb9bdf1add258754cbe3b06c14050217d760661cb92e875430caf27a1eac124b0e3a66183a5d622bdaf01bb6658c5857c87878edc3cbc0913cecc349d7e258280ebed)))
(br 176
(br 71
(pk 8 23 0x369b50d4cda561d368c8256590ed9c7190f32ae5db6b493ff10f241c72d6ceb2fb7effb5b540c8d5de1108f2586aa2d5e954ef4f8be0a7abff2e30f6dee31399269abb3ad941bd56b5b439d3431d9dece26539710ddb1902f6bddd65b1704d3ecf77abc16a66961f481da38d0f0cb7baf049d245b276e4c3a2f37b748379361844e3129143a931b3fe971134864be778bc3af50131ad680889a453e1e36c34a97c3225f6b0c77ef22a19ff06e2cef0089a9aa96c8a17e20b049782f65d78280aa78371a0ddbc95226926a972f9db2b21e32d694c32874e16cbc5145788b5ad6d7fcbe45a79d20402d2434befc920521c7562d696e2f1448621feaed971a2926253afaefc2d0918b2c1c724567797d078741687efd26ffb5a029714486b94b)
(br 57
(pk 9 28 0x9f728d23561b6bdced89e17114b38dff619de23f7b0b613be7cc834c51fdc9b8e62657d4aec26e50b2825376d3f5d27c9f43452649f9984f02bb6ae86e69bdde62203a7ffe99c91ea4b010bbcc44ecef772b47509970e4391ee53973e7fdde09e82b92486aca0b8bcb73990c4c9ff696d61a4def54efe43d2d24e6b115b0d557a479ea1a8ace6056788bcd25cab17b8354fd33dea926fbc995f29e04dbd9b635a692ffb6996a19713f4dee279db8a25b2aa996115e92a5a267ac533bdca2b0b43ca7db12d678f2ad3cddf7f23c9e41ebd37fff2acdcdfc905c73a60a258262d334996e0bb4775c380e92c20d89c500769a3a48262e55171a21eafc063d3772b76ff8ac43eda2814d061c8d2780486c2a61713aeb41f24625e0b53c330ccf730b90c0463ee75a7d5d99584ef97578ff9a3bdeab0996cf7590d2fad)
(pk 8 23 0x171f2a8d34864971d25c3aab560765fdc2b58a990e48b8c4f790f1ebd13e3a094ab961722525a1e2b4fbd0c17d269590b71635e13bc2672f3c46caac4b2ab3492a3bb63caf0d55f92c4cb0c862b589896d1897aa65b32c3a9553e28af0cbc54e015e92e860a35b3eaed4deea1f3298c5ca5f32896ef0165ddb2e41ac509e0e05c390c8707015e8bd2546b2446b7e97558f495375e38dd26b31c61d75e4653d3728b1882dde49aecf8bd218971896f2a167676b4c35f3475099696692e5646b46b9e43a7fcc7790fdccf45eb2d)))
(br 183
(br 123
(pk 4 7 0x2b8f16f0b945cde9726ed16baf23)
(br 85
(pk 8 27 0x2fb49f6d3b1eb7ea749b96952489d2fef674e382f1a2b724cf749fcdcdafa989734c93bb35c8b86368ba4b765ff70e58b8adb250d828c53e267493f4a8ae35e71e6b84d9679aba9b85d19b4a13b160e37987a0a1d016286f69b67e0a7634da9b8175c73466b67c260e188df1404760286a4f04eed6ed831a6d0ba9eedeb9cd3e47ca09b682cda264f77f35c150790c8c05ad5e82de6dd89d3472e4cb6381d16f3158e32f49ee52fa3cc38d612989adca62ac5c58753f39b951eef)
(pk 9 28 0x3695e6d34753f5dca9f16007ff38d75755c7b0c2ebd125ea45c3538ac8647cf91a3a09fb41baf43be4578389b6097953809bb1ee5866edf702a7e0abfe444cd74fe84dd798756e00f7b02a7fb4cba60a7869653436e8ac4bf2457a889ae0a60c69acbd165c6f75b05b38d078b3d40ad66e56d16e858692aeb5e04c77b4b72e57438d6c8a792d8b6b9ae719a3a7d1e9f898aeedff8860b84a6b9072f6bcd6d560ad609c6e586cb9161361b8d3b73e9f9e78e17188e5b2e980af1d745be5071adf712309c6ece2dcdb140a1d53926de9f4fd1a22264539b053e83c442e5ccb816d7b6f5e35e6b85ed2e5db5f02f5313a2dee42f78daf01e9fb1d6d5d79683c44cd1885d2e6d0b89ffc29e2f68381729f1bb4860b374bfe53aea7ef7798a78b7283a7c448b3305b2ddb2e64893133966bdad059bdff13a6bc0a4315abaf7202a7ed2db74e683d7a7a35e1bdcb3d43d5b790f44c053e3b358b6d1c38d962cb8c6dcb8b60a0b0baf51eef23)))
(br 66
(pk 0 0 0x0)
(br 190
(br 85
(pk 7 28 0x1b4dbcc972eda5c8aed814f75b94fc73d1e38ac7136d6e412f0cf4bc8ac3430fe53d2fb5e63621ec94973dcf4767321bbc2a24a430ff15863221c79140a4cb69192d4eedb71bcc3a321298e3699b7e9578d4f49807568053403e20c164acbcf94d15b4dfc5eed864dd8f029b7370191ac5b4869b855ba218eaf4f30376ce330cb767bad4de6970101e2f7bb1ccb1c7ad)
(br 71
(pk 8 28 0x2f408feaa165baa277b5affbb605a74db4f3c6a7afa4d4e962f4f6cd43a8790f5343014bc23654360a015b84b2f789721b78d5d3d4de5b94f623a0ea185eb16ec866bc922dd21b55530e9131cedc686c0526f197190f6807316fe2ad8b7218b65e5f014505828e36b7cc493bd4dba7f1c67ab695e1294dad6d2f7fcbe6680fb8c7537b955015b39b5a10f6fe4b5b2e4e65e6d97c43cbe9395437fd3e1d11973cd854cec4e236743c7015760dd34cddb6e30ebcc8de901e28040a668b11a5e43a709eda8a766f31cc702250190d4cbd4bbaf1da34f602a8e63ae46472c76977ba7c04568c45e29fdebf3a489beade4aa8e6ce74c50c9af6fca78c50fda5558af42dc8683db4db17947f7778161d931292a11cc517ccf2cb76b4e3c3)
(pk 8 19 0x47c87f06b6b88140c4b8bb5ffa66d9b8ec8b8630d2c0a347597fd2e063a25415ff0716180cc7cc4b6d7780de332ba51aa74dc2dbb1e6d258196e3b6d86ce2d1ed97fc4c8ec3126d0f3d43aa71936bcb7fd8671886973cced1e47e38e39f005063aa666a5d1a3b1c66deb4453b5378e86304581deed9022550e1e01f10090ec44335f4e7b96d3f370590cedad3dcf726db453638d0f7880e1abcaa13665c78f286f153d4e3a589c621eb4c15783b0f23dde08d891cd69d97101dabd)))
(pk 8 26 0x9518b3a87abf4cc9a4651d3729b5bdb3d5bb45012c4fe77818a3d5861f6e711ec360db46a70f63b2a3d4b348bc0c050226b144ad3d4dd64a89a68dfa346c3ccf31374268a7f254a7e6e642a06072328ed1baa638c2aa13f8192a047ac6c79d253171fc05145e692353648f33b16fbad6cf83bed9db1d2ac5c7b2dcc38a69d70154c7aab269b5ea5f034f85cc31d46b5cef0acb8ef0f6bfce6258bb3d184d07bbfa2a3caa04133f9bb24da7676c71ebaf4b9)))))))
(br 161
(br 91
(br 127
(pk 9 26 0x6393e1212c27053f559253faca19ab5181b6a3c9fd90ab3f7e6fde4869fb4710dbf3ce39fe259d855897bf9f036d3067e8d1e2b8727eae874320d1f27c72c243e3f812467314f24d6e8e4474f0a8ff2ca7ea70e71d946ad46c753f8c8a0a3950fef2ac3243b0cc71c9c6bfc05bf01f68acb24df766086982326ee598fe8d4efbd9a1bf396be432cb44333ed96d438145ffbc7fb07bf89fd9218722fff0ede5bb54fbcd1c4eb6582793fc356b8fe8d157cb9b8b2b705c86e59822a039971cdd8a682f5705d0ffe794546a95ca3fb1c4f78091c3d37eab73c591f09e1787163950e2d3f0287bba152c80e19a76c84a1facaad5fa341204e1812be23b1c2a0172cd061c199f85fef10c0eab396174fd194f2185f43fbc72668689feeb0c7a3e026ac070fc36725b8f5e42e282c9f433fc881746d136a19352a2be37518c8bfae2185c05b59efbc27c501e6e49be1847370ba2a9ecbd9868afbc7421a3df843dd0d06e0d3f80eb3833dfc5bf9617b608ede32d)
(pk 9 29 0x872dc5b76650e8fa9ccb20963bac1d1167b771493fbcdd914865b3fa7c1a3ea620b7790fb4145b61cb69201197dbff9db238656247f5b767fd1e3255f17c7a1a1d618af1147d50a9e25dfa21a3b4ef11875517228c75c2bf19193f02fba0aefeaa6f26bc6194fa34178f17c0a1702376975c9f04a8d0dde20b8fd1b1dbf8a554fc9689b409e2e028ca59f46befdd77f4978976dbf78c8b1e0aef62b1bfcb3be1c8d6594aaa1a0ca28e33b2d23c86f2da59d82f2ce6eb37b6d75843221603c3fbc7f87e942b7591c164f27d5e0b8a2bc34025a10ea9d85aeb111730c2f441125fde028a2b16b0c4f6d873c7ae17f28f49b759e1fb440a6ea6967399a0c3c05563901d53fe1a43ed0fe227a551fcf23ade36d2a1f5c6ec78ff5d3c9f523d567cc4060d6198603ba3b2cbac4bfbc5a9fb5c2e3279778040a196bb04e60d112dc5a9fbc6cb1b))
(br 86
(br 186
(pk 8 27 0xcfdd3b1c6ab0fbcd51100e2c8c07eddb07c346dad997ad0c8fe55313bde5b6a4ad4f27791c385a83b6aac2e192f8fe7346779969f79093ed56ba374dd7d889be33566f06b44ef5aa32dbcb1fd26e977f32db29f53adc4617114a81996d749967ac2dc1d1c85efee9f61daa38cef6d5a96d0e0e849bee6f2d264f8e4cb60aaf5a4efc03b296462f2d3e0bd9689b4fdab59ee91e9af09ddc48641fb2db3dd20e65b7eb75741dfdf59bcd681ddd320ed9ba1c9a80e2cbed5a6f74b45d6b546233fc5)
(br 216
(pk 8 24 0x76d023dc8bee81606a97fc9398fe455b344b66d6ae627d8a87c079ba1eff8fee64ef46e50abbfa7d4e935288c89cd2434da4e2be1b0bf213ceb8a878196720fb5136bfcda1a8f6b8c80a8baf81808e4cd493980628596f7e6d1e7b7f676039bea532f7ef18f5ba313b63e166bed492dc380ce67d81eb86a43c3cff9fc16de6df20b19018ffbf09b68d3c173b6e6d1b13ecece3)
(pk 9 27 0x1e88ea9de2d7d85c47b5b2a71b61e3c795b43bcb16553fe2f5aab368e9ae7666a6ae4b550b4ed621aa1f7e25bb692d6e885a451615ad45a8f0737fd67ffeceffb41116fb6fda2f2d3639468b6a82bffeb4eda7e1cdf3b7f6578b5181efec32d6958c47f6ca1dbf78b5c2fba43864ec7df6cedd51eeac096222b53756bf68f4f85dae3b55f8cdf9e3d678c502996310b4384404d2fd839ca52ee93a0bd749f93c031e5282c0a1e1947bc806c48c626b4b4e6d15ad50f61ef5bdb6b9ad231d2bf0d5f05efc1d07decdb4916c89ac5b063b036a9baff8105b7806ac8d27c5eb81ad69699e2b16bbc07553bd5606dd01da5589b17003ff16336add677c38b6031d8785b2b77f559de92aaeb6dd121c5a171e3685d56d6a3689bf038ea4cdef2c473ea74788996aa1cbaa2c223fbac3513db5ca0d39b5d8e7a05ea988085a378380c51bfb54e16732dc2ad71105eb47a2b875f0ece6873bc23151e3f80b68d9be0ec52a8139a1e5f689545caa1a16a33756eeb19344af35e1cd16fd6cd68e8de7637833eda2566d1905c79c74f)))
(br 85
(pk 6 23 0x2cd55ab4465ad4390e53a1e3d8e6277b3ccb4fc46c7efcfb0d1fc046fd6e1ff747b06a1ce6023149df166bad72abc5d7a1df6cf574f1311ec0414050937e29be8c93e3)
(br 76
(pk 9 24 0xf1a7cfed10d87f0e80e128ebfedbe40ea1c7ff99f3c67fdf37488f33f555619fb05f23f7a1ed4b50fa4b6b28fbf1aba652c887563caaef1f6df36743b44ef479cb094363ffce08b51d397260eb2c1168b1ea8fe92b50ade47f8f43989bf688e49ffb5a9f7be1caa9dfe4abf7b343f9f6df1fcca7786f9e393463d2692221bf11a2430d988286b77cdb21ee9bace9bba081fd95e6ec39f7bf5a9de8f76c39668f86ff8f28f7dfba3d1c965a2862f7eb4af43838f2451a5799405193fc4df74fe1bf5b9fc0e593bd6ac779688142e1eaf79db43396875b1bf6d43438fe624381d960551e23abf2bcbed15a9de5b5b964cb1a844323b4dc2ed6bc89e52a3c2e36de639f7c39db439208b3a5963eeb69e465e5b5a218f524ed2615b78320a58d7eab47bb65797cf36a2bf46a8b)
(pk 8 29 0x7795a7d2474a28e9de23be3f96eeb1b8975e6246232227bac23bf6a1de7a9fbcb453eeb236fb6c3877ef8b9be8ad666f576f18151a650c9af2dc7fa4859beb7ae3b98f11774ebd9ed94fd142f95ac71d3ba877899571b5ad1618649a8341d562f8f84a8c7a8d19e0e170ca358e3fba43e65161cbc69facb689ef4b301ee90bb5a870aa306a344e8f4761f456bc433fc10f74d63fd0e1561bbf839675a8fa85c87792c41f580e150d1d8f51b3e0ff0244a0e75fb4ca3ea78c9d01cf4070d27fd68ddf0066bdad43835a29fa339468f417ec194584a6bc1a2df7c3e3fcb29fa37ed1e3f8148a928d47cfa4dbf2bccb196eff2c071fd9ef26791329defb1dfbeeb01c653e360e41c635d)))))
(br 166
(br 81
(br 102
(pk 8 25 0x55e1651c95eaecde8d0ab091a7c76066b2b15e3fb08a21baad4c6d1e397b6f711c65af8cb3b53b50585e02390685cbe623b21aac8dae9f829ee032f532f83965a180a8d3f06aad868f4fef41cb2c9f81c149d2e2ddbd028ad6a3913a84b49f1cb746261a7d3fb52bc2cdd3d30cac7ab7d0c61f6cb4b55916c14038595ecb614f965db6f938f85129e045a34a183fab79a341a6245e6f9322bdbcab5f4ba7ce91f1ce8892dd6f56af7688545e510d40d855107c340702431387e509423e50932ab0d4072f17c4cad40c3ea73f051af166adc3fb00f8e658241b05119c8ab458d1c7ecf0de36af13873e5ae2d13)
(br 99
(pk 8 24 0x6d2f06a887c7f86d4e5b8599fb5e0ffea4fb7f3af538e40e3f07e34f302799e9b41fb56f52e961fd5e0d29a591eaac4a1de3f2dc7f8c5af5386c6581ce45859c30179aadcc79e181c7a164d469996f64b4f87d4f1d3dc4730b6a48b84f531c9781ce623df4beb93f5087d4e164fc6dae070515efb368490f77bdc1da67b894dedb648e7dfc17db6f9db2b29cb856a6041ce3426d4ec1d39769ac5e92a661a71c86a2ad1f015f613f70f5718667ee7cb73efccd157868d780c0a1b9f84fc747f2fa5c0d2de6f7d5a748235558723e071321293fa70e45bc8ef9f05abc1bfb43)
(br 105
(pk 6 21 0x9b5479187b25423fdba5aadbcdb38d78d87b3ea79baf3df679e68f02912860146eba5747a1bd114d569694f5c1b13)
(pk 9 35 0xa1233f1346ae8ec8953cd1c508badc01460e09868cb241a389b640e7fbbf62ad328b05805194118e5babbf60289934fbf2d9a9fe13f13fb6196d6711a984c76179e03d39e59c84fd0db21d06efb13464d1ca9c3916b508c15e6f75aad96a76c3014e3de83982ef524ebd9e26b5224b7539683aef18e651c81d9aa9dd2a790cb26ce2d9602c694f028d826390697c05eda9cef0d997a237a2db2df632d0c7f8ca0e5937aef165c65b9cc12c74fcf42dda9ccd6a6170ea3c7fbdc760775ed167942074d0da9c27d67d82ddb1d89ea111a7e17f623eb3ee9d2fc813ebc078eab1d87df6f2dd28d0d8f5a2aebca9f08f2ddb0fd25e585ee3fd1a1b218b07e7acf4fc225967263d0b7426eb47abc1b71d56ae2edbcd1a1b1c8111b996c239785b6d0f8ff2f5096e3b3985edd67a0bcf0722c3fc6c8d0c51f0cb52357845f63939a3c3a5bbddba77b0c8625f5f916aaf01eae8b48d3dc23ec587c3f1cb7a5b90c3663832db0d844cac5f6d31fb7ae037ec462eb56ed4c7f3bcebf088c879e9747badae923b1ca9c44b77961b9f04d6e314d935c76bba5d7874718ff4f87e1ba344d7659e43460f9686c7277996a7df))))
(br 91
(br 127
(pk 8 29 0x769faac0fac3f4b8ec4cbbf90c71a98245ec76c8868c171f2ae84d9f243dff2ce0f3e4fd398e3479f3d0760d537250f8be7c7a03da091ac82eaa650e8344e460a2c876473ffbc5b88625868bb41036d9424f83197dc7a232d5768a7f05d143f496d797586e3b13aa86a4940afbd4ed6048fef2065bb68bd8e050391eb9e42f0363d50fc2e05c3f656381c047663e74b27fe9c3ba6decfa848d2dc4ca99e8867d45b91be4b3f798e4b0ff3cc7d716359242e2c17451d02c1d97b019fe5901bcd0804d71a2845c14ff8fe8cf28a128140e3fcb21d53fea7baac34f297017ea17509ac066bc70fd1bf78caab7b8fe358745d3f3f6b91)
(br 155
(pk 7 23 0x30c4e6b72a7cec2c5127e0628a353e8b4da25f6f66191ca72455a5e9b9cb039cc9b99e4eef1ce3c0fab5fdeded145f55a6f63a23b084a8d1eb952cda22cfee4f86910efc2b6558e60ad66d9112da3)
(pk 9 27 0x587f238aed8343aa6f701e3fc9f2a6c8be49a24a12bdc3ef21232cef1dc682c1feb834868b848d1de720945264169fa702dafb4769f21bfeaf23459aa03c720a2987cf7da533b1cb02cf75e0fddefd4b6af25c88f52683076439f1d3df1c3f89a0c8c4542b887414a763a7cb42bc9db54e07db151a6921d4b19e4e160525978a7148784ed42508e825aebaf3093b64ca7bffc0e0b2da9b2c3b0ea9c4f75ed932cb72d0772f3e2dc5bc6abb4b8b54ce69f1dd5135de071028bd4e9f0ea99b73c764363988595b221cea21d61e74f4166e914dd3eeb17354451ccf95e620e97a1e7783b431e5611a4c8253759028b43f0305e7fef12ca60f9eb68464b65562e06cdc162a0b8f7fc23fb8f6716d955bdc087a863bc433bdff453d0ecb9ac1fe1a4592278ab51e2c072f29cb44e396d5a3e1165233bd2e4b9de8611eb0ecf866856ac2e1609feeece4b01b842f69ee866d0b855a4ed94e5e3e18ffc77cbabc22f973e113d36c961f029ac5abfa243cf716d522472ab4f919df3f)))
(br 192
(br 50
(pk 8 24 0x509c19bd8ec2613d374f75a8ad5e6d1a853a7960402d269b094b64d5ff2d4083154d25b578b9ccb7a0a617965b2c9ded10bb7ade3af57e38b09ee4a6903039992d9bc257deb88916a9e7e0318b64472e2439c829fb1cc34943e1d32c9717320b4d0b0ed40417f673732df2e30496e4940302c734b743e0e976f43a73257ad82edf9f8ada2eb46036bbec4e03370f4473f014c4340b8f858c5a22b010382ea2b93fe12872de1ab1c025b0506874c32bc3b9049287a612763815f66f16d440d694b8dfae9fc5)
(pk 9 29 0xabeeb2df799de0716bec9de5b5eb2d10a744e9724943a6902a5ed4e7fcac57b7b1d376f4583e1d038a20d4b02e0fe88b2ddd6decf8edae4626f02a1e972bc733ee4ac1a01e5923fe569ba9a7d6a6b76c2ed111d86970147628df1bdec28aa896ec72b3d3d5bd5b0252bc0a494b6d1162b461ea295e5b9f8cc8743d81067bb943a0d6983bb729f28e46289ac688b6fad40d4593bfeeb1a4b3249ffb9ee55e2e5abb6dd8309fbd01b7d4e2b490d42e1efbb0de66f4141672b52bd3f0f4c56c1af175abfe2c0a5b35a7ea88b60c3a698a0bb7a05f9786de0383c9b15e7fcb656062bf0cc3974dc1a1704e054e9b834efd10d1f667e34b44776856c70e88e171ee4b2e5af3990d56d078749b05abc57871e1a6e5c81bcb7589df75108ede6f8b7642d070ac0835a27b39a4b94911d512593e56972bf20d08b6c3d7))
(br 210
(pk 8 25 0xef3b273b63b2d46a9c9cb7638140e9609ce3c330b1c0ea7df3b6618767f14678b67fa081449c3626e7e4fe86a21d82f24583a9fad8c41d2b36e88b628810b7591886effba4ef328b4de89c58a761495d25b85b7b9e0fc88ede1fb037c21fcfc16de0b8280a6f6ac96aec895440ee94689c2737b0d9d1d996ed8751ad7c505bab41a82aa2451b1381cde123ec56a775e38c171cf4160b271135b1d427379a3d2ea8b7a6821a2b0e82d42273bdbd4baa9d98fd78c4de89e9c27033e4f84dcfd5125ecb622f31584e2dbd0ea337c2cae9dbad54621b7be8cf7617fc7a3fabb038d78b18aa938c24ee60b495bd72842c49a11d87a2d578416cb0baa8ef7fc2e075760945273ffae0b46af)
(pk 9 26 0x23450b3fe0ba683c54ef6c482f2f62bc7e8d1edd27b93326ae270714a751ae91208f6edb65d7ae24ac4b34e96dbb4913fb97b3baf3dd6e5fee65f35da98e39c5ce91456052f89cd5d1ad23326aef7d13b6f2ccc8b5424bd9bcd9c363955981bc7508289c06b71cf451b1ef076b56edca69067368d581d46f20476ce6e936e67a9384e6279cf96a66abc2c4ff3a6755e9f1ed5125ee29150ffb228e70f1b1bbee9f230b6d1de7639abc49629591c47366b928e35447b21e3fd71cd14718ac8d3e7794d8f5375154e977321e971ef5cbe4557ead0ac08e66bc7167a35f6de84a0266a2849842c89196316fc53cbcf1dbb5220e858cb8bbd16aa75ba1ff63d76bea6e8107861b41a9364fe65781a7c7926cb3f6399c84f3d862440f91342650daae38e61f83e7de3bbf96a443fed86acf030395e8cf226e3c6ffbb64494edacde58f43672c38e84b61b8c58e2ffdeb8372b6dd73283ccd37ced55f65a8100f7f1611b411fef56a26cb6efef67545870c2a690d9acb53b6f4eb2de382d6a6b171a49c3b5a8582c5fec722bdee83d37544471c9ac12069207ff8edd5af896b576c08f72e7bc5a3c4ecb119956a3fb0aba62d18a51)))))
(br 171
(br 91
(pk 9 33 0x4385ed7fa94db07345499bd427f1fe5c602f190d0ec72b3103a7e37d52c82b16b7068b2171a392a6a7fae31cfeca0feb3d615b2c65194c45b8b08227e3a3e6daff1650ec3ff75efbc1a9722058395e72c7fb6486f76fcb21895f84cb7585f54163e55654be885e1d170c7312b37e2d54b265bbcf24d3980e1d6d791fe025783a0c86f736bb39165cc53f759960eb5814891ca9934c4c168e1fa359ef1a7ea17b964021abfe6b226e8b8ff01c5807229fabb2dde367a35e42e596101c5d536bfeaf304cf16cb3690c4471b0c0d4e483a6d24c754cc447bfdd74a4387f8e9cb4b80b3d2471ae47de2c62ef328c3870b825144b1d3bdee029721e88fe31ea2c178d0e1888bcfb94f8a536f0fe45028d2c8294f79a7031da152dce6a1a643d4e7ff122e89de3792489c66d7ba490cb73bd4eb152888e3c316e8721ac40c74ac6c4d42e12c3ebfc2e39460a5ffeed905c862b36d374aaff0361227dec22cc27a65985dfbd)
(br 113
(pk 8 25 0x6155a159a98718d78e3c76b438c92d29bdeab435ecf0637038b234b5c71fe282d960b0effccf31c5bbc396ab64c55a6267f98edf9b3dba9b9cb32c45ff3bc72f2a749cfc7f1617576da875280a5c1ae94cd4272d820979188743f46bcfc60dc179e8703b04b70482e285ec1c7d342178f9867e0dc18719c8454d15961fe4c50e1c721cb77798fe3294c4f41b8d784af6737bdacc58442271bc43718bfe3e1c8686517b43962e3444824376096e93dfa5cedc56e81d18a7a336c5135a5e92f7033b69c43a7317ed1c808627fe72c4750b3a1d18bb6f51ad38f0c8a495ee2786d9d1ca34164dd30ca38da5ad1962bcb0d2663836e96e3135a8a6db6889128c3139469fc63bc6978425b20f8d3f6187071a1e43cce8fdd2511790f86145867b2388e8b18b5e6d97d7)
(br 155
(pk 6 12 0xea34fc14a1f7f19a4f5638b3088738c59102ce33d02891c732f4fce3b52d585b41815233709668c1471ad4b778dee3d77822b516065bb2cb5f3)
(br 71
(pk 8 28 0x618f65c87cb237bd140e45d68b9aa73de0d2e1f0bd82d64e65b95bac2bc73961b98fe30362cb3b2c2e30cac2cb8c2e6bd841b32b0d9d0e9642f632f258a1bbc609311845b1dde30c512c743e7fe4d2e77e885e07550e3d10fb5de6596d2e339824b7759def19c824aca2256178b2241c78695e2936cbae84160b3f9de44baf7e53494ef499eaff8184aebd4ec70486eae89d01312252eaed1a730c54209d114946bdbde2cdb1427967529cc4774c3060b778e916f311ffe10afa67780a35e339b2c17bf0756e0775c38078a1f01462442326872e4cb1caabcdbf78c2ce0a4db2077325786e72ccb189ccb7b0e8b8457217d5008461c6c6bc893a55e3fa362bc62cefb5)
(pk 8 21 0x128580bc417a08461c4f058ebac060a074182f0cbc95257b7141f07c2d182d12d9538eda3076fcb732dd6f1abc7325eef0594a1f95495c81acaf98c711161941dcf166210f0f313965ba2da9b65462d10fcade21f498e414a1eb3af196559630c5ad6a8c716ef08a8757ea7ca96e5643c987de451ff895d68258eb1398e4160a2adc243b796ef26da138c224ff8c628244ee13de840e5b8e4a6cb2d54a2e017beb5d6af10e2d2572360443fa31f456ca35e5d7a9d276b3f29e25e19bd240a060b7a8968a87ff8087f8ea4d6239758fe65d7)))))
(br 143
(pk 7 21 0x25b6a35f7b7e1a1f6c9650e0c5f7c7bbc27aec3150b29db012352c58f2f0bac12737bb782cac8f576866d6fc0e2b2187dfa99463141e8bbfe0d67bad15bf39adc8c3155063143e2ce2c9e06fea0bf5e18b94565f589121f0b1ea6e47c6bbc0bf96df8c7d9c15eb233b64e3fc199f2e3e5e7caecde9f07f14ef32d424631c1)
(br 197
(pk 8 31 0x2a9d7cadefb659dbb2d4e2f121a9ac6b1525b48ff03699b648b7f710fdbe4edffc5639bdc8f23a490ca7bffe46335adbd85cffed023ef0b4c4db8f679ac2dbd85db5de1ab4e4451ab11596e87a9dff691f125ea72f6c96fff89f65e154345b4f178e962a79cce31562e1d6f6efe73219d74c4524d6ff92435725f1de5f16e1984cb228c40a65c7813b4a6313d1b427ac8aa1f24f87a129b397196e3fc251bbf27d849c1f01c151862658b156dadf8485c2fec2f2fb6c927dbf189b60382bdc2e478b7eafb3b72466b5fde4dd1ef777849f2cbfece105b4364617cc7af453c4fdb08f43a1ed335997ff87)
(br 215
(pk 9 28 0x21c794fda21e1e2d37162c48b8c4176d1d05e6254f17552cedd80bb4db1e6d8a2b1398aca786154dcd2719566822c288bc71ac4971e2b23d0c1a4dc7c09df82c5efbc1aca0bb7baa496249bcb9bf4637e2e1b21b08ac5bd62c4357c1d21c3c1559c53ef6e6493129f167c19e2e87618e93e6dc787e96ef7b90f2ac5c69057b996239b61c620b86962be4390fa78e8b9532f0104fa7e183a560b80a5b9ece5f4ce6daf7159c6034bef7cf7deef3d1ab88f87069de53c7405f6174b10ec45e8d10cac79a797f0c1ce5d0f4f6fe0af7f5f88f238b4ea9ac57fcb0d260537a3456ab51c238ac53d3fc9c653d1a1885a9a377e7a0b491e8b42e1f86d56fb1f70e86219581271986179c71b3e30fcb0ed386e6f79252dc5e28e71b3529e860bdf9f67ff915a0510cac3f027975937c998647a18d896313db3de0b86fa7c39ab54712c4a2fe414bbdd622ac2b1da78bd4c2528f86029a21aacde5f8a30c5145334dca1e144e3158f87796f9e6521a1c310901378620a53d7405264779951e253edbf8a893ec860b75c7a9e4ffde559b8c41d4635912aaacff29ede558543afb6ed0f5926e049b875de2b29af85e1ab995)
(br 206
(pk 9 27 0x8a06915575838c47a73e53977d9db7fe3c561444f0b3b6b3cdc2f7dd893eca0bda8778b7eda719cccd31205589ea8f1a9b4dc27f6cb3a29ecf4f068b80738dbfc123dde5336abaf28f87452fbb637e5eed869b5eab1158e81a7ffd9ced9e8ad827781071c39dba6658ad9eafc1a97453bd370ee18d050f4df765c91f0e59d4f6f4db7d8142e9286059cd5da6c10390fbd2e45646c7bed6275f371ab9bfce8123dde1d29a3ddbda4b83a8f6d735897bd670bf14a71e8790f1d178457247fd868718bc3a59cbde6f0298943ddb4553d8647bbc8f0d5890f239b40a5c5c873774c4dac524ef06a1ca9372f9f66f69bb66d1d11871db5f0e86ac4daf673985444b9312a7944172f26f860229ec31d4b8e405de4dcac60efc453ec27962c56de8e6ef09953d3c6f45fee3c336994c8ea7b6bbf8a1930dde4f3f79b5bc2cef29c7927ee1d3726ed271aad)
(pk 8 26 0x31111a08bbb62addd59ea2f0e3a639550e427b4731668ab8a0d06fed24ffb530c4e375e5a3968d778ac72ffe2bb7fc368d2c85c45e21515a98e59ad6171f1a78e7867a8e8ab5c81bdb05ce303b7677a1e7a8adff39ef621a3decf6243bd9d7c47d58870f3bdb2f2c315bfe5f6fe5c683f67f84e05e2d595784ab311594d7dff22beddb2e50f1786c901c51eacdfc86276fcef59c6fd43f646c222629ab488f84472de5e82dec682cd2785123b64a79724279e9e41c7f87cca2705fecd06a8230ebe778b)))))))))))),
(br 151
(br 186
(br 137
(pk 7 28 0x13450496b3e73069bc0413a535a98a7e32d94737ae34e9708fa2dadf8e60e53d08b4b5771af9cdb0e166caafd873bbfd80bc64e78d42df81d3f4f92d548ade8c11f1947379c6258a3f8f7c6f235a8b70efb13a9835a3db)
(br 127
(pk 8 23 0x9f9b412971ec19ed89bcaa5aca94ed8302764093d17807db770ce363c948642d7a792f4363f344bd21e2c03db02769261d2f1a28e43f976dba067181af2cf2876b5562f0c859dd4f9c193f96e19eaa84652255632b8ab653ad7a6311509b3162915b1473f976c7a093589dd6aa0d0e315cb23f31a877f15dfde58bd2ad6a1c71a6eed81a5c572dcb5164a91678052e5b965427a4b938090ff7cb4c61ea5eaf8c4bed0241c32ed9dbd9a1ced83179b6287f4bb296e4b9117aeb6d43d590e8aed965bd3bb686c591afd42cb7df80433b22f838088ee56f52e074f179ac7aeda35bf4389d17c61fc34364ffd68d6fd0eaecb4d91178c1a9735d51addb6313)
(pk 9 24 0x156d017889b528ae161689b9c8cde6b05dab446f8ff14126f26fa246876f69a1e38c06eb68855e50f3c79d7a4ddbe4e017790f4e0c8343f6cedbbc8d5b792dc3d0701d65376782d9f136f49f95164ef4b97ced8cad45681c9c76d18b427bf17cae4b8d8261484c972d3296413f21b0acf82d133f8195e8b77cdfcfeb04cd6ef8b35af22f4ef439bd4fb60c89965bd6fe9cdaf26f22a1dbf2e4badcedeb4df3f9db2f2ff6f86cef2787f5b25c679ddc3daa3b81a8c726d69ca38c6325af6c5e871864a172c1ef94fe25384703b56fef487a63ba975a76f44b56e97fca287f76c469f75da8b62f6d6485ef48d836d6f5e76c3406f5ef8dd6c86e7cb20d89f8c04f8c27bd2d4df231efb6921b11e89c726064f53f15ca66828bbd9f3b6029272c65f2c8f6453adcdc5f6ed50f6bb1e3aabd16c5b876f432262c43d2ac471a0f6894fb6588daff0cd591)))
(br 180
(pk 9 26 0x4fa1d9eda14ef9ae9ad42d55520257a595515c3f66a6fe554d416446df1d481214a6ad37e7ec2d790f70e3d3285ad5e2738f02444dfc7be68dd25b4df5b7d55fa162269736e218e1f898ce1b9a31a2f4888b4a2f790abafdf690344424a61547a49ac1e8415fe16d357f608e8b7ad4f2eb2f51e222f6ac4f94648ad5ac3845f633528b451a4b04b4bf5ab82b7ada26ae34b659e998b49293c5bf7783d8b7d8518ab12c5352c6d4221292f107db12caedfb1c528aa131a1c8dcedf53ed83447492aed54952d1ab734d9548490e47cc048bdabed9fbcd0b12e481c41842fd2b48bb48a4b34426c47f90efb13ad51acd5149699b9a92ab6d2b915dc8286c035aa37b62d0d84d56f22234a488fa20ffce098b258773ca5f10aa9adbab8af5be3d0487b6bf65ab47f416d11ceadf74c0655fdd49f6239bed2a97e978c82f49f32963dbe39917fcab0249a89e7df629ed9f6ab346ab7c5956dfa88fb2124f9a3da6d4c955f2b427258c8aaf3132da6ea609237594afb22b88d4eb6ffe9566ff52b9)
(br 166
(pk 6 26 0x375a8ae1373aa59a86a5e46de88e0d57e3397c4ed129c1e06cdd7116825ef8d76a1a97b9447534dd7141e2719d5fa5cbe2d6882887e8fd86d1eab)
(br 210
(pk 8 31 0x15f979dde345358e7db14a47a29f8243517b49dbdd1ec691c6774dfac471ac6c23bd4b9dbda1dfdb213c60ca25ef453998ceb9f79889bf9d6db23c8e76cad1e48ae2da5ef3c70f0dc47091b6b7468be6da310844db37f468a3b26cbb7ff03179ab914eb577b68d79b6507ae22f4a8be3725e882a92de6cada5c36528a51b2223a5d07a7ea8bd5c962596cdb6f9ec5e35a3799e69bb781b13fb76c5f1bfcbb9ae492f33446d078bdd605108441bc679fb38e1c064519f14ab22aa0569791adbd7ff6c772bfc42ee3afb7f68787aa576ee20aa1c8e313079ff38c8ad14ba544778cbce68deb4099ade5fa2744e46696d41f0ed6bcc5ffb03a9)
(br 192
(pk 7 19 0x112d9defd52cd2f102b9a777db4436c0f7634441a066fadb49ad6f2a27b359276bec6fd139a1ee1ed7b61eda24758a5ca6395a3261e63b99254a17db236ea6e04e1f7a75b58847f1dc9bc3cb9a2167ecba3e7c9723f446ab921cb6a7a91cc12926f689bf0d6e854268f3c61c4b3dc5)
(br 116
(pk 4 11 0x230e5b87ac4d2d6bcb681bcc0dfb)
(br 76
(pk 8 25 0x53874a89b2f89da273f9bed5426c344571029be06b1971efc90371dbb35a6e9537cb5f6b539744ddb444efb0ddd695359a56b0e0dc0ddd43837a6b54b24d7a1ce1dfa274dc87955a98e7c0d49adfb60597c8d690a34d0fdb55eb45c9e6bfa747fcb6db0f4dcef6389b69b28e5eaaa3c0a220d1b06c2e699adee59ab9a5eb68eebf266969d3ee6e38ccdb10bea051fd2e22b14a9cd1b0605f6c352f53f2f933a60d17a0d8b38ccd52eda1bfb21f1a43d2cfd0de9d08d8971f9)
(pk 9 27 0x1129fdb7a77afa4cb62d21f645ccb9abb3c4d46c1b38c27da0b3cd2a5e9648a7c8705553bf440f62f7db4f8bfe4b9799de771127eac361a0b52d3e1b27f45514b833a4af8f68f0d8e3fb21f079715e90f6fd1e156ecb3a6e37e9fd69452af577fc4551258f693db12f6805df21fa2b60a34c7b41e8f72b6a48d79c26caa76ddc0a9a8ff1fc366ae970602957d645dfbf542928f3b6442c1b778bf540b87fb135064e8b643d7206a97bfa297a1de1a73edbdc99a076209897ca776b492851eb7d9264473b5ed8ee3712d72aa9a8c94220a35a96779a5cb5655f346b40c374b3bcd2e55abb92d634072e01a52069a9dcb6b7ab600e4d9aabf6edb5a6c7fbed56693ba6ad3a999dc9c634d886c5f035f7db1574cbf0e2d61c9c0d2fb99f6b23b6b92fb35b12ac354938c73113b61a49d34beb5a7457f0e16e1c356b5cd729c6da0d1b8795652ffdcad6a4db5620d6ae0d2461ddb22f394c265b9945ed6a22efcf81abd21fadbd3bc357d9dbd68b99755d13d))))))))
(br 116
(br 137
(pk 9 32 0x16cda960deac4d8247aaacf6a749a1e9502f2a01fda590f3b23497bede9261c8d0de890f5b1a4be9e38939ab153c25b447609fb96d2eb70ab6dd5dad57412875a92e8d3bf9cec59aa7d5d069ea139fc139fc8e2fa1c8b7c176d463d4bcaafb110db7c8d0f6be3c304ea69bb6925048e6232f49a7cc63b5a8b4361559f1986b64dc5ae7232feb5a7413803c9c4d0f1e8ff1d8265be36b4e59ee3709e94b6156fb449fded3c46f70d43897ff1d29e1baab6a66025f178fe46626b409af8be5713a7e9e022f318fc0625c6ac7c4234bed138ae9f1d78ddb57c7f94fc64fe410d9373384765262fb6d38be5f517f0c2fd1558a5f1a4da22dc4c3617d76a9e311fe2b86e462363569b995f6f1588270f298b89d04c079676b9c633d4cc6baec5f22533b0109e5c4754da02aa97e64628f53cda61d5a9c6c0c3dbec47b61da2232f952d9bef117c37f7ff05c5313f13596dbeff888a7877a78e1d1e6cbfff60bbfe312adcd19f6bfdff5927cece47371cc8c373fc6f73c65f1ed1d43)
(br 127
(br 174
(pk 8 30 0x17a7e3aab0c4e593196ea82f57328ec256cd370713c678ce71705fff2a1287121278c6e63a33c742639d86704b0d8ec76221ef182437b12b4592d6f86943dad7fc5cbcff9b66e7f98e79112f0bd19e69c2d1bef41fe739ee557a37f06332ab0dd0f538c986095e76b976cccaff8acc1667fc8aac04e75e9b5a4b775e3b16d8b7d421bbc63605c8a3cccbfeab43c05a2da2df090f0d438d1d7a319d865332b84e190b5641b1336c8c276567b6658a3d8c636b04c89b46fe691726ac331b7a195f1e5a4d9878c65730c88647f8363b4d4f615c32d929c8b08711626bc74386c27ff057135e99ec7df1f83206939ea4b4394f08bd22df06427ff07f8bf917a8d4209b18ece5322d6099cb0dcc6a123f671d)
(br 158
(pk 7 18 0x26270e0ff5ab50685ca7190bc97b521f4f013b1e28f1fd6a5f87d59887fe95a21ff49b10ffd72c79676b55921eddab0ed9e0d6c9cb2f8842ee57e8e96aabb13c4dd023fb641aa76b56a512490f7eb5a0d58c682744ab438087e21538343bff)
(br 166
(pk 8 19 0xf657cd45a611b82e267bf385709b8dc30ef69436a462ce89799affcbd03b87dfc3b0b938f62153e5399fd23036f4d672ed5abfe83f1d2a612c888b427e7098bcaadc5a83c2bc697a6b6d05f5137256d2f1f50ee183b87826e71baacbe23fea7382e4e0de857192a1ba34570984ef3e3826c36d474f1bbb42f3b0eeac2fc7267ff031fec633d3e6e2bca97caff74ab14e97a2411faddaff1c33fea062f3f56397d4fd45e2bb44e256a0ce7bcd48d1fbfe047286e2383b427eaf2ab7b913c5c176d4927237afa783f1bfc684cd6a1030277f0d30c048d07b0242a7c70fc9628ef55a89c0d42cd1b)
(pk 8 26 0x3cb9a1eeb4d18d5587afea98853749334510fd6a0696a71ea46950da5cf19fccd2cbbf9ad6bb443e9e21e1ef2b54b334513b1e69ed36cd5dfc96d1b114fda5e63ac45f51fd9eab16b7c3f0ec494963b1767aadea392bd66e129fa3667ac82fad03a97e3ca6d1786833d8956215f43b5a4ad3dff17b443f2c5a409faab3ced5e91a559124aaec128704c8dfa3b5b9b40f1e823591377f6b50e9fec92e221fc4d3f1d99684130d8f5b5cb5525d0e4954d370b82e029b8372fe5825ade739c9285f3ca789ccdb57e8f62797db5ced166a3891387ed68bc1a576cd3f5091e13f4b2bd6f95da347f35a5724a091797a465b86018edb5647ade8be067aa9c4c7f8247ae3bfe53809ea650ffb23b6f89e3d6cc5f5bb7b4f63))))
(br 117
(pk 8 29 0xff8e5132f4e65b55a096b4b71598fe6ee18f235c694d72264b218951343c9629989e91f1a02e53d8ddb6775eee50ab5aab53cd659cc6efe3a615b2f4878b6863dff8be1cca1f89b9cbe2f0e9b3a853329c2435e1950bcfe0cb18ff46813ebc25108ff4aa6ecf29e674695c179ff64ebccab70756c92bd0a9efff1ea439306326c2b90b1a78990ca7e109bff876af446cc6cf15cbcbc6178f4ae8d18d7fbc56e3c6b7ff9ee04bdb5063561f81ad45e8c8797da2a62112c7432bfc49ab8d618262a0b8745fa729f566517c542fbfdef84439d79ae9b0c5f17134b30a80f32bdcc6a172c55c7895135f46cdc951fe03db28c5cb0ed77a6cc621fb747f994310fc6ce59b3f706e9c4e80787fa14fb0fc66cd7a2dc5050dbddf)
(br 157
(pk 8 24 0x6d722b8b2374d269661b82cc933fa66f1abb1574f8d11aaec4e544689e795617010fc2dd9806855dfe89f3115de35f3f426ef172c658815c6c7e4fa4c2df197d50dfa8744fe88ba541c4f19731a998a5434f98dca0278cbd2aafc341d6887ebf547fd725f576036a53b64d1dfa0c50f445e5f5abc68750f91eacf05c04696143a655a1dfa55b6bdc5117874b2f51650cf10e210f47c8fe1a6c5562f022668aff38135561558ba34def73b758e63537b8374303491bbab4957ec72181a84621f811ec642e67d6a956d0dc33bd)
(br 167
(pk 9 27 0x1904c7429d0bf4b77db2ff9beca50c98654e261d05fc6436cccadf49a6e2d33e7fe5819debc66568a86ba1a38ba6eff9de67efb443255a2b55d32d506c9c19639de7f824e1899e9cce586e9bbfe3fd8e650130be104f0d376cf7ad939b473d272a61b506529ffab76b47fb1c971d83dc3b57eb4d9cb32e12aad5cd5886e5e34709ecd9f1a274cc86a12b8570644cfe16d4c57098747b4a82e4f19016b50e288d155b5a4d8f6dd4ddb50f536f8bf0c193b346c4df4313f387f0ff2e37f6911c3a655a9cf623fc4eb1c7b49a94b6f1869f2c0dba970e82ed1ce6dab5b54aec9c86a1592841afd4262bac52a020ee89882edf5f0133bc2655085a628706fbe3fc7f5a8198d1db1cb2a113b7ab51895c7e0778bbfefde713396cf4fc7fb66288bd8e3f97c861fad54af189cd9b44c5bd50f9)
(pk 8 20 0x3f46fae4623fd337a918761a46b18d2a78c833866fb0cb7f1b455f8ca9a7d86e74fd624aae5dfc36464e3d4963d4ab0b9da225aceb457fbea79ec5caf9a26898f904dcaa11bb3b5b83662460d13b69a3e4f3863fcc35f035253ceb4c7e2231d876ef4f8ff50bc6df2f89dad7949ef472519c6cd1c7d4a11bbcbd9bfece189fe3d5bfe33b39e32706ee7999e346138c863e424be25e81a4c3778cece778cef2cc65b8665406fe3bee58c6c23b4fa85bfbd43))))))
(br 101
(br 176
(br 143
(pk 7 19 0x8e26f1647298b89e14b6c914c5fac5bbacb40bed9c629fad4ceb0ba9eff81038c802dbdb478657a028f58be2095d78416c5029fced85c17565e919de21c33dcef4dc4287875b2b10669e0b85b08fef516c6ec31b137172f50c3bc5c7f7fd258556dfb664345539390e43c50139a6e976b48c32433ac5d1e279f01405f7178ae28a4dbf58b0d3e4331)
(br 161
(pk 6 20 0x5f0852c1d359cd562d5c5fa5f7de1bad0e83c04323cc3a19d61700ed924fa715ba785d26ab75bf5862d267bdde6188b780e235d493f40b692464695f21f6c878f)
(br 206
(pk 8 22 0x45b43a17235890ff6535f10e0f10da41777b5a7d8a8d223b0c6f87014312b93a7cfb6b488446cfbeb0700927fe0589c389ec33f75ad98deb710f4e4e1b21fac6f70e2e2fa1c55d9c2b81c3f916fc876f09fd6b62483b69dea617228146a5adf50802174c5a92fd55a1e01d69ea5f0583676f0e98080bfa77c385e3243a2815625fda01432c47190f5b49110cbec5c7585d0dad2db483a22f37d9d9c225ed690cde7fc0965723d423abb566b88a2ffbb60de1eb134864b9213d0860a171aa845a2b9496e9b88aac74a1972c329cde9c051b0ffbf3ec0ab14dc578a119375e778357dc6815e28d67dff97)
(br 113
(pk 0 0 0x0)
(br 215
(pk 8 27 0x150d0e6311d2eafdbf5382526b88bd868d0e97ca785825b36ed1ea6970dc50c8450dd6ab6fe6b0e94f0c61f0e0b91c13270dc2cdeafc875f1bc5ffb17a3c2d4e270d8c447c94f9310ec4424de3418a35147f13f957e93535586c87862f86d0f21832439f2a29e4413eb15a1943c4e439f06d0e46094986ee69c61bc651aef27c056f2d0152a1b887b8de50f25d2a05191c48331a75c9bd9c1901fd419afc0cd5b352380a6bb13dd7c7bafa1d2e43109af0c8738c5f08465de57)
(pk 8 29 0x9706dedd3dbc32f6c88bd1a76c45ea38cae4b8e5bb38c80a034ccaf75081d373585c2b8abf5b7b676ea09a08479fd367fcdea387f5b920c938f5088c94e7d846cff85b0582f6ca78d95cef4b947045cbe691b848c9f682f566803db0dd622796cbea6668152e1b13857194bd94c27b796de2fd1382b8ccb89fa63f9d9da09181c88172b94e1dee5b28f25a380e0ae2ed680b78249a86c0bb78c969a0962d048ae4682a60a6825a1efe919a0bbcd9c058708f6cb927ead850c15e28587453d323e422052109ea78746f8f057a68f1329948692be797d5d89f8b85fa6523eb1d9cae9121c1ca67a7791e19e4f2865761ceb99864078080a2e53223d21f95ee160be1fb))))))
(br 127
(br 161
(pk 8 23 0x6e4b09e8602b16180db1c71b96875c44f746c9b5bdfba6e5ca13de17078e5372d6d7472e7e6cc6aacd61b89e878597c1c8db36cb0c2a72dadbfc00ffdca0eea6dba3760f35a6e6e5b3cf0b9ca338369738843070b9cb274075b70cc4ee8f619678dd9c45ddb6b484171d3c5c1050f1cb6b4df7b6184dc5d3f11f7b1a825cddca869fbb6c3ab26e09d5811b48f1d3735b65bf4fc0772c33e1af98fad22875db210ce5706e45fe57968f35a0f6cb5a21c7291718e30dd86065ef47a7e66b65570fd60c80e368776c2510c9e46770bb3cb4217fcb1066acc75f04f7611d1858dda5f9162be43ca38c10bffe61e4e22a0a88c1eb4216bfd)
(br 166
(pk 9 31 0x570bc97ebd5c47236b3255940e0b813cee82f3f24b7be9ea66d618a7fad69f8041d5714174fd4d868792a23a6e176b508b42409a1e2b8169e3d99a6fe0777f013f8da4ad58bbbf8a2a6976cd3f4b0ae4ae1932493d09f08266b43c960bd3221adb408fe0cd9638b2295fe391a5cf50276678ecd5865743c0c4dbb81a8aec3059abae97e97cb2f706ef703db2a1168573da781cdd7b82fb40818124b6577feb006a7885ee9bd7e05863893d44d8cecd77c3cb0c443a3da7b6626264d62828f41e977fd3f13a6d55f5a981dfa0653effa089f91c1fc8ed0497b6dc9ea83cdb349bf92d8e4d81db47b93a83db5fa07e523032e404bcc330c1cc33fb7cb3807f54c4f17a5c4db180c1bcdcf51ead65fe87d331b686912fb817972ce07259e9ee939a8572f29a333502638189cb2f705caea60566a1d13d370b359b6dbca0372b99c6b1b558db3d0106a2c8c712394362e96df0353dd0189ef01ae366a4672ffe43cf51b674bba9ea6d06487a95173df0c3385d4d86f24bdc46d9eba7740be38a52c6d86e071384a32f584e05e5871495095f43)
(pk 9 31 0x9587aa25f46887a62921c1b64366d837ab4b2531611a57a54f9f8372e2704cfe8d4b114045d4f3d456601df139650f2882e3cc7f0bcaa18487a31aa3d26ae46974dd0e145519546bb829430d87fc76f8c74fe545dff10915ea0ba6a43978be051be425c150de5bacbe2f4dd0e4d42ef309d8d5585b095cdd53cd2878f42c5e06a882fe6cd4d5dbe6335f6c8735b209a398dbb79b7c2d567729b863255a3a1a1d5fd34ccd20af4cfe6f85c2d627a2f4681a7f4e03c3db35343b7e62cdac2c8d495e66f7aac4d9e4df5a5f0f34f6cc3fb661226d6cfc17dae545a2155a992c878b92cfb7d6112b49f896870915ad69cb27fd64c82c12d97ebacbc791d0bbdd56b16e824e33bfb5a7a6311e127ef20db9692da5fdf0f26ed3ca9e61d565f1376cc67ab0b7c8c1d1fc8b7e2f43036448cebd698cbe3fb7c4e2f010602d5db6666f917829a79dc9eaab534301e63168d48c0d8355abf1413d4054dca239e65d64972b48d3d0f7b65f7723433cabc97d3f8a13b66ed87fa6f2d371c6afd2e065f0b9e5b3338be3f8f5b37985a662dc5998dc944bb66dd31a34feed89ddc5f452209e8b1a4b75acbdd5b095f0cb9)))
(br 113
(br 161
(pk 7 17 0x6199c58a909ff72cef0cf9e5c62dc6e45c232632c1e1176c2ecf468642e481549164e8b77feba0b2d16d9e6e97c8854e51619077fe0e93cc3920283cfe21fcb3c13b45b468acc4ca48b6f2ee83db4f2d891dc2477ae8b6193d0282ddb03faeb)
(br 188
(pk 8 24 0x15d83af778ad8dd4f75e276b4fe3d40886b729e6602849517706ca21ea364b4cc4f41ef3169351442e23abf4e30f24ec4bee68e30efa88718de194cff81618a2014b1c49718845adbdb1ff16c27372a48b7fd10aac3a2d36cb95dafb0e2826e9a5d0f4ddff30915b55fe398e073c718c7d785e3a13a4f22f5924042404886db1bec87b38871989148e1ea716d76c47a70270c025c643179494cf51b19)
(br 80
(pk 8 22 0xa41d2dc58b40a175c45b194317a12f9ca968714511ea472e43236a1eed30fe4b1bb5f1fcb6eda1b7f0d2b61904bac05922dc5d331a5d7e4472f0142efd4ef7fc3b2e10c71bb7b4ec219726dbb697ad1db0745c0a96d681d4b05f6c5e975b25cb7028b7c5634f1b7c4323d4ecef75f504aa23896b5266ce33c684e4308e4b367ee87a2ef2cb914175ad9fa76067b683de58399e1d3fb5a06648ecbe1d558feff8325b43309416b69e822dc2da602cba361c0e98e324d8ce682193f9674389d75913b61b53fdcda50d31397cb946f999e0b1b398fe0df98ad0c90c38e6676fdcbe974511c3)
(pk 8 31 0x10d3e931dd21be3a4adf84ad90b21c1ca11b064741c45216c669c8bb8c0de28482cc7c277ac7cb6b52c0dfa5dd26615b8b7ee0dc2db2276b5265c9261b9856d62979e5300bbe6625832e94ccd9c165c13d3f33b615fadd3c3622adf8ac55683ce53b43b5a4502f34b05f4d0e971080bb6b98d1100a99aba9e1d13dca8a5f0d8bd0f00e2cca755b65bf3181dfad9b353af2216d6a9a5833078657e85a5aff93089ea4297ff8e638d15ad57e772345b96a2f6c050f2fa485a6297110ce18da53c65fab62d58a0f1d90c7ab68ec2da18efa4334ced92465bab13d40b5a2d896923176db3a6178723514367a8c44b778670c4741))))
(br 183
(pk 9 28 0xd9ed86263a6468d0c5cdd6144e5fb9ff22335ac5e08e311df31e696429707626c25d5d6e26aed8433c69efd6632d81d3f118a0844c2ded90c58eb15a78213d879db462addde582a574b8851a22eb99984c267396e523952982a09d372dd5dad1b0ed1a165f259bcedc56135877f405f6e98431a532d2f78bc4f2372b0badfa7180d89badee2f6fcde494c6f2e9bccc44cddc9a9ccbe9521a986a0b57a5d84424b77e18171aabb1dd0f00a585d2e7a537a8194f0c979f8ae3d4971a7b81d5e18f0d330b9169e025f18b654e9fa54676f0ee367192e8bd605a1a3da53c5f7743cdb861b05c7746864791127b6960aeb461f6ce330c84b647f5af43bd4e5c05ca5f2ddff1de7cda8d1d358ef46b0abb14496a77fc0a2e61f98e31ddfaaec9638d4e956145ed9724e7b85467cf753137724a15683864987987d64f917fc13237dc7672cc6a1da112b8b746578ee2c212f81db366a4376d7a19db38f0363b6391fb34fcce8d0b8a6d3bc9c1b2da5f9)
(br 171
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 165
(pk 5 19 0x2776e2bdc8f0c5f230e97b389bb29d0ae5ec3c71b1cb456bfe09776cd2a1b972f205)
(pk 9 29 0x1fc5c1665793f4c2bcbbcb479d2033fb7ef2f68511b9d22dfad3f2bc2dbf2f48c376cd64314fcaf2f5151e3fe7855951da9c4d29f771dc74261ba1a4bb65e9d9516d039181f98c3edc681ba6132bc57734ae99c0e9ba2828bd4b96e77a342c3ad9bf47f6fd86963bb0cda0a04b92bf3b602692ce24b11c5c0c3a05dde5e5cbdc64512370cb711a7611d6ffa1dc57538776f588ddbbb4f8daee0b4c3abe511c3a3216adc1977b766d6b06405dbfa1689fee5cd312d154e4f8b717259ad3f53e1973e20b876daf72f864af46898ae9fa9fc81dd319099dfb320f1df0ca88efc3a617539732e05c9e1b679b60cd3c6228bc442d996e9f79ff95d84757e328a7f06519c2d2ba7dd6324a8d98fdb36fe9db6b65bf0378b76fd7fc1c4b292f71317ac4f52e6bf1af0d2e0cadc733f86ccab779bfbf5ff258caa35f86d14af4f8fe2f589ea5cc69b40be634f2bc81272340bc64ec19652f9ea03c16605d1a7a8bebf020ca1827d65772e6390d173c433fbccb727013c6629394417576eb67a5c36d66576768f79ba4b74f859e9146e2300b93c64360a02f88fe5bbcc9d1e170f06d3f865ce1)))))))))
(br 91
(br 166
(br 127
(pk 8 30 0x1b32a279b434b911d42157296755bdd4c2e1681efd638767a1fc041f582cf59fde42e4e09cb5b6285d67f1ea296ec765234521763a306ed981b58d98b765370b88ef2c76c735e822cd52a8ab49e7e678b7468fe01728cf86652b92c25186570381efd01f64078e6887f4be92a86f3f194f58c437599aefef2c471daac2eaac70abfe8abd30ccd42df0c55a5effb448ef2fc98c8668e365ffe92f4d6a6afc09b37b9e45dff689b663fd0c39fb3521b6bdfc938355c9e40e139ed87548d24ac87e77e51cb50e38b067dd3d50f7eaed85524ca2f17a9635ecc0776c5e0c3a0aea62f0ea18be96d9f901a7ff75082aa6ffb7a2c5595c7aa143cf504858745e4b23170080ebd574c68d55bdcfd4180cbc7b8e53cc60d24a160eadd8e032f9f91)
(br 186
(pk 7 23 0x6b126bf7593b948c577715eb23ea46c55748dd21b03a7ef26f6824fc8b95a3914ee2f7937b41115756729eeb53de152cee5179cd24de3511b9613bac1aaae95081c7a9f95ed047d4de5a0b5de53eb53cb69f8fe631df1aa118b095e16aaf76826f2797a97)
(br 122
(pk 5 14 0x3be4abf9f0095c9c77ace0b91a9c0e925a49063f858c4b6d04bd11)
(br 157
(pk 6 25 0x53c36571440efd7b8f49f57f6d4f5c4517eb68bc15c179a1fd5edd8c5e469aa6b2acfabf2aae4ef7b3811a50cbd6f477cbaff49)
(br 124
(pk 7 25 0x234fc376da5ea6a12336c07ef7083b371ac0a7c46c677aa8c4022c2499c09105e456c764b2f55818b5fa779940785b640ea14f9725f39a6e5b233d83b66a9f86af2caf032f2d93c53d1447441abfddfdeecd43f0e89b13dba06668f63b2d8d85e972fb740d9a98ddfccd39a48f6179d96d6706d7303a2278eccd1eebf)
(pk 9 27 0x61aaeb2a9ca5c80e101ec70d00f632dc8c2cf5994c68d237eaae29de3106c591486977fd5d46972033e21eabc22d0b52550baf6ca9cc6778c43f97a014b7b39ac882e02d597a75fb9de312ac2e469e1145166c85e055974888367795e313180fc22f7675416ab04fa78bc522d1fde58bcfbf44601f7110a4b92f0725c59230529e84c6314faa88c881c8aaf010dc2cbd3bd0f440d552e4f72ad4f88e33918245c373f02c86dc61b11cb92786e8d6789b57e2d7b81bf46b3b05dee3b6cd38a9e23cfdd202d081c4474171d62e0bd55303e8aff7fc0bd500915ffee347df353dcf722ece3d845ff26c5797938ace08fb86914b476114bc5c1af72788c9b9ac5ea7a23da194405c5bac177b91d113f15ee22862189c3416d11d059df92d9ca76934c2afd036d5597c4e111628a712dde40e03cca21cf9cd372d9721b84519dfbd))))))
(br 161
(br 127
(pk 8 32 0xa79b85ffbabeaec8886362c847c7dfc19c1c42069fe380f1433d58ec438721d9add8440391c31d90f662550c6e53d0e719b321d861d7ebbf8ec861721f67cb747a5b9658e2c3c4b47220bae31d83407b63c4b95ff2e319d5d347012dddfdfa3faad06bac12dd5fe156b660a9d9b848550fb2f2c2c8b6839db9f8f49ef3b68daec375741de37e89e154abcb15c7d5accdef0090fe5ff1fc4f7eaad31e7e11f7e17374342186f5844f5b4f2071fdd668e3d6dd972c3478772b74b71fcb2339ff04a18358eaebb91406b745ed0c1421e28ae32ceff916d46bb69b8846de185c71b444f0a8861a3baa0843f397377e84aab6d46a7e27bfe150dc1a66bb6f2c74385d15188730db62bfef2fcb1c7f048141a46eb03ceb06a28f4b70bb1c0aefeaa72d94a79550db23b43a28e31fcee092d)
(pk 8 22 0xb4153f5765ba346cb2010142bcfa34b48fcfaa21f1fe407466f3ac37109cb3294757e7797cc6ed9bf31b642a3146ee1651a7e28422c0775913b88847f2578ce49d98e32d85c7aab058a83a77468f471aacc617fb4add97c3ea0d462cf6c43778f23a23570c9276cdbff8a7ab43cc4ed8b37bac33f93febe759df6884772d084772d4616bb6668a95e1178ddb38c462d111ee182e2d77c384472fb66f1091f9e4797cb754238b08e362d29e874b036ed88e2dd73881a8608e46ba575620a5580bb5ff0685c08042c6e7fc6730eacde9c404af13dbf1fc8f436edb4ffaf86eae8b6291eef1bdd68749a3444b6cf0141de5fadfa3d1))
(br 176
(br 143
(pk 7 22 0x14f16174b8083537168e73eff91e3b550e093185ec38a6d47aaa9aad3eed91eede13a61e39fb88471f5859530ff1e03fadb28d0b3f52b86e0d31e7886218bb6884c61d0b1fc96ef13f151eeda4d5d3bc37a105ce68aff8fe4e4546553105c4b45049fcab6d0681fb6163105)
(br 206
(pk 8 33 0xc637e31f6c8e6f51c51bfcde582b82c6915d79e05c149c17b78b014c43acf7b6de89e54450b871bf0d7c63fb3cb05fdf924dd21fa9c574abfe878e33afb68718863e68d4941c78762235bd56b11c616f12f8dc1791d6297015ea4b85d875604f374acbd85c3f13d159e161b90ff643f958835db43a75d8789ef35166afcb77db4d989145bf0dc6d43f28d588f5db7e8548b564de7c170d10bfe6f0e97c71b49d21d788bdfa90d1a14fdae455ae4c6289cd620701ab92f0110b69e6f5348ae0d82bcbb6c330d7ea81a11dd218c3a84e69b85c2aa621edbcb7a7357c1eafe188de4e30131a935c924b67f3fe3f83411f0c0a879734de6b11b21cedffd860201ab2330ec43f8b8340ba7bd127ff2febcab119734d0c1c7568776dff53c74883116ef)
(br 215
(pk 8 25 0x93151e6ae1179690e99a8357c875f0ebdd0f86da8f4e2ece0e97ec4928738c7a9208368a3714f87e68b18d15fd9c5f21dbd54719690e177348711ca7ca85f0c8423925ea38cbcf21fcbf4f973dd1eaa5291168f4c428ef517c71f34140abd408cd4e30bf9a5b879f61622b10fc5e055092e228f5886e02463fa6edfcd2617a8b45096d28879b9230bf64b3aa88aace603d376185cf50b5923c467c1be9b2c4ae53dac47915bff4ac44f0dd54db4f3a7f469ab624e525c5f0f0d433086d9e2d166a994c631468583ade47cf94c1aeb920b7dd093fe41b4952bec7f2c90c5e297924ec97c591ec99110ae4f2ef)
(br 184
(pk 5 20 0x3ca7dee166f028a44c82edfd261ba549f5f1deb62b4af4f06aa09e6941d51cb9)
(br 197
(pk 7 23 0x3ac472e537110a93fb31a69b767ba1eac53c0d508e0d1a408293638cd6b8bddfa696f69f1fc1a537a85c5e55e19ee08fa08b0b9ae1c4dead550c87eb0d1da76c929aad180a18c386e028bf9a5c92754f3df9db2ba7c3a490ec5618c49d7db0d2d154365aef21cb969b795f)
(br 98
(pk 9 22 0x3f8045c8d0683f86faf7a8dfc864f669b54c5e23b584557c92afd43769d49fb39e45a43b13d9d566b43da6d621bd7e559ecf0efd5558bc90f0c01edffc0461fca4dd6b102b3c3f57e690d847d37b725b38c49f6e1cd6279a4bdfb72115b86e35c52a85b79561a11f2fd6d3b7ff30cfe7dac50dd9c6fec32296af82ada0d11ccafb35914fe61f936e50e71bf4a7ffc6f61af8fb223fb0c044ef26dcc3bad3f9a8bf56483f0fe0a58b58e246bcd4370fe05faa34fd6290fff1bf9797cf386539bcbc7d5f6da6c0d767358fe4358bd9c15924bc3c87ed2dbf43fffced99bdb72cf5491ebb55d7b39f63729e43f278d58f587bfe10ec7f4432ae2cbb4827a1bd9cb46f11c052e733b7ece2d156467cd70e09e4766a9b9adecef24316a5f0c9c446f90291c361fa4c5aafcd21b9c64908c39170cc3e68ff86cb86ebfa08cff7219947f31a844e16ef)
(pk 8 28 0x15d3989ed363d08f6c5311c2aed9158bfef677eb7e115393b727583926a91bb6b88bd627a87e5f2229f4c513db8dfa1b3bc9576ea8e31fdbf95693bd1ad24cd0e31708d576d4eb90b9a68f4ab65ff03aa9dedfbf48e344790c8aaf92ac228a46e53d45ecd7e8e8d1c9caa4dc4a3cb2324ef2dc592453c2b2f568f7fdbd14a2b7e070b23f32ac588ebaf49576d9d044f039376f63cbe3f8b738dff11a7bdb12e44dfc2e071fc4f7fc07a4a87cb3bc7ea44c5fa1efb3847c8a5bf2372cd04128d79968df5574b9d04e6bb604b70096956022d8a2f796f)))))))
(pk 8 30 0x10f08866123bd014c46f466f46e778dfe3552982c8a94a7e6438aef32dc2e6b1ac8bf4ca02778fed1c68eb2a136bdc845c83a477a36618894263db21d4c07a84b2cf588bddb0b9672bc8c4f36752862dfe437a311fd9a870dcef5568e6721c528d8533d871c63f9894aef29830c7b66f790f14b8c9a9188f7a09669db2b9e46aee53111091abb451af0b3cb21722fe80f328ffd60af7b8240c0695b46cca4677b1ddfcc62f13deff86b53682aeb75a5e4b97fdbd994c657818620417fa27bc8c1d5322863fbb621bfc749dc7bdb2e40442fd6d398620af1b7a296e8d6f61c8ca6ef01ebfccacf791fc2ef375aab960718d88662d953347611dd14b9eb31d288e0687885fa3fc91dcfdf797))))
(br 169
(pk 5 15 0x4462528b2fbcb318b4ee39bd5fb683cefc32bdee50ec7)
(br 174
(pk 8 29 0x92fb0d844929b9ba34eda512fb687b0cef2dcbe0d36a6e765bf26ff626e963be9281a7a58969635d1be3faadbfb178cef7ea3c5b96963f6124a8379ffa6e927726feab3775a30fcfe836353c6e679779e4ef312c33f93f1e5f19fe463b419d3fe446a94a7a01d9fbe18a4cf8693724d2b6c49df35a7f2d37c447f63a89f6aa9f0191590463dff6d870c8eb0ff0f3b976cfbaa0ce64dfc86a0d20f191e5dff4a7ed1bb193b376acf2ef19e17bebe1187e52955e0b7d865269f3350f1143a3f4406989dde42d3bbfed19f0fe2cef0fff6193c8fed69647fa3caa17f64671)
(pk 9 24 0xe926482fb0298d2c0d3328e1fda2dd9e4dd4b2bcd6f2d5f8cd3b2aeb412063a3989646ac72dddb41d632ae1c8793861df5405fd1108fff6d47a1cde163bb49bff63bc24c328f6c38c3b8606d1496f69bb766913cdfd0f438144da5a3c482afd33d3a76cc61b1b8a885b8de4d87e251c1b944c3d3a25cab9451fc60943af9f6334a2afc4d8c8fb22fd077feda16d2db4ef49033f8371a9ff7d8b90f69346a896de137629997158af83a08e3b86797b4c3495ca22921c6c327c26c4225f33a1cdffc8b755574ef4f8f4e622630dd0e6f953c971878f3ecf22c0ef972cdfbfc72d7faa910a324d119d7faab6b79332d0742f0c7368a5f6c167e9b4a77c176e8dce692ae8b4deeb2f8ae7dd518b443b9c4df63478c85bcfa4cc6cf7e89217e4e5ef8abea7a3fc5a791babaef4f))))))),
(br 136
(br 127
(pk 9 32 0x96166b4f87a2dff536cf5ad60c527d56852c614f3a842cfd61e74e78534f09f371262f6c5ba94399fdf84b50aad0ca5c9d0ff7c16119f95255bf37d3f14ee30d3fd37c65b49f167ed28b8dd6780f31a842c72e549229bb7e0badc6a3b93f1423fa965ce2759e4b3076fd7a3f52919d9e63048ff359d08980e3d05d7ac21f94b1492172f45ada3d9505d6fe30a5be8a071fedfa5518526ff8c121f89a9fe2d4b86e192335e956ff641c89a993516bddb378cb2e913db44e96e46df9141c344e4a8dd1730a581cdfdff0bdbb6a56f8097a0de9e2f5124a8680783dcf7b59b71b7cb33fbf0c9ce36270fea8766f9e83bf129efb3d244bef9ea3d2c60f494d189c5c03ef92abe8f1568b911b6d686aaaebcb2264ee3fcb8c26272313ad90db28d5d62d60bb7e1a01e169d965b26d91889b73823d0b84e81c927a2ddf37db5670890e9ad0d29510f51e9629e7a2e951d9ac046446e70ff070641a235447fa16c55e8288c4e0509aa307e4e0c829fe1ff2a5e81afd4e41b16a7c4c1fef9d79e83742028dc9711caf8c1943c7892d8272d250f950646e0a14e9ea0145e66226ce7720bae4132b45c8d672e5524f5b12c7c60ba30169e9fe7a9)
(br 113
(br 122
(pk 7 18 0x6cdfa8787a725c86c396322989143d392e2407ba47f8f8728b3e2dbf40e172dc329b856af4585c9ff5a1fe538fd512cc56d285b9e94aab9c2e99ff7e89d19db59ee9010d92464241ccf85faa3067ff47db4928a40e162a6db3014b30f56e4e14a9933e7139d34a161ff4d828395e804f4624b5ad3d4220794cbd528d3fa7a91203cfe0713f8c3197)
(pk 9 34 0x78fb627fba630c47e447a5ea7dbf05db3ad3122727c241f9c83eddf73b6239e5f07ced2e26ed2870daa0bc5b49fa48b9acc8b940cb7fa89fadf91988ec17fcfdead1cc48e5addd374265eae59ff110b8f82e5a1ea921b11729bfcfc62a38d9d632e3d47affc467c9b87add17616cd2454effead1ef24bb9376599bbacc66f8d337f26edb14af1a626f5a23870c45a924c90f079ff55913c5fa9bcb9ace84a54df69fa7effdb56727c4f2dcbedac118efd2c7ffdc7f6d6fcdfc62a8ac53e09e2ea3d3ce508ffdbb0e768febd19f4cd6a9b97fe3487cb6dfa95ad6d9ff310c61cc27613ed374b4bd49edc50d9ddb25a85fa8f69ba9dbfa61743cbe15a1716d9117b623da3f917fe536fe45971cb5fb122a4a5c2fdcf70bd69db09290886f522999ec4cfd426d9ad29b099311ea3d6661fc32376b4a39e8d1ff51472addc65c69706ecf18d488c32a92706fb21b3a59ea506f4283c2ca38360452136328aa7bfe59d62d93a5ce2eed89c4ff71a33fe44966d90f9196713a2eb52c114b5e90f3ff9a92f61b19c2414161f8293f911949259c9d0b8bfb21b6787f4fc6eaa312bd06459e247520a9f3fc78dce463922df8a41617fd552b9))
(br 99
(pk 7 28 0xfd6e35c6639faa09bfe62367d9bb8a4651fe0a467e8b4511cb30141dbf27d4dff2ce8af71eaad37e55a961ef8c056faaae101747a6d55ff2ceeda9b692ccfe5ba7de39f915855e02c387a8a579151bdd3f7395a12c01ed3784ff035670515a9378cb74fd4862c2a9a108e2d5952cb)
(br 85
(pk 8 29 0xee624db13dbf310151e260925a7c72d69642c0278d8d52a869bf5b957f53f12eda8f77258ff0b4fc7c1f578ab27dd426cd1e0ffebdc2ecb064aa0a9f7bd49b40a3671e9f6d0295b94da4f55c22f9576a300b2ee97e80b07bdc05c28a6d95e4b9dcbd0b508fabb23016a61c8f2c64aab680f6c130bb414cc4e8fe579642d523115f55fa9f02e2d180a5f1f0148e282eb900aabb91edb0e00ed3ba5)
(br 103
(pk 3 3 0x531bb66e91)
(br 183
(pk 8 30 0xd980a312202f487dee274ee8aaecc209d31887caeca4568e4310391fce6b7fc89cfe30b55a844b8a36fdc6c74b1ec89236d3a6feed9ad4f3d5ecec16c97de589b558b822ee8ad9cfd0e439099104b76a553c96693d63c4f36c6bff9ff5f06f6ace01b1722c3ba3932cdfde5a85b2b7308589416af6fc83c922e3d9a47f915587dd2f76b360b7ef1a28621abb80a16603c2ad31998eec6a1a612e9811263c4f6d2dd4ab3893bb53d0f7282f2e34810904ce4af4b145bd86aa7bfe02ab159ead9318e5ce5465c0ee53a56c4f01e0d56e11c14cca1daf76d8a92297aec1ab7423ff78dbf3487c57b2db44f5e917f4773b3d)
(pk 8 26 0x110c827b257a9c732a7a8cb6ce11cf149953ea100bce299987c7fbc6a9196250147f89d67bc784c1089fd2edd4f97a1295f14dfa4ea8ec00b330ccb80a3e8af1b3e99dccadd7fc6dc1e41ebd2994e5d263c975f0c65b92ada52660e4cdd21947bdbf2ad5294d8d9e070fbc683ca71e776fe533b196af3102ebb1881b1e9f0c489723f86215a18d4bc677db91485d312b535607cc4520e00b5eaf17269a127cdd3b9137f2be28eeaada766e8f60898bb81a9dc912f5b46959d423f8644cc537f1feaa064e9a72a0a1880be2760feb6cd439fc51e2905613672dc72118a452643ffb8d43d55a3fdd2f1a865c066542e2aacf87f81cc6559f32c75750b08147c1cfe32a0a1ae56c6a43da2abcac6ddb)))))))
(br 116
(br 112
(br 110
(pk 9 24 0x188967849c76a709ff5b42e13b5d889de06d50ddbaff93a1d82653bc5527da5f1a46403cac75fb59e3b5509ffec61b859274631ef42753553ffafa887ebeacf319cb0f8ac8c4e8761a5899a89d373bc8c4eb49ab8355117a1e126f4668426575b61f9d4a03c7f8345ea6e6dae536af835ff5749cf76514fc54a4497d6461db820d911ee3754a6a50fb05626d97631ce36ef0624e8c3fc57bd1844fb4defe9cb2313a0d3bc574329d18ca109c392c4f17b3c3247b273b097194e5c447ed37b3a9edd99c2e6f57cef2c684dea30c8ca5eaa5364ab712e7551798d2e192fa846346721ba2609c38d95dde8c74243b7a654bed37aa550e78345eab1e1e5b66361b82cd2ccb253b2b045c75de71af3c13b586e5f6eb059e72dacf09b728c4bfeacf4389da123d0effbf47f9654ada44a876487942b39105ca1c27624c3c34bdfb)
(pk 9 29 0x651333fe5fd993bf45a6277d51387bb30c5950ede8b43d77b3d8c588f98c757df2aa6a4a849be3709c8715a55bd13afd7fe66b19306e7e7250648f15cce5c39cf5897dff4b37e9fe498b43393ae309dbea52f8f5021ec7c7f99ab1ab1b4cff613a5996138243e1bb3f081a8d8ce4d4d2655586e0a6c72693d4ac96fb138c8322e0de7853a09e739c7f87f95ec84ce70e243599ade67be7394fca39ce332a690a6ca384895e7139a49ad9ef4cc02372a0ca74fd434e5894ef392e4ef10bb6472f535a328349c122742ed90dc7c950ca5c1bbea613fc2704b647f8fd275d82b0a6ce279ce763132deb5a59679ce1231d28312b6fa9cb7ce7fb15de77fe666147aba7f91f26442d6c90e2efb366ba6c959e21a656790efb1b8c416d755412cf3fcfb9992a094b8ceae85c9c4b799942fbd3647fef80d27574d1c928249a85dfa636cb9d9e4b2dbfeb206fd7b9dea328ced9aba9997c3709d647c396adab466d59ef08713b33068f8e59e7decaac26f5065718f54fff50ce4e59267262209a1))
(br 192
(pk 8 28 0xde8c8dec3c3e99864566f4af1e0c63e9473a1e2bc7ed377c9bd46ff8ffe7bf5b49c46cf0cef87a4d46947ef4dff1a94894cd2bfc83cec47ad334008cc1ee5dd1cbfab96ec87959bdda6dff81fd8dc3f0a75376d6fabfe132dc32630fa66229378c73b661978fecfbcd7c9e4c42bf71fe7895c2b86654fb15c63fa8f14b1fe2bbedbd6d110ca57cc950dde33679c623287e9718f91fe78cad6ce0b834fbda7907ff6ae8ca7c9c8f77d391e43ce72bfda6e1fa94c6a132c97df23cc4ef7b9cbd2085b9a8acdf72ffc2b191cff64411f3bd19ff6f33ef65186246f39537c321ba95bd7d8ff78c1a1f2dcf47efda4c3e5ba7ce6312e5e6192739)
(br 202
(pk 9 27 0xc6a179837fabcd8c29d4991fe31c48ec2ef7509df4a6587e78d6e9773864a27c17fd4db1dbce1e79da44831c3ff52cf84e7f187f2e0dcd9f244b7a3dbc49a86de372ca15b9babd1fe1ffb1a3a84c6971a3d5b9d2631220f8abfab486cd1cdeb96778eca72e1ff566f7695c0b2d236dd8097a66c793e7a5b9243ffb54444ac73cf96ef192fe65eb698c2b311fe2b968fb798d86e3cd6e53fbe718984ff2bb3890fa4de33f523be037f79abf5baddb7a6b53120a492ee62fe787e2b7fdb4171f2ac08c42a23e670ce5f56fb7af113acf258c45687cf8972ce9b9e768ff15bfff6ab20f6918bcca102736f9c493887fd8ad508ac6715db52e27554623fd1867ee85d3735b65565e82fca5b46365cbf253ffa9c4602f272cb6b7158cf1b7d97e3ce607ffdaf8ac88fb55c3ccd54404b6da2b3edace67df98738bfd9118cb872f742b972dfb91eef23dbd138be87fdae4f2878c526977389ef73b95)
(br 222
(br 118
(pk 0 0 0x0)
(br 90
(pk 5 15 0x1ce444f52a841a272dd3e6515dfa32555b7adf)
(br 137
(pk 7 22 0x2f85e1e1b19ccd35a1d2f9e17189ad372bb87490ded17c8a3e54dbb24a8117c260ba1eebd372586d2769cffaaa92b1e7881392ae9e7a804186f66ea70f19c626b53c363fdbe391906ee713b680864f52fa86d61dd36d2b35789e2dd339b5cb2ce0cc786c33cb887ed879568e1889dbeaaec7124d444e651d3e1331919333fda4195b)
(pk 9 22 0x3c9ca5c1b8c8b487848a1392321cc43994e8aff47987bf5013d457259448f4d47f87df98f3ecae17bf62de72dc4e609ad19356101bf6daa61b490fc97a78acce0af517d89c8cb741e320b4896ccbe59c2627a5c374398fbca813873c625e55bd53e1e4afea94e94f0333fd835493d4e6a7fb8a7ca89e3223a12c8b9bd255e34fa5d825c9648cca2b49ac3da3aa8c5847131e4b97bfae64511fe737b9724b2d8b9878b968e1926a1bb499e233345c1743c9ccf7318d5855b985df6e5951ccbd158e54267f3b7abe5b30b9c26de8adb323c6ccb0f257762fa9a3c34d209b087e691fea1190e4950f61cca2662df05cfb0d1fef1399a57fb764aaf50e2b328c5be8c88311b94263fb1fe2b97a198f556d2ac73f672d82579568c1da8c573bc5a1f98c8f79319525495fb5923df6e76f86c53a7943b7c87912fa82663188ff15c44fbd993569d9))))
(pk 7 19 0x10ffb5285ccd0153c96f136bce1cfb0ad270f972bc72d720cbbdf75179a5da6dca27b4e9cca39de7a85c324b7baf8aa53de98d84622713cf3494dec38e65efabaf8bfa6c87eccef289e53e92df231e8c7f4de9de1736b48228a9decea7824223267)))))
(br 161
(br 101
(pk 9 28 0x171011dc050b8da5dc8fdd0177b0b2be483653f8cef0b772089dc64ce1de4969d71402c3f7e0e4dfcd61aae3078ecaf658cd16b572b15172b5e8be4966fe391c48449915d3f4cc2f79ef5e733ad96df95e09f904e7c4b8a5b8b63c2e1c77017f4b711088996c3deb394329f279cbbf258d7f955dfe75b9646126ba0cd4419669de5f032bdff012b259ac3755d50ac2d3b6ed8867169ff59db7b643859659e8a78c7bfed6aff3c46cb3bac05397e4cb3ac88b883f942e67b65fa3ff90ff7116e960379edb5a0481171a300e3fc9221fd245ef81a8772968785f7432462b35eb8cbfda533034390f02fe50e6ce0f6bc6726a066915aab0c9ec2bdc45f0ad4f58b65376cc2c73ba47c38b8ffeab026b8d670ce6bde37fde3548962b88180aacbe46876cf7e35e69eda28396ff4dd0fd7e5dcf246070141e0603c386b078f05c0c56da46d967a0f19259ffc14da6e9895c6e5759dff4e535e7f13eca5a12c1dd6ed8fefd55a1e2b030b4e5ad7ff7cab35a9cbde75ed5fe8f0cb05bb789e4addb43c0c8f6fe7537ff21fad1fdcbfb)
(br 81
(pk 7 26 0x6ec7ece7d120575ed6bc62bfe9be8c0eed9b3a52dde4b647c38ee260bbbcc6590b0b70b49bc62bfeb2c2d1895e467f0f42b9246632205cb5db3bc346d438e4cb1fde3029ebcb7c8fab0b965fa9f0991f58573961b99a2b194b172fc9beee3f8373fc3fb5e03c7aad15b31e7744f1f2285ff43d1fe148380f0ddb355a2829fa5b9687f9fa8c233eae9d7e34501e2d130bfb)
(pk 9 31 0x2476f185996778a51454de2cc2f84777417fc2501e656fc173e0baafd55fd9f71e3ba2b7e7a682df969f60df411937e0698859de6feabec56189fc097df90c467685a65bec9d05244569f914fe04aaefc2e4cfb171f94fce67798c621f804cfcb415e3463c864562b4a462056ec37559de798a7da316aa99ca507f55d646edabcfb0682ff6225bffddb4dc961a8ee648b5bb2f79be1a377e55769b5de793bb12c5cd0f2bc0cb15f3cfe8a515d885b7e8f35702beddb20f062d3bd0f24a579fcffa3db33bdfadaf182cd5db3d3349814312932c26222c94dfdad358e40caf3fd750e6fbc8144ce534a77965b50e6f8ffdb08bc95e624b2dd9df1e2d1c8b1f3f6930145826631b9e4565f47889af2c8f82ea85619fc87f79df16a1d54779f0e4be3d551fc1a440df9fd0b31a8846ac0bfb3fe562ba485c64f2ff97cb73eddc3c5ece0cee6598eeef796d5897cfe9f15a2e32f85698ddb3f91107936326fc58df19067ec19ff9cc1a7794a7f6b4afb8a1c2357ca189f755bb43c5a168a52256be79fd3bd5618ed01c7a59f1813f20a1ebaf7e658440a2c2d2bc17f67f3ec342932c62aa26e571eda170dc6671a7)))
(br 101
(br 166
(br 143
(pk 4 7 0x4f1ea715548a2c524617)
(br 127
(pk 8 28 0x25415d3c9587a7ea9948d82d05517fc9b09429bda539325543ddcfd5dcf9035927f2ab49e47f334bc35fe628956ef9c21383254dfcd9dbea591fc4eaa77533d829a7b09e853330a4293ddf12d8cdd12cd72a697fd9e06f2eff91b05ee13b9e0c5c6554c5c5587bfeda2789c6557c5669a786bdbea264f61ec1d4414c11d7f5a7cb8f9a717cce55dc6099222c3dbb929cbca7df56cc229a8d9f9c2307cc5533ad558c6cc2c9b15aeb14aacd233a2ccc16d9e792a5a75a33cb667f04e936ee57)
(pk 9 29 0xf7950996e9f15c7f6111188b4e598cef6eb7b1d9e84d84256987beedd112564a855d831d98cbb75511b93972a3dabb749a46a0a46dc6563962c05cf089486e02a7fe48f128e9552b374569732a296cc63f84d4e2d94ba412626e910b47aaecb74cd3e12aa88ae327fcbb85709abb6d2dd5d75efd55d92a8233e062967859354dda08b4352abf4671fd3e558f6cc4e8a57151030c638ca8f6025208eaecf749a75ea0a79c2561b8d802ca87a62df54ccf50b32a360f416291444ae6ccc12d1fc2c7672272b25a7ecb1dc3904d96c265166ab048ca6aa44cd5ac53979f0e4ee4e57d61e8ec622b538766fa8283039132375313b08ac14bc5bf587f221bf9eb144cfbb71824052919e12539987315dca7e77cdd188620be60283b538885efa5a7135e1a8313d8a0d6543395c26774f8fe2917)))
(br 89
(pk 0 0 0x0)
(br 143
(pk 4 9 0x452b43ed37e2c7f1396e46f7)
(br 181
(pk 9 26 0x3ec1405f2d2c523ef0f599653773bc4b3b3a59ad442d25bc629455772e3ec2e962926a68e5b1c99616632c2ed9c4b43c4f4574ac46c29e1287fd8ec73e417008d8c4cb319d7d5f7fa776fa82cde63903b049c465690f7d9180a985c5e278a66629cb9fcaa77339be3a48d169a6609f932ead01565d78a41b4cdd29367bc849be670670527017cc1182a294dba5e313a6a2ce5680a8a5f32cff3f154d9f6d209af01749c94e46714935334252b0962e7781d333197ce6596782e526b3df8b4766798bcc2c791b06d2d560a60e1266cb0c4ff4e538fe4643d29d13a84ca4669f2659e77ca72915a93053f643ddc2de6310db7fc678c506ce427bb9264e4a1b53d15be328eebb017d5c4bb1014bce9cf2294f4b0d7ece9f32bb4abbcfb2906a658bbb61681205dc0537e2cfc34131926bce5b7e0ac83fee54129378cd9dbe7acba28a202cfc05779fcf425fed827dac995b287f265a28591bccaaee57)
(pk 7 29 0x3da711399ac2c6ae0ee7b4e7f1ecf52366a350fe673dc45354dcbfffe2b497b117a290f25a5cf53b8cf3f8150f26c7b34aabf5dc56734526a2792c3fb7e8a373fef56080918a70f974dc1bcef87a0f41bb92de5de45111de7f2b84c8f4243d2306caf74775c8a7ff79a5e1c13592d91a3d8a6e0b5ca1f7c7a6fb96591140bff098aeabe602bbc3fe79bf2e6bdd73f)))))
(br 91
(pk 9 34 0x1434c3e5b9bbe47a6257862c69319c370fc4d8d3b54d5d8d6525ba8694312f01e650c4580acb3cd56080a2bc21c92e2918d659d421fa5c8d14cb008b299e8896f0e1fdde1de162ba517fe9e4a13f88b07dc65ef4fff6c02a6a74ba1e5b8ffe622b0a98ed4277867221b9e8620e3b888342d1f3e463b8a20567f90730d6995d13cf94c59587b9a9e5d9ca8ace0386af3ee1b8d83f0a4b71e86315dc1fd09692cfd00be70b04d66ecf8447742070b0b5dc4e7791ef4c3e64f8ce2e08e1e7a9a525b3f2a13345767d824714296411f14e7cbc070f830a5dc293d16bccc61606be411f2e901f14523d55a8415541467c9c8a3ffb1964a8318d89d01f4d1ef76cc2d7150ba41423e42511bcf3c76508fc4e77997bd0145c37559f8f34c7f2ce77b683f1e4565aa9187e17578c8e6a602f2466b608594e1de7bf)
(pk 9 26 0x19c1a0a2b09452fd7b938777b93a3c1f029fc7215cb5fa620afad8c3175a853e8c4fbbec8eef74525f927e2e16a7e65c2142f24b054f85b77bb98b085dfab389f9dd5d2d8e4148c0ed0551508a6d1e9f6c8ee8ac2f29f3115c7e4502b2c2741ee1eb3f4c405779183f630ac7f9df687a92b38efb21ea9e1af2459f0145e32c0a31509de6ce3fc5259cf412f73b8b9ee5583e2e0a65a1e77b667fbe32c4ef2c8cb68f4fc2ec22c478f5972c9eb94b6c25f358342e1646444fc0cb6da3fe609e37fe51b7eebe6690f3b094c6f317808ac5f41e9f11318ae3c056b5446da1f4cf70653d078ac5e37f92fd530bda729ea2f1589dee0bdae985857ab43db34e27935bce3c54524aedb3dc1eefdd0d0ed7b889cdbb4f89c9f87ef713a2b96459c8e11c9f65a08c935a9c7bccfd459f605758ac354f85b0a317e29f6ee4ff7c3d6ccfbd66df062311d9308340da6cb0bc7b32c8c4a09f0bbca677fd3c83516949ca1aa1139184a77a9bcdb21ebb99f7a1393f84cb0691bc85dd6af))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1.result
